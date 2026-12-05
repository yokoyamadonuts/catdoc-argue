# catdoc-argue

資料(論文、設計資料、議事録、議論のログなど)に書かれた論証を、主張、支え、反論、応答の JSON で受け取り、論理の構造と論証の抜け漏れを返す検査器を、Lean 4(`leanprover/lean4:v4.36.0`)で書き、その正しさを証明する。
検査器は実行ファイル `catdoc-argue` として出す。catdoc の TS 版(category-doc-tool)が submodule で取り込み、子プロセスとして呼ぶ。
作りは [catdoc-verified](https://github.com/yokoyamadonuts/catdoc-verified) と同じで、証明した関数と実際に動く関数が同じものであることを、CI で機械的に確かめる。

返すのは、構造の検査と、論証の型(帰謬法、比較による選択など)との照らし合わせだけである。推論が妥当かどうかや、前提が真かどうかは見ない。

## 論証の読み方

論証を多圏として読む。主張が対象、支え「前提の列 → 結論」が生成元の射である。合成は、支えの前提の1つを、その前提を結論とする別の支えで置き換えること。
AI が書くのは生成元の支えだけで、合成は検査器が作る。

主張と支えには出どころがある。資料に書かれたもの(`origin.kind = "document"`、原文の位置 `location` が要る)と、AI が提案したもの(`"proposed"`、理由 `reason` が要る)。
検査は、資料に書かれたものだけを見る見方(`document`)と、提案も含めて見る見方(`withProposals`)の2つで行い、結果を分けて返す。

主張には立場がある。資料が論じる側(`proponent`)か、それに反対する側(`opponent`)か。反論の前提は反対する側の主張である。議事録の発言者のような話し手の名前(`speaker`)も書けるが、検査には使わない。

「届く」(`Reached`)は、前提と仮定から支えを合成して主張に至り、途中で置いた仮定がすべて解消されていることをいう。
`Reach a v c Γ`(仮定 `Γ` を開いたまま `c` に届く)は、次の3つの規則で閉じた関係のうち、いちばん小さいものとして定義する(`CatdocArgue/Spec/Reach.lean`)。

1. 役割が前提の主張 `c` について `Reach c []`。
2. 役割が仮定の主張 `c` について `Reach c [c]`。
3. 支え `s` の前提に順に `Reach p Γ` があれば、`Reach s.conclusion (Γ を連結し、s.discharges を除いたもの)`。

開いた仮定の列は、見方の中の仮定の ID を入力の順に並べたうち、含まれるものだけを残した形(`norm`)で持つ。反論は、届くかどうかに影響しない。

## 論証の型との照らし合わせ

論証の型は小さな多圏で、対象は役割、射は「入力の役割の列 → 出力の役割」である(`CatdocArgue/Scheme.lean`)。射は役割を解消できる(帰謬法の「A と仮定する」)。
組み込みの型は7つ(`CatdocArgue/Schemes/Builtin.lean`)。型はデータなので、型を足しても証明は書き換えない。組み込みの型が整っていること(`builtinSchemes_wellFormed`)は `decide` で確かめる。

| ID | 名前 | 役割(`[supposition]` は主張の役割の制約) | 射(`/ x` は役割 `x` を解消) |
|---|---|---|---|
| `reductio` | 帰謬法 | `assumption`[supposition]、`contradiction`、`negation` | `derive: assumption → contradiction`、`conclude: contradiction → negation / assumption` |
| `cases` | 場合分け | `disjunction`、`caseA`[supposition]、`caseB`[supposition]、`underA`、`underB`、`conclusion` | `fromA: caseA → underA`、`fromB: caseB → underB`、`join: disjunction, underA, underB → conclusion / caseA, caseB` |
| `counterexample` | 反例による反駁 | `general`、`instance`、`rejection` | `refute: instance → rejection` |
| `causal` | 因果の主張 | `correlation`、`mechanism`、`alternativesExcluded`、`causalClaim` | `infer: correlation, mechanism, alternativesExcluded → causalClaim` |
| `abduction` | 最善の説明への推論 | `observation`、`hypothesis`、`rivals`、`comparison`、`acceptance` | `compare: hypothesis, rivals → comparison`、`accept: observation, comparison → acceptance` |
| `analogy` | 類推 | `source`、`similarity`、`sourceProperty`、`conclusion` | `transfer: similarity, sourceProperty → conclusion` |
| `comparison` | 比較による選択 | `options`、`criteria`、`evaluation`、`decision` | `evaluate: options, criteria → evaluation`、`decide: evaluation → decision` |

AI は、型の役割を資料の主張に、型の射を資料の支えの木に対応させる(`schemeMatches`)。対応は一部だけでよい。
検査器は、対応させた部分が生成元の上で多圏の関手の条件(`MatchLaws`、`CatdocArgue/Spec/Match.lean`)を満たすかを確かめ、対応のない役割と射を「型から見て欠けている部分」として返す。

射 `f : r1, …, rn → r` と役割の対応 `F` について、木 `t` が `f` の像である(`ImageOK`、`CatdocArgue/Spec/Image.lean`)とは:

1. 木の根が `F(r)`。
2. 節はすべて支え(提案を含む)で、子の根が支えの前提に順に一致する。
3. 葉は、射の入力 `F(r1), …, F(rn)` のどれかか、役割が前提か仮定の主張。
4. 開いた仮定(射の入力でない仮定の葉から始め、節の支えが解消するものを除いたもの)が、根で空。
5. 射の入力は、すべて葉に現れる(資料の前提を余分に葉にしてもよい)。

加えて、射の入力と出力の役割はすべて対応させてあり、射が解消する役割のうち対応させたものの像は、木のどれかの節の支えが解消する。
解消する役割を対応させないこと(仮定を明示しない帰謬法)は誤りではなく、欠けている役割として返す。
葉だけの木(`{"claim":"c"}`)は、入力と出力を同じ主張に対応させた射(恒等射)の像として通る。

照らし合わせの結果は、資料の主張の正しさや推論の妥当性を言わない。言うのは、型のどこに対応があり、どこが欠けているかと、対応が型の条件を満たすかだけである。

## 証明した定理

名前空間は `CatdocArgue`。`v` は見方(`document` か `withProposals`)。

| 定理 | 言っていること |
|---|---|
| `wellFormedErrors_eq_nil_iff` | 入力の整い方の誤りが1つもないのは、入力が `Argument.WellFormed`(ID の重複がない、指す先がある、資料の要素に位置がある、資料の要素が提案を指さない、支えに前提がある、解消するのは仮定、応答が攻める前提は反論の前提、仮定は 16 個以下)を満たすとき、そのときに限る。 |
| `wellFormedErrors_sound` | 返す誤りは、どれも、その誤りが指す違反(`Argument.Violates`)が入力にある。 |
| `violates_not_wellFormed` | 違反が1つでもあれば、入力は整っていない。 |
| `mem_reachSet_iff` | 計算した組 `(c, Γ)` は、ちょうど `Reach a v c Γ` を満たすもの。 |
| `reached_iff` | `reached a v c = true` は、ちょうど `Reached a v c`。 |
| `mem_ungrounded_iff` | 根拠のない主張として返すのは、ちょうど、立場が論じる側で、役割が前提でも仮定でもなく、どの支えの結論でもない主張。 |
| `mem_circular_iff` | 論点先取として返すのは、ちょうど、支えをたどって自分自身に戻る主張(`Relation.TransGen`)。 |
| `mem_unanswered_iff` | 応答のない反論として返すのは、ちょうど、認めた印がなく、どの応答もない反論。 |
| `mem_conclusionOnly_iff` | 結論だけを攻める応答として返すのは、ちょうど、攻める先が反論の結論である応答。 |
| `mem_unnecessaryPremises_iff` | 要らない前提として返す組 `(c, p)` は、ちょうど、資料の結論 `c` に資料に書かれたものだけで届き、前提 `p` を除いてもなお届くもの。 |
| `mem_chokepoints_iff` | すべての経路が通る主張として返す組 `(c, x)` は、ちょうど、資料の結論 `c` に資料に書かれたものだけで届き、中間の主張 `x` を除くと届かなくなるもの。 |
| `alternatives_sound` | 別の経路として返す木は、どれも、提案も含めた見方で結論に届き(葉は前提か仮定、仮定はすべて解消、1本の道で同じ主張を2回使わない)、提案の支えを1つ以上使う。 |
| `alternatives_complete` | 返した数が `limit` より少なければ、そのような木をすべて返している。 |
| `alternatives_nodup` | 別の経路に重複はない。 |
| `Scheme.wellFormed_iff` | 型の整い方の検査 `wellFormed` が `true` なのは、型が `Scheme.WellFormed`(役割と射の ID が重複しない、射の入力・出力・解消は型の役割、解消する役割の制約は仮定)を満たすとき、そのときに限る。 |
| `builtinSchemes_wellFormed`、`builtinSchemes_ids_nodup` | 組み込みの7つの型は整っていて、ID は重複しない(`decide`)。 |
| `imageErrors_eq_nil_iff` | 像の木の誤りが1つもないのは、木が射の像(`ImageOK`)であるとき、そのときに限る。 |
| `image_graft` | 射 `f`(出力の像 `x`)の像 `t₁` を、射 `g` の像 `t₂` の葉 `x` にすべて接いだ木は、合成した射(入力の像 `ins₂.erase x ++ ins₁`)の像である。対応が射の合成を保つことをいう。仮定に、`x` が `g` の入力の像に1回だけ現れること(`x ∉ ins₂.erase x`)を置く。 |
| `matchErrors_eq_nil_iff` | 対応の誤りが1つもないのは、対応が生成元の上で関手の条件(`MatchLaws`)を満たすとき、そのときに限る。 |
| `matchErrors_sound` | 返す対応の誤りは、どれも、その誤りが指す違反(`MatchViolates`)が対応にある。 |
| `mem_missingRoles_iff`、`mem_missingArrows_iff` | 欠けている役割と射として返すのは、ちょうど、型にあって対応させていない役割と射。 |
| `run_eq_argueJson`、`argueJson_eq`、`runBytes_eq` | 標準入力のバイト列から `decodeRequest` → `argue` → `encodeReport`(型の一覧なら `encodeSchemes builtinSchemes`)までを、定義の展開(`rfl`)で固定する。 |

ほかに、`mem_wellFormedErrors_iff`(返す誤りは、ちょうど違反のある誤り)、`ungrounded_nodup` などの重複なし、`alternatives_length_le`(別の経路は `limit` 個以下)、`argue_errors_eq_nil_iff`(報告の `errors` が空なのは入力が整っているとき、そのときに限る)を証明し、公理の検査に載せている。

証明していないこともある。誤りの文言(`AError.message`)が引数を正しく書き出すことは、証明ではなく `lake test` の表で確かめる。報告(`argue`)は、証明した関数の値をそのまま並べるだけで、ここに判定はない。出力の各配列の順(入力の順)は、定理の外である。
照らし合わせの `proposedArrows`(像の木が提案の支えを使う射)は、計画1の `Tree.usesProposal` をそのまま使う計算で、別の定理はない。型の `label` と `description` は表示のための文で、検査には使わない。

## 実装と証明の整合の保証

信頼するのは、Lean のカーネルとコンパイラ、C のコンパイラ、Lean のランタイム、`Main.lean`(標準入出力の読み書き)、TS の呼び出し側、JSON の読み書き(`CatdocArgue/Json.lean`。catdoc-verified の写しで、証明の対象外)。
そのうえで、次の6点を確かめる。1〜5 は、このリポジトリの CI で落とす。6 は、取り込む側のテストで確かめる。

1. `lake build` が通る。
2. rfl で固定する。`CatdocArgue/Export.lean` に、`run = argueJson`(`run_eq_argueJson`)、`argueJson` の中身(`argueJson_eq`)、`runBytes` の中身(`runBytes_eq`)を、`rfl` で証明した名前付きの定理として置く。3つの定理は `scripts/Axioms.lean` に名前で載り、同じ主張を `example` でもう一度書いてあるので、消したり中身を変えたりすると 3 で落ちる。
3. 公理の検査(`scripts/check-axioms.sh`)。`scripts/Axioms.lean` に並べた定理(上の表の定理と、ほかに足したもの。33 個)について `#print axioms` を取り、`propext`、`Classical.choice`、`Quot.sound` 以外(`sorryAx` を含む)があれば落とす。載っている定理が 33 個より少なくても落とす。
4. 禁止する構文の検査(`scripts/check-forbidden.sh`)。2段で調べる。
   - 文字列の検査。コメントと文字列を除いた `CatdocArgue/`、`CatdocArgue.lean`、`Main.lean` のコードに、`implemented_by`、`extern`、`partial def`、`unsafe`、`sorry`、`admit`、`native_decide`、`decide +native`、`debug.skipKernelTC` があれば落とす。
   - 意味の検査(`scripts/CheckForbidden.lean`)。ビルド済みの `CatdocArgue` を読み込み、その下の全定数に、`unsafe`、`partial def`、`@[implemented_by]`、`@[extern]`、`axiom`、値の中の `sorryAx` / `Lean.ofReduceBool` / `Lean.trustCompiler` があれば落とす。読み込まれたモジュールが `Init*` と `CatdocArgue*` だけであることも確かめる。
   - `Main` の検査。`Main` が直接読み込むのは `CatdocArgue` と `BuildInfo` だけ、定義するのは `main` だけ、ライブラリから使うのは `CatdocArgue.runBytes` と `BuildInfo.commit` だけ、`main` が使う定数は許可リスト(`mainAllowed`)の中だけであることを確かめる。文字列の検査でも、`Main.lean` に標準入力を読む行と `runBytes` を書く行がちょうど1回ずつあり、書き出しが `--commit` と `runBytes` の2つだけであることを確かめる。`IO.println` などを足すと落ちる。
5. `cases/` の組を、Lean の上(`lake test`)と Bun(`clients/bun/run-cases.ts`)で流し、出力が期待と1文字も違わないことを確かめる。CI では macOS(arm64)と Linux(x64)の実行ファイルで流す。
6. 取り込む側(TS 版)は `catdoc-argue` を git submodule として取り込み、commit で版を固定する。実行ファイルは `--commit` でビルドした commit を返し、取り込む側のテストで、submodule の commit と合っているかを確かめる。

CI(`.github/workflows/ci.yml`)の job は3つ。`lean`(1、3、4 と `lake test`)、`exe-macos` と `exe-linux`(ビルドし、`--commit` を確かめ、Bun で `cases/` を流す)。

## `catdoc-argue` の約束

### 呼び出し

- 標準入力の UTF-8 の JSON を最後まで読み、結果の JSON を標準出力に改行なしで書き、終了コード 0 で終わる。読めない入力(JSON として壊れている、型が違う、値が範囲の外、UTF-8 でない)も、`{"error":"<理由>"}` を書いて 0 で終わる。
- 終了コードが 0 でないか、標準出力が空なら、検査の結果ではなく異常終了として扱う。
- 引数がちょうど `--commit` の1つのときだけ、ビルドした commit を書いて終わる。それ以外の引数は無視して標準入力を読むので、呼ぶ側は標準入力を必ず閉じる。

### 入力の形

```json
{
  "claims": [{"id": "c1", "text": "…", "role": "premise|conclusion|intermediate|supposition",
              "side": "proponent|opponent", "speaker": "(任意。話し手の名前。検査には使わない)",
              "origin": {"kind": "document", "location": "§2 ¶3"} | {"kind": "proposed", "reason": "…"},
              "formula": "(任意。今の版では読むだけで使わない)"}],
  "supports": [{"id": "s1", "premises": ["c1", "c2"], "conclusion": "c3", "discharges": ["c9"], "origin": {…}}],
  "objections": [{"id": "o1", "premises": ["c5"], "target": {"kind": "claim|support", "id": "…"},
                  "conceded": false, "origin": {…}}],
  "replies": [{"id": "r1", "premises": ["c6"], "objection": "o1",
               "aim": {"kind": "premise", "claim": "c5"} | {"kind": "link"} | {"kind": "conclusion"},
               "origin": {…}}],
  "limit": 20,
  "schemeMatches": [{"id": "m1", "scheme": "reductio",
                     "roles": {"assumption": "c3", "contradiction": "c7", "negation": "c8"},
                     "arrows": {"derive": {"from": [{"claim": "c3"}, {"claim": "p2"}], "support": "s4"},
                                "conclude": {"from": [{"claim": "c7"}], "support": "s5"}}}]
}
```

- `claims` と `supports` は必須。`objections`、`replies`、`discharges` は省略でき、既定は `[]`。`conceded` の既定は `false`。`speaker` と `formula` は省略できる。
- `limit`(別の経路を返す上限)は省略でき、既定は 20。1 以上 100 以下の整数(小数点や指数のない字面)でなければ読めない入力とする。
- 省略できる欄の `null` は、省略と同じ。知らないキーは無視する。
- 仮定(`supposition`)は、帰謬法の「A と仮定する」、場合分け、思考実験の設定のように、資料が主張せずに置くもの。仮定を解消する支え(帰謬法で ¬A を結論する支えなど)は、その仮定を `discharges` に書く。
- `schemeMatches`(論証の型との対応)は省略でき、既定は `[]`。`roles` は型の役割の ID → 主張の ID、`arrows` は型の射の ID → 支えの木(出力の木と同じ形。深さは 1000 まで)。どちらも省略でき、一部だけでもよい。対応の `id` は対応の間で重複してはならない。
- 型の一覧だけがほしいときは、入力を `{"request":"schemes"}` にする。このとき、ほかのキーは読まない。`request` がこれ以外の値なら読めない入力とする(`null` は省略と同じ)。

### 出力の形

```json
{"document":{"chokepoints":[{"claim":"c4","conclusion":"c9"}],"circular":["c7"],"conclusionOnlyReplies":["r2"],
             "reached":["c9"],"unansweredObjections":["o3"],"ungrounded":["c5"],
             "unnecessaryPremises":[{"conclusion":"c9","premise":"c2"}]},
 "errors":[],
 "withProposals":{"alternatives":[{"conclusion":"c9","tree":{"from":[{"claim":"c1"}],"support":"s7"}}],
                  "alternativesAtLimit":false,"circular":["c7"],"conclusionOnlyReplies":["r2"],"reached":["c9"],
                  "unansweredObjections":[],"ungrounded":[]},
 "schemeMatches":[{"errors":[],"id":"m1","missingArrows":["derive"],"missingRoles":["assumption"],
                   "proposedArrows":[],"scheme":"reductio","valid":true}]}
```

(実際の出力は1行で、空白を入れない。)

- `errors` が空でなければ、入力が整っていないので検査を進めず、`document`、`withProposals`、`schemeMatches` は `null`。
- `reached` は、見方の中の結論の主張のうち、届くもの。
- 木は、葉が `{"claim":"<id>"}`、節が `{"from":[<木>,...],"support":"<id>"}`。`from` は支えの前提の順。
- `alternativesAtLimit` は、別の経路の数が `limit` に等しいとき `true`(打ち切ったかもしれない)。
- 各配列の順は入力の順。組の配列は、結論の入力順、次に相手の入力順。`alternatives` は結論の入力順、同じ結論の中では列挙の順(葉を先に、次に支えを入力の順に試す)。同じ入力にはいつも同じ出力。
- `schemeMatches` は対応ごとの結果(入力の順)。`valid` は `errors` が空のとき `true`。欠けている役割や射があっても `valid` は変わらない(欠けているのは誤りではなく、検査の結果である)。`missingRoles` と `missingArrows` は型の定義の順。`proposedArrows` は、像の木に AI の提案の支えを使う射。知らない型の対応は、誤りが `unknownScheme` だけで、ほかは空。対応の `errors` の並びは、役割の誤り(役割の ID の辞書順)、次に射の誤り(射の ID の辞書順)。
- `{"request":"schemes"}` の出力は `{"schemes":[{"arrows":[{"conclusion":…,"discharges":[…],"id":…,"label":…,"premises":[…]}],"description":…,"id":…,"name":…,"roles":[{"id":…,"label":…,"role":"supposition"|null}]}]}`。型は上の表の順。
- 読めない入力の `<理由>`(例: `claims[0].role: expected one of premise, conclusion, intermediate, supposition`)は人が読むためのもので、安定した API ではない。

### 誤りの文言

`errors` の文言は、`CatdocArgue/Error.lean` の `AError.message` が決める(これが正本)。`{…}` は構成子の引数に置き換わる。
表は `lake test` の `readme_message_table` が `AError.message` と1行ずつ突き合わせるので、ずれると落ちる。構成子を足して表に足し忘れると、`Test/ErrorTest.lean` の `templates_cover` が証明できずに落ちる。同じ誤りは1回だけ出る。

<!-- messages:begin -->
| 構成子 | 文言 |
|---|---|
| `duplicateId k i` | `{k} '{i}' is defined more than once` |
| `undefinedClaim o i` | `'{o}' refers to undefined claim '{i}'` |
| `undefinedSupport o i` | `'{o}' refers to undefined support '{i}'` |
| `undefinedObjection o i` | `'{o}' refers to undefined objection '{i}'` |
| `missingLocation i` | `'{i}' comes from the document but has an empty location` |
| `documentRefersToProposal o i` | `'{o}' comes from the document but refers to the proposal '{i}'` |
| `noPremises s` | `Support '{s}' has no premises` |
| `dischargesNonSupposition s c` | `Support '{s}' discharges '{c}', which is not a supposition` |
| `aimNotObjectionPremise r c` | `Reply '{r}' aims at '{c}', which is not a premise of its objection` |
| `tooManySuppositions n` | `The argument has {n} suppositions; at most 16 are supported` |
<!-- messages:end -->

`duplicateId` の `{k}` は `Claim`、`Support`、`Objection`、`Reply`、`Match` のどれか。

### 型との照らし合わせの誤りの文言

対応ごとの `errors` の文言は、`CatdocArgue/Error.lean` の `MError.message` が決める。表は `lake test` の `readme_match_message_table` が突き合わせ、構成子の足し忘れは `matchTemplates_cover` と `matchTemplates_cover_image` が捕まえる。
`{k}` は役割の名前(`supposition` など、入力の JSON の値と同じ綴り)。像の木の誤り(`arrowImage`)は、木の作りの誤り(支えがない、子が前提に合わない、葉にできない葉。左から深さ優先の順)があればそれだけを、なければ根、開いた仮定、葉に現れない入力の順に出す。

<!-- match-messages:begin -->
| 構成子 | 文言 |
|---|---|
| `unknownScheme m s` | `Match '{m}' refers to unknown scheme '{s}'` |
| `unknownRole m s r` | `Match '{m}' maps role '{r}', which scheme '{s}' does not have` |
| `unknownArrow m s f` | `Match '{m}' maps arrow '{f}', which scheme '{s}' does not have` |
| `roleUndefinedClaim m r c` | `Match '{m}' maps role '{r}' to undefined claim '{c}'` |
| `roleWrongKind m r c k` | `Match '{m}' maps role '{r}' to '{c}', which is not a {k}` |
| `arrowRoleUnmapped m f r` | `Match '{m}' maps arrow '{f}' but not its role '{r}'` |
| `arrowImage m f (undefinedSupport s)` | `Arrow '{f}' of match '{m}' uses undefined support '{s}'` |
| `arrowImage m f (wrongChildren s)` | `Arrow '{f}' of match '{m}': the children of support '{s}' do not match its premises` |
| `arrowImage m f (wrongRoot g e)` | `Arrow '{f}' of match '{m}' ends at '{g}', expected '{e}'` |
| `arrowImage m f (badLeaf c)` | `Arrow '{f}' of match '{m}' has leaf '{c}', which is neither an input of the arrow, a premise, nor a supposition` |
| `arrowImage m f (openSupposition c)` | `Arrow '{f}' of match '{m}' leaves supposition '{c}' open` |
| `arrowImage m f (missingInput c)` | `Arrow '{f}' of match '{m}' does not use its input '{c}'` |
| `arrowMissingDischarge m f c` | `Arrow '{f}' of match '{m}' does not discharge '{c}'` |
<!-- match-messages:end -->

### 版

- 出力に版の欄はない。版は commit で決める。`catdoc-argue --commit` は、ビルドした `git rev-parse HEAD` を改行なしで書く(未コミットの変更があれば末尾に `-dirty`)。
- 環境変数 `CATDOC_COMMIT` を与えて `scripts/build-exe.sh` を走らせると、その値をそのまま書く。

### 時間

`cases/` の論証は、起動を含めて1回 10 ms 未満。主張 60、支え 80、仮定 8 の、支えを乱数で密に張った論証で、macOS arm64 で 0.1〜1.3 秒だった。
時間がかかるのは、要らない前提とすべての経路が通る主張(主張を1つずつ除いて届くかを計算し直す)と、別の経路の列挙(木の数は論証の形によって急に増える。`limit` に達したら止める)である。呼ぶ側はタイムアウトを置く。

### JSON

JSON は `CatdocArgue/Json.lean`(catdoc-verified の `CatdocVerified/Json.lean` の写し)。出力はキーを辞書順に並べ、空白を入れない。入力のオブジェクトに同じキーが2つあれば、読めない入力になる。

## ビルドとテスト

```sh
lake build                                                  # 検査器と証明
lake test                                                   # 単体のテストと、cases/ を Lean の上で流す
scripts/check-axioms.sh                                     # 公理の検査
scripts/check-forbidden.sh                                  # 禁止する構文の検査(lake build のあとで)
scripts/build-exe.sh                                        # build/bin/catdoc-argue
bun clients/bun/run-cases.ts build/bin/catdoc-argue cases   # cases/ を実行ファイルで流す
```

## ライセンス

MIT
