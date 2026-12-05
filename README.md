# catdoc-argue

資料(論文、設計資料、議事録、議論のログなど)に書かれた論証を、主張、支え、反論、応答の JSON で受け取り、論理の構造と論証の抜け漏れを返す検査器を、Lean 4(`leanprover/lean4:v4.36.0`)で書き、その正しさを証明する。
検査器は実行ファイル `catdoc-argue` として出す。catdoc の TS 版(category-doc-tool)が submodule で取り込み、子プロセスとして呼ぶ。
作りは [catdoc-verified](https://github.com/yokoyamadonuts/catdoc-verified) と同じで、証明した関数と実際に動く関数が同じものであることを、CI で機械的に確かめる。

返すのは、構造の検査、論証の型(帰謬法、比較による選択など)との照らし合わせ、支えに付いた様相述語論理の導出の検査である。前提が真かどうかは見ない。
導出の検査は、AI が支えに付けた導出が規則どおりかを確かめ、通った支えを「検査済み」とする。検査済みの支えは、選んだ体系(K、T、S4、S5)のすべての Kripke モデルで、前提が成り立てば結論も成り立つ(`support_checked_sound`)。導出が通らなかったときに言うのは「この導出は検査を通らなかった」と、どの段で何が足りないかだけで、推論が妥当でないとは言わない。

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

## 様相述語論理の導出の検査

主張の `formula` と導出の節の `formula` は S 式で書く(`CatdocArgue/Modal/Parse.lean`)。

| 書き方 | 意味 |
|---|---|
| `(P a b)`、`P` | 述語 `P` の原子式(引数は名前。引数なしもよい) |
| `bot` | ⊥ |
| `(not A)` | ¬A(内部では `A → ⊥`) |
| `(and A B)`、`(or A B)`、`(imp A B)` | ∧、∨、→ |
| `(forall x A)`、`(exists x A)` | ∀x A、∃x A |
| `(box A)`、`(dia A)` | □A、◇A |

`not`、`and`、`or`、`imp`、`forall`、`exists`、`box`、`dia`、`bot` は予約語。量化子の下の名前は束縛変数で、それ以外の名前はパラメータ(定数)。
式は locally nameless(束縛変数は番号)で持つので、代入で変数が捕獲されることはない。式の一致は束縛変数の名前によらない(α同値。`(forall x (P x))` と `(forall y (P y))` は一致する)。
書き出すとき(誤りの文言)は、束縛変数にもとの名前を使い、パラメータや外の束縛変数と衝突すれば `x1`、`x2`、… にする。

意味論は定義域一定の Kripke 意味論(`CatdocArgue/Modal/Semantics.lean`)。量化子の範囲は世界によらず同じなので、Barcan 式が成り立つ。体系の違いは到達関係の条件だけで、K は条件なし、T は反射律、S4 は反射律と推移律、S5 は反射律、推移律、対称律。既定は S5。

導出はラベル付き自然演繹の木で、各節の結論は「世界 `w` で `A`」(`"world"` と `"formula"`)か「`w` から `v` に到達できる」(`"rel": [w, v]`)。`@` は現実の世界で、支えの前提と結論の主張の式は `@` で成り立つものとして読む。
`J` は任意の判断(世界での式か到達)、`[h: …]` はその節で解消する仮定(`discharges` に書く `hyp` の `label`)。

| `rule` | 前提(`from` の順) | 結論 | 条件 |
|---|---|---|---|
| `hyp` | なし | 任意(`label` が要る) | |
| `premise` | なし | `@ : A` | 支えの前提の主張の式のどれかと α同値(でなければ書かれていない前提の候補) |
| `botE` | `w : ⊥` | 任意の `J` | |
| `andI` | `w : A`、`w : B` | `w : A∧B` | |
| `andE1`、`andE2` | `w : A∧B` | `w : A`、`w : B` | |
| `orI1`、`orI2` | `w : A`、`w : B` | `w : A∨B` | |
| `orE` | `w : A∨B`、`[h1: w:A] J`、`[h2: w:B] J` | `J` | `discharges = [h1, h2]` |
| `impI` | `[h: w:A] w : B` | `w : A→B` | `discharges` は `[h]` か `[]`(空の解消) |
| `impE` | `w : A→B`、`w : A` | `w : B` | |
| `raa` | `[h: w:¬A] v : ⊥` | `w : A` | `discharges` は `[h]` か `[]` |
| `forallI` | `w : A[a/x]` | `w : ∀x A` | `fresh = a`。`a` は `A`、解消されていない仮定、`premise` の葉に現れない |
| `forallE` | `w : ∀x A` | `w : A[t/x]` | `term = t` |
| `existsI` | `w : A[t/x]` | `w : ∃x A` | `term = t` |
| `existsE` | `w : ∃x A`、`[h: w:A[a/x]] J` | `J` | `fresh = a`。`a` は `A`、`J`、ほかの仮定、`premise` の葉に現れない |
| `boxI` | `[h: R w v] v : A` | `w : □A` | `fresh = v`。`v` は `@`、`w`、ほかの仮定の世界と異なる |
| `boxE` | `w : □A`、`R w v` | `v : A` | |
| `diaI` | `v : A`、`R w v` | `w : ◇A` | |
| `diaE` | `w : ◇A`、`[h1: R w v, h2: v:A] J` | `J` | `fresh = v`。`v` は `@`、`w`、`J` の世界、ほかの仮定の世界と異なる |
| `refl` | なし | `R w w` | T、S4、S5 |
| `trans` | `R w v`、`R v u` | `R w u` | S4、S5 |
| `sym` | `R w v` | `R v w` | S5 |

検査器(`CatdocArgue/Modal/Check.lean`)は、部分木を左から検査してからその節の規則を当て、最初に見つけた段の誤りだけを返す。判断の一致は、世界が同じで式が α同値であること。
仮定を解消するとき、解消するラベルは前提の部分木の解消されていない仮定に現れなければならず、そのラベルの仮定はすべて規則が置く仮定と一致しなければならない。根で解消されていない仮定が残れば、ラベルごとに誤りにする。

健全性の証明のために、計画の表より強めた条件と、広げた形がある。

- `existsE` の固有変数 `a` は、∃ の本体 `A` にも現れてはならない(計画の表にはない。`∃x R(x, a)` から `R(a, a)` を出せないようにする)。`forallI` の「結論に現れない」も、本体 `A` に現れないことと同じ。
- `boxI` と `diaE` の新しい世界は、いつも `@` と異なる(`premise` の葉はいつも `@` にあるので、葉の世界と異なることと同じ)。`diaE` の「`u` と異なる」は、結論 `J` の世界と異なることにした。
- `orE`、`existsE`、`diaE`、`botE` の結論は、世界での式だけでなく到達の判断でもよい。`impI` と `raa` は、仮定を解消しない(空の解消)こともできる。どれも健全性の証明に含まれる。

支えが「検査済み」(`checked`)になるのは、前提と結論の主張がすべて読める式を持ち、導出が検査を通り、導出の結論が `@` での結論の主張の式と α同値で、`premise` の葉の式がすべて前提の主張の式のどれかと α同値のとき(`CatdocArgue/Modal/Support.lean`)。
主張の式が読めないこと、導出が通らないことは、その支えの結果にだけ出す。入力の整い方の誤り(`errors`)にはせず、構造の検査と型の照らし合わせの結果はこれまでどおり返す。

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
| `relevant_iff` | `relevant a x c = true` は、ちょうど `Relevant a x c`(主張 `x` から、資料の支えの前提 → 結論の矢印をたどって `c` に行き着く。`x = c` も含む。`Relation.ReflTransGen`)。 |
| `mem_unnecessaryPremises_iff` | 要らない前提として返す組 `(c, p)` は、ちょうど、資料の結論 `c` に資料に書かれたものだけで届き、前提 `p` は `c` に関わり、`p` を除いてもなお届くもの。 |
| `mem_chokepoints_iff` | すべての経路が通る主張として返す組 `(c, x)` は、ちょうど、資料の結論 `c` に資料に書かれたものだけで届き、中間の主張 `x` を除くと届かなくなるもの。 |
| `mem_unusedClaims_iff` | どこにも使われない主張として返すのは、ちょうど、立場が論じる側で役割が前提か中間の資料の主張のうち、役割が結論のどの主張にも関わらず、資料の反論と応答が使う主張(前提、攻める先、応答の `aim`)のどれにも関わらないもの。 |
| `route_reached_iff` | 経路の要約の `reached` は、ちょうど、その結論に資料に書かれたものだけで届くこと。 |
| `route_singleRoute_iff` | 経路の要約の `singleRoute` は、ちょうど `SingleRoute`:結論に届き、経路の上にある(結論に関わり、ある開いた仮定のもとで届く)中間の主張が、どれもすべての経路が通る主張であること。 |
| `route_mem_blockedBy_iff` | 経路の要約の `blockedBy` に返すのは、ちょうど `Blocking`:結論に届かず、結論に関わる資料の主張で、役割が前提でも仮定でもなく、資料のどの支えの結論でもないもの。 |
| `routes_conclusions` | 経路の要約は、資料の役割が結論の主張ごとに、入力の順に1つずつ並ぶ。 |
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
| `Modal.Formula.alphaEq_iff` | α同値(`alphaEq`)は、量化子の名前を消した式(`erase`)が等しいこと。 |
| `Modal.holds_alphaEq` | α同値な式は、どのモデル、解釈、世界でも、どちらも成り立つかどちらも成り立たない。 |
| `Modal.holds_instantiate` | 量化子の本体 `A` について、A[n/x] が成り立つのは、x の値を n の値にして A が成り立つとき。 |
| `Modal.holds_update_fresh` | 式に現れない名前の解釈を変えても、式が成り立つかは変わらない。 |
| `Modal.checkDerivation_sound` | 検査に通った導出は、体系のクラスに入るすべての Kripke モデル(定義域一定)、パラメータのすべての解釈、世界の名前のすべての割り当てで、`premise` の葉の式が `@` で成り立ち、解消されていない仮定が成り立てば、結論が成り立つ。 |
| `Modal.checkDerivation_open` | 検査に通った導出には、解消されていない仮定が残らない。 |
| `support_checked_sound` | 検査済みの支えは、体系のクラスに入るどのモデル、パラメータのどの解釈、どの世界 `w` でも、前提の主張の式がすべて `w` で成り立てば、結論の主張の式が `w` で成り立つ(設計資料の目標3の定理)。 |
| `run_eq_argueJson`、`argueJson_eq`、`runBytes_eq` | 標準入力のバイト列から `decodeRequest` → `argue` → `encodeReport`(型の一覧なら `encodeSchemes builtinSchemes`)までを、定義の展開(`rfl`)で固定する。 |

ほかに、`mem_wellFormedErrors_iff`(返す誤りは、ちょうど違反のある誤り)、`ungrounded_nodup`、`unusedClaims_nodup` などの重複なし、`alternatives_length_le`(別の経路は `limit` 個以下)、`argue_errors_eq_nil_iff`(報告の `errors` が空なのは入力が整っているとき、そのときに限る)を証明し、公理の検査に載せている。

証明していないこともある。誤りの文言(`AError.message`)が引数を正しく書き出すことは、証明ではなく `lake test` の表で確かめる。報告(`argue`)は、証明した関数の値をそのまま並べるだけで、ここに判定はない。出力の各配列の順(入力の順)は、定理の外である。
導出の検査で証明していないのは、完全性(正しい導出なら通ること)と、`missingPremises` と誤りの並びが過不足ないこと。どちらも `lake test` と `cases/` で確かめる。
照らし合わせの `proposedArrows`(像の木が提案の支えを使う射)は、計画1の `Tree.usesProposal` をそのまま使う計算で、別の定理はない。型の `label` と `description` は表示のための文で、検査には使わない。

## 実装と証明の整合の保証

信頼するのは、Lean のカーネルとコンパイラ、C のコンパイラ、Lean のランタイム、`Main.lean`(標準入出力の読み書き)、TS の呼び出し側、JSON の読み書き(`CatdocArgue/Json.lean`。catdoc-verified の写しで、証明の対象外)。
そのうえで、次の6点を確かめる。1〜5 は、このリポジトリの CI で落とす。6 は、取り込む側のテストで確かめる。

1. `lake build` が通る。
2. rfl で固定する。`CatdocArgue/Export.lean` に、`run = argueJson`(`run_eq_argueJson`)、`argueJson` の中身(`argueJson_eq`)、`runBytes` の中身(`runBytes_eq`)を、`rfl` で証明した名前付きの定理として置く。3つの定理は `scripts/Axioms.lean` に名前で載り、同じ主張を `example` でもう一度書いてあるので、消したり中身を変えたりすると 3 で落ちる。
3. 公理の検査(`scripts/check-axioms.sh`)。`scripts/Axioms.lean` に並べた定理(上の表の定理と、ほかに足したもの。40 個)について `#print axioms` を取り、`propext`、`Classical.choice`、`Quot.sound` 以外(`sorryAx` を含む)があれば落とす。載っている定理が 40 個より少なくても落とす。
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
              "formula": "(任意。S 式。導出の検査で使う)"}],
  "supports": [{"id": "s1", "premises": ["c1", "c2"], "conclusion": "c3", "discharges": ["c9"], "origin": {…},
                "derivation": {"rule": "diaE", "world": "@", "formula": "G", "fresh": "v", "discharges": ["h1", "h2"],
                               "from": [{"rule": "premise", "world": "@", "formula": "(dia (box G))"}, …]}}],
  "objections": [{"id": "o1", "premises": ["c5"], "target": {"kind": "claim|support", "id": "…"},
                  "conceded": false, "origin": {…}}],
  "replies": [{"id": "r1", "premises": ["c6"], "objection": "o1",
               "aim": {"kind": "premise", "claim": "c5"} | {"kind": "link"} | {"kind": "conclusion"},
               "origin": {…}}],
  "limit": 20,
  "system": "S5",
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
- `system`(導出で使う体系)は `"K"`、`"T"`、`"S4"`、`"S5"` のどれかで、省略すると `"S5"`。ほかの値は読めない入力とする。
- `derivation`(支えの導出)は省略できる。節は `rule`(規則の名前)と、結論(`"world"` と `"formula"`、または `"rel": [w, v]`)を持ち、`from`(前提の部分木の列。既定は `[]`)、`label`、`discharges`、`fresh`、`term` を持てる。深さは 1000 まで。規則の名前が違う、結論の形が違うなどの JSON の形の誤りは読めない入力とする。節の式が読めないことは、その支えの結果に出す。
- 型の一覧だけがほしいときは、入力を `{"request":"schemes"}` にする。このとき、ほかのキーは読まない。`request` がこれ以外の値なら読めない入力とする(`null` は省略と同じ)。

### 出力の形

```json
{"derivations":[{"errors":[],"missingPremises":[],"status":"checked","support":"s1"},
                {"errors":["Step 0.1.1 (sym): rule 'sym' is not available in S4"],"missingPremises":[],"status":"failed","support":"s2"},
                {"errors":[],"missingPremises":[],"status":"unchecked","support":"s3"}],
 "document":{"chokepoints":[{"claim":"c4","conclusion":"c9"}],"circular":["c7"],"conclusionOnlyReplies":["r2"],
             "reached":["c9"],"routes":[{"blockedBy":[],"conclusion":"c9","reached":true,"singleRoute":true}],
             "unansweredObjections":["o3"],"ungrounded":["c5"],
             "unnecessaryPremises":[],"unusedClaims":["c2","c5","c7"]},
 "errors":[],
 "withProposals":{"alternatives":[{"conclusion":"c9","tree":{"from":[{"claim":"c1"}],"support":"s7"}}],
                  "alternativesAtLimit":false,"circular":["c7"],"conclusionOnlyReplies":["r2"],"reached":["c9"],
                  "unansweredObjections":[],"ungrounded":[]},
 "schemeMatches":[{"errors":[],"id":"m1","missingArrows":["derive"],"missingRoles":["assumption"],
                   "proposedArrows":[],"scheme":"reductio","valid":true}]}
```

(実際の出力は1行で、空白を入れない。)

- `errors` が空でなければ、入力が整っていないので検査を進めず、`document`、`withProposals`、`schemeMatches`、`derivations` は `null`。
- `derivations` は支えごとの導出の結果(入力の順。すべての支えについて)。`status` は `checked`(検査済み)、`failed`(この導出は検査を通らなかった)、`unchecked`(導出がない)。`missingPremises` は、`premise` の葉の式のうち支えの前提の主張のどれとも一致しないもの(書かれていない前提の候補。入力の綴りのまま、重なりを除く)。段の位置は、根を `0` とし、`from` の何番目かを `.` でつないだもの(`0.1.0`)。
- `reached` は、見方の中の結論の主張のうち、届くもの。
- `unnecessaryPremises` は、資料の結論ごとに、その結論に関わり(支えの矢印をたどって結論に行き着き)、除いてもなお届く前提。結論に関わらない前提は出さない(それは `unusedClaims` に出る)。
- `unusedClaims` は、論じる側の前提と中間の主張のうち、どの結論にも関わらず、資料の反論と応答が使う主張(前提、攻める先の主張、応答の `aim` の主張)のどれにも関わらないもの(入力の順)。支えをたどって応答の前提に行き着く主張は、使われているとする。
- `routes` は、資料の結論ごとの経路の要約(入力の順)。`reached` は届くか。`singleRoute` は、届き、かつ経路の上にある中間の主張がすべて `chokepoints` に出る(経路が1本)とき `true`。帰謬法の中の主張のように、開いた仮定のもとでしか届かない主張も経路の上に数える。`blockedBy` は、届かない結論に関わる主張のうち、前提でも仮定でもなく、資料のどの支えの結論でもないもの(道をふさいでいる主張)。届く結論では `[]`、届かない結論の `singleRoute` は `false`。届かないのに `blockedBy` が `[]` なら、原因は仮定の解消し忘れか、循環だけの支えである。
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

### 導出の検査の文言

`derivations` の `errors` の文言は、`CatdocArgue/Modal/Derivation.lean` の `DError.message` と `CatdocArgue/Modal/Support.lean` の `SError.message` が決める。`{r}` は規則の名前、`{s}` は体系の名前。上の8行が導出の段の誤り(`DError`)、下の4行が支えと照らした誤り(`SError`)。`lake test` の `readme_derivation_message_table` が1行ずつ突き合わせる。

<!-- derivation-messages:begin -->
| 構成子 | 文言 |
|---|---|
| `ruleNotInSystem p r s` | `Step {p} ({r}): rule '{r}' is not available in {s}` |
| `badShape p r` | `Step {p} ({r}): the premises do not have the form the rule needs` |
| `wrongConclusion p r` | `Step {p} ({r}): the stated conclusion does not follow by this rule` |
| `notFresh p r x` | `Step {p} ({r}): '{x}' must be fresh but occurs elsewhere` |
| `unknownDischarge p r l` | `Step {p} ({r}) discharges '{l}', which is not an assumption above it` |
| `missingField p r f` | `Step {p} ({r}) needs the field '{f}'` |
| `openAssumption l` | `Assumption '{l}' is never discharged` |
| `unreadableFormula p r e` | `Step {p} ({r}): cannot read the formula: {e}` |
| `claimWithoutFormula c` | `Claim '{c}' has no formula` |
| `formulaUnreadable c r` | `Cannot read the formula of claim '{c}': {r}` |
| `wrongFinalConclusion g e` | `The derivation ends at '{g}', expected '{e}'` |
| `premiseNotInSupport p f` | `Step {p} (premise): '{f}' is not a premise of this support` |
<!-- derivation-messages:end -->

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
