import CatdocArgue

/-! `scripts/check-axioms.sh` がこのファイルを `lake env lean` で走らせ、`#print axioms` の出力を調べる。
ライブラリ(`CatdocArgue`)の外に置き、`lake build` はこれに依存しない。 -/

-- 入力の整い方(Task 2)
#print axioms CatdocArgue.wellFormedErrors_eq_nil_iff
#print axioms CatdocArgue.wellFormedErrors_sound
#print axioms CatdocArgue.violates_not_wellFormed
-- 届くこと(Task 3)
#print axioms CatdocArgue.mem_reachSet_iff
#print axioms CatdocArgue.reached_iff
-- 構造の抜け漏れ(Task 4、Task 5)
#print axioms CatdocArgue.mem_ungrounded_iff
#print axioms CatdocArgue.mem_circular_iff
#print axioms CatdocArgue.mem_unanswered_iff
#print axioms CatdocArgue.mem_conclusionOnly_iff
#print axioms CatdocArgue.mem_unnecessaryPremises_iff
#print axioms CatdocArgue.mem_chokepoints_iff
-- 別の経路(Task 6)
#print axioms CatdocArgue.alternatives_sound
#print axioms CatdocArgue.alternatives_complete
#print axioms CatdocArgue.alternatives_nodup
-- 書き出しの入口の固定(rfl)。消したり名前を変えたりすると、ここで落ちる。
#print axioms CatdocArgue.run_eq_argueJson
#print axioms CatdocArgue.argueJson_eq
#print axioms CatdocArgue.runBytes_eq
-- 計画の 17 個に足したもの
#print axioms CatdocArgue.mem_wellFormedErrors_iff
#print axioms CatdocArgue.ungrounded_nodup
#print axioms CatdocArgue.circular_nodup
#print axioms CatdocArgue.unanswered_nodup
#print axioms CatdocArgue.conclusionOnly_nodup
#print axioms CatdocArgue.alternatives_length_le
#print axioms CatdocArgue.argue_errors_eq_nil_iff
-- 計画2:論証の型(Task 1)
#print axioms CatdocArgue.Scheme.wellFormed_iff
#print axioms CatdocArgue.builtinSchemes_wellFormed
#print axioms CatdocArgue.builtinSchemes_ids_nodup
-- 計画2:像の木と接ぎ合わせ(Task 2)
#print axioms CatdocArgue.imageErrors_eq_nil_iff
#print axioms CatdocArgue.image_graft
-- 計画2:照らし合わせ(Task 3)
#print axioms CatdocArgue.matchErrors_eq_nil_iff
#print axioms CatdocArgue.matchErrors_sound
#print axioms CatdocArgue.mem_missingRoles_iff
#print axioms CatdocArgue.mem_missingArrows_iff
-- 計画3:様相述語論理の導出の検査(Task 1、2、4)
#print axioms CatdocArgue.Modal.Formula.alphaEq_iff
#print axioms CatdocArgue.Modal.holds_alphaEq
#print axioms CatdocArgue.Modal.holds_instantiate
#print axioms CatdocArgue.Modal.holds_update_fresh
#print axioms CatdocArgue.Modal.checkDerivation_sound
#print axioms CatdocArgue.Modal.checkDerivation_open
-- 計画3:支えの導出(Task 5)
#print axioms CatdocArgue.support_checked_sound
-- 計画4:関わる、どこにも使われない主張(Task 1)、結論ごとの経路の要約(Task 2)
#print axioms CatdocArgue.relevant_iff
#print axioms CatdocArgue.mem_unusedClaims_iff
#print axioms CatdocArgue.unusedClaims_nodup
#print axioms CatdocArgue.route_reached_iff
#print axioms CatdocArgue.route_singleRoute_iff
#print axioms CatdocArgue.route_mem_blockedBy_iff
#print axioms CatdocArgue.routes_conclusions

/-! 3つの固定の主張を、ライブラリの外でもう一度書く。ここの `example` は、定理の型とこの主張が
定義の展開で一致するかを型検査する。`runBytes` とその定理を一緒に書き換えても、中身が変われば
ここで落ちる(`lean` が失敗すると `scripts/check-axioms.sh` も落ちる)。 -/

open CatdocArgue in
example : run = argueJson := run_eq_argueJson

open CatdocArgue in
example : argueJson = fun s =>
    match decodeRequest s with
    | .ok (.check a) => encodeReport (argue a)
    | .ok .schemes => encodeSchemes builtinSchemes
    | .error e => encodeError e := argueJson_eq

open CatdocArgue in
example : runBytes = fun b =>
    match String.fromUTF8? b with
    | some s => argueJson s
    | none => encodeError "stdin is not valid UTF-8" := runBytes_eq
