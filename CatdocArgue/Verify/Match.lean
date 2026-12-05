import CatdocArgue.Spec.Match
import CatdocArgue.Verify.Image

/-! # 照らし合わせの検査(計算)

`matchErrors a m` は、型がなければ `unknownScheme` だけを返す。型があれば、役割の対応の誤りを `roles` の順に、
次に射の対応の誤りを `arrows` の順に並べる(入力の JSON のオブジェクトはキーの辞書順に読むので、
`roles` と `arrows` の順は ID の辞書順)。射の誤りは、型にない射、対応させていない入力と出力の役割
(射の入力、出力の順。これがあれば像は検査しない)、像の誤り(`imageErrors` の順)、対応させた役割のうち
解消していないもの(射の解消の順)。同じ誤りは1回。
定義どおりであることは `Proofs/Match.lean` で証明する。 -/

namespace CatdocArgue

/-- 役割 `r` を主張 `c` に対応させたことの誤り。 -/
def roleErrorsOf (a : Argument) (m : SchemeMatch) (s : Scheme) (r c : String) : List MError :=
  if r ∉ s.roleIds then [.unknownRole m.id s.id r]
  else match a.claimById c with
    | none => [.roleUndefinedClaim m.id r c]
    | some cl => match s.roleConstraint r with
      | some k => if cl.role = k then [] else [.roleWrongKind m.id r c k]
      | none => []

/-- 射 `f` の像が型の射 `sa` の像であることの誤り(射の役割がすべて対応させてあるとき)。 -/
def arrowImageErrors (a : Argument) (m : SchemeMatch) (f : String) (sa : SArrow) (t : Tree) :
    List MError :=
  (imageErrors a (m.inputs sa) (m.output sa) t).map (.arrowImage m.id f) ++
  (((sa.discharges.filter (· ∈ m.roleKeys)).map m.img).filter (· ∉ t.discharged a)).map
    (.arrowMissingDischarge m.id f)

/-- 射 `f` を木 `t` に対応させたことの誤り。 -/
def arrowErrorsOf (a : Argument) (m : SchemeMatch) (s : Scheme) (f : String) (t : Tree) : List MError :=
  match s.arrowById f with
  | none => [.unknownArrow m.id s.id f]
  | some sa =>
    match sa.endpoints.filter (· ∉ m.roleKeys) with
    | [] => arrowImageErrors a m f sa t
    | us => us.map (.arrowRoleUnmapped m.id f)

/-- 対応 `m` の誤りの一覧(同じ誤りは1回)。 -/
def matchErrors (a : Argument) (m : SchemeMatch) : List MError :=
  (match findScheme m.scheme with
   | none => [MError.unknownScheme m.id m.scheme]
   | some s =>
     (m.roles.flatMap fun (p : String × String) => roleErrorsOf a m s p.1 p.2) ++
     (m.arrows.flatMap fun (p : String × Tree) => arrowErrorsOf a m s p.1 p.2)).eraseDups

/-- 型の役割のうち、対応させていないもの(型の定義の順)。 -/
def missingRoles (s : Scheme) (m : SchemeMatch) : List String :=
  (s.roles.map (·.id)).filter (· ∉ m.roles.map (·.1))

/-- 型の射のうち、対応させていないもの(型の定義の順)。 -/
def missingArrows (s : Scheme) (m : SchemeMatch) : List String :=
  (s.arrows.map (·.id)).filter (· ∉ m.arrows.map (·.1))

/-- 像の木に AI の提案の支えを使う射(`arrows` の順)。 -/
def proposedArrows (a : Argument) (m : SchemeMatch) : List String :=
  (m.arrows.filter fun p => p.2.usesProposal a).map (·.1)

end CatdocArgue
