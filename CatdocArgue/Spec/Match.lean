import CatdocArgue.Spec.Image
import CatdocArgue.Schemes.Builtin

/-! # 論証の型との照らし合わせの定義

対応 `m` は、型の役割を資料の主張に(`roles`)、型の射を資料の支えの木に(`arrows`)対応させる。
`MatchLaws a m` は、対応させた部分が、生成元(型の役割と射)の上で多圏の関手の条件を満たすことをいう:

1. 型がある(組み込みの型の ID)。
2. 対応させた役割と射は、型にある。
3. 役割の像の主張があり、役割の制約(`supposition` など)を満たす。
4. 対応させた射の入力と出力の役割は、すべて対応させてある。
5. 射の像の木は、入力の像から出力の像への像(`ImageOK`)で、射が解消する役割のうち対応させたものの像は、
   木のどれかの節の支えが解消する(`Tree.discharged`)。解消する役割を対応させていないこと(仮定を明示しない
   帰謬法など)は誤りではなく、欠けている役割として返す。

対応させていない役割と射は誤りではなく、「型から見て欠けている部分」として返す(`Verify/Match.lean`)。 -/

namespace CatdocArgue

/-- ID が `c` の主張(最初のもの)。 -/
def Argument.claimById (a : Argument) (c : String) : Option Claim := a.claims.find? (·.id = c)

namespace SchemeMatch

/-- 対応させた役割の ID。 -/
def roleKeys (m : SchemeMatch) : List String := m.roles.map (·.1)
/-- 対応させた射の ID。 -/
def arrowKeys (m : SchemeMatch) : List String := m.arrows.map (·.1)

/-- 役割 `r` の像の主張(最初の対応)。対応させていなければ空文字列(像を使うのは、射の役割がすべて
対応させてあるときだけ)。 -/
def img (m : SchemeMatch) (r : String) : String := ((m.roles.find? (·.1 = r)).map (·.2)).getD ""

/-- 射 `f` の入力の像。 -/
def inputs (m : SchemeMatch) (f : SArrow) : List String := f.premises.map m.img
/-- 射 `f` の出力の像。 -/
def output (m : SchemeMatch) (f : SArrow) : String := m.img f.conclusion

end SchemeMatch

/-- 対応 `m` が、生成元の上で多圏の関手の条件を満たす(上の 1〜5)。 -/
def MatchLaws (a : Argument) (m : SchemeMatch) : Prop :=
  ∃ s, findScheme m.scheme = some s ∧
    (∀ r ∈ m.roleKeys, r ∈ s.roleIds) ∧
    (∀ f ∈ m.arrowKeys, f ∈ s.arrowIds) ∧
    (∀ p ∈ m.roles, ∃ cl, a.claimById p.2 = some cl ∧ ∀ k, s.roleConstraint p.1 = some k → cl.role = k) ∧
    (∀ p ∈ m.arrows, ∀ f, s.arrowById p.1 = some f →
      (∀ r ∈ f.endpoints, r ∈ m.roleKeys) ∧
      ImageOK a (m.inputs f) (m.output f) p.2 ∧
      ∀ d ∈ f.discharges, d ∈ m.roleKeys → m.img d ∈ p.2.discharged a)

/-- 誤り `e` が指す違反が、対応 `m` にある。 -/
def MatchViolates (a : Argument) (m : SchemeMatch) : MError → Prop
  | .unknownScheme i sc => i = m.id ∧ sc = m.scheme ∧ findScheme sc = none
  | .unknownRole i sc r => i = m.id ∧ r ∈ m.roleKeys ∧
    ∃ s, findScheme m.scheme = some s ∧ s.id = sc ∧ r ∉ s.roleIds
  | .unknownArrow i sc f => i = m.id ∧ f ∈ m.arrowKeys ∧
    ∃ s, findScheme m.scheme = some s ∧ s.id = sc ∧ f ∉ s.arrowIds
  | .roleUndefinedClaim i r c => i = m.id ∧ (r, c) ∈ m.roles ∧ a.claimById c = none
  | .roleWrongKind i r c k => i = m.id ∧ (r, c) ∈ m.roles ∧
    (∃ s, findScheme m.scheme = some s ∧ s.roleConstraint r = some k) ∧
    ∃ cl, a.claimById c = some cl ∧ cl.role ≠ k
  | .arrowRoleUnmapped i f r => i = m.id ∧ f ∈ m.arrowKeys ∧
    ∃ s sa, findScheme m.scheme = some s ∧ s.arrowById f = some sa ∧ r ∈ sa.endpoints ∧ r ∉ m.roleKeys
  | .arrowImage i f _ => i = m.id ∧ ∃ t, (f, t) ∈ m.arrows ∧
    ∃ s sa, findScheme m.scheme = some s ∧ s.arrowById f = some sa ∧
      ¬ ImageOK a (m.inputs sa) (m.output sa) t
  | .arrowMissingDischarge i f c => i = m.id ∧ ∃ t, (f, t) ∈ m.arrows ∧
    ∃ s sa, findScheme m.scheme = some s ∧ s.arrowById f = some sa ∧
      ∃ d ∈ sa.discharges, d ∈ m.roleKeys ∧ m.img d = c ∧ c ∉ t.discharged a

end CatdocArgue
