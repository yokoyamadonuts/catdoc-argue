import CatdocArgue.Data

/-! # 論証の型

論証の型は小さな多圏である。対象は役割(`SRole`)、射は「入力の役割の列 → 出力の役割」(`SArrow`)で、
射は途中で置いた仮定の役割を解消できる(帰謬法の「A と仮定する」など)。

型はデータとして持つ。型を足しても、証明は書き換えない。型ごとの定理は作らず、組み込みの型の整い方は
`decide` で確かめる(`Schemes/Builtin.lean`)。 -/

namespace CatdocArgue

/-- 型の役割。`role` は、対応させる主張の役割の制約(`some .supposition` なら、主張の役割が仮定でなければならない)。 -/
structure SRole where
  id : String
  label : String
  role : Option Role
  deriving Repr, DecidableEq

/-- 型の射:入力の役割の列 `premises` → 出力の役割 `conclusion`。`discharges` は、この射が解消する役割。 -/
structure SArrow where
  id : String
  label : String
  premises : List String
  conclusion : String
  discharges : List String
  deriving Repr, DecidableEq

structure Scheme where
  id : String
  name : String
  description : String
  roles : List SRole
  arrows : List SArrow
  deriving Repr, DecidableEq

/-- 射が指す役割:入力、出力、解消する役割。 -/
def SArrow.roleRefs (f : SArrow) : List String := f.premises ++ [f.conclusion] ++ f.discharges

/-- 射の端点の役割:入力と出力。 -/
def SArrow.endpoints (f : SArrow) : List String := f.premises ++ [f.conclusion]

namespace Scheme

def roleIds (s : Scheme) : List String := s.roles.map (·.id)
def arrowIds (s : Scheme) : List String := s.arrows.map (·.id)

/-- 役割 `r` の主張の役割の制約(ID が一致する最初の役割のもの)。 -/
def roleConstraint (s : Scheme) (r : String) : Option Role :=
  (s.roles.find? (·.id = r)).bind (·.role)

/-- ID が `f` の射(最初のもの)。 -/
def arrowById (s : Scheme) (f : String) : Option SArrow := s.arrows.find? (·.id = f)

/-- 整った型:
1. 役割の ID が重複しない。
2. 射の ID が重複しない。
3. 射の入力、出力、解消する役割は、型の役割。
4. 射が解消する役割は、制約が仮定(`supposition`)。 -/
def WellFormed (s : Scheme) : Prop :=
  s.roleIds.Nodup ∧ s.arrowIds.Nodup ∧
  (∀ f ∈ s.arrows, ∀ r ∈ f.roleRefs, r ∈ s.roleIds) ∧
  (∀ f ∈ s.arrows, ∀ d ∈ f.discharges, ∀ r ∈ s.roles, r.id = d → r.role = some .supposition)

instance (s : Scheme) : Decidable s.WellFormed := by
  unfold WellFormed; exact inferInstance

def wellFormed (s : Scheme) : Bool := decide s.WellFormed

theorem wellFormed_iff (s : Scheme) : s.wellFormed = true ↔ s.WellFormed := by
  simp [wellFormed]

end Scheme
end CatdocArgue
