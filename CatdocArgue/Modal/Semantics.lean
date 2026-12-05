import CatdocArgue.Modal.Formula

/-! # 定義域一定の Kripke 意味論

モデルは、世界の集まり `W`、到達関係 `R`、定義域 `D`(世界によらず一定)、述語の解釈 `P` からなる。
体系(`System`)の違いは、到達関係の条件だけである。 -/

namespace CatdocArgue.Modal

inductive System
  | K
  | T
  | S4
  | S5
  deriving Repr, DecidableEq

def System.name : System → String
  | .K => "K"
  | .T => "T"
  | .S4 => "S4"
  | .S5 => "S5"

structure Model where
  W : Type
  R : W → W → Prop
  D : Type
  inhabited : Nonempty D
  P : String → W → List D → Prop

def Model.Reflexive (M : Model) : Prop := ∀ w, M.R w w
def Model.Transitive (M : Model) : Prop := ∀ w v u, M.R w v → M.R v u → M.R w u
def Model.Symmetric (M : Model) : Prop := ∀ w v, M.R w v → M.R v w

/-- K:条件なし。T:反射律。S4:反射律と推移律。S5:反射律、推移律、対称律。 -/
def Model.InClass (M : Model) : System → Prop
  | .K => True
  | .T => M.Reflexive
  | .S4 => M.Reflexive ∧ M.Transitive
  | .S5 => M.Reflexive ∧ M.Transitive ∧ M.Symmetric

/-- 名前 `n` の値だけを `x` に変える(Mathlib の `Function.update` に当たるもの)。 -/
def update {α : Type} (f : String → α) (n : String) (x : α) : String → α :=
  fun m => if m = n then x else f m

/-- 列の `i` 番目。なければ `d`。 -/
def nth {α : Type} : List α → Nat → α → α
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, i + 1, d => nth xs i d

/-- 列の `k` 番目に `x` を差し込む。 -/
def insertAt {α : Type} : Nat → α → List α → List α
  | 0, x, l => x :: l
  | _ + 1, x, [] => [x]
  | k + 1, x, y :: l => y :: insertAt k x l

/-- 項の値。`ι` はパラメータの解釈、`env` は束縛変数の値(内側から)。外に出た束縛変数は定義域のどれか1つの値。 -/
noncomputable def Term.eval (M : Model) (ι : String → M.D) (env : List M.D) : Term → M.D
  | .bvar i => nth env i (Classical.choice M.inhabited)
  | .name n => ι n

/-- 世界 `w` で式が成り立つ。量化子の範囲は世界によらず `M.D`。 -/
def Holds (M : Model) (ι : String → M.D) : List M.D → M.W → Formula → Prop
  | env, w, .atom p args => M.P p w (args.map (Term.eval M ι env))
  | _, _, .bot => False
  | env, w, .and a b => Holds M ι env w a ∧ Holds M ι env w b
  | env, w, .or a b => Holds M ι env w a ∨ Holds M ι env w b
  | env, w, .imp a b => Holds M ι env w a → Holds M ι env w b
  | env, w, .all _ a => ∀ d : M.D, Holds M ι (d :: env) w a
  | env, w, .ex _ a => ∃ d : M.D, Holds M ι (d :: env) w a
  | env, w, .box a => ∀ v, M.R w v → Holds M ι env v a
  | env, w, .dia a => ∃ v, M.R w v ∧ Holds M ι env v a

end CatdocArgue.Modal
