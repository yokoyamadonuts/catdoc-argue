/-! # 様相述語論理の式

式は locally nameless で持つ。量化子が束縛する変数は番号(`Term.bvar`、内側から 0, 1, …)で、
それ以外の名前(パラメータ)は `Term.name` で表す。量化子の `hint` は書き出しのときに使う名前で、
式の意味にも一致(`alphaEq`)にも関わらない。束縛変数が番号なので、代入(`instantiate`)で変数が捕獲されることはない。 -/

namespace CatdocArgue.Modal

inductive Term
  | bvar (i : Nat)
  | name (n : String)
  deriving Repr, DecidableEq

inductive Formula
  | atom (p : String) (args : List Term)
  | bot
  | and (a b : Formula)
  | or (a b : Formula)
  | imp (a b : Formula)
  | all (hint : String) (a : Formula)
  | ex (hint : String) (a : Formula)
  | box (a : Formula)
  | dia (a : Formula)
  deriving Repr, DecidableEq

namespace Formula

/-- ¬A は A → ⊥。 -/
def neg (a : Formula) : Formula := .imp a .bot

/-- 量化子の `hint` を消す。α同値は `erase` の一致である(`alphaEq_iff`)。 -/
def erase : Formula → Formula
  | .atom p args => .atom p args
  | .bot => .bot
  | .and a b => .and a.erase b.erase
  | .or a b => .or a.erase b.erase
  | .imp a b => .imp a.erase b.erase
  | .all _ a => .all "" a.erase
  | .ex _ a => .ex "" a.erase
  | .box a => .box a.erase
  | .dia a => .dia a.erase

/-- α同値:`hint` を無視して比べる。 -/
def alphaEq : Formula → Formula → Bool
  | .atom p args, .atom q brgs => p == q && args == brgs
  | .bot, .bot => true
  | .and a b, .and c d => a.alphaEq c && b.alphaEq d
  | .or a b, .or c d => a.alphaEq c && b.alphaEq d
  | .imp a b, .imp c d => a.alphaEq c && b.alphaEq d
  | .all _ a, .all _ c => a.alphaEq c
  | .ex _ a, .ex _ c => a.alphaEq c
  | .box a, .box c => a.alphaEq c
  | .dia a, .dia c => a.alphaEq c
  | _, _ => false

theorem alphaEq_iff (a b : Formula) : a.alphaEq b = true ↔ a.erase = b.erase := by
  induction a generalizing b with
  | atom p args => cases b <;> simp [alphaEq, erase]
  | bot => cases b <;> simp [alphaEq, erase]
  | and a1 a2 ih1 ih2 => cases b <;> simp [alphaEq, erase, ih1, ih2]
  | or a1 a2 ih1 ih2 => cases b <;> simp [alphaEq, erase, ih1, ih2]
  | imp a1 a2 ih1 ih2 => cases b <;> simp [alphaEq, erase, ih1, ih2]
  | all h a ih => cases b <;> simp [alphaEq, erase, ih]
  | ex h a ih => cases b <;> simp [alphaEq, erase, ih]
  | box a ih => cases b <;> simp [alphaEq, erase, ih]
  | dia a ih => cases b <;> simp [alphaEq, erase, ih]

/-- 束縛変数 `k` を名前 `n` に置き換え、`k` より外の束縛変数の番号を1つ詰める(量化子を1つ外したときの形)。 -/
def _root_.CatdocArgue.Modal.Term.openAt (k : Nat) (n : String) : Term → Term
  | .bvar i => if i = k then .name n else if k < i then .bvar (i - 1) else .bvar i
  | .name m => .name m

def openAt (k : Nat) (n : String) : Formula → Formula
  | .atom p args => .atom p (args.map (Term.openAt k n))
  | .bot => .bot
  | .and a b => .and (a.openAt k n) (b.openAt k n)
  | .or a b => .or (a.openAt k n) (b.openAt k n)
  | .imp a b => .imp (a.openAt k n) (b.openAt k n)
  | .all h a => .all h (a.openAt (k + 1) n)
  | .ex h a => .ex h (a.openAt (k + 1) n)
  | .box a => .box (a.openAt k n)
  | .dia a => .dia (a.openAt k n)

/-- 量化子の本体の束縛変数 0 を名前 `n` に置き換える。`(all x a)` の `a` に使うと、A[n/x] になる。 -/
def instantiate (a : Formula) (n : String) : Formula := a.openAt 0 n

def _root_.CatdocArgue.Modal.Term.names : Term → List String
  | .bvar _ => []
  | .name n => [n]

/-- 式に現れるパラメータの名前(述語の名前は含まない)。 -/
def names : Formula → List String
  | .atom _ args => args.flatMap Term.names
  | .bot => []
  | .and a b | .or a b | .imp a b => a.names ++ b.names
  | .all _ a | .ex _ a | .box a | .dia a => a.names

/-- 量化子 `k` 個の下で、外に出ている束縛変数がない。 -/
def ClosedAt : Nat → Formula → Prop
  | k, .atom _ args => ∀ t ∈ args, ∀ i, t = .bvar i → i < k
  | _, .bot => True
  | k, .and a b | k, .or a b | k, .imp a b => a.ClosedAt k ∧ b.ClosedAt k
  | k, .all _ a | k, .ex _ a => a.ClosedAt (k + 1)
  | k, .box a | k, .dia a => a.ClosedAt k

/-- 量化子の外に束縛変数がない。 -/
def Closed (a : Formula) : Prop := a.ClosedAt 0

theorem names_erase (a : Formula) : a.erase.names = a.names := by
  induction a <;> simp_all [erase, names]

end Formula

end CatdocArgue.Modal
