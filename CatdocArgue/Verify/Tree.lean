import CatdocArgue.Spec.Tree
import CatdocArgue.Verify.Findings

/-! # 提案を使う別の経路の列挙

結論ごとに、上から木を作る。主張 `c` を作るとき、道の上にある主張の列を持ち、`c` がその列にあれば作らない。
葉(前提か仮定)と、結論が `c` の各支えの節を、入力の順に試す。道の長さは支えの数で抑えられるので、
`(支えの数) + 1` を fuel にした構造的な再帰で止まる。道の上の支えで解消できない仮定は葉にしないので、
作る木は、どれも最後に仮定がすべて解消されている。

列挙は遅延リスト(`LList`)で行い、`limit` 本に達したら、それ以上作らない。 -/

namespace CatdocArgue

/-- 遅延リスト。残りは、呼ばれたときに計算する。 -/
inductive LList (α : Type) where
  | nil
  | cons (x : α) (rest : Unit → LList α)

namespace LList

def toList {α} : LList α → List α
  | nil => []
  | cons x r => x :: (r ()).toList

def ofList {α} : List α → LList α
  | [] => nil
  | x :: xs => cons x fun _ => ofList xs

def append {α} : LList α → (Unit → LList α) → LList α
  | nil, m => m ()
  | cons x r, m => cons x fun _ => (r ()).append m

def bind {α β} : LList α → (α → LList β) → LList β
  | nil, _ => nil
  | cons x r, f => (f x).append fun _ => (r ()).bind f

/-- 正格なリストの各要素から遅延リストを作って、つなぐ。 -/
def flatMapList {α β} (f : α → LList β) : List α → LList β
  | [] => nil
  | x :: xs => (f x).append fun _ => flatMapList f xs

def map {α β} (f : α → β) : LList α → LList β
  | nil => nil
  | cons x r => cons (f x) fun _ => (r ()).map f

def filter {α} (p : α → Bool) : LList α → LList α
  | nil => nil
  | cons x r => if p x then cons x (fun _ => (r ()).filter p) else (r ()).filter p

/-- 重複を除いて、先頭から `n` 個まで取る(`acc` はすでに取ったもの)。`n` 個に達したら、残りを計算しない。 -/
def takeDistinct {α} [DecidableEq α] (n : Nat) : List α → LList α → List α
  | acc, nil => acc
  | acc, cons x r =>
    if n ≤ acc.length then acc
    else if x ∈ acc then takeDistinct n acc (r ())
    else if n ≤ acc.length + 1 then acc ++ [x]
    else takeDistinct n (acc ++ [x]) (r ())

end LList

namespace Argument

/-- 葉にした `c` と、その開いた仮定。仮定の葉は、上の支えで解消できるもの(`D` にあるもの)だけ作る。 -/
def leaves (a : Argument) (D : List String) (c : String) : List (Tree × List String) :=
  ((a.claimsIn .withProposals).filter (·.id = c)).flatMap fun cl =>
    (if cl.role = .premise then [(Tree.leaf c, [])] else []) ++
    (if cl.role = .supposition ∧ c ∈ D then [(Tree.leaf c, [c])] else [])

/-- 前提の列 `ps` について、前提ごとに `e p` の木を選ぶすべての選び方(子の列と、子の開いた仮定の列)。 -/
def kidsOf (e : String → LList (Tree × List String)) :
    List String → LList (List Tree × List (List String))
  | [] => .cons ([], []) fun _ => .nil
  | p :: ps => (e p).bind fun (k, Γ) => (kidsOf e ps).map fun (ks, Γs) => (k :: ks, Γ :: Γs)

/-- 高さ `n` 以下で、道 `path` の下で `c` に至る木と、その開いた仮定。開いた仮定は、道の上の支えで
解消できるもの(`D`)の中にあるものだけ作る(解消できない仮定を含む木は、最後に閉じないので作らない)。 -/
def enum (a : Argument) : Nat → List String → List String → String → LList (Tree × List String)
  | 0, _, _, _ => .nil
  | n + 1, path, D, c =>
    if c ∈ path then .nil
    else (LList.ofList (a.leaves D c)).append fun _ =>
      LList.flatMapList (fun s =>
        (kidsOf (a.enum n (c :: path) (s.discharges ++ D)) s.premises).map fun (ks, Γs) =>
          (Tree.node s.id ks, Γs.flatten.filter (· ∉ s.discharges)))
        ((a.supportsIn .withProposals).filter (·.conclusion = c))

/-- 列挙の高さの上限。 -/
def treeFuel (a : Argument) : Nat := (a.supportsIn .withProposals).length + 1

/-- 提案を使う別の経路を、結論の入力順、同じ結論の中では列挙の順に並べたもの(遅延)。 -/
def alternativeStream (a : Argument) : LList (String × Tree) :=
  LList.flatMapList (fun c =>
    ((a.enum a.treeFuel [] [] c).filter fun (t, _) => t.usesProposal a).map fun (t, _) => (c, t))
    (a.idsWithRole .withProposals .conclusion)

end Argument

/-- 提案を使う別の経路(長さは `a.limit` 以下、重複なし)。 -/
def alternatives (a : Argument) : List (String × Tree) :=
  LList.takeDistinct a.limit [] a.alternativeStream

end CatdocArgue
