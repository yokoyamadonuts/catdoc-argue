import CatdocArgue.Modal.Derivation

/-! # 入力のデータの型

資料の論証を、主張(`Claim`)、支え(`Support`)、反論(`Objection`)、応答(`Reply`)で表す。
証明しやすいように、`List` と `String` だけで作る。主張、支え、反論、応答は ID(文字列)で指し合う。 -/

namespace CatdocArgue

/-- 主張の役割。`supposition` は、資料が主張せずに置くもの(帰謬法の仮定、場合分け、思考実験の設定)。 -/
inductive Role
  | premise
  | conclusion
  | intermediate
  | supposition
  deriving Repr, DecidableEq

/-- 主張の立場。資料が論じる側(`proponent`)か、それに反対する側(`opponent`)。反論の前提は反対する側の主張である。 -/
inductive Side
  | proponent
  | opponent
  deriving Repr, DecidableEq

/-- 出どころ。資料に書かれたもの(原文の位置つき)か、AI が提案したもの(理由つき)。 -/
inductive Origin
  | document (location : String)
  | proposed (reason : String)
  deriving Repr, DecidableEq

/-- 反論が攻める先。主張か支え。 -/
inductive Target
  | claim (id : String)
  | support (id : String)
  deriving Repr, DecidableEq

/-- 応答が攻める先。反論の前提の1つ、反論のつながり、反論の結論のどれか。 -/
inductive Aim
  | premise (claim : String)
  | link
  | conclusion
  deriving Repr, DecidableEq

structure Claim where
  id : String
  text : String
  role : Role
  side : Side
  /-- 話し手の名前(議事録の発言者など)。検査には使わない。 -/
  speaker : Option String
  origin : Origin
  formula : Option String
  deriving Repr, DecidableEq

/-- 支え:前提の主張の列 → 結論の主張。`discharges` は、この支えで解消する仮定。 -/
structure Support where
  id : String
  premises : List String
  conclusion : String
  discharges : List String
  origin : Origin
  /-- 様相述語論理の導出(計画3)。式は入力の綴りのまま持ち、検査のときに読む。 -/
  derivation : Option Modal.DNode := none
  deriving DecidableEq

structure Objection where
  id : String
  premises : List String
  target : Target
  conceded : Bool
  origin : Origin
  deriving Repr, DecidableEq

structure Reply where
  id : String
  premises : List String
  objection : String
  aim : Aim
  origin : Origin
  deriving Repr, DecidableEq

/-- 支えの木。葉は主張、節は支えで、節の子は支えの前提に順に対応する。多圏の射の合成を書き下したもの。 -/
inductive Tree
  | leaf (claim : String)
  | node (support : String) (kids : List Tree)

mutual
def Tree.decEq : (s t : Tree) → Decidable (s = t)
  | .leaf a, .leaf b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
  | .leaf _, .node _ _ => isFalse (fun e => by cases e)
  | .node _ _, .leaf _ => isFalse (fun e => by cases e)
  | .node a ks, .node b ls =>
    if h : a = b then
      match Tree.decEqList ks ls with
      | isTrue h' => isTrue (by subst h; subst h'; rfl)
      | isFalse h' => isFalse (fun e => by cases e; exact h' rfl)
    else isFalse (fun e => by cases e; exact h rfl)
def Tree.decEqList : (ks ls : List Tree) → Decidable (ks = ls)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (fun e => by cases e)
  | _ :: _, [] => isFalse (fun e => by cases e)
  | k :: ks, l :: ls =>
    match Tree.decEq k l, Tree.decEqList ks ls with
    | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
    | isFalse h1, _ => isFalse (fun e => by cases e; exact h1 rfl)
    | _, isFalse h2 => isFalse (fun e => by cases e; exact h2 rfl)
end

instance : DecidableEq Tree := Tree.decEq

/-- 論証の型との対応:型の役割 → 主張(`roles`)、型の射 → 支えの木(`arrows`)。どちらも一部だけでよい。 -/
structure SchemeMatch where
  id : String
  scheme : String
  roles : List (String × String)
  arrows : List (String × Tree)
  deriving DecidableEq

structure Argument where
  claims : List Claim
  supports : List Support
  objections : List Objection
  replies : List Reply
  limit : Nat
  /-- 論証の型との対応(計画2)。 -/
  schemeMatches : List SchemeMatch := []
  /-- 導出で使う体系(計画3)。既定は S5。 -/
  system : Modal.System := .S5
  deriving DecidableEq

/-- 役割の名前(入力の JSON の値と同じ綴り)。 -/
def Role.name : Role → String
  | .premise => "premise"
  | .conclusion => "conclusion"
  | .intermediate => "intermediate"
  | .supposition => "supposition"

def Origin.isDocument : Origin → Bool
  | .document _ => true
  | .proposed _ => false

end CatdocArgue
