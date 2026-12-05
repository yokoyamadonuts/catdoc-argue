/-! # 入力のデータの型

論文の論証を、主張(`Claim`)、支え(`Support`)、反論(`Objection`)、応答(`Reply`)で表す。
証明しやすいように、`List` と `String` だけで作る。主張、支え、反論、応答は ID(文字列)で指し合う。 -/

namespace CatdocArgue

/-- 主張の役割。`supposition` は、論文が主張せずに置くもの(帰謬法の仮定、場合分け、思考実験の設定)。 -/
inductive Role
  | premise
  | conclusion
  | intermediate
  | supposition
  deriving Repr, DecidableEq

/-- 主張の話し手。反論の前提は反論者の主張である。 -/
inductive Speaker
  | author
  | objector
  deriving Repr, DecidableEq

/-- 出どころ。論文に書かれたもの(原文の位置つき)か、AI が提案したもの(理由つき)。 -/
inductive Origin
  | paper (location : String)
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
  speaker : Speaker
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
  deriving Repr, DecidableEq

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

structure Argument where
  claims : List Claim
  supports : List Support
  objections : List Objection
  replies : List Reply
  limit : Nat
  deriving Repr, DecidableEq

def Origin.isPaper : Origin → Bool
  | .paper _ => true
  | .proposed _ => false

end CatdocArgue
