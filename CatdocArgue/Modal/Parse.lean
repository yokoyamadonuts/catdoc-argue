import CatdocArgue.Modal.Formula

/-! # 式の読み書き(S 式)

| 書き方 | 意味 |
|---|---|
| `(P a b)`、`P` | 述語 `P` の原子式(引数は名前。引数なしもよい) |
| `bot` | ⊥ |
| `(not A)` | ¬A(`A → ⊥`) |
| `(and A B)`、`(or A B)`、`(imp A B)` | ∧、∨、→ |
| `(forall x A)`、`(exists x A)` | ∀x A、∃x A |
| `(box A)`、`(dia A)` | □A、◇A |

予約語(`reserved`)は名前に使えない。量化子の下の名前は、いちばん内側の同じ名前の量化子が束縛する。
字句は、空白と括弧のほかはすべて名前の文字とする。 -/

namespace CatdocArgue.Modal

def reserved : List String := ["not", "and", "or", "imp", "forall", "exists", "box", "dia", "bot"]

inductive Tok
  | lp
  | rp
  | sym (s : String)
  deriving Repr, DecidableEq

private def flush (acc : String) (rest : List Tok) : List Tok :=
  if acc.isEmpty then rest else .sym acc :: rest

/-- 字句に分ける。`acc` は読みかけの名前。 -/
def tokenize : List Char → String → List Tok
  | [], acc => flush acc []
  | c :: cs, acc =>
    if c = '(' then flush acc (.lp :: tokenize cs "")
    else if c = ')' then flush acc (.rp :: tokenize cs "")
    else if c.isWhitespace then flush acc (tokenize cs "")
    else tokenize cs (acc.push c)

private abbrev P (α : Type) := Except String α

private def close : List Tok → P (List Tok)
  | .rp :: rest => .ok rest
  | [] => .error "missing ')'"
  | _ => .error "expected ')'"

/-- `scope` で名前を引く。あれば束縛変数(内側から数えた番号)、なければパラメータ。 -/
def lookup (scope : List String) (x : String) : Term :=
  match scope.idxOf? x with
  | some i => .bvar i
  | none => .name x

/-- 述語の引数(名前の列)を `)` まで読む。 -/
private def args (scope : List String) : List Tok → P (List Term × List Tok)
  | .rp :: rest => .ok ([], rest)
  | .sym x :: rest =>
    if reserved.contains x then .error s!"'{x}' is reserved and cannot be an argument"
    else match args scope rest with
      | .ok (ts, r) => .ok (lookup scope x :: ts, r)
      | .error e => .error e
  | .lp :: _ => .error "the arguments of a predicate must be names"
  | [] => .error "missing ')'"

/-- 式を1つ読み、残りの字句を返す。`fuel` は字句の数より大きく取る。 -/
def parseF : Nat → List String → List Tok → P (Formula × List Tok)
  | 0, _, _ => .error "the formula is nested too deeply"
  | _ + 1, _, [] => .error "unexpected end of the formula"
  | _ + 1, _, .rp :: _ => .error "unexpected ')'"
  | _ + 1, _, .sym s :: rest =>
    if s = "bot" then .ok (.bot, rest)
    else if reserved.contains s then .error s!"'{s}' must be followed by its arguments in parentheses"
    else .ok (.atom s [], rest)
  | fuel + 1, scope, .lp :: .sym s :: rest =>
    let one (mk : Formula → Formula) : P (Formula × List Tok) :=
      match parseF fuel scope rest with
      | .ok (a, r) => match close r with
        | .ok r' => .ok (mk a, r')
        | .error e => .error e
      | .error e => .error e
    let two (mk : Formula → Formula → Formula) : P (Formula × List Tok) :=
      match parseF fuel scope rest with
      | .ok (a, r) => match parseF fuel scope r with
        | .ok (b, r2) => match close r2 with
          | .ok r' => .ok (mk a b, r')
          | .error e => .error e
        | .error e => .error e
      | .error e => .error e
    let quant (mk : String → Formula → Formula) : P (Formula × List Tok) :=
      match rest with
      | .sym x :: rest' =>
        if reserved.contains x then .error s!"'{x}' is reserved and cannot be a variable"
        else match parseF fuel (x :: scope) rest' with
          | .ok (a, r) => match close r with
            | .ok r' => .ok (mk x a, r')
            | .error e => .error e
          | .error e => .error e
      | _ => .error s!"'{s}' must be followed by a variable name"
    if s = "not" then one Formula.neg
    else if s = "and" then two .and
    else if s = "or" then two .or
    else if s = "imp" then two .imp
    else if s = "box" then one .box
    else if s = "dia" then one .dia
    else if s = "forall" then quant .all
    else if s = "exists" then quant .ex
    else if s = "bot" then .error "'bot' takes no arguments"
    else match args scope rest with
      | .ok (ts, r) => .ok (.atom s ts, r)
      | .error e => .error e
  | _ + 1, _, .lp :: _ => .error "expected a name after '('"

/-- S 式を読む。量化子の下の名前は束縛変数(番号)になる。 -/
def parseFormula (s : String) : Except String Formula :=
  let toks := tokenize s.toList ""
  if toks.isEmpty then .error "the formula is empty"
  else match parseF (toks.length + 1) [] toks with
    | .ok (a, []) => .ok a
    | .ok (_, _ :: _) => .error "unexpected text after the formula"
    | .error e => .error e

/-! ## 書き出し -/

/-- `avoid` にない名前を選ぶ。`hint` が使えなければ `hint1`、`hint2`、…。 -/
def pickName (hint : String) (avoid : List String) : String :=
  let base := if hint.isEmpty || reserved.contains hint then "x" else hint
  let rec go : Nat → Nat → String
    | 0, _ => base ++ toString (avoid.length + 1)
    | fuel + 1, i =>
      let cand := base ++ toString i
      if avoid.contains cand then go fuel (i + 1) else cand
  if avoid.contains base then go (avoid.length + 1) 1 else base

def renderTerm (scope : List String) : Term → String
  | .bvar i => scope.getD i s!"#{i}"
  | .name n => n

/-- `avoid` は、選んではいけない名前(式のパラメータと予約語)。`scope` は、外の量化子に選んだ名前(内側から)。 -/
def renderF (avoid : List String) (scope : List String) : Formula → String
  | .atom p [] => p
  | .atom p args => "(" ++ " ".intercalate (p :: args.map (renderTerm scope)) ++ ")"
  | .bot => "bot"
  | .imp a .bot => "(not " ++ renderF avoid scope a ++ ")"
  | .and a b => "(and " ++ renderF avoid scope a ++ " " ++ renderF avoid scope b ++ ")"
  | .or a b => "(or " ++ renderF avoid scope a ++ " " ++ renderF avoid scope b ++ ")"
  | .imp a b => "(imp " ++ renderF avoid scope a ++ " " ++ renderF avoid scope b ++ ")"
  | .all h a =>
    let x := pickName h (avoid ++ scope)
    "(forall " ++ x ++ " " ++ renderF avoid (x :: scope) a ++ ")"
  | .ex h a =>
    let x := pickName h (avoid ++ scope)
    "(exists " ++ x ++ " " ++ renderF avoid (x :: scope) a ++ ")"
  | .box a => "(box " ++ renderF avoid scope a ++ ")"
  | .dia a => "(dia " ++ renderF avoid scope a ++ ")"

/-- S 式へ。束縛変数は `hint` を使い、パラメータや外の束縛変数と衝突すれば `x1`、`x2`、… にする。 -/
def Formula.render (a : Formula) : String := renderF (a.names ++ reserved) [] a

end CatdocArgue.Modal
