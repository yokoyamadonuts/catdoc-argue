/-! Copied from catdoc-verified `CatdocVerified/Json.lean` (commit f6d06f9), namespace renamed to `CatdocArgue`.

Minimal JSON reader/writer depending only on `Init`.

The printer follows `Lean.Json.compress` for what we use: object keys sorted, no whitespace,
`"` `\` `\n` `\r` escaped, other control characters (< 0x20) as `\u00xx` (lowercase hex),
everything else (including non-ASCII) emitted raw. Numbers are kept as their source literal (Lean normalizes e.g. `1e3` to `1000`; we do not).
Duplicate object keys are a parse error, as in Lean. -/

namespace CatdocArgue

inductive Json where
  | null
  | bool (b : Bool)
  | num (literal : String)
  | str (s : String)
  | arr (items : Array Json)
  | obj (fields : Array (String × Json))  -- sorted by key, keys unique

namespace Json

/-- Insert keeping keys sorted; an existing key is replaced (as `RBNode.insert` does). -/
def insertField (fs : Array (String × Json)) (k : String) (v : Json) : Array (String × Json) :=
  let rec go (i : Nat) (fuel : Nat) : Array (String × Json) :=
    match fuel with
    | 0 => fs.push (k, v)
    | fuel + 1 =>
      if h : i < fs.size then
        let k' := (fs[i]'h).1
        if k == k' then fs.set i (k, v)
        else if k < k' then fs.insertIdxIfInBounds i (k, v)
        else go (i + 1) fuel
      else fs.push (k, v)
  go 0 (fs.size + 1)

def mkObj (fields : List (String × Json)) : Json :=
  .obj (fields.foldl (fun acc (k, v) => insertField acc k v) #[])

/-! ### Printer -/

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def escapeChar (acc : String) (c : Char) : String :=
  if c = '"' then acc ++ "\\\""
  else if c = '\\' then acc ++ "\\\\"
  else if c = '\n' then acc ++ "\\n"
  else if c = '\r' then acc ++ "\\r"
  else if 0x20 ≤ c.val then acc.push c
  else
    let n := c.toNat
    ((((acc ++ "\\u").push (hexDigit (n / 4096))).push (hexDigit ((n % 4096) / 256))).push
      (hexDigit ((n % 256) / 16))).push (hexDigit (n % 16))

def quote (s : String) : String :=
  (s.foldl escapeChar "\"").push '"'

def compress : Json → String
  | .null => "null"
  | .bool true => "true"
  | .bool false => "false"
  | .num l => l
  | .str s => quote s
  | .arr items => "[" ++ ",".intercalate (items.attach.toList.map fun ⟨x, _⟩ => compress x) ++ "]"
  | .obj fs =>
    "{" ++ ",".intercalate (fs.attach.toList.map fun ⟨(k, v), h⟩ =>
      have : sizeOf v < 1 + sizeOf fs := by
        have := Array.sizeOf_lt_of_mem h
        simp at this; omega
      quote k ++ ":" ++ compress v) ++ "}"
termination_by j => sizeOf j
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := Array.sizeOf_lt_of_mem ‹_›; omega)
    | omega

/-! ### Parser (fuel-bounded)

The value parser gets fuel `2 * (input length + 1)`. Along any chain of calls, an opening `[`/`{`
costs 2 fuel (value → container → value) and every other step consumes at least one character, so
the fuel never runs out before the input does: a truncated input such as `[[[[` reports
`unexpected end`, and `nesting too deep` is only a fallback that a well-behaved run does not reach. -/

abbrev P (α : Type) := Except String α

private def err {α} (cs : Array Char) (i : Nat) (msg : String) : P α :=
  .error s!"{msg} at offset {i} (of {cs.size})"

private def skipWs (cs : Array Char) (i : Nat) : Nat :=
  let rec go (i fuel : Nat) : Nat :=
    match fuel with
    | 0 => i
    | fuel + 1 =>
      if h : i < cs.size then
        let c := cs[i]'h
        if c = ' ' || c = '\n' || c = '\r' || c = '\t' then go (i + 1) fuel else i
      else i
  go i (cs.size + 1)

private def expectLit (cs : Array Char) (i : Nat) (lit : String) : P Nat :=
  let l := lit.toList
  let rec go (i : Nat) (l : List Char) : P Nat :=
    match l with
    | [] => .ok i
    | c :: rest => if cs[i]? == some c then go (i + 1) rest else err cs i s!"expected {lit}"
  go i l

private def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

private def parseHex4 (cs : Array Char) (i : Nat) : P Nat :=
  let rec go (k : Nat) (acc : Nat) : P Nat :=
    match k with
    | 0 => .ok acc
    | k + 1 =>
      match cs[i + (3 - k)]? >>= hexVal with
      | some d => go k (acc * 16 + d)
      | none => err cs i "bad \\u escape"
  go 4 0

/-- Parses a string body; `i` is just after the opening quote. Returns (string, index after closing quote). -/
private def parseStr (cs : Array Char) (i : Nat) : P (String × Nat) :=
  let rec go (i : Nat) (acc : String) (fuel : Nat) : P (String × Nat) :=
    match fuel with
    | 0 => err cs i "unterminated string"
    | fuel + 1 =>
      match cs[i]? with
      | none => err cs i "unterminated string"
      | some '"' => .ok (acc, i + 1)
      | some '\\' =>
        match cs[i + 1]? with
        | some '"' => go (i + 2) (acc.push '"') fuel
        | some '\\' => go (i + 2) (acc.push '\\') fuel
        | some '/' => go (i + 2) (acc.push '/') fuel
        | some 'n' => go (i + 2) (acc.push '\n') fuel
        | some 'r' => go (i + 2) (acc.push '\r') fuel
        | some 't' => go (i + 2) (acc.push '\t') fuel
        | some 'b' => go (i + 2) (acc.push (Char.ofNat 8)) fuel
        | some 'f' => go (i + 2) (acc.push (Char.ofNat 12)) fuel
        | some 'u' =>
          match parseHex4 cs (i + 2) with
          | .error e => .error e
          | .ok n =>
            if 0xD800 ≤ n ∧ n < 0xDC00 then
              -- surrogate pair
              if cs[i + 6]? == some '\\' && cs[i + 7]? == some 'u' then
                match parseHex4 cs (i + 8) with
                | .error e => .error e
                | .ok m =>
                  if 0xDC00 ≤ m ∧ m < 0xE000 then
                    go (i + 12) (acc.push (Char.ofNat (0x10000 + (n - 0xD800) * 0x400 + (m - 0xDC00)))) fuel
                  else err cs i "bad surrogate pair"
              else err cs i "lone surrogate"
            else if 0xDC00 ≤ n ∧ n < 0xE000 then err cs i "lone surrogate"
            else go (i + 6) (acc.push (Char.ofNat n)) fuel
        | _ => err cs i "bad escape"
      | some c =>
        if c.val < 0x20 then err cs i "control character in string"
        else go (i + 1) (acc.push c) fuel
  go i "" (cs.size + 1)

private def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- Scans a JSON number literal (validated against the JSON grammar). -/
private def parseNum (cs : Array Char) (i : Nat) : P (String × Nat) :=
  let digits (j : Nat) : Nat × Nat := -- (end index, count)
    let rec go (j fuel n : Nat) : Nat × Nat :=
      match fuel with
      | 0 => (j, n)
      | fuel + 1 => if (cs[j]?.map isDigit) == some true then go (j + 1) fuel (n + 1) else (j, n)
    go j (cs.size + 1) 0
  let j := if cs[i]? == some '-' then i + 1 else i
  let (j1, n1) := digits j
  if n1 == 0 then err cs i "bad number"
  else if cs[j]? == some '0' && n1 > 1 then err cs i "leading zero"
  else
    let (j2, ok2) :=
      if cs[j1]? == some '.' then
        let (e, n) := digits (j1 + 1)
        (e, n > 0)
      else (j1, true)
    if !ok2 then err cs i "bad fraction"
    else
      let (j3, ok3) :=
        if cs[j2]? == some 'e' || cs[j2]? == some 'E' then
          let k := if cs[j2 + 1]? == some '+' || cs[j2 + 1]? == some '-' then j2 + 2 else j2 + 1
          let (e, n) := digits k
          (e, n > 0)
        else (j2, true)
      if !ok3 then err cs i "bad exponent"
      else .ok (String.ofList ((cs.extract i j3).toList), j3)

mutual
  private def parseValue (cs : Array Char) (i : Nat) (fuel : Nat) : P (Json × Nat) :=
    match fuel with
    | 0 => err cs i "nesting too deep"
    | fuel + 1 =>
      let i := skipWs cs i
      match cs[i]? with
      | none => err cs i "unexpected end"
      | some 'n' => (expectLit cs i "null").map fun j => (.null, j)
      | some 't' => (expectLit cs i "true").map fun j => (.bool true, j)
      | some 'f' => (expectLit cs i "false").map fun j => (.bool false, j)
      | some '"' => (parseStr cs (i + 1)).map fun (s, j) => (.str s, j)
      | some '[' => parseArr cs (skipWs cs (i + 1)) #[] fuel true
      | some '{' => parseObj cs (skipWs cs (i + 1)) #[] fuel true
      | some _ => (parseNum cs i).map fun (l, j) => (.num l, j)

  private def parseArr (cs : Array Char) (i : Nat) (acc : Array Json) (fuel : Nat) (first : Bool) :
      P (Json × Nat) :=
    match fuel with
    | 0 => err cs i "nesting too deep"
    | fuel + 1 =>
      if first && cs[i]? == some ']' then .ok (.arr acc, i + 1)
      else
        match parseValue cs i fuel with
        | .error e => .error e
        | .ok (v, j) =>
          let j := skipWs cs j
          match cs[j]? with
          | some ',' => parseArr cs (skipWs cs (j + 1)) (acc.push v) fuel false
          | some ']' => .ok (.arr (acc.push v), j + 1)
          | _ => err cs j "expected , or ]"

  private def parseObj (cs : Array Char) (i : Nat) (acc : Array (String × Json)) (fuel : Nat)
      (first : Bool) : P (Json × Nat) :=
    match fuel with
    | 0 => err cs i "nesting too deep"
    | fuel + 1 =>
      if first && cs[i]? == some '}' then .ok (.obj acc, i + 1)
      else if cs[i]? != some '"' then err cs i "expected object key"
      else
        match parseStr cs (i + 1) with
        | .error e => .error e
        | .ok (k, j) =>
          let j := skipWs cs j
          if acc.any (·.1 == k) then err cs j "duplicate object key"
          else if cs[j]? != some ':' then err cs j "expected :"
          else
            match parseValue cs (j + 1) fuel with
            | .error e => .error e
            | .ok (v, j) =>
              let j := skipWs cs j
              let acc := insertField acc k v
              match cs[j]? with
              | some ',' => parseObj cs (skipWs cs (j + 1)) acc fuel false
              | some '}' => .ok (.obj acc, j + 1)
              | _ => err cs j "expected , or }"
end

def parse (s : String) : Except String Json :=
  let cs := s.toList.toArray
  match parseValue cs 0 (2 * (cs.size + 1)) with
  | .error e => .error e
  | .ok (v, j) =>
    let j := skipWs cs j
    if j == cs.size then .ok v else err cs j "trailing characters"

end Json
end CatdocArgue
