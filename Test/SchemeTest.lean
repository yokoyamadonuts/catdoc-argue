import CatdocArgue
import Test.Build

/-! 論証の型:組み込みの7つ、型の整い方、`{"request":"schemes"}` の読み込み。 -/

namespace Test.SchemeTest
open CatdocArgue

def badDupRole : Scheme :=
  { id := "x", name := "x", description := "x",
    roles := [{ id := "a", label := "a", role := none }, { id := "a", label := "a", role := none }],
    arrows := [] }

def badArrowRole : Scheme :=
  { id := "x", name := "x", description := "x",
    roles := [{ id := "a", label := "a", role := none }],
    arrows := [{ id := "f", label := "f", premises := ["z"], conclusion := "a", discharges := [] }] }

def badDischarge : Scheme :=
  { id := "x", name := "x", description := "x",
    roles := [{ id := "a", label := "a", role := none }, { id := "b", label := "b", role := none }],
    arrows := [{ id := "f", label := "f", premises := ["a"], conclusion := "b", discharges := ["a"] }] }

def isSchemes : Except String Request → Bool
  | .ok .schemes => true
  | _ => false

def isError : Except String Request → Bool
  | .error _ => true
  | _ => false

def isCheck : Except String Request → Bool
  | .ok (.check _) => true
  | _ => false

def tests : List (String × Bool) := [
  ("builtin_ids", builtinSchemes.map (·.id) ==
    ["reductio", "cases", "counterexample", "causal", "abduction", "analogy", "comparison"]),
  ("find_comparison_arrows", (findScheme "comparison").map (·.arrows.map (·.id)) == some ["evaluate", "decide"]),
  ("find_unknown", (findScheme "syllogism").isNone),
  ("builtin_wellFormed", builtinSchemes.all (·.wellFormed)),
  ("dup_role_not_wellFormed", !badDupRole.wellFormed),
  ("arrow_role_not_wellFormed", !badArrowRole.wellFormed),
  ("discharge_not_supposition_not_wellFormed", !badDischarge.wellFormed),
  ("request_schemes", isSchemes (decodeRequest "{\"request\":\"schemes\"}")),
  ("request_unknown", isError (decodeRequest "{\"request\":\"x\"}")),
  ("request_null_is_check", isCheck (decodeRequest "{\"request\":null,\"claims\":[],\"supports\":[]}")),
  ("request_absent_is_check", isCheck (decodeRequest "{\"claims\":[],\"supports\":[]}"))
]

def all : IO (List (String × Bool)) := pure tests

end Test.SchemeTest
