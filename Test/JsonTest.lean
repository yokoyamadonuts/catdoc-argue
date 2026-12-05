import CatdocArgue.Json

/-! The JSON reader/printer cases of catdoc-verified `Test/JsonTest.lean` (commit f6d06f9), namespace renamed.
The decoding cases for the argument input are in `Test/DecodeTest.lean`. -/

namespace Test.JsonTest
open CatdocArgue

def isErr {α} (r : Except String α) : Bool :=
  match r with | .error _ => true | .ok _ => false

def parseCompress (s : String) : Option String :=
  match Json.parse s with | .ok j => some j.compress | .error _ => none

def tests : List (String × Bool) := [
  -- JSON reader/printer edge cases
  ("json_string_escapes",
    parseCompress "\"a\\\"b\\\\c\\nd\\te\\u0001\"" == some "\"a\\\"b\\\\c\\nd\\u0009e\\u0001\""),
  ("json_surrogate_pair",
    (match Json.parse "\"\\ud83d\\ude00\"" with
     | .ok (.str s) => s == "😀"
     | _ => false)),
  ("json_non_ascii_raw", parseCompress "\"\\ud83d\\ude00\"" == some "\"😀\""),
  ("json_lone_surrogate", isErr (Json.parse "\"\\ud83d\"") && isErr (Json.parse "\"\\ude00\"")),
  ("json_sorted_keys", parseCompress "{\"b\":1,\"a\":2,\"c\":[]}" == some "{\"a\":2,\"b\":1,\"c\":[]}"),
  ("json_number_text", parseCompress "1e3" == some "1e3"),
  ("json_duplicate_key", isErr (Json.parse "{\"a\":1,\"a\":2}")),
  ("json_trailing_comma", isErr (Json.parse "[1,2,]") && isErr (Json.parse "{\"a\":1,}")),
  -- truncated input reports the end of input, not the nesting depth
  ("json_truncated_arrays",
    (match Json.parse "[[[[" with
     | .error e => e == "unexpected end at offset 4 (of 4)"
     | .ok _ => false)),
  ("json_truncated_objects",
    (match Json.parse "{\"a\":{\"a\":" with
     | .error e => e == "unexpected end at offset 10 (of 10)"
     | .ok _ => false)),
  ("json_deep_nesting", parseCompress (String.ofList (List.replicate 200 '[') ++
      String.ofList (List.replicate 200 ']')) ==
    some (String.ofList (List.replicate 200 '[') ++ String.ofList (List.replicate 200 ']')))
]

def all : IO (List (String × Bool)) := pure tests

end Test.JsonTest
