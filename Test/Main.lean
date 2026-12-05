import CatdocArgue
import Test.JsonTest
import Test.DecodeTest

def main : IO UInt32 := do
  let results := (← Test.JsonTest.all) ++ (← Test.DecodeTest.all)
  let failed := results.filter (fun (_, ok) => !ok)
  for (n, ok) in results do
    IO.println s!"{if ok then "PASS" else "FAIL"} {n}"
  IO.println s!"{results.length - failed.length} passed, {failed.length} failed"
  return if failed.isEmpty then 0 else 1
