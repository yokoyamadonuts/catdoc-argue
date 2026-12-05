import CatdocArgue
import Test.JsonTest
import Test.DecodeTest
import Test.ErrorTest
import Test.WellFormedTest
import Test.ReachTest
import Test.FindingsTest
import Test.TreeTest
import Test.ReportTest

def main : IO UInt32 := do
  let results := (← Test.JsonTest.all) ++ (← Test.DecodeTest.all) ++
    (← Test.ErrorTest.all) ++ (← Test.WellFormedTest.all) ++
    (← Test.ReachTest.all) ++ (← Test.FindingsTest.all) ++
    (← Test.TreeTest.all) ++ (← Test.ReportTest.all)
  let failed := results.filter (fun (_, ok) => !ok)
  for (n, ok) in results do
    IO.println s!"{if ok then "PASS" else "FAIL"} {n}"
  IO.println s!"{results.length - failed.length} passed, {failed.length} failed"
  return if failed.isEmpty then 0 else 1
