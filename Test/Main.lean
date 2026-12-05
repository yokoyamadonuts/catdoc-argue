import CatdocArgue
import Test.JsonTest
import Test.DecodeTest
import Test.ErrorTest
import Test.WellFormedTest
import Test.ReachTest
import Test.FindingsTest
import Test.TreeTest
import Test.ReportTest
import Test.SchemeTest
import Test.ImageTest
import Test.MatchTest
import Test.FormulaTest
import Test.SemanticsTest
import Test.CheckTest
import Test.SupportDerivationTest

/-- Runs the raw bytes of every `cases/<name>/input.json` through `CatdocArgue.runBytes`
(what `catdoc-argue` does with stdin) and compares the result
with `cases/<name>/expected.json` by exact string equality (as the Bun client does). -/
def runCases (dir : System.FilePath) : IO (List (String × Bool)) := do
  let entries ← dir.readDir
  let names := (entries.toList.map (·.fileName)).mergeSort (· ≤ ·)
  let mut results := []
  for n in names do
    let input := dir / n / "input.json"
    if ← input.pathExists then
      let actual := CatdocArgue.runBytes (← IO.FS.readBinFile input)
      let expected ← IO.FS.readFile (dir / n / "expected.json")
      let ok := actual == expected
      unless ok do
        IO.println s!"  case {n}\n    expected: {expected}\n    actual:   {actual}"
      results := results ++ [(s!"case:{n}", ok)]
  return results

def main : IO UInt32 := do
  let results := (← Test.JsonTest.all) ++ (← Test.DecodeTest.all) ++
    (← Test.ErrorTest.all) ++ (← Test.WellFormedTest.all) ++
    (← Test.ReachTest.all) ++ (← Test.FindingsTest.all) ++
    (← Test.TreeTest.all) ++ (← Test.ReportTest.all) ++
    (← Test.SchemeTest.all) ++ (← Test.ImageTest.all) ++
    (← Test.MatchTest.all) ++ (← Test.FormulaTest.all) ++ (← Test.SemanticsTest.all) ++ (← Test.CheckTest.all) ++ (← Test.SupportDerivationTest.all) ++
    (← runCases "cases")
  let failed := results.filter (fun (_, ok) => !ok)
  for (n, ok) in results do
    IO.println s!"{if ok then "PASS" else "FAIL"} {n}"
  IO.println s!"{results.length - failed.length} passed, {failed.length} failed"
  return if failed.isEmpty then 0 else 1
