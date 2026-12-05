import CatdocArgue
import Test.Build

/-! `imageErrors`:型の射の像になる木の検査。`Tree.graft`:像の接ぎ合わせ。 -/

namespace Test.ImageTest
open CatdocArgue Test.Build

/-- 計画1の帰謬法の見本:前提 `p`、仮定 `a`、`s1 : a, p → bot`、`s2 : bot → notA` が `a` を解消。 -/
def reductio : Argument :=
  mk [dc "p" .premise, dc "a" .supposition, dc "bot" .intermediate, dc "notA" .conclusion]
    [ds "s1" ["a", "p"] "bot", ds "s2" ["bot"] "notA" ["a"]]

def derive : Tree := .node "s1" [.leaf "a", .leaf "p"]
def conclude : Tree := .node "s2" [.leaf "bot"]

def tests : List (String × Bool) := [
  ("derive_ok_extra_premise_leaf", imageErrors reductio ["a"] "bot" derive == []),
  ("conclude_ok", imageErrors reductio ["bot"] "notA" conclude == []),
  ("open_supposition", imageErrors reductio ["p"] "bot" derive == [.openSupposition "a"]),
  ("wrong_root", imageErrors reductio ["a"] "notA" derive == [.wrongRoot "bot" "notA"]),
  ("missing_input", imageErrors reductio ["a", "q"] "bot" derive == [.missingInput "q"]),
  ("identity_leaf", imageErrors reductio ["bot"] "bot" (.leaf "bot") == []),
  ("undefined_support", imageErrors reductio ["a"] "bot" (.node "s9" []) == [.undefinedSupport "s9"]),
  ("wrong_children", imageErrors reductio ["a"] "bot" (.node "s1" [.leaf "p", .leaf "a"]) ==
    [.wrongChildren "s1"]),
  ("bad_leaf", imageErrors reductio ["bot"] "notA" (.node "s2" [.leaf "notA"]) ==
    [.wrongChildren "s2", .badLeaf "notA"]),
  -- 接ぎ合わせ:`derive` を `conclude` の葉 `bot` に接ぐと、`a` → `notA` の像になり、`a` は解消される。
  ("graft", conclude.graft "bot" derive == .node "s2" [.node "s1" [.leaf "a", .leaf "p"]]),
  ("graft_image", imageErrors reductio (["bot"].erase "bot" ++ ["a"]) "notA" (conclude.graft "bot" derive) == []),
  ("discharged", (conclude.graft "bot" derive).discharged reductio == ["a"])
]

def all : IO (List (String × Bool)) := pure tests

end Test.ImageTest
