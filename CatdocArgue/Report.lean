import CatdocArgue.Proofs.WellFormed
import CatdocArgue.Verify.Findings
import CatdocArgue.Verify.Tree
import CatdocArgue.Verify.Match
import CatdocArgue.Modal.Support

/-! # 報告

`argue a` は、入力が整っていなければ誤りだけを、整っていれば、資料に書かれたものだけで計算した結果と、
提案を含めた結果を分けて返し、論証の型との対応ごとの結果と、支えごとの導出の結果を添える。中身はどれも証明した関数の値をそのまま並べたもので、ここで判定はしない。 -/

namespace CatdocArgue

/-- 2つの見方に共通の項目。`reached` は、見方の中の結論の主張のうち、届くもの。 -/
structure Findings where
  ungrounded : List String
  circular : List String
  unanswered : List String
  conclusionOnly : List String
  reached : List String
  deriving Repr

/-- 論証の型との対応1つの結果。型がなければ、誤りは `unknownScheme` だけで、ほかは空。 -/
structure MatchResult where
  id : String
  scheme : String
  errors : List MError
  missingRoles : List String
  missingArrows : List String
  proposedArrows : List String

def matchResult (a : Argument) (m : SchemeMatch) : MatchResult :=
  match findScheme m.scheme with
  | none =>
    { id := m.id, scheme := m.scheme, errors := matchErrors a m,
      missingRoles := [], missingArrows := [], proposedArrows := [] }
  | some s =>
    { id := m.id, scheme := m.scheme, errors := matchErrors a m,
      missingRoles := missingRoles s m, missingArrows := missingArrows s m,
      proposedArrows := proposedArrows a m }

structure Report where
  errors : List AError
  /-- (共通, 要らない前提, すべての経路が通る主張, 結論ごとの経路の要約, どこにも使われない主張) -/
  document : Option (Findings × List (String × String) × List (String × String) × List Route × List String)
  /-- (共通, 別の経路, 上限に達したか) -/
  withProposals : Option (Findings × List (String × Tree) × Bool)
  /-- 論証の型との対応ごとの結果(入力の順)。 -/
  schemeMatches : Option (List MatchResult)
  /-- 支えごとの導出の結果(入力の順。計画3)。 -/
  derivations : Option (List DerivationResult)

def findings (a : Argument) (v : View) : Findings where
  ungrounded := ungrounded a v
  circular := circular a v
  unanswered := unanswered a v
  conclusionOnly := conclusionOnly a v
  reached := (a.idsWithRole v .conclusion).filter (reached a v)

def argue (a : Argument) : Report :=
  match wellFormedErrors a with
  | [] =>
    { errors := [],
      document := some (findings a .document, unnecessaryPremises a, chokepoints a, routes a,
        unusedClaims a),
      withProposals := some (findings a .withProposals, alternatives a,
        (alternatives a).length == a.limit),
      schemeMatches := some (a.schemeMatches.map (matchResult a)),
      derivations := some (a.supports.map (derivationResult a)) }
  | errs => { errors := errs, document := none, withProposals := none, schemeMatches := none,
              derivations := none }

/-- 報告に誤りがないのは、入力が整っているとき、そのときに限る。 -/
theorem argue_errors_eq_nil_iff (a : Argument) : (argue a).errors = [] ↔ a.WellFormed := by
  rw [← wellFormedErrors_eq_nil_iff]
  unfold argue
  split <;> simp_all

end CatdocArgue
