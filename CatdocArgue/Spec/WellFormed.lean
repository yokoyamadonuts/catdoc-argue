import CatdocArgue.Data
import CatdocArgue.Error

/-! # 入力の整い方の定義

`Argument.WellFormed` は、検査を進めてよい入力の条件である。`Argument.Violates a e` は、誤り `e` が
指す違反が `a` にあることをいう。どちらも計算(`Verify/WellFormed.lean`)とは別に、述語として書く。 -/

namespace CatdocArgue

/-- 反論が攻める主張(攻める先が主張なら、その1つ)。 -/
def Target.claims : Target → List String
  | .claim i => [i]
  | .support _ => []

/-- 反論が攻める支え(攻める先が支えなら、その1つ)。 -/
def Target.supports : Target → List String
  | .claim _ => []
  | .support i => [i]

/-- 応答が攻める反論の前提(攻める先が前提なら、その1つ)。 -/
def Aim.claims : Aim → List String
  | .premise c => [c]
  | .link => []
  | .conclusion => []

/-- 支えが指す主張:前提、結論、解消する仮定。 -/
def Support.claimRefs (s : Support) : List String := s.premises ++ [s.conclusion] ++ s.discharges

/-- 反論が指す主張:前提と、攻める主張。 -/
def Objection.claimRefs (o : Objection) : List String := o.premises ++ o.target.claims

/-- 応答が指す主張:前提と、攻める反論の前提。 -/
def Reply.claimRefs (r : Reply) : List String := r.premises ++ r.aim.claims

namespace Argument

def claimIds (a : Argument) : List String := a.claims.map (·.id)
def supportIds (a : Argument) : List String := a.supports.map (·.id)
def objectionIds (a : Argument) : List String := a.objections.map (·.id)
def replyIds (a : Argument) : List String := a.replies.map (·.id)
def matchIds (a : Argument) : List String := a.schemeMatches.map (·.id)

/-- AI が提案した主張の ID。 -/
def proposedClaimIds (a : Argument) : List String :=
  (a.claims.filter fun c => !c.origin.isDocument).map (·.id)

/-- AI が提案した支えの ID。 -/
def proposedSupportIds (a : Argument) : List String :=
  (a.supports.filter fun s => !s.origin.isDocument).map (·.id)

/-- 仮定の主張の数。 -/
def suppositionCount (a : Argument) : Nat :=
  (a.claims.filter fun c => c.role = .supposition).length

/-- 検査を進めてよい入力。次のすべてを満たす。
1. 5種(主張、支え、反論、応答、型との対応)の ID が、それぞれの種の中で重複しない(種をまたぐ重複は許す)。
2. 支え、反論、応答が指す主張、支え、反論がある。
3. 資料の要素の `location` が空でない。
4. 資料の支え、反論、応答が、提案の主張と支えを指さない。
5. 支えの前提が空でない。
6. `discharges` の主張は、役割が仮定。
7. 応答が反論の前提 `c` を攻めるなら、`c` はその反論の前提にある。
8. 仮定の主張は 16 個以下。 -/
structure WellFormed (a : Argument) : Prop where
  claimIds_nodup : a.claimIds.Nodup
  supportIds_nodup : a.supportIds.Nodup
  objectionIds_nodup : a.objectionIds.Nodup
  replyIds_nodup : a.replyIds.Nodup
  matchIds_nodup : a.matchIds.Nodup
  support_claims_defined : ∀ s ∈ a.supports, ∀ i ∈ s.claimRefs, i ∈ a.claimIds
  objection_claims_defined : ∀ o ∈ a.objections, ∀ i ∈ o.claimRefs, i ∈ a.claimIds
  objection_supports_defined : ∀ o ∈ a.objections, ∀ i ∈ o.target.supports, i ∈ a.supportIds
  reply_claims_defined : ∀ r ∈ a.replies, ∀ i ∈ r.claimRefs, i ∈ a.claimIds
  reply_objection_defined : ∀ r ∈ a.replies, r.objection ∈ a.objectionIds
  claim_location : ∀ c ∈ a.claims, c.origin ≠ .document ""
  support_location : ∀ s ∈ a.supports, s.origin ≠ .document ""
  objection_location : ∀ o ∈ a.objections, o.origin ≠ .document ""
  reply_location : ∀ r ∈ a.replies, r.origin ≠ .document ""
  support_document_refs : ∀ s ∈ a.supports, s.origin.isDocument → ∀ i ∈ s.claimRefs, i ∉ a.proposedClaimIds
  objection_document_claim_refs :
    ∀ o ∈ a.objections, o.origin.isDocument → ∀ i ∈ o.claimRefs, i ∉ a.proposedClaimIds
  objection_document_support_refs :
    ∀ o ∈ a.objections, o.origin.isDocument → ∀ i ∈ o.target.supports, i ∉ a.proposedSupportIds
  reply_document_refs : ∀ r ∈ a.replies, r.origin.isDocument → ∀ i ∈ r.claimRefs, i ∉ a.proposedClaimIds
  premises_nonempty : ∀ s ∈ a.supports, s.premises ≠ []
  discharges_suppositions :
    ∀ s ∈ a.supports, ∀ c ∈ s.discharges, ∀ cl ∈ a.claims, cl.id = c → cl.role = .supposition
  aim_in_objection :
    ∀ r ∈ a.replies, ∀ c ∈ r.aim.claims, ∀ o ∈ a.objections, o.id = r.objection → c ∈ o.premises
  suppositions_le : a.suppositionCount ≤ 16

/-- 誤り `e` が指す違反が `a` にある。 -/
def Violates (a : Argument) : AError → Prop
  | .duplicateId k i =>
    (k = "Claim" ∧ 1 < a.claimIds.count i) ∨ (k = "Support" ∧ 1 < a.supportIds.count i) ∨
    (k = "Objection" ∧ 1 < a.objectionIds.count i) ∨ (k = "Reply" ∧ 1 < a.replyIds.count i) ∨
    (k = "Match" ∧ 1 < a.matchIds.count i)
  | .undefinedClaim o i => i ∉ a.claimIds ∧
    ((∃ s ∈ a.supports, s.id = o ∧ i ∈ s.claimRefs) ∨
     (∃ x ∈ a.objections, x.id = o ∧ i ∈ x.claimRefs) ∨
     (∃ r ∈ a.replies, r.id = o ∧ i ∈ r.claimRefs))
  | .undefinedSupport o i => i ∉ a.supportIds ∧ ∃ x ∈ a.objections, x.id = o ∧ i ∈ x.target.supports
  | .undefinedObjection o i => i ∉ a.objectionIds ∧ ∃ r ∈ a.replies, r.id = o ∧ r.objection = i
  | .missingLocation i =>
    (∃ c ∈ a.claims, c.id = i ∧ c.origin = .document "") ∨
    (∃ s ∈ a.supports, s.id = i ∧ s.origin = .document "") ∨
    (∃ x ∈ a.objections, x.id = i ∧ x.origin = .document "") ∨
    (∃ r ∈ a.replies, r.id = i ∧ r.origin = .document "")
  | .documentRefersToProposal o i =>
    (∃ s ∈ a.supports, s.id = o ∧ s.origin.isDocument ∧ i ∈ s.claimRefs ∧ i ∈ a.proposedClaimIds) ∨
    (∃ x ∈ a.objections, x.id = o ∧ x.origin.isDocument ∧ i ∈ x.claimRefs ∧ i ∈ a.proposedClaimIds) ∨
    (∃ x ∈ a.objections, x.id = o ∧ x.origin.isDocument ∧ i ∈ x.target.supports ∧
      i ∈ a.proposedSupportIds) ∨
    (∃ r ∈ a.replies, r.id = o ∧ r.origin.isDocument ∧ i ∈ r.claimRefs ∧ i ∈ a.proposedClaimIds)
  | .noPremises s => ∃ x ∈ a.supports, x.id = s ∧ x.premises = []
  | .dischargesNonSupposition s c =>
    ∃ x ∈ a.supports, x.id = s ∧ c ∈ x.discharges ∧
      ∃ cl ∈ a.claims, cl.id = c ∧ cl.role ≠ .supposition
  | .aimNotObjectionPremise r c =>
    ∃ x ∈ a.replies, x.id = r ∧ c ∈ x.aim.claims ∧
      ∃ o ∈ a.objections, o.id = x.objection ∧ c ∉ o.premises
  | .tooManySuppositions n => n = a.suppositionCount ∧ 16 < n

end Argument
end CatdocArgue
