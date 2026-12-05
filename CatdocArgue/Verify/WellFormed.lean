import CatdocArgue.Spec.WellFormed

/-! # 入力の整い方の検査(計算)

`wellFormedErrors a` は、誤りを次の順に並べ、同じ誤りを1回にしたもの:重複、参照、`location`、
提案の参照、前提なし、`discharges`、`aim`、仮定の数。各群の中は入力の順。
定義どおりであることは `Proofs/WellFormed.lean` で証明する。 -/

namespace CatdocArgue

/-- `p` が成り立てば `[e]`、でなければ `[]`。 -/
def emitIf (p : Prop) [Decidable p] (e : AError) : List AError := if p then [e] else []

namespace Argument

def dupErrors (a : Argument) : List AError :=
  (a.claimIds.flatMap fun i => emitIf (1 < a.claimIds.count i) (.duplicateId "Claim" i)) ++
  (a.supportIds.flatMap fun i => emitIf (1 < a.supportIds.count i) (.duplicateId "Support" i)) ++
  (a.objectionIds.flatMap fun i =>
    emitIf (1 < a.objectionIds.count i) (.duplicateId "Objection" i)) ++
  (a.replyIds.flatMap fun i => emitIf (1 < a.replyIds.count i) (.duplicateId "Reply" i)) ++
  (a.matchIds.flatMap fun i => emitIf (1 < a.matchIds.count i) (.duplicateId "Match" i))

def refErrors (a : Argument) : List AError :=
  (a.supports.flatMap fun s => s.claimRefs.flatMap fun i =>
    emitIf (i ∉ a.claimIds) (.undefinedClaim s.id i)) ++
  (a.objections.flatMap fun o =>
    (o.claimRefs.flatMap fun i => emitIf (i ∉ a.claimIds) (.undefinedClaim o.id i)) ++
    (o.target.supports.flatMap fun i => emitIf (i ∉ a.supportIds) (.undefinedSupport o.id i))) ++
  (a.replies.flatMap fun r =>
    (r.claimRefs.flatMap fun i => emitIf (i ∉ a.claimIds) (.undefinedClaim r.id i)) ++
    emitIf (r.objection ∉ a.objectionIds) (.undefinedObjection r.id r.objection))

def locationErrors (a : Argument) : List AError :=
  (a.claims.flatMap fun c => emitIf (c.origin = .document "") (.missingLocation c.id)) ++
  (a.supports.flatMap fun s => emitIf (s.origin = .document "") (.missingLocation s.id)) ++
  (a.objections.flatMap fun o => emitIf (o.origin = .document "") (.missingLocation o.id)) ++
  (a.replies.flatMap fun r => emitIf (r.origin = .document "") (.missingLocation r.id))

def proposalErrors (a : Argument) : List AError :=
  (a.supports.flatMap fun s => s.claimRefs.flatMap fun i =>
    emitIf (s.origin.isDocument ∧ i ∈ a.proposedClaimIds) (.documentRefersToProposal s.id i)) ++
  (a.objections.flatMap fun o =>
    (o.claimRefs.flatMap fun i =>
      emitIf (o.origin.isDocument ∧ i ∈ a.proposedClaimIds) (.documentRefersToProposal o.id i)) ++
    (o.target.supports.flatMap fun i =>
      emitIf (o.origin.isDocument ∧ i ∈ a.proposedSupportIds) (.documentRefersToProposal o.id i))) ++
  (a.replies.flatMap fun r => r.claimRefs.flatMap fun i =>
    emitIf (r.origin.isDocument ∧ i ∈ a.proposedClaimIds) (.documentRefersToProposal r.id i))

def premiseErrors (a : Argument) : List AError :=
  a.supports.flatMap fun s => emitIf (s.premises = []) (.noPremises s.id)

def dischargeErrors (a : Argument) : List AError :=
  a.supports.flatMap fun s => s.discharges.flatMap fun c => a.claims.flatMap fun cl =>
    emitIf (cl.id = c ∧ cl.role ≠ .supposition) (.dischargesNonSupposition s.id c)

def aimErrors (a : Argument) : List AError :=
  a.replies.flatMap fun r => r.aim.claims.flatMap fun c => a.objections.flatMap fun o =>
    emitIf (o.id = r.objection ∧ c ∉ o.premises) (.aimNotObjectionPremise r.id c)

def suppositionErrors (a : Argument) : List AError :=
  emitIf (16 < a.suppositionCount) (.tooManySuppositions a.suppositionCount)

end Argument

/-- 入力の整い方の誤りの一覧(同じ誤りは1回)。 -/
def wellFormedErrors (a : Argument) : List AError :=
  (a.dupErrors ++ a.refErrors ++ a.locationErrors ++ a.proposalErrors ++ a.premiseErrors ++
    a.dischargeErrors ++ a.aimErrors ++ a.suppositionErrors).eraseDups

end CatdocArgue
