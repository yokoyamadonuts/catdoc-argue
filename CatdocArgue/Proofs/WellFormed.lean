import CatdocArgue.Verify.WellFormed

/-! # 入力の整い方の検査が定義どおりであることの証明

- `mem_wellFormedErrors_iff`:返す誤りは、ちょうど違反のある誤り。
- `wellFormed_iff`:整っていることは、どの誤りの違反もないことと同じ。
- 計画の3つの定理(`wellFormedErrors_eq_nil_iff`、`wellFormedErrors_sound`、`violates_not_wellFormed`)は、
  この2つから出る。 -/

namespace CatdocArgue

@[simp] theorem mem_emitIf {p : Prop} [Decidable p] {e x : AError} :
    e ∈ emitIf p x ↔ p ∧ e = x := by
  unfold emitIf; by_cases h : p <;> simp [h]

theorem count_pos_of_one_lt {l : List String} {i : String} (h : 1 < l.count i) : i ∈ l :=
  List.count_pos_iff.mp (by omega)

theorem mem_wellFormedErrors_iff (a : Argument) (e : AError) :
    e ∈ wellFormedErrors a ↔ a.Violates e := by
  unfold wellFormedErrors
  rw [List.mem_eraseDups]
  cases e <;>
    simp only [Argument.dupErrors, Argument.refErrors, Argument.locationErrors,
      Argument.proposalErrors, Argument.premiseErrors, Argument.dischargeErrors,
      Argument.aimErrors, Argument.suppositionErrors, Argument.Violates, List.mem_append,
      List.mem_flatMap, mem_emitIf, AError.duplicateId.injEq, AError.undefinedClaim.injEq,
      AError.undefinedSupport.injEq, AError.undefinedObjection.injEq, AError.missingLocation.injEq,
      AError.documentRefersToProposal.injEq, AError.noPremises.injEq,
      AError.dischargesNonSupposition.injEq, AError.aimNotObjectionPremise.injEq,
      AError.tooManySuppositions.injEq, reduceCtorEq, and_false, exists_false, false_or, or_false]
  case duplicateId k i =>
    constructor
    · rintro ((((⟨_, -, h, rfl, rfl⟩ | ⟨_, -, h, rfl, rfl⟩) | ⟨_, -, h, rfl, rfl⟩) |
        ⟨_, -, h, rfl, rfl⟩) | ⟨_, -, h, rfl, rfl⟩) <;> simp [h]
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact .inl (.inl (.inl (.inl ⟨_, count_pos_of_one_lt h, h, rfl, rfl⟩)))
      · exact .inl (.inl (.inl (.inr ⟨_, count_pos_of_one_lt h, h, rfl, rfl⟩)))
      · exact .inl (.inl (.inr ⟨_, count_pos_of_one_lt h, h, rfl, rfl⟩))
      · exact .inl (.inr ⟨_, count_pos_of_one_lt h, h, rfl, rfl⟩)
      · exact .inr ⟨_, count_pos_of_one_lt h, h, rfl, rfl⟩
  case undefinedClaim o i =>
    constructor
    · rintro ((⟨x, hx, _, hi, hn, rfl, rfl⟩ | ⟨x, hx, _, hi, hn, rfl, rfl⟩) |
        ⟨x, hx, _, hi, hn, rfl, rfl⟩)
      · exact ⟨hn, .inl ⟨x, hx, rfl, hi⟩⟩
      · exact ⟨hn, .inr (.inl ⟨x, hx, rfl, hi⟩)⟩
      · exact ⟨hn, .inr (.inr ⟨x, hx, rfl, hi⟩)⟩
    · rintro ⟨hn, ⟨x, hx, rfl, hi⟩ | ⟨x, hx, rfl, hi⟩ | ⟨x, hx, rfl, hi⟩⟩
      · exact .inl (.inl ⟨x, hx, i, hi, hn, rfl, rfl⟩)
      · exact .inl (.inr ⟨x, hx, i, hi, hn, rfl, rfl⟩)
      · exact .inr ⟨x, hx, i, hi, hn, rfl, rfl⟩
  case undefinedSupport o i =>
    constructor
    · rintro ⟨x, hx, _, hi, hn, rfl, rfl⟩; exact ⟨hn, x, hx, rfl, hi⟩
    · rintro ⟨hn, x, hx, rfl, hi⟩; exact ⟨x, hx, i, hi, hn, rfl, rfl⟩
  case undefinedObjection o i =>
    constructor
    · rintro ⟨x, hx, hn, rfl, rfl⟩; exact ⟨hn, x, hx, rfl, rfl⟩
    · rintro ⟨hn, x, hx, rfl, rfl⟩; exact ⟨x, hx, hn, rfl, rfl⟩
  case missingLocation i =>
    constructor
    · rintro (((⟨x, hx, h, rfl⟩ | ⟨x, hx, h, rfl⟩) | ⟨x, hx, h, rfl⟩) | ⟨x, hx, h, rfl⟩)
      · exact .inl ⟨x, hx, rfl, h⟩
      · exact .inr (.inl ⟨x, hx, rfl, h⟩)
      · exact .inr (.inr (.inl ⟨x, hx, rfl, h⟩))
      · exact .inr (.inr (.inr ⟨x, hx, rfl, h⟩))
    · rintro (⟨x, hx, rfl, h⟩ | ⟨x, hx, rfl, h⟩ | ⟨x, hx, rfl, h⟩ | ⟨x, hx, rfl, h⟩)
      · exact .inl (.inl (.inl ⟨x, hx, h, rfl⟩))
      · exact .inl (.inl (.inr ⟨x, hx, h, rfl⟩))
      · exact .inl (.inr ⟨x, hx, h, rfl⟩)
      · exact .inr ⟨x, hx, h, rfl⟩
  case documentRefersToProposal o i =>
    constructor
    · rintro ((⟨x, hx, _, hi, ⟨hp, hq⟩, rfl, rfl⟩ |
          ⟨x, hx, ⟨_, hi, ⟨hp, hq⟩, rfl, rfl⟩ | ⟨_, hi, ⟨hp, hq⟩, rfl, rfl⟩⟩) |
        ⟨x, hx, _, hi, ⟨hp, hq⟩, rfl, rfl⟩)
      · exact .inl ⟨x, hx, rfl, hp, hi, hq⟩
      · exact .inr (.inl ⟨x, hx, rfl, hp, hi, hq⟩)
      · exact .inr (.inr (.inl ⟨x, hx, rfl, hp, hi, hq⟩))
      · exact .inr (.inr (.inr ⟨x, hx, rfl, hp, hi, hq⟩))
    · rintro (⟨x, hx, rfl, hp, hi, hq⟩ | ⟨x, hx, rfl, hp, hi, hq⟩ | ⟨x, hx, rfl, hp, hi, hq⟩ |
        ⟨x, hx, rfl, hp, hi, hq⟩)
      · exact .inl (.inl ⟨x, hx, i, hi, ⟨hp, hq⟩, rfl, rfl⟩)
      · exact .inl (.inr ⟨x, hx, .inl ⟨i, hi, ⟨hp, hq⟩, rfl, rfl⟩⟩)
      · exact .inl (.inr ⟨x, hx, .inr ⟨i, hi, ⟨hp, hq⟩, rfl, rfl⟩⟩)
      · exact .inr ⟨x, hx, i, hi, ⟨hp, hq⟩, rfl, rfl⟩
  case noPremises s =>
    constructor
    · rintro ⟨x, hx, h, rfl⟩; exact ⟨x, hx, rfl, h⟩
    · rintro ⟨x, hx, rfl, h⟩; exact ⟨x, hx, h, rfl⟩
  case dischargesNonSupposition s c =>
    constructor
    · rintro ⟨x, hx, _, hc, cl, hcl, ⟨rfl, hr⟩, rfl, rfl⟩; exact ⟨x, hx, rfl, hc, cl, hcl, rfl, hr⟩
    · rintro ⟨x, hx, rfl, hc, cl, hcl, rfl, hr⟩; exact ⟨x, hx, _, hc, cl, hcl, ⟨rfl, hr⟩, rfl, rfl⟩
  case aimNotObjectionPremise r c =>
    constructor
    · rintro ⟨x, hx, _, hc, o, ho, ⟨hid, hn⟩, rfl, rfl⟩; exact ⟨x, hx, rfl, hc, o, ho, hid, hn⟩
    · rintro ⟨x, hx, rfl, hc, o, ho, hid, hn⟩; exact ⟨x, hx, _, hc, o, ho, ⟨hid, hn⟩, rfl, rfl⟩
  case tooManySuppositions n =>
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨h, rfl⟩

theorem not_one_lt_count_of_nodup {l : List String} (h : l.Nodup) (i : String) : ¬ 1 < l.count i := by
  have := List.nodup_iff_count.mp h i; omega

theorem nodup_of_forall {l : List String} (h : ∀ i, ¬ 1 < l.count i) : l.Nodup :=
  List.nodup_iff_count.mpr fun i => by have := h i; omega

theorem wellFormed_iff (a : Argument) : a.WellFormed ↔ ∀ e, ¬ a.Violates e := by
  constructor
  · intro w e hv
    cases e <;> simp only [Argument.Violates] at hv
    case duplicateId k i =>
      rcases hv with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact not_one_lt_count_of_nodup w.claimIds_nodup i h
      · exact not_one_lt_count_of_nodup w.supportIds_nodup i h
      · exact not_one_lt_count_of_nodup w.objectionIds_nodup i h
      · exact not_one_lt_count_of_nodup w.replyIds_nodup i h
      · exact not_one_lt_count_of_nodup w.matchIds_nodup i h
    case undefinedClaim o i =>
      rcases hv with ⟨hn, ⟨x, hx, -, hi⟩ | ⟨x, hx, -, hi⟩ | ⟨x, hx, -, hi⟩⟩
      · exact hn (w.support_claims_defined x hx i hi)
      · exact hn (w.objection_claims_defined x hx i hi)
      · exact hn (w.reply_claims_defined x hx i hi)
    case undefinedSupport o i =>
      obtain ⟨hn, x, hx, -, hi⟩ := hv; exact hn (w.objection_supports_defined x hx i hi)
    case undefinedObjection o i =>
      obtain ⟨hn, x, hx, -, rfl⟩ := hv; exact hn (w.reply_objection_defined x hx)
    case missingLocation i =>
      rcases hv with ⟨x, hx, -, h⟩ | ⟨x, hx, -, h⟩ | ⟨x, hx, -, h⟩ | ⟨x, hx, -, h⟩
      · exact w.claim_location x hx h
      · exact w.support_location x hx h
      · exact w.objection_location x hx h
      · exact w.reply_location x hx h
    case documentRefersToProposal o i =>
      rcases hv with ⟨x, hx, -, hp, hi, hq⟩ | ⟨x, hx, -, hp, hi, hq⟩ | ⟨x, hx, -, hp, hi, hq⟩ |
        ⟨x, hx, -, hp, hi, hq⟩
      · exact w.support_document_refs x hx hp i hi hq
      · exact w.objection_document_claim_refs x hx hp i hi hq
      · exact w.objection_document_support_refs x hx hp i hi hq
      · exact w.reply_document_refs x hx hp i hi hq
    case noPremises s =>
      obtain ⟨x, hx, -, h⟩ := hv; exact w.premises_nonempty x hx h
    case dischargesNonSupposition s c =>
      obtain ⟨x, hx, -, hc, cl, hcl, hid, hr⟩ := hv
      exact hr (w.discharges_suppositions x hx c hc cl hcl hid)
    case aimNotObjectionPremise r c =>
      obtain ⟨x, hx, -, hc, o, ho, hid, hn⟩ := hv
      exact hn (w.aim_in_objection x hx c hc o ho hid)
    case tooManySuppositions n =>
      obtain ⟨rfl, h⟩ := hv; have := w.suppositions_le; omega
  · intro h
    exact {
      claimIds_nodup := nodup_of_forall fun i hi => h (.duplicateId "Claim" i) (.inl ⟨rfl, hi⟩)
      supportIds_nodup := nodup_of_forall fun i hi =>
        h (.duplicateId "Support" i) (.inr (.inl ⟨rfl, hi⟩))
      objectionIds_nodup := nodup_of_forall fun i hi =>
        h (.duplicateId "Objection" i) (.inr (.inr (.inl ⟨rfl, hi⟩)))
      replyIds_nodup := nodup_of_forall fun i hi =>
        h (.duplicateId "Reply" i) (.inr (.inr (.inr (.inl ⟨rfl, hi⟩))))
      matchIds_nodup := nodup_of_forall fun i hi =>
        h (.duplicateId "Match" i) (.inr (.inr (.inr (.inr ⟨rfl, hi⟩))))
      support_claims_defined := fun x hx i hi => Classical.byContradiction fun hn =>
        h (.undefinedClaim x.id i) ⟨hn, .inl ⟨x, hx, rfl, hi⟩⟩
      objection_claims_defined := fun x hx i hi => Classical.byContradiction fun hn =>
        h (.undefinedClaim x.id i) ⟨hn, .inr (.inl ⟨x, hx, rfl, hi⟩)⟩
      objection_supports_defined := fun x hx i hi => Classical.byContradiction fun hn =>
        h (.undefinedSupport x.id i) ⟨hn, x, hx, rfl, hi⟩
      reply_claims_defined := fun x hx i hi => Classical.byContradiction fun hn =>
        h (.undefinedClaim x.id i) ⟨hn, .inr (.inr ⟨x, hx, rfl, hi⟩)⟩
      reply_objection_defined := fun x hx => Classical.byContradiction fun hn =>
        h (.undefinedObjection x.id x.objection) ⟨hn, x, hx, rfl, rfl⟩
      claim_location := fun x hx he => h (.missingLocation x.id) (.inl ⟨x, hx, rfl, he⟩)
      support_location := fun x hx he => h (.missingLocation x.id) (.inr (.inl ⟨x, hx, rfl, he⟩))
      objection_location := fun x hx he =>
        h (.missingLocation x.id) (.inr (.inr (.inl ⟨x, hx, rfl, he⟩)))
      reply_location := fun x hx he =>
        h (.missingLocation x.id) (.inr (.inr (.inr ⟨x, hx, rfl, he⟩)))
      support_document_refs := fun x hx hp i hi hq =>
        h (.documentRefersToProposal x.id i) (.inl ⟨x, hx, rfl, hp, hi, hq⟩)
      objection_document_claim_refs := fun x hx hp i hi hq =>
        h (.documentRefersToProposal x.id i) (.inr (.inl ⟨x, hx, rfl, hp, hi, hq⟩))
      objection_document_support_refs := fun x hx hp i hi hq =>
        h (.documentRefersToProposal x.id i) (.inr (.inr (.inl ⟨x, hx, rfl, hp, hi, hq⟩)))
      reply_document_refs := fun x hx hp i hi hq =>
        h (.documentRefersToProposal x.id i) (.inr (.inr (.inr ⟨x, hx, rfl, hp, hi, hq⟩)))
      premises_nonempty := fun x hx he => h (.noPremises x.id) ⟨x, hx, rfl, he⟩
      discharges_suppositions := fun x hx c hc cl hcl hid => Classical.byContradiction fun hr =>
        h (.dischargesNonSupposition x.id c) ⟨x, hx, rfl, hc, cl, hcl, hid, hr⟩
      aim_in_objection := fun x hx c hc o ho hid => Classical.byContradiction fun hn =>
        h (.aimNotObjectionPremise x.id c) ⟨x, hx, rfl, hc, o, ho, hid, hn⟩
      suppositions_le := Nat.le_of_not_lt fun hl =>
        h (.tooManySuppositions a.suppositionCount) ⟨rfl, hl⟩ }

/-- 誤りがないことは、入力が整っていることと同じ。 -/
theorem wellFormedErrors_eq_nil_iff (a : Argument) : wellFormedErrors a = [] ↔ a.WellFormed := by
  rw [wellFormed_iff, List.eq_nil_iff_forall_not_mem]
  exact forall_congr' fun e => not_congr (mem_wellFormedErrors_iff a e)

/-- 返す誤りには、どれも、その誤りが指す違反がある。 -/
theorem wellFormedErrors_sound (a : Argument) (e : AError) :
    e ∈ wellFormedErrors a → a.Violates e :=
  (mem_wellFormedErrors_iff a e).mp

/-- 違反があれば、入力は整っていない。 -/
theorem violates_not_wellFormed (a : Argument) (e : AError) : a.Violates e → ¬ a.WellFormed :=
  fun hv w => (wellFormed_iff a).mp w e hv

end CatdocArgue
