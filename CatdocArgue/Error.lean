import CatdocArgue.Data

/-! # 入力の整い方の誤り

`AError.message` が文言の正本である。README の「誤りの文言」の表は、`Test/ErrorTest.lean` が
1行ずつ突き合わせる。 -/

namespace CatdocArgue

inductive AError
  /-- 同じ種(`Claim`、`Support`、`Objection`、`Reply`、`Match`)の中で、ID が2回以上使われている。 -/
  | duplicateId (kind : String) (id : String)
  | undefinedClaim (owner id : String)
  | undefinedSupport (owner id : String)
  | undefinedObjection (owner id : String)
  | missingLocation (id : String)
  | documentRefersToProposal (owner id : String)
  | noPremises (support : String)
  | dischargesNonSupposition (support claim : String)
  | aimNotObjectionPremise (reply claim : String)
  | tooManySuppositions (n : Nat)
  deriving Repr, DecidableEq

def AError.message : AError → String
  | .duplicateId k i => s!"{k} '{i}' is defined more than once"
  | .undefinedClaim o i => s!"'{o}' refers to undefined claim '{i}'"
  | .undefinedSupport o i => s!"'{o}' refers to undefined support '{i}'"
  | .undefinedObjection o i => s!"'{o}' refers to undefined objection '{i}'"
  | .missingLocation i => s!"'{i}' comes from the document but has an empty location"
  | .documentRefersToProposal o i => s!"'{o}' comes from the document but refers to the proposal '{i}'"
  | .noPremises s => s!"Support '{s}' has no premises"
  | .dischargesNonSupposition s c => s!"Support '{s}' discharges '{c}', which is not a supposition"
  | .aimNotObjectionPremise r c => s!"Reply '{r}' aims at '{c}', which is not a premise of its objection"
  | .tooManySuppositions n => s!"The argument has {n} suppositions; at most 16 are supported"

/-- 木が型の射の像になっていない理由(`Verify/Image.lean`)。 -/
inductive ImageError
  /-- 節の支えがない。 -/
  | undefinedSupport (s : String)
  /-- 節の子の根が、支えの前提に順に一致しない。 -/
  | wrongChildren (s : String)
  /-- 木の根が射の出力の像でない(`got` が根、`expected` が出力の像)。 -/
  | wrongRoot (got expected : String)
  /-- 葉が、射の入力の像でも、前提でも、仮定でもない。 -/
  | badLeaf (c : String)
  /-- 射の入力でない仮定が、根で開いたまま。 -/
  | openSupposition (c : String)
  /-- 射の入力の像が、葉に現れない。 -/
  | missingInput (c : String)
  deriving Repr, DecidableEq

/-- 論証の型との対応の誤り(`Verify/Match.lean`)。`m` は対応の ID、`s` は型の ID、`r` は役割、`f` は射、
`c` は主張の ID。 -/
inductive MError
  | unknownScheme (m s : String)
  | unknownRole (m s r : String)
  | unknownArrow (m s f : String)
  | roleUndefinedClaim (m r c : String)
  | roleWrongKind (m r c : String) (expected : Role)
  | arrowRoleUnmapped (m f r : String)
  | arrowImage (m f : String) (e : ImageError)
  | arrowMissingDischarge (m f c : String)
  deriving Repr, DecidableEq

/-- 対応の誤りの文言。README の「型との照らし合わせの誤りの文言」の表と、`Test/ErrorTest.lean` が突き合わせる。 -/
def MError.message : MError → String
  | .unknownScheme m s => s!"Match '{m}' refers to unknown scheme '{s}'"
  | .unknownRole m s r => s!"Match '{m}' maps role '{r}', which scheme '{s}' does not have"
  | .unknownArrow m s f => s!"Match '{m}' maps arrow '{f}', which scheme '{s}' does not have"
  | .roleUndefinedClaim m r c => s!"Match '{m}' maps role '{r}' to undefined claim '{c}'"
  | .roleWrongKind m r c k => s!"Match '{m}' maps role '{r}' to '{c}', which is not a {k.name}"
  | .arrowRoleUnmapped m f r => s!"Match '{m}' maps arrow '{f}' but not its role '{r}'"
  | .arrowImage m f (.undefinedSupport s) => s!"Arrow '{f}' of match '{m}' uses undefined support '{s}'"
  | .arrowImage m f (.wrongChildren s) =>
    s!"Arrow '{f}' of match '{m}': the children of support '{s}' do not match its premises"
  | .arrowImage m f (.wrongRoot g e) => s!"Arrow '{f}' of match '{m}' ends at '{g}', expected '{e}'"
  | .arrowImage m f (.badLeaf c) =>
    s!"Arrow '{f}' of match '{m}' has leaf '{c}', which is neither an input of the arrow, a premise, nor a supposition"
  | .arrowImage m f (.openSupposition c) => s!"Arrow '{f}' of match '{m}' leaves supposition '{c}' open"
  | .arrowImage m f (.missingInput c) => s!"Arrow '{f}' of match '{m}' does not use its input '{c}'"
  | .arrowMissingDischarge m f c => s!"Arrow '{f}' of match '{m}' does not discharge '{c}'"

end CatdocArgue
