import CatdocArgue.Modal.Derivation

/-! # 導出の検査器

`checkNode` は木を下から検査する。部分木を左から順に検査し、すべて通ったら、その節の規則を当てる(`step`)。
最初に見つけた誤りだけを返す(その段より上は、その段の結論を信用できないため)。

部分木の検査の結果(`Checked`)は、解消されていない仮定(`open`。ラベルと判断)、`premise` の葉(`premises`)、
結論(`concl`)である。規則の条件は、健全性の証明(`Soundness.lean`)に要るものをすべて含む:

- 判断の一致は、世界が同じで式が α同値であること(`Judgment.eqv`)。
- 仮定を解消するとき、解消するラベルは部分木の解消されていない仮定に現れなければならず(`unknownDischarge`)、
  そのラベルの仮定はすべて、規則が置く仮定と一致しなければならない(`badShape`)。
- 固有変数 `a`(`forallI`、`existsE`)は、結論、量化子の本体、解消されずに残る仮定、`premise` の葉に現れない。
- 新しい世界 `v`(`boxI`、`diaE`)は、`@`、規則の前提の世界、結論の世界、解消されずに残る仮定の世界と異なる。 -/

namespace CatdocArgue.Modal

/-- `premise` の葉:段の位置、入力の綴り、読んだ式。 -/
structure PremiseUse where
  step : String
  text : String
  formula : Formula
  deriving Repr, DecidableEq

structure Checked where
  /-- 解消されていない `hyp`(ラベル、判断)。 -/
  «open» : List (String × Judgment)
  /-- `premise` の葉。 -/
  premises : List PremiseUse
  concl : Judgment
  deriving Repr, DecidableEq

/-- 書かれた判断を読む。 -/
def parseStated (p : String) (r : Rule) : Stated → Except DError Judgment
  | .holds w text => match parseFormula text with
    | .ok a => .ok (.holds w a)
    | .error e => .error (.unreadableFormula p r e)
  | .rel w v => .ok (.rel w v)

def Stated.text : Stated → String
  | .holds _ t => t
  | .rel _ _ => ""

/-! ## 仮定を解消しない規則

`fitX ks j`:前提の結論 `ks` と書かれた結論 `j` について、前提が規則の形でなければ `none`、
形は合うが結論が規則から出なければ `some false`、出れば `some true`。 -/

def fitBotE : List Judgment → Judgment → Option Bool
  | [.holds _ .bot], _ => some true
  | _, _ => none

def fitAndI : List Judgment → Judgment → Option Bool
  | [.holds w a, .holds w' b], j => if w = w' then some (j.eqv (.holds w (.and a b))) else none
  | _, _ => none

def fitAndE1 : List Judgment → Judgment → Option Bool
  | [.holds w (.and a _)], j => some (j.eqv (.holds w a))
  | _, _ => none

def fitAndE2 : List Judgment → Judgment → Option Bool
  | [.holds w (.and _ b)], j => some (j.eqv (.holds w b))
  | _, _ => none

def fitOrI1 : List Judgment → Judgment → Option Bool
  | [.holds w a], .holds w' (.or a' _) => some (w == w' && a.alphaEq a')
  | [.holds _ _], _ => some false
  | _, _ => none

def fitOrI2 : List Judgment → Judgment → Option Bool
  | [.holds w b], .holds w' (.or _ b') => some (w == w' && b.alphaEq b')
  | [.holds _ _], _ => some false
  | _, _ => none

def fitImpE : List Judgment → Judgment → Option Bool
  | [.holds w (.imp a b), .holds w' a'], j =>
    if w = w' ∧ a.alphaEq a' = true then some (j.eqv (.holds w b)) else none
  | _, _ => none

def fitForallE (t : String) : List Judgment → Judgment → Option Bool
  | [.holds w (.all _ a)], j => some (j.eqv (.holds w (a.instantiate t)))
  | _, _ => none

def fitExistsI (t : String) : List Judgment → Judgment → Option Bool
  | [.holds w a'], .holds w' (.ex _ a) => some (w == w' && a'.alphaEq (a.instantiate t))
  | [.holds _ _], _ => some false
  | _, _ => none

def fitBoxE : List Judgment → Judgment → Option Bool
  | [.holds w (.box a), .rel w' v], j => if w = w' then some (j.eqv (.holds v a)) else none
  | _, _ => none

def fitDiaI : List Judgment → Judgment → Option Bool
  | [.holds v a, .rel w v'], j => if v = v' then some (j.eqv (.holds w (.dia a))) else none
  | _, _ => none

def fitRefl : List Judgment → Judgment → Option Bool
  | [], .rel w v => some (w == v)
  | [], _ => some false
  | _, _ => none

def fitTrans : List Judgment → Judgment → Option Bool
  | [.rel w v, .rel v' u], j => if v = v' then some (j.eqv (.rel w u)) else none
  | _, _ => none

def fitSym : List Judgment → Judgment → Option Bool
  | [.rel w v], j => some (j.eqv (.rel v w))
  | _, _ => none

/-- 仮定を解消しない規則の段。結果の仮定と葉は、前提の部分木のものを順につないだもの。 -/
def simpleStep (p : String) (r : Rule) (fit : Option Bool) (j : Judgment) (cs : List Checked) :
    Except DError Checked :=
  match fit with
  | none => .error (.badShape p r)
  | some false => .error (.wrongConclusion p r)
  | some true => .ok { «open» := cs.flatMap (·.«open»), premises := cs.flatMap (·.premises), concl := j }

/-! ## 仮定の解消と、新しい名前 -/

/-- 解消されずに残る仮定:ラベルが `ls` にないもの。 -/
def restOpen (hs : List (String × Judgment)) (ls : List String) : List (String × Judgment) :=
  hs.filter fun e => !(ls.contains e.1)

/-- ラベル `x.1` の仮定はすべて `x.2` と一致する。 -/
def dischargeOk (hs : List (String × Judgment)) (ds : List (String × Judgment)) : Bool :=
  ds.all fun x => hs.all fun e => e.1 != x.1 || e.2.eqv x.2

/-- 部分木の仮定 `hs` から、`ds`(ラベルと、規則が置く判断)を解消し、残る仮定を返す。 -/
def discharge (p : String) (r : Rule) (hs : List (String × Judgment)) (ds : List (String × Judgment)) :
    Except DError (List (String × Judgment)) :=
  match ds.find? (fun x => !(hs.any (·.1 == x.1))) with
  | some x => .error (.unknownDischarge p r x.1)
  | none => if dischargeOk hs ds then .ok (restOpen hs (ds.map (·.1))) else .error (.badShape p r)

/-- 名前 `a` が、`ns`、仮定 `hs`、`premise` の葉 `ps` のどれにも現れない。 -/
def freshName (a : String) (ns : List String) (hs : List (String × Judgment)) (ps : List PremiseUse) : Bool :=
  !(ns.contains a) && hs.all (fun e => !(e.2.names.contains a)) && ps.all (fun q => !(q.formula.names.contains a))

/-- 世界 `v` が、`@`、`ws`、仮定 `hs` の世界のどれとも異なる。`premise` の葉はいつも `@` にある。 -/
def freshWorld (v : String) (ws : List String) (hs : List (String × Judgment)) : Bool :=
  v != "@" && !(ws.contains v) && hs.all (fun e => !(e.2.worlds.contains v))

/-! ## 規則ごとの段 -/

def stepHyp (p : String) (d : DNode) (j : Judgment) (cs : List Checked) : Except DError Checked :=
  match d.label with
  | none => .error (.missingField p .hyp "label")
  | some l => match cs with
    | [] => .ok { «open» := [(l, j)], premises := [], concl := j }
    | _ => .error (.badShape p .hyp)

def stepPremise (p : String) (d : DNode) (j : Judgment) (cs : List Checked) : Except DError Checked :=
  match cs with
  | [] => match j with
    | .holds w a =>
      if w = "@" then .ok { «open» := [], premises := [⟨p, d.concl.text, a⟩], concl := j }
      else .error (.wrongConclusion p .premise)
    | _ => .error (.wrongConclusion p .premise)
  | _ => .error (.badShape p .premise)

/-- `[h: w:A] w:B ⟹ w:A→B`。解消する仮定は0個(空の解消)か1個。 -/
def stepImpI (p : String) (d : DNode) (j : Judgment) (cs : List Checked) : Except DError Checked :=
  match cs with
  | [c] => match c.concl with
    | .holds w b' => match j with
      | .holds w2 (.imp a b) =>
        if w = w2 ∧ b'.alphaEq b = true then
          if d.discharges.length ≤ 1 then
            match discharge p .impI c.«open» (d.discharges.map fun h => (h, .holds w2 a)) with
            | .ok rest => .ok { «open» := rest, premises := c.premises, concl := j }
            | .error e => .error e
          else .error (.badShape p .impI)
        else .error (.wrongConclusion p .impI)
      | _ => .error (.wrongConclusion p .impI)
    | _ => .error (.badShape p .impI)
  | _ => .error (.badShape p .impI)

/-- `[h: w:¬A] v:⊥ ⟹ w:A`。解消する仮定は0個か1個。 -/
def stepRaa (p : String) (d : DNode) (j : Judgment) (cs : List Checked) : Except DError Checked :=
  match cs with
  | [c] => match c.concl with
    | .holds _ .bot => match j with
      | .holds w a =>
        if d.discharges.length ≤ 1 then
          match discharge p .raa c.«open» (d.discharges.map fun h => (h, .holds w a.neg)) with
          | .ok rest => .ok { «open» := rest, premises := c.premises, concl := j }
          | .error e => .error e
        else .error (.badShape p .raa)
      | _ => .error (.wrongConclusion p .raa)
    | _ => .error (.badShape p .raa)
  | _ => .error (.badShape p .raa)

/-- `w:A∨B, [h1: w:A] J, [h2: w:B] J ⟹ J` -/
def stepOrE (p : String) (d : DNode) (j : Judgment) (cs : List Checked) : Except DError Checked :=
  match d.discharges with
  | [] => .error (.missingField p .orE "discharges")
  | [h1, h2] => match cs with
    | [c0, c1, c2] => match c0.concl with
      | .holds w (.or a b) =>
        if c1.concl.eqv j = true ∧ c2.concl.eqv j = true then
          match discharge p .orE c1.«open» [(h1, .holds w a)] with
          | .ok rest1 => match discharge p .orE c2.«open» [(h2, .holds w b)] with
            | .ok rest2 =>
              .ok { «open» := c0.«open» ++ rest1 ++ rest2,
                    premises := c0.premises ++ c1.premises ++ c2.premises, concl := j }
            | .error e => .error e
          | .error e => .error e
        else .error (.wrongConclusion p .orE)
      | _ => .error (.badShape p .orE)
    | _ => .error (.badShape p .orE)
  | _ => .error (.badShape p .orE)

/-- `w:A[a/x] ⟹ w:∀x A`(`a` は固有変数) -/
def stepForallI (p : String) (d : DNode) (j : Judgment) (cs : List Checked) : Except DError Checked :=
  match d.fresh with
  | none => .error (.missingField p .forallI "fresh")
  | some a => match cs with
    | [c] => match c.concl with
      | .holds w b' => match j with
        | .holds w2 (.all _ body) =>
          if w = w2 ∧ b'.alphaEq (body.instantiate a) = true then
            if freshName a body.names c.«open» c.premises then
              .ok { «open» := c.«open», premises := c.premises, concl := j }
            else .error (.notFresh p .forallI a)
          else .error (.wrongConclusion p .forallI)
        | _ => .error (.wrongConclusion p .forallI)
      | _ => .error (.badShape p .forallI)
    | _ => .error (.badShape p .forallI)

/-- `w:∃x A, [h: w:A[a/x]] J ⟹ J`(`a` は固有変数) -/
def stepExistsE (p : String) (d : DNode) (j : Judgment) (cs : List Checked) : Except DError Checked :=
  match d.fresh with
  | none => .error (.missingField p .existsE "fresh")
  | some a => match d.discharges with
    | [] => .error (.missingField p .existsE "discharges")
    | [h] => match cs with
      | [c0, c1] => match c0.concl with
        | .holds w (.ex _ body) =>
          if c1.concl.eqv j = true then
            match discharge p .existsE c1.«open» [(h, .holds w (body.instantiate a))] with
            | .ok rest =>
              if freshName a (body.names ++ j.names) rest c1.premises then
                .ok { «open» := c0.«open» ++ rest, premises := c0.premises ++ c1.premises, concl := j }
              else .error (.notFresh p .existsE a)
            | .error e => .error e
          else .error (.wrongConclusion p .existsE)
        | _ => .error (.badShape p .existsE)
      | _ => .error (.badShape p .existsE)
    | _ => .error (.badShape p .existsE)

/-- `[h: R w v] v:A ⟹ w:□A`(`v` は新しい世界) -/
def stepBoxI (p : String) (d : DNode) (j : Judgment) (cs : List Checked) : Except DError Checked :=
  match d.fresh with
  | none => .error (.missingField p .boxI "fresh")
  | some v => match d.discharges with
    | [] => .error (.missingField p .boxI "discharges")
    | [h] => match cs with
      | [c] => match c.concl with
        | .holds v' a' => match j with
          | .holds w (.box a) =>
            if v' = v ∧ a'.alphaEq a = true then
              match discharge p .boxI c.«open» [(h, .rel w v)] with
              | .ok rest =>
                if freshWorld v [w] rest then .ok { «open» := rest, premises := c.premises, concl := j }
                else .error (.notFresh p .boxI v)
              | .error e => .error e
            else .error (.wrongConclusion p .boxI)
          | _ => .error (.wrongConclusion p .boxI)
        | _ => .error (.badShape p .boxI)
      | _ => .error (.badShape p .boxI)
    | _ => .error (.badShape p .boxI)

/-- `w:◇A, [h1: R w v, h2: v:A] J ⟹ J`(`v` は新しい世界) -/
def stepDiaE (p : String) (d : DNode) (j : Judgment) (cs : List Checked) : Except DError Checked :=
  match d.fresh with
  | none => .error (.missingField p .diaE "fresh")
  | some v => match d.discharges with
    | [] => .error (.missingField p .diaE "discharges")
    | [h1, h2] => match cs with
      | [c0, c1] => match c0.concl with
        | .holds w (.dia a) =>
          if c1.concl.eqv j = true then
            match discharge p .diaE c1.«open» [(h1, .rel w v), (h2, .holds v a)] with
            | .ok rest =>
              if freshWorld v (w :: j.worlds) rest then
                .ok { «open» := c0.«open» ++ rest, premises := c0.premises ++ c1.premises, concl := j }
              else .error (.notFresh p .diaE v)
            | .error e => .error e
          else .error (.wrongConclusion p .diaE)
        | _ => .error (.badShape p .diaE)
      | _ => .error (.badShape p .diaE)
    | _ => .error (.badShape p .diaE)

def concls (cs : List Checked) : List Judgment := cs.map (·.concl)

/-- 規則ごとの段。`j` は読んだ結論、`cs` は前提の部分木の結果。 -/
def stepRule (p : String) (d : DNode) (j : Judgment) (cs : List Checked) : Except DError Checked :=
  match d.rule with
  | .hyp => stepHyp p d j cs
  | .premise => stepPremise p d j cs
  | .botE => simpleStep p .botE (fitBotE (concls cs) j) j cs
  | .andI => simpleStep p .andI (fitAndI (concls cs) j) j cs
  | .andE1 => simpleStep p .andE1 (fitAndE1 (concls cs) j) j cs
  | .andE2 => simpleStep p .andE2 (fitAndE2 (concls cs) j) j cs
  | .orI1 => simpleStep p .orI1 (fitOrI1 (concls cs) j) j cs
  | .orI2 => simpleStep p .orI2 (fitOrI2 (concls cs) j) j cs
  | .orE => stepOrE p d j cs
  | .impI => stepImpI p d j cs
  | .impE => simpleStep p .impE (fitImpE (concls cs) j) j cs
  | .raa => stepRaa p d j cs
  | .forallI => stepForallI p d j cs
  | .forallE => match d.term with
    | some t => simpleStep p .forallE (fitForallE t (concls cs) j) j cs
    | none => .error (.missingField p .forallE "term")
  | .existsI => match d.term with
    | some t => simpleStep p .existsI (fitExistsI t (concls cs) j) j cs
    | none => .error (.missingField p .existsI "term")
  | .existsE => stepExistsE p d j cs
  | .boxI => stepBoxI p d j cs
  | .boxE => simpleStep p .boxE (fitBoxE (concls cs) j) j cs
  | .diaI => simpleStep p .diaI (fitDiaI (concls cs) j) j cs
  | .diaE => stepDiaE p d j cs
  | .refl => simpleStep p .refl (fitRefl (concls cs) j) j cs
  | .trans => simpleStep p .trans (fitTrans (concls cs) j) j cs
  | .sym => simpleStep p .sym (fitSym (concls cs) j) j cs

/-- 1つの節の段:体系で使える規則か、結論の式が読めるかを確かめ、規則を当てる。 -/
def step (s : System) (p : String) (d : DNode) (cs : List Checked) : Except DError Checked :=
  if d.rule.allowedIn s then
    match parseStated p d.rule d.concl with
    | .ok j => stepRule p d j cs
    | .error e => .error e
  else .error (.ruleNotInSystem p d.rule s)

mutual
/-- 位置 `p` の節を検査する。部分木を左から検査してから、その節の段を検査する。 -/
def checkNode (s : System) (p : String) : DNode → Except DError Checked
  | d@⟨_, _, kids, _, _, _, _⟩ =>
    match checkKids s p 0 kids with
    | .ok cs => step s p d cs
    | .error e => .error e
/-- 位置 `p` の節の、`i` 番目から後の部分木を検査する。 -/
def checkKids (s : System) (p : String) (i : Nat) : List DNode → Except DError (List Checked)
  | [] => .ok []
  | k :: ks =>
    match checkNode s s!"{p}.{i}" k with
    | .ok c => match checkKids s p (i + 1) ks with
      | .ok cs => .ok (c :: cs)
      | .error e => .error e
    | .error e => .error e
end

/-- 重なりを除く(最初に現れた順)。 -/
def dedup (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- 導出を検査する。誤りは、最初に見つけた段の誤り1つか、根で解消されていない仮定(ラベルごと)。 -/
def checkDerivation (s : System) (d : DNode) : Except (List DError) Checked :=
  match checkNode s "0" d with
  | .error e => .error [e]
  | .ok c => match c.«open» with
    | [] => .ok c
    | hs => .error ((dedup (hs.map (·.1))).map .openAssumption)

end CatdocArgue.Modal
