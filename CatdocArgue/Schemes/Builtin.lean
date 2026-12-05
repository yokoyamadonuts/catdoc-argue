import CatdocArgue.Scheme

/-! # 組み込みの論証の型(7つ)

資料の種類によらない論証の型。資料の種類ごとの型の組は、データとして後から足す。 -/

namespace CatdocArgue

private def r (id label : String) (role : Option Role := none) : SRole := { id, label, role }

private def f (id label : String) (premises : List String) (conclusion : String)
    (discharges : List String := []) : SArrow :=
  { id, label, premises, conclusion, discharges }

def reductio : Scheme where
  id := "reductio"
  name := "帰謬法"
  description := "否定したい主張を仮定し、そこから矛盾を導いて、その否定を結論する。"
  roles := [
    r "assumption" "否定したい主張を仮定する" (some .supposition),
    r "contradiction" "仮定から導いた矛盾",
    r "negation" "仮定の否定"]
  arrows := [
    f "derive" "仮定から矛盾を導く" ["assumption"] "contradiction",
    f "conclude" "矛盾から仮定の否定を結論し、仮定を解消する" ["contradiction"] "negation" ["assumption"]]

def cases : Scheme where
  id := "cases"
  name := "場合分け"
  description := "選言のどちらの場合を仮定しても同じ結論に至ることを示し、その結論を引き出す。ジレンマもこの形。"
  roles := [
    r "disjunction" "場合を尽くす選言(A か B か)",
    r "caseA" "場合 A を仮定する" (some .supposition),
    r "caseB" "場合 B を仮定する" (some .supposition),
    r "underA" "場合 A から導いた結論",
    r "underB" "場合 B から導いた結論",
    r "conclusion" "どちらの場合でも成り立つ結論"]
  arrows := [
    f "fromA" "場合 A から結論を導く" ["caseA"] "underA",
    f "fromB" "場合 B から結論を導く" ["caseB"] "underB",
    f "join" "選言と2つの場合の結論から結論を引き出し、場合の仮定を解消する"
      ["disjunction", "underA", "underB"] "conclusion" ["caseA", "caseB"]]

def counterexample : Scheme where
  id := "counterexample"
  name := "反例による反駁"
  description := "一般的な主張に当てはまらない事例を挙げて、その主張を退ける。"
  roles := [
    r "general" "退けたい一般的な主張",
    r "instance" "一般的な主張に当てはまらない事例",
    r "rejection" "一般的な主張を退けること"]
  arrows := [
    f "refute" "事例から一般的な主張を退ける" ["instance"] "rejection"]

def causal : Scheme where
  id := "causal"
  name := "因果の主張"
  description := "相関と仕組みを示し、ほかの説明を除いて、原因と結果の関係を主張する。"
  roles := [
    r "correlation" "2つの事柄が一緒に起きること",
    r "mechanism" "原因が結果を生む仕組み",
    r "alternativesExcluded" "偶然、逆の因果、共通の原因などのほかの説明を除くこと",
    r "causalClaim" "原因と結果の関係の主張"]
  arrows := [
    f "infer" "相関、仕組み、ほかの説明の除外から因果を主張する"
      ["correlation", "mechanism", "alternativesExcluded"] "causalClaim"]

def abduction : Scheme where
  id := "abduction"
  name := "最善の説明への推論"
  description := "観察を説明する仮説を、ほかの仮説と比べていちばん良い説明として受け入れる。"
  roles := [
    r "observation" "説明したい観察",
    r "hypothesis" "観察を説明する仮説",
    r "rivals" "ほかの仮説",
    r "comparison" "仮説がほかの仮説より良い説明であること",
    r "acceptance" "仮説を受け入れること"]
  arrows := [
    f "compare" "仮説をほかの仮説と比べる" ["hypothesis", "rivals"] "comparison",
    f "accept" "観察と比べた結果から仮説を受け入れる" ["observation", "comparison"] "acceptance"]

def analogy : Scheme where
  id := "analogy"
  name := "類推"
  description := "よく知られたものと似ていることから、そのものの性質が対象にもあると結論する。"
  roles := [
    r "source" "よく知られた、比べる元のもの",
    r "similarity" "対象と元のものが似ていること",
    r "sourceProperty" "元のものが持つ性質",
    r "conclusion" "対象もその性質を持つこと"]
  arrows := [
    f "transfer" "似ていることと元のものの性質から、対象の性質を結論する"
      ["similarity", "sourceProperty"] "conclusion"]

def comparison : Scheme where
  id := "comparison"
  name := "比較による選択"
  description := "選択肢を基準で比べて1つに決める。設計資料の ADR がこの形。"
  roles := [
    r "options" "選択肢",
    r "criteria" "評価の基準",
    r "evaluation" "選択肢を基準で評価した結果",
    r "decision" "選んだ選択肢"]
  arrows := [
    f "evaluate" "選択肢を基準で評価する" ["options", "criteria"] "evaluation",
    f "decide" "評価の結果から1つを選ぶ" ["evaluation"] "decision"]

/-- 組み込みの型。この順に一覧を返す。 -/
def builtinSchemes : List Scheme :=
  [reductio, cases, counterexample, causal, abduction, analogy, comparison]

/-- 組み込みの型は、どれも整っている。 -/
theorem builtinSchemes_wellFormed : ∀ s ∈ builtinSchemes, s.WellFormed := by
  decide

/-- 組み込みの型の ID は重複しない。 -/
theorem builtinSchemes_ids_nodup : (builtinSchemes.map (·.id)).Nodup := by
  decide

/-- ID が `id` の組み込みの型。 -/
def findScheme (id : String) : Option Scheme := builtinSchemes.find? (·.id = id)

end CatdocArgue
