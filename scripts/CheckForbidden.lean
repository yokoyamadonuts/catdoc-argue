import Lean
open Lean

/-! 意味の上での禁止構文の検査。引数は根のモジュール名(`CatdocArgue`、`Main`)。
そのモジュールを読み込み、環境の全定数のうち、定義元が根の下にあるものを調べる。
`unsafe`、`partial`(整礎再帰の補助 `_unsafe_rec` と、自動生成の `ctorIdx._impl` は許す)、`@[implemented_by]`、`@[extern]`、`axiom`、
値の中の `sorryAx` / `Lean.ofReduceBool` / `Lean.trustCompiler`(`native_decide` はこれになる)があれば落とす。

`CatdocArgue` と `Main` では、読み込まれたモジュール(直接と間接)が `Init*` と `CatdocArgue*`
(`Main` ではさらに `BuildInfo` と `Main`)だけであることも確かめる(根のパッケージは `Init` だけに依存する)。

`Main` では、さらに次を確かめる。
- `Main` が直接読み込むのは `CatdocArgue` と `BuildInfo` だけ(暗黙の `Init` を除く)。
- `Main` で定義された定数は `main` だけ。
- `main` の値が参照する `CatdocArgue.*` の定数は `CatdocArgue.runBytes` だけ、`BuildInfo.*` は
  `BuildInfo.commit` だけ。つまり `Main` がライブラリから使う関数は `runBytes` だけである。
- `main` が使う定数は `mainAllowed` の中だけ。標準出力や標準エラーに別のものを書く呼び出しを足すと落ちる。
`Main` の検査には `Main.olean` が要る(`scripts/check-forbidden.sh` が `lake build +Main` で作る)。
`scripts/check-forbidden.sh` が `lake env lean --run` で走らせる。 -/

def badRefs : List Name := [`sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler]

def refsOf (ci : ConstantInfo) : Array Name :=
  let vals : List Expr := match ci with
    | .defnInfo v => [v.value]
    | .thmInfo v => [v.value]
    | .opaqueInfo v => [v.value]
    | _ => []
  (ci.type :: vals).foldl (fun acc e => acc ++ e.getUsedConstants) #[]

/-- `main` が使ってよい定数(型と値に現れるもの)。今の `Main.lean` が使うものちょうど。 -/
def mainAllowed : List Name := [
  `Applicative.toPure, `BEq.beq, `BaseIO, `Bind.bind, `Bool, `Bool.true, `BuildInfo.commit, `ByteArray,
  `CatdocArgue.runBytes, `EIO, `Eq, `IO, `IO.Error, `IO.FS.Stream, `IO.FS.Stream.flush,
  `IO.FS.Stream.putStr, `IO.FS.Stream.readBinToEnd, `IO.getStdin, `IO.getStdout, `List, `List.cons,
  `List.instBEq, `List.nil, `Monad.toApplicative, `Monad.toBind, `OfNat.ofNat, `Pure.pure,
  `Std.LinearOrderPackage.toLinearPreorderPackage, `Std.LinearPreorderPackage.toPreorderPackage,
  `Std.PreorderPackage.toBEq, `String, `String.instLinearOrderPackage, `UInt32, `UInt32.instOfNat, `Unit,
  `instDecidableEqBool, `instMonadEIO, `instMonadLiftBaseIOEIO, `instMonadLiftT,
  `instMonadLiftTOfMonadLift, `ite, `liftM]

/-- `Main` の検査(上の docstring の3点と、`main` が使う定数の許可リスト)。問題の一覧を返す。 -/
def checkMain (env : Environment) : Array String := Id.run do
  let mut problems : Array String := #[]
  match env.getModuleIdx? `Main with
  | none => problems := problems.push "FORBIDDEN Main: module not loaded"
  | some idx =>
    let imports := (env.header.moduleData[idx.toNat]!.imports.map (·.module)).toList.filter (· != `Init)
    unless imports.mergeSort (·.toString ≤ ·.toString) == [`BuildInfo, `CatdocArgue] do
      problems := problems.push s!"FORBIDDEN Main imports {imports} (expected exactly CatdocArgue and BuildInfo)"
  let mut consts : Array Name := #[]
  let mut refs : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless env.header.moduleNames[i.toNat]! == `Main do continue
    consts := consts.push n
    refs := refs ++ refsOf ci
  unless consts.toList == [`main] do
    problems := problems.push s!"FORBIDDEN Main defines {consts} (expected only main)"
  let lib := (refs.filter (·.getRoot == `CatdocArgue)).toList.eraseDups
  unless lib == [`CatdocArgue.runBytes] do
    problems := problems.push s!"FORBIDDEN Main uses {lib} from CatdocArgue (expected only CatdocArgue.runBytes)"
  -- `main` が使う定数は、今の `Main.lean` が使うものだけ(`IO.println` などの出力を足すと、ここで落ちる)。
  let extra := (refs.toList.eraseDups.filter (!mainAllowed.contains ·)).mergeSort (·.toString ≤ ·.toString)
  unless extra.isEmpty do
    problems := problems.push s!"FORBIDDEN Main uses {extra}, which the checked Main.lean does not use"
  let info := (refs.filter (·.getRoot == `BuildInfo)).toList.eraseDups
  unless info.all (· == `BuildInfo.commit) do
    problems := problems.push s!"FORBIDDEN Main uses {info} from BuildInfo (expected only BuildInfo.commit)"
  return problems

def main (args : List String) : IO UInt32 := do
  let [root] := args | IO.eprintln "usage: CheckForbidden <RootModule>"; return 2
  let rootName := root.toName
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := rootName }] {}
  let mut checked := 0
  let mut problems : Array String := #[]
  -- 読み込まれたモジュールの許可リスト。
  let allowedRoots : Option (List Name) := match root with
    | "CatdocArgue" => some [`Init, `CatdocArgue]
    | "Main" => some [`Init, `CatdocArgue, `BuildInfo, `Main]
    | _ => none
  if let some roots := allowedRoots then
    for m in env.header.moduleNames do
      unless roots.contains m.getRoot do
        problems := problems.push s!"FORBIDDEN import {m} (only {roots} are allowed under {root})"
  if root == "Main" then
    problems := problems ++ checkMain env
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless mod.getRoot == rootName do continue
    checked := checked + 1
    let mut why : Array String := #[]
    -- `X._unsafe_rec` は、整礎再帰で定義した全域な関数のコード生成用の補助定義。本体 `X` は別に調べる
    -- (`partial def X` なら、本体が `opaque` で `implemented_by` が付くので、そちらで落ちる)。
    let isRec := n.isStr && n.getString! == "_unsafe_rec"
    -- 構造体と帰納型に自動で付く `ctorIdx` は、`ctorIdx._impl`(unsafe)で実装される。この組だけ許す。
    let isCtorIdx := n.isStr && n.getString! == "ctorIdx"
    let isCtorIdxImpl := n.isStr && n.getString! == "_impl" && n.getPrefix.isStr &&
      n.getPrefix.getString! == "ctorIdx"
    if ci.isUnsafe && !isRec && !isCtorIdxImpl then why := why.push "unsafe"
    if ci.isPartial && !isRec then why := why.push "partial"
    -- `partial def X` は、`opaque X` と、コード生成用の `X._unsafe_rec` の組になる。
    if let .opaqueInfo _ := ci then
      if env.contains (Compiler.mkUnsafeRecName n) then why := why.push "partial def"
    if let .axiomInfo _ := ci then why := why.push "axiom"
    if (Compiler.implementedByAttr.getParam? env n).isSome &&
        !(isCtorIdx && Compiler.implementedByAttr.getParam? env n == some (n ++ `_impl)) then why := why.push "implemented_by"
    if isExtern env n then why := why.push "extern"
    for r in refsOf ci do
      if badRefs.contains r then why := why.push s!"uses {r}"
    unless why.isEmpty do
      problems := problems.push s!"FORBIDDEN {n} ({mod}): {", ".intercalate why.toList}"
  for p in problems.qsort (· < ·) do IO.println p
  let minChecked := if root == "Main" then 1 else 50
  if checked < minChecked then
    IO.println s!"FAIL: only {checked} constants found under {root} (module not loaded?)"
    return 1
  if problems.isEmpty then
    IO.println s!"OK: {checked} constants under {root}: no unsafe, partial, implemented_by, extern, axiom, sorryAx, ofReduceBool"
    if let some roots := allowedRoots then
      IO.println s!"OK: {env.header.moduleNames.size} modules loaded under {root}, all under {roots}"
    if root == "Main" then
      IO.println "OK: Main imports only CatdocArgue and BuildInfo, defines only main, uses only CatdocArgue.runBytes and BuildInfo.commit, and no constant outside mainAllowed"
    return 0
  return 1
