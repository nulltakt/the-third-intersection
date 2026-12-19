import Lean
import ThirdIntersection

open Lean
set_option maxHeartbeats 0

run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut theorems : Nat := 0
  let mut axioms : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`ThirdIntersection).isPrefixOf mod do continue
    modules := modules + 1
    for c in data.constants do
      if c.isAxiom then throwError "extra axiom {c.name}"
      if c.isTheorem then
        theorems := theorems + 1
        for n in ← collectAxioms c.name do
          unless #[`propext, `Classical.choice, `Quot.sound].contains n do
            throwError "{c.name} uses {n}"
          axioms := axioms.insert n
  let entries ← IO.FS.lines "../verification/declarations.tsv"
  unless entries[0]? == some "sections\tdeclaration\taxioms" do throwError "invalid index header"
  let output ← IO.Process.run { cmd := "lean", args := #["ThirdIntersection.lean"] }
  let requested := (output.splitOn "\n").toArray.filter (·.startsWith "'")
  unless entries.size == requested.size + 1 do throwError "index size differs from the entry point"
  let tex ← IO.FS.readFile "../third_intersection.tex"
  let sectionCount := (tex.splitOn "\\section{").length - 1
  let mut names : NameSet := {}
  for row in entries[1:], report in requested do
    let [sections, name, expected] := row.splitOn "\t" | throwError "invalid index row {row}"
    let bounds := (sections.splitOn "–").map String.toNat?
    let valid : Bool := match bounds with
      | [some n] => 1 ≤ n && n ≤ sectionCount
      | [some a, some b] => 1 ≤ a && a < b && b ≤ sectionCount
      | _ => false
    unless valid do throwError "invalid sections {sections} for {name}"
    unless report.startsWith s!"'{name}' " do throwError "expected {name}, found {report}"
    if names.contains name.toName then throwError "duplicate index entry {name}"
    names := names.insert name.toName
    let c ← getConstInfo name.toName
    unless c.isTheorem do throwError "{name} is not a theorem"
    let actual := (← collectAxioms c.name).toList.map toString
    let listed := if expected == "none" then [] else expected.splitOn ", "
    unless actual.mergeSort == listed.mergeSort do throwError "unexpected axioms for {name}: {actual}"
  if names.isEmpty then throwError "empty index"
  logInfo m!"{modules} modules, {theorems} theorem constants including generated proofs, {names.toList.length} indexed declarations"
  logInfo m!"Axioms used: {axioms.toList}"
