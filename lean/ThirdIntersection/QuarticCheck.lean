import ThirdIntersection.Genus3SL3SL4CuspCuttingSpecZ
import ThirdIntersection.HyperflexWeights

namespace ThirdIntersection.QuarticCheck
open ThirdIntersection.HyperflexWeights ThirdIntersection.LowerSets
open ThirdIntersection.Genus3SL3SL4CuspCuttingSpecZ

def entries (s : Slice10) : List Bool :=
  [s.b00, s.b01, s.b02, s.b03, s.b11, s.b12, s.b13, s.b22, s.b23, s.b33]

def indices (t : Slice10 × Slice10 × Slice10) : List Nat :=
  (entries t.1 ++ entries t.2.1 ++ entries t.2.2).zipIdx.filterMap
    fun (b,i) => if b then some i else none

def nested := symLowers16.flatMap fun a =>
  (symLowers16.filter (fun b => isSubSlice b a)).flatMap fun b =>
    (symLowers16.filter (fun c => isSubSlice c b)).map fun c => (a,b,c)

def remaining := nested.filter fun t => !isForcedSing7 t
def unmarked := remaining.filter fun t => !isMarked4 t
def cusps := (unmarked.map indices).filter fun l => !l.isEmpty

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem counts : nested.length = 672 ∧ remaining.length = 56 ∧
    unmarked.length = 32 ∧ cusps.length = 31 := by decide

theorem exact_coverage :
    (all31FarkasCerts.map Prod.fst).Nodup ∧
    (cusps.all fun z => (all31FarkasCerts.map Prod.fst).contains z) = true ∧
    (all31FarkasCerts.all fun c => cusps.contains c.1) = true ∧
    all31FarkasCerts.all checkOneCert = true := by
  exact ⟨by decide, by decide, by decide, all_31_generic_sl3_sl4_cusps_le_28_certified.2.1⟩

end ThirdIntersection.QuarticCheck
