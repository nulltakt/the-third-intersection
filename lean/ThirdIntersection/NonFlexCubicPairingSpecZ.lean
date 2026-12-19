namespace ThirdIntersection.NonFlexCubicPairingSpecZ

open Lean.Grind

section UniversalPairingAlgebra

variable {R : Type} [CommRing R]

theorem miller_cocycle_exact_div_ring (P O Tm Tn Tmn m n : R) :
    let dm := m * P - Tm - (m - 1) * O
    let dn := n * P - Tn - (n - 1) * O
    let g  := Tm + Tn - Tmn - O
    dm + dn + g = (m + n) * P - Tmn - (m + n - 1) * O ∧
    (Tm = O → dm = m * (P - O)) := by
  dsimp only
  constructor
  · grind
  · intro h; rw [h]; grind

end UniversalPairingAlgebra

end ThirdIntersection.NonFlexCubicPairingSpecZ
