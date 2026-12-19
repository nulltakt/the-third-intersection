namespace ThirdIntersection.EdwardsQ4

structure Pt4 where
  x : Int
  y : Int
  z : Int
  t : Int
deriving DecidableEq

def pt4Scale (k : Int) (P : Pt4) : Pt4 := ⟨k * P.x, k * P.y, k * P.z, k * P.t⟩

def pt4Dot (u v : Pt4) : Int := u.x * v.x + u.y * v.y + u.z * v.z + u.t * v.t

def edQ1 (P : Pt4) : Int := P.x * P.y - P.z * P.t

def edQ2 (a d : Int) (P : Pt4) : Int := a * P.x * P.x + P.y * P.y - P.z * P.z - d * P.t * P.t

def edNeg (P : Pt4) : Pt4 := ⟨-P.x, P.y, P.z, -P.t⟩

def edA (P Q : Pt4) : Int := P.x * Q.y + P.y * Q.x

def edB (a : Int) (P Q : Pt4) : Int := P.y * Q.y - a * P.x * Q.x

def edC (d : Int) (P Q : Pt4) : Int := P.z * Q.z - d * P.t * Q.t

def edD (d : Int) (P Q : Pt4) : Int := P.z * Q.z + d * P.t * Q.t

/-- The tuple represents a projective point only where it is nonzero. -/
def edAdd (a d : Int) (P Q : Pt4) : Pt4 :=
  let A := edA P Q
  let B := edB a P Q
  let C := edC d P Q
  let D := edD d P Q
  ⟨A * C, B * D, C * D, A * B⟩

def edRow0 (d : Int) (P Q : Pt4) : Pt4 := ⟨edD d P Q, 0, -(edA P Q), 0⟩

def edRow1 (a d : Int) (P Q : Pt4) : Pt4 := ⟨0, edC d P Q, -(edB a P Q), 0⟩

def edRow2 (a d : Int) (P Q : Pt4) : Pt4 := ⟨edB a P Q, 0, 0, -(edC d P Q)⟩

def edRow3 (d : Int) (P Q : Pt4) : Pt4 := ⟨0, edA P Q, 0, -(edD d P Q)⟩

def edSkl4Apply (a d : Int) (P Q R : Pt4) : Pt4 :=
  ⟨pt4Dot (edRow0 d P Q) R,
   pt4Dot (edRow1 a d P Q) R,
   pt4Dot (edRow2 a d P Q) R,
   pt4Dot (edRow3 d P Q) R⟩

def det3I (a1 a2 a3 b1 b2 b3 c1 c2 c3 : Int) : Int :=
  a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)

def wedge3 (u v w : Pt4) : Pt4 :=
  ⟨ det3I u.y u.z u.t v.y v.z v.t w.y w.z w.t,
   -det3I u.x u.z u.t v.x v.z v.t w.x w.z w.t,
    det3I u.x u.y u.t v.x v.y v.t w.x w.y w.t,
   -det3I u.x u.y u.z v.x v.y v.z w.x w.y w.z⟩

def edSkl4Det (a d : Int) (P Q : Pt4) : Int :=
  let r0 := edRow0 d P Q
  let r1 := edRow1 a d P Q
  let r2 := edRow2 a d P Q
  let r3 := edRow3 d P Q
  pt4Dot r0 (wedge3 r1 r2 r3)

theorem edwards_sklyanin_q4_exterior_product_and_kernel (a d : Int) (P Q : Pt4) :
    edSkl4Apply a d P Q (edAdd a d P Q) = ⟨0, 0, 0, 0⟩ ∧
    wedge3 (edRow0 d P Q) (edRow1 a d P Q) (edRow2 a d P Q) = pt4Scale (-(edC d P Q)) (edAdd a d P Q) ∧
    edSkl4Det a d P Q = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold edSkl4Apply pt4Dot edRow0 edRow1 edRow2 edRow3 edAdd edA edB edC edD
    simp only [Pt4.mk.injEq]; exact ⟨by grind, by grind, by grind, by grind⟩
  · unfold wedge3 det3I edRow0 edRow1 edRow2 pt4Scale edAdd edA edB edC edD
    simp only [Pt4.mk.injEq]; exact ⟨by grind, by grind, by grind, by grind⟩
  · unfold edSkl4Det pt4Dot wedge3 det3I edRow0 edRow1 edRow2 edRow3 edA edB edC edD
    grind

theorem edwards_add_formula_preserves_quadrics (a d : Int) (P Q : Pt4)
    (h1P : edQ1 P = 0) (h2P : edQ2 a d P = 0)
    (h1Q : edQ1 Q = 0) (h2Q : edQ2 a d Q = 0) :
    edQ1 (edAdd a d P Q) = 0 ∧ edQ2 a d (edAdd a d P Q) = 0 := by
  unfold edQ1 at h1P h1Q; unfold edQ2 at h2P h2Q
  refine ⟨?_, ?_⟩
  · unfold edQ1 edAdd edA edB edC edD; grind
  · unfold edQ2 edAdd edA edB edC edD
    have eZP : P.z * P.z = a * P.x * P.x + P.y * P.y - d * P.t * P.t := by omega
    have eZQ : Q.z * Q.z = a * Q.x * Q.x + Q.y * Q.y - d * Q.t * Q.t := by omega
    have eXYP : P.x * P.y = P.z * P.t := by omega
    have eXYQ : Q.x * Q.y = Q.z * Q.t := by omega
    grind

set_option maxRecDepth 32000 in

set_option maxRecDepth 32000 in

set_option maxRecDepth 32000 in

set_option maxRecDepth 32000 in

def edT2 : Pt4 := ⟨0, -1, 1, 0⟩

end ThirdIntersection.EdwardsQ4
