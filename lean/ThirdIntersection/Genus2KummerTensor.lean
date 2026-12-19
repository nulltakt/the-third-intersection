namespace ThirdIntersection.Genus2Kummer

structure Pt4 where
  x : Int
  y : Int
  z : Int
  t : Int
  deriving Repr, DecidableEq

/-- Vanishing minors allow zero tuples. Projective equality also requires both tuples to be nonzero. -/
def minorsVanish4 (P Q : Pt4) : Prop :=
  P.x * Q.y = P.y * Q.x ∧ P.x * Q.z = P.z * Q.x ∧ P.x * Q.t = P.t * Q.x ∧
  P.y * Q.z = P.z * Q.y ∧ P.y * Q.t = P.t * Q.y ∧ P.z * Q.t = P.t * Q.z

/-- 4D Hadamard tensor transform H_4(x, y, z, t). -/
def had4 (P : Pt4) : Pt4 :=
  ⟨P.x + P.y + P.z + P.t,
   P.x + P.y - P.z - P.t,
   P.x - P.y + P.z - P.t,
   P.x - P.y - P.z + P.t⟩

def pt4Dot (P Q : Pt4) : Int :=
  P.x * Q.x + P.y * Q.y + P.z * Q.z + P.t * Q.t

def pt4Sq (P : Pt4) : Pt4 := ⟨P.x * P.x, P.y * P.y, P.z * P.z, P.t * P.t⟩
def pt4Scale (k : Int) (P : Pt4) : Pt4 := ⟨k * P.x, k * P.y, k * P.z, k * P.t⟩

theorem hadamard4_involution_and_parseval (P Q : Pt4) :
    had4 (had4 P) = pt4Scale 4 P ∧
    pt4Dot (had4 P) (had4 Q) = 4 * pt4Dot P Q := by
  unfold had4 pt4Scale pt4Dot
  refine ⟨?_, by grind⟩
  simp only [Pt4.mk.injEq]; exact ⟨by grind, by grind, by grind, by grind⟩

def dualTheta (a b c d : Int) : Pt4 := had4 ⟨a * a, b * b, c * c, d * d⟩

def kDF (a b c d : Int) : Int := a * a * d * d - b * b * c * c
def kDG (a b c d : Int) : Int := a * a * c * c - b * b * d * d
def kDH (a b c d : Int) : Int := a * a * b * b - c * c * d * d

def kDen (a b c d : Int) : Int := kDF a b c d * kDG a b c d * kDH a b c d
def kFNum (a b c d : Int) : Int := (a ^ 4 - b ^ 4 - c ^ 4 + d ^ 4) * kDG a b c d * kDH a b c d
def kGNum (a b c d : Int) : Int := (a ^ 4 - b ^ 4 + c ^ 4 - d ^ 4) * kDF a b c d * kDH a b c d
def kHNum (a b c d : Int) : Int := (a ^ 4 + b ^ 4 - c ^ 4 - d ^ 4) * kDF a b c d * kDG a b c d
def kENum (a b c d : Int) : Int :=
  let D := dualTheta a b c d
  a * b * c * d * D.x * D.y * D.z * D.t

def kummerQuartic (a b c d : Int) (P : Pt4) : Int :=
  kDen a b c d * (P.x ^ 4 + P.y ^ 4 + P.z ^ 4 + P.t ^ 4) +
  2 * kENum a b c d * P.x * P.y * P.z * P.t -
  kFNum a b c d * (P.x ^ 2 * P.t ^ 2 + P.y ^ 2 * P.z ^ 2) -
  kGNum a b c d * (P.x ^ 2 * P.z ^ 2 + P.y ^ 2 * P.t ^ 2) -
  kHNum a b c d * (P.x ^ 2 * P.y ^ 2 + P.z ^ 2 * P.t ^ 2)

/-- Exact partial derivatives of the cleared-denominator Kummer quartic K_{a,b,c,d}(P). -/
def kummerDx (a b c d : Int) (P : Pt4) : Int :=
  4 * kDen a b c d * P.x ^ 3 + 2 * kENum a b c d * P.y * P.z * P.t -
  2 * kFNum a b c d * P.x * P.t ^ 2 - 2 * kGNum a b c d * P.x * P.z ^ 2 - 2 * kHNum a b c d * P.x * P.y ^ 2

def kummerDy (a b c d : Int) (P : Pt4) : Int :=
  4 * kDen a b c d * P.y ^ 3 + 2 * kENum a b c d * P.x * P.z * P.t -
  2 * kFNum a b c d * P.y * P.z ^ 2 - 2 * kGNum a b c d * P.y * P.t ^ 2 - 2 * kHNum a b c d * P.y * P.x ^ 2

def kummerDz (a b c d : Int) (P : Pt4) : Int :=
  4 * kDen a b c d * P.z ^ 3 + 2 * kENum a b c d * P.x * P.y * P.t -
  2 * kFNum a b c d * P.z * P.y ^ 2 - 2 * kGNum a b c d * P.z * P.x ^ 2 - 2 * kHNum a b c d * P.z * P.t ^ 2

def kummerDt (a b c d : Int) (P : Pt4) : Int :=
  4 * kDen a b c d * P.t ^ 3 + 2 * kENum a b c d * P.x * P.y * P.z -
  2 * kFNum a b c d * P.t * P.x ^ 2 - 2 * kGNum a b c d * P.t * P.y ^ 2 - 2 * kHNum a b c d * P.t * P.z ^ 2

theorem kummer_quartic_and_gradient_at_theta (a b c d : Int) :
    let O : Pt4 := ⟨a, b, c, d⟩
    kummerQuartic a b c d O = 0 ∧
    kummerDx a b c d O = 0 ∧
    kummerDy a b c d O = 0 ∧
    kummerDz a b c d O = 0 ∧
    kummerDt a b c d O = 0 := by
  dsimp only
  unfold kummerQuartic kummerDx kummerDy kummerDz kummerDt kDen kFNum kGNum kHNum kENum kDF kDG kDH dualTheta had4
  exact ⟨by grind, by grind, by grind, by grind, by grind⟩

def kPerm1 (P : Pt4) : Pt4 := ⟨P.y, P.x, P.t, P.z⟩
def kPerm2 (P : Pt4) : Pt4 := ⟨P.z, P.t, P.x, P.y⟩
def kPerm3 (P : Pt4) : Pt4 := ⟨P.t, P.z, P.y, P.x⟩
def kSign1 (P : Pt4) : Pt4 := ⟨P.x, P.y, -P.z, -P.t⟩
def kSign2 (P : Pt4) : Pt4 := ⟨P.x, -P.y, P.z, -P.t⟩
def kSign3 (P : Pt4) : Pt4 := ⟨P.x, -P.y, -P.z, P.t⟩

theorem kummer_quartic_permutations_and_signs (a b c d : Int) (P : Pt4) :
    kummerQuartic a b c d (kPerm1 P) = kummerQuartic a b c d P ∧
    kummerQuartic a b c d (kPerm2 P) = kummerQuartic a b c d P ∧
    kummerQuartic a b c d (kPerm3 P) = kummerQuartic a b c d P ∧
    kummerQuartic a b c d (kSign1 P) = kummerQuartic a b c d P ∧
    kummerQuartic a b c d (kSign2 P) = kummerQuartic a b c d P ∧
    kummerQuartic a b c d (kSign3 P) = kummerQuartic a b c d P := by
  unfold kummerQuartic kPerm1 kPerm2 kPerm3 kSign1 kSign2 kSign3
  exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Gaudry's 4D Hadamard biquadratic differential-addition tensor B(P, Q) (cleared of denominators). -/
def kummerBiquad (a b c d : Int) (P Q : Pt4) : Pt4 :=
  let D := dualTheta a b c d
  let uP := had4 (pt4Sq P)
  let uQ := had4 (pt4Sq Q)
  had4 ⟨D.y * D.z * D.t * uP.x * uQ.x,
        D.x * D.z * D.t * uP.y * uQ.y,
        D.x * D.y * D.t * uP.z * uQ.z,
        D.x * D.y * D.z * uP.t * uQ.t⟩

def kummerDbl (a b c d : Int) (P : Pt4) : Pt4 :=
  let v := kummerBiquad a b c d P P
  ⟨b * c * d * v.x, a * c * d * v.y, a * b * d * v.z, a * b * c * v.t⟩

/-- Gaudry's Genus-2 Hadamard differential addition xADD(P, Q, P-Q). -/
def kummerDiffAdd (a b c d : Int) (P Q PmQ : Pt4) : Pt4 :=
  let v := kummerBiquad a b c d P Q
  ⟨PmQ.y * PmQ.z * PmQ.t * v.x,
   PmQ.x * PmQ.z * PmQ.t * v.y,
   PmQ.x * PmQ.y * PmQ.t * v.z,
   PmQ.x * PmQ.y * PmQ.z * v.t⟩

theorem kummer_doubling_signs_and_minors (a b c d : Int) (P : Pt4) :
    let O : Pt4 := ⟨a, b, c, d⟩
    kummerDiffAdd a b c d P P O = kummerDbl a b c d P ∧
    kummerDbl a b c d (kSign1 P) = kummerDbl a b c d P ∧
    kummerDbl a b c d (kSign2 P) = kummerDbl a b c d P ∧
    kummerDbl a b c d (kSign3 P) = kummerDbl a b c d P ∧
    minorsVanish4 (kummerDbl a b c d O) O ∧
    minorsVanish4 (kummerDbl a b c d (kPerm1 O)) O ∧
    minorsVanish4 (kummerDbl a b c d (kPerm2 O)) O ∧
    minorsVanish4 (kummerDbl a b c d (kPerm3 O)) O := by
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold kummerDbl kummerBiquad pt4Sq kSign1; simp only [Pt4.mk.injEq]; exact ⟨by grind, by grind, by grind, by grind⟩
  · unfold kummerDbl kummerBiquad pt4Sq kSign2; simp only [Pt4.mk.injEq]; exact ⟨by grind, by grind, by grind, by grind⟩
  · unfold kummerDbl kummerBiquad pt4Sq kSign3; simp only [Pt4.mk.injEq]; exact ⟨by grind, by grind, by grind, by grind⟩
  · unfold minorsVanish4 kummerDbl kummerBiquad dualTheta had4 pt4Sq; exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
  · unfold minorsVanish4 kummerDbl kummerBiquad dualTheta had4 pt4Sq kPerm1; exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
  · unfold minorsVanish4 kummerDbl kummerBiquad dualTheta had4 pt4Sq kPerm2; exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩
  · unfold minorsVanish4 kummerDbl kummerBiquad dualTheta had4 pt4Sq kPerm3; exact ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

end ThirdIntersection.Genus2Kummer
