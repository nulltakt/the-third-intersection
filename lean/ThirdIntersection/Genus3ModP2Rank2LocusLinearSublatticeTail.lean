import ThirdIntersection.ChebyshevPrimorialAndFullModP2Range

namespace ThirdIntersection.Genus3ModP2Rank2Tail

open Lean.Grind
open ThirdIntersection.LargePrimeGeometricSieve
open ThirdIntersection.EkedahlBhargavaCompleteSieve
open ThirdIntersection.Genus3ModP2NodeTail
open ThirdIntersection.ChebyshevModP2

/-- General 3×3 determinant over a `CommRing R`. -/
def det3Gen {R : Type} [CommRing R]
    (a00 a01 a02 a10 a11 a12 a20 a21 a22 : R) : R :=
  a00 * (a11 * a22 - a12 * a21)
  - a01 * (a10 * a22 - a12 * a20)
  + a02 * (a10 * a21 - a11 * a20)

/-- General 2×2 determinant over a `CommRing R`. -/
def det2 {R : Type} [CommRing R] (a b c d : R) : R :=
  a * d - b * c

/-- 4×4 matrix entry lookup for the adapted rank-2 lift `M(1, p*y1, p*z1) = M1 + p*y1*M2 + p*z1*M3`,
    where `M1 = [[A2, p*B], [p*B^T, p*D]]`. -/
structure AdaptedRank2Net (R : Type) where
  a00 : R
  a01 : R
  a11 : R
  b00 : R
  b01 : R
  b10 : R
  b11 : R
  d00 : R
  d01 : R
  d11 : R
  e2_00 : R
  e2_01 : R
  e2_11 : R
  f2_00 : R
  f2_01 : R
  f2_10 : R
  f2_11 : R
  c2_00 : R
  c2_01 : R
  c2_11 : R
  e3_00 : R
  e3_01 : R
  e3_11 : R
  f3_00 : R
  f3_01 : R
  f3_10 : R
  f3_11 : R
  c3_00 : R
  c3_01 : R
  c3_11 : R

/-- Entry `(i, j)` (`i, j ∈ Fin 4`) of `M1 + p*y1*M2 + p*z1*M3`. -/
def liftedEntry {R : Type} [CommRing R] (N : AdaptedRank2Net R) (p y1 z1 : R) : Fin 4 → Fin 4 → R
  | ⟨0, _⟩, ⟨0, _⟩ => N.a00 + p * y1 * N.e2_00 + p * z1 * N.e3_00
  | ⟨0, _⟩, ⟨1, _⟩ => N.a01 + p * y1 * N.e2_01 + p * z1 * N.e3_01
  | ⟨0, _⟩, ⟨2, _⟩ => p * N.b00 + p * y1 * N.f2_00 + p * z1 * N.f3_00
  | ⟨0, _⟩, ⟨3, _⟩ => p * N.b01 + p * y1 * N.f2_01 + p * z1 * N.f3_01
  | ⟨1, _⟩, ⟨0, _⟩ => N.a01 + p * y1 * N.e2_01 + p * z1 * N.e3_01
  | ⟨1, _⟩, ⟨1, _⟩ => N.a11 + p * y1 * N.e2_11 + p * z1 * N.e3_11
  | ⟨1, _⟩, ⟨2, _⟩ => p * N.b10 + p * y1 * N.f2_10 + p * z1 * N.f3_10
  | ⟨1, _⟩, ⟨3, _⟩ => p * N.b11 + p * y1 * N.f2_11 + p * z1 * N.f3_11
  | ⟨2, _⟩, ⟨0, _⟩ => p * N.b00 + p * y1 * N.f2_00 + p * z1 * N.f3_00
  | ⟨2, _⟩, ⟨1, _⟩ => p * N.b10 + p * y1 * N.f2_10 + p * z1 * N.f3_10
  | ⟨2, _⟩, ⟨2, _⟩ => p * N.d00 + p * y1 * N.c2_00 + p * z1 * N.c3_00
  | ⟨2, _⟩, ⟨3, _⟩ => p * N.d01 + p * y1 * N.c2_01 + p * z1 * N.c3_01
  | ⟨3, _⟩, ⟨0, _⟩ => p * N.b01 + p * y1 * N.f2_01 + p * z1 * N.f3_01
  | ⟨3, _⟩, ⟨1, _⟩ => p * N.b11 + p * y1 * N.f2_11 + p * z1 * N.f3_11
  | ⟨3, _⟩, ⟨2, _⟩ => p * N.d01 + p * y1 * N.c2_01 + p * z1 * N.c3_01
  | ⟨3, _⟩, ⟨3, _⟩ => p * N.d11 + p * y1 * N.c2_11 + p * z1 * N.c3_11

/-- The `3×3` minor deleting row `r` and column `c`. -/
def minor3 {R : Type} [CommRing R] (N : AdaptedRank2Net R) (p y1 z1 : R) (r c : Fin 4) : R :=
  let rows : Fin 3 → Fin 4 := fun i => if i.val < r.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  let cols : Fin 3 → Fin 4 := fun j => if j.val < c.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
  let E := liftedEntry N p y1 z1
  det3Gen
    (E (rows 0) (cols 0)) (E (rows 0) (cols 1)) (E (rows 0) (cols 2))
    (E (rows 1) (cols 0)) (E (rows 1) (cols 1)) (E (rows 1) (cols 2))
    (E (rows 2) (cols 0)) (E (rows 2) (cols 1)) (E (rows 2) (cols 2))

/-- Helper: every entry in rows `{2, 3}` is a multiple of `p`. -/
theorem liftedEntry_row23_mul_p {R : Type} [CommRing R] (N : AdaptedRank2Net R) (p y1 z1 : R)
    (i j : Fin 4) (hi : 2 ≤ i.val) : ∃ q : R, liftedEntry N p y1 z1 i j = p * q := by
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  dsimp only at hi
  match iv, jv with
  | 2, 0 => exact ⟨N.b00 + y1 * N.f2_00 + z1 * N.f3_00, by unfold liftedEntry; grind⟩
  | 2, 1 => exact ⟨N.b10 + y1 * N.f2_10 + z1 * N.f3_10, by unfold liftedEntry; grind⟩
  | 2, 2 => exact ⟨N.d00 + y1 * N.c2_00 + z1 * N.c3_00, by unfold liftedEntry; grind⟩
  | 2, 3 => exact ⟨N.d01 + y1 * N.c2_01 + z1 * N.c3_01, by unfold liftedEntry; grind⟩
  | 3, 0 => exact ⟨N.b01 + y1 * N.f2_01 + z1 * N.f3_01, by unfold liftedEntry; grind⟩
  | 3, 1 => exact ⟨N.b11 + y1 * N.f2_11 + z1 * N.f3_11, by unfold liftedEntry; grind⟩
  | 3, 2 => exact ⟨N.d01 + y1 * N.c2_01 + z1 * N.c3_01, by unfold liftedEntry; grind⟩
  | 3, 3 => exact ⟨N.d11 + y1 * N.c2_11 + z1 * N.c3_11, by unfold liftedEntry; grind⟩
  | 0, _ | 1, _ | _ + 4, _ | _, _ + 4 => omega

/-- Helper: every entry in columns `{2, 3}` is a multiple of `p`. -/
theorem liftedEntry_col23_mul_p {R : Type} [CommRing R] (N : AdaptedRank2Net R) (p y1 z1 : R)
    (i j : Fin 4) (hj : 2 ≤ j.val) : ∃ q : R, liftedEntry N p y1 z1 i j = p * q := by
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  dsimp only at hj
  match iv, jv with
  | 0, 2 => exact ⟨N.b00 + y1 * N.f2_00 + z1 * N.f3_00, by unfold liftedEntry; grind⟩
  | 0, 3 => exact ⟨N.b01 + y1 * N.f2_01 + z1 * N.f3_01, by unfold liftedEntry; grind⟩
  | 1, 2 => exact ⟨N.b10 + y1 * N.f2_10 + z1 * N.f3_10, by unfold liftedEntry; grind⟩
  | 1, 3 => exact ⟨N.b11 + y1 * N.f2_11 + z1 * N.f3_11, by unfold liftedEntry; grind⟩
  | 2, 2 => exact ⟨N.d00 + y1 * N.c2_00 + z1 * N.c3_00, by unfold liftedEntry; grind⟩
  | 2, 3 => exact ⟨N.d01 + y1 * N.c2_01 + z1 * N.c3_01, by unfold liftedEntry; grind⟩
  | 3, 2 => exact ⟨N.d01 + y1 * N.c2_01 + z1 * N.c3_01, by unfold liftedEntry; grind⟩
  | 3, 3 => exact ⟨N.d11 + y1 * N.c2_11 + z1 * N.c3_11, by unfold liftedEntry; grind⟩
  | _, 0 | _, 1 | _ + 4, _ | _, _ + 4 => omega

theorem det3Gen_two_rows_mul_p {R : Type} [CommRing R] (p : R)
    (a00 a01 a02 b10 b11 b12 b20 b21 b22 : R) :
    ∃ Q : R, det3Gen a00 a01 a02 (p * b10) (p * b11) (p * b12) (p * b20) (p * b21) (p * b22) = p ^ 2 * Q :=
  ⟨det3Gen a00 a01 a02 b10 b11 b12 b20 b21 b22, by unfold det3Gen; grind⟩

theorem det3Gen_two_cols_mul_p {R : Type} [CommRing R] (p : R)
    (a00 b01 b02 a10 b11 b12 a20 b21 b22 : R) :
    ∃ Q : R, det3Gen a00 (p * b01) (p * b02) a10 (p * b11) (p * b12) a20 (p * b21) (p * b22) = p ^ 2 * Q :=
  ⟨det3Gen a00 b01 b02 a10 b11 b12 a20 b21 b22, by unfold det3Gen; grind⟩

theorem det3Gen_schur_mod_p2 {R : Type} [CommRing R] (p a00 a01 a10 a11 u00 u01 u10 u11 x0 x1 y0 y1 s : R) :
    ∃ Q : R, det3Gen (a00 + p * u00) (a01 + p * u01) (p * x0)
                     (a10 + p * u10) (a11 + p * u11) (p * x1)
                     (p * y0) (p * y1) (p * s)
             = p * det2 a00 a01 a10 a11 * s + p ^ 2 * Q := by
  refine ⟨(a00 * u11 + u00 * a11 - a01 * u10 - u01 * a10) * s + p * (u00 * u11 - u01 * u10) * s
          - (a00 + p * u00) * x1 * y1 - (a11 + p * u11) * x0 * y0
          + (a01 + p * u01) * x1 * y0 + (a10 + p * u10) * x0 * y1, ?_⟩
  unfold det3Gen det2; grind

theorem rank2_modp2_all16_minors_specZ {R : Type} [CommRing R] (N : AdaptedRank2Net R) (p y1 z1 : R) :
    (∃ Q, minor3 N p y1 z1 3 3 = p * det2 N.a00 N.a01 N.a01 N.a11 * (N.d00 + y1 * N.c2_00 + z1 * N.c3_00) + p ^ 2 * Q) ∧
    (∃ Q, minor3 N p y1 z1 3 2 = p * det2 N.a00 N.a01 N.a01 N.a11 * (N.d01 + y1 * N.c2_01 + z1 * N.c3_01) + p ^ 2 * Q) ∧
    (∃ Q, minor3 N p y1 z1 2 3 = p * det2 N.a00 N.a01 N.a01 N.a11 * (N.d01 + y1 * N.c2_01 + z1 * N.c3_01) + p ^ 2 * Q) ∧
    (∃ Q, minor3 N p y1 z1 2 2 = p * det2 N.a00 N.a01 N.a01 N.a11 * (N.d11 + y1 * N.c2_11 + z1 * N.c3_11) + p ^ 2 * Q) ∧
    (∀ r c : Fin 4, (r.val < 2 ∨ c.val < 2) → ∃ Q, minor3 N p y1 z1 r c = p ^ 2 * Q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (3, 3): rows {0,1,2}, cols {0,1,2}
    rcases det3Gen_schur_mod_p2 p N.a00 N.a01 N.a01 N.a11
      (y1 * N.e2_00 + z1 * N.e3_00) (y1 * N.e2_01 + z1 * N.e3_01)
      (y1 * N.e2_01 + z1 * N.e3_01) (y1 * N.e2_11 + z1 * N.e3_11)
      (N.b00 + y1 * N.f2_00 + z1 * N.f3_00) (N.b10 + y1 * N.f2_10 + z1 * N.f3_10)
      (N.b00 + y1 * N.f2_00 + z1 * N.f3_00) (N.b10 + y1 * N.f2_10 + z1 * N.f3_10)
      (N.d00 + y1 * N.c2_00 + z1 * N.c3_00) with ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    rw [← hQ]
    change det3Gen (liftedEntry N p y1 z1 0 0) (liftedEntry N p y1 z1 0 1) (liftedEntry N p y1 z1 0 2)
                   (liftedEntry N p y1 z1 1 0) (liftedEntry N p y1 z1 1 1) (liftedEntry N p y1 z1 1 2)
                   (liftedEntry N p y1 z1 2 0) (liftedEntry N p y1 z1 2 1) (liftedEntry N p y1 z1 2 2) = _
    unfold liftedEntry; congr 1 <;> grind
  · -- (3, 2): rows {0,1,2}, cols {0,1,3}
    rcases det3Gen_schur_mod_p2 p N.a00 N.a01 N.a01 N.a11
      (y1 * N.e2_00 + z1 * N.e3_00) (y1 * N.e2_01 + z1 * N.e3_01)
      (y1 * N.e2_01 + z1 * N.e3_01) (y1 * N.e2_11 + z1 * N.e3_11)
      (N.b01 + y1 * N.f2_01 + z1 * N.f3_01) (N.b11 + y1 * N.f2_11 + z1 * N.f3_11)
      (N.b00 + y1 * N.f2_00 + z1 * N.f3_00) (N.b10 + y1 * N.f2_10 + z1 * N.f3_10)
      (N.d01 + y1 * N.c2_01 + z1 * N.c3_01) with ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    rw [← hQ]
    change det3Gen (liftedEntry N p y1 z1 0 0) (liftedEntry N p y1 z1 0 1) (liftedEntry N p y1 z1 0 3)
                   (liftedEntry N p y1 z1 1 0) (liftedEntry N p y1 z1 1 1) (liftedEntry N p y1 z1 1 3)
                   (liftedEntry N p y1 z1 2 0) (liftedEntry N p y1 z1 2 1) (liftedEntry N p y1 z1 2 3) = _
    unfold liftedEntry; congr 1 <;> grind
  · -- (2, 3): rows {0,1,3}, cols {0,1,2}
    rcases det3Gen_schur_mod_p2 p N.a00 N.a01 N.a01 N.a11
      (y1 * N.e2_00 + z1 * N.e3_00) (y1 * N.e2_01 + z1 * N.e3_01)
      (y1 * N.e2_01 + z1 * N.e3_01) (y1 * N.e2_11 + z1 * N.e3_11)
      (N.b00 + y1 * N.f2_00 + z1 * N.f3_00) (N.b10 + y1 * N.f2_10 + z1 * N.f3_10)
      (N.b01 + y1 * N.f2_01 + z1 * N.f3_01) (N.b11 + y1 * N.f2_11 + z1 * N.f3_11)
      (N.d01 + y1 * N.c2_01 + z1 * N.c3_01) with ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    rw [← hQ]
    change det3Gen (liftedEntry N p y1 z1 0 0) (liftedEntry N p y1 z1 0 1) (liftedEntry N p y1 z1 0 2)
                   (liftedEntry N p y1 z1 1 0) (liftedEntry N p y1 z1 1 1) (liftedEntry N p y1 z1 1 2)
                   (liftedEntry N p y1 z1 3 0) (liftedEntry N p y1 z1 3 1) (liftedEntry N p y1 z1 3 2) = _
    unfold liftedEntry; congr 1 <;> grind
  · -- (2, 2): rows {0,1,3}, cols {0,1,3}
    rcases det3Gen_schur_mod_p2 p N.a00 N.a01 N.a01 N.a11
      (y1 * N.e2_00 + z1 * N.e3_00) (y1 * N.e2_01 + z1 * N.e3_01)
      (y1 * N.e2_01 + z1 * N.e3_01) (y1 * N.e2_11 + z1 * N.e3_11)
      (N.b01 + y1 * N.f2_01 + z1 * N.f3_01) (N.b11 + y1 * N.f2_11 + z1 * N.f3_11)
      (N.b01 + y1 * N.f2_01 + z1 * N.f3_01) (N.b11 + y1 * N.f2_11 + z1 * N.f3_11)
      (N.d11 + y1 * N.c2_11 + z1 * N.c3_11) with ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    rw [← hQ]
    change det3Gen (liftedEntry N p y1 z1 0 0) (liftedEntry N p y1 z1 0 1) (liftedEntry N p y1 z1 0 3)
                   (liftedEntry N p y1 z1 1 0) (liftedEntry N p y1 z1 1 1) (liftedEntry N p y1 z1 1 3)
                   (liftedEntry N p y1 z1 3 0) (liftedEntry N p y1 z1 3 1) (liftedEntry N p y1 z1 3 3) = _
    unfold liftedEntry; congr 1 <;> grind
  · intro r c hrc
    unfold minor3
    let rows : Fin 3 → Fin 4 := fun i => if i.val < r.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
    let cols : Fin 3 → Fin 4 := fun j => if j.val < c.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
    rcases hrc with hr | hc
    · have hr1 : 2 ≤ (rows 1).val := by dsimp only [rows]; split <;> simp at * <;> omega
      have hr2 : 2 ≤ (rows 2).val := by dsimp only [rows]; split <;> simp at * <;> omega
      rcases liftedEntry_row23_mul_p N p y1 z1 (rows 1) (cols 0) hr1 with ⟨q10, h10⟩
      rcases liftedEntry_row23_mul_p N p y1 z1 (rows 1) (cols 1) hr1 with ⟨q11, h11⟩
      rcases liftedEntry_row23_mul_p N p y1 z1 (rows 1) (cols 2) hr1 with ⟨q12, h12⟩
      rcases liftedEntry_row23_mul_p N p y1 z1 (rows 2) (cols 0) hr2 with ⟨q20, h20⟩
      rcases liftedEntry_row23_mul_p N p y1 z1 (rows 2) (cols 1) hr2 with ⟨q21, h21⟩
      rcases liftedEntry_row23_mul_p N p y1 z1 (rows 2) (cols 2) hr2 with ⟨q22, h22⟩
      change ∃ Q, det3Gen _ _ _ (liftedEntry N p y1 z1 (rows 1) (cols 0)) (liftedEntry N p y1 z1 (rows 1) (cols 1)) (liftedEntry N p y1 z1 (rows 1) (cols 2)) (liftedEntry N p y1 z1 (rows 2) (cols 0)) (liftedEntry N p y1 z1 (rows 2) (cols 1)) (liftedEntry N p y1 z1 (rows 2) (cols 2)) = p ^ 2 * Q
      rw [h10, h11, h12, h20, h21, h22]
      exact det3Gen_two_rows_mul_p p _ _ _ q10 q11 q12 q20 q21 q22
    · have hc1 : 2 ≤ (cols 1).val := by dsimp only [cols]; split <;> simp at * <;> omega
      have hc2 : 2 ≤ (cols 2).val := by dsimp only [cols]; split <;> simp at * <;> omega
      rcases liftedEntry_col23_mul_p N p y1 z1 (rows 0) (cols 1) hc1 with ⟨q01, h01⟩
      rcases liftedEntry_col23_mul_p N p y1 z1 (rows 0) (cols 2) hc2 with ⟨q02, h02⟩
      rcases liftedEntry_col23_mul_p N p y1 z1 (rows 1) (cols 1) hc1 with ⟨q11, h11⟩
      rcases liftedEntry_col23_mul_p N p y1 z1 (rows 1) (cols 2) hc2 with ⟨q12, h12⟩
      rcases liftedEntry_col23_mul_p N p y1 z1 (rows 2) (cols 1) hc1 with ⟨q21, h21⟩
      rcases liftedEntry_col23_mul_p N p y1 z1 (rows 2) (cols 2) hc2 with ⟨q22, h22⟩
      change ∃ Q, det3Gen _ (liftedEntry N p y1 z1 (rows 0) (cols 1)) (liftedEntry N p y1 z1 (rows 0) (cols 2)) _ (liftedEntry N p y1 z1 (rows 1) (cols 1)) (liftedEntry N p y1 z1 (rows 1) (cols 2)) _ (liftedEntry N p y1 z1 (rows 2) (cols 1)) (liftedEntry N p y1 z1 (rows 2) (cols 2)) = p ^ 2 * Q
      rw [h01, h02, h11, h12, h21, h22]
      exact det3Gen_two_cols_mul_p p _ q01 q02 _ q11 q12 _ q21 q22

theorem rank2_modp2_lift_existence_iff_det3
    (p : Nat) (hp : IsPrime p) (N : AdaptedRank2Net Int)
    (hA2 : ¬ ((p : Int) ∣ det2 N.a00 N.a01 N.a01 N.a11)) :
    ((∃ y1 z1 : Int, ∀ r c : Fin 4, (p : Int) ^ 2 ∣ minor3 N (p : Int) y1 z1 r c) →
      (p : Int) ∣ det3Gen N.d00 N.d01 N.d11 N.c2_00 N.c2_01 N.c2_11 N.c3_00 N.c3_01 N.c3_11) ∧
    ((¬ ((p : Int) ∣ det2 N.c2_00 N.c2_01 N.c3_00 N.c3_01)) →
      (p : Int) ∣ det3Gen N.d00 N.d01 N.d11 N.c2_00 N.c2_01 N.c2_11 N.c3_00 N.c3_01 N.c3_11 →
      ∃ y1 z1 : Int, ∀ r c : Fin 4, (p : Int) ^ 2 ∣ minor3 N (p : Int) y1 z1 r c) := by
  have hp_ne : (p : Int) ≠ 0 := by have := hp.1; omega
  constructor
  · rintro ⟨y1, z1, hall⟩
    have hexp := rank2_modp2_all16_minors_specZ N (p : Int) y1 z1
    have hdiv_lin : ∀ (s m Q : Int), (p : Int) ^ 2 ∣ m →
        m = (p : Int) * det2 N.a00 N.a01 N.a01 N.a11 * s + (p : Int) ^ 2 * Q →
        (p : Int) ∣ s := by
      intro s m Q hdm hm
      rw [hm] at hdm
      rcases hdm with ⟨k, hk⟩
      have hmul : (p : Int) * (det2 N.a00 N.a01 N.a01 N.a11 * s) = (p : Int) * ((p : Int) * (k - Q)) := by grind
      have hd : (p : Int) ∣ det2 N.a00 N.a01 N.a01 N.a11 * s := ⟨k - Q, Int.eq_of_mul_eq_mul_left hp_ne hmul⟩
      rcases euclid_lemma_int hp hd with hbad | hs
      · exact absurd hbad hA2
      · exact hs
    rcases hexp.1 with ⟨Q0, hQ0⟩
    rcases hexp.2.1 with ⟨Q1, hQ1⟩
    rcases hexp.2.2.2.1 with ⟨Q2, hQ2⟩
    rcases hdiv_lin _ _ Q0 (hall 3 3) hQ0 with ⟨k0, hk0⟩
    rcases hdiv_lin _ _ Q1 (hall 3 2) hQ1 with ⟨k1, hk1⟩
    rcases hdiv_lin _ _ Q2 (hall 2 2) hQ2 with ⟨k2, hk2⟩

    refine ⟨det3Gen k0 k1 k2 N.c2_00 N.c2_01 N.c2_11 N.c3_00 N.c3_01 N.c3_11, ?_⟩
    have hd0 : N.d00 = (p : Int) * k0 - y1 * N.c2_00 - z1 * N.c3_00 := by grind
    have hd1 : N.d01 = (p : Int) * k1 - y1 * N.c2_01 - z1 * N.c3_01 := by grind
    have hd2 : N.d11 = (p : Int) * k2 - y1 * N.c2_11 - z1 * N.c3_11 := by grind
    rw [hd0, hd1, hd2]; unfold det3Gen; grind
  · intro hC23 hdet

    let Δ := det2 N.c2_00 N.c2_01 N.c3_00 N.c3_01
    have hgcd1 : Nat.gcd p Δ.natAbs = 1 := by
      have hg : Nat.gcd p Δ.natAbs ∣ p := Nat.gcd_dvd_left p Δ.natAbs
      rcases hp.2 _ hg with h1 | hpeq
      · exact h1
      · exfalso; apply hC23
        have hda : p ∣ Δ.natAbs := by rw [← hpeq]; exact Nat.gcd_dvd_right p Δ.natAbs
        rcases hda with ⟨k, hk⟩
        have hkZ : ((Δ.natAbs : Nat) : Int) = (p : Int) * (k : Int) := by exact_mod_cast hk
        by_cases h0 : 0 ≤ Δ
        · exact ⟨(k : Int), by omega⟩
        · exact ⟨-(k : Int), by grind⟩
    rcases bezout_gcd p Δ.natAbs with ⟨u, v, huv⟩
    rw [hgcd1] at huv
    let inv : Int := if 0 ≤ Δ then v else -v
    have hinv : (p : Int) ∣ inv * Δ - 1 := by
      refine ⟨-u, ?_⟩
      dsimp only [inv]
      by_cases h0 : 0 ≤ Δ
      · simp only [h0, ite_true]
        have hnat : ((Δ.natAbs : Nat) : Int) = Δ := by omega
        rw [hnat] at huv; grind
      · simp only [h0, ite_false]
        have hnat : ((Δ.natAbs : Nat) : Int) = -Δ := by omega
        rw [hnat] at huv; grind

    let y1 : Int := inv * (N.d01 * N.c3_00 - N.d00 * N.c3_01)
    let z1 : Int := inv * (N.d00 * N.c2_01 - N.d01 * N.c2_00)
    refine ⟨y1, z1, ?_⟩
    rcases hinv with ⟨w, hw⟩
    have h1 : (p : Int) ∣ N.d00 + y1 * N.c2_00 + z1 * N.c3_00 := by
      refine ⟨-w * N.d00, ?_⟩
      dsimp only [y1, z1, Δ] at *; unfold det2 at *; grind
    have h2 : (p : Int) ∣ N.d01 + y1 * N.c2_01 + z1 * N.c3_01 := by
      refine ⟨-w * N.d01, ?_⟩
      dsimp only [y1, z1, Δ] at *; unfold det2 at *; grind
    have h3 : (p : Int) ∣ N.d11 + y1 * N.c2_11 + z1 * N.c3_11 := by

      have hid : Δ * (N.d11 + y1 * N.c2_11 + z1 * N.c3_11) =
                 det3Gen N.d00 N.d01 N.d11 N.c2_00 N.c2_01 N.c2_11 N.c3_00 N.c3_01 N.c3_11 +
                 (p : Int) * w * (N.d01 * (N.c2_11 * N.c3_00 - N.c2_00 * N.c3_11) +
                                  N.d00 * (N.c2_01 * N.c3_11 - N.c2_11 * N.c3_01)) := by
        dsimp only [y1, z1, Δ] at *; unfold det2 det3Gen at *; grind
      rcases hdet with ⟨kd, hkd⟩
      have hdiv_prod : (p : Int) ∣ Δ * (N.d11 + y1 * N.c2_11 + z1 * N.c3_11) := by
        rw [hid, hkd]
        exact ⟨kd + w * (N.d01 * (N.c2_11 * N.c3_00 - N.c2_00 * N.c3_11) +
                         N.d00 * (N.c2_01 * N.c3_11 - N.c2_11 * N.c3_01)), by grind⟩
      rcases euclid_lemma_int hp hdiv_prod with hbad | hok
      · exact absurd hbad hC23
      · exact hok
    have hexp := rank2_modp2_all16_minors_specZ N (p : Int) y1 z1
    intro r c
    by_cases hrc : r.val < 2 ∨ c.val < 2
    · rcases hexp.2.2.2.2 r c hrc with ⟨Q, hQ⟩
      exact ⟨Q, hQ⟩
    · have hr2 : r = 2 ∨ r = 3 := by omega
      have hc2 : c = 2 ∨ c = 3 := by omega
      rcases hr2 with rfl | rfl <;> rcases hc2 with rfl | rfl
      · rcases hexp.2.2.2.1 with ⟨Q, hQ⟩; rcases h3 with ⟨k, hk⟩; rw [hQ, hk]; exact ⟨det2 N.a00 N.a01 N.a01 N.a11 * k + Q, by grind⟩
      · rcases hexp.2.2.1 with ⟨Q, hQ⟩; rcases h2 with ⟨k, hk⟩; rw [hQ, hk]; exact ⟨det2 N.a00 N.a01 N.a01 N.a11 * k + Q, by grind⟩
      · rcases hexp.2.1 with ⟨Q, hQ⟩; rcases h2 with ⟨k, hk⟩; rw [hQ, hk]; exact ⟨det2 N.a00 N.a01 N.a01 N.a11 * k + Q, by grind⟩
      · rcases hexp.1 with ⟨Q, hQ⟩; rcases h1 with ⟨k, hk⟩; rw [hQ, hk]; exact ⟨det2 N.a00 N.a01 N.a01 N.a11 * k + Q, by grind⟩

theorem grassmannian_rank2_pair_count_le (p : Nat) (hp : 2 ≤ p) :
    (p ^ 2 + p + 1) * ((p ^ 2 + 1) * (p ^ 2 + p + 1)) ≤ 8 * p ^ 6 := by
  have hp2 : p ^ 2 = p * p := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have h1 : p ^ 2 + p + 1 ≤ 2 * p ^ 2 := by
    have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp
    omega
  have h2 : p ^ 2 + 1 ≤ 2 * p ^ 2 := by
    have : 4 ≤ p * p := Nat.mul_le_mul hp hp
    omega
  have hm := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h1)
  have hp6 : p ^ 6 = p ^ 2 * (p ^ 2 * p ^ 2) := by
    have h4 : p ^ 4 = p ^ 2 * p ^ 2 := by rw [← Nat.pow_add]
    have h6' : p ^ 6 = p ^ 2 * p ^ 4 := by rw [← Nat.pow_add]
    rw [h6', h4]
  have heq : 2 * p ^ 2 * (2 * p ^ 2 * (2 * p ^ 2)) = 8 * p ^ 6 := by rw [hp6]; grind
  omega

theorem modp2_rank2_three_range_bounds (p L cnt : Nat) (hp : 2 ≤ p)
    (hcnt : cnt ≤ (p ^ 2 + p + 1) * ((p ^ 2 + 1) * (p ^ 2 + p + 1)) * (L ^ 23 * (L / p + 1) ^ 6 * (L / p ^ 2 + 1))) :
    (p ^ 2 ≤ L → p * p * cnt ≤ 1024 * L ^ 30) ∧
    (p ≤ L → L < p ^ 2 → cnt ≤ 512 * L ^ 29) ∧
    (L < p → cnt ≤ 8 * p ^ 6 * L ^ 23) := by
  have hpair := grassmannian_rank2_pair_count_le p hp
  have hcnt8 : cnt ≤ 8 * p ^ 6 * (L ^ 23 * (L / p + 1) ^ 6 * (L / p ^ 2 + 1)) :=
    Nat.le_trans hcnt (Nat.mul_le_mul_right _ hpair)
  refine ⟨?_, ?_, ?_⟩
  · intro hp2L
    have hpL : p ≤ L := by
      have : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
      have e2 : p ^ 2 = p * p := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      omega
    have h2p : p * (L / p + 1) ≤ 2 * L := by
      have hdiv : p * (L / p) ≤ L := Nat.mul_div_le L p
      have : p * (L / p + 1) = p * (L / p) + p := by grind
      omega
    have h2p2 : p ^ 2 * (L / p ^ 2 + 1) ≤ 2 * L := by
      have hdiv : p ^ 2 * (L / p ^ 2) ≤ L := Nat.mul_div_le L (p ^ 2)
      have : p ^ 2 * (L / p ^ 2 + 1) = p ^ 2 * (L / p ^ 2) + p ^ 2 := by grind
      omega
    have hpow6 : (p * (L / p + 1)) ^ 6 ≤ 64 * L ^ 6 := by
      have h64 : (2 * L) ^ 6 = 64 * L ^ 6 := by rw [Nat.mul_pow]
      rw [← h64]; exact Nat.pow_le_pow_left h2p 6
    have hmul := Nat.mul_le_mul_left (p * p) hcnt8
    have hrew_l : p * p * (8 * p ^ 6 * (L ^ 23 * (L / p + 1) ^ 6 * (L / p ^ 2 + 1))) =
                  8 * L ^ 23 * (p * (L / p + 1)) ^ 6 * (p ^ 2 * (L / p ^ 2 + 1)) := by
      rw [Nat.mul_pow]
      have e2 : p ^ 2 = p * p := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [e2]; grind
    have hprod : 8 * L ^ 23 * (p * (L / p + 1)) ^ 6 * (p ^ 2 * (L / p ^ 2 + 1)) ≤
                 8 * L ^ 23 * (64 * L ^ 6) * (2 * L) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left (8 * L ^ 23) hpow6) h2p2
    have hrew_r : 8 * L ^ 23 * (64 * L ^ 6) * (2 * L) = 1024 * L ^ 30 := by
      have h29 : L ^ 29 = L ^ 23 * L ^ 6 := by rw [← Nat.pow_add]
      have h30 : L ^ 30 = L ^ 29 * L := by rw [Nat.pow_succ]
      rw [h30, h29]; grind
    omega
  · intro hpL hLp2
    have h2p : p * (L / p + 1) ≤ 2 * L := by
      have hdiv : p * (L / p) ≤ L := Nat.mul_div_le L p
      have : p * (L / p + 1) = p * (L / p) + p := by grind
      omega
    have hdiv0 : L / p ^ 2 = 0 := Nat.div_eq_of_lt hLp2
    rw [hdiv0] at hcnt8
    have hpow6 : (p * (L / p + 1)) ^ 6 ≤ 64 * L ^ 6 := by
      have h64 : (2 * L) ^ 6 = 64 * L ^ 6 := by rw [Nat.mul_pow]
      rw [← h64]; exact Nat.pow_le_pow_left h2p 6
    have hrew_l : 8 * p ^ 6 * (L ^ 23 * (L / p + 1) ^ 6 * (0 + 1)) =
                  8 * L ^ 23 * (p * (L / p + 1)) ^ 6 := by
      rw [Nat.mul_pow]; grind
    have hprod : 8 * L ^ 23 * (p * (L / p + 1)) ^ 6 ≤ 8 * L ^ 23 * (64 * L ^ 6) :=
      Nat.mul_le_mul_left (8 * L ^ 23) hpow6
    have hrew_r : 8 * L ^ 23 * (64 * L ^ 6) = 512 * L ^ 29 := by
      have h29 : L ^ 29 = L ^ 23 * L ^ 6 := by rw [← Nat.pow_add]
      rw [h29]; grind
    omega
  · intro hLp
    have hdiv1 : L / p = 0 := Nat.div_eq_of_lt hLp
    have hLp2 : L < p ^ 2 := by
      have : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
      have e2 : p ^ 2 = p * p := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      omega
    have hdiv2 : L / p ^ 2 = 0 := Nat.div_eq_of_lt hLp2
    rw [hdiv1, hdiv2] at hcnt8
    simp only [Nat.zero_add, Nat.one_pow, Nat.mul_one] at hcnt8
    exact hcnt8

/-- Sum a prescribed seven-entry bound over primes up to the box side. -/

theorem modp2_rank2_full_unconditional_tail_up_to_L
    (M0 L : Nat) (cnt : Nat → Nat)
    (hM0 : 1 ≤ M0) (hL : 4 ≤ L) (hML : M0 ≤ L)
    (hcnt : ∀ p, M0 < p → p ≤ L → IsPrime p →
      cnt p ≤ (p ^ 2 + p + 1) * ((p ^ 2 + 1) * (p ^ 2 + p + 1)) * (L ^ 23 * (L / p + 1) ^ 6 * (L / p ^ 2 + 1))) :
    M0 * Nat.log2 L *
      (((List.range (L + 1)).filter (fun p => decide (M0 < p) && isPrimeB p)).map cnt).sum
    ≤ (1024 * Nat.log2 L + 2048 * M0) * L ^ 30 := by
  let P_all := (List.range (L + 1)).filter (fun p => decide (M0 < p) && isPrimeB p)
  let cnt1 : Nat → Nat := fun p => if isPrimeB p && decide (p ^ 2 ≤ L) then cnt p else 0
  let cnt2 : Nat → Nat := fun p => if isPrimeB p && decide (L < p ^ 2) then cnt p else 0
  have hsplit_sum : (P_all.map cnt).sum = (P_all.map cnt1).sum + (P_all.map cnt2).sum := by
    have hpt : ∀ p ∈ P_all, cnt p = cnt1 p + cnt2 p := by
      intro p hp
      have hmem := List.mem_filter.mp hp
      rw [Bool.and_eq_true] at hmem
      have hpr := hmem.2.2
      dsimp only [cnt1, cnt2]
      by_cases hsq : p ^ 2 ≤ L
      · have hnot : ¬ (L < p ^ 2) := by omega
        simp [hpr, hsq, hnot]
      · have hgt : L < p ^ 2 := by omega
        simp [hpr, hsq, hgt]
    clear hcnt
    have hgen : ∀ (qs : List Nat), (∀ p ∈ qs, cnt p = cnt1 p + cnt2 p) →
        (qs.map cnt).sum = (qs.map cnt1).sum + (qs.map cnt2).sum := by
      intro qs hq
      induction qs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        have hx := hq x (List.mem_cons_self ..)
        have hxs := ih (fun y hy => hq y (List.mem_cons_of_mem x hy))
        omega
    exact hgen P_all hpt

  have hr1_le_range : (P_all.map cnt1).sum ≤ ((List.range (L - M0)).map (fun k => cnt1 (M0 + 1 + k))).sum := by
    have hrange := list_range_split M0 L hML
    have hnil : ((List.range (M0 + 1)).filter (fun p => decide (M0 < p) && isPrimeB p)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro p hp
      have hlt := List.mem_range.mp hp
      simp [show ¬ (M0 < p) by omega]
    dsimp only [P_all]
    rw [hrange, List.filter_append, hnil, List.nil_append]
    have hfilt_le : ∀ (xs : List Nat) (Q : Nat → Bool),
        ((xs.filter Q).map cnt1).sum ≤ (xs.map cnt1).sum := by
      intro xs Q
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases Q x <;> simp <;> omega
    have h1 := hfilt_le ((List.range (L - M0)).map (fun k => M0 + 1 + k)) (fun p => decide (M0 < p) && isPrimeB p)
    rw [List.map_map] at h1
    exact h1
  have hr1_term : ∀ k, k < L - M0 → (M0 + 1 + k) * (M0 + 1 + k) * cnt1 (M0 + 1 + k) ≤ 1024 * L ^ 30 := by
    intro k hk
    dsimp only [cnt1]
    cases hpr : isPrimeB (M0 + 1 + k) with
    | false => simp
    | true =>
      by_cases hsq : (M0 + 1 + k) ^ 2 ≤ L
      · simp only [Bool.true_and, hsq, decide_true, ite_true]
        have hisp := (isPrimeB_iff_IsPrime (M0 + 1 + k)).mp hpr
        have hb := hcnt (M0 + 1 + k) (by omega) (by omega) hisp
        exact (modp2_rank2_three_range_bounds (M0 + 1 + k) L (cnt (M0 + 1 + k)) hisp.1 hb).1 hsq
      · simp [hsq]
  have hr1_sum : M0 * (P_all.map cnt1).sum ≤ 1024 * L ^ 30 :=
    Nat.le_trans (Nat.mul_le_mul_left M0 hr1_le_range)
      (integer_inv_sq_telescoping_sum M0 (L - M0) (1024 * L ^ 30) cnt1 hM0 hr1_term)

  have hr2_sum : (P_all.map cnt2).sum ≤ (range2Primes L).length * (512 * L ^ 29) := by
    have h2 : (P_all.map cnt2).sum ≤
        (P_all.filter (fun p => decide (L < p ^ 2))).length * (512 * L ^ 29) := by
      have hterm2 : ∀ p ∈ P_all, cnt2 p ≤ (if L < p ^ 2 then 512 * L ^ 29 else 0) := by
        intro p hp
        have hmem := List.mem_filter.mp hp
        have hlt := List.mem_range.mp hmem.1
        rw [Bool.and_eq_true, decide_eq_true_eq] at hmem
        have hisp := (isPrimeB_iff_IsPrime p).mp hmem.2.2
        dsimp only [cnt2]
        by_cases hgt : L < p ^ 2
        · simp only [hmem.2.2, hgt, decide_true, Bool.and_true, ite_true]
          have hb := hcnt p hmem.2.1 (by omega) hisp
          exact (modp2_rank2_three_range_bounds p L (cnt p) hisp.1 hb).2.1 (by omega) hgt
        · simp [hgt]
      have hle := sum_map_le_sum_map P_all cnt2 (fun p => if L < p ^ 2 then 512 * L ^ 29 else 0) hterm2
      have hite_sum : ∀ (xs : List Nat) (C : Nat),
          (xs.map (fun p => if L < p ^ 2 then C else 0)).sum =
          (xs.filter (fun p => decide (L < p ^ 2))).length * C := by
        intro xs C
        induction xs with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
          by_cases hgt : L < x ^ 2 <;> simp [hgt] <;> grind
      rw [hite_sum] at hle
      exact hle
    have hlen_le : (P_all.filter (fun p => decide (L < p ^ 2))).length ≤ (range2Primes L).length := by
      dsimp only [P_all, range2Primes]
      rw [List.filter_filter]
      generalize List.range (L + 1) = xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons]
        cases hpr : isPrimeB x <;> cases hgt : decide (L < x ^ 2) <;> cases hM : decide (M0 < x) <;> simp <;> omega
    exact Nat.le_trans h2 (Nat.mul_le_mul_right _ hlen_le)

  have hcheb := chebyshev_range2_prime_count L (by omega)
  have h1_scaled : M0 * Nat.log2 L * (P_all.map cnt1).sum ≤ 1024 * Nat.log2 L * L ^ 30 := by
    have := Nat.mul_le_mul_left (Nat.log2 L) hr1_sum
    grind
  have h2_scaled : M0 * Nat.log2 L * (P_all.map cnt2).sum ≤ 2048 * M0 * L ^ 30 := by
    have hm1 := Nat.mul_le_mul_left (M0 * Nat.log2 L) hr2_sum
    have hrew1 : M0 * Nat.log2 L * ((range2Primes L).length * (512 * L ^ 29)) =
                 M0 * ((range2Primes L).length * Nat.log2 L) * (512 * L ^ 29) := by grind
    have hm2 : M0 * ((range2Primes L).length * Nat.log2 L) * (512 * L ^ 29) ≤
               M0 * (4 * L) * (512 * L ^ 29) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M0 hcheb)
    have hrew2 : M0 * (4 * L) * (512 * L ^ 29) = 2048 * M0 * L ^ 30 := by
      have h30 : L ^ 30 = L ^ 29 * L := by rw [Nat.pow_succ]
      rw [h30]; grind
    omega
  rw [hsplit_sum, Nat.mul_add]
  have htot : (1024 * Nat.log2 L + 2048 * M0) * L ^ 30 = 1024 * Nat.log2 L * L ^ 30 + 2048 * M0 * L ^ 30 := by
    rw [Nat.add_mul]
  rw [htot]
  exact Nat.add_le_add h1_scaled h2_scaled

/-- Add the two prime sums under the line and plane incidence bounds. -/

theorem modp2_combined_node_and_rank2_full_tail_up_to_L
    (M0 L : Nat) (cntNode cntRk2 : Nat → Nat)
    (hM0 : 1 ≤ M0) (hL : 4 ≤ L) (hML : M0 ≤ L)
    (hNode : ∀ p, M0 < p → p ≤ L → IsPrime p →
      cntNode p ≤ (p ^ 2 + p + 1) * (p ^ 3 + p ^ 2 + p + 1) * (L ^ 24 * (L / p + 1) ^ 5 * (L / p ^ 2 + 1)))
    (hRk2 : ∀ p, M0 < p → p ≤ L → IsPrime p →
      cntRk2 p ≤ (p ^ 2 + p + 1) * ((p ^ 2 + 1) * (p ^ 2 + p + 1)) * (L ^ 23 * (L / p + 1) ^ 6 * (L / p ^ 2 + 1))) :
    M0 * Nat.log2 L *
      (((List.range (L + 1)).filter (fun p => decide (M0 < p) && isPrimeB p)).map
        (fun p => cntNode p + cntRk2 p)).sum
    ≤ (1280 * Nat.log2 L + 3072 * M0) * L ^ 30 := by
  rw [list_map_add_sum, Nat.mul_add]
  have h1 := modp2_node_full_unconditional_tail_up_to_L M0 L cntNode hM0 hL hML hNode
  have h2 := modp2_rank2_full_unconditional_tail_up_to_L M0 L cntRk2 hM0 hL hML hRk2
  have hsum : (256 * Nat.log2 L + 1024 * M0) * L ^ 30 + (1024 * Nat.log2 L + 2048 * M0) * L ^ 30 =
              (1280 * Nat.log2 L + 3072 * M0) * L ^ 30 := by grind
  omega

end ThirdIntersection.Genus3ModP2Rank2Tail
