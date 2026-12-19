import ThirdIntersection.LargePrimeProjection
import ThirdIntersection.QuaternionAndMonodromy

namespace ThirdIntersection.Genus3ModP2NodeTail

open Lean.Grind
open ThirdIntersection.LargePrimeGeometricSieve
open ThirdIntersection.QuaternionAndMonodromy

/-- Symmetric 4×4 matrix over a `CommRing R` (10 upper-triangular entries). -/
structure Sym4 (R : Type) where
  a00 : R
  a01 : R
  a02 : R
  a03 : R
  a11 : R
  a12 : R
  a13 : R
  a22 : R
  a23 : R
  a33 : R

/-- Quadratic form `v^T M v` for `M : Sym4 R` and `v = (v0, v1, v2, v3) : R^4`. -/
def sym4Quad {R : Type} [CommRing R] (M : Sym4 R) (v0 v1 v2 v3 : R) : R :=
  M.a00 * v0 * v0 + 2 * M.a01 * v0 * v1 + 2 * M.a02 * v0 * v2 + 2 * M.a03 * v0 * v3 +
  M.a11 * v1 * v1 + 2 * M.a12 * v1 * v2 + 2 * M.a13 * v1 * v3 +
  M.a22 * v2 * v2 + 2 * M.a23 * v2 * v3 +
  M.a33 * v3 * v3

/-- Bilinear pairing `w^T M v` for `M : Sym4 R`. -/
def sym4Bilin {R : Type} [CommRing R] (M : Sym4 R) (w0 w1 w2 w3 v0 v1 v2 v3 : R) : R :=
  w0 * (M.a00 * v0 + M.a01 * v1 + M.a02 * v2 + M.a03 * v3) +
  w1 * (M.a01 * v0 + M.a11 * v1 + M.a12 * v2 + M.a13 * v3) +
  w2 * (M.a02 * v0 + M.a12 * v1 + M.a22 * v2 + M.a23 * v3) +
  w3 * (M.a03 * v0 + M.a13 * v1 + M.a23 * v2 + M.a33 * v3)

/-- Linear combination `x * M1 + y * M2 + z * M3 : Sym4 R`. -/
def netCombo {R : Type} [CommRing R] (M1 M2 M3 : Sym4 R) (x y z : R) : Sym4 R :=
  ⟨x * M1.a00 + y * M2.a00 + z * M3.a00,
   x * M1.a01 + y * M2.a01 + z * M3.a01,
   x * M1.a02 + y * M2.a02 + z * M3.a02,
   x * M1.a03 + y * M2.a03 + z * M3.a03,
   x * M1.a11 + y * M2.a11 + z * M3.a11,
   x * M1.a12 + y * M2.a12 + z * M3.a12,
   x * M1.a13 + y * M2.a13 + z * M3.a13,
   x * M1.a22 + y * M2.a22 + z * M3.a22,
   x * M1.a23 + y * M2.a23 + z * M3.a23,
   x * M1.a33 + y * M2.a33 + z * M3.a33⟩

theorem modp2_node_lift_expansion_specZ {R : Type} [CommRing R]
    (M1 M2 M3 : Sym4 R) (x0 y0 z0 q1 q2 q3 v0 v1 v2 v3 w0 w1 w2 w3 p : R) :
    sym4Quad (netCombo M1 M2 M3 (x0 + p * q1) (y0 + p * q2) (z0 + p * q3))
      (v0 + p * w0) (v1 + p * w1) (v2 + p * w2) (v3 + p * w3)
    = sym4Quad (netCombo M1 M2 M3 x0 y0 z0) v0 v1 v2 v3
      + 2 * p * sym4Bilin (netCombo M1 M2 M3 x0 y0 z0) w0 w1 w2 w3 v0 v1 v2 v3
      + p * (q1 * sym4Quad M1 v0 v1 v2 v3 + q2 * sym4Quad M2 v0 v1 v2 v3 + q3 * sym4Quad M3 v0 v1 v2 v3)
      + p ^ 2 * (sym4Quad (netCombo M1 M2 M3 x0 y0 z0) w0 w1 w2 w3
                 + 2 * sym4Bilin (netCombo M1 M2 M3 q1 q2 q3) w0 w1 w2 w3 v0 v1 v2 v3
                 + p * sym4Quad (netCombo M1 M2 M3 q1 q2 q3) w0 w1 w2 w3) := by
  unfold sym4Quad sym4Bilin netCombo
  grind

theorem modp2_node_lift_invariance_int
    (M1 M2 M3 : Sym4 Int) (x0 y0 z0 q1 q2 q3 v0 v1 v2 v3 w0 w1 w2 w3 p : Int)
    (hker : p ∣ sym4Bilin (netCombo M1 M2 M3 x0 y0 z0) w0 w1 w2 w3 v0 v1 v2 v3)
    (hq1 : p ∣ sym4Quad M1 v0 v1 v2 v3)
    (hq2 : p ∣ sym4Quad M2 v0 v1 v2 v3)
    (hq3 : p ∣ sym4Quad M3 v0 v1 v2 v3) :
    p ^ 2 ∣ (sym4Quad (netCombo M1 M2 M3 (x0 + p * q1) (y0 + p * q2) (z0 + p * q3))
              (v0 + p * w0) (v1 + p * w1) (v2 + p * w2) (v3 + p * w3) -
             sym4Quad (netCombo M1 M2 M3 x0 y0 z0) v0 v1 v2 v3) := by
  rw [modp2_node_lift_expansion_specZ]
  rcases hker with ⟨k0, hk0⟩
  rcases hq1 with ⟨k1, hk1⟩
  rcases hq2 with ⟨k2, hk2⟩
  rcases hq3 with ⟨k3, hk3⟩
  rw [hk0, hk1, hk2, hk3]
  refine ⟨2 * k0 + q1 * k1 + q2 * k2 + q3 * k3 +
          (sym4Quad (netCombo M1 M2 M3 x0 y0 z0) w0 w1 w2 w3
           + 2 * sym4Bilin (netCombo M1 M2 M3 q1 q2 q3) w0 w1 w2 w3 v0 v1 v2 v3
           + p * sym4Quad (netCombo M1 M2 M3 q1 q2 q3) w0 w1 w2 w3), ?_⟩
  grind

/-- Exact 3×3 determinant of the upper-left block `A3`. -/
def det3 {R : Type} [CommRing R] (a00 a01 a02 a11 a12 a22 : R) : R :=
  a00 * (a11 * a22 - a12 * a12) - a01 * (a01 * a22 - a12 * a02) + a02 * (a01 * a12 - a11 * a02)

theorem modp2_rank3_node_det_regularity_iff
    (p : Nat) (hp : IsPrime p)
    (a00 a01 a02 a11 a12 a22 u0 u1 u2 d : Int)
    (hrk3 : ¬ ((p : Int) ∣ det3 a00 a01 a02 a11 a12 a22)) :
    ((p : Int) ^ 2 ∣
      det4 a00 a01 a02 ((p : Int) * u0)
           a01 a11 a12 ((p : Int) * u1)
           a02 a12 a22 ((p : Int) * u2)
           ((p : Int) * u0) ((p : Int) * u1) ((p : Int) * u2) ((p : Int) * d))
    ↔ ((p : Int) ∣ d) := by
  have hp_ne : (p : Int) ≠ 0 := by have := hp.1; omega
  have hexp :
      det4 a00 a01 a02 ((p : Int) * u0)
           a01 a11 a12 ((p : Int) * u1)
           a02 a12 a22 ((p : Int) * u2)
           ((p : Int) * u0) ((p : Int) * u1) ((p : Int) * u2) ((p : Int) * d)
      = (p : Int) * det3 a00 a01 a02 a11 a12 a22 * d +
        (p : Int) ^ 2 * (
          - u0 ^ 2 * (a11 * a22 - a12 ^ 2) - u1 ^ 2 * (a00 * a22 - a02 ^ 2) - u2 ^ 2 * (a00 * a11 - a01 ^ 2)
          + 2 * u0 * u1 * (a01 * a22 - a02 * a12) - 2 * u0 * u2 * (a01 * a12 - a02 * a11)
          + 2 * u1 * u2 * (a00 * a12 - a01 * a02)) := by
    unfold det4 det3; grind
  rw [hexp]
  let Q2 := - u0 ^ 2 * (a11 * a22 - a12 ^ 2) - u1 ^ 2 * (a00 * a22 - a02 ^ 2) - u2 ^ 2 * (a00 * a11 - a01 ^ 2)
            + 2 * u0 * u1 * (a01 * a22 - a02 * a12) - 2 * u0 * u2 * (a01 * a12 - a02 * a11)
            + 2 * u1 * u2 * (a00 * a12 - a01 * a02)
  change ((p : Int) ^ 2 ∣ (p : Int) * det3 a00 a01 a02 a11 a12 a22 * d + (p : Int) ^ 2 * Q2) ↔ _
  constructor
  · intro h
    rcases h with ⟨k, hk⟩
    have hmul : (p : Int) * (det3 a00 a01 a02 a11 a12 a22 * d) = (p : Int) * ((p : Int) * (k - Q2)) := by grind
    have hdiv : (p : Int) ∣ det3 a00 a01 a02 a11 a12 a22 * d := ⟨k - Q2, Int.eq_of_mul_eq_mul_left hp_ne hmul⟩
    rcases euclid_lemma_int hp hdiv with hbad | hd
    · exact absurd hbad hrk3
    · exact hd
  · intro hd
    rcases hd with ⟨d', rfl⟩
    refine ⟨det3 a00 a01 a02 a11 a12 a22 * d' + Q2, ?_⟩
    grind

theorem int_congruence_range_bound (L m : Nat) (t : Int) (hm : 1 ≤ m) :
    ((List.range L).filter (fun x : Nat => decide ((m : Int) ∣ (x : Int) - t))).length ≤ L / m + 1 := by

  have hmZ : (0 : Int) < (m : Int) := by omega
  let r : Nat := (t % (m : Int)).toNat
  have hr_eq : (r : Int) = t % (m : Int) := by
    have h0 : 0 ≤ t % (m : Int) := Int.emod_nonneg t (by omega)
    omega
  have hr_lt : r < m := by
    have hlt : t % (m : Int) < (m : Int) := Int.emod_lt_of_pos t hmZ
    omega
  have hrmod : r % m = r := Nat.mod_eq_of_lt hr_lt
  have hqt_main : t = (m : Int) * (t / (m : Int)) + (r : Int) := by
    have hdiv := Int.mul_ediv_add_emod t (m : Int)
    omega
  have heq : (List.range L).filter (fun x : Nat => decide ((m : Int) ∣ (x : Int) - t)) =
             (List.range L).filter (fun x : Nat => x % m == r % m) := by
    congr 1; funext x
    rw [hrmod]
    have hx_div : (x : Int) = (m : Int) * ((x / m : Nat) : Int) + ((x % m : Nat) : Int) := by
      have hdiv := Nat.div_add_mod x m
      have hcast : ((m * (x / m) + x % m : Nat) : Int) = (x : Int) := by exact_mod_cast hdiv
      simp only [Int.natCast_add, Int.natCast_mul] at hcast
      omega
    by_cases h : (m : Int) ∣ (x : Int) - t
    · have hxmod : x % m = r := by
        rcases h with ⟨k, hk⟩
        have hsub : (m : Int) * (((x / m : Nat) : Int) - (k + t / (m : Int))) = (r : Int) - ((x % m : Nat) : Int) := by
          grind
        have hxm_lt : x % m < m := Nat.mod_lt x (by omega)
        have hq0 : ((x / m : Nat) : Int) - (k + t / (m : Int)) = 0 := by
          by_cases hgt : 1 ≤ ((x / m : Nat) : Int) - (k + t / (m : Int))
          · have : (m : Int) * 1 ≤ (m : Int) * (((x / m : Nat) : Int) - (k + t / (m : Int))) :=
              Int.mul_le_mul_of_nonneg_left hgt (by omega)
            omega
          · by_cases hlt : ((x / m : Nat) : Int) - (k + t / (m : Int)) ≤ -1
            · have : (m : Int) * (((x / m : Nat) : Int) - (k + t / (m : Int))) ≤ (m : Int) * (-1) :=
                Int.mul_le_mul_of_nonneg_left hlt (by omega)
              omega
            · omega
        rw [hq0] at hsub; omega
      simp [h, hxmod]
    · have hxne : x % m ≠ r := by
        intro heqr
        apply h
        refine ⟨((x / m : Nat) : Int) - t / (m : Int), ?_⟩
        have hr_cast : ((x % m : Nat) : Int) = (r : Int) := by exact_mod_cast heqr
        grind
      simp [h, hxne]
  rw [heq]
  exact ThirdIntersection.CongruenceIntervals.congruence_interval_count_bound L m r hm

theorem filter_boxPoints_pivot_step (n L m : Nat) (hm : 1 ≤ m)
    (Pbase : List Int → Bool) (t : List Int → Int) :
    ((boxPoints (n + 1) L).filter (fun v =>
      match v with
      | [] => false
      | x :: rest => Pbase rest && decide ((m : Int) ∣ x - t rest))).length
    ≤ (L / m + 1) * ((boxPoints n L).filter Pbase).length := by
  rw [filter_boxPoints_succ_eq_sum_fibers]
  have hfib : ∀ rest ∈ boxPoints n L,
      ((List.range L).filter (fun x : Nat => Pbase rest && decide ((m : Int) ∣ (x : Int) - t rest))).length ≤
        (if Pbase rest = true then L / m + 1 else 0) := by
    intro rest _
    cases hP : Pbase rest
    · simp
    · simp only [Bool.true_and, ite_true]
      exact int_congruence_range_bound L m (t rest) hm
  have hsum := sum_map_le_sum_map (boxPoints n L) _ _ hfib
  have hsum_eq : ∀ (ys : List (List Int)),
      (ys.map (fun rest => if Pbase rest = true then L / m + 1 else 0)).sum =
        (L / m + 1) * (ys.filter Pbase).length := by
    intro ys; induction ys with
    | nil => simp
    | cons y yr ihy =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ihy]
      cases Pbase y <;> simp <;> grind
  rw [hsum_eq] at hsum
  exact hsum

theorem six_pivot_sublattice_box_bound (L p : Nat) (hp : 1 ≤ p)
    (t1 t2 t3 t4 t5 t6 : List Int → Int) :
    let P0 : List Int → Bool := fun _ => true
    let P1 : List Int → Bool := fun v => match v with | [] => false | x :: r => P0 r && decide ((p : Int) ∣ x - t1 r)
    let P2 : List Int → Bool := fun v => match v with | [] => false | x :: r => P1 r && decide ((p : Int) ∣ x - t2 r)
    let P3 : List Int → Bool := fun v => match v with | [] => false | x :: r => P2 r && decide ((p : Int) ∣ x - t3 r)
    let P4 : List Int → Bool := fun v => match v with | [] => false | x :: r => P3 r && decide ((p : Int) ∣ x - t4 r)
    let P5 : List Int → Bool := fun v => match v with | [] => false | x :: r => P4 r && decide ((p : Int) ∣ x - t5 r)
    let P6 : List Int → Bool := fun v => match v with | [] => false | x :: r => P5 r && decide (((p ^ 2 : Nat) : Int) ∣ x - t6 r)
    ((boxPoints 30 L).filter P6).length ≤ L ^ 24 * (L / p + 1) ^ 5 * (L / p ^ 2 + 1) := by
  intro P0 P1 P2 P3 P4 P5 P6
  have hp2 : 1 ≤ p ^ 2 := Nat.pow_pos hp
  have h6 := filter_boxPoints_pivot_step 29 L (p ^ 2) hp2 P5 t6
  have h5 := filter_boxPoints_pivot_step 28 L p hp P4 t5
  have h4 := filter_boxPoints_pivot_step 27 L p hp P3 t4
  have h3 := filter_boxPoints_pivot_step 26 L p hp P2 t3
  have h2 := filter_boxPoints_pivot_step 25 L p hp P1 t2
  have h1 := filter_boxPoints_pivot_step 24 L p hp P0 t1
  have h0 : ((boxPoints 24 L).filter P0).length = L ^ 24 := by
    have hall : ∀ v ∈ boxPoints 24 L, P0 v = true := fun _ _ => rfl
    rw [ThirdIntersection.LargePrimeProjection.filter_length_eq_of_forall _ P0 hall, boxPoints_length]
  let A := L / p + 1
  let B := L / p ^ 2 + 1
  have c1 : ((boxPoints 25 L).filter P1).length ≤ A * L ^ 24 := by rw [← h0]; exact h1
  have c2 : ((boxPoints 26 L).filter P2).length ≤ A * (A * L ^ 24) := Nat.le_trans h2 (Nat.mul_le_mul_left A c1)
  have c3 : ((boxPoints 27 L).filter P3).length ≤ A * (A * (A * L ^ 24)) := Nat.le_trans h3 (Nat.mul_le_mul_left A c2)
  have c4 : ((boxPoints 28 L).filter P4).length ≤ A * (A * (A * (A * L ^ 24))) := Nat.le_trans h4 (Nat.mul_le_mul_left A c3)
  have c5 : ((boxPoints 29 L).filter P5).length ≤ A * (A * (A * (A * (A * L ^ 24)))) := Nat.le_trans h5 (Nat.mul_le_mul_left A c4)
  have c6 : ((boxPoints 30 L).filter P6).length ≤ B * (A * (A * (A * (A * (A * L ^ 24))))) := Nat.le_trans h6 (Nat.mul_le_mul_left B c5)
  have hpow5 : A ^ 5 = A * A * A * A * A := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hrew : B * (A * (A * (A * (A * (A * L ^ 24))))) = L ^ 24 * A ^ 5 * B := by
    rw [hpow5]; grind
  exact Nat.le_trans c6 (by rw [hrew]; exact Nat.le_refl _)

theorem projective_node_pair_count_le (p : Nat) (hp : 2 ≤ p) :
    (p ^ 2 + p + 1) * (p ^ 3 + p ^ 2 + p + 1) ≤ 4 * p ^ 5 := by
  have hp2 : p ^ 2 = p * p := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hp3 : p ^ 3 = p * p * p := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hp5 : p ^ 5 = p ^ 2 * p ^ 3 := by rw [← Nat.pow_add]
  have h1 : p ^ 2 + p + 1 ≤ 2 * p ^ 2 := by
    have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp
    omega
  have h2 : p ^ 3 + p ^ 2 + p + 1 ≤ 2 * p ^ 3 := by
    have : 2 * p ≤ p * p := Nat.mul_le_mul_right p hp
    have : 2 * (p * p) ≤ p * p * p := by
      have := Nat.mul_le_mul_left (p * p) hp; grind
    omega
  have hmul := Nat.mul_le_mul h1 h2
  have heq : 2 * p ^ 2 * (2 * p ^ 3) = 4 * p ^ 5 := by rw [hp5]; grind
  omega

theorem modp2_node_three_range_bounds (p L cnt : Nat) (hp : 2 ≤ p)
    (hcnt : cnt ≤ (p ^ 2 + p + 1) * (p ^ 3 + p ^ 2 + p + 1) * (L ^ 24 * (L / p + 1) ^ 5 * (L / p ^ 2 + 1))) :
    (p ^ 2 ≤ L → p * p * cnt ≤ 256 * L ^ 30) ∧
    (p ≤ L → L < p ^ 2 → cnt ≤ 256 * L ^ 29) ∧
    (L < p → cnt ≤ 256 * p ^ 5 * L ^ 24) := by
  have hpair := projective_node_pair_count_le p hp
  have hcnt4 : cnt ≤ 4 * p ^ 5 * (L ^ 24 * (L / p + 1) ^ 5 * (L / p ^ 2 + 1)) :=
    Nat.le_trans hcnt (Nat.mul_le_mul_right _ hpair)
  refine ⟨?_, ?_, ?_⟩
  · -- Range 1: p^2 ≤ L => p*(L/p + 1) ≤ 2*L AND p^2*(L/p^2 + 1) ≤ 2*L
    intro hp2L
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
    have hpow5 : (p * (L / p + 1)) ^ 5 ≤ 32 * L ^ 5 := by
      have h32 : (2 * L) ^ 5 = 32 * L ^ 5 := by rw [Nat.mul_pow]
      rw [← h32]; exact Nat.pow_le_pow_left h2p 5
    have hmul := Nat.mul_le_mul_left (p * p) hcnt4
    have hrew_l : p * p * (4 * p ^ 5 * (L ^ 24 * (L / p + 1) ^ 5 * (L / p ^ 2 + 1))) =
                  4 * L ^ 24 * (p * (L / p + 1)) ^ 5 * (p ^ 2 * (L / p ^ 2 + 1)) := by
      rw [Nat.mul_pow]
      have e2 : p ^ 2 = p * p := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [e2]; grind
    have hprod : 4 * L ^ 24 * (p * (L / p + 1)) ^ 5 * (p ^ 2 * (L / p ^ 2 + 1)) ≤
                 4 * L ^ 24 * (32 * L ^ 5) * (2 * L) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left (4 * L ^ 24) hpow5) h2p2
    have hrew_r : 4 * L ^ 24 * (32 * L ^ 5) * (2 * L) = 256 * L ^ 30 := by
      have h30 : L ^ 30 = L ^ 24 * L ^ 5 * L := by
        have h29 : L ^ 29 = L ^ 24 * L ^ 5 := by rw [← Nat.pow_add]
        have h30' : L ^ 30 = L ^ 29 * L := by rw [Nat.pow_succ]
        rw [h30', h29]
      rw [h30]; grind
    omega
  · -- Range 2: p ≤ L < p^2 => p*(L/p + 1) ≤ 2*L AND L/p^2 = 0 => L/p^2 + 1 = 1
    intro hpL hLp2
    have h2p : p * (L / p + 1) ≤ 2 * L := by
      have hdiv : p * (L / p) ≤ L := Nat.mul_div_le L p
      have : p * (L / p + 1) = p * (L / p) + p := by grind
      omega
    have hdiv0 : L / p ^ 2 = 0 := Nat.div_eq_of_lt hLp2
    rw [hdiv0] at hcnt4
    have hpow5 : (p * (L / p + 1)) ^ 5 ≤ 32 * L ^ 5 := by
      have h32 : (2 * L) ^ 5 = 32 * L ^ 5 := by rw [Nat.mul_pow]
      rw [← h32]; exact Nat.pow_le_pow_left h2p 5
    have hrew_l : 4 * p ^ 5 * (L ^ 24 * (L / p + 1) ^ 5 * (0 + 1)) =
                  4 * L ^ 24 * (p * (L / p + 1)) ^ 5 := by
      rw [Nat.mul_pow]; grind
    have hprod : 4 * L ^ 24 * (p * (L / p + 1)) ^ 5 ≤ 4 * L ^ 24 * (32 * L ^ 5) :=
      Nat.mul_le_mul_left (4 * L ^ 24) hpow5
    have hrew_r : 4 * L ^ 24 * (32 * L ^ 5) = 128 * L ^ 29 := by
      have h29 : L ^ 29 = L ^ 24 * L ^ 5 := by rw [← Nat.pow_add]
      rw [h29]; grind
    omega
  · -- Range 3: L < p => L/p = 0 AND L/p^2 = 0 => cnt ≤ 4 * p^5 * L^24 ≤ 256 * p^5 * L^24
    intro hLp
    have hdiv1 : L / p = 0 := Nat.div_eq_of_lt hLp
    have hLp2 : L < p ^ 2 := by
      have : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
      have e2 : p ^ 2 = p * p := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      omega
    have hdiv2 : L / p ^ 2 = 0 := Nat.div_eq_of_lt hLp2
    rw [hdiv1, hdiv2] at hcnt4
    simp only [Nat.zero_add, Nat.one_pow, Nat.mul_one] at hcnt4
    have h256 : 4 * p ^ 5 * L ^ 24 ≤ 256 * p ^ 5 * L ^ 24 := by
      have h1 : 4 * (p ^ 5 * L ^ 24) ≤ 256 * (p ^ 5 * L ^ 24) := Nat.mul_le_mul_right _ (by decide)
      grind
    omega

end ThirdIntersection.Genus3ModP2NodeTail
