import ThirdIntersection.HyperbolaAndFejer
import ThirdIntersection.SegreVeroneseDual

namespace ThirdIntersection.DisjointMinorsAndFejer

open Lean.Grind
open ThirdIntersection.LargePrimeGeometricSieve
open ThirdIntersection.CharacterAverages
open ThirdIntersection.SegreVeroneseDual
open ThirdIntersection.HyperbolaAndFejer

theorem two_disjoint_minors_sv_identities (P : Fin 3 → Int) (v : Fin 4 → Int) :
    svEntry P v 0 0 0 * svEntry P v 1 0 1 = svEntry P v 1 0 0 * svEntry P v 0 0 1 ∧
    svEntry P v 0 0 2 * svEntry P v 2 0 3 = svEntry P v 0 0 3 * svEntry P v 2 0 2 ∧
    svEntry P v 0 0 2 * svEntry P v 2 0 0 = svEntry P v 0 0 0 * svEntry P v 2 0 2 := by
  unfold svEntry
  refine ⟨by simp; grind, by simp; grind, by simp; grind⟩

theorem two_disjoint_minors_6pivot_uniqueness_modp2
    (p L : Nat) (hp : IsPrime p) (hp_odd : p ≠ 2) (hL : 3 ≤ L)
    (U U' : Fin 3 → Fin 4 → Fin 4 → Int)
    (P P' : Fin 3 → Int) (v v' : Fin 4 → Int)
    (hbox : ∀ k i j, (U k i j).natAbs ≤ p ^ 2 / L ∧ (U' k i j).natAbs ≤ p ^ 2 / L)
    (hsv : ∀ k i j, (p : Int) ^ 2 ∣ U k i j - svEntry P v k i j)
    (hsv' : ∀ k i j, (p : Int) ^ 2 ∣ U' k i j - svEntry P' v' k i j)
    (hu0 : ¬ ((p : Int) ∣ U 0 0 0))
    (hu2 : ¬ ((p : Int) ∣ U 0 0 2))
    (hg1_a : U 0 0 0 = U' 0 0 0) (hg1_c : U 1 0 0 = U' 1 0 0) (hg1_b : U 0 0 1 = U' 0 0 1)
    (hg2_a : U 0 0 2 = U' 0 0 2) (hg2_b : U 0 0 3 = U' 0 0 3) (hg2_c : U 2 0 2 = U' 2 0 2) :
    ((p : Int) ^ 2 ∣ U 0 0 0 * U 1 0 1 - U 1 0 0 * U 0 0 1) ∧
    ((p : Int) ^ 2 ∣ U 0 0 2 * U 2 0 3 - U 0 0 3 * U 2 0 2) ∧
    (∀ k i j, U k i j = U' k i j) := by
  have hmul_cong : ∀ {a b c d : Int},
      (p : Int) ^ 2 ∣ a - b → (p : Int) ^ 2 ∣ c - d → (p : Int) ^ 2 ∣ a * c - b * d := by
    rintro a b c d ⟨k1, hk1⟩ ⟨k2, hk2⟩
    exact ⟨k1 * c + b * k2, by grind⟩
  have hid := two_disjoint_minors_sv_identities P v
  have hid' := two_disjoint_minors_sv_identities P' v'
  have h2H : 2 * (p ^ 2 / L) < p ^ 2 := by
    have hp2_pos : 0 < p ^ 2 := Nat.pow_pos (by have := hp.1; omega)
    have hdiv : L * (p ^ 2 / L) ≤ p ^ 2 := Nat.mul_div_le (p ^ 2) L
    have h3 : 3 * (p ^ 2 / L) ≤ L * (p ^ 2 / L) := Nat.mul_le_mul_right _ hL
    have : 3 * (p ^ 2 / L) ≤ p ^ 2 := Nat.le_trans h3 hdiv
    by_cases h0 : p ^ 2 / L = 0 <;> omega
  have hm1 : (p : Int) ^ 2 ∣ U 0 0 0 * U 1 0 1 - U 1 0 0 * U 0 0 1 := by
    rcases hmul_cong (hsv 0 0 0) (hsv 1 0 1) with ⟨k1, hk1⟩
    rcases hmul_cong (hsv 1 0 0) (hsv 0 0 1) with ⟨k2, hk2⟩
    exact ⟨k1 - k2, by rw [hid.1] at hk1; grind⟩
  have hm2 : (p : Int) ^ 2 ∣ U 0 0 2 * U 2 0 3 - U 0 0 3 * U 2 0 2 := by
    rcases hmul_cong (hsv 0 0 2) (hsv 2 0 3) with ⟨k1, hk1⟩
    rcases hmul_cong (hsv 0 0 3) (hsv 2 0 2) with ⟨k2, hk2⟩
    exact ⟨k1 - k2, by rw [hid.2.1] at hk1; grind⟩
  have hU200 : U 2 0 0 = U' 2 0 0 := by
    rcases hmul_cong (hsv 0 0 2) (hsv 2 0 0) with ⟨k1, hk1⟩
    rcases hmul_cong (hsv' 0 0 2) (hsv' 2 0 0) with ⟨k2, hk2⟩
    rcases hmul_cong (hsv 0 0 0) (hsv 2 0 2) with ⟨k3, hk3⟩
    rcases hmul_cong (hsv' 0 0 0) (hsv' 2 0 2) with ⟨k4, hk4⟩
    have hcong : (p : Int) ^ 2 ∣ U 0 0 2 * U 2 0 0 - U 0 0 2 * U' 2 0 0 :=
      ⟨k1 - k2 - k3 + k4, by rw [hid.2.2] at hk1; rw [hid'.2.2] at hk2; grind⟩
    exact modp2_unique_in_box p (p ^ 2 / L) hp h2H (U 0 0 2) (U 2 0 0) (U' 2 0 0)
      hu2 (hbox 2 0 0).1 (hbox 2 0 0).2 hcong
  have hpiv_k : ∀ k : Fin 3, U k 0 0 = U' k 0 0 := by
    intro k; match k with | ⟨0, _⟩ => exact hg1_a | ⟨1, _⟩ => exact hg1_c | ⟨2, _⟩ => exact hU200
  have hpiv_i : ∀ i : Fin 4, U 0 0 i = U' 0 0 i := by
    intro i; match i with | ⟨0, _⟩ => exact hg1_a | ⟨1, _⟩ => exact hg1_b | ⟨2, _⟩ => exact hg2_a | ⟨3, _⟩ => exact hg2_b
  exact ⟨hm1, hm2, (segre_veronese_unique_lift_24_coords_modp2 p L hp hp_odd hL U U' P P' v v' hbox hsv hsv' hu0 hpiv_k hpiv_i).2⟩

theorem two_disjoint_minors_sharp_log2_L4_over_3_bound
    (L P C : Nat) (err : Nat → Nat)
    (hL : 3 ≤ L) (hP : L ≤ P)
    (hcut : P ^ 6 * (Nat.log2 P + 2) ^ 2 ≤ L ^ 8)
    (herr : ∀ p, 1 ≤ p → p ≤ P →
      err p ≤ C * (L ^ 26 * p + L ^ 25 * p ^ 2 + L ^ 24 * p ^ 3 + L ^ 23 * p ^ 4 + L ^ 22 * p ^ 5 + L ^ 19 * p ^ 4) *
                  (Nat.log2 p + 2) ^ 2) :
    sum1To P err ≤ 6 * C * L ^ 30 := by
  have hlog_mono : ∀ p, p ≤ P → Nat.log2 p ≤ Nat.log2 P := by
    intro p hp
    by_cases hp0 : p = 0
    · subst hp0; simp
    · by_cases hP0 : P = 0
      · omega
      · exact Nat.le_of_not_lt fun hlt => by
          have h1 : 2 ^ (Nat.log2 P + 1) ≤ 2 ^ Nat.log2 p := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : 2 ^ Nat.log2 p ≤ p := Nat.log2_self_le hp0
          have h3 : P < 2 ^ (Nat.log2 P + 1) := (Nat.log2_lt hP0).mp (Nat.lt_succ_self _)
          omega
  let B := L ^ 26 * P + L ^ 25 * P ^ 2 + L ^ 24 * P ^ 3 + L ^ 23 * P ^ 4 + L ^ 22 * P ^ 5 + L ^ 19 * P ^ 4
  have hpt : ∀ p, 1 ≤ p → p ≤ P → err p ≤ C * B * (Nat.log2 P + 2) ^ 2 := by
    intro p hp1 hpP
    have h1 := herr p hp1 hpP
    have hp2 : p ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hpP 2
    have hp3 : p ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left hpP 3
    have hp4 : p ^ 4 ≤ P ^ 4 := Nat.pow_le_pow_left hpP 4
    have hp5 : p ^ 5 ≤ P ^ 5 := Nat.pow_le_pow_left hpP 5
    have hlg : (Nat.log2 p + 2) ^ 2 ≤ (Nat.log2 P + 2) ^ 2 := Nat.pow_le_pow_left (by have := hlog_mono p hpP; omega) 2
    have hB : L ^ 26 * p + L ^ 25 * p ^ 2 + L ^ 24 * p ^ 3 + L ^ 23 * p ^ 4 + L ^ 22 * p ^ 5 + L ^ 19 * p ^ 4 ≤ B := by
      dsimp only [B]
      exact Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add (Nat.mul_le_mul_left _ hpP) (Nat.mul_le_mul_left _ hp2))
              (Nat.mul_le_mul_left _ hp3))
            (Nat.mul_le_mul_left _ hp4))
          (Nat.mul_le_mul_left _ hp5))
        (Nat.mul_le_mul_left _ hp4)
    exact Nat.le_trans h1 (Nat.mul_le_mul (Nat.mul_le_mul_left C hB) hlg)
  have hsum_le : ∀ (n : Nat) (f g : Nat → Nat), (∀ k, 1 ≤ k → k ≤ n → f k ≤ g k) → sum1To n f ≤ sum1To n g := by
    intro n f g h
    induction n with
    | zero => exact Nat.le_refl 0
    | succ k ih => simp only [sum1To]; exact Nat.add_le_add (ih (fun j hj1 hjk => h j hj1 (by omega))) (h (k + 1) (by omega) (Nat.le_refl _))
  have hsum_c : ∀ n c : Nat, sum1To n (fun _ => c) = n * c := by
    intro n c; induction n with | zero => simp [sum1To] | succ k ih => simp only [sum1To, ih, Nat.succ_mul]
  have htot := hsum_le P err (fun _ => C * B * (Nat.log2 P + 2) ^ 2) hpt
  rw [hsum_c] at htot
  let Lg := (Nat.log2 P + 2) ^ 2
  have hmain : L ^ 22 * (P ^ 6 * Lg) ≤ L ^ 30 := by
    have := Nat.mul_le_mul_left (L ^ 22) hcut
    have e : L ^ 22 * L ^ 8 = L ^ 30 := by rw [← Nat.pow_add]
    rwa [e] at this
  have hdom : ∀ (k : Nat), k ≤ 4 → L ^ (22 + k) * (P ^ (6 - k) * Lg) ≤ L ^ 30 := by
    intro k hk
    have hLkPk : L ^ k ≤ P ^ k := Nat.pow_le_pow_left hP k
    have hstep : L ^ (22 + k) * (P ^ (6 - k) * Lg) ≤ L ^ 22 * (P ^ 6 * Lg) := by
      have eL : L ^ (22 + k) * (P ^ (6 - k) * Lg) = L ^ k * (L ^ 22 * P ^ (6 - k) * Lg) := by
        rw [Nat.pow_add]; grind
      have eP : L ^ 22 * (P ^ 6 * Lg) = P ^ k * (L ^ 22 * P ^ (6 - k) * Lg) := by
        have e6 : P ^ 6 = P ^ k * P ^ (6 - k) := by rw [← Nat.pow_add]; congr 1; omega
        rw [e6]; grind
      rw [eL, eP]; exact Nat.mul_le_mul_right _ hLkPk
    exact Nat.le_trans hstep hmain
  have t1 : L ^ 26 * (P ^ 2 * Lg) ≤ L ^ 30 := hdom 4 (by decide)
  have t2 : L ^ 25 * (P ^ 3 * Lg) ≤ L ^ 30 := hdom 3 (by decide)
  have t3 : L ^ 24 * (P ^ 4 * Lg) ≤ L ^ 30 := hdom 2 (by decide)
  have t4 : L ^ 23 * (P ^ 5 * Lg) ≤ L ^ 30 := hdom 1 (by decide)
  have t5 : L ^ 22 * (P ^ 6 * Lg) ≤ L ^ 30 := hmain
  have t6 : L ^ 19 * (P ^ 5 * Lg) ≤ L ^ 30 := by
    have hL19 : L ^ 19 ≤ L ^ 23 := Nat.pow_le_pow_right (by omega) (by decide)
    exact Nat.le_trans (Nat.mul_le_mul_right _ hL19) t4
  have hcomb : P * (C * B * Lg) =
      C * (L ^ 26 * (P ^ 2 * Lg) + L ^ 25 * (P ^ 3 * Lg) + L ^ 24 * (P ^ 4 * Lg) +
           L ^ 23 * (P ^ 5 * Lg) + L ^ 22 * (P ^ 6 * Lg) + L ^ 19 * (P ^ 5 * Lg)) := by
    dsimp only [B]
    have e2 : P * P = P ^ 2 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have e3 : P * P ^ 2 = P ^ 3 := by simp only [Nat.pow_succ]; grind
    have e4 : P * P ^ 3 = P ^ 4 := by simp only [Nat.pow_succ]; grind
    have e5 : P * P ^ 4 = P ^ 5 := by simp only [Nat.pow_succ]; grind
    have e6 : P * P ^ 5 = P ^ 6 := by simp only [Nat.pow_succ]; grind
    grind
  rw [hcomb] at htot
  have h6 : C * (L ^ 26 * (P ^ 2 * Lg) + L ^ 25 * (P ^ 3 * Lg) + L ^ 24 * (P ^ 4 * Lg) +
                 L ^ 23 * (P ^ 5 * Lg) + L ^ 22 * (P ^ 6 * Lg) + L ^ 19 * (P ^ 5 * Lg)) ≤ 6 * C * L ^ 30 := by
    have hsum6 : L ^ 26 * (P ^ 2 * Lg) + L ^ 25 * (P ^ 3 * Lg) + L ^ 24 * (P ^ 4 * Lg) +
                 L ^ 23 * (P ^ 5 * Lg) + L ^ 22 * (P ^ 6 * Lg) + L ^ 19 * (P ^ 5 * Lg) ≤ 6 * L ^ 30 := by omega
    have hm := Nat.mul_le_mul_left C hsum6
    have e : C * (6 * L ^ 30) = 6 * C * L ^ 30 := by grind
    rwa [e] at hm
  exact Nat.le_trans htot h6

private theorem charP_add_local {R : Type} [CommRing R] (ζ : R) (M : Nat) (hM : 0 < M)
    (hζM : rpow ζ M = 1) (a b : Int) :
    charP ζ M (a + b) = charP ζ M a * charP ζ M b := by
  unfold charP
  have ha0 : 0 ≤ a % (M : Int) := Int.emod_nonneg a (by omega)
  have hb0 : 0 ≤ b % (M : Int) := Int.emod_nonneg b (by omega)
  have hab0 : 0 ≤ (a + b) % (M : Int) := Int.emod_nonneg (a + b) (by omega)
  have h1 : (a % (M : Int) + b % (M : Int)) % (M : Int) = (a + b) % (M : Int) :=
    (Int.add_emod a b (M : Int)).symm
  have hcast : ((((a % (M : Int)).toNat + (b % (M : Int)).toNat) % M : Nat) : Int) =
               (a % (M : Int) + b % (M : Int)) % (M : Int) := by
    rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0]
  have hmod_nat : ((a % (M : Int)).toNat + (b % (M : Int)).toNat) % M = ((a + b) % (M : Int)).toNat := by
    have h2 : ((((a % (M : Int)).toNat + (b % (M : Int)).toNat) % M : Nat) : Int) = (a + b) % (M : Int) :=
      hcast.trans h1
    omega
  have hrpow_add : ∀ x y : Nat, rpow ζ (x + y) = rpow ζ x * rpow ζ y := by
    intro x y; induction x with
    | zero => simp [rpow]; grind
    | succ k ih => rw [Nat.succ_add, rpow, rpow, ih]; grind
  have hrpow_mul : ∀ x y : Nat, rpow ζ (x * y) = rpow (rpow ζ x) y := by
    intro x y; induction y with
    | zero => simp [rpow]
    | succ k ih => rw [Nat.mul_succ, hrpow_add, ih, rpow]; grind
  have hrpow_1 : ∀ n : Nat, rpow (1 : R) n = 1 := by
    intro n; induction n with | zero => rfl | succ k ih => rw [rpow, ih]; grind
  have hrpow_mod : ∀ n : Nat, rpow ζ (n % M) = rpow ζ n := by
    intro n
    have hdiv := Nat.div_add_mod n M
    have h1' : rpow ζ n = rpow ζ (M * (n / M) + n % M) := by rw [hdiv]
    rw [h1', hrpow_add, hrpow_mul, hζM, hrpow_1]; grind
  rw [← hrpow_add, ← hmod_nat, hrpow_mod]

theorem dirichlet_telescoping_identity_specZ {R : Type} [CommRing R]
    (ζ : R) (M L : Nat) (u : Int) (hM : 0 < M) (hζM : rpow ζ M = 1) :
    (charP ζ M u - 1) * dirichletSum ζ M L u =
      charP ζ M (((L : Int) + 1) * u) - charP ζ M (-(L : Int) * u) := by
  unfold dirichletSum symBox
  suffices ∀ (N : Nat) (s : Int),
      (charP ζ M u - 1) * ringSum ((List.range N).map (fun k : Nat => (k : Int) + s)) (fun a => charP ζ M (a * u)) =
      charP ζ M (((N : Int) + s) * u) - charP ζ M (s * u) by
    have h := this (2 * L + 1) (-(L : Int))
    have hmap : ((List.range (2 * L + 1)).map (fun k : Nat => (k : Int) - (L : Int))) =
                ((List.range (2 * L + 1)).map (fun k : Nat => (k : Int) + -(L : Int))) := by
      apply List.map_congr_left; intro k _; grind
    have hend : ((2 * L + 1 : Nat) : Int) + -(L : Int) = (L : Int) + 1 := by omega
    rw [hmap, h, hend]
  intro N s
  induction N with
  | zero => simp [ringSum]; grind
  | succ k ih =>
    have h_app : ∀ (l1 l2 : List Int) (f : Int → R), ringSum (l1 ++ l2) f = ringSum l1 f + ringSum l2 f := by
      intro l1 l2 f; induction l1 with
      | nil => simp [ringSum]; grind
      | cons a xs ihl => simp only [List.cons_append, ringSum, ihl]; grind
    rw [List.range_succ, List.map_append, h_app]
    have hdist : (charP ζ M u - 1) *
        (ringSum (List.map (fun k : Nat => (k : Int) + s) (List.range k)) (fun a => charP ζ M (a * u)) +
         ringSum (List.map (fun k : Nat => (k : Int) + s) [k]) (fun a => charP ζ M (a * u))) =
        (charP ζ M u - 1) * ringSum (List.map (fun k : Nat => (k : Int) + s) (List.range k)) (fun a => charP ζ M (a * u)) +
        (charP ζ M u - 1) * charP ζ M (((k : Int) + s) * u) := by
      simp only [List.map_cons, List.map_nil, ringSum]; grind
    rw [hdist, ih]
    have hstep : charP ζ M u * charP ζ M (((k : Int) + s) * u) = charP ζ M ((((k + 1 : Nat) : Int) + s) * u) := by
      rw [← charP_add_local ζ M hM hζM]
      have e : u + ((k : Int) + s) * u = (((k + 1 : Nat) : Int) + s) * u := by grind
      rw [e]
    have h1 : (charP ζ M u - 1) * charP ζ M (((k : Int) + s) * u) =
              charP ζ M ((((k + 1 : Nat) : Int) + s) * u) - charP ζ M (((k : Int) + s) * u) := by
      rw [← hstep]; grind
    rw [h1]; grind

def cyclicConv {R : Type} [CommRing R] (M : Nat) (f g : Nat → R) (x : Nat) : R :=
  ringSum (List.range M) (fun y => f y * g ((((x : Int) - (y : Int)) % (M : Int)).toNat))

def convPow {R : Type} [CommRing R] (M : Nat) (f : Nat → R) : Nat → (Nat → R)
  | 0 => fun x => if x = 0 then 1 else 0
  | k + 1 => cyclicConv M f (convPow M f k)

def dft {R : Type} [CommRing R] (M : Nat) (ζ : R) (f : Nat → R) (u : Int) : R :=
  ringSum (List.range M) (fun x => f x * charP ζ M ((x : Int) * u))

private theorem rsum_swap_nat {R : Type} [CommRing R] (la lb : List Nat) (f : Nat → Nat → R) :
    ringSum la (fun a => ringSum lb (fun b => f a b)) =
    ringSum lb (fun b => ringSum la (fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [ringSum]
    induction lb with
    | nil => rfl
    | cons b bs ihb => simp only [ringSum, ← ihb]; grind
  | cons a as iha =>
    simp only [ringSum, iha]
    have hadd : ∀ (l : List Nat) (g1 g2 : Nat → R),
        ringSum l g1 + ringSum l g2 = ringSum l (fun b => g1 b + g2 b) := by
      intro l g1 g2
      induction l with
      | nil => simp [ringSum]; grind
      | cons b bs ih => simp only [ringSum, ← ih]; grind
    exact hadd lb (fun b => f a b) (fun b => ringSum as (fun x => f x b))

private theorem rsum_cyclic_shift {R : Type} [CommRing R] (M y : Nat) (_hM : 0 < M) (hy : y < M) (g : Nat → R) :
    ringSum (List.range M) (fun x => g ((((x : Int) - (y : Int)) % (M : Int)).toNat)) =
    ringSum (List.range M) g := by
  have h_app : ∀ (l1 l2 : List Nat) (f : Nat → R), ringSum (l1 ++ l2) f = ringSum l1 f + ringSum l2 f := by
    intro l1 l2 f; induction l1 with
    | nil => simp [ringSum]; grind
    | cons a xs ihl => simp only [List.cons_append, ringSum, ihl]; grind
  have h_map : ∀ (l : List Nat) (s : Nat → Nat) (f : Nat → R),
      ringSum (l.map s) f = ringSum l (fun x => f (s x)) := by
    intro l s f; induction l with | nil => rfl | cons a xs ih => simp only [List.map_cons, ringSum, ih]
  have h_congr : ∀ (l : List Nat) (f1 f2 : Nat → R), (∀ x ∈ l, f1 x = f2 x) → ringSum l f1 = ringSum l f2 := by
    intro l f1 f2 h; induction l with
    | nil => rfl
    | cons a xs ih => simp only [ringSum]; rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
  have hsplit_range : ∀ a b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (fun t => t + a) := by
    intro a b
    induction b with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, List.range_succ, ih, List.range_succ, List.map_append, List.append_assoc]
      simp [Nat.add_comm]
  have hMy : M = y + (M - y) := by omega
  have hMy2 : M = (M - y) + y := by omega
  have hLHS : List.range M = List.range y ++ (List.range (M - y)).map (fun t => t + y) := by
    conv => lhs; rw [hMy]
    exact hsplit_range y (M - y)
  have hRHS : List.range M = List.range (M - y) ++ (List.range y).map (fun t => t + (M - y)) := by
    conv => lhs; rw [hMy2]
    exact hsplit_range (M - y) y
  have p1 : ringSum (List.range y) (fun x => g ((((x : Int) - (y : Int)) % (M : Int)).toNat)) =
            ringSum ((List.range y).map (fun t => t + (M - y))) g := by
    rw [h_map]
    apply h_congr
    intro x hx
    have hx_lt := List.mem_range.mp hx
    congr 1
    have hmod : ((x : Int) - (y : Int)) % (M : Int) = ((x + (M - y) : Nat) : Int) := by
      have h1 : ((x : Int) - (y : Int)) = ((x + (M - y) : Nat) : Int) + (-1) * (M : Int) := by omega
      rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]; omega
  have p2 : ringSum ((List.range (M - y)).map (fun t => t + y)) (fun x => g ((((x : Int) - (y : Int)) % (M : Int)).toNat)) =
            ringSum (List.range (M - y)) g := by
    rw [h_map]
    apply h_congr
    intro t ht
    have ht_lt := List.mem_range.mp ht
    congr 1
    have hmod : (((t + y : Nat) : Int) - (y : Int)) % (M : Int) = (t : Int) := by
      have h1 : (((t + y : Nat) : Int) - (y : Int)) = (t : Int) := by omega
      rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]; omega
  have h1_lhs : ringSum (List.range M) (fun x => g ((((x : Int) - (y : Int)) % (M : Int)).toNat)) =
      ringSum (List.range y) (fun x => g ((((x : Int) - (y : Int)) % (M : Int)).toNat)) +
      ringSum ((List.range (M - y)).map (fun t => t + y)) (fun x => g ((((x : Int) - (y : Int)) % (M : Int)).toNat)) := by
    rw [hLHS, h_app]
  have h1_rhs : ringSum (List.range M) g =
      ringSum (List.range (M - y)) g + ringSum ((List.range y).map (fun t => t + (M - y))) g := by
    rw [hRHS, h_app]
  rw [h1_lhs, p1, p2, h1_rhs]
  grind

theorem iterated_fejer_fourier_pow_and_shell_convergence_specZ {R : Type} [CommRing R]
    (ζ : R) (M : Nat) (hM : 0 < M) (hζM : rpow ζ M = 1)
    (f : Nat → R) (u : Int) :
    (∀ g : Nat → R, dft M ζ (cyclicConv M f g) u = dft M ζ f u * dft M ζ g u) ∧
    (∀ k : Nat, dft M ζ (convPow M f k) u = rpow (dft M ζ f u) k) ∧
    (∀ S : Nat, 3 * (HyperbolaAndFejer.sumRange 0 (S + 1) (fun r => 4 ^ (S - r))) ≤ 4 * 4 ^ S) := by
  have hmul_r : ∀ (l : List Nat) (c : R) (h : Nat → R), ringSum l h * c = ringSum l (fun x => h x * c) := by
    intro l c h; induction l with | nil => simp [ringSum]; grind | cons a xs ih => simp only [ringSum, ← ih]; grind
  have hmul_l : ∀ (l : List Nat) (c : R) (h : Nat → R), c * ringSum l h = ringSum l (fun x => c * h x) := by
    intro l c h; induction l with | nil => simp [ringSum]; grind | cons a xs ih => simp only [ringSum, ← ih]; grind
  have h_congr : ∀ (l : List Nat) (f1 f2 : Nat → R), (∀ x ∈ l, f1 x = f2 x) → ringSum l f1 = ringSum l f2 := by
    intro l f1 f2 h; induction l with
    | nil => rfl
    | cons a xs ih => simp only [ringSum]; rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]
  have hconv : ∀ g : Nat → R, dft M ζ (cyclicConv M f g) u = dft M ζ f u * dft M ζ g u := by
    intro g
    unfold dft cyclicConv
    have h1 : ringSum (List.range M) (fun x => ringSum (List.range M) (fun y => f y * g ((((x : Int) - (y : Int)) % (M : Int)).toNat)) * charP ζ M ((x : Int) * u)) =
              ringSum (List.range M) (fun x => ringSum (List.range M) (fun y => f y * g ((((x : Int) - (y : Int)) % (M : Int)).toNat) * charP ζ M ((x : Int) * u))) := by
      apply h_congr; intro x _; rw [hmul_r]
    rw [h1, rsum_swap_nat]
    have h2 : ringSum (List.range M) (fun y => ringSum (List.range M) (fun x => f y * g ((((x : Int) - (y : Int)) % (M : Int)).toNat) * charP ζ M ((x : Int) * u))) =
              ringSum (List.range M) (fun y => (f y * charP ζ M ((y : Int) * u)) * ringSum (List.range M) (fun z => g z * charP ζ M ((z : Int) * u))) := by
      apply h_congr
      intro y hy
      have hy_lt := List.mem_range.mp hy
      have hfactor : ∀ x ∈ List.range M,
          f y * g ((((x : Int) - (y : Int)) % (M : Int)).toNat) * charP ζ M ((x : Int) * u) =
          (f y * charP ζ M ((y : Int) * u)) *
          (g ((((x : Int) - (y : Int)) % (M : Int)).toNat) * charP ζ M ((((((x : Int) - (y : Int)) % (M : Int)).toNat : Nat) : Int) * u)) := by
        intro x _
        have hmod : (((((x : Int) - (y : Int)) % (M : Int)).toNat : Nat) : Int) = ((x : Int) - (y : Int)) % (M : Int) := by
          have hnn : 0 ≤ ((x : Int) - (y : Int)) % (M : Int) := Int.emod_nonneg ((x : Int) - (y : Int)) (by omega)
          exact Int.toNat_of_nonneg hnn
        have hch : charP ζ M ((x : Int) * u) =
                   charP ζ M ((y : Int) * u) * charP ζ M ((((((x : Int) - (y : Int)) % (M : Int)).toNat : Nat) : Int) * u) := by
          rw [hmod]
          have hm : ((((x : Int) - (y : Int)) % (M : Int)) * u) % (M : Int) = (((x : Int) - (y : Int)) * u) % (M : Int) := by
            rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
          have hcm : charP ζ M ((((x : Int) - (y : Int)) % (M : Int)) * u) = charP ζ M (((x : Int) - (y : Int)) * u) := by
            unfold charP; rw [hm]
          rw [hcm, ← charP_add_local ζ M hM hζM]
          have e : (y : Int) * u + ((x : Int) - (y : Int)) * u = (x : Int) * u := by grind
          rw [e]
        rw [hch]; grind
      rw [h_congr (List.range M) _ _ hfactor, ← hmul_l]
      congr 1
      exact rsum_cyclic_shift M y hM hy_lt (fun z => g z * charP ζ M ((z : Int) * u))
    rw [h2, hmul_r]
  refine ⟨hconv, ?_, ?_⟩
  · intro k
    induction k with
    | zero =>
      unfold convPow dft rpow
      have h0 : ∀ x ∈ List.range M,
          (if x = 0 then (1 : R) else 0) * charP ζ M ((x : Int) * u) = if x = 0 then (1 : R) else 0 := by
        intro x _
        by_cases hx : x = 0
        · subst hx
          have hch0 : charP ζ M ((0 : Int) * u) = 1 := by
            unfold charP; rw [Int.zero_mul, Int.zero_emod]; rfl
          simp only [Int.ofNat_zero, ↓reduceIte]; rw [hch0]; grind
        · simp only [hx, ↓reduceIte]; grind
      rw [h_congr (List.range M) _ _ h0]
      have hM1 : M = (M - 1) + 1 := by omega
      cases hMeq : M with
      | zero => omega
      | succ m =>
        have hrange : List.range (m + 1) = 0 :: (List.range m).map (fun t => t + 1) := by
          clear hMeq hM1 h0 hconv
          induction m with
          | zero => rfl
          | succ n ihn =>
            calc List.range (n + 2)
                = List.range (n + 1) ++ [n + 1] := List.range_succ
              _ = (0 :: (List.range n).map (fun t => t + 1)) ++ [n + 1] := by rw [ihn]
              _ = 0 :: ((List.range n).map (fun t => t + 1) ++ [n + 1]) := rfl
              _ = 0 :: (List.range n ++ [n]).map (fun t => t + 1) := by rw [List.map_append]; rfl
              _ = 0 :: (List.range (n + 1)).map (fun t => t + 1) := by rw [← List.range_succ]
        rw [hrange, ringSum]
        have hzero : ∀ l : List Nat, (∀ x ∈ l, x ≠ 0) → ringSum l (fun x => if x = 0 then (1 : R) else 0) = 0 := by
          intro l hl; induction l with
          | nil => rfl
          | cons a xs ih =>
            have ha := hl a (List.mem_cons_self ..)
            simp only [ringSum, ha, ↓reduceIte, ih (fun x hx => hl x (List.mem_cons_of_mem a hx))]; grind
        rw [hzero _ (fun x hx => by rcases List.mem_map.mp hx with ⟨t, _, rfl⟩; omega)]
        simp only [↓reduceIte]; grind
    | succ m ih =>
      unfold convPow rpow
      rw [hconv, ih]
  · intro S
    suffices hstr : 3 * (HyperbolaAndFejer.sumRange 0 (S + 1) (fun r => 4 ^ (S - r))) + 1 ≤ 4 * 4 ^ S by omega
    induction S with
    | zero => simp [HyperbolaAndFejer.sumRange]
    | succ k ih =>
      have hrec : HyperbolaAndFejer.sumRange 0 (k + 2) (fun r => 4 ^ (k + 1 - r)) =
                  4 * HyperbolaAndFejer.sumRange 0 (k + 1) (fun r => 4 ^ (k - r)) + 1 := by
        rw [HyperbolaAndFejer.sumRange, Nat.zero_add, Nat.sub_self, Nat.pow_zero]
        congr 1
        have hmul4 : ∀ n : Nat, n ≤ k + 1 →
            HyperbolaAndFejer.sumRange 0 n (fun r => 4 ^ (k + 1 - r)) =
            4 * HyperbolaAndFejer.sumRange 0 n (fun r => 4 ^ (k - r)) := by
          intro n hn
          induction n with
          | zero => simp [HyperbolaAndFejer.sumRange]
          | succ m ihm =>
            simp only [HyperbolaAndFejer.sumRange, Nat.zero_add, ihm (by omega), Nat.mul_add]
            congr 1
            have he : k + 1 - m = (k - m) + 1 := by omega
            rw [he, Nat.pow_succ, Nat.mul_comm]
        exact hmul4 (k + 1) (Nat.le_refl _)
      rw [hrec, Nat.pow_succ]
      omega

end ThirdIntersection.DisjointMinorsAndFejer
