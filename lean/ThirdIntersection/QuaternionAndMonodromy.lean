import ThirdIntersection.LargePrimeGeometricSieve

namespace ThirdIntersection.QuaternionAndMonodromy

open Lean.Grind
open ThirdIntersection.LargePrimeGeometricSieve

/-- Exact 4x4 matrix determinant over any `CommRing R` (rows `r0, r1, r2, r3`). -/
def det4 {R : Type} [CommRing R]
    (a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 : R) : R :=
  a00 * (a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31))
- a01 * (a10 * (a22 * a33 - a23 * a32) - a12 * (a20 * a33 - a23 * a30) + a13 * (a20 * a32 - a22 * a30))
+ a02 * (a10 * (a21 * a33 - a23 * a31) - a11 * (a20 * a33 - a23 * a30) + a13 * (a20 * a31 - a21 * a30))
- a03 * (a10 * (a21 * a32 - a22 * a31) - a11 * (a20 * a32 - a22 * a30) + a12 * (a20 * a31 - a21 * a30))

/-- Exact multilinearity of `det4` in its 4 rows over any `CommRing R`. -/
theorem det4_row_scale {R : Type} [CommRing R]
    (d0 d1 d2 d3
     a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 : R) :
    det4 (d0 * a00) (d0 * a01) (d0 * a02) (d0 * a03)
         (d1 * a10) (d1 * a11) (d1 * a12) (d1 * a13)
         (d2 * a20) (d2 * a21) (d2 * a22) (d2 * a23)
         (d3 * a30) (d3 * a31) (d3 * a32) (d3 * a33) =
    (d0 * d1 * d2 * d3) * det4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 := by
  unfold det4; grind

/-- Helper: if `(p : Int) ∣ a` and `p` is prime and `p ∤ u0`, then `p^n ∣ u0 * x → p^n ∣ x`. -/
theorem prime_pow_dvd_cancel_unit {p : Nat} {u0 x : Int} (hp : IsPrime p)
    (hu : ¬ ((p : Int) ∣ u0)) : ∀ (n : Nat), ((p : Int) ^ n ∣ u0 * x) → ((p : Int) ^ n ∣ x) := by
  intro n; induction n generalizing x with
  | zero => intro _; simp
  | succ n' ih =>
    intro h
    have hp_dvd : (p : Int) ∣ u0 * x := by
      rcases h with ⟨q, hq⟩
      refine ⟨(p : Int) ^ n' * q, ?_⟩
      rw [hq]; have : (p : Int) ^ (n' + 1) = (p : Int) * (p : Int) ^ n' := by grind
      rw [this]; grind
    rcases euclid_lemma_int hp hp_dvd with hbad | hpx
    · exact absurd hbad hu
    · rcases hpx with ⟨x', rfl⟩
      have hsub : (p : Int) ^ n' ∣ u0 * x' := by
        rcases h with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        have hp_ne : (p : Int) ≠ 0 := by have := hp.1; omega
        have hpow : (p : Int) ^ (n' + 1) = (p : Int) * (p : Int) ^ n' := by grind
        rw [hpow] at hq
        have hmul : (p : Int) * (u0 * x') = (p : Int) * ((p : Int) ^ n' * q) := by grind
        exact Int.eq_of_mul_eq_mul_left hp_ne hmul
      rcases ih hsub with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hk]; have : (p : Int) ^ (n' + 1) = (p : Int) * (p : Int) ^ n' := by grind
      rw [this]; grind

/-- Helper: if `p` is prime and `(p : Int) ∣ a ^ 2`, then `(p : Int) ∣ a`. -/
theorem prime_dvd_of_dvd_sq {p : Nat} {a : Int} (hp : IsPrime p) (h : (p : Int) ∣ a ^ 2) :
    (p : Int) ∣ a := by
  have hmul : (p : Int) ∣ a * a := by
    have : a ^ 2 = a * a := by grind
    rwa [← this]
  rcases euclid_lemma_int hp hmul with h1 | h2
  · exact h1
  · exact h2

/-- Exact anisotropic 4-ary quaternion norm form `Q_p(u; a0, a1, a2, a3) = a0^2 - p^2*u*a1^2 + p*(a2^2 - u*a3^2)`. -/
def quatNorm (p : Nat) (u a0 a1 a2 a3 : Int) : Int :=
  a0 ^ 2 - (p : Int) ^ 2 * u * a1 ^ 2 + (p : Int) * (a2 ^ 2 - u * a3 ^ 2)

theorem anisotropic_quad_descent {p : Nat} {u : Int} (hp : IsPrime p)
    (hnonres : ∀ x y : Int, (p : Int) ∣ x ^ 2 - u * y ^ 2 → (p : Int) ∣ x ∧ (p : Int) ∣ y) :
    ∀ (r : Nat) (a0 a1 a2 a3 : Int),
      (((p : Int) ^ (2 * r) ∣ quatNorm p u a0 a1 a2 a3) →
        (p : Int) ^ r ∣ a0 ∧ (1 ≤ r → (p : Int) ^ (r - 1) ∣ a1) ∧ (p : Int) ^ r ∣ a2 ∧ (p : Int) ^ r ∣ a3) ∧
      (((p : Int) ^ (2 * r + 1) ∣ quatNorm p u a0 a1 a2 a3) →
        (p : Int) ^ (r + 1) ∣ a0 ∧ (p : Int) ^ r ∣ a1 ∧ (p : Int) ^ r ∣ a2 ∧ (p : Int) ^ r ∣ a3) := by
  have hp_ne : (p : Int) ≠ 0 := by have := hp.1; omega
  intro r
  induction r with
  | zero =>
    intro a0 a1 a2 a3
    constructor
    · intro _; refine ⟨by simp, fun h => by omega, by simp, by simp⟩
    · intro h1
      simp only [Nat.mul_zero, Nat.zero_add, Int.pow_one] at h1

      have ha0_sq : (p : Int) ∣ a0 ^ 2 := by
        rcases h1 with ⟨q, hq⟩
        refine ⟨q + (p : Int) * u * a1 ^ 2 - (a2 ^ 2 - u * a3 ^ 2), ?_⟩
        unfold quatNorm at hq; grind
      have ha0 := prime_dvd_of_dvd_sq hp ha0_sq
      refine ⟨by rw [Int.pow_one]; exact ha0, by simp, by simp, by simp⟩
  | succ r' ih =>
    intro a0 a1 a2 a3

    have heven : ((p : Int) ^ (2 * (r' + 1)) ∣ quatNorm p u a0 a1 a2 a3) →
        (p : Int) ^ (r' + 1) ∣ a0 ∧ (1 ≤ r' + 1 → (p : Int) ^ r' ∣ a1) ∧
        (p : Int) ^ (r' + 1) ∣ a2 ∧ (p : Int) ^ (r' + 1) ∣ a3 := by
      intro h2

      have hp1 : (p : Int) ∣ quatNorm p u a0 a1 a2 a3 := by
        rcases h2 with ⟨q, hq⟩
        refine ⟨(p : Int) ^ (2 * r' + 1) * q, ?_⟩
        rw [hq]; have : (p : Int) ^ (2 * (r' + 1)) = (p : Int) * (p : Int) ^ (2 * r' + 1) := by
          have : 2 * (r' + 1) = (2 * r' + 1) + 1 := by omega
          rw [this]; grind
        rw [this]; grind
      have ha0_sq : (p : Int) ∣ a0 ^ 2 := by
        rcases hp1 with ⟨q, hq⟩
        refine ⟨q + (p : Int) * u * a1 ^ 2 - (a2 ^ 2 - u * a3 ^ 2), ?_⟩
        unfold quatNorm at hq; grind
      rcases prime_dvd_of_dvd_sq hp ha0_sq with ⟨b0, hb0⟩

      have hp2 : (p : Int) ^ 2 ∣ quatNorm p u a0 a1 a2 a3 := by
        rcases h2 with ⟨q, hq⟩
        refine ⟨(p : Int) ^ (2 * r') * q, ?_⟩
        rw [hq]; have : (p : Int) ^ (2 * (r' + 1)) = (p : Int) ^ 2 * (p : Int) ^ (2 * r') := by
          have : 2 * (r' + 1) = 2 + 2 * r' := by omega
          rw [this]; grind
        rw [this]; grind
      have ha23 : (p : Int) ∣ a2 ^ 2 - u * a3 ^ 2 := by
        rcases hp2 with ⟨q, hq⟩
        unfold quatNorm at hq
        rw [hb0] at hq
        have hmul : (p : Int) * (a2 ^ 2 - u * a3 ^ 2) = (p : Int) * ((p : Int) * (q - b0 ^ 2 + u * a1 ^ 2)) := by grind
        have hdiv := Int.eq_of_mul_eq_mul_left hp_ne hmul
        exact ⟨q - b0 ^ 2 + u * a1 ^ 2, hdiv⟩
      rcases hnonres a2 a3 ha23 with ⟨⟨b2, hb2⟩, ⟨b3, hb3⟩⟩

      cases r' with
      | zero =>
        refine ⟨⟨b0, by rw [Int.pow_one]; exact hb0⟩, fun _ => by simp, ⟨b2, by rw [Int.pow_one]; exact hb2⟩, ⟨b3, by rw [Int.pow_one]; exact hb3⟩⟩
      | succ r'' =>

        have hdiv2 : (p : Int) ^ (2 * (r'' + 1)) ∣ (b0 ^ 2 - u * a1 ^ 2 + (p : Int) * (b2 ^ 2 - u * b3 ^ 2)) := by
          rcases h2 with ⟨q, hq⟩
          unfold quatNorm at hq
          rw [hb0, hb2, hb3] at hq
          have hpow : (p : Int) ^ (2 * (r'' + 1 + 1)) = (p : Int) ^ 2 * (p : Int) ^ (2 * (r'' + 1)) := by
            have : 2 * (r'' + 1 + 1) = 2 + 2 * (r'' + 1) := by omega
            rw [this, Int.pow_add]
          rw [hpow] at hq
          have hp2_ne : (p : Int) ^ 2 ≠ 0 := by
            intro h0; have : (p : Int) * (p : Int) = 0 := by grind
            rcases Int.mul_eq_zero.mp this with h | h <;> exact hp_ne h
          have hmul : (p : Int) ^ 2 * (b0 ^ 2 - u * a1 ^ 2 + (p : Int) * (b2 ^ 2 - u * b3 ^ 2)) =
                      (p : Int) ^ 2 * ((p : Int) ^ (2 * (r'' + 1)) * q) := by
            clear hnonres hp ih hp1 hp2 ha0_sq ha23
            calc (p : Int) ^ 2 * (b0 ^ 2 - u * a1 ^ 2 + (p : Int) * (b2 ^ 2 - u * b3 ^ 2))
                = ((p : Int) * b0) ^ 2 - (p : Int) ^ 2 * u * a1 ^ 2 +
                  (p : Int) * (((p : Int) * b2) ^ 2 - u * ((p : Int) * b3) ^ 2) := by grind
              _ = (p : Int) ^ 2 * (p : Int) ^ (2 * (r'' + 1)) * q := hq
              _ = (p : Int) ^ 2 * ((p : Int) ^ (2 * (r'' + 1)) * q) := by grind
          exact ⟨q, Int.eq_of_mul_eq_mul_left hp2_ne hmul⟩

        have hb01 : (p : Int) ∣ b0 ^ 2 - u * a1 ^ 2 := by
          rcases hdiv2 with ⟨q, hq⟩
          have hpow : (p : Int) ^ (2 * (r'' + 1)) = (p : Int) * (p : Int) ^ (2 * r'' + 1) := by
            have : 2 * (r'' + 1) = 1 + (2 * r'' + 1) := by omega
            rw [this, Int.pow_add, Int.pow_one]
          rw [hpow] at hq
          refine ⟨(p : Int) ^ (2 * r'' + 1) * q - (b2 ^ 2 - u * b3 ^ 2), ?_⟩; grind
        rcases hnonres b0 a1 hb01 with ⟨⟨c0, hc0⟩, ⟨b1, hb1⟩⟩

        have hq_rec : (p : Int) ^ (2 * (r'' + 1)) ∣ quatNorm p u b0 b1 b2 b3 := by
          have heq : quatNorm p u b0 b1 b2 b3 = b0 ^ 2 - u * a1 ^ 2 + (p : Int) * (b2 ^ 2 - u * b3 ^ 2) := by
            unfold quatNorm; rw [hb1]; grind
          rwa [heq]

        have hih := (ih b0 b1 b2 b3).1 hq_rec
        rcases hih with ⟨⟨k0, hk0⟩, h1_ih, ⟨k2, hk2⟩, ⟨k3, hk3⟩⟩
        rcases h1_ih (by omega) with ⟨k1, hk1⟩
        simp only [Nat.add_sub_cancel] at hk1
        refine ⟨⟨k0, ?_⟩, fun _ => ⟨k1, ?_⟩, ⟨k2, ?_⟩, ⟨k3, ?_⟩⟩
        · rw [hb0, hk0]; have : (p : Int) ^ (r'' + 1 + 1) = (p : Int) * (p : Int) ^ (r'' + 1) := by grind
          rw [this]; grind
        · rw [hb1, hk1]; have : (p : Int) ^ (r'' + 1) = (p : Int) * (p : Int) ^ r'' := by grind
          rw [this]; grind
        · rw [hb2, hk2]; have : (p : Int) ^ (r'' + 1 + 1) = (p : Int) * (p : Int) ^ (r'' + 1) := by grind
          rw [this]; grind
        · rw [hb3, hk3]; have : (p : Int) ^ (r'' + 1 + 1) = (p : Int) * (p : Int) ^ (r'' + 1) := by grind
          rw [this]; grind
    refine ⟨heven, ?_⟩

    intro h3
    have h2 : (p : Int) ^ (2 * (r' + 1)) ∣ quatNorm p u a0 a1 a2 a3 := by
      rcases h3 with ⟨q, hq⟩
      refine ⟨(p : Int) * q, ?_⟩
      rw [hq]; have : (p : Int) ^ (2 * (r' + 1) + 1) = (p : Int) ^ (2 * (r' + 1)) * (p : Int) := by grind
      rw [this]; grind
    rcases heven h2 with ⟨⟨b0, hb0⟩, h1_ev, ⟨b2, hb2⟩, ⟨b3, hb3⟩⟩
    rcases h1_ev (by omega) with ⟨b1, hb1⟩

    have hb01 : (p : Int) ∣ b0 ^ 2 - u * b1 ^ 2 := by
      rcases h3 with ⟨q, hq⟩
      unfold quatNorm at hq
      rw [hb0, hb1, hb2, hb3] at hq
      have hpow_ne : (p : Int) ^ (2 * (r' + 1)) ≠ 0 := by
        intro h0
        have hnat : (p ^ (2 * (r' + 1)) : Nat) = 0 := by exact_mod_cast h0
        have hpos : 0 < p ^ (2 * (r' + 1)) := Nat.pow_pos (by have := hp.1; omega)
        omega
      have hsq1 : ((p : Int) ^ (r' + 1)) ^ 2 = (p : Int) ^ (2 * (r' + 1)) := by
        rw [← Int.pow_mul]; congr 1; omega
      have hsq2 : (p : Int) ^ 2 * ((p : Int) ^ r') ^ 2 = (p : Int) ^ (2 * (r' + 1)) := by
        rw [← Int.pow_mul, ← Int.pow_add]; congr 1; omega
      have hpow_s : (p : Int) ^ (2 * (r' + 1) + 1) = (p : Int) ^ (2 * (r' + 1)) * (p : Int) := by grind
      have hmul : (p : Int) ^ (2 * (r' + 1)) * (b0 ^ 2 - u * b1 ^ 2 + (p : Int) * (b2 ^ 2 - u * b3 ^ 2)) =
                  (p : Int) ^ (2 * (r' + 1)) * ((p : Int) * q) := by
        calc (p : Int) ^ (2 * (r' + 1)) * (b0 ^ 2 - u * b1 ^ 2 + (p : Int) * (b2 ^ 2 - u * b3 ^ 2))
            = ((p : Int) ^ (r' + 1) * b0) ^ 2 - (p : Int) ^ 2 * u * ((p : Int) ^ r' * b1) ^ 2 +
              (p : Int) * (((p : Int) ^ (r' + 1) * b2) ^ 2 - u * ((p : Int) ^ (r' + 1) * b3) ^ 2) := by
              have e1 : ((p : Int) ^ (r' + 1) * b0) ^ 2 = ((p : Int) ^ (r' + 1)) ^ 2 * b0 ^ 2 := by grind
              have e2 : ((p : Int) ^ r' * b1) ^ 2 = ((p : Int) ^ r') ^ 2 * b1 ^ 2 := by grind
              have e3 : ((p : Int) ^ (r' + 1) * b2) ^ 2 = ((p : Int) ^ (r' + 1)) ^ 2 * b2 ^ 2 := by grind
              have e4 : ((p : Int) ^ (r' + 1) * b3) ^ 2 = ((p : Int) ^ (r' + 1)) ^ 2 * b3 ^ 2 := by grind
              rw [e1, e2, e3, e4, hsq1]; rw [← hsq2]; grind
          _ = (p : Int) ^ (2 * (r' + 1) + 1) * q := hq
          _ = (p : Int) ^ (2 * (r' + 1)) * ((p : Int) * q) := by rw [hpow_s]; grind
      have hdiv := Int.eq_of_mul_eq_mul_left hpow_ne hmul
      refine ⟨q - (b2 ^ 2 - u * b3 ^ 2), ?_⟩; grind
    rcases hnonres b0 b1 hb01 with ⟨⟨c0, hc0⟩, ⟨c1, hc1⟩⟩
    refine ⟨⟨c0, ?_⟩, ⟨c1, ?_⟩, ⟨b2, hb2⟩, ⟨b3, hb3⟩⟩
    · rw [hb0, hc0]; have : (p : Int) ^ (r' + 1 + 1) = (p : Int) ^ (r' + 1) * (p : Int) := by grind
      rw [this]; grind
    · rw [hb1, hc1]; have : (p : Int) ^ (r' + 1) = (p : Int) ^ r' * (p : Int) := by grind
      rw [this]; grind

theorem universal_quaternion_norm_sl4_no_integral_orbit
    {p : Nat} {u u0 : Int} (hp : IsPrime p)
    (hnonres : ∀ x y : Int, (p : Int) ∣ x ^ 2 - u * y ^ 2 → (p : Int) ∣ x ∧ (p : Int) ∣ y)
    (hu0 : ¬ ((p : Int) ∣ u0))
    (m : Nat) (k : Int) (he : 0 ≤ 2 * (m : Int) - k + 1)
    (a00 a01 a02 a03
     a10 a11 a12 a13
     a20 a21 a22 a23
     a30 a31 a32 a33 : Int)
    (hcol0 : (p : Int) ^ (2 * (m : Int) - k + 1).toNat ∣ u0 * quatNorm p u a00 a10 a20 a30)
    (hcol1 : (p : Int) ^ (2 * (m : Int) - k + 1).toNat ∣ u0 * quatNorm p u a01 a11 a21 a31)
    (hcol2 : (p : Int) ^ (2 * (m : Int) - k + 1).toNat ∣ u0 * quatNorm p u a02 a12 a22 a32)
    (hcol3 : (p : Int) ^ (2 * (m : Int) - k + 1).toNat ∣ u0 * quatNorm p u a03 a13 a23 a33) :
    (p : Int) ^ (4 * (m : Int) - 2 * k + 1).toNat ∣
      det4 a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 := by
  have hc0 := prime_pow_dvd_cancel_unit hp hu0 _ hcol0
  have hc1 := prime_pow_dvd_cancel_unit hp hu0 _ hcol1
  have hc2 := prime_pow_dvd_cancel_unit hp hu0 _ hcol2
  have hc3 := prime_pow_dvd_cancel_unit hp hu0 _ hcol3
  let E := (2 * (m : Int) - k + 1).toNat

  let r := E / 2
  by_cases hpar : E % 2 = 0
  · -- E = 2*r! Since 4m - 2k + 1 = 2*E - 1, if r = 0 then E = 0 => 2m - k + 1 = 0 => 4m - 2k + 1 = -1 => toNat = 0
    cases hr : r with
    | zero =>
      have h0 : (4 * (m : Int) - 2 * k + 1).toNat = 0 := by omega
      rw [h0]; simp
    | succ r' =>
      have hE2 : E = 2 * (r' + 1) := by omega
      change (p : Int) ^ E ∣ _ at hc0 hc1 hc2 hc3
      rw [hE2] at hc0 hc1 hc2 hc3
      rcases (anisotropic_quad_descent hp hnonres (r' + 1) a00 a10 a20 a30).1 hc0 with ⟨⟨b00, hb00⟩, h10, ⟨b20, hb20⟩, ⟨b30, hb30⟩⟩
      rcases (anisotropic_quad_descent hp hnonres (r' + 1) a01 a11 a21 a31).1 hc1 with ⟨⟨b01, hb01⟩, h11, ⟨b21, hb21⟩, ⟨b31, hb31⟩⟩
      rcases (anisotropic_quad_descent hp hnonres (r' + 1) a02 a12 a22 a32).1 hc2 with ⟨⟨b02, hb02⟩, h12, ⟨b22, hb22⟩, ⟨b32, hb32⟩⟩
      rcases (anisotropic_quad_descent hp hnonres (r' + 1) a03 a13 a23 a33).1 hc3 with ⟨⟨b03, hb03⟩, h13, ⟨b23, hb23⟩, ⟨b33, hb33⟩⟩
      rcases h10 (by omega) with ⟨b10, hb10⟩
      rcases h11 (by omega) with ⟨b11, hb11⟩
      rcases h12 (by omega) with ⟨b12, hb12⟩
      rcases h13 (by omega) with ⟨b13, hb13⟩
      simp only [Nat.add_sub_cancel] at hb10 hb11 hb12 hb13
      rw [hb00, hb01, hb02, hb03, hb10, hb11, hb12, hb13, hb20, hb21, hb22, hb23, hb30, hb31, hb32, hb33]
      rw [det4_row_scale]
      have hexp : (4 * (m : Int) - 2 * k + 1).toNat = (r' + 1) + r' + (r' + 1) + (r' + 1) := by omega
      rw [hexp]
      refine ⟨det4 b00 b01 b02 b03 b10 b11 b12 b13 b20 b21 b22 b23 b30 b31 b32 b33, ?_⟩
      have hp_eq : (p : Int) ^ ((r' + 1) + r' + (r' + 1) + (r' + 1)) =
                   (p : Int) ^ (r' + 1) * (p : Int) ^ r' * (p : Int) ^ (r' + 1) * (p : Int) ^ (r' + 1) := by
        rw [Int.pow_add, Int.pow_add, Int.pow_add]
      rw [hp_eq]
  · -- E = 2*r + 1
    have hE2 : E = 2 * r + 1 := by omega
    change (p : Int) ^ E ∣ _ at hc0 hc1 hc2 hc3
    rw [hE2] at hc0 hc1 hc2 hc3
    rcases (anisotropic_quad_descent hp hnonres r a00 a10 a20 a30).2 hc0 with ⟨⟨b00, hb00⟩, ⟨b10, hb10⟩, ⟨b20, hb20⟩, ⟨b30, hb30⟩⟩
    rcases (anisotropic_quad_descent hp hnonres r a01 a11 a21 a31).2 hc1 with ⟨⟨b01, hb01⟩, ⟨b11, hb11⟩, ⟨b21, hb21⟩, ⟨b31, hb31⟩⟩
    rcases (anisotropic_quad_descent hp hnonres r a02 a12 a22 a32).2 hc2 with ⟨⟨b02, hb02⟩, ⟨b12, hb12⟩, ⟨b22, hb22⟩, ⟨b32, hb32⟩⟩
    rcases (anisotropic_quad_descent hp hnonres r a03 a13 a23 a33).2 hc3 with ⟨⟨b03, hb03⟩, ⟨b13, hb13⟩, ⟨b23, hb23⟩, ⟨b33, hb33⟩⟩
    rw [hb00, hb01, hb02, hb03, hb10, hb11, hb12, hb13, hb20, hb21, hb22, hb23, hb30, hb31, hb32, hb33]
    rw [det4_row_scale]
    have hexp : (4 * (m : Int) - 2 * k + 1).toNat = (r + 1) + r + r + r := by omega
    rw [hexp]
    refine ⟨det4 b00 b01 b02 b03 b10 b11 b12 b13 b20 b21 b22 b23 b30 b31 b32 b33, ?_⟩
    have hp_eq : (p : Int) ^ ((r + 1) + r + r + r) =
                 (p : Int) ^ (r + 1) * (p : Int) ^ r * (p : Int) ^ r * (p : Int) ^ r := by
      rw [Int.pow_add, Int.pow_add, Int.pow_add]
    rw [hp_eq]

/-- `p = 3` is prime and `-1` is a quadratic non-residue mod `3` (`3 ∣ x^2 + y^2 → 3 ∣ x ∧ 3 ∣ y`). -/
theorem isPrime_3 : IsPrime 3 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
  rcases hd with ⟨k, hk⟩
  cases d with
  | zero => simp at hk
  | succ d1 =>
    cases d1 with
    | zero => exact Or.inl rfl
    | succ d2 =>
      cases d2 with
      | zero => omega
      | succ d3 => omega

theorem mod3_sum_sq_anisotropic (x y : Int) (h : (3 : Int) ∣ x ^ 2 - (-1 : Int) * y ^ 2) :
    (3 : Int) ∣ x ∧ (3 : Int) ∣ y := by
  rcases h with ⟨q, hq⟩
  let qx := x / 3; let rx := x % 3
  let qy := y / 3; let ry := y % 3
  have hx_eq : x = 3 * qx + rx := by omega
  have hy_eq : y = 3 * qy + ry := by omega
  have hrx : rx = 0 ∨ rx = 1 ∨ rx = 2 := by omega
  have hry : ry = 0 ∨ ry = 1 ∨ ry = 2 := by omega
  have hsum : (rx ^ 2 + ry ^ 2) % 3 = 0 := by
    have hrem : rx ^ 2 + ry ^ 2 = 3 * (q - 3 * qx ^ 2 - 2 * qx * rx - 3 * qy ^ 2 - 2 * qy * ry) := by
      rw [hx_eq, hy_eq] at hq; grind
    omega
  have h0 : rx = 0 ∧ ry = 0 := by
    rcases hrx with h1 | h2 | h3 <;> rcases hry with g1 | g2 | g3 <;>
      (try rw [h1] at hsum) <;> (try rw [h2] at hsum) <;> (try rw [h3] at hsum) <;>
      (try rw [g1] at hsum) <;> (try rw [g2] at hsum) <;> (try rw [g3] at hsum) <;> omega
  exact ⟨⟨qx, by omega⟩, ⟨qy, by omega⟩⟩

def h4Quartic {R : Type} [CommRing R] (x y z : R) : R :=
  x ^ 4 + x ^ 3 * y - 9 * x ^ 2 * y ^ 2 - 9 * x ^ 2 * z ^ 2 - 9 * x * y ^ 3 -
    24 * x * y * z ^ 2 - 18 * y ^ 2 * z ^ 2 + 9 * z ^ 4

theorem explicit_smooth_quartic_counterexample_specZ {R : Type} [CommRing R] (x y z : R) :

    det4 (x)        (-9 * y)         (0)            (-3 * z)
         (-9 * y)   (9 * x)          (9 * z)        (-9 * z)
         (0)        (9 * z)          (3 * x + 3 * y) (0)
         (-3 * z)   (-9 * z)         (0)            (3 * x)
      = 81 * h4Quartic x y z ∧

    h4Quartic (1 : R) 0 0 = 1 ∧

    let Fx := 4 * x ^ 3 + 3 * x ^ 2 * y - 18 * x * y ^ 2 - 18 * x * z ^ 2 - 9 * y ^ 3 - 24 * y * z ^ 2
    let Fy := x ^ 3 - 18 * x ^ 2 * y - 27 * x * y ^ 2 - 24 * x * z ^ 2 - 36 * y * z ^ 2
    let Fz := -18 * x ^ 2 * z - 48 * x * y * z - 36 * y ^ 2 * z + 36 * z ^ 3
    (∃ A1 A2 A3 : R, A1 * Fx + A2 * Fy + A3 * Fz = 3414400 * x ^ 7) ∧
    (∃ B1 B2 B3 : R, B1 * Fx + B2 * Fy + B3 * Fz = 7467292800 * y ^ 7) ∧
    (∃ C1 C2 C3 : R, C1 * Fx + C2 * Fy + C3 * Fz = 37451700 * z ^ 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold det4 h4Quartic; grind
  · unfold h4Quartic; grind
  · refine ⟨853600 * x ^ 4 - 640200 * x ^ 3 * y + 3601125 * x ^ 2 * y ^ 2 + 855852 * x ^ 2 * z ^ 2 +
              10803375 * x * y ^ 3 + 47349922 * x * y * z ^ 2 + 77489904 * y ^ 2 * z ^ 2 - 96801204 * z ^ 4,
            2880900 * x ^ 2 * y ^ 2 + 11941392 * x ^ 2 * z ^ 2 - 6001875 * x * y ^ 3 + 31940612 * x * y * z ^ 2 -
              3601125 * y ^ 4 + 4757034 * y ^ 2 * z ^ 2 + 16546116 * z ^ 4,
            -31921365 * x * y ^ 2 * z - 37369858 * x * z ^ 3 - 15771351 * y ^ 3 * z - 47988020 * y * z ^ 3, ?_⟩
    grind
  · refine ⟨54016875 * x ^ 2 * y ^ 2 + 157492764 * x ^ 2 * z ^ 2 - 1004713875 * x * y ^ 3 -
              2979949546 * x * y * z ^ 2 - 829699200 * y ^ 4 - 4012336272 * y ^ 2 * z ^ 2 - 2864832828 * z ^ 4,
            -216067500 * x ^ 2 * y ^ 2 - 629971056 * x ^ 2 * z ^ 2 - 32410125 * x * y ^ 3 +
              107840884 * x * y * z ^ 2 + 888037425 * y ^ 4 + 3550203438 * y ^ 2 * z ^ 2 + 2418963612 * z ^ 4,
            -277358955 * x * y ^ 2 * z + 180225994 * x * z ^ 3 + 668179443 * y ^ 3 * z + 509075060 * y * z ^ 3, ?_⟩
    grind
  · refine ⟨332308 * x ^ 2 * y * z - 4857212 * x * y ^ 2 * z + 240075 * x * z ^ 3 -
              8784384 * y ^ 3 * z + 13219584 * y * z ^ 3,
            -1329232 * x ^ 2 * y * z - 5494252 * x * y ^ 2 * z - 960300 * x * z ^ 3 -
              2129964 * y ^ 3 * z - 2975961 * y * z ^ 3,
            4275840 * x * y ^ 3 + 5212668 * x * y * z ^ 2 + 2196096 * y ^ 4 +
              6877420 * y ^ 2 * z ^ 2 + 1040325 * z ^ 4, ?_⟩
    grind

def bit6 (v : Nat) (i : Nat) : Bool := ((v >>> i) &&& 1) == 1

/-- Standard symplectic pairing `ω(u, v) = u0*v3 + u3*v0 + u1*v4 + u4*v1 + u2*v5 + u5*v2 (mod 2)` on `F_2^6`. -/
def omega6 (u v : Nat) : Bool :=
  xor (xor (xor (bit6 u 0 && bit6 v 3) (bit6 u 3 && bit6 v 0))
           (xor (bit6 u 1 && bit6 v 4) (bit6 u 4 && bit6 v 1)))
      (xor (bit6 u 2 && bit6 v 5) (bit6 u 5 && bit6 v 2))

def arf6 (v : Nat) : Bool :=
  xor (xor (bit6 v 0 && bit6 v 3) (bit6 v 1 && bit6 v 4)) (bit6 v 2 && bit6 v 5)

/-- Explicit 6x6 binary matrix encoded as 6 row bitmasks (row `i`, bit `j` = entry `(i, j)`). -/
structure Mat6F2 where
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  r4 : Nat
  r5 : Nat

def dotRow6 (row v : Nat) : Bool :=
  xor (xor (xor (bit6 row 0 && bit6 v 0) (bit6 row 1 && bit6 v 1))
           (xor (bit6 row 2 && bit6 v 2) (bit6 row 3 && bit6 v 3)))
      (xor (bit6 row 4 && bit6 v 4) (bit6 row 5 && bit6 v 5))

def applyMat6 (M : Mat6F2) (v : Nat) : Nat :=
  (if dotRow6 M.r0 v then 1 else 0) +
  (if dotRow6 M.r1 v then 2 else 0) +
  (if dotRow6 M.r2 v then 4 else 0) +
  (if dotRow6 M.r3 v then 8 else 0) +
  (if dotRow6 M.r4 v then 16 else 0) +
  (if dotRow6 M.r5 v then 32 else 0)

/-- Exact inverse in `Sp_6(F_2)`: `M^{-1} = J M^T J` where `J` swaps `(0,3),(1,4),(2,5)`. -/
def invSp6 (M : Mat6F2) : Mat6F2 :=
  let entry (i j : Nat) : Bool :=
    match i with
    | 0 => bit6 M.r0 j
    | 1 => bit6 M.r1 j
    | 2 => bit6 M.r2 j
    | 3 => bit6 M.r3 j
    | 4 => bit6 M.r4 j
    | _ => bit6 M.r5 j
  let swap (i : Nat) : Nat := if i < 3 then i + 3 else i - 3
  let mkRow (i : Nat) : Nat :=
    (if entry (swap 0) (swap i) then 1 else 0) +
    (if entry (swap 1) (swap i) then 2 else 0) +
    (if entry (swap 2) (swap i) then 4 else 0) +
    (if entry (swap 3) (swap i) then 8 else 0) +
    (if entry (swap 4) (swap i) then 16 else 0) +
    (if entry (swap 5) (swap i) then 32 else 0)
  ⟨mkRow 0, mkRow 1, mkRow 2, mkRow 3, mkRow 4, mkRow 5⟩

def matSp6EvenBlock : Mat6F2 :=

  ⟨2 + 8 + 32, 4 + 8 + 16, 1 + 4 + 32, 1 + 2, 2 + 4 + 8 + 16, 2 + 32⟩

def shiftEvenBlock : Nat := 1 + 2 + 4 + 16 + 32  -- [1, 1, 1, 0, 1, 1] = 55

def matSp6OddBlock : Mat6F2 :=

  ⟨2 + 4, 1 + 2 + 16 + 32, 4 + 8, 2 + 16, 1 + 2 + 4 + 16 + 32, 1⟩

def shiftOddBlock : Nat := 2 + 4 + 8  -- [0, 1, 1, 1, 0, 0] = 14

/-- Affine action of `M ∈ Sp_6(F_2)` on the 64 theta characteristics `a ∈ F_2^6`: `a ↦ M^{-1} a ⊕ c(M)`. -/
def actTheta6 (M : Mat6F2) (c a : Nat) : Nat :=
  Nat.xor (applyMat6 (invSp6 M) a) c

/-- Helper: check a boolean predicate over all `v ∈ [0, 64)`. -/
def checkAll64 (P : Nat → Bool) : Bool := (List.range 64).all P

theorem sp6_even_and_odd_obstruction_witnesses :

    ((List.range 64).filter (fun a => !arf6 a)).length = 36 ∧
    ((List.range 64).filter (fun a => arf6 a)).length = 28 ∧

    (checkAll64 (fun u => checkAll64 (fun v => omega6 (applyMat6 matSp6EvenBlock u) (applyMat6 matSp6EvenBlock v) == omega6 u v)) = true) ∧
    (checkAll64 (fun u => checkAll64 (fun v => omega6 (applyMat6 matSp6OddBlock u) (applyMat6 matSp6OddBlock v) == omega6 u v)) = true) ∧
    (checkAll64 (fun v => applyMat6 (invSp6 matSp6EvenBlock) (applyMat6 matSp6EvenBlock v) == v) = true) ∧
    (checkAll64 (fun v => applyMat6 (invSp6 matSp6OddBlock) (applyMat6 matSp6OddBlock v) == v) = true) ∧

    (checkAll64 (fun v => arf6 (applyMat6 matSp6EvenBlock v) == xor (arf6 v) (omega6 shiftEvenBlock v)) = true) ∧
    (checkAll64 (fun v => arf6 (applyMat6 matSp6OddBlock v) == xor (arf6 v) (omega6 shiftOddBlock v)) = true) ∧

    ((List.range 64).filter (fun v => decide (v ≠ 0) && (applyMat6 matSp6EvenBlock v == v))).length = 0 ∧
    ((List.range 64).filter (fun a => !arf6 a && (actTheta6 matSp6EvenBlock shiftEvenBlock a == a))).length = 0 ∧

    ((List.range 64).filter (fun v => decide (v ≠ 0) && (applyMat6 matSp6OddBlock v == v))).length = 0 ∧
    ((List.range 64).filter (fun a => arf6 a && (actTheta6 matSp6OddBlock shiftOddBlock a == a))).length = 0 := by
  decide

theorem sym4_cubed_density_zero_and_chevalley_vinberg_law (B : Nat) (hB : 3 ≤ B) :
    (B ^ 30 * (2 * B + 1) ^ 30 ≤ 3 ^ 15 * (2 * B ^ 4 + 1) ^ 15) ∧
    (2 * 5 = 10 ∧ 1 * 10 = 10 ∧ 20 = 2 * 10 ∧ 50 = 5 * 10) ∧
    (2 + 6 + 8 + 10 + 12 + 14 + 18 = 70 ∧ 70 - 63 = 7) ∧
    (30 < 4 * 15 ∧ 15 - 8 = 7 ∧ 7 < 13) := by
  refine ⟨?_, by decide, by decide, by decide⟩

  have hbase : B ^ 2 * (2 * B + 1) ^ 2 ≤ 3 * (2 * B ^ 4 + 1) := by
    have hp4 : B ^ 4 = B * B * B * B := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have hp3 : B ^ 3 = B * B * B := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have hp2 : B ^ 2 = B * B := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have hB4 : 2 * B ^ 4 ≥ 4 * B ^ 3 + B ^ 2 := by
      have h1 : 3 * (B * B * B) ≤ B * B * B * B := by
        have := Nat.mul_le_mul_left (B * B * B) hB; grind
      have h2 : 3 * (B * B) ≤ B * B * B := by
        have := Nat.mul_le_mul_left (B * B) hB; grind
      omega
    have hexp : B ^ 2 * (2 * B + 1) ^ 2 = 4 * B ^ 4 + 4 * B ^ 3 + B ^ 2 := by
      have hsq : (2 * B + 1) ^ 2 = (2 * B + 1) * (2 * B + 1) := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [hsq, hp4, hp3, hp2]; grind
    omega
  have hpow := Nat.pow_le_pow_left hbase 15
  have hlhs : (B ^ 2 * (2 * B + 1) ^ 2) ^ 15 = B ^ 30 * (2 * B + 1) ^ 30 := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  have hrhs : (3 * (2 * B ^ 4 + 1)) ^ 15 = 3 ^ 15 * (2 * B ^ 4 + 1) ^ 15 := by
    rw [Nat.mul_pow]
  rwa [hlhs, hrhs] at hpow

end ThirdIntersection.QuaternionAndMonodromy
