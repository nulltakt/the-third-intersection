import ThirdIntersection.CharacterAverages

namespace ThirdIntersection.SegreVeroneseDual

open ThirdIntersection.LargePrimeGeometricSieve
open ThirdIntersection.CharacterAverages

def bilin4Z (M : Fin 4 → Fin 4 → Int) (u v : Fin 4 → Int) : Int :=
  u 0 * (M 0 0 * v 0 + M 0 1 * v 1 + M 0 2 * v 2 + M 0 3 * v 3) +
  u 1 * (M 1 0 * v 0 + M 1 1 * v 1 + M 1 2 * v 2 + M 1 3 * v 3) +
  u 2 * (M 2 0 * v 0 + M 2 1 * v 1 + M 2 2 * v 2 + M 2 3 * v 3) +
  u 3 * (M 3 0 * v 0 + M 3 1 * v 1 + M 3 2 * v 2 + M 3 3 * v 3)

def netMatZ (M1 M2 M3 : Fin 4 → Fin 4 → Int) (P : Int × Int × Int) : Fin 4 → Fin 4 → Int :=
  fun i j => P.1 * M1 i j + P.2.1 * M2 i j + P.2.2 * M3 i j

def basis4Z (r : Fin 4) : Fin 4 → Int := fun i => if i = r then 1 else 0

def IsSym4Z (M : Fin 4 → Fin 4 → Int) : Prop := ∀ i j : Fin 4, M i j = M j i

def matVec4Z (M : Fin 4 → Fin 4 → Int) (v : Fin 4 → Int) (r : Fin 4) : Int :=
  M r 0 * v 0 + M r 1 * v 1 + M r 2 * v 2 + M r 3 * v 3

private theorem bilin4Z_basis4Z (M : Fin 4 → Fin 4 → Int) (v : Fin 4 → Int) (r : Fin 4) :
    bilin4Z M (basis4Z r) v = matVec4Z M v r := by
  match r with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [bilin4Z, basis4Z, matVec4Z]

theorem segre_veronese_lift_taylor_identity
    (M1 M2 M3 : Fin 4 → Fin 4 → Int)
    (hs1 : IsSym4Z M1) (hs2 : IsSym4Z M2) (hs3 : IsSym4Z M3)
    (P0 P1 : Int × Int × Int) (v0 v1 : Fin 4 → Int) (p : Int) :
    let P : Int × Int × Int := (P0.1 + p * P1.1, P0.2.1 + p * P1.2.1, P0.2.2 + p * P1.2.2)
    let v : Fin 4 → Int := fun i => v0 i + p * v1 i
    quad4Z (netMatZ M1 M2 M3 P) v =
      quad4Z (netMatZ M1 M2 M3 P0) v0 +
      p * (quad4Z (netMatZ M1 M2 M3 P1) v0 + 2 * bilin4Z (netMatZ M1 M2 M3 P0) v1 v0) +
      p ^ 2 * (2 * bilin4Z (netMatZ M1 M2 M3 P1) v1 v0 +
               quad4Z (netMatZ M1 M2 M3 P0) v1 +
               p * quad4Z (netMatZ M1 M2 M3 P1) v1) := by
  have h10 : M1 1 0 = M1 0 1 := hs1 1 0
  have h20 : M1 2 0 = M1 0 2 := hs1 2 0
  have h30 : M1 3 0 = M1 0 3 := hs1 3 0
  have h21 : M1 2 1 = M1 1 2 := hs1 2 1
  have h31 : M1 3 1 = M1 1 3 := hs1 3 1
  have h32 : M1 3 2 = M1 2 3 := hs1 3 2
  have g10 : M2 1 0 = M2 0 1 := hs2 1 0
  have g20 : M2 2 0 = M2 0 2 := hs2 2 0
  have g30 : M2 3 0 = M2 0 3 := hs2 3 0
  have g21 : M2 2 1 = M2 1 2 := hs2 2 1
  have g31 : M2 3 1 = M2 1 3 := hs2 3 1
  have g32 : M2 3 2 = M2 2 3 := hs2 3 2
  have k10 : M3 1 0 = M3 0 1 := hs3 1 0
  have k20 : M3 2 0 = M3 0 2 := hs3 2 0
  have k30 : M3 3 0 = M3 0 3 := hs3 3 0
  have k21 : M3 2 1 = M3 1 2 := hs3 2 1
  have k31 : M3 3 1 = M3 1 3 := hs3 3 1
  have k32 : M3 3 2 = M3 2 3 := hs3 3 2
  dsimp only [quad4Z, bilin4Z, netMatZ]
  rw [h10, h20, h30, h21, h31, h32, g10, g20, g30, g21, g31, g32, k10, k20, k30, k21, k31, k32]
  grind

private theorem int_dvd_of_mul2_dvd_odd_prime (p : Nat) (hp : IsPrime p) (hp_odd : p ≠ 2) (a : Int)
    (h : (p : Int) ∣ 2 * a) : (p : Int) ∣ a := by
  have hp2 : 2 < p := by have := hp.1; omega
  have hcop : Nat.Coprime p 2 := by
    have hd := hp.2 (Nat.gcd p 2) (Nat.gcd_dvd_left p 2)
    rcases hd with h1 | hpeq
    · exact h1
    · exfalso
      have h2 := Nat.gcd_dvd_right p 2
      rw [hpeq] at h2
      have := Nat.le_of_dvd (by decide) h2; omega
  have hnat : p ∣ 2 * a.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h
    rwa [Int.natAbs_natCast, Int.natAbs_mul] at this
  have hpa : p ∣ a.natAbs := hcop.dvd_of_dvd_mul_left hnat
  exact Int.ofNat_dvd_left.mpr hpa

theorem segre_veronese_modp2_exact_duality_iff_specZ
    (p : Nat) (hp : IsPrime p) (hp_odd : p ≠ 2)
    (M1 M2 M3 : Fin 4 → Fin 4 → Int)
    (hs1 : IsSym4Z M1) (hs2 : IsSym4Z M2) (hs3 : IsSym4Z M3)
    (P0 : Int × Int × Int) (v0 : Fin 4 → Int) :
    ((p : Int) ^ 2 ∣ quad4Z (netMatZ M1 M2 M3 P0) v0 ∧
     (p : Int) ∣ quad4Z M1 v0 ∧ (p : Int) ∣ quad4Z M2 v0 ∧ (p : Int) ∣ quad4Z M3 v0 ∧
     (∀ r : Fin 4, (p : Int) ∣ matVec4Z (netMatZ M1 M2 M3 P0) v0 r))
    ↔
    (∀ (P1 : Int × Int × Int) (v1 : Fin 4 → Int),
      (p : Int) ^ 2 ∣
        quad4Z (netMatZ M1 M2 M3 (P0.1 + (p : Int) * P1.1, P0.2.1 + (p : Int) * P1.2.1, P0.2.2 + (p : Int) * P1.2.2))
               (fun i => v0 i + (p : Int) * v1 i)) := by
  have hp_pos : (p : Int) ≠ 0 := by have := hp.1; omega
  constructor
  · rintro ⟨hq0, hj1, hj2, hj3, hmv⟩ P1 v1
    rw [segre_veronese_lift_taylor_identity M1 M2 M3 hs1 hs2 hs3 P0 P1 v0 v1 (p : Int)]
    have hqP1 : (p : Int) ∣ quad4Z (netMatZ M1 M2 M3 P1) v0 := by
      have hlin : quad4Z (netMatZ M1 M2 M3 P1) v0 =
                  P1.1 * quad4Z M1 v0 + P1.2.1 * quad4Z M2 v0 + P1.2.2 * quad4Z M3 v0 := by
        dsimp only [quad4Z, netMatZ]; grind
      rw [hlin]
      rcases hj1 with ⟨k1, hk1⟩; rcases hj2 with ⟨k2, hk2⟩; rcases hj3 with ⟨k3, hk3⟩
      exact ⟨P1.1 * k1 + P1.2.1 * k2 + P1.2.2 * k3, by rw [hk1, hk2, hk3]; grind⟩
    have hbil : (p : Int) ∣ bilin4Z (netMatZ M1 M2 M3 P0) v1 v0 := by
      have hsum : bilin4Z (netMatZ M1 M2 M3 P0) v1 v0 =
          v1 0 * matVec4Z (netMatZ M1 M2 M3 P0) v0 0 +
          v1 1 * matVec4Z (netMatZ M1 M2 M3 P0) v0 1 +
          v1 2 * matVec4Z (netMatZ M1 M2 M3 P0) v0 2 +
          v1 3 * matVec4Z (netMatZ M1 M2 M3 P0) v0 3 := by
        rfl
      rw [hsum]
      rcases hmv 0 with ⟨c0, hc0⟩; rcases hmv 1 with ⟨c1, hc1⟩
      rcases hmv 2 with ⟨c2, hc2⟩; rcases hmv 3 with ⟨c3, hc3⟩
      exact ⟨v1 0 * c0 + v1 1 * c1 + v1 2 * c2 + v1 3 * c3, by rw [hc0, hc1, hc2, hc3]; grind⟩
    rcases hq0 with ⟨a0, ha0⟩
    rcases hqP1 with ⟨a1, ha1⟩
    rcases hbil with ⟨a2, ha2⟩
    refine ⟨a0 + a1 + 2 * a2 + (2 * bilin4Z (netMatZ M1 M2 M3 P1) v1 v0 +
            quad4Z (netMatZ M1 M2 M3 P0) v1 + (p : Int) * quad4Z (netMatZ M1 M2 M3 P1) v1), ?_⟩
    rw [ha0, ha1, ha2]; grind
  · intro hall
    have hq0 : (p : Int) ^ 2 ∣ quad4Z (netMatZ M1 M2 M3 P0) v0 := by
      have h := hall (0, 0, 0) (fun _ => 0)
      have heq : quad4Z (netMatZ M1 M2 M3 (P0.1 + (p : Int) * 0, P0.2.1 + (p : Int) * 0, P0.2.2 + (p : Int) * 0))
                        (fun i => v0 i + (p : Int) * 0) =
                 quad4Z (netMatZ M1 M2 M3 P0) v0 := by
        dsimp only [quad4Z, netMatZ]; grind
      rwa [heq] at h
    have hextract : ∀ (P1 : Int × Int × Int) (v1 : Fin 4 → Int),
        (p : Int) ∣ quad4Z (netMatZ M1 M2 M3 P1) v0 + 2 * bilin4Z (netMatZ M1 M2 M3 P0) v1 v0 := by
      intro P1 v1
      have h := hall P1 v1
      rw [segre_veronese_lift_taylor_identity M1 M2 M3 hs1 hs2 hs3 P0 P1 v0 v1 (p : Int)] at h
      rcases hq0 with ⟨a0, ha0⟩
      rcases h with ⟨k, hk⟩
      refine ⟨k - a0 - (2 * bilin4Z (netMatZ M1 M2 M3 P1) v1 v0 +
               quad4Z (netMatZ M1 M2 M3 P0) v1 + (p : Int) * quad4Z (netMatZ M1 M2 M3 P1) v1), ?_⟩
      have hmul : (p : Int) * (quad4Z (netMatZ M1 M2 M3 P1) v0 + 2 * bilin4Z (netMatZ M1 M2 M3 P0) v1 v0) =
                  (p : Int) * ((p : Int) * (k - a0 - (2 * bilin4Z (netMatZ M1 M2 M3 P1) v1 v0 +
                  quad4Z (netMatZ M1 M2 M3 P0) v1 + (p : Int) * quad4Z (netMatZ M1 M2 M3 P1) v1))) := by
        grind
      have hsub : (p : Int) * ((quad4Z (netMatZ M1 M2 M3 P1) v0 + 2 * bilin4Z (netMatZ M1 M2 M3 P0) v1 v0) -
                  (p : Int) * (k - a0 - (2 * bilin4Z (netMatZ M1 M2 M3 P1) v1 v0 +
                  quad4Z (netMatZ M1 M2 M3 P0) v1 + (p : Int) * quad4Z (netMatZ M1 M2 M3 P1) v1))) = 0 := by
        grind
      rcases Int.mul_eq_zero.mp hsub with h0 | h0
      · exact absurd h0 hp_pos
      · omega
    have hj1 : (p : Int) ∣ quad4Z M1 v0 := by
      have h := hextract (1, 0, 0) (fun _ => 0)
      have heq : quad4Z (netMatZ M1 M2 M3 (1, 0, 0)) v0 + 2 * bilin4Z (netMatZ M1 M2 M3 P0) (fun _ => 0) v0 =
                 quad4Z M1 v0 := by dsimp only [quad4Z, bilin4Z, netMatZ]; grind
      rwa [heq] at h
    have hj2 : (p : Int) ∣ quad4Z M2 v0 := by
      have h := hextract (0, 1, 0) (fun _ => 0)
      have heq : quad4Z (netMatZ M1 M2 M3 (0, 1, 0)) v0 + 2 * bilin4Z (netMatZ M1 M2 M3 P0) (fun _ => 0) v0 =
                 quad4Z M2 v0 := by dsimp only [quad4Z, bilin4Z, netMatZ]; grind
      rwa [heq] at h
    have hj3 : (p : Int) ∣ quad4Z M3 v0 := by
      have h := hextract (0, 0, 1) (fun _ => 0)
      have heq : quad4Z (netMatZ M1 M2 M3 (0, 0, 1)) v0 + 2 * bilin4Z (netMatZ M1 M2 M3 P0) (fun _ => 0) v0 =
                 quad4Z M3 v0 := by dsimp only [quad4Z, bilin4Z, netMatZ]; grind
      rwa [heq] at h
    have hmv : ∀ r : Fin 4, (p : Int) ∣ matVec4Z (netMatZ M1 M2 M3 P0) v0 r := by
      intro r
      have h := hextract (0, 0, 0) (basis4Z r)
      have hq00 : quad4Z (netMatZ M1 M2 M3 (0, 0, 0)) v0 = 0 := by dsimp only [quad4Z, netMatZ]; grind
      rw [hq00, Int.zero_add, bilin4Z_basis4Z] at h
      exact int_dvd_of_mul2_dvd_odd_prime p hp hp_odd _ h
    exact ⟨hq0, hj1, hj2, hj3, hmv⟩

theorem modp2_unique_in_box (p H : Nat) (hp : IsPrime p) (hH : 2 * H < p ^ 2)
    (a x y : Int) (ha : ¬ ((p : Int) ∣ a))
    (hx : x.natAbs ≤ H) (hy : y.natAbs ≤ H)
    (hcong : (p : Int) ^ 2 ∣ a * x - a * y) :
    x = y := by
  have hcop : Nat.Coprime p a.natAbs := by
    rcases hp.2 (Nat.gcd p a.natAbs) (Nat.gcd_dvd_left p a.natAbs) with h1 | hpeq
    · exact h1
    · exfalso; apply ha
      have hd := Nat.gcd_dvd_right p a.natAbs
      rw [hpeq] at hd
      exact Int.ofNat_dvd_left.mpr hd
  have hcop2 : Nat.Coprime (p ^ 2) a.natAbs := hcop.pow_left 2
  have hdvd_nat : p ^ 2 ∣ a.natAbs * (x - y).natAbs := by
    have h1 : (p : Int) ^ 2 ∣ a * (x - y) := by
      have e : a * (x - y) = a * x - a * y := by grind
      rwa [e]
    have h2 := Int.natAbs_dvd_natAbs.mpr h1
    rwa [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul] at h2
  have hp2_xy : p ^ 2 ∣ (x - y).natAbs := hcop2.dvd_of_dvd_mul_left hdvd_nat
  have hdiff : (x - y).natAbs ≤ 2 * H := by
    have := Int.natAbs_sub_le x y; omega
  rcases hp2_xy with ⟨k, hk⟩
  cases k with
  | zero => omega
  | succ k' =>
    have : p ^ 2 ≤ p ^ 2 * (k' + 1) := Nat.le_mul_of_pos_right (p ^ 2) (Nat.succ_pos k')
    omega

def svEntry (P : Fin 3 → Int) (v : Fin 4 → Int) (k : Fin 3) (i j : Fin 4) : Int :=
  P k * v i * v j * (if i = j then 1 else 2)

theorem segre_veronese_24_determinacy_identities (P : Fin 3 → Int) (v : Fin 4 → Int)
    (k : Fin 3) (i j : Fin 4) :
    (i ≠ 0 → 4 * svEntry P v 0 0 0 * svEntry P v 0 i i = svEntry P v 0 0 i ^ 2) ∧
    (i ≠ 0 → j ≠ 0 → i ≠ j → 2 * svEntry P v 0 0 0 * svEntry P v 0 i j = svEntry P v 0 0 i * svEntry P v 0 0 j) ∧
    svEntry P v 0 0 0 * svEntry P v k i j = svEntry P v k 0 0 * svEntry P v 0 i j := by
  refine ⟨?_, ?_, ?_⟩
  · intro hi; unfold svEntry; simp [Ne.symm hi]; grind
  · intro hi hj hij; unfold svEntry; simp [hij, Ne.symm hi, Ne.symm hj]; grind
  · unfold svEntry; by_cases hij : i = j <;> simp [hij] <;> grind

theorem segre_veronese_unique_lift_24_coords_modp2
    (p L : Nat) (hp : IsPrime p) (hp_odd : p ≠ 2) (hL : 3 ≤ L)
    (U U' : Fin 3 → Fin 4 → Fin 4 → Int)
    (P P' : Fin 3 → Int) (v v' : Fin 4 → Int)
    (hbox : ∀ k i j, (U k i j).natAbs ≤ p ^ 2 / L ∧ (U' k i j).natAbs ≤ p ^ 2 / L)
    (hsv : ∀ k i j, (p : Int) ^ 2 ∣ U k i j - svEntry P v k i j)
    (hsv' : ∀ k i j, (p : Int) ^ 2 ∣ U' k i j - svEntry P' v' k i j)
    (hu0 : ¬ ((p : Int) ∣ U 0 0 0))
    (hpiv_k : ∀ k : Fin 3, U k 0 0 = U' k 0 0)
    (hpiv_i : ∀ i : Fin 4, U 0 0 i = U' 0 0 i) :
    2 * (p ^ 2 / L) < p ^ 2 ∧
    ∀ k i j, U k i j = U' k i j := by
  have hp2_pos : 0 < p ^ 2 := Nat.pow_pos (by have := hp.1; omega)
  have h2H : 2 * (p ^ 2 / L) < p ^ 2 := by
    have hdiv : L * (p ^ 2 / L) ≤ p ^ 2 := Nat.mul_div_le (p ^ 2) L
    have h3 : 3 * (p ^ 2 / L) ≤ L * (p ^ 2 / L) := Nat.mul_le_mul_right _ hL
    have : 3 * (p ^ 2 / L) ≤ p ^ 2 := Nat.le_trans h3 hdiv
    by_cases h0 : p ^ 2 / L = 0 <;> omega
  have h2u0 : ¬ ((p : Int) ∣ 2 * U 0 0 0) := fun h => hu0 (int_dvd_of_mul2_dvd_odd_prime p hp hp_odd _ h)
  have h4u0 : ¬ ((p : Int) ∣ 4 * U 0 0 0) := fun h => h2u0 (int_dvd_of_mul2_dvd_odd_prime p hp hp_odd _ (by
    have e : 4 * U 0 0 0 = 2 * (2 * U 0 0 0) := by grind
    rwa [← e]))
  have hmul_cong : ∀ {a b c d : Int},
      (p : Int) ^ 2 ∣ a - b → (p : Int) ^ 2 ∣ c - d → (p : Int) ^ 2 ∣ a * c - b * d := by
    rintro a b c d ⟨k1, hk1⟩ ⟨k2, hk2⟩
    refine ⟨k1 * c + b * k2, ?_⟩; grind
  have hsym_sv : ∀ (Q : Fin 3 → Int) (w : Fin 4 → Int) (k : Fin 3) (i j : Fin 4),
      svEntry Q w k i j = svEntry Q w k j i := by
    intro Q w k i j; unfold svEntry
    by_cases h : i = j
    · subst h; rfl
    · have h' : j ≠ i := Ne.symm h; simp [h, h']; grind
  have hslice0 : ∀ i j : Fin 4, U 0 i j = U' 0 i j := by
    intro i j
    by_cases hi : i = 0
    · subst hi; exact hpiv_i j
    · by_cases hj : j = 0
      · subst hj
        have h1 : (p : Int) ^ 2 ∣ U 0 i 0 - U 0 0 i := by
          rcases hsv 0 i 0 with ⟨k1, hk1⟩; rcases hsv 0 0 i with ⟨k2, hk2⟩
          rw [hsym_sv P v 0 i 0] at hk1
          exact ⟨k1 - k2, by grind⟩
        have h2 : (p : Int) ^ 2 ∣ U' 0 i 0 - U' 0 0 i := by
          rcases hsv' 0 i 0 with ⟨k1, hk1⟩; rcases hsv' 0 0 i with ⟨k2, hk2⟩
          rw [hsym_sv P' v' 0 i 0] at hk1
          exact ⟨k1 - k2, by grind⟩
        have hdiff : (p : Int) ^ 2 ∣ 1 * U 0 i 0 - 1 * U' 0 i 0 := by
          rcases h1 with ⟨k1, hk1⟩; rcases h2 with ⟨k2, hk2⟩
          have hpiv := hpiv_i i
          exact ⟨k1 - k2, by grind⟩
        exact modp2_unique_in_box p (p ^ 2 / L) hp h2H 1 (U 0 i 0) (U' 0 i 0)
          (by intro ⟨k, hk⟩; have := hp.1; have := Int.natAbs_dvd_natAbs.mpr ⟨k, hk⟩
              rw [Int.natAbs_natCast] at this; have := Nat.le_of_dvd (by decide) this; omega)
          (hbox 0 i 0).1 (hbox 0 i 0).2 hdiff
      · by_cases hij : i = j
        · subst hij
          have hL := hmul_cong (hsv 0 0 0) (hsv 0 i i)
          have hR := hmul_cong (hsv' 0 0 0) (hsv' 0 i i)
          have hSq := hmul_cong (hsv 0 0 i) (hsv 0 0 i)
          have hSq' := hmul_cong (hsv' 0 0 i) (hsv' 0 0 i)
          have id1 := (segre_veronese_24_determinacy_identities P v 0 i i).1 hi
          have id2 := (segre_veronese_24_determinacy_identities P' v' 0 i i).1 hi
          have hcong : (p : Int) ^ 2 ∣ (4 * U 0 0 0) * U 0 i i - (4 * U 0 0 0) * U' 0 i i := by
            rcases hL with ⟨k1, hk1⟩; rcases hR with ⟨k2, hk2⟩
            rcases hSq with ⟨k3, hk3⟩; rcases hSq' with ⟨k4, hk4⟩
            have hp0 := hpiv_k 0; have hpi := hpiv_i i
            exact ⟨4 * k1 - 4 * k2 - k3 + k4, by grind⟩
          exact modp2_unique_in_box p (p ^ 2 / L) hp h2H (4 * U 0 0 0) (U 0 i i) (U' 0 i i)
            h4u0 (hbox 0 i i).1 (hbox 0 i i).2 hcong
        · -- Off-diagonal `i ≠ 0, j ≠ 0, i ≠ j`: `2 * U(0,0,0) * U(0,i,j) ≡ U(0,0,i) * U(0,0,j)`
          have hL := hmul_cong (hsv 0 0 0) (hsv 0 i j)
          have hR := hmul_cong (hsv' 0 0 0) (hsv' 0 i j)
          have hP := hmul_cong (hsv 0 0 i) (hsv 0 0 j)
          have hP' := hmul_cong (hsv' 0 0 i) (hsv' 0 0 j)
          have id1 := (segre_veronese_24_determinacy_identities P v 0 i j).2.1 hi hj hij
          have id2 := (segre_veronese_24_determinacy_identities P' v' 0 i j).2.1 hi hj hij
          have hcong : (p : Int) ^ 2 ∣ (2 * U 0 0 0) * U 0 i j - (2 * U 0 0 0) * U' 0 i j := by
            rcases hL with ⟨k1, hk1⟩; rcases hR with ⟨k2, hk2⟩
            rcases hP with ⟨k3, hk3⟩; rcases hP' with ⟨k4, hk4⟩
            have hp0 := hpiv_k 0; have hpi := hpiv_i i; have hpj := hpiv_i j
            exact ⟨2 * k1 - 2 * k2 - k3 + k4, by grind⟩
          exact modp2_unique_in_box p (p ^ 2 / L) hp h2H (2 * U 0 0 0) (U 0 i j) (U' 0 i j)
            h2u0 (hbox 0 i j).1 (hbox 0 i j).2 hcong
  refine ⟨h2H, ?_⟩
  intro k i j
  have hL := hmul_cong (hsv 0 0 0) (hsv k i j)
  have hR := hmul_cong (hsv' 0 0 0) (hsv' k i j)
  have hP := hmul_cong (hsv k 0 0) (hsv 0 i j)
  have hP' := hmul_cong (hsv' k 0 0) (hsv' 0 i j)
  have id1 := (segre_veronese_24_determinacy_identities P v k i j).2.2
  have id2 := (segre_veronese_24_determinacy_identities P' v' k i j).2.2
  have hcong : (p : Int) ^ 2 ∣ U 0 0 0 * U k i j - U 0 0 0 * U' k i j := by
    rcases hL with ⟨k1, hk1⟩; rcases hR with ⟨k2, hk2⟩
    rcases hP with ⟨k3, hk3⟩; rcases hP' with ⟨k4, hk4⟩
    have hp0 := hpiv_k 0; have hpk := hpiv_k k; have h0ij := hslice0 i j
    exact ⟨k1 - k2 - k3 + k4, by grind⟩
  exact modp2_unique_in_box p (p ^ 2 / L) hp h2H (U 0 0 0) (U k i j) (U' k i j)
    hu0 (hbox k i j).1 (hbox k i j).2 hcong

theorem segre_veronese_modular_hyperbola_and_p_gt_L_exponents
    (p H : Nat) (hp : 1 ≤ p)
    (a b c d : Int)
    (ha : a.natAbs ≤ H) (hb : b.natAbs ≤ H) (hc : c.natAbs ≤ H) (hd : d.natAbs ≤ H)
    (hcong : (p : Int) ^ 2 ∣ a * d - b * c) :
    (∃ k : Int, k.natAbs ≤ 2 * H ^ 2 / p ^ 2 ∧ a ∣ b * c + k * (p : Int) ^ 2) ∧
    (∀ L P : Nat, 1 ≤ L →
      (P ^ 4 ≤ L ^ 5 → L ^ 25 * P ^ 4 ≤ L ^ 30) ∧
      (P ^ 6 ≤ L ^ 7 → L ^ 23 * P ^ 6 ≤ L ^ 30) ∧
      (P ^ 5 ≤ L ^ 11 → L ^ 19 * P ^ 5 ≤ L ^ 30)) := by
  constructor
  · rcases hcong with ⟨k, hk⟩
    refine ⟨k, ?_, ⟨d, by grind⟩⟩
    have hp2_pos : 0 < p ^ 2 := Nat.pow_pos hp
    have hmul_le : p ^ 2 * k.natAbs ≤ 2 * H ^ 2 := by
      have h1 : (a * d - b * c).natAbs ≤ (a * d).natAbs + (b * c).natAbs := Int.natAbs_sub_le _ _
      have h2 : (a * d).natAbs ≤ H ^ 2 := by
        rw [Int.natAbs_mul]; have := Nat.mul_le_mul ha hd
        have e : H * H = H ^ 2 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        rwa [e] at this
      have h3 : (b * c).natAbs ≤ H ^ 2 := by
        rw [Int.natAbs_mul]; have := Nat.mul_le_mul hb hc
        have e : H * H = H ^ 2 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        rwa [e] at this
      have h4 : (a * d - b * c).natAbs = p ^ 2 * k.natAbs := by
        rw [hk, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      omega
    exact (Nat.le_div_iff_mul_le hp2_pos).mpr (by rw [Nat.mul_comm]; exact hmul_le)
  · intro L P _hL
    refine ⟨?_, ?_, ?_⟩
    · intro hP
      have := Nat.mul_le_mul_left (L ^ 25) hP
      have e : L ^ 25 * L ^ 5 = L ^ 30 := by rw [← Nat.pow_add]
      rwa [e] at this
    · intro hP
      have := Nat.mul_le_mul_left (L ^ 23) hP
      have e : L ^ 23 * L ^ 7 = L ^ 30 := by rw [← Nat.pow_add]
      rwa [e] at this
    · intro hP
      have := Nat.mul_le_mul_left (L ^ 19) hP
      have e : L ^ 19 * L ^ 11 = L ^ 30 := by rw [← Nat.pow_add]
      rwa [e] at this

end ThirdIntersection.SegreVeroneseDual
