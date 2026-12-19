import ThirdIntersection.CharacterAverages

namespace ThirdIntersection.HyperbolaAndFejer

open Lean.Grind
open ThirdIntersection.LargePrimeGeometricSieve
open ThirdIntersection.CharacterAverages

def sum1To (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => sum1To k f + f (k + 1)

private theorem sum1To_le_sum1To (n : Nat) (f g : Nat → Nat)
    (h : ∀ k, 1 ≤ k → k ≤ n → f k ≤ g k) :
    sum1To n f ≤ sum1To n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sum1To]
    exact Nat.add_le_add (ih (fun j hj1 hjk => h j hj1 (by omega))) (h (k + 1) (by omega) (Nat.le_refl _))

private theorem sum1To_const (n c : Nat) : sum1To n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sum1To]
  | succ k ih => simp only [sum1To, ih]; rw [Nat.succ_mul]

private theorem sum1To_mul_left (n c : Nat) (f : Nat → Nat) :
    sum1To n (fun k => c * f k) = c * sum1To n f := by
  induction n with
  | zero => simp [sum1To]
  | succ k ih => simp only [sum1To, ih, Nat.mul_add]

def sumRange (a len : Nat) (f : Nat → Nat) : Nat :=
  match len with
  | 0 => 0
  | k + 1 => sumRange a k f + f (a + k)

private theorem sumRange_le_const (a len c : Nat) (f : Nat → Nat)
    (h : ∀ k, k < len → f (a + k) ≤ c) :
    sumRange a len f ≤ len * c := by
  induction len with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange]
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h m (by omega)
    rw [Nat.succ_mul]
    omega

private theorem sum1To_split (a b : Nat) (f : Nat → Nat) :
    sum1To (a + b) f = sum1To a f + sumRange (a + 1) b f := by
  induction b with
  | zero => simp [sumRange]
  | succ k ih =>
    have e1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [e1, sum1To, ih, sumRange]
    have e2 : a + 1 + k = a + k + 1 := by omega
    rw [e2]; omega

private theorem dyadic_block_harmonic (H k : Nat) :
    sumRange (2 ^ k) (2 ^ k) (fun g => H / g) ≤ H := by
  have h1 := sumRange_le_const (2 ^ k) (2 ^ k) (H / 2 ^ k) (fun g => H / g) (by
    intro j _
    exact Nat.div_le_div_left (by omega) (Nat.two_pow_pos k))
  exact Nat.le_trans h1 (Nat.mul_div_le H (2 ^ k))

private theorem harmonic_sum_pow2_minus_one (H : Nat) :
    ∀ m : Nat, sum1To (2 ^ m - 1) (fun g => H / g) ≤ m * H
  | 0 => by simp [sum1To]
  | m + 1 => by
    have ih := harmonic_sum_pow2_minus_one H m
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hsplit_eq : 2 ^ (m + 1) - 1 = (2 ^ m - 1) + 2 ^ m := by
      rw [Nat.pow_succ]; omega
    rw [hsplit_eq, sum1To_split]
    have hidx : (2 ^ m - 1) + 1 = 2 ^ m := by omega
    rw [hidx]
    have hblk := dyadic_block_harmonic H m
    rw [Nat.succ_mul]
    omega

theorem harmonic_floor_sum_le_log2 (H : Nat) :
    sum1To H (fun g => H / g) ≤ H * (Nat.log2 H + 2) := by
  by_cases hH : H = 0
  · subst hH; simp [sum1To]
  · have hHpos : 0 < H := Nat.pos_of_ne_zero hH
    have hlt : H < 2 ^ (Nat.log2 H + 1) := by
      have := (Nat.log2_lt hH).mp (Nat.lt_succ_self (Nat.log2 H))
      exact this
    have hle_m : H ≤ 2 ^ (Nat.log2 H + 1) - 1 := by omega
    have hmono : ∀ a b : Nat, a ≤ b → sum1To a (fun g => H / g) ≤ sum1To b (fun g => H / g) := by
      intro a b hab
      have e : b = a + (b - a) := by omega
      rw [e, sum1To_split]; omega
    have h1 := hmono H (2 ^ (Nat.log2 H + 1) - 1) hle_m
    have h2 := harmonic_sum_pow2_minus_one H (Nat.log2 H + 1)
    have h3 : (Nat.log2 H + 1) * H ≤ H * (Nat.log2 H + 2) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left H (by omega)
    exact Nat.le_trans h1 (Nat.le_trans h2 h3)

def repProd (H n : Nat) : Nat :=
  sum1To H (fun a => if a ∣ n ∧ n / a ≤ H ∧ 1 ≤ n / a then 1 else 0)

def hyperbolaShiftCount (H : Nat) (s : Int) : Nat :=
  sum1To (H * H) (fun n =>
    if 1 ≤ (n : Int) - s ∧ (n : Int) - s ≤ (H * H : Int) then
      repProd H n * repProd H ((n : Int) - s).toNat
    else 0)

def hyperbolaDiagCount (H : Nat) : Nat :=
  sum1To (H * H) (fun n => repProd H n * repProd H n)

private theorem nat_two_mul_le_sq_add_sq (x y : Nat) : 2 * (x * y) ≤ x * x + y * y := by
  by_cases h : x ≤ y
  · have hy : y = x + (y - x) := by omega
    have h1 : (y - x) * (y - x) + 2 * (x * y) = x * x + y * y := by
      conv => rhs; rw [hy]
      conv => lhs; rw [hy]
      grind
    omega
  · have hx : x = y + (x - y) := by omega
    have h1 : (x - y) * (x - y) + 2 * (x * y) = x * x + y * y := by
      conv => rhs; rw [hx]
      conv => lhs; rw [hx]
      grind
    omega

theorem cauchy_schwarz_shift_hyperbola_bound (H : Nat) (s : Int) :
    hyperbolaShiftCount H s ≤ hyperbolaDiagCount H := by
  unfold hyperbolaShiftCount hyperbolaDiagCount
  let f : Nat → Nat := fun n =>
    if 1 ≤ (n : Int) - s ∧ (n : Int) - s ≤ (H * H : Int) then
      repProd H n * repProd H ((n : Int) - s).toNat
    else 0
  let g : Nat → Nat := fun n =>
    if 1 ≤ (n : Int) - s ∧ (n : Int) - s ≤ (H * H : Int) then
      repProd H ((n : Int) - s).toNat * repProd H ((n : Int) - s).toNat
    else 0
  have hpt : ∀ n, 1 ≤ n → n ≤ H * H → 2 * f n ≤ repProd H n * repProd H n + g n := by
    intro n _ _
    dsimp only [f, g]
    split
    · exact nat_two_mul_le_sq_add_sq (repProd H n) (repProd H ((n : Int) - s).toNat)
    · omega
  have hsum_add : ∀ (N : Nat) (u v : Nat → Nat),
      sum1To N (fun k => u k + v k) = sum1To N u + sum1To N v := by
    intro N u v
    induction N with
    | zero => simp [sum1To]
    | succ k ih => simp only [sum1To, ih]; omega
  have h2f : 2 * sum1To (H * H) f ≤ sum1To (H * H) (fun n => repProd H n * repProd H n) + sum1To (H * H) g := by
    rw [← sum1To_mul_left, ← hsum_add]
    exact sum1To_le_sum1To (H * H) _ _ hpt
  have hg_le : sum1To (H * H) g ≤ sum1To (H * H) (fun m => repProd H m * repProd H m) := by
    by_cases hs : 0 ≤ s
    · let t : Nat := s.toNat
      have ht : (t : Int) = s := Int.toNat_of_nonneg hs
      have hshift : ∀ N : Nat, N ≤ H * H →
          sum1To N g ≤ sum1To (N - t) (fun m => repProd H m * repProd H m) := by
        intro N hN
        induction N with
        | zero => simp [sum1To]
        | succ k ih =>
          simp only [sum1To]
          have ih' := ih (by omega)
          by_cases hkt : t < k + 1
          · have hsub : (k + 1) - t = (k - t) + 1 := by omega
            rw [hsub, sum1To]
            have hgk : g (k + 1) = repProd H ((k + 1) - t) * repProd H ((k + 1) - t) := by
              dsimp only [g]
              have hc : 1 ≤ ((k + 1 : Nat) : Int) - s ∧ ((k + 1 : Nat) : Int) - s ≤ (H * H : Int) := by omega
              simp only [hc, and_self, ↓reduceIte]
              have hto : (((k + 1 : Nat) : Int) - s).toNat = (k + 1) - t := by omega
              rw [hto]
            rw [hgk, hsub]; omega
          · have hgk : g (k + 1) = 0 := by
              dsimp only [g]
              have hc : ¬ (1 ≤ ((k + 1 : Nat) : Int) - s ∧ ((k + 1 : Nat) : Int) - s ≤ (H * H : Int)) := by omega
              simp only [hc, ↓reduceIte]
            have hsub0 : (k + 1) - t = 0 := by omega
            have hsubk : k - t = 0 := by omega
            rw [hsubk] at ih'
            rw [hgk, hsub0]; omega
      have h1 := hshift (H * H) (Nat.le_refl _)
      have hmono : ∀ a b : Nat, a ≤ b → sum1To a (fun m => repProd H m * repProd H m) ≤ sum1To b (fun m => repProd H m * repProd H m) := by
        intro a b hab
        have e : b = a + (b - a) := by omega
        rw [e, sum1To_split]; omega
      exact Nat.le_trans h1 (hmono (H * H - t) (H * H) (Nat.sub_le _ _))
    · -- Case `s < 0`: let `t = (-s).toNat ≥ 1`, so `n - s = n + t`, mapping `[1, H^2 - t]` into `[t+1, H^2]`
      let t : Nat := (-s).toNat
      have ht : -(t : Int) = s := by dsimp only [t]; omega
      have hshift : ∀ N : Nat, N + t ≤ H * H →
          sum1To N g ≤ sum1To (N + t) (fun m => repProd H m * repProd H m) := by
        intro N hN
        induction N with
        | zero => simp [sum1To]
        | succ k ih =>
          simp only [sum1To]
          have ih' := ih (by omega)
          have hadd : (k + 1) + t = (k + t) + 1 := by omega
          rw [hadd, sum1To]
          have hgk : g (k + 1) = repProd H ((k + 1) + t) * repProd H ((k + 1) + t) := by
            dsimp only [g]
            have hc : 1 ≤ ((k + 1 : Nat) : Int) - s ∧ ((k + 1 : Nat) : Int) - s ≤ (H * H : Int) := by omega
            simp only [hc, and_self, ↓reduceIte]
            have hto : (((k + 1 : Nat) : Int) - s).toNat = (k + 1) + t := by omega
            rw [hto]
          rw [hgk, hadd]; omega
      by_cases htH : t ≤ H * H
      · have hsplit : H * H = (H * H - t) + t := by omega
        have htail : sumRange (H * H - t + 1) t g = 0 := by
          have := sumRange_le_const (H * H - t + 1) t 0 g (by
            intro j hj
            dsimp only [g]
            have hc : ¬ (1 ≤ ((H * H - t + 1 + j : Nat) : Int) - s ∧
                         ((H * H - t + 1 + j : Nat) : Int) - s ≤ (H * H : Int)) := by omega
            simp only [hc, ↓reduceIte]; exact Nat.le_refl 0)
          omega
        have hEq : sum1To (H * H) g = sum1To ((H * H - t) + t) g := by rw [← hsplit]
        rw [hEq, sum1To_split, htail, Nat.add_zero]
        have h1 := hshift (H * H - t) (by omega)
        rwa [← hsplit] at h1
      · have hall0 : sum1To (H * H) g = 0 := by
          have := sum1To_le_sum1To (H * H) g (fun _ => 0) (by
            intro k hk1 hkH
            dsimp only [g]
            have hc : ¬ (1 ≤ (k : Int) - s ∧ (k : Int) - s ≤ (H * H : Int)) := by omega
            simp only [hc, ↓reduceIte]; exact Nat.le_refl 0)
          rw [sum1To_const, Nat.mul_zero] at this; omega
        omega
  change sum1To (H * H) f ≤ sum1To (H * H) (fun n => repProd H n * repProd H n)
  omega

private theorem coprime_mul_eq_imp_factor {a b c d : Nat}
    (ha : 1 ≤ a) (_hb : 1 ≤ b) (hcop : Nat.Coprime a b) (heq : a * d = b * c) :
    ∃ m : Nat, c = m * a ∧ d = m * b := by
  have hdvd : a ∣ b * c := ⟨d, heq.symm⟩
  have hac : a ∣ c := hcop.dvd_of_dvd_mul_left hdvd
  rcases hac with ⟨m, hm⟩
  refine ⟨m, by rw [hm, Nat.mul_comm], ?_⟩
  have h1 : a * d = a * (m * b) := by rw [heq, hm]; grind
  exact Nat.eq_of_mul_eq_mul_left (by omega) h1

def hyperbolaCoverList (H : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range H).flatMap fun g0 =>
    let g := g0 + 1
    (List.range (H / g)).flatMap fun M0 =>
      let M := M0 + 1
      (List.range M).flatMap fun r0 =>
        let r := r0 + 1
        (List.range (H / M)).flatMap fun m0 =>
          let m := m0 + 1
          [(g * M, g * r, m * M, m * r), (g * r, g * M, m * r, m * M)]

private theorem list_length_flatMap_le {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (h : ∀ x ∈ l, (f x).length ≤ B) :
    (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [Nat.succ_mul]; omega

private theorem list_sum_range_eq_sum1To (n : Nat) (f : Nat → Nat) :
    ((List.range n).map (fun k => f (k + 1))).sum = sum1To n f := by
  induction n with
  | zero => simp [sum1To]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp [sum1To]

theorem hyperbolaCoverList_length_le (H : Nat) :
    (hyperbolaCoverList H).length ≤ 2 * H ^ 2 * (Nat.log2 H + 2) := by
  unfold hyperbolaCoverList
  rw [List.length_flatMap]
  have hinner : ∀ g0 ∈ List.range H,
      ((List.range (H / (g0 + 1))).flatMap fun M0 =>
        (List.range (M0 + 1)).flatMap fun r0 =>
          (List.range (H / (M0 + 1))).flatMap fun m0 =>
            [((g0 + 1) * (M0 + 1), (g0 + 1) * (r0 + 1), (m0 + 1) * (M0 + 1), (m0 + 1) * (r0 + 1)),
             ((g0 + 1) * (r0 + 1), (g0 + 1) * (M0 + 1), (m0 + 1) * (r0 + 1), (m0 + 1) * (M0 + 1))]).length
      ≤ 2 * H * (H / (g0 + 1)) := by
    intro g0 _
    have hM := list_length_flatMap_le (List.range (H / (g0 + 1))) (fun M0 =>
      (List.range (M0 + 1)).flatMap fun r0 =>
        (List.range (H / (M0 + 1))).flatMap fun m0 =>
          [((g0 + 1) * (M0 + 1), (g0 + 1) * (r0 + 1), (m0 + 1) * (M0 + 1), (m0 + 1) * (r0 + 1)),
           ((g0 + 1) * (r0 + 1), (g0 + 1) * (M0 + 1), (m0 + 1) * (r0 + 1), (m0 + 1) * (M0 + 1))])
      (2 * H) (by
        intro M0 _
        have hR := list_length_flatMap_le (List.range (M0 + 1)) (fun r0 =>
          (List.range (H / (M0 + 1))).flatMap fun m0 =>
            [((g0 + 1) * (M0 + 1), (g0 + 1) * (r0 + 1), (m0 + 1) * (M0 + 1), (m0 + 1) * (r0 + 1)),
             ((g0 + 1) * (r0 + 1), (g0 + 1) * (M0 + 1), (m0 + 1) * (r0 + 1), (m0 + 1) * (M0 + 1))])
          (2 * (H / (M0 + 1))) (by
            intro r0 _
            have hM2 := list_length_flatMap_le (List.range (H / (M0 + 1)))
              (fun m0 => [((g0 + 1) * (M0 + 1), (g0 + 1) * (r0 + 1), (m0 + 1) * (M0 + 1), (m0 + 1) * (r0 + 1)),
                          ((g0 + 1) * (r0 + 1), (g0 + 1) * (M0 + 1), (m0 + 1) * (r0 + 1), (m0 + 1) * (M0 + 1))])
              2 (fun _ _ => by simp)
            rw [List.length_range] at hM2
            omega)
        rw [List.length_range] at hR
        have hdiv : (M0 + 1) * (H / (M0 + 1)) ≤ H := Nat.mul_div_le H (M0 + 1)
        have h2 : (M0 + 1) * (2 * (H / (M0 + 1))) = 2 * ((M0 + 1) * (H / (M0 + 1))) := by grind
        omega)
    rw [List.length_range] at hM
    rw [Nat.mul_comm] at hM; exact hM
  have hsum_le : ∀ (l : List Nat) (f1 f2 : Nat → Nat),
      (∀ x ∈ l, f1 x ≤ f2 x) → (l.map f1).sum ≤ (l.map f2).sum := by
    intro l f1 f2 h
    induction l with
    | nil => simp
    | cons a xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))
  have h1 := hsum_le (List.range H) _ (fun g0 => 2 * H * (H / (g0 + 1))) hinner
  rw [list_sum_range_eq_sum1To H (fun g => 2 * H * (H / g)), sum1To_mul_left] at h1
  have hharm := harmonic_floor_sum_le_log2 H
  have h2 := Nat.mul_le_mul_left (2 * H) hharm
  have e : 2 * H * (H * (Nat.log2 H + 2)) = 2 * H ^ 2 * (Nat.log2 H + 2) := by
    have e2 : H ^ 2 = H * H := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [e2]; grind
  exact Nat.le_trans h1 (by rwa [e] at h2)

theorem mem_hyperbolaCoverList_of_mul_eq (H a b c d : Nat)
    (ha1 : 1 ≤ a) (haH : a ≤ H) (hb1 : 1 ≤ b) (hbH : b ≤ H)
    (hc1 : 1 ≤ c) (hcH : c ≤ H) (hd1 : 1 ≤ d) (hdH : d ≤ H)
    (heq : a * d = b * c) :
    (a, b, c, d) ∈ hyperbolaCoverList H := by
  let g := Nat.gcd a b
  have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left b (by omega)
  have hgH : g ≤ H := Nat.le_trans (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a b)) haH
  rcases Nat.gcd_dvd_left a b with ⟨a', ha'⟩
  rcases Nat.gcd_dvd_right a b with ⟨b', hb'⟩
  have ha'1 : 1 ≤ a' := by
    cases a' with | zero => simp at ha'; omega | succ _ => omega
  have hb'1 : 1 ≤ b' := by
    cases b' with | zero => simp at hb'; omega | succ _ => omega
  have ha'H : a' ≤ H / g := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm, ← ha']; exact haH)
  have hb'H : b' ≤ H / g := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm, ← hb']; exact hbH)
  have hcop : Nat.Coprime a' b' := by
    have hgcd : g = g * Nat.gcd a' b' := by
      calc g = Nat.gcd a b := rfl
           _ = Nat.gcd (g * a') (g * b') := by rw [← ha', ← hb']
           _ = g * Nat.gcd a' b' := Nat.gcd_mul_left g a' b'
    have h1 : g * 1 = g * Nat.gcd a' b' := by omega
    exact (Nat.eq_of_mul_eq_mul_left (by omega) h1).symm
  have hred : a' * d = b' * c := by
    have h1 : g * (a' * d) = g * (b' * c) := by
      calc g * (a' * d) = (g * a') * d := by grind
           _ = a * d := by rw [← ha']
           _ = b * c := heq
           _ = (g * b') * c := by rw [hb']
           _ = g * (b' * c) := by grind
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  rcases coprime_mul_eq_imp_factor ha'1 hb'1 hcop hred with ⟨m, hcm, hdm⟩
  have hm1 : 1 ≤ m := by
    cases m with | zero => simp at hcm; omega | succ _ => omega
  unfold hyperbolaCoverList
  refine List.mem_flatMap.mpr ⟨g - 1, List.mem_range.mpr (by omega), ?_⟩
  have hg_eq : g - 1 + 1 = g := by omega
  rw [hg_eq]
  by_cases hab : b' ≤ a'
  · -- Side `false`: `M = a'`, `r = b'`
    have hmH : m ≤ H / a' := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [← hcm]; exact hcH)
    refine List.mem_flatMap.mpr ⟨a' - 1, List.mem_range.mpr (by omega), ?_⟩
    have ha'_eq : a' - 1 + 1 = a' := by omega
    rw [ha'_eq]
    refine List.mem_flatMap.mpr ⟨b' - 1, List.mem_range.mpr (by omega), ?_⟩
    have hb'_eq : b' - 1 + 1 = b' := by omega
    rw [hb'_eq]
    refine List.mem_flatMap.mpr ⟨m - 1, List.mem_range.mpr (by omega), ?_⟩
    have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq]; dsimp only
    have h1 : (g * a', g * b', m * a', m * b') = (a, b, c, d) :=
      Prod.ext ha'.symm (Prod.ext hb'.symm (Prod.ext hcm.symm hdm.symm))
    rw [h1]
    exact List.mem_cons_self ..
  · -- Side `true`: `M = b'`, `r = a'`
    have hmH : m ≤ H / b' := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [← hdm]; exact hdH)
    refine List.mem_flatMap.mpr ⟨b' - 1, List.mem_range.mpr (by omega), ?_⟩
    have hb'_eq : b' - 1 + 1 = b' := by omega
    rw [hb'_eq]
    refine List.mem_flatMap.mpr ⟨a' - 1, List.mem_range.mpr (by omega), ?_⟩
    have ha'_eq : a' - 1 + 1 = a' := by omega
    rw [ha'_eq]
    refine List.mem_flatMap.mpr ⟨m - 1, List.mem_range.mpr (by omega), ?_⟩
    have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq]; dsimp only
    have h1 : (g * a', g * b', m * a', m * b') = (a, b, c, d) :=
      Prod.ext ha'.symm (Prod.ext hb'.symm (Prod.ext hcm.symm hdm.symm))
    rw [h1]
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: xs, l2, hnd, hsub => by
    rcases List.nodup_cons.mp hnd with ⟨ha_not, hxs_nd⟩
    have ha2 : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ xs, x ∈ l2.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => ha_not (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset xs (l2.erase a) hxs_nd hsub'
    have hlen_er : (l2.erase a).length + 1 = l2.length := by
      have h1 := List.length_erase_of_mem ha2
      have hpos : 0 < l2.length := List.length_pos_of_mem ha2
      omega
    simp only [List.length_cons]; omega

def repProdList (H n : Nat) : List (Nat × Nat) :=
  (List.range H).filterMap fun a0 =>
    let a := a0 + 1
    if a ∣ n ∧ n / a ≤ H ∧ 1 ≤ n / a then some (a, n / a) else none

private theorem list_nodup_map {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hxs⟩
    refine List.nodup_cons.mpr ⟨?_, ih hxs⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hba⟩
    exact ha (hf b a hba ▸ hb)

private theorem repProdList_length (H n : Nat) : (repProdList H n).length = repProd H n := by
  unfold repProdList repProd
  suffices ∀ k : Nat,
      ((List.range k).filterMap fun a0 =>
        if (a0 + 1) ∣ n ∧ n / (a0 + 1) ≤ H ∧ 1 ≤ n / (a0 + 1) then some (a0 + 1, n / (a0 + 1)) else none).length =
      sum1To k (fun a => if a ∣ n ∧ n / a ≤ H ∧ 1 ≤ n / a then 1 else 0) from this H
  intro k
  induction k with
  | zero => simp [sum1To]
  | succ m ih =>
    rw [List.range_succ, List.filterMap_append, List.length_append, ih, sum1To]
    simp only [List.filterMap_cons, List.filterMap_nil]
    by_cases hc : (m + 1) ∣ n ∧ n / (m + 1) ≤ H ∧ 1 ≤ n / (m + 1) <;> simp [hc]

private theorem repProdList_nodup (H n : Nat) : (repProdList H n).Nodup := by
  unfold repProdList
  suffices ∀ l : List Nat, l.Nodup →
      (l.filterMap fun a0 =>
        if (a0 + 1) ∣ n ∧ n / (a0 + 1) ≤ H ∧ 1 ≤ n / (a0 + 1) then some (a0 + 1, n / (a0 + 1)) else none).Nodup
    from this (List.range H) List.nodup_range
  intro l hnd
  induction l with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hxs⟩
    simp only [List.filterMap_cons]
    by_cases hc : (a + 1) ∣ n ∧ n / (a + 1) ≤ H ∧ 1 ≤ n / (a + 1)
    · simp only [hc, and_self, ↓reduceIte]
      refine List.nodup_cons.mpr ⟨?_, ih hxs⟩
      intro hmem
      rcases List.mem_filterMap.mp hmem with ⟨b, hb, hbeq⟩
      by_cases hcb : (b + 1) ∣ n ∧ n / (b + 1) ≤ H ∧ 1 ≤ n / (b + 1)
      · simp only [hcb, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbeq
        have hab : a = b := by omega
        exact ha (hab ▸ hb)
      · simp only [hcb, ↓reduceIte] at hbeq; cases hbeq
    · simp only [hc, ↓reduceIte]
      exact ih hxs

theorem hyperbola_diag_count_le_log2 (H : Nat) :
    hyperbolaDiagCount H ≤ 2 * H ^ 2 * (Nat.log2 H + 2) := by
  let L : List (Nat × Nat × Nat × Nat) :=
    (List.range (H * H)).flatMap fun n0 =>
      let n := n0 + 1
      (repProdList H n).flatMap fun p1 =>
        (repProdList H n).map fun p2 => (p1.1, p2.1, p2.2, p1.2)
  have hlen : L.length = hyperbolaDiagCount H := by
    dsimp only [L]; unfold hyperbolaDiagCount
    rw [List.length_flatMap]
    have hmap : ∀ n0 ∈ List.range (H * H),
        ((repProdList H (n0 + 1)).flatMap fun p1 =>
          (repProdList H (n0 + 1)).map fun p2 => (p1.1, p2.1, p2.2, p1.2)).length =
        repProd H (n0 + 1) * repProd H (n0 + 1) := by
      intro n0 _
      rw [List.length_flatMap]
      have hconst : ((repProdList H (n0 + 1)).map fun p1 =>
          ((repProdList H (n0 + 1)).map fun p2 => (p1.1, p2.1, p2.2, p1.2)).length).sum =
          (repProdList H (n0 + 1)).length * (repProdList H (n0 + 1)).length := by
        have h1 : ∀ l : List (Nat × Nat), ∀ c : Nat, (l.map fun _ => c).sum = l.length * c := by
          intro l c; induction l with
          | nil => simp
          | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]; omega
        have h2 : (repProdList H (n0 + 1)).map (fun p1 => ((repProdList H (n0 + 1)).map fun p2 => (p1.1, p2.1, p2.2, p1.2)).length) =
                  (repProdList H (n0 + 1)).map (fun _ => (repProdList H (n0 + 1)).length) := by
          apply List.map_congr_left; intro _ _; exact List.length_map ..
        rw [h2, h1]
      rw [hconst, repProdList_length]
    have hcongr : (List.range (H * H)).map (fun n0 =>
        ((repProdList H (n0 + 1)).flatMap fun p1 =>
          (repProdList H (n0 + 1)).map fun p2 => (p1.1, p2.1, p2.2, p1.2)).length) =
        (List.range (H * H)).map (fun n0 => repProd H (n0 + 1) * repProd H (n0 + 1)) :=
      List.map_congr_left hmap
    change ((List.range (H * H)).map (fun n0 =>
        ((repProdList H (n0 + 1)).flatMap fun p1 =>
          (repProdList H (n0 + 1)).map fun p2 => (p1.1, p2.1, p2.2, p1.2)).length)).sum = _
    rw [hcongr]
    exact list_sum_range_eq_sum1To (H * H) (fun n => repProd H n * repProd H n)
  have hmem_rp : ∀ (n : Nat) (p : Nat × Nat), p ∈ repProdList H n →
      1 ≤ p.1 ∧ p.1 ≤ H ∧ 1 ≤ p.2 ∧ p.2 ≤ H ∧ p.1 * p.2 = n := by
    intro n p hp
    unfold repProdList at hp
    rcases List.mem_filterMap.mp hp with ⟨a0, ha0, heq⟩
    have ha0_lt := List.mem_range.mp ha0
    by_cases hcond : (a0 + 1) ∣ n ∧ n / (a0 + 1) ≤ H ∧ 1 ≤ n / (a0 + 1)
    · simp only [hcond, and_self, ↓reduceIte, Option.some.injEq] at heq
      rcases heq with rfl
      refine ⟨by omega, by omega, hcond.2.2, hcond.2.1, Nat.mul_div_cancel' hcond.1⟩
    · simp only [hcond, ↓reduceIte] at heq; cases heq
  have hnd_L : L.Nodup := by
    have hflat_nd : ∀ {α β : Type} (l : List α) (f : α → List β),
        l.Nodup → (∀ x ∈ l, (f x).Nodup) →
        (∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ z ∈ f x, z ∉ f y) → (l.flatMap f).Nodup := by
      intro α β l f hnd hf hdisj
      induction l with
      | nil => exact List.nodup_nil
      | cons a xs ih =>
        rcases List.nodup_cons.mp hnd with ⟨ha, hxs⟩
        rw [List.flatMap_cons]
        exact List.nodup_append.mpr ⟨hf a (List.mem_cons_self ..),
          ih hxs (fun x hx => hf x (List.mem_cons_of_mem a hx))
            (fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy),
          fun z hza w hzx hzw => by
            subst hzw
            rcases List.mem_flatMap.mp hzx with ⟨y, hy, hzy⟩
            exact hdisj a (List.mem_cons_self ..) y (List.mem_cons_of_mem a hy) (fun h => ha (h ▸ hy)) z hza hzy⟩
    apply hflat_nd (List.range (H * H)) _ List.nodup_range
    · intro n0 _
      apply hflat_nd (repProdList H (n0 + 1)) _ (repProdList_nodup H (n0 + 1))
      · intro p1 _
        exact list_nodup_map (fun p2 => (p1.1, p2.1, p2.2, p1.2))
          (by intro x y h; rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩; simp at h; exact Prod.ext h.1 h.2)
          (repProdList_nodup H (n0 + 1))
      · intro p1 _ p1' _ hne z hz1 hz2
        rcases List.mem_map.mp hz1 with ⟨p2, _, rfl⟩
        rcases List.mem_map.mp hz2 with ⟨p2', _, hpeq⟩
        rcases p1 with ⟨a1, d1⟩; rcases p1' with ⟨a1', d1'⟩
        simp at hpeq
        exact hne (Prod.ext hpeq.1.symm hpeq.2.2.2.symm)
    · intro n0 _ n1 _ hne z hz0 hz1
      rcases List.mem_flatMap.mp hz0 with ⟨p1, hp1, hz0'⟩
      rcases List.mem_map.mp hz0' with ⟨p2, _, rfl⟩
      rcases List.mem_flatMap.mp hz1 with ⟨q1, hq1, hz1'⟩
      rcases List.mem_map.mp hz1' with ⟨q2, _, hqeq⟩
      have hp := hmem_rp (n0 + 1) p1 hp1
      have hq := hmem_rp (n1 + 1) q1 hq1
      simp at hqeq
      have h1 : q1.1 = p1.1 := hqeq.1
      have h2 : q1.2 = p1.2 := hqeq.2.2.2
      rw [h1, h2] at hq
      omega
  have hsub : ∀ x ∈ L, x ∈ hyperbolaCoverList H := by
    intro x hx
    rcases List.mem_flatMap.mp hx with ⟨n0, _, hx1⟩
    rcases List.mem_flatMap.mp hx1 with ⟨p1, hp1, hx2⟩
    rcases List.mem_map.mp hx2 with ⟨p2, hp2, rfl⟩
    have h1 := hmem_rp (n0 + 1) p1 hp1
    have h2 := hmem_rp (n0 + 1) p2 hp2
    exact mem_hyperbolaCoverList_of_mul_eq H p1.1 p2.1 p2.2 p1.2
      h1.1 h1.2.1 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2.1 h1.2.2.1 h1.2.2.2.1
      (by rw [h1.2.2.2.2, h2.2.2.2.2])
  rw [← hlen]
  exact Nat.le_trans (nodup_length_le_of_subset L (hyperbolaCoverList H) hnd_L hsub)
    (hyperbolaCoverList_length_le H)

theorem modp2_hyperbola_all_shifts_count_le (p H : Nat) :
    let K := 2 * H ^ 2 / p ^ 2
    hyperbolaShiftCount H 0 +
    sum1To K (fun k => hyperbolaShiftCount H ((k : Int) * (p : Int) ^ 2) +
                       hyperbolaShiftCount H (-((k : Int) * (p : Int) ^ 2)))
    ≤ (4 * H ^ 2 / p ^ 2 + 1) * (2 * H ^ 2 * (Nat.log2 H + 2)) := by
  intro K
  have hdiag := hyperbola_diag_count_le_log2 H
  have h0 := Nat.le_trans (cauchy_schwarz_shift_hyperbola_bound H 0) hdiag
  have hsum : sum1To K (fun k => hyperbolaShiftCount H ((k : Int) * (p : Int) ^ 2) +
                                  hyperbolaShiftCount H (-((k : Int) * (p : Int) ^ 2)))
              ≤ K * (2 * (2 * H ^ 2 * (Nat.log2 H + 2))) := by
    have h1 := sum1To_le_sum1To K _ (fun _ => 2 * (2 * H ^ 2 * (Nat.log2 H + 2))) (by
      intro k _ _
      have ha := Nat.le_trans (cauchy_schwarz_shift_hyperbola_bound H ((k : Int) * (p : Int) ^ 2)) hdiag
      have hb := Nat.le_trans (cauchy_schwarz_shift_hyperbola_bound H (-((k : Int) * (p : Int) ^ 2))) hdiag
      have e2 : 2 * H ^ 2 * (Nat.log2 H + 2) + 2 * H ^ 2 * (Nat.log2 H + 2) = 2 * (2 * H ^ 2 * (Nat.log2 H + 2)) := by grind
      exact Nat.le_trans (Nat.add_le_add ha hb) (by omega))
    rwa [sum1To_const] at h1
  have h2K : 2 * K ≤ 4 * H ^ 2 / p ^ 2 := by
    dsimp only [K]
    by_cases hp0 : p ^ 2 = 0
    · simp [hp0]
    · have hp2_pos : 0 < p ^ 2 := Nat.pos_of_ne_zero hp0
      have h1 : 2 * (2 * H ^ 2 / p ^ 2) * p ^ 2 ≤ 4 * H ^ 2 := by
        have hm := Nat.mul_div_le (2 * H ^ 2) (p ^ 2)
        have e : 2 * (2 * H ^ 2 / p ^ 2) * p ^ 2 = 2 * (p ^ 2 * (2 * H ^ 2 / p ^ 2)) := by grind
        omega
      exact (Nat.le_div_iff_mul_le hp2_pos).mpr h1
  have htot : (2 * K + 1) * (2 * H ^ 2 * (Nat.log2 H + 2)) ≤
              (4 * H ^ 2 / p ^ 2 + 1) * (2 * H ^ 2 * (Nat.log2 H + 2)) :=
    Nat.mul_le_mul_right _ (by omega)
  have e : (2 * K + 1) * (2 * H ^ 2 * (Nat.log2 H + 2)) =
           2 * H ^ 2 * (Nat.log2 H + 2) + K * (2 * (2 * H ^ 2 * (Nat.log2 H + 2))) := by grind
  omega

def symBox (L : Nat) : List Int :=
  (List.range (2 * L + 1)).map (fun k : Nat => (k : Int) - (L : Int))

def bartlettW (L M : Nat) (x : Int) : Nat :=
  ((symBox L).flatMap fun a =>
    (symBox L).filter fun b => decide ((a - b) % (M : Int) = x % (M : Int))).length

def dirichletSum {R : Type} [CommRing R] (ζ : R) (M L : Nat) (u : Int) : R :=
  ringSum (symBox L) (fun a => charP ζ M (a * u))

private theorem rsum_congr {R α : Type} [CommRing R] (l : List α) (f g : α → R)
    (h : ∀ x ∈ l, f x = g x) : ringSum l f = ringSum l g := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [ringSum]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem natR_add {R : Type} [CommRing R] (a b : Nat) :
    natR (R := R) (a + b) = natR (R := R) a + natR (R := R) b := by
  induction b with
  | zero => simp [natR]; grind
  | succ k ih => rw [Nat.add_succ, natR, natR, ih]; grind

private theorem natR_length_flatMap {R α β : Type} [CommRing R] (l : List α) (f : α → List β) :
    natR (R := R) (l.flatMap f).length = ringSum l (fun a => natR (R := R) (f a).length) := by
  induction l with
  | nil => simp [natR, ringSum]
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append, ringSum, natR_add, ih]

private theorem charP_mul_mod {R : Type} [CommRing R] (ζ : R) (M : Nat) (x y u : Int)
    (h : x % (M : Int) = y % (M : Int)) :
    charP ζ M (x * u) = charP ζ M (y * u) := by
  unfold charP
  have hm : (x * u) % (M : Int) = (y * u) % (M : Int) := by
    rw [Int.mul_emod, Int.mul_emod y u, h]
  rw [hm]

private theorem ringSum_swap {R α β : Type} [CommRing R] (la : List α) (lb : List β) (f : α → β → R) :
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
    have hadd : ∀ (l : List β) (g1 g2 : β → R),
        ringSum l g1 + ringSum l g2 = ringSum l (fun b => g1 b + g2 b) := by
      intro l g1 g2
      induction l with
      | nil => simp [ringSum]; grind
      | cons b bs ih => simp only [ringSum, ← ih]; grind
    exact hadd lb (fun b => f a b) (fun b => ringSum as (fun x => f x b))

private theorem ringSum_single_hit {R : Type} [CommRing R] (M : Nat) (r : Nat) (hr : r < M) (g : Nat → R) :
    ringSum (List.range M) (fun x => if x = r then g x else 0) = g r := by
  suffices ∀ n : Nat,
      ringSum (List.range n) (fun x => if x = r then g x else 0) = if r < n then g r else 0 by
    have h := this M; simp only [hr, ↓reduceIte] at h; exact h
  intro n
  induction n with
  | zero => simp [ringSum]
  | succ k ih =>
    have h_app : ∀ (l1 l2 : List Nat) (h : Nat → R), ringSum (l1 ++ l2) h = ringSum l1 h + ringSum l2 h := by
      intro l1 l2 h
      induction l1 with
      | nil => simp [ringSum]; grind
      | cons a xs ihl => simp only [List.cons_append, ringSum, ihl]; grind
    rw [List.range_succ, h_app, ih]
    simp only [ringSum]
    by_cases hrk : r < k
    · have hne : k ≠ r := by omega
      have hrk1 : r < k + 1 := by omega
      simp only [hrk, hrk1, hne, ↓reduceIte]; grind
    · by_cases hreq : k = r
      · subst hreq
        have hlt : k < k + 1 := by omega
        simp only [hrk, hlt, ↓reduceIte]; grind
      · have hnot : ¬ (r < k + 1) := by omega
        simp only [hrk, hnot, hreq, ↓reduceIte]; grind

theorem bartlett_fourier_is_dirichlet_norm_sq {R : Type} [CommRing R]
    (ζ : R) (M L : Nat) (u : Int) (hM : 0 < M) (hζM : rpow ζ M = 1) :
    ringSum (List.range M) (fun x => natR (bartlettW L M (x : Int)) * charP ζ M ((x : Int) * u)) =
      dirichletSum ζ M L u * dirichletSum ζ M L (-u) := by
  have hbw : ∀ x : Nat,
      natR (bartlettW L M (x : Int)) =
      ringSum (symBox L) (fun a =>
        ringSum (symBox L) (fun b =>
          if (a - b) % (M : Int) = (x : Int) % (M : Int) then (1 : R) else 0)) := by
    intro x
    unfold bartlettW
    rw [natR_length_flatMap]
    apply rsum_congr
    intro a _
    have hfilt : ∀ (l : List Int) (p : Int → Bool),
        natR (R := R) (l.filter p).length = ringSum l (fun b => if p b then (1 : R) else 0) := by
      intro l p
      induction l with
      | nil => simp [natR, ringSum]
      | cons y ys ih =>
        simp only [List.filter_cons, ringSum]
        cases hpy : p y
        · simp only [Bool.false_eq_true, ↓reduceIte, ih]; grind
        · simp only [↓reduceIte, List.length_cons, natR, ih]; grind
    rw [hfilt]
    apply rsum_congr
    intro b _
    by_cases hc : (a - b) % (M : Int) = (x : Int) % (M : Int)
    · simp [hc]
    · simp [hc]
  have hmul_r : ∀ {α : Type} (l : List α) (c : R) (f : α → R),
      ringSum l f * c = ringSum l (fun x => f x * c) := by
    intro α l c f
    induction l with
    | nil => simp [ringSum]; grind
    | cons y ys ih => simp only [ringSum, ← ih]; grind
  have hmul_l : ∀ {α : Type} (l : List α) (c : R) (f : α → R),
      c * ringSum l f = ringSum l (fun x => c * f x) := by
    intro α l c f
    induction l with
    | nil => simp [ringSum]; grind
    | cons y ys ih => simp only [ringSum, ← ih]; grind
  have hstep1 :
      ringSum (List.range M) (fun x => natR (bartlettW L M (x : Int)) * charP ζ M ((x : Int) * u)) =
      ringSum (List.range M) (fun x =>
        ringSum (symBox L) (fun a =>
          ringSum (symBox L) (fun b =>
            (if (a - b) % (M : Int) = (x : Int) % (M : Int) then (1 : R) else 0) * charP ζ M ((x : Int) * u)))) := by
    apply rsum_congr
    intro x _
    rw [hbw x, hmul_r]
    apply rsum_congr
    intro a _
    rw [hmul_r]
  rw [hstep1, ringSum_swap]
  have hstep2 :
      ringSum (symBox L) (fun a =>
        ringSum (List.range M) (fun x =>
          ringSum (symBox L) (fun b =>
            (if (a - b) % (M : Int) = (x : Int) % (M : Int) then (1 : R) else 0) * charP ζ M ((x : Int) * u)))) =
      ringSum (symBox L) (fun a =>
        ringSum (symBox L) (fun b => charP ζ M (a * u) * charP ζ M (b * (-u)))) := by
    apply rsum_congr
    intro a _
    rw [ringSum_swap]
    apply rsum_congr
    intro b _
    let r : Nat := ((a - b) % (M : Int)).toNat
    have hr0 : 0 ≤ (a - b) % (M : Int) := Int.emod_nonneg (a - b) (by omega)
    have hr_lt : r < M := by
      have := Int.emod_lt_of_pos (a - b) (show (0 : Int) < (M : Int) by omega)
      dsimp only [r]; omega
    have hr_eq : (r : Int) = (a - b) % (M : Int) := by dsimp only [r]; omega
    have hrew : ∀ x ∈ List.range M,
        (if (a - b) % (M : Int) = (x : Int) % (M : Int) then (1 : R) else 0) * charP ζ M ((x : Int) * u) =
        if x = r then charP ζ M ((x : Int) * u) else 0 := by
      intro x hx
      have hx_lt := List.mem_range.mp hx
      have hx_mod : (x : Int) % (M : Int) = (x : Int) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hx_mod, ← hr_eq]
      by_cases hxr : x = r
      · subst hxr; simp; grind
      · have hne : (r : Int) ≠ (x : Int) := by omega
        simp only [hne, hxr, ↓reduceIte]; grind
    rw [rsum_congr (List.range M) _ _ hrew, ringSum_single_hit M r hr_lt (fun x => charP ζ M ((x : Int) * u))]
    have hrmod : (r : Int) % (M : Int) = (a - b) % (M : Int) := by
      rw [hr_eq, Int.emod_emod]
    rw [charP_mul_mod ζ M (r : Int) (a - b) u hrmod]
    have e : (a - b) * u = a * u + b * (-u) := by grind
    rw [e]
    unfold charP
    have ha0 : 0 ≤ (a * u) % (M : Int) := Int.emod_nonneg _ (by omega)
    have hb0 : 0 ≤ (b * (-u)) % (M : Int) := Int.emod_nonneg _ (by omega)
    have hab0 : 0 ≤ (a * u + b * (-u)) % (M : Int) := Int.emod_nonneg _ (by omega)
    have h1 : ((a * u) % (M : Int) + (b * (-u)) % (M : Int)) % (M : Int) = (a * u + b * (-u)) % (M : Int) :=
      (Int.add_emod _ _ (M : Int)).symm
    have hcast : (((((a * u) % (M : Int)).toNat + ((b * (-u)) % (M : Int)).toNat) % M : Nat) : Int) =
                 ((a * u) % (M : Int) + (b * (-u)) % (M : Int)) % (M : Int) := by
      rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0]
    have hmod_nat : (((a * u) % (M : Int)).toNat + ((b * (-u)) % (M : Int)).toNat) % M =
                    ((a * u + b * (-u)) % (M : Int)).toNat := by
      have h2 : (((((a * u) % (M : Int)).toNat + ((b * (-u)) % (M : Int)).toNat) % M : Nat) : Int) =
                (a * u + b * (-u)) % (M : Int) := hcast.trans h1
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
  rw [hstep2]
  unfold dirichletSum
  rw [hmul_r]
  apply rsum_congr
  intro a _
  rw [hmul_l]

theorem case1_segre_veronese_p_gt_L_7_6_log_bound
    (L P C : Nat) (err : Nat → Nat)
    (hL : 3 ≤ L) (hP : L ≤ P)
    (hcut : P ^ 6 * (Nat.log2 P + 2) ≤ L ^ 7)
    (herr : ∀ p, 1 ≤ p → p ≤ P → err p ≤ C * (L ^ 25 * p ^ 3 + L ^ 23 * p ^ 5) * (Nat.log2 p + 2)) :
    sum1To P err ≤ 2 * C * L ^ 30 := by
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
  have hpt : ∀ p, 1 ≤ p → p ≤ P →
      err p ≤ C * (L ^ 25 * P ^ 3 + L ^ 23 * P ^ 5) * (Nat.log2 P + 2) := by
    intro p hp1 hpP
    have h1 := herr p hp1 hpP
    have hp3 : p ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left hpP 3
    have hp5 : p ^ 5 ≤ P ^ 5 := Nat.pow_le_pow_left hpP 5
    have hlog := hlog_mono p hpP
    have hsum_le : L ^ 25 * p ^ 3 + L ^ 23 * p ^ 5 ≤ L ^ 25 * P ^ 3 + L ^ 23 * P ^ 5 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hp3) (Nat.mul_le_mul_left _ hp5)
    exact Nat.le_trans h1 (Nat.mul_le_mul (Nat.mul_le_mul_left C hsum_le) (by omega))
  have htot := sum1To_le_sum1To P err (fun _ => C * (L ^ 25 * P ^ 3 + L ^ 23 * P ^ 5) * (Nat.log2 P + 2)) hpt
  rw [sum1To_const] at htot
  have hL2P2 : L ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left hP 2
  have hterm2 : L ^ 23 * (P ^ 6 * (Nat.log2 P + 2)) ≤ L ^ 30 := by
    have := Nat.mul_le_mul_left (L ^ 23) hcut
    have e : L ^ 23 * L ^ 7 = L ^ 30 := by rw [← Nat.pow_add]
    rwa [e] at this
  have hterm1 : L ^ 25 * (P ^ 4 * (Nat.log2 P + 2)) ≤ L ^ 30 := by
    have hle : L ^ 25 * (P ^ 4 * (Nat.log2 P + 2)) ≤ L ^ 23 * (P ^ 6 * (Nat.log2 P + 2)) := by
      have e1 : L ^ 25 * (P ^ 4 * (Nat.log2 P + 2)) = L ^ 2 * (L ^ 23 * P ^ 4 * (Nat.log2 P + 2)) := by
        have e25 : L ^ 25 = L ^ 2 * L ^ 23 := by rw [← Nat.pow_add]
        rw [e25]; grind
      have e2 : L ^ 23 * (P ^ 6 * (Nat.log2 P + 2)) = P ^ 2 * (L ^ 23 * P ^ 4 * (Nat.log2 P + 2)) := by
        have e6 : P ^ 6 = P ^ 2 * P ^ 4 := by rw [← Nat.pow_add]
        rw [e6]; grind
      rw [e1, e2]; exact Nat.mul_le_mul_right _ hL2P2
    exact Nat.le_trans hle hterm2
  have hcomb : P * (C * (L ^ 25 * P ^ 3 + L ^ 23 * P ^ 5) * (Nat.log2 P + 2)) =
               C * (L ^ 25 * (P ^ 4 * (Nat.log2 P + 2)) + L ^ 23 * (P ^ 6 * (Nat.log2 P + 2))) := by
    have e4 : P * P ^ 3 = P ^ 4 := by simp only [Nat.pow_succ]; grind
    have e6 : P * P ^ 5 = P ^ 6 := by simp only [Nat.pow_succ]; grind
    grind
  rw [hcomb] at htot
  have hfin : C * (L ^ 25 * (P ^ 4 * (Nat.log2 P + 2)) + L ^ 23 * (P ^ 6 * (Nat.log2 P + 2))) ≤ 2 * C * L ^ 30 := by
    have hadd := Nat.add_le_add hterm1 hterm2
    have hm := Nat.mul_le_mul_left C hadd
    have e : C * (L ^ 30 + L ^ 30) = 2 * C * L ^ 30 := by grind
    rwa [e] at hm
  exact Nat.le_trans htot hfin

end ThirdIntersection.HyperbolaAndFejer
