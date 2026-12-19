namespace ThirdIntersection.CongruenceIntervals

open Lean.Grind

/-- Count integers `n ∈ {0, ..., L - 1}` congruent to `r` mod `m`. -/
def countModInRange (L m r : Nat) : Nat :=
  ((List.range L).filter (fun n => n % m == r % m)).length

theorem countModInRange_succ (L m r : Nat) :
    countModInRange (L + 1) m r = countModInRange L m r + (if L % m == r % m then 1 else 0) := by
  unfold countModInRange
  rw [List.range_succ, List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil]
  cases L % m == r % m <;> simp

theorem countModInRange_add_m (L m r : Nat) (hm : 1 ≤ m) :
    countModInRange (L + m) m r = countModInRange L m r + 1 := by

  have hblk : ∀ (t : Nat), t ≤ m →
      countModInRange (L + t) m r =
        countModInRange L m r +
        (if ((r % m + m - L % m) % m) < t then 1 else 0) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t' ih =>
      intro ht
      have hprev := ih (by omega)
      have hstep : countModInRange (L + (t' + 1)) m r =
          countModInRange (L + t') m r + (if (L + t') % m == r % m then 1 else 0) := by
        have e : L + (t' + 1) = (L + t') + 1 := by omega
        rw [e, countModInRange_succ]
      rw [hstep, hprev]

      have huniq : ((L + t') % m = r % m) ↔ (t' = (r % m + m - L % m) % m) := by
        have hlt : t' < m := by omega
        have hL : L % m < m := Nat.mod_lt L (by omega)
        have hR : r % m < m := Nat.mod_lt r (by omega)
        have hmod : (L + t') % m = (L % m + t') % m := by rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]
        rw [hmod]
        constructor
        · intro heq
          by_cases hcmp : L % m + t' < m
          · rw [Nat.mod_eq_of_lt hcmp] at heq
            have h1 : r % m + m - L % m = m + t' := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
          · have hsub : (L % m + t') % m = L % m + t' - m := by
              have h1 : L % m + t' = m + (L % m + t' - m) := by omega
              conv => lhs; rw [h1]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at heq
            have h1 : r % m + m - L % m = t' := by omega
            rw [h1, Nat.mod_eq_of_lt hlt]
        · intro hteq
          rw [hteq]
          by_cases hcmp : L % m ≤ r % m
          · have h1 : r % m + m - L % m = m + (r % m - L % m) := by omega
            have h2 : (r % m + m - L % m) % m = r % m - L % m := by
              rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [h2]
            have h3 : L % m + (r % m - L % m) = r % m := by omega
            rw [h3, Nat.mod_eq_of_lt hR]
          · have h1 : (r % m + m - L % m) % m = r % m + m - L % m := Nat.mod_eq_of_lt (by omega)
            rw [h1]
            have h2 : L % m + (r % m + m - L % m) = m + r % m := by omega
            rw [h2, Nat.add_mod_left, Nat.mod_eq_of_lt hR]
      by_cases hteq : t' = (r % m + m - L % m) % m
      · have htrue : ((L + t') % m == r % m) = true := by simp [huniq.mpr hteq]
        rw [htrue]
        have h1 : ¬ ((r % m + m - L % m) % m < t') := by omega
        have h2 : (r % m + m - L % m) % m < t' + 1 := by omega
        simp [h1, h2]
      · have hfalse : ((L + t') % m == r % m) = false := by
          cases hb : ((L + t') % m == r % m)
          · rfl
          · exfalso; exact hteq (huniq.mp (by simpa using hb))
        rw [hfalse]
        by_cases hlt2 : (r % m + m - L % m) % m < t'
        · have hlt3 : (r % m + m - L % m) % m < t' + 1 := by omega
          simp [hlt2, hlt3]
        · have hlt3 : ¬ ((r % m + m - L % m) % m < t' + 1) := by omega
          simp [hlt2, hlt3]
  have hfull := hblk m (Nat.le_refl m)
  have hltm : (r % m + m - L % m) % m < m := Nat.mod_lt _ (by omega)
  simpa [hltm] using hfull

theorem congruence_interval_count_bound (L m r : Nat) (hm : 1 ≤ m) :
    countModInRange L m r ≤ L / m + 1 := by
  have hq : ∀ q rem : Nat, rem < m → countModInRange (q * m + rem) m r ≤ q + 1 := by
    intro q
    induction q with
    | zero =>
      intro rem hrem
      simp only [Nat.zero_mul, Nat.zero_add]
      have hmon : ∀ a b, a ≤ b → countModInRange a m r ≤ countModInRange b m r := by
        intro a b hab
        have hdiff : b = a + (b - a) := by omega
        rw [hdiff]
        generalize b - a = k
        induction k with
        | zero => simp
        | succ k' ihk =>
          have e : a + (k' + 1) = (a + k') + 1 := by omega
          rw [e, countModInRange_succ]; omega
      have h1 := hmon rem m (by omega)
      have h2 := countModInRange_add_m 0 m r hm
      simp only [Nat.zero_add] at h2
      have h0 : countModInRange 0 m r = 0 := rfl
      omega
    | succ q' ihq =>
      intro rem hrem
      have e : (q' + 1) * m + rem = (q' * m + rem) + m := by grind
      rw [e, countModInRange_add_m _ m r hm]
      have hprev := ihq rem hrem
      omega
  have hdiv : L = (L / m) * m + L % m := by
    have := Nat.div_add_mod L m; grind
  have hrem : L % m < m := Nat.mod_lt L (by omega)
  conv => lhs; rw [hdiv]
  exact hq (L / m) (L % m) hrem

end ThirdIntersection.CongruenceIntervals
