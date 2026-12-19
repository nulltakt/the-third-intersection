import ThirdIntersection.Columns

namespace ThirdIntersection.RowSpaces
open ThirdIntersection.Columns
open ThirdIntersection.LargePrimeGeometricSieve

def bracket (x y : Int × Int) : Int := x.1*y.2 - x.2*y.1

theorem complementary_minors (a b c d : Int × Int) :
    bracket a b * bracket c d - bracket a c * bracket b d +
    bracket a d * bracket b c = 0 := by
  unfold bracket
  grind

def form (a b c : Int) (x y : Int × Int) : Int :=
  a*x.1*y.1 + b*(x.1*y.2+x.2*y.1) + c*x.2*y.2

theorem principal_area (a b c : Int) (x y : Int × Int) :
    form a b c x x * form a b c y y - form a b c x y ^ 2 =
      (a*c-b^2) * bracket x y ^ 2 := by
  unfold form bracket
  grind

private theorem parallel (a b c d e f r s t u h k : Int)
    (hr : r^2=h*a) (hs : s^2=h*c) (hrs : r*s=h*b)
    (ht : t^2=k*d) (hu : u^2=k*f) (htu : t*u=k*e)
    (hz : a*f+c*d-2*b*e=0) : r*u=s*t := by
  have eq : (r*u-s*t)*(r*u-s*t) = 0 := by
    calc
      _ = r^2*u^2+s^2*t^2-2*(r*s)*(t*u) := by grind
      _ = h*k*(a*f+c*d-2*b*e) := by rw [hr, hs, hrs, ht, hu, htu]; grind
      _ = 0 := by rw [hz, Int.mul_zero]
  rcases Int.mul_eq_zero.mp eq with h | h <;> omega

theorem common_direction (a b c d e f : Int)
    (h : a*c=b^2) (k : d*f=e^2) (l : (a+d)*(c+f)=(b+e)^2) :
    a*e=b*d ∧ a*f=b*e ∧ b*e=c*d ∧ b*f=c*e := by
  have z : a*f+c*d-2*b*e=0 := by grind
  exact ⟨parallel a b c d e f a b d e a d (by grind) (by grind) rfl (by grind) (by grind) rfl z,
    parallel a b c d e f a b e f a f (by grind) (by grind) rfl (by grind) (by grind) (by grind) z,
    parallel a b c d e f b c d e c d (by grind) (by grind) (by grind) (by grind) (by grind) rfl z,
    parallel a b c d e f b c e f c f (by grind) (by grind) (by grind) (by grind) (by grind) (by grind) z⟩

theorem plane_height (p B : Nat) (D a b c k : Int)
    (ha : a.natAbs ≤ 2*B) (hb : b.natAbs ≤ 2*B) (hc : c.natAbs ≤ 2*B)
    (he : a*c-b^2=k*D^2) (hk : k ≠ 0) (hp : (p : Int)^2 ∣ k) :
    p^2 * D.natAbs^2 ≤ 8 * B^2 := by
  have h := Int.natAbs_sub_le (a*c) (b^2)
  rw [he, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow] at h
  have hp' : p^2 ≤ k.natAbs := by
    simpa using Nat.le_of_dvd (Int.natAbs_pos.mpr hk) (Int.natAbs_dvd_natAbs.mpr hp)
  have := Nat.mul_le_mul_right (D.natAbs^2) hp'
  have h1 := Nat.mul_le_mul ha hc
  have h2 := Nat.mul_le_mul hb hb
  grind

def graph (p : Nat) (s t a b h : Int) : Point := (a,b,s*a+t*b+p*h)

theorem graph_volume (p : Nat) (s t a b c d e f g h i : Int) :
    det (graph p s t a b c) (graph p s t d e f) (graph p s t g h i) =
      (p : Int) * det (a,b,c) (d,e,f) (g,h,i) := by
  simp [graph,det]
  grind

private theorem cancel_power (p : Nat) (hp : IsPrime p) (k z : Int)
    (h : ¬ (p : Int) ∣ k) (n : Nat) (hz : (p : Int)^n ∣ k*z) :
    (p : Int)^n ∣ z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ,Int.mul_comm] at hz ⊢
    obtain ⟨t,rfl⟩ := (euclid_lemma_int hp
      (Int.dvd_trans (Int.dvd_mul_right _ _) hz)).resolve_left h
    rw [show k*(p*t)=(p : Int)*(k*t) by grind] at hz
    have pn : (p : Int) ≠ 0 := by have := hp.1; omega
    exact Int.mul_dvd_mul_left _ (ih t (Int.dvd_of_mul_dvd_mul_left pn hz))

theorem graph_normal (p : Nat) (hp : IsPrime p) (n : Nat) (s t a b c d e f r u v k : Int)
    (h1 : b*(s*d+t*e+(p : Int)^n*f) - e*(s*a+t*b+(p : Int)^n*c) = k*r)
    (h2 : d*(s*a+t*b+(p : Int)^n*c) - a*(s*d+t*e+(p : Int)^n*f) = k*u)
    (h3 : a*e-b*d = k*v) :
    (p : Int) ∣ k ∨ ((p : Int)^n ∣ r+s*v ∧ (p : Int)^n ∣ u+t*v) := by
  by_cases h : (p : Int) ∣ k
  · exact .inl h
  exact .inr ⟨cancel_power p hp k _ h n ⟨b*f-e*c, by grind⟩,
    cancel_power p hp k _ h n ⟨d*c-a*f, by grind⟩⟩

theorem schur_entry (a b c x y z w h : Int) :
    det (a,b,x) (b,c,y) (z,w,h) =
      (a*c-b^2)*h - form c (-b) a (x,y) (z,w) := by
  simp [det,form]
  grind

theorem residual_plane (p : Nat) (hp : IsPrime p) (a e f h : Int)
    (ha : ¬ (p : Int) ∣ a) :
    ((p : Int)^2 ∣ a*(p*h)-(p*e)*(p*f)) ↔ (p : Int) ∣ h := by
  constructor
  · intro ht
    have h1 : (p : Int)^2 ∣ a*(p*h) := by
      have h2 : (p : Int)^2 ∣ (p*e)*(p*f) := ⟨e*f,by grind⟩
      simpa using Int.dvd_add ht h2
    have h2 := cancel_power p hp a _ ha 2 h1
    rw [show (p : Int)^2=p*p by grind] at h2
    have pn : (p : Int) ≠ 0 := by have := hp.1; omega
    exact Int.dvd_of_mul_dvd_mul_left pn h2
  · rintro ⟨g,rfl⟩
    exact ⟨a*g-e*f, by grind⟩

theorem graph_budget (K m : Nat) :
    K^3*m ≤ K^5+m^3 := by
  by_cases h : m ≤ K^2
  · have := Nat.mul_le_mul_left (K^3) h
    grind
  · have h' := Nat.le_of_not_le h
    have h1 : K ≤ m := Nat.le_trans (by rw [Nat.pow_two]; exact Nat.le_mul_self _) h'
    have := Nat.mul_le_mul (Nat.mul_le_mul h' h1) (Nat.le_refl m)
    grind

theorem tangent_comparison (p Y : Nat) (hY : 1 ≤ Y) :
    p^2*Y^2 ≤ Y^7 + p^3 := by
  by_cases h : p ≤ Y^2
  · have := Nat.mul_le_mul_right (Y^2) (Nat.pow_le_pow_left h 2)
    have h6 := Nat.pow_le_pow_right hY (show 6 ≤ 7 by decide)
    grind
  · have := Nat.mul_le_mul_left (p^2) (Nat.le_of_not_le h)
    grind

end ThirdIntersection.RowSpaces
