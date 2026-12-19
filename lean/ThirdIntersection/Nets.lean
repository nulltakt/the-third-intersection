import ThirdIntersection.QuaternionAndMonodromy

namespace ThirdIntersection.Nets
open Lean.Grind ThirdIntersection.QuaternionAndMonodromy

theorem quartic_square {R : Type} [CommRing R] (x y z : R) :
    4 * h4Quartic x y z =
      (6 * z^2 - (3*x^2 + 8*x*y + 6*y^2))^2 +
      4*x*(x+y)*(x-3*y)*(x+3*y) - (3*x^2 + 8*x*y + 6*y^2)^2 := by
  unfold h4Quartic
  grind

theorem two_fixed_forms :
    (List.range 64).filter (fun a => actTheta6 matSp6EvenBlock shiftEvenBlock a == a) = [25] ∧
    (List.range 64).filter (fun a => actTheta6 matSp6OddBlock shiftOddBlock a == a) = [16] ∧
    arf6 25 = true ∧ arf6 16 = false := by decide

theorem norm_index (r : Nat)
    (a b c d e f g h i j k l m n o p : Int)
    (h0 : (3 : Int)^(r+1) ∣ quatNorm 3 (-1) a e i m)
    (h1 : (3 : Int)^(r+1) ∣ quatNorm 3 (-1) b f j n)
    (h2 : (3 : Int)^(r+1) ∣ quatNorm 3 (-1) c g k o)
    (h3 : (3 : Int)^(r+1) ∣ quatNorm 3 (-1) d h l p) :
    (3 : Int)^(2*r+1) ∣ det4 a b c d e f g h i j k l m n o p := by
  have t := universal_quaternion_norm_sl4_no_integral_orbit
    (u0 := 1) isPrime_3 mod3_sum_sq_anisotropic (by decide)
    0 (-(r : Int)) (by omega) a b c d e f g h i j k l m n o p
  have u : (2 * ((0 : Nat) : Int) - (-(r : Int)) + 1).toNat = r+1 := by omega
  have v : (4 * ((0 : Nat) : Int) - 2 * (-(r : Int)) + 1).toNat = 2*r+1 := by omega
  rw [u, v] at t
  exact t (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)

theorem two_minors {R : Type} [CommRing R] (t u v d e : R) :
    e^4 + u*v*e^2 - d^2*v^2 =
      v^2 * (t*(t+u)-d^2) - (v*t + e^2 + u*v)*(v*t-e^2) := by grind

end ThirdIntersection.Nets
