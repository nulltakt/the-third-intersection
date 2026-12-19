namespace ThirdIntersection.Char2Genus2IgusaSpecZ

open Lean.Grind

section UniversalGenus2ArtinSchreier

variable {R : Type} [CommRing R]

theorem genus2_char2_singularity_resultant_criterion (h hp f fp y : R)
    (h2 : (2 : R) = 0)
    (hCurve : y ^ 2 + h * y = f)
    (hDy : (2 : R) * y + h = 0)
    (hDx : hp * y - fp = 0) :
    h = 0 ∧ hp ^ 2 * f + fp ^ 2 = 0 := by
  have hh : h = 0 := by
    rw [h2] at hDy; grind
  have hy2 : y ^ 2 = f := by
    rw [hh] at hCurve; grind
  have hsq : hp ^ 2 * y ^ 2 = fp ^ 2 := by
    have : hp * y = fp := by grind
    calc hp ^ 2 * y ^ 2 = (hp * y) ^ 2 := by grind
      _ = fp ^ 2 := by rw [this]
  rw [hy2] at hsq
  refine ⟨hh, ?_⟩
  have h2fp : fp ^ 2 + fp ^ 2 = 0 := by
    calc fp ^ 2 + fp ^ 2 = (2 : R) * fp ^ 2 := by grind
      _ = 0 := by rw [h2]; grind
  rw [hsq]
  exact h2fp

theorem cantor_artin_schreier_reduction_invariant_specZ (u v h f u' q v' : R)
    (hDiv : f - v * h - v ^ 2 = u * u')
    (hMod : v' + v + h = q * u') :
    f - v' * h - v' ^ 2 = u' * (u + q * ((2 : R) * v + h) - q ^ 2 * u') := by
  have hv' : v' = q * u' - v - h := by grind
  rw [hv']
  grind

set_option maxHeartbeats 2000000 in

theorem cantor_artin_schreier_composition_invariant_specZ
    (u1 u2 v1 v2 h f w1 w2 s1 s2 s3 : R)
    (h1 : f - v1 * h - v1 ^ 2 = u1 * w1)
    (h2 : f - v2 * h - v2 ^ 2 = u2 * w2) :
    let d   := s1 * u1 + s2 * u2 + s3 * (v1 + v2 + h)
    let dv3 := s1 * u1 * v2 + s2 * u2 * v1 + s3 * (v1 * v2 + f)
    d ^ 2 * f - d * dv3 * h - dv3 ^ 2 =
      u1 * u2 * (s1 ^ 2 * u1 * w2 + s2 ^ 2 * u2 * w1 - s3 ^ 2 * w1 * w2
                 + s1 * s2 * ((2 : R) * f - h * v1 - h * v2 - (2 : R) * v1 * v2)
                 + s1 * s3 * (h + (2 : R) * v1) * w2
                 + s2 * s3 * (h + (2 : R) * v2) * w1) := by
  dsimp only
  have key :
      (s1 * u1 + s2 * u2 + s3 * (v1 + v2 + h)) ^ 2 * f
      - (s1 * u1 + s2 * u2 + s3 * (v1 + v2 + h)) * (s1 * u1 * v2 + s2 * u2 * v1 + s3 * (v1 * v2 + f)) * h
      - (s1 * u1 * v2 + s2 * u2 * v1 + s3 * (v1 * v2 + f)) ^ 2 =
      s1 ^ 2 * u1 ^ 2 * (f - v2 * h - v2 ^ 2)
      + s2 ^ 2 * u2 ^ 2 * (f - v1 * h - v1 ^ 2)
      - s3 ^ 2 * (f - v1 * h - v1 ^ 2) * (f - v2 * h - v2 ^ 2)
      + s1 * s2 * u1 * u2 * ((2 : R) * f - h * v1 - h * v2 - (2 : R) * v1 * v2)
      + s1 * s3 * u1 * (h + (2 : R) * v1) * (f - v2 * h - v2 ^ 2)
      + s2 * s3 * u2 * (h + (2 : R) * v2) * (f - v1 * h - v1 ^ 2) := by
    grind
  rw [key, h1, h2]
  grind

end UniversalGenus2ArtinSchreier

end ThirdIntersection.Char2Genus2IgusaSpecZ
