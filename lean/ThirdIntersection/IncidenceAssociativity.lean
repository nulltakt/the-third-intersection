import ThirdIntersection.CayleyBacharachSpecZ

open ThirdIntersection.GeneralCubicSpecZ ThirdIntersection.UniversalSpecZ ThirdIntersection.CayleyBacharachSpecZ

theorem ThirdIntersection.incidence_associativity :
    char0ExactSyzygyCheck = true ∧
    char3Exhaustive343AssocCheck = true ∧
    char2NonFlex216AssocCheck = true ∧
    char17NonFlex216AssocCheck = true ∧
    (∀ {R : Type} [CRing R] [IsDomain R]
      (F : Cubic10 R) (O A B C : Pt3 R), SmoothCubic F →
      cEval F O = 0 → O ≠ ptZero →
      cEval F A = 0 → A ≠ ptZero →
      cEval F B = 0 → B ≠ ptZero →
      cEval F C = 0 → C ≠ ptZero →
      CBNonDegenerate F O A B C →
      projEq (addO F O (addO F O A B) C) (addO F O A (addO F O B C))) ∧
    (∀ {R : Type} [CRing R] [IsDomain R]
      (F : Cubic10 R) (O A B C T : Pt3 R), SmoothCubic F →
      cEval F O = 0 → O ≠ ptZero →
      cEval F A = 0 → A ≠ ptZero →
      cEval F B = 0 → B ≠ ptZero →
      cEval F C = 0 → C ≠ ptZero →
      cEval F T = 0 → T ≠ ptZero →
      CBNonDegenerate F O T A B →
      CBNonDegenerate F O (addO F O T A) B C →
      CBNonDegenerate F O T (addO F O A B) C →
      CBNonDegenerate F O T A (addO F O B C) →
      projEq (addO F O (addO F O A B) C) (addO F O A (addO F O B C))) := by
  have checks := finite_incidence_checks
  refine ⟨checks.1, checks.2.1, checks.2.2.1, checks.2.2.2, ?_, ?_⟩
  · intro R _ _ F O A B C hSm hO hOne hA hAne hB hBne hC hCne hCB
    exact cubic10_cayley_bacharach_nonflex_associativity_specZ F O A B C hSm hO hOne hA hAne hB hBne hC hCne hCB
  · intro R _ _ F O A B C T hSm hO hOne hA hAne hB hBne hC hCne hT hTne h1 h2 h3 h4
    exact cubic10_T_translation_bootstrap_specZ F O A B C T hSm hO hOne hA hAne hB hBne hC hCne hT hTne h1 h2 h3 h4
