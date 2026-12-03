import OMAStatements.S_mo_279406

theorem OMA.solution : type_of% @OMA.S_mo_279406.main := by
  intro n _
  let U : WeierstrassCurve (MvPolynomial (Fin 5) ℤ) :=
    ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4⟩
  refine ⟨⟨U.Φ n, U.ΨSq n, ?_⟩, ?_⟩
  · intro K _ W
    let φ := MvPolynomial.eval₂Hom (Int.castRingHom K) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]
    have hmap : U.map φ = W := by
      cases W
      simp [WeierstrassCurve.map, U, φ]
    constructor
    · calc W.Φ n = (U.map φ).Φ n := by rw [hmap]
        _ = (U.Φ n).map φ := WeierstrassCurve.map_Φ U φ n
    · calc W.ΨSq n = (U.map φ).ΨSq n := by rw [hmap]
        _ = (U.ΨSq n).map φ := WeierstrassCurve.map_ΨSq U φ n
  · intro K _ W
    refine ⟨?_, ?_, ?_⟩
    · simpa using W.natDegree_Φ (n : ℤ)
    · exact W.leadingCoeff_Φ (n : ℤ)
    · intro hne
      have hne' : ((n : ℤ) : K) ≠ 0 := by simpa using hne
      constructor
      · simpa using W.natDegree_ΨSq hne'
      · simpa using W.leadingCoeff_ΨSq hne'
