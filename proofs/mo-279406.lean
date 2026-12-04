import OMAStatements.S_mo_279406
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_279406.main := by
  intro n hn
  refine ⟨⟨(⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4⟩ :
        WeierstrassCurve (MvPolynomial (Fin 5) ℤ)).Φ n,
      (⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4⟩ :
        WeierstrassCurve (MvPolynomial (Fin 5) ℤ)).ΨSq n, fun K _ W => ?_⟩, fun K _ W => ?_⟩
  · have hW : (⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4⟩ :
        WeierstrassCurve (MvPolynomial (Fin 5) ℤ)).map
        (MvPolynomial.eval₂Hom (Int.castRingHom K) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]) = W := by
      ext <;> simp [WeierstrassCurve.map]
    rw [← WeierstrassCurve.map_Φ, ← WeierstrassCurve.map_ΨSq, hW]
    exact ⟨rfl, rfl⟩
  · refine ⟨?_, ?_, fun h => ⟨?_, ?_⟩⟩
    · simpa using W.natDegree_Φ (n : ℤ)
    · exact W.leadingCoeff_Φ (n : ℤ)
    · have h' : ((n : ℤ) : K) ≠ 0 := by simpa using h
      simpa using W.natDegree_ΨSq h'
    · have h' : ((n : ℤ) : K) ≠ 0 := by simpa using h
      simpa using W.leadingCoeff_ΨSq h'
