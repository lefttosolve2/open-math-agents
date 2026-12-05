import OMAStatements.S_arxiv_2402_05108
import Mathlib

/-!
(→): take determinants; every elementary factor has determinant one and the first factor has
determinant τ. (←): with τ = 1, explicit parameters make the product the identity.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_05108.main := by
  intro τ τhat _ _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs⟩
    have h2 := congrArg Matrix.det hs
    simp only [OMA.S_arxiv_2402_05108.rankThreeProduct, Matrix.det_mul, Matrix.det_one] at h2
    simpa [Matrix.det_fin_three] using h2
  · rintro rfl
    refine ⟨![1, -1, 0, -1, 0, -1, 1, 0, 1, 0], ?_⟩
    simp [OMA.S_arxiv_2402_05108.rankThreeProduct, Matrix.one_fin_three]
  · rintro ⟨t, ht⟩
    have h2 := congrArg Matrix.det ht
    simp only [OMA.S_arxiv_2402_05108.rankTwoProduct, Matrix.det_mul, Matrix.det_one] at h2
    simpa [Matrix.det_fin_two] using h2
  · rintro rfl
    refine ⟨![1, -1, 1, 0, 0], ?_⟩
    simp [OMA.S_arxiv_2402_05108.rankTwoProduct, Matrix.one_fin_two]
