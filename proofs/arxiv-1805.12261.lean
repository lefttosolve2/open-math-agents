import OMAStatements.S_arxiv_1805_12261
import Mathlib

theorem OMA.aux_adjoint_sum {ι A : Type*} [Fintype ι] [Ring A] (E : A) (F : ι → A) :
    OMA.S_arxiv_1805_12261.adjoint E (∑ α, F α) =
      ∑ α, OMA.S_arxiv_1805_12261.adjoint E (F α) := by
  simp only [OMA.S_arxiv_1805_12261.adjoint, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_sub_distrib]

theorem OMA.aux_step2 {A : Type*} [Ring A] (E a b : A) :
    OMA.S_arxiv_1805_12261.adjoint E (OMA.S_arxiv_1805_12261.adjoint E
        (OMA.S_arxiv_1805_12261.symmetricProduct a b)) =
      OMA.S_arxiv_1805_12261.symmetricProduct
          (OMA.S_arxiv_1805_12261.adjoint E (OMA.S_arxiv_1805_12261.adjoint E a)) b +
        (2 : ℕ) • OMA.S_arxiv_1805_12261.symmetricProduct
          (OMA.S_arxiv_1805_12261.adjoint E a) (OMA.S_arxiv_1805_12261.adjoint E b) +
        OMA.S_arxiv_1805_12261.symmetricProduct a
          (OMA.S_arxiv_1805_12261.adjoint E (OMA.S_arxiv_1805_12261.adjoint E b)) := by
  simp only [OMA.S_arxiv_1805_12261.adjoint, OMA.S_arxiv_1805_12261.symmetricProduct, two_nsmul]
  noncomm_ring

theorem OMA.aux_adjoint_zero {A : Type*} [Ring A] (E : A) :
    OMA.S_arxiv_1805_12261.adjoint E 0 = 0 := by
  simp [OMA.S_arxiv_1805_12261.adjoint]

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12261.main := by
  intro ι L A _ _ _ _ _ rootVector opposite h u v E h0 hD0 hD1 hDu1 hD2 p q hpq
  rw [OMA.aux_adjoint_sum, OMA.aux_adjoint_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [OMA.aux_step2]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 0) := by omega
  · rw [hD0, hD2, OMA.aux_adjoint_zero, h0]
    simp only [OMA.S_arxiv_1805_12261.symmetricProduct, two_nsmul]
    noncomm_ring
  · rw [hD1, hD1, hDu1, hDu1]
    simp only [OMA.S_arxiv_1805_12261.symmetricProduct, two_nsmul]
    noncomm_ring
  · rw [hD0, hD2, OMA.aux_adjoint_zero, h0]
    simp only [OMA.S_arxiv_1805_12261.symmetricProduct, two_nsmul]
    noncomm_ring
