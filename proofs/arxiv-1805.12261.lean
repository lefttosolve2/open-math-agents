import OMAStatements.S_arxiv_1805_12261

namespace OMA.P_arxiv_1805_12261

open OMA.S_arxiv_1805_12261
open scoped BigOperators

private lemma adjoint_add {A : Type*} [Ring A] (E a b : A) :
    adjoint E (a + b) = adjoint E a + adjoint E b := by
  unfold adjoint
  noncomm_ring

private lemma adjoint_sum {ι A : Type*} [Ring A] (s : Finset ι) (E : A) (f : ι → A) :
    adjoint E (∑ i ∈ s, f i) = ∑ i ∈ s, adjoint E (f i) := by
  unfold adjoint
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

private lemma adjoint_mul {A : Type*} [Ring A] (E a b : A) :
    adjoint E (a * b) = adjoint E a * b + a * adjoint E b := by
  unfold adjoint
  noncomm_ring

private lemma adjoint_sq_mul {A : Type*} [Ring A] (E a b : A) :
    adjoint E (adjoint E (a * b)) =
      adjoint E (adjoint E a) * b + (2 : ℕ) • (adjoint E a * adjoint E b) +
        a * adjoint E (adjoint E b) := by
  rw [adjoint_mul, adjoint_add, adjoint_mul, adjoint_mul, two_nsmul]
  abel

private lemma adjoint_sq_sym {A : Type*} [Ring A] (E a b : A) :
    adjoint E (adjoint E (symmetricProduct a b)) =
      symmetricProduct (adjoint E (adjoint E a)) b +
      (2 : ℕ) • symmetricProduct (adjoint E a) (adjoint E b) +
      symmetricProduct a (adjoint E (adjoint E b)) := by
  unfold symmetricProduct
  rw [adjoint_add, adjoint_add, adjoint_sq_mul, adjoint_sq_mul, smul_add]
  abel

theorem solution : type_of% @OMA.S_arxiv_1805_12261.main := by
  intro ι L A _ _ _ _ _ rootVector opposite h u v E hv0 hE0 hE1 hu1 hE2 p q hpq
  rw [adjoint_sum, adjoint_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  set x := ⁅h, rootVector α⁆
  set y := ⁅rootVector (opposite α), h⁆
  have hcase : (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 0) := by omega
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [adjoint_sq_sym, hE0 x, hE2 y, hv0 x]
    have h0 : adjoint E (0 : A) = 0 := by simp [adjoint]
    rw [h0]
    simp only [symmetricProduct, two_nsmul, add_mul, mul_add, zero_mul, mul_zero,
      zero_add, add_zero, smul_zero]
    abel
  · rw [adjoint_sq_sym, hE1 x, hE1 y, hu1 x, hu1 y]
    simp only [symmetricProduct, zero_mul, mul_zero, zero_add, add_zero]
  · rw [adjoint_sq_sym, hE2 x, hE0 y, hv0 y]
    have h0 : adjoint E (0 : A) = 0 := by simp [adjoint]
    rw [h0]
    simp only [symmetricProduct, two_nsmul, add_mul, mul_add, zero_mul, mul_zero,
      add_zero, smul_zero]
    abel

end OMA.P_arxiv_1805_12261

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12261.main :=
  OMA.P_arxiv_1805_12261.solution
