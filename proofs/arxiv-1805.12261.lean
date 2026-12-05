import OMAStatements.S_arxiv_1805_12261

open OMA.S_arxiv_1805_12261

namespace OMA.P_arxiv_1805_12261
theorem adj_sum {ι A : Type*} [Ring A] (E : A) (s : Finset ι) (f : ι → A) :
    adjoint E (∑ i ∈ s, f i) = ∑ i ∈ s, adjoint E (f i) := by
  simp [adjoint, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

theorem term {A : Type*} [Ring A] (E a b : A) :
    adjoint E (adjoint E (symmetricProduct a b)) =
      symmetricProduct (adjoint E (adjoint E a)) b +
      (symmetricProduct (adjoint E a) (adjoint E b) +
        symmetricProduct (adjoint E a) (adjoint E b)) +
      symmetricProduct a (adjoint E (adjoint E b)) := by
  unfold adjoint symmetricProduct
  noncomm_ring
end OMA.P_arxiv_1805_12261

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12261.main := by
  intro ι L A _ _ _ _ _ rootVector opposite h u v E h0 h1 h2 h3 h4 p q hpq
  have z : adjoint E (0 : A) = 0 := by simp [adjoint]
  have h1' : ∀ x, adjoint E (u 0 x) = 0 := fun x => by rw [← h0, h1]
  rw [OMA.P_arxiv_1805_12261.adj_sum, OMA.P_arxiv_1805_12261.adj_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [OMA.P_arxiv_1805_12261.term]
  have hp : p ≤ 2 := by omega
  interval_cases p
  · obtain rfl : q = 2 := by omega
    simp only [h0, h1', h4, z]
    unfold symmetricProduct
    noncomm_ring
  · obtain rfl : q = 1 := by omega
    simp only [h2, h3]
    unfold symmetricProduct
    noncomm_ring
  · obtain rfl : q = 0 := by omega
    simp only [h0, h1', h4, z]
    unfold symmetricProduct
    noncomm_ring
