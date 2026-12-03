import OMAStatements.S_arxiv_1805_12261

open OMA.S_arxiv_1805_12261 Finset

namespace OMA.X_arxiv_1805_12261

lemma prod_rule {A : Type*} [Ring A] (e a b : A) :
    adjoint e (symmetricProduct a b) =
      symmetricProduct (adjoint e a) b + symmetricProduct a (adjoint e b) := by
  unfold adjoint symmetricProduct
  noncomm_ring

lemma sum_rule {ι A : Type*} [Ring A] (e : A) (s : Finset ι) (f : ι → A) :
    adjoint e (∑ i ∈ s, f i) = ∑ i ∈ s, adjoint e (f i) := by
  simp [adjoint,mul_sum,sum_mul,sum_sub_distrib]

end OMA.X_arxiv_1805_12261

open OMA.X_arxiv_1805_12261

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12261.main := by
  intro ι L A _ _ _ _ _ rv op h u v E h0 h1 h2 h3 h4 p q hpq
  rw [sum_rule,sum_rule,smul_sum]
  apply sum_congr rfl
  intro α _
  let x := ⁅h, rv α⁆
  let y := ⁅rv (op α), h⁆
  change adjoint E (adjoint E (symmetricProduct (v p x) (v q y))) =
    (2 : ℕ) • symmetricProduct (u p x) (u q y)
  have hadd (a b : A) : adjoint E (a+b) = adjoint E a + adjoint E b := by
    unfold adjoint
    noncomm_ring
  have hz (a : L) : adjoint E (u 0 a) = 0 := by rw [← h0]; exact h1 a
  have cases : (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 0) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [prod_rule,hadd,h1,hz,h2,h3,h4,show adjoint E 0 = 0 by simp [adjoint],h0] <;>
    simp [symmetricProduct,two_nsmul] <;> noncomm_ring
