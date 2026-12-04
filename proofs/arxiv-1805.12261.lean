import OMAStatements.S_arxiv_1805_12261

open OMA.S_arxiv_1805_12261

namespace Arx180512261Proof

variable {A : Type*} [Ring A]

lemma ad_mul (e a b : A) : adjoint e (a * b) = adjoint e a * b + a * adjoint e b := by
  unfold adjoint; noncomm_ring

lemma ad_add (e a b : A) : adjoint e (a + b) = adjoint e a + adjoint e b := by
  unfold adjoint; noncomm_ring

lemma ad_sum {ι : Type*} (s : Finset ι) (e : A) (f : ι → A) :
    adjoint e (∑ i ∈ s, f i) = ∑ i ∈ s, adjoint e (f i) := by
  unfold adjoint
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

lemma ad_nsmul (e a : A) (n : ℕ) : adjoint e (n • a) = n • adjoint e a := by
  unfold adjoint; rw [smul_sub, mul_smul_comm, smul_mul_assoc]

lemma ad2_mul (e a b : A) : adjoint e (adjoint e (a * b)) =
    adjoint e (adjoint e a) * b + 2 • (adjoint e a * adjoint e b) + a * adjoint e (adjoint e b) := by
  rw [ad_mul, ad_add, ad_mul, ad_mul]
  rw [two_smul]; abel

lemma ad2_sym (e a b : A) : adjoint e (adjoint e (symmetricProduct a b)) =
    symmetricProduct (adjoint e (adjoint e a)) b + 2 • symmetricProduct (adjoint e a) (adjoint e b)
      + symmetricProduct a (adjoint e (adjoint e b)) := by
  unfold symmetricProduct
  rw [ad_add, ad_add, ad2_mul, ad2_mul, smul_add]
  abel

lemma ad_zero' (e : A) : adjoint e (0 : A) = 0 := by unfold adjoint; simp

lemma sym_zero_l (a : A) : symmetricProduct (0 : A) a = 0 := by unfold symmetricProduct; simp

lemma sym_zero_r (a : A) : symmetricProduct a (0 : A) = 0 := by unfold symmetricProduct; simp

lemma sym_nsmul_l (n : ℕ) (a b : A) : symmetricProduct (n • a) b = n • symmetricProduct a b := by
  unfold symmetricProduct; rw [smul_add, smul_mul_assoc, mul_smul_comm]

lemma sym_nsmul_r (n : ℕ) (a b : A) : symmetricProduct a (n • b) = n • symmetricProduct a b := by
  unfold symmetricProduct; rw [smul_add, smul_mul_assoc, mul_smul_comm]

end Arx180512261Proof

open Arx180512261Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12261.main := by
  intro ι L A _ _ _ _ _ rootVector opposite h u v E h0 h0' h1 h1' h2 p q hpq
  have hu0 : ∀ x, adjoint E (u 0 x) = 0 := fun x => by rw [← h0]; exact h0' x
  rw [ad_sum, ad_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro α _
  rw [ad2_sym]
  have hpq' : (p = 0 ∧ q = 2) ∨ (p = 1 ∧ q = 1) ∨ (p = 2 ∧ q = 0) := by omega
  rcases hpq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [h0', hu0, h2, ad_zero', sym_zero_l, sym_nsmul_r, smul_zero, zero_add, h0]
  · simp only [h1, h1', sym_zero_l, sym_zero_r, add_zero, zero_add]
  · simp only [h0', hu0, h2, ad_zero', sym_zero_r, sym_nsmul_l, smul_zero, add_zero, h0]
