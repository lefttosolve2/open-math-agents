import OMAStatements.S_arxiv_1805_12261

-- Problem: The elliptic Casimir connection of a simple Lie algebra
-- Upstream: formal-conjectures statements/arxiv-1805.12261.lean:0 (declaration OMA.S_arxiv_1805_12261.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_arxiv_1805_12261.ProofAd

open OMA.S_arxiv_1805_12261

theorem ad_sum {A ι : Type*} [Ring A] (E : A) (s : Finset ι) (f : ι → A) :
    adjoint E (∑ i ∈ s, f i) = ∑ i ∈ s, adjoint E (f i) := by
  simp only [adjoint, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]

@[simp] theorem ad_zero {A : Type*} [Ring A] (E : A) : adjoint E 0 = 0 := by
  simp [adjoint]

theorem ad_add {A : Type*} [Ring A] (E a b : A) :
    adjoint E (a + b) = adjoint E a + adjoint E b := by
  simp only [adjoint]; noncomm_ring

theorem ad2_mul {A : Type*} [Ring A] (E a b : A) :
    adjoint E (adjoint E (a * b)) =
      adjoint E (adjoint E a) * b + (2 : ℕ) • (adjoint E a * adjoint E b) +
        a * adjoint E (adjoint E b) := by
  simp only [adjoint]; noncomm_ring

theorem ad2_sym {A : Type*} [Ring A] (E a b : A) :
    adjoint E (adjoint E (symmetricProduct a b)) =
      adjoint E (adjoint E a) * b + (2 : ℕ) • (adjoint E a * adjoint E b) +
        a * adjoint E (adjoint E b) +
      (adjoint E (adjoint E b) * a + (2 : ℕ) • (adjoint E b * adjoint E a) +
        b * adjoint E (adjoint E a)) := by
  rw [symmetricProduct, ad_add, ad_add, ad2_mul, ad2_mul]

theorem main' : ∀ {ι L A : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L]
    [Ring A] [Algebra ℂ A] (rootVector : ι → L) (opposite : ι → ι) (h : L)
    (u v : ℕ → L →ₗ[ℂ] A) (E : A),
    (∀ x, v 0 x = u 0 x) →
    (∀ x, adjoint E (v 0 x) = 0) →
    (∀ x, adjoint E (v 1 x) = u 1 x) →
    (∀ x, adjoint E (u 1 x) = 0) →
    (∀ x, adjoint E (adjoint E (v 2 x)) = (2 : ℕ) • u 2 x) →
    ∀ p q : ℕ, p + q = 2 →
      adjoint E (adjoint E (∑ α : ι,
        symmetricProduct (v p ⁅h, rootVector α⁆) (v q ⁅rootVector (opposite α), h⁆))) =
      (2 : ℕ) • ∑ α : ι,
        symmetricProduct (u p ⁅h, rootVector α⁆) (u q ⁅rootVector (opposite α), h⁆) := by
  intro ι L A _ _ _ _ _ rootVector opposite h u v E h0 h0' h1 h1' h2 p q hpq
  rw [ad_sum, ad_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [ad2_sym]
  set x := ⁅h, rootVector α⁆
  set y := ⁅rootVector (opposite α), h⁆
  have hp : p ≤ 2 := by omega
  interval_cases p
  · obtain rfl : q = 2 := by omega
    simp only [h0', h2, ad_zero, zero_mul, mul_zero, smul_zero, add_zero, zero_add,
      mul_smul_comm, smul_mul_assoc]
    simp only [h0, symmetricProduct, smul_add]
  · obtain rfl : q = 1 := by omega
    simp only [h1, h1', zero_mul, mul_zero, add_zero, zero_add]
    simp only [symmetricProduct, smul_add]
  · obtain rfl : q = 0 := by omega
    simp only [h0', h2, ad_zero, zero_mul, mul_zero, smul_zero, add_zero, zero_add,
      mul_smul_comm, smul_mul_assoc]
    simp only [h0, symmetricProduct, smul_add]

end OMA.S_arxiv_1805_12261.ProofAd

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12261.main :=
  OMA.S_arxiv_1805_12261.ProofAd.main'
