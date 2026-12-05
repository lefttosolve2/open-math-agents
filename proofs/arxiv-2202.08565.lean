import OMAStatements.S_arxiv_2202_08565
import Mathlib

open MvPolynomial OMA.S_arxiv_2202_08565 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08565.main := by
  intro K _ _ _ n d _ _ t
  have hmon : ∀ s : ℕ, ∀ c : Fin (n + 1) →₀ ℕ, c.degree = s * d →
      ∃ q : MvPolynomial (VeroneseVariables n d) K,
        q.IsHomogeneous s ∧ substitution K n d q = monomial c 1 := by
    intro s
    induction s with
    | zero =>
      intro c hc
      rw [zero_mul, Finsupp.degree_eq_zero_iff] at hc
      subst hc
      refine ⟨1, isHomogeneous_one _ _, ?_⟩
      rw [map_one]; rfl
    | succ s ih =>
      intro c hc
      obtain ⟨b, hbc, hb⟩ := Finsupp.exists_le_degree_eq c d (by
        rw [hc, Nat.succ_mul]; exact Nat.le_add_left _ _)
      obtain ⟨c', rfl⟩ := le_iff_exists_add.mp hbc
      have hc' : c'.degree = s * d := by
        rw [map_add, hb, Nat.succ_mul] at hc
        linarith
      obtain ⟨q', hq', hq'eq⟩ := ih c' hc'
      refine ⟨X ⟨b, hb⟩ * q', ?_, ?_⟩
      · have h1 := (isHomogeneous_X K (⟨b, hb⟩ : VeroneseVariables n d)).mul hq'
        rwa [add_comm 1 s] at h1
      · rw [map_mul, hq'eq]
        have h2 : substitution K n d (X ⟨b, hb⟩) = monomial b 1 := by simp [substitution]
        rw [h2, monomial_mul, one_mul]
  apply le_antisymm
  · rintro _ ⟨q, hq, rfl⟩
    have h3 := IsHomogeneous.aeval (S := K) hq
      (fun a : VeroneseVariables n d => monomial a.val (1:K)) (n := d)
      (fun a => isHomogeneous_monomial _ a.property)
    rw [mul_comm] at h3
    exact h3
  · intro p hp
    rw [← support_sum_monomial_coeff p]
    apply Submodule.sum_mem
    intro c hc
    have hdeg : c.degree = t * d := by
      by_contra h
      exact (mem_support_iff.mp hc) (IsHomogeneous.coeff_eq_zero hp h)
    obtain ⟨q, hq, hqeq⟩ := hmon t c hdeg
    have h4 : monomial c (coeff c p) = coeff c p • (substitution K n d q) := by
      rw [hqeq, smul_monomial, smul_eq_mul, mul_one]
    rw [h4]
    exact Submodule.smul_mem _ _ ⟨q, hq, rfl⟩
