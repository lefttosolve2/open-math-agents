import OMAStatements.S_arxiv_2202_08565

open MvPolynomial

namespace OMA.X_arxiv_2202_08565
open OMA.S_arxiv_2202_08565

theorem exists_le_degree {σ : Type*} (e : σ →₀ ℕ) : ∀ d, d ≤ e.degree → ∃ a ≤ e, a.degree = d := by
  intro d
  induction d with
  | zero => intro _; exact ⟨0, fun _ => Nat.zero_le _, by simp⟩
  | succ d ih =>
    intro hd
    obtain ⟨a, hae, had⟩ := ih (by omega)
    have : ∃ i, a i < e i := by
      by_contra h
      push Not at h
      have : e = a := le_antisymm (fun i => h i) hae
      rw [this] at hd; omega
    obtain ⟨i, hi⟩ := this
    refine ⟨a + Finsupp.single i 1, ?_, by rw [map_add, had, Finsupp.degree_single]⟩
    intro j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Ne.symm hj]; exact hae j

theorem mono_mem {K : Type*} [Field K] (n d : ℕ) :
    ∀ t (e : Fin (n+1) →₀ ℕ), e.degree = t * d →
      ∃ q ∈ homogeneousSubmodule (VeroneseVariables n d) K t, substitution K n d q = monomial e 1 := by
  intro t
  induction t with
  | zero =>
    intro e he
    simp only [zero_mul, Finsupp.degree_eq_zero_iff] at he
    subst he
    exact ⟨1, (mem_homogeneousSubmodule _ _).2 (isHomogeneous_one _ _), by simp⟩
  | succ t ih =>
    intro e he
    obtain ⟨a, hae, had⟩ := exists_le_degree e d (by rw [he]; nlinarith)
    have hdeg : (e - a).degree = t * d := by
      have h1 : e = a + (e - a) := (add_tsub_cancel_of_le hae).symm
      have h2 := congrArg Finsupp.degree h1
      rw [map_add, had, he] at h2
      linarith
    obtain ⟨q, hq, hqe⟩ := ih (e - a) hdeg
    refine ⟨X ⟨a, had⟩ * q, ?_, ?_⟩
    · rw [mem_homogeneousSubmodule] at hq ⊢
      have := (isHomogeneous_X K (⟨a, had⟩ : VeroneseVariables n d)).mul hq
      exact (show 1 + t = t + 1 by omega) ▸ this
    · rw [map_mul, hqe]
      simp only [substitution, aeval_X]
      rw [monomial_mul, one_mul, add_tsub_cancel_of_le hae]

end OMA.X_arxiv_2202_08565

open OMA.S_arxiv_2202_08565 OMA.X_arxiv_2202_08565 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08565.main := by
  intro K _ _ _ n d _ _ t
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    intro p hp
    rw [Submodule.mem_comap, mem_homogeneousSubmodule] at *
    have := hp.aeval (fun a : VeroneseVariables n d => monomial a.val (1 : K))
      (fun a => isHomogeneous_monomial 1 a.prop)
    rw [mul_comm] at this
    exact this
  · intro p hp
    rw [mem_homogeneousSubmodule] at hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun e he => ?_
    have hdeg : e.degree = t * d := by
      have := hp (mem_support_iff.1 he)
      rwa [Finsupp.degree_eq_weight_one]
    obtain ⟨q, hq, hqe⟩ := mono_mem (K := K) n d t e hdeg
    have : monomial e (coeff e p) = coeff e p • monomial e (1 : K) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ ⟨q, hq, hqe⟩
