import OMAStatements.S_arxiv_2609_15157

namespace OMA.P_arxiv_2609_15157

theorem solution : type_of% @OMA.S_arxiv_2609_15157.main := by
  intro P γ hP hsum1
  let μ : ℝ := ∑ p ∈ P, (p : ℝ) * γ p ^ 2
  have hv_eq : (∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - μ ^ 2 =
      ∑ p ∈ P, ((p : ℝ) - μ) ^ 2 * γ p ^ 2 := by
    have hexp : ∑ p ∈ P, ((p : ℝ) - μ) ^ 2 * γ p ^ 2 =
        (∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - 2 * μ * (∑ p ∈ P, (p : ℝ) * γ p ^ 2) +
          μ ^ 2 * (∑ p ∈ P, γ p ^ 2) := by
      simp only [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hexp, hsum1]
    dsimp only [μ]
    ring
  change 0 ≤ (∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - μ ^ 2 ∧
    ((∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - μ ^ 2 = 0 ↔ ∃ p, P = {p})
  rw [hv_eq]
  have hnn : ∀ p ∈ P, 0 ≤ ((p : ℝ) - μ) ^ 2 * γ p ^ 2 := fun p _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨Finset.sum_nonneg hnn, ?_⟩
  constructor
  · intro hv0
    have hall0 : ∀ p ∈ P, ((p : ℝ) - μ) ^ 2 * γ p ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hv0
    have hPne : P.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hsum1
    obtain ⟨p₀, hp₀⟩ := hPne
    refine ⟨p₀, Finset.ext fun p => ?_⟩
    simp only [Finset.mem_singleton]
    constructor
    · intro hp
      have hp_eq : (p : ℝ) = μ := by
        have h1 := (mul_eq_zero.mp (hall0 p hp)).resolve_right (hP p hp).2.2.ne'
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
      have hp0_eq : (p₀ : ℝ) = μ := by
        have h1 := (mul_eq_zero.mp (hall0 p₀ hp₀)).resolve_right (hP p₀ hp₀).2.2.ne'
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
      exact Nat.cast_injective (hp_eq.trans hp0_eq.symm)
    · rintro rfl; exact hp₀
  · rintro ⟨p₀, rfl⟩
    have hγ1 : γ p₀ ^ 2 = 1 := by simpa using hsum1
    simp [μ, hγ1]

end OMA.P_arxiv_2609_15157

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_15157.main :=
  OMA.P_arxiv_2609_15157.solution
