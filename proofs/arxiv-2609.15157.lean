import OMAStatements.S_arxiv_2609_15157
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_15157.main := by
  intro P γ hP hsum
  set μ : ℝ := ∑ p ∈ P, (p : ℝ) * γ p ^ 2
  have hv_eq : (∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - μ ^ 2 =
      ∑ p ∈ P, ((p : ℝ) - μ) ^ 2 * γ p ^ 2 := by
    symm
    calc ∑ p ∈ P, ((p : ℝ) - μ) ^ 2 * γ p ^ 2
        = ∑ p ∈ P, ((p : ℝ) ^ 2 * γ p ^ 2 - 2 * μ * ((p : ℝ) * γ p ^ 2) +
            μ ^ 2 * γ p ^ 2) := Finset.sum_congr rfl fun p _ => by ring
      _ = (∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - 2 * μ * (∑ p ∈ P, (p : ℝ) * γ p ^ 2) +
            μ ^ 2 * (∑ p ∈ P, γ p ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - μ ^ 2 := by rw [hsum]; ring
  change 0 ≤ (∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - μ ^ 2 ∧
    ((∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - μ ^ 2 = 0 ↔ ∃ p, P = {p})
  rw [hv_eq]
  have hnonneg : ∀ p ∈ P, 0 ≤ ((p : ℝ) - μ) ^ 2 * γ p ^ 2 := fun p _ => by positivity
  refine ⟨Finset.sum_nonneg hnonneg, ?_⟩
  constructor
  · intro hzero
    have hPne : P.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hsum
    obtain ⟨p₀, hp₀⟩ := hPne
    refine ⟨p₀, Finset.ext fun p => ?_⟩
    simp only [Finset.mem_singleton]
    constructor
    · intro hp
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
      have h1 : ((p : ℝ) - μ) ^ 2 * γ p ^ 2 = 0 := hall p hp
      have h2 : ((p₀ : ℝ) - μ) ^ 2 * γ p₀ ^ 2 = 0 := hall p₀ hp₀
      have hp_eq : (p : ℝ) = μ := by
        rcases mul_eq_zero.mp h1 with h | h
        · linarith [sq_eq_zero_iff.mp h]
        · linarith [(hP p hp).2.2]
      have hp₀_eq : (p₀ : ℝ) = μ := by
        rcases mul_eq_zero.mp h2 with h | h
        · linarith [sq_eq_zero_iff.mp h]
        · linarith [(hP p₀ hp₀).2.2]
      exact_mod_cast hp_eq.trans hp₀_eq.symm
    · rintro rfl
      exact hp₀
  · rintro ⟨p₀, rfl⟩
    simp only [Finset.sum_singleton] at hsum ⊢
    have hμ : μ = (p₀ : ℝ) := by
      simp [μ, hsum]
    rw [hμ]
    simp
