import OMAStatements.S_arxiv_2609_15157
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_15157.main := by
  intro P γ hP hsum
  intro v
  have hvdef : v = (∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - (∑ p ∈ P, (p : ℝ) * γ p ^ 2) ^ 2 := rfl
  clear_value v
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = ∑ p ∈ P, (p : ℝ) * γ p ^ 2 := ⟨_, rfl⟩
  have hv : v = ∑ p ∈ P, γ p ^ 2 * ((p : ℝ) - μ) ^ 2 := by
    have e : ∀ p ∈ P, γ p ^ 2 * ((p : ℝ) - μ) ^ 2 =
        (p : ℝ) ^ 2 * γ p ^ 2 - 2 * μ * ((p : ℝ) * γ p ^ 2) + μ ^ 2 * γ p ^ 2 := by
      intro p _; ring
    rw [hvdef, Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum, ← hμ]
    ring
  have hterm : ∀ p ∈ P, 0 ≤ γ p ^ 2 * ((p : ℝ) - μ) ^ 2 :=
    fun p _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨by rw [hv]; exact Finset.sum_nonneg hterm, ?_⟩
  constructor
  · intro h0
    rw [hv] at h0
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h0
    have hmu : ∀ p ∈ P, (p : ℝ) = μ := by
      intro p hp
      have h1 := hz p hp
      have h2 : 0 < γ p ^ 2 := (hP p hp).2.2
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h h2.ne'
      · have h3 := (pow_eq_zero_iff (two_ne_zero)).1 h
        linarith
    have hne : P.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      rw [hE] at hsum
      simp at hsum
    obtain ⟨p0, hp0⟩ := hne
    refine ⟨p0, ?_⟩
    ext p
    simp only [Finset.mem_singleton]
    constructor
    · intro hp
      have h4 : (p : ℝ) = (p0 : ℝ) := by rw [hmu p hp, hmu p0 hp0]
      exact_mod_cast h4
    · rintro rfl; exact hp0
  · rintro ⟨p, rfl⟩
    rw [Finset.sum_singleton] at hsum
    rw [hvdef, Finset.sum_singleton, Finset.sum_singleton, hsum]
    ring
