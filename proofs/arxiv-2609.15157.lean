import OMAStatements.S_arxiv_2609_15157
import Mathlib

/-!
With weights `w p = γ p ^ 2` of total mass one and mean `B`, the quantity is the variance
`∑ w p * (p - B) ^ 2`. It is nonnegative, and since all weights are positive it vanishes exactly
when every `p` in `P` equals `B`, that is when `P` is a singleton.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_15157.main := by
  intro P γ hP hsum
  dsimp only
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ∑ r ∈ P, (r : ℝ) * γ r ^ 2 := ⟨_, rfl⟩
  rw [← hB]
  have hv : (∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - B ^ 2 =
      ∑ p ∈ P, γ p ^ 2 * ((p : ℝ) - B) ^ 2 := by
    have e : ∀ p ∈ P, γ p ^ 2 * ((p : ℝ) - B) ^ 2 =
        (p : ℝ) ^ 2 * γ p ^ 2 - 2 * B * ((p : ℝ) * γ p ^ 2) + B ^ 2 * γ p ^ 2 := by
      intro p _
      ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum, ← hB]
    ring
  rw [hv]
  have hnn : ∀ p ∈ P, 0 ≤ γ p ^ 2 * ((p : ℝ) - B) ^ 2 :=
    fun p _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨Finset.sum_nonneg hnn, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h0
    have hne : P.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      rw [hem, Finset.sum_empty] at hsum
      exact zero_ne_one hsum
    obtain ⟨p0, hp0⟩ := hne
    have hall : ∀ p ∈ P, (p : ℝ) = B := by
      intro p hp
      have h2 := (hP p hp).2.2
      have h3 : ((p : ℝ) - B) ^ 2 = 0 := by
        rcases mul_eq_zero.mp (h0 p hp) with h | h
        · exact absurd h h2.ne'
        · exact h
      have h4 := (pow_eq_zero_iff two_ne_zero).mp h3
      linarith
    refine ⟨p0, Finset.eq_singleton_iff_unique_mem.mpr ⟨hp0, fun p hp => ?_⟩⟩
    have h5 : (p : ℝ) = (p0 : ℝ) := (hall p hp).trans (hall p0 hp0).symm
    exact_mod_cast h5
  · rintro ⟨p0, rfl⟩ p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    rw [Finset.sum_singleton] at hsum hB
    rw [hB, hsum]
    ring
