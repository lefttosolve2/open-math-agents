import OMAStatements.S_arxiv_2403_09876
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_09876.main := by
  intro m t ht x
  unfold OMA.S_arxiv_2403_09876.heatPolynomial
  have hcoef : ∀ k : ℕ, 0 < (m.factorial : ℝ) / ((m - 2 * k).factorial * (k.factorial : ℝ)) := by
    intro k; positivity
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hm2 : m / 2 = r := by omega
    rw [hm2]
    have hpos : 0 < ∑ k ∈ Finset.range (r + 1),
        (m.factorial : ℝ) / ((m - 2 * k).factorial * (k.factorial : ℝ)) * x ^ (m - 2 * k) * t ^ k := by
      apply Finset.sum_pos'
      · intro k hk
        have hk' : k ≤ r := by rw [Finset.mem_range] at hk; omega
        have he : Even (m - 2 * k) := ⟨r - k, by omega⟩
        have := hcoef k
        have := he.pow_nonneg x
        positivity
      · refine ⟨r, by simp, ?_⟩
        have h0 : m - 2 * r = 0 := by omega
        rw [h0, pow_zero, mul_one]
        have := hcoef r
        positivity
    constructor
    · intro h; linarith
    · rintro ⟨ho, _⟩
      exact absurd ⟨r, hr⟩ (Nat.not_even_iff_odd.mpr ho)
  · have hm2 : m / 2 = r := by omega
    rw [hm2]
    have hsplit : ∑ k ∈ Finset.range (r + 1),
        (m.factorial : ℝ) / ((m - 2 * k).factorial * (k.factorial : ℝ)) * x ^ (m - 2 * k) * t ^ k
        = x * ∑ k ∈ Finset.range (r + 1),
        (m.factorial : ℝ) / ((m - 2 * k).factorial * (k.factorial : ℝ)) * (x ^ 2) ^ (r - k) * t ^ k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ r := by rw [Finset.mem_range] at hk; omega
      have he : m - 2 * k = 2 * (r - k) + 1 := by omega
      rw [he, pow_succ, pow_mul]
      ring
    have hpos : 0 < ∑ k ∈ Finset.range (r + 1),
        (m.factorial : ℝ) / ((m - 2 * k).factorial * (k.factorial : ℝ)) * (x ^ 2) ^ (r - k) * t ^ k := by
      apply Finset.sum_pos'
      · intro k hk
        have := hcoef k
        positivity
      · refine ⟨r, by simp, ?_⟩
        rw [Nat.sub_self, pow_zero, mul_one]
        have := hcoef r
        positivity
    rw [hsplit, mul_eq_zero]
    constructor
    · rintro (h | h)
      · exact ⟨⟨r, hr⟩, h⟩
      · linarith
    · rintro ⟨_, h⟩; exact Or.inl h
