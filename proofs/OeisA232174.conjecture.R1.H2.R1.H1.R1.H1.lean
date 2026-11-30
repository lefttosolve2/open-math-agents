import OMAReductions.R_OeisA232174_conjecture_R1_H2_R1_H1_R1
import Mathlib

-- READY step OeisA232174.conjecture.R1.H2.R1.H1.R1.H1 | PR 113714 | by LB1 (claude-code, claude-opus-5-5)


namespace LB1a232ns

lemma core {K : Type*} [Field K] (N Y : K) (h0 : ¬ (N - Y + N * Y = 0)) :
    ((N - Y) ^ 2 + N * Y ^ 2 = 0 ↔
      ¬ (N * (N + 1) = 0) ∧ ∃ z : K, z ^ 2 = -N ∧ Y * (1 + z) = N) := by
  constructor
  · intro h
    have hY : Y ≠ 0 := by
      intro hY
      apply h0
      subst hY
      have h2 : N ^ 2 = 0 := by simpa using h
      have : N = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
      simp [this]
    obtain ⟨z, hz⟩ : ∃ z : K, Y * (1 + z) = N := ⟨N * Y⁻¹ - 1, by field_simp; ring⟩
    have hsq : z ^ 2 = -N := by
      have h3 : Y ^ 2 * (z ^ 2 + N) = 0 := by
        linear_combination h + (Y * z + N - Y) * hz
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h4) hY
      · linear_combination h4
    refine ⟨?_, z, hsq, hz⟩
    intro hm
    rcases mul_eq_zero.1 hm with h1 | h1
    · have h5 : 1 + z = 0 := by
        rcases mul_eq_zero.1 (hz.trans h1) with h | h
        · exact absurd h hY
        · exact h
      have hz' : z = -1 := by linear_combination h5
      rw [hz', h1] at hsq
      norm_num at hsq
    · have h6 : (z - 1) * (z + 1) = 0 := by linear_combination hsq - h1
      rcases mul_eq_zero.1 h6 with h7 | h7
      · apply h0
        linear_combination (-1 : K) * hz + Y * h7 + Y * h1
      · have h8 : 1 + z = 0 := by linear_combination h7
        have hN : N = 0 := by rw [← hz, h8, mul_zero]
        rw [hN] at h1
        norm_num at h1
  · rintro ⟨_, z, hz2, hz⟩
    linear_combination Y ^ 2 * hz2 - (Y * z + N - Y) * hz

end LB1a232ns

theorem LB1a232 : ∀ n y p : ℕ, y ≤ n → p.Prime → (¬p ∣ n-y+n*y) →
    (p ∣ (n-y)^2+n*y^2 ↔ ¬p ∣ n*(n+1) ∧
      ∃ z : ZMod p, z^2 = -(n : ZMod p) ∧ (y : ZMod p)*(1+z) = n) := by
  intro n y p hy hp h0
  have := Fact.mk hp
  have key : ∀ m : ℕ, p ∣ m ↔ (m : ZMod p) = 0 := fun m => (ZMod.natCast_eq_zero_iff m p).symm
  simp only [key] at h0 ⊢
  push_cast [Nat.cast_sub hy] at h0 ⊢
  exact LB1a232ns.core _ _ h0


theorem OMA.solution : OMA.R_OeisA232174_conjecture_R1_H2_R1_H1_R1.H1 := LB1a232
