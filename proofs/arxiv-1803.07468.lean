import OMAStatements.S_arxiv_1803_07468
import Mathlib

open OMA.S_arxiv_1803_07468 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_07468.main := by
  refine ⟨?_, ?_⟩
  · rintro D N K L S hD hDN ⟨hL, hS, hK, h1, h2⟩
    have hL2 : L ^ 2 = 1 := by rcases hL with rfl | rfl <;> norm_num
    refine ⟨?_, ?_, ?_⟩
    · have hX : K * (S ^ 2 * (N - D) - D * (N - 1)) = 0 := by
        rw [h2]
        linear_combination (1 - S ^ 2 - (S + L) * (S * (K - 1) + L)) * h1
          + (-(S * (S * (K - 1) + L))) * hL2
      rcases mul_eq_zero.mp hX with h | h
      · exact absurd h hK
      · linarith
    · by_contra hlt
      have hS1 : S = 1 := by omega
      subst hS1
      rcases hL with rfl | rfl
      · have : K * (D - 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact hK h
        · omega
      · rw [h2] at hDN; nlinarith
    · rw [h2]; linear_combination (S + L) * h1
  · intro D N K L S hD hDN hL hS0 h1 h2
    have hL2 : L ^ 2 = 1 := by rcases hL with rfl | rfl <;> norm_num
    have hS : 0 < S := by
      rcases hS0.lt_or_eq with h | h
      · exact h
      · subst h
        have : D * (N - 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h' | h' <;> omega
    have hSL : S + L ≠ 0 := by
      intro h
      rw [h, mul_zero, mul_zero] at h2
      rcases mul_eq_zero.mp h2.symm with h' | h' <;> omega
    have hK : K ≠ 0 := by
      intro h
      rw [h, zero_mul] at h2
      rcases mul_eq_zero.mp h2.symm with h' | h' <;> omega
    set M := S * (K - 1) + L with hM
    have e1 : (K * D - S * M) * (S + L) = S * (N - (S + L) * M) := by
      linear_combination h2
    have e2 : (N - (S + L) * M) * (S ^ 2 - D) = (S + L) * S * (K * D - S * M) := by
      rw [hM]; linear_combination h1 + D * hL2
    have e3 : D * (N - (S + L) * M) = 0 := by linear_combination (-1) * e2 - S * e1
    have hE2 : N - (S + L) * M = 0 := by
      rcases mul_eq_zero.mp e3 with h | h
      · omega
      · exact h
    have hE1 : K * D - S * M = 0 := by
      rw [hE2, mul_zero] at e1
      rcases mul_eq_zero.mp e1 with h | h
      · exact h
      · exact absurd h hSL
    exact ⟨hL, hS, hK, by linarith, by linarith⟩
