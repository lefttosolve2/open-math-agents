import OMAStatements.S_mo_286515
import Mathlib

open Set

lemma root_between {f : ℝ → ℝ} (hf : Continuous f) (h1 : f 1 < 0) (h2 : 0 < f 2) :
    ∃ x : ℝ, 1 < x ∧ x < 2 ∧ f x = 0 := by
  have hi : (0 : ℝ) ∈ Icc (f 1) (f 2) := ⟨le_of_lt h1, le_of_lt h2⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ 2 by norm_num) hf.continuousOn hi
  have hzero : f x = 0 := hfx
  have hx1 : 1 < x := by
    rcases hx with ⟨hx1, hx2⟩
    by_contra hn
    have hle : x ≤ 1 := le_of_not_gt hn
    have heq : x = 1 := by linarith
    rw [heq] at hzero
    linarith
  have hx2 : x < 2 := by
    rcases hx with ⟨hx1, hx2⟩
    by_contra hn
    have hge : 2 ≤ x := le_of_not_gt hn
    have heq : x = 2 := by linarith
    rw [heq] at hzero
    linarith
  exact ⟨x, hx1, hx2, hzero⟩

theorem OMA.solution : type_of% @OMA.S_mo_286515.main := by
  intro k
  constructor
  · let f : ℝ → ℝ := fun x => x ^ (k + 3) - 2 * x ^ (k + 2) + x - 1
    have hf : Continuous f := by fun_prop
    have h1 : f 1 < 0 := by dsimp [f]; norm_num
    have h2 : 0 < f 2 := by
      dsimp [f]
      nlinarith [show (2 : ℝ) ^ (k + 3) = 2 * 2 ^ (k + 2) by ring]
    obtain ⟨x, hx1, hx2, hx⟩ := root_between hf h1 h2
    exact ⟨x, hx1, hx2, hx⟩
  · let f : ℝ → ℝ := fun x => x ^ (k + 4) - 2 * x ^ (k + 3) + x ^ (k + 2) - 1
    have hf : Continuous f := by fun_prop
    have h1 : f 1 < 0 := by dsimp [f]; norm_num
    have h2 : 0 < f 2 := by
      dsimp [f]
      have hp : (1 : ℝ) < 2 ^ (k + 2) := by
        have hpow : (1 : ℝ) < 2 ^ (k + 2) := by
          apply one_lt_pow₀
          · norm_num
          · omega
        exact hpow
      rw [show (2 : ℝ) ^ (k + 4) = 4 * 2 ^ (k + 2) by ring,
          show (2 : ℝ) ^ (k + 3) = 2 * 2 ^ (k + 2) by ring]
      nlinarith
    obtain ⟨x, hx1, hx2, hx⟩ := root_between hf h1 h2
    exact ⟨x, hx1, hx2, hx⟩
