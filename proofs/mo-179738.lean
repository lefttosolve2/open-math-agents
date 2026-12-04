import OMAStatements.S_mo_179738
import Mathlib

open OMA.S_mo_179738 in
theorem OMA.solution : type_of% @OMA.S_mo_179738.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      unfold plateau
      split_ifs <;> linarith
    · norm_num [plateau]
    · norm_num [plateau]
  · intro a b c d e f h h'
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨g1, g2, g3, g4⟩ := h'
    refine ⟨⟨mul_nonneg h1 g1, mul_le_mul h2 g2 g1 (by linarith),
      mul_le_mul h3 g3 (by linarith) (by linarith), ?_⟩, ?_⟩
    · nlinarith [mul_le_mul h4 g4 (by linarith) (by norm_num : (0:ℝ) ≤ 1)]
    · intro x
      unfold plateau
      split_ifs <;> ring
  · intro a b c h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
    intro x
    unfold plateau
    split_ifs <;> first | (exfalso; linarith) | ring
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ hpq
    simp only at hpq
    have e1 := congrFun hpq (3/10)
    have e2 := congrFun hpq (1/2)
    have e3 := congrFun hpq (7/10)
    norm_num [plateau] at e1 e2 e3
    rw [e1, e2, e3]
