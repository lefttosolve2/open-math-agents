import OMAStatements.S_mo_239529
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_239529.main := by
  refine ⟨fun t => ?_, ?_, fun t s w h0 h1 => ?_⟩
  · simp only [OMA.S_mo_239529.f]; nlinarith [sq_nonneg (t-1/2)]
  · simp only [OMA.S_mo_239529.f]; norm_num
  · simp only [OMA.S_mo_239529.f]; nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (t-s))]
