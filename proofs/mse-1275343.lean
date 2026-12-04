import OMAStatements.S_mse_1275343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1275343.main := by
  constructor
  · refine ⟨8, -8, 1, ?_, by norm_num⟩
    intro x hx
    obtain ⟨h0, h1⟩ := hx
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (2 * x - 1)]
    · nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  · rintro s ⟨a, b, c, hp, rfl⟩
    have e0 := abs_le.1 (hp 0 ⟨le_refl _, zero_le_one⟩)
    have e1 := abs_le.1 (hp 1 ⟨zero_le_one, le_refl _⟩)
    have eh := abs_le.1 (hp (1 / 2) ⟨by norm_num, by norm_num⟩)
    obtain ⟨e0a, e0b⟩ := e0
    obtain ⟨e1a, e1b⟩ := e1
    obtain ⟨eha, ehb⟩ := eh
    norm_num at e0a e0b e1a e1b eha ehb
    rcases abs_cases a with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases abs_cases b with ⟨hb, _⟩ | ⟨hb, _⟩ <;> rcases abs_cases c with ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [ha, hb, hc] <;> linarith
