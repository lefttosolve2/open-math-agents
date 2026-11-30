import OMAStatements.S_mo_179738

open OMA.S_mo_179738
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_179738.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro a b c ⟨ha, hab, hbc, hc⟩
    refine ⟨?_, by norm_num [plateau], by norm_num [plateau]⟩
    intro x y hxy
    unfold plateau
    split_ifs <;> linarith
  · rintro a b c d e f ⟨ha, hab, hbc, hc⟩ ⟨hd, hde, hef, hf⟩
    have hb := ha.trans hab
    have he := hd.trans hde
    refine ⟨⟨mul_nonneg ha hd, mul_le_mul hab hde hd hb, mul_le_mul hbc hef he
      (hb.trans hbc), ?_⟩, ?_⟩
    · simpa using mul_le_mul hc hf (he.trans hef) (zero_le_one : (0 : ℝ) ≤ 1)
    · intro x
      unfold plateau
      split_ifs <;> ring
  · rintro a b c ⟨ha, hab, hbc, hc⟩
    refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
    intro x
    unfold plateau
    split_ifs <;> linarith
  · rintro ⟨a, b, c⟩ ⟨d, e, f⟩ h
    have h₁ := congrFun h (3 / 10)
    have h₂ := congrFun h (1 / 2)
    have h₃ := congrFun h (7 / 10)
    norm_num [plateau] at h₁ h₂ h₃
    simp [h₁, h₂, h₃]
