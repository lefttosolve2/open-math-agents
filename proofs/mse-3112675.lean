import OMAStatements.S_mse_3112675
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3112675.main := by
  intro a b c d hab hcd
  have hba : 0 < b - a := sub_pos.mpr hab
  have hdc : 0 < d - c := sub_pos.mpr hcd
  have hba' : b - a ≠ 0 := hba.ne'
  have hdc' : d - c ≠ 0 := hdc.ne'
  refine ⟨{ toFun := fun x => ⟨c + (x.1 - a) * (d - c) / (b - a), ?_⟩,
            invFun := fun y => ⟨a + (y.1 - c) * (b - a) / (d - c), ?_⟩,
            left_inv := fun x => ?_,
            right_inv := fun y => ?_ }⟩
  · obtain ⟨h1, h2⟩ := x.2
    have h3 : 0 < (x.1 - a) * (d - c) / (b - a) := div_pos (mul_pos (by linarith) hdc) hba
    have h4 : (x.1 - a) * (d - c) / (b - a) < d - c := by
      rw [div_lt_iff₀ hba]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := y.2
    have h3 : 0 < (y.1 - c) * (b - a) / (d - c) := div_pos (mul_pos (by linarith) hba) hdc
    have h4 : (y.1 - c) * (b - a) / (d - c) < b - a := by
      rw [div_lt_iff₀ hdc]
      nlinarith
    exact ⟨by linarith, by linarith⟩
  · apply Subtype.ext
    show a + (c + (x.1 - a) * (d - c) / (b - a) - c) * (b - a) / (d - c) = x.1
    first | (field_simp; ring) | field_simp
  · apply Subtype.ext
    show c + (a + (y.1 - c) * (b - a) / (d - c) - a) * (d - c) / (b - a) = y.1
    first | (field_simp; ring) | field_simp
