import OMAStatements.S_mse_682646
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_682646.main := by
  intro f hc hm h0 a b ha hab
  have hb : 0 < b := by linarith
  have hfb : 0 < f b := by
    rw [← h0]
    exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hb.le) hb
  have ht : 0 < a / b := div_pos ha hb
  have ht1 : 0 < 1 - a / b := by
    rw [sub_pos, div_lt_one hb]
    exact hab
  have key := hc.2 (Set.mem_Ici.mpr hb.le) (Set.mem_Ici.mpr le_rfl) hb.ne' ht ht1 (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, h0] at key
  rw [div_mul_cancel₀ a hb.ne'] at key
  have e : a / b * f b * b = a * f b := by
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hb.ne']
  rw [div_lt_div_iff₀ hb hfb]
  linarith [mul_lt_mul_of_pos_right key hb, e]
