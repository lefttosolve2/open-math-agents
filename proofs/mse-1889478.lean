import OMAStatements.S_mse_1889478
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1889478.main := by
  intro a b ha hb hta hsb
  have hcb : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1, Real.pi_pos], hb.2⟩
  have hs10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hc2 : Real.cos b ^ 2 = 9 / 10 := by
    rw [Real.cos_sq', hsb, div_pow, hs10]
    norm_num
  have h3 : (3 / Real.sqrt 10) ^ 2 = 9 / 10 := by
    rw [div_pow, hs10]
    norm_num
  have hp : 0 < 3 / Real.sqrt 10 := div_pos (by norm_num) hs0
  have hcb' : Real.cos b = 3 / Real.sqrt 10 :=
    (pow_left_inj₀ hcb.le hp.le two_ne_zero).mp (hc2.trans h3.symm)
  have htb : Real.tan b = 1 / 3 := by
    rw [Real.tan_eq_sin_div_cos, hsb, hcb']
    field_simp
  have ha' : a = Real.arctan (1 / 7) := by
    rw [← hta, Real.arctan_tan (by linarith [ha.1, Real.pi_pos]) ha.2]
  have hb' : b = Real.arctan (1 / 3) := by
    rw [← htb, Real.arctan_tan (by linarith [hb.1, Real.pi_pos]) hb.2]
  have e1 : Real.arctan (1 / 3) + Real.arctan (1 / 3) = Real.arctan (3 / 4) := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  have e2 : Real.arctan (1 / 7) + Real.arctan (3 / 4) = Real.pi / 4 := by
    rw [Real.arctan_add (by norm_num)]
    norm_num [Real.arctan_one]
  rw [ha', hb', two_mul, e1, e2]
