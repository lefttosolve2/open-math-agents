import OMAStatements.S_mo_222682

theorem OMA.solution : type_of% @OMA.S_mo_222682.main := by
  intro a b c d h1 h2 h3 h4 hd
  have ht : (a + d) ^ 2 = 4 := by linear_combination h1 + h4 + 2 * hd
  have ht0 : a + d ≠ 0 := by
    intro h
    rw [h] at ht
    norm_num at ht
  have hb : b = 0 := (mul_eq_zero.mp h2).resolve_right ht0
  have hc : c = 0 := (mul_eq_zero.mp h3).resolve_right ht0
  subst b
  subst c
  simp only [mul_zero, sub_zero, add_zero] at h1 hd
  have ha0 : a ≠ 0 := by
    intro h
    rw [h] at h1
    norm_num at h1
  have had : a * (d - a) = 0 := by linear_combination hd - h1
  have hda : d = a := sub_eq_zero.mp ((mul_eq_zero.mp had).resolve_left ha0)
  have hf : (a - 1) * (a + 1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp hf with h | h
  · have ha : a = 1 := sub_eq_zero.mp h
    left
    simp [ha, hda]
  · have ha : a = -1 := by linear_combination h
    right
    simp [ha, hda]