import OMAStatements.S_arxiv_2607_08473

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08473.main := by
  intro x y z hx hy hz hx1 hy1 hz1
  have hx1' : (1 - x) ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1)
  have hy1' : (1 - y) ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have hz1' : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have hx1'' : (x - 1) ≠ 0 := sub_ne_zero.mpr hx1
  have hz1'' : (z - 1) ≠ 0 := sub_ne_zero.mpr hz1
  have e3 : x * ((x - 1) / x) * (1 / (1 - y)) * z * ((z - 1) / z) = (x - 1) * (z - 1) / (1 - y) := by
    field_simp
  have e2 : (1 / (1 - x) ^ 2) * ((x - 1) / x) * (1 / (1 - y)) *
    ((y - 1) ^ 2 / y ^ 2) * (1 / (1 - z) ^ 2) * ((z - 1) / z) = (1 - y) / (x * y ^ 2 * z * ((1 - x) * (1 - z))) := by
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · unfold OMA.S_arxiv_2607_08473.m007EdgeEquations
    rw [e3, e2, div_eq_one_iff_eq hy1']
    constructor
    · rintro ⟨h1, _, h3⟩
      exact ⟨h1, by linear_combination h3⟩
    · rintro ⟨h1, h3⟩
      have h3' : (x - 1) * (z - 1) = 1 - y := by linear_combination h3
      refine ⟨h1, ?_, h3'⟩
      rw [div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (mul_ne_zero hx (pow_ne_zero 2 hy)) hz) (mul_ne_zero hx1' hz1')), h1]
      linear_combination -h3'
  · intro h1 h3 a b ha hb hc
    by_contra hne
    have ha0 : a ≠ 0 := by
      intro h0
      apply hne
      subst h0
      exact ⟨rfl, by linear_combination hb⟩
    have hb' : b = -2 * a * x * z := by linear_combination hb
    subst hb'
    have k1 : y = 2 * x * (z - 1) := by
      have : a * (z * (y - 2 * x * (z - 1))) = 0 := by linear_combination ha
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h ha0
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hz
      linear_combination h
    have k2 : y = 2 * z * (x - 1) := by
      have : a * (x * (y - 2 * z * (x - 1))) = 0 := by linear_combination hc
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h ha0
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hx
      linear_combination h
    have hxz : z = x := by linear_combination (k2 - k1) / 2
    subst hxz
    have hx43 : z = 4 / 3 := by
      have : z * (3 * z - 4) = 0 := by linear_combination h3 - k1
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hz
      linear_combination h / 3
    subst hx43
    rw [k1] at h1
    norm_num at h1
