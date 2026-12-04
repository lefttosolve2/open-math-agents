import OMAStatements.S_arxiv_2607_08473

namespace OMA.P_arxiv_2607_08473

open OMA.S_arxiv_2607_08473

theorem solution : type_of% @OMA.S_arxiv_2607_08473.main := by
  intro x y z hx0 hy0 hz0 hx1 hy1 hz1
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  constructor
  · constructor
    · rintro ⟨h1, _, h3⟩
      refine ⟨h1, ?_⟩
      field_simp [hx0, hz0, h1y] at h3
      linear_combination h3
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_, ?_⟩
      · field_simp [hx0, hy0, hz0, h1x, h1y, h1z]
        linear_combination -(1 - x) * (1 - y) * (1 - z) * h2 -
          (1 - x) ^ 2 * (1 - y) * (1 - z) ^ 2 * h1
      · field_simp [hx0, hz0, h1y]
        linear_combination h2
  · intro h1 h2 a b he1 he2 he3
    have ha : a = 0 := by
      by_contra ha0
      have hb : b = -(a * (2 * x * z)) := eq_neg_of_add_eq_zero_right he2
      have h1' : a * (y * z - 2 * x * z * (z - 1)) = 0 := by linear_combination he1 - (z - 1) * he2
      have h3' : a * (x * y - 2 * x * z * (x - 1)) = 0 := by linear_combination he3 - (x - 1) * he2
      have h1'' : y * z - 2 * x * z * (z - 1) = 0 := (mul_eq_zero.mp h1').resolve_left ha0
      have h3'' : x * y - 2 * x * z * (x - 1) = 0 := (mul_eq_zero.mp h3').resolve_left ha0
      have hyz : y = 2 * x * (z - 1) := by
        have : z * (y - 2 * x * (z - 1)) = 0 := by linear_combination h1''
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hz0)
      have hyx : y = 2 * z * (x - 1) := by
        have : x * (y - 2 * z * (x - 1)) = 0 := by linear_combination h3''
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hx0)
      have hxz : x = z := by
        have : 2 * (z - x) = 0 := by linear_combination hyx - hyz
        have : z - x = 0 := by linear_combination (1 / 2 : ℂ) * this
        exact (sub_eq_zero.mp this).symm
      have hxval : x = 4 / 3 := by
        have h2' : x * x - x + y - x = 0 := by rwa [← hxz] at h2
        have hyz' : y = 2 * x * (x - 1) := by rwa [← hxz] at hyz
        have hq : x * (3 * x - 4) = 0 := by linear_combination h2' - hyz'
        have : 3 * x - 4 = 0 := (mul_eq_zero.mp hq).resolve_left hx0
        linear_combination (1 / 3 : ℂ) * this
      have hzval : z = 4 / 3 := hxz.symm.trans hxval
      have hyval : y = 8 / 9 := by rw [hyz, hxval, hzval]; norm_num
      rw [hxval, hyval, hzval] at h1
      norm_num at h1
    rw [ha, zero_mul, zero_add] at he2
    exact ⟨ha, he2⟩

end OMA.P_arxiv_2607_08473

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08473.main :=
  OMA.P_arxiv_2607_08473.solution
