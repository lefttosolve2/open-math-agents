import OMAStatements.S_arxiv_2607_08473
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08473.main := by
  intro x y z hx hy hz hx1' hy1' hz1'
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx1')
  have hy1 : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1')
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1')
  have key3 : x * ((x - 1) / x) * (1 / (1 - y)) * z * ((z - 1) / z)
      = (x - 1) * (z - 1) / (1 - y) := by
    field_simp
  have key2 : (1 / (1 - x) ^ 2) * ((x - 1) / x) * (1 / (1 - y)) *
      ((y - 1) ^ 2 / y ^ 2) * (1 / (1 - z) ^ 2) * ((z - 1) / z)
      = (1 - y) / (x * y ^ 2 * z * ((1 - x) * (1 - z))) := by
    field_simp
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    rw [key3, div_eq_one_iff_eq hy1] at h3
    linear_combination h3
  · rintro ⟨h1, h⟩
    refine ⟨h1, ?_, ?_⟩
    · rw [key2, h1, one_mul, div_eq_one_iff_eq (mul_ne_zero hx1 hz1)]
      linear_combination (-1) * h
    · rw [key3, div_eq_one_iff_eq hy1]
      linear_combination h
  · intro h1 h a b e1 e2 e3
    by_cases ha : a = 0
    · subst ha
      refine ⟨rfl, ?_⟩
      linear_combination e2
    · exfalso
      have p1 : a * z * (y - 2 * x * (z - 1)) = 0 := by
        linear_combination e1 - (z - 1) * e2
      have p3 : a * x * (y - 2 * z * (x - 1)) = 0 := by
        linear_combination e3 - (x - 1) * e2
      have q1 : y - 2 * x * (z - 1) = 0 := by
        rcases mul_eq_zero.mp p1 with h' | h'
        · rcases mul_eq_zero.mp h' with h'' | h''
          · exact absurd h'' ha
          · exact absurd h'' hz
        · exact h'
      have q3 : y - 2 * z * (x - 1) = 0 := by
        rcases mul_eq_zero.mp p3 with h' | h'
        · rcases mul_eq_zero.mp h' with h'' | h''
          · exact absurd h'' ha
          · exact absurd h'' hx
        · exact h'
      have hxz : z = x := by linear_combination (q3 - q1) / 2
      have hx3 : x * (3 * x - 4) = 0 := by
        linear_combination h - q1 - (3 * x - 1) * hxz
      have hx4 : x = 4 / 3 := by
        rcases mul_eq_zero.mp hx3 with h' | h'
        · exact absurd h' hx
        · linear_combination h' / 3
      have hy8 : y = 8 / 9 := by
        rw [hxz, hx4] at q1
        linear_combination q1
      rw [hxz, hx4, hy8] at h1
      norm_num at h1
