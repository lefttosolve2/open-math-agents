import OMAStatements.S_mo_248770

namespace OMA.P_mo_248770

open OMA.S_mo_248770

theorem solution :
    (∀ c : ℝ, Convex ℝ {p : ℝ × ℝ | c ≤ p.1 ∧ p.2 = 4 * p.1}) ∧
    (∀ l : ℝ, 0 < l → 0 < (Real.pi / l) ^ 2 ∧
      (2 * Real.pi / l) ^ 2 = 4 * (Real.pi / l) ^ 2) := by
  constructor
  · intro c x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hx hy ⊢
    constructor
    · have : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb]
    · linear_combination a * hx.2 + b * hy.2
  · intro l hl
    constructor
    · positivity
    · ring

end OMA.P_mo_248770

theorem OMA.solution : type_of% @OMA.S_mo_248770.main := OMA.P_mo_248770.solution
