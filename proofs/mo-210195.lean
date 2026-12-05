import OMAStatements.S_mo_210195

namespace OMA.P_mo_210195

open OMA.S_mo_210195

theorem solution : ∀ c x y : ℝ,
    (x ^ 100 + y ^ 100 + c = 0 ∧ 100 * x ^ 99 = 0 ∧ 100 * y ^ 99 = 0) ↔
      x = 0 ∧ y = 0 ∧ c = 0 := by
  intro c x y
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hx99 : x ^ 99 = 0 := by linarith
    have hy99 : y ^ 99 = 0 := by linarith
    have hx : x = 0 := eq_zero_of_pow_eq_zero hx99
    have hy : y = 0 := eq_zero_of_pow_eq_zero hy99
    subst hx hy
    norm_num at h1
    exact ⟨rfl, rfl, h1⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

end OMA.P_mo_210195

theorem OMA.solution : type_of% @OMA.S_mo_210195.main := OMA.P_mo_210195.solution
