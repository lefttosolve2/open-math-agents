import OMAStatements.S_mo_256854

namespace OMA.P_mo_256854
open OMA.S_mo_256854

theorem solution : ∀ (x : ℤ) (y : ℚ),
    y^2 = (x:ℚ)^5 - 6*(x:ℚ)^3 + (2/9)*(x:ℚ)^2 - 3*x → (3:ℤ) ∣ x := by
  intro x y hy
  set z : ℚ := 3 * y
  have hz2 : z ^ 2 = ((9 * x ^ 5 - 54 * x ^ 3 + 2 * x ^ 2 - 27 * x : ℤ) : ℚ) := by
    dsimp only [z]
    push_cast
    linear_combination 9 * hy
  have hden1 : z.den = 1 := by
    have hnum : (z ^ 2).den = 1 := by rw [hz2, Rat.den_intCast]
    have hsq : (z ^ 2).den = z.den ^ 2 := by rw [sq, Rat.mul_self_den, sq]
    rw [hsq] at hnum
    nlinarith
  let m : ℤ := z.num
  have hzm : z = (m : ℚ) := by
    have h := Rat.num_div_den z
    rw [hden1, Nat.cast_one, div_one] at h
    exact h.symm
  have hm2 : m ^ 2 = 9 * x ^ 5 - 54 * x ^ 3 + 2 * x ^ 2 - 27 * x := by
    have hq : ((m ^ 2 : ℤ) : ℚ) = ((9 * x ^ 5 - 54 * x ^ 3 + 2 * x ^ 2 - 27 * x : ℤ) : ℚ) := by
      push_cast; rw [← hzm, hz2]; push_cast; rfl
    exact_mod_cast hq
  have hmod : (m ^ 2) % 3 = (2 * x ^ 2) % 3 := by
    have hdiff : m ^ 2 - 2 * x ^ 2 = 3 * (3 * x ^ 5 - 18 * x ^ 3 - 9 * x) := by linarith
    omega
  have hx0 : x % 3 = 0 := by
    have hm_rem : (m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) := by omega
    have hx_rem : (x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) := by omega
    have hm_sq : (m ^ 2) % 3 = ((m % 3) * (m % 3)) % 3 := by
      rw [sq, Int.mul_emod]
    have hx_sq : (2 * x ^ 2) % 3 = (2 * ((x % 3) * (x % 3))) % 3 := by
      rw [sq, Int.mul_emod 2 (x * x), Int.mul_emod x x]
      omega
    rw [hm_sq, hx_sq] at hmod
    rcases hm_rem with hm0 | hm1 | hm2' <;> rcases hx_rem with hx0' | hx1 | hx2' <;>
      simp_all <;> omega
  exact Int.dvd_of_emod_eq_zero hx0

end OMA.P_mo_256854

theorem OMA.solution : type_of% @OMA.S_mo_256854.main := OMA.P_mo_256854.solution
