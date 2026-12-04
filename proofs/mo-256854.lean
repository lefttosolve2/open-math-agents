import OMAStatements.S_mo_256854
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_256854.main := by
  intro x y hy
  set q : ℚ := 3 * y
  set m : ℤ := 9 * x ^ 5 - 54 * x ^ 3 + 2 * x ^ 2 - 27 * x
  have hq2 : q ^ 2 = (m : ℚ) := by
    simp only [q, m]
    push_cast
    linear_combination 9 * hy
  have hden : q.den = 1 := by
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hsq_q : (q.num : ℚ) ^ 2 = (m : ℚ) * (q.den : ℚ) ^ 2 := by
      rw [← hq2]
      calc (q.num : ℚ) ^ 2 = ((q.num : ℚ) / (q.den : ℚ)) ^ 2 * (q.den : ℚ) ^ 2 := by
            rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hden_ne)]
        _ = q ^ 2 * (q.den : ℚ) ^ 2 := by rw [hq_eq]
    have hsq_z : q.num ^ 2 = m * (q.den : ℤ) ^ 2 := by exact_mod_cast hsq_q
    have hdvd_z : (q.den : ℤ) ∣ q.num ^ 2 := ⟨m * q.den, by linarith⟩
    have hdvd_n : q.den ∣ q.num.natAbs ^ 2 := by
      rw [← Int.natCast_dvd_natCast]
      simpa [Int.natAbs_sq] using hdvd_z
    have hcop : Nat.Coprime q.den (q.num.natAbs ^ 2) := (q.reduced.symm).pow_right 2
    exact Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd_n))
  have hz : ((q.num : ℤ) : ℚ) = q := by rw [← Rat.num_div_den q, hden]; simp
  set z : ℤ := q.num
  have hzeq : z ^ 2 = m := by
    have : ((z ^ 2 : ℤ) : ℚ) = (m : ℚ) := by push_cast; rw [hz, hq2]
    exact_mod_cast this
  have hmod : (z ^ 2) % 3 = (2 * x ^ 2) % 3 := by
    have : z ^ 2 = 2 * x ^ 2 + 3 * (3 * x ^ 5 - 18 * x ^ 3 - 9 * x) := by rw [hzeq]; simp only [m]; ring
    omega
  have hxmod : x % 3 = 0 := by
    have h1 : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    have h2 : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
    have hzsq : z ^ 2 % 3 = (z % 3) ^ 2 % 3 := by rw [sq, sq, Int.mul_emod]
    have hxsq : x ^ 2 % 3 = (x % 3) ^ 2 % 3 := by rw [sq, sq, Int.mul_emod]
    have h2x : (2 * x ^ 2) % 3 = (2 * (x % 3) ^ 2) % 3 := by rw [Int.mul_emod, hxsq, ← Int.mul_emod]
    rw [hzsq, h2x] at hmod
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> simp_all
  exact Int.dvd_of_emod_eq_zero hxmod
