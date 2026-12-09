import OMAStatements.S_mo_195574
import Mathlib

-- Problem: mo-195574
-- Upstream: https://mathoverflow.net/questions/195574
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux195574

theorem odd_of_not_dvd {n : ℕ} (h : ¬ 2 ∣ n) : Odd n := by
  rw [Nat.odd_iff]; omega

theorem part2 (s : ℕ) (p : ℝ) (h3 : 3 ≤ p) (hp : p ≤ 2 ^ (s + 1)) :
    3 ^ s * (p - 2 + (p - 1) / Real.log p) * 2 ^ (4 ^ s + 1) ≤ 8 * 6 ^ s * 2 ^ (4 ^ s) := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : 1 ≤ Real.log p := by
    rw [Real.le_log_iff_exp_le hp0]
    have := Real.exp_one_lt_d9
    linarith
  have hq : (p - 1) / Real.log p ≤ p - 1 := div_le_self (by linarith) hlog
  have h6 : (6 : ℝ) ^ s = 3 ^ s * 2 ^ s := by rw [← mul_pow]; norm_num
  have hT : (0 : ℝ) < 2 ^ s := by positivity
  rw [pow_succ] at hp
  have hX : p - 2 + (p - 1) / Real.log p ≤ 4 * 2 ^ s := by linarith
  rw [h6, pow_succ]
  calc (3 : ℝ) ^ s * (p - 2 + (p - 1) / Real.log p) * (2 ^ (4 ^ s) * 2)
      ≤ 3 ^ s * (4 * 2 ^ s) * (2 ^ (4 ^ s) * 2) := by gcongr
    _ = 8 * (3 ^ s * 2 ^ s) * 2 ^ (4 ^ s) := by ring

end OMA.Aux195574

theorem OMA.solution : type_of% @OMA.S_mo_195574.main := by
  refine ⟨?_, OMA.Aux195574.part2⟩
  intro S _ h2 x y hx hy h
  have ox1 : Odd x.num := Int.natAbs_odd.mp (OMA.Aux195574.odd_of_not_dvd
    (fun hd => h2 (hx.2 2 Nat.prime_two (Or.inl hd))))
  have ox2 : Odd (x.den : ℤ) := by
    exact_mod_cast OMA.Aux195574.odd_of_not_dvd
      (fun hd => h2 (hx.2 2 Nat.prime_two (Or.inr hd)))
  have oy1 : Odd y.num := Int.natAbs_odd.mp (OMA.Aux195574.odd_of_not_dvd
    (fun hd => h2 (hy.2 2 Nat.prime_two (Or.inl hd))))
  have oy2 : Odd (y.den : ℤ) := by
    exact_mod_cast OMA.Aux195574.odd_of_not_dvd
      (fun hd => h2 (hy.2 2 Nat.prime_two (Or.inr hd)))
  have ex : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  have ey : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
  have key : ((x.num * y.den + y.num * x.den : ℤ) : ℚ) = ((x.den * y.den : ℤ) : ℚ) := by
    push_cast
    rw [ex, ey]
    linear_combination (x.den * y.den : ℚ) * h
  have key' : x.num * y.den + y.num * x.den = (x.den * y.den : ℤ) := by exact_mod_cast key
  have he : Even (x.num * y.den + y.num * x.den) := (ox1.mul oy2).add_odd (oy1.mul ox2)
  rw [key'] at he
  exact (Int.not_even_iff_odd.mpr (ox2.mul oy2)) he
