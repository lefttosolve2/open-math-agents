import OMAStatements.S_oeis_a260039
open OMA.S_oeis_a260039
theorem cat_q (u : ℕ) :
    (catalan u : ℚ) = ((2 * u).factorial : ℚ) / ((u.factorial : ℚ) * ((u + 1).factorial : ℚ)) := by
  rw [catalan_eq_centralBinom_div, Nat.cast_div (Nat.succ_dvd_centralBinom u) (by positivity),
    Nat.centralBinom_eq_two_mul_choose, Nat.cast_choose ℚ (by omega),
    show 2 * u - u = u by omega, Nat.factorial_succ]
  push_cast
  field_simp
theorem hb (u : ℕ) : b 0 u = (c u : ℚ) := by
  simp only [b, c]
  push_cast
  rw [cat_q, cat_q, show 2 * (u + 1) = 2 * u + 2 by ring]
  simp only [add_zero, zero_add, Nat.cast_one, one_mul, show u + 1 + 1 = u + 2 by ring]
  have h1 : (u.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((u + 1).factorial : ℚ) ≠ 0 := by positivity
  have h3 : ((u + 2).factorial : ℚ) ≠ 0 := by positivity
  field_simp
theorem OMA.solution : type_of% @OMA.S_oeis_a260039.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [T, A168452, Nat.sub_zero, Nat.add_sub_cancel]
  push_cast
  congr 1
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [hb, hb]
