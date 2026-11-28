import OMAStatements.S_oeis_a256429

-- Problem: A256429, Barker's recurrence and g.f. for the program of the entry.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Three linear functions of the state vanish along the run: L1 = w4 - 8 b - 3 w1 (after at
least one pass: the new array value is 8 b + 3 a[n-3]), Rf = w4 - 2 w3 + 2 w2 - 5 w1 (it changes
sign at each pass once L1 = 0, and it is 0 after one pass), and L2 = rs - b - w1 - w2 - w3 - w4
(rs is the sum of all array values; it is preserved). The combination
s_{k+4} - 3 s_{k+3} + 4 s_{k+2} - 7 s_{k+1} + 5 s_k of five consecutive states, as a function of
the first one, equals 5/2 L1 + 5/2 Rf - 20 L2; so the recurrence holds from n = 9 on, and the
first cases are computed. The g.f. follows from the recurrence and a(0..3). -/

namespace OMA_A256429_Proof

open OMA.S_oeis_a256429 PowerSeries

def L1 (x : St) : ℚ := x.w4 - 8 * x.b - 3 * x.w1
def Rf (x : St) : ℚ := x.w4 - 2 * x.w3 + 2 * x.w2 - 5 * x.w1
def L2 (x : St) : ℚ := x.rs - x.b - x.w1 - x.w2 - x.w3 - x.w4

theorem L1_step (x : St) : L1 (step x) = 0 := by
  simp only [L1, step]
  ring

theorem R_step (x : St) (h : L1 x = 0) : Rf (step x) = -Rf x := by
  simp only [Rf, L1, step] at h ⊢
  linear_combination (-1 : ℚ) * h

theorem L2_step (x : St) : L2 (step x) = L2 x := by
  simp only [L2, step]
  ring

theorem inv (k : ℕ) : L1 (st (k + 1)) = 0 ∧ Rf (st (k + 1)) = 0 ∧ L2 (st k) = 0 := by
  induction k with
  | zero =>
    refine ⟨L1_step _, ?_, ?_⟩
    · show Rf (step init) = 0
      norm_num [Rf, step, init]
    · show L2 init = 0
      norm_num [L2, init]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨L1_step _, ?_, ?_⟩
    · show Rf (step (st (k + 1))) = 0
      rw [R_step _ h1, h2, neg_zero]
    · show L2 (step (st k)) = 0
      rw [L2_step, h3]

theorem res (x : St) :
    (step (step (step (step x)))).s - 3 * (step (step (step x))).s + 4 * (step (step x)).s -
      7 * (step x).s + 5 * x.s = 5 / 2 * L1 x + 5 / 2 * Rf x - 20 * L2 x := by
  simp only [step, L1, Rf, L2]
  ring

theorem res_zero (k : ℕ) :
    (step (step (step (step (st k))))).s - 3 * (step (step (step (st k)))).s +
      4 * (step (step (st k))).s - 7 * (step (st k)).s + 5 * (st k).s = 0 := by
  rw [res]
  rcases k with _ | k
  · norm_num [L1, Rf, L2, st, init]
  · obtain ⟨h1, h2, _⟩ := inv k
    have h3 := (inv (k + 1)).2.2
    rw [h1, h2, h3]
    ring

theorem a_st (m : ℕ) : a (m + 4) = (st m).s := by
  simp [a]

theorem recA (m : ℕ) : a (m + 4) = 3 * a (m + 3) - 4 * a (m + 2) + 7 * a (m + 1) - 5 * a m := by
  rcases Nat.lt_or_ge m 4 with h | h
  · interval_cases m <;> norm_num [a, st, step, init]
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 4 := ⟨m - 4, by omega⟩
    have e4 : a (j + 4 + 4) = (step (step (step (step (st j))))).s := a_st (j + 4)
    have e3 : a (j + 4 + 3) = (step (step (step (st j)))).s := a_st (j + 3)
    have e2 : a (j + 4 + 2) = (step (step (st j))).s := a_st (j + 2)
    have e1 : a (j + 4 + 1) = (step (st j)).s := a_st (j + 1)
    have e0 : a (j + 4) = (st j).s := a_st j
    rw [e4, e3, e2, e1, e0]
    linarith [res_zero j]

theorem v0 : a 0 = 1 := by norm_num [a]
theorem v1 : a 1 = 6 := by norm_num [a]
theorem v2 : a 2 = 11 := by norm_num [a]
theorem v3 : a 3 = 16 := by norm_num [a]

theorem recD (m : ℕ) : (1 : ℚ) * a (m + 4) + (-3 : ℚ) * a (m + 3) + (4 : ℚ) * a (m + 2) + (-7 : ℚ) * a (m + 1) + (5 : ℚ) * a (m) = 0 := by
  have h := recA m
  linarith

theorem gf : PowerSeries.mk a * ((X - 1) * (5 * X ^ 3 - 2 * X ^ 2 + 2 * X - 1)) = (-(3 * X ^ 2 - 3 * X - 1) : PowerSeries ℚ) := by
  have el : ∀ S : PowerSeries ℚ, S * ((X - 1) * (5 * X ^ 3 - 2 * X ^ 2 + 2 * X - 1)) = C (1 : ℚ) * (S * X ^ 0) + C (-3 : ℚ) * (S * X ^ 1) + C (4 : ℚ) * (S * X ^ 2) + C (-7 : ℚ) * (S * X ^ 3) + C (5 : ℚ) * (S * X ^ 4) := by
    intro S
    simp only [map_neg, map_one, map_ofNat]
    ring
  have er : (-(3 * X ^ 2 - 3 * X - 1) : PowerSeries ℚ) = (X ^ 0 : PowerSeries ℚ) * C (1 : ℚ) + (X ^ 1 : PowerSeries ℚ) * C (3 : ℚ) + (X ^ 2 : PowerSeries ℚ) * C (-3 : ℚ) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [el, er]
  ext n
  simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> simp [v0, v1, v2, v3] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have hr := recD m
    simp
    linarith

end OMA_A256429_Proof

open OMA.S_oeis_a256429 OMA_A256429_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a256429.main := by
  refine ⟨fun n hn => ?_, gf⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
  exact recA m
