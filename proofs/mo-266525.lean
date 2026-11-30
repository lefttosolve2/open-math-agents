import OMAStatements.S_mo_266525

namespace MO266525

open OMA.S_mo_266525

theorem step (n : ℕ) (hn : 1 ≤ n) :
    (4 * ((n : ℝ) + 1) ^ 2 - 1) * a (n + 1) = 4 * (n : ℝ) ^ 2 * a n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.Gamma ((n : ℝ) + 1) = n * Real.Gamma n := Real.Gamma_add_one hn0.ne'
  have h2 : Real.Gamma ((n : ℝ) + 1 + 1 / 2)
      = ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
    rw [show (n : ℝ) + 1 + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring]
    exact Real.Gamma_add_one (by positivity)
  have hG : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hA : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
  have hB : (n : ℝ) + 1 + 1 / 2 ≠ 0 := by positivity
  unfold a
  push_cast
  rw [h1, h2]
  field_simp
  ring

theorem a_one : a 1 = 8 / (3 * Real.pi) := by
  have h2 : Real.Gamma ((1 : ℝ) + 1 / 2) = 1 / 2 * Real.sqrt Real.pi := by
    rw [add_comm, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hs : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have e : (1 / (1 / 2 * Real.sqrt Real.pi)) ^ 2 = 4 / Real.pi := by
    rw [div_pow, mul_pow, hs]
    field_simp
    ring
  unfold a
  rw [Nat.cast_one, Real.Gamma_one, h2, e]
  field_simp
  ring

end MO266525

open OMA.S_mo_266525 in
theorem OMA.solution : type_of% @OMA.S_mo_266525.main := by
  constructor
  · intro n hn
    linear_combination MO266525.step n hn
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton, MO266525.a_one]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
      ring
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
      push_cast
      linear_combination -(MO266525.step n hn)
