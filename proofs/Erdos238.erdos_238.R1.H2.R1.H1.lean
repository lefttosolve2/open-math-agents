import OMAReductions.R_Erdos238_erdos_238_R1_H2_R1
import Mathlib

/-! The logarithmic window has sublinear growth and sits below its dyadic rounding. -/

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos238_erdos_238_R1_H2_R1.H1 := by
  intro A hA
  obtain ⟨a, ha⟩ := exists_nat_gt A
  have ha0 : 0 < a := by exact_mod_cast hA.trans ha
  refine ⟨a, ha0, ?_⟩
  have ho : (fun x : ℝ => Real.log x ^ (2 : ℕ)) =o[atTop] (fun x : ℝ => x) := by
    simpa only [Real.rpow_two, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (s := (1 : ℝ)) 2 one_pos)
  have hb := ho.bound (show 0 < 1 / (8 * A) by positivity)
  filter_upwards [hb, eventually_ge_atTop (2 : ℝ)] with x hx hx2
  let N := ⌊x⌋₊
  let L := Nat.log 2 (N + 1) + 1
  have hx0 : 0 ≤ x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hnup : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hy : A * Real.log x ^ 2 ≤ (N : ℝ) / 4 := by
    change ‖Real.log x ^ (2 : ℕ)‖ ≤ (1 / (8 * A)) * ‖x‖ at hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hx0] at hx
    have hx' : Real.log x ^ 2 * (8 * A) ≤ x := by
      apply (le_div_iff₀ (by positivity : 0 < 8 * A)).mp
      calc
        _ ≤ (1 / (8 * A)) * x := hx
        _ = x / (8 * A) := by ring
    linarith
  apply le_min
  · have hcast : (⌊A * Real.log x ^ 2⌋₊ : ℝ) ≤ (N : ℝ) / 4 :=
      (Nat.floor_le (by positivity)).trans hy
    have hmul : (⌊A * Real.log x ^ 2⌋₊ : ℕ) * 4 ≤ N := by
      exact_mod_cast (show (⌊A * Real.log x ^ 2⌋₊ : ℝ) * 4 ≤ N by linarith)
    exact (Nat.le_div_iff_mul_le (by decide)).mpr hmul
  · have hp : (N + 1 : ℕ) < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) _
    have hp' : (N : ℝ) + 1 ≤ (2 : ℝ) ^ L := by exact_mod_cast hp.le
    have hlog := Real.log_le_log (by linarith : 0 < x) (hnup.le.trans hp')
    rw [Real.log_pow] at hlog
    have h2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      norm_num at h ⊢
      exact h
    have hlogL : Real.log x ≤ (L : ℝ) := by
      exact hlog.trans (by simpa using mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) L))
    have hL : A * Real.log x ^ 2 ≤ (a : ℝ) * (L : ℝ)^2 := by
      gcongr
    have hh := (Nat.floor_le (show 0 ≤ A * Real.log x ^ 2 by positivity)).trans hL
    exact_mod_cast hh
