import OMAStatements.S_oeis_a338577
import Mathlib

open Filter Asymptotics OMA.S_oeis_a338577

theorem OMA.solution : type_of% @OMA.S_oeis_a338577.main := by
  classical
  intro hc
  have hp : Tendsto (fun n : ℕ => (P n : ℝ)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono Nat.infinite_setOf_prime).tendsto_atTop
  have hl : (fun n : ℕ => Real.log (P n) ^ 2) =o[atTop] (fun n : ℕ => Real.sqrt (P n)) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := (1 / 2 : ℝ)) (by norm_num)).comp_tendsto hp
    simpa [Function.comp_def, Real.rpow_natCast, Real.sqrt_eq_rpow] using h
  have hg := hc.trans_isLittleO hl
  have hb := hg.bound (show (0 : ℝ) < 1 / 3 by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  apply (Set.finite_iff_bddAbove).2
  use N
  intro n hn
  by_contra hnn
  have hNn : N ≤ n := by omega
  have hgap := hN n hNn
  have hgap' := hN (n + 1) (by omega)
  have hprime : 2 ≤ P n := (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime n).two_le
  have hmono : P n ≤ P (n+1) := (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone (by omega)
  have hmono' : P (n+1) ≤ P (n+2) := (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone (by omega)
  have h0 : 0 ≤ (P n : ℝ) := by positivity
  have h1 : 1 ≤ (P n : ℝ) := by exact_mod_cast (show 1 ≤ P n by omega)
  have hxy : (P n : ℝ) ≤ P (n+1) := by exact_mod_cast hmono
  have hyz : (P (n+1) : ℝ) ≤ P (n+2) := by exact_mod_cast hmono'
  have hs := Real.sq_sqrt h0
  have hsp : 0 ≤ Real.sqrt (P n) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (P n) ≤ (P n : ℝ) := by nlinarith
  have hgap1 : (P (n+1) : ℝ) - P n ≤ Real.sqrt (P n) / 3 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg hsp, div_eq_mul_inv, mul_comm] using hgap
  have hy : (P (n+1) : ℝ) ≤ 2 * P n := by nlinarith
  have hroot : Real.sqrt (P (n+1) : ℝ) ≤ 2 * Real.sqrt (P n) := by
    have hsq' := Real.sq_sqrt (show 0 ≤ (P (n+1) : ℝ) by positivity)
    have hp' := Real.sqrt_nonneg (P (n+1) : ℝ)
    nlinarith
  have hgap2 : (P (n+2) : ℝ) - P (n+1) ≤ Real.sqrt (P (n+1) : ℝ) / 3 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hyz), abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv, mul_comm] using hgap'
  have hbad : (P n : ℝ) < ((P (n+1) : ℝ) - P n) * ((P (n+2) : ℝ) - P n) := by
    have hh : P n < (P (n+1) - P n) * (P (n+2) - P n) := hn
    have hh' : (P n : ℝ) < ((P (n+1) - P n : ℕ) : ℝ) * ((P (n+2) - P n : ℕ) : ℝ) := by exact_mod_cast hh
    simpa [Nat.cast_sub hmono, Nat.cast_sub (le_trans hmono hmono')] using hh'
  nlinarith
