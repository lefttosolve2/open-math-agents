import OMAStatements.S_oeis_a372710
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Conjectures.DivisorRows
export OMA.S_oeis_a372710 (mass row square triangle)
open Finset Filter Topology

private lemma hle (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Icc 1 N, (k : ℝ)⁻¹ ≤ 1 + Real.log N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hN' : (0 : ℝ) < N := by positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos hN' (by positivity : (0 : ℝ) < N + 1))
    rw [Real.log_div hN'.ne' (by positivity)] at h1
    have h2 : (N : ℝ) / (N + 1) - 1 = -(N + 1 : ℝ)⁻¹ := by field_simp; ring
    push_cast; linarith

private lemma mbound {n m : ℕ} (hn : 1 ≤ n) (hm0 : 0 < m) (hm : m ≤ n ^ 2) :
    (mass m : ℝ) ≤ (n : ℝ) ^ 2 * (1 + 2 * Real.log n) := by
  have hmem : ∀ d ∈ m.divisors, m / d ∈ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm0.ne'⟩
  have hbij : mass m = ∑ d ∈ m.divisors, m / d := by
    refine sum_bij (fun d _ => m / d) hmem (fun a ha b hb h => ?_)
      (fun d hd => ⟨m / d, hmem d hd, Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm0.ne'⟩)
      (fun d hd => (Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm0.ne').symm)
    rw [← Nat.div_div_self (Nat.dvd_of_mem_divisors ha) hm0.ne', h,
      Nat.div_div_self (Nat.dvd_of_mem_divisors hb) hm0.ne']
  have hcast : (mass m : ℝ) = (m : ℝ) * ∑ d ∈ m.divisors, (d : ℝ)⁻¹ := by
    rw [hbij, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd)
      (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'), div_eq_mul_inv]
  have hsub : m.divisors ⊆ Icc 1 (n ^ 2) := fun d hd =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd hm0 (Nat.dvd_of_mem_divisors hd)).trans hm⟩
  have hsum : ∑ d ∈ m.divisors, (d : ℝ)⁻¹ ≤ 1 + 2 * Real.log n := by
    calc ∑ d ∈ m.divisors, (d : ℝ)⁻¹ ≤ ∑ k ∈ Icc 1 (n ^ 2), (k : ℝ)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 1 + Real.log ((n ^ 2 : ℕ) : ℝ) := hle (n ^ 2) (by nlinarith)
      _ = 1 + 2 * Real.log n := by push_cast; rw [Real.log_pow]; ring
  rw [hcast]
  exact mul_le_mul (by exact_mod_cast hm) hsum (sum_nonneg fun _ _ => by positivity) (by positivity)

private lemma half_id (n : ℕ) :
    2 * triangle mass n = square mass n + ∑ j ∈ range n, mass ((j + 1) * (j + 1)) := by
  induction n with
  | zero => simp [triangle, square]
  | succ n ih =>
    have hcomm : ∑ j ∈ range n, mass ((j + 1) * (n + 1)) = ∑ j ∈ range n, mass ((n + 1) * (j + 1)) :=
      sum_congr rfl fun _ _ => by rw [Nat.mul_comm]
    simp only [triangle, square, row, sum_range_succ, sum_add_distrib] at ih ⊢
    omega

private lemma sq_lo (n : ℕ) : n ^ 4 ≤ 4 * square mass n := by
  let s := ∑ i ∈ range n, (i + 1)
  have h2s : 2 * s = n * (n + 1) := by
    induction n with | zero => simp [s] | succ m ih => simp only [s, sum_range_succ] at *; linarith
  have hss : s * s ≤ square mass n := by
    calc s * s = ∑ j ∈ range n, ∑ k ∈ range n, (j + 1) * (k + 1) := by
          simp only [s, sum_mul, mul_sum]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ square mass n := sum_le_sum fun j _ => sum_le_sum fun k _ =>
          single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ (by positivity))
  have : n * n ≤ 2 * s := by nlinarith
  nlinarith

private lemma lim_zero {x : ℕ → ℕ} (hx : ∀ n ≥ 1, (x n : ℝ) ≤ n ^ 3 * (1 + 2 * Real.log n)) :
    Tendsto (fun n : ℕ => (x n : ℝ) / (n : ℝ) ^ 4) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have htop : Tendsto (fun n : ℕ => (1 + 2 * Real.log n) / n) atTop (𝓝 0) := by
    simpa [add_div, mul_div_assoc] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).add (hlog.const_mul 2)
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ htop
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by positivity
  rw [div_le_div_iff₀ (by positivity) hn']
  linarith [mul_le_mul_of_nonneg_right (hx n hn) hn'.le]

private lemma lim_sq {x : ℕ → ℕ} (hx : Tendsto (fun n : ℕ => (x n : ℝ) / (n : ℝ) ^ 4) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (x n : ℝ) / square mass n) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (by simpa using hx.const_mul 4)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsq : (n : ℝ) ^ 4 ≤ 4 * square mass n := by exact_mod_cast sq_lo n
  have hpos : (0 : ℝ) < square mass n := by nlinarith [show (0 : ℝ) < (n : ℝ) ^ 4 by positivity]
  rw [mul_div_assoc', div_le_div_iff₀ hpos (by positivity)]
  nlinarith

theorem mass_limits :
    Tendsto (fun n : ℕ => (row mass n : ℝ) / square mass n) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (row mass n : ℝ) / (n : ℝ) ^ 4) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (triangle mass n : ℝ) / square mass n) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hrow : Tendsto (fun n : ℕ => (row mass n : ℝ) / (n : ℝ) ^ 4) atTop (𝓝 0) :=
    lim_zero fun n hn => by
      calc (row mass n : ℝ) = ∑ k ∈ range n, (mass (n * (k + 1)) : ℝ) := by simp [row]
        _ ≤ ∑ _k ∈ range n, (n : ℝ) ^ 2 * (1 + 2 * Real.log n) :=
          sum_le_sum fun k hk => mbound hn (by positivity) (by nlinarith [mem_range.mp hk])
        _ = (n : ℝ) ^ 3 * (1 + 2 * Real.log n) := by simp; ring
  have hdiag : Tendsto (fun n : ℕ => ((∑ j ∈ range n, mass ((j + 1) * (j + 1)) : ℕ) : ℝ) / square mass n)
      atTop (𝓝 0) :=
    lim_sq <| lim_zero fun n hn => by
      calc ((∑ j ∈ range n, mass ((j + 1) * (j + 1)) : ℕ) : ℝ)
          = ∑ j ∈ range n, (mass ((j + 1) * (j + 1)) : ℝ) := by simp
        _ ≤ ∑ _j ∈ range n, (n : ℝ) ^ 2 * (1 + 2 * Real.log n) :=
          sum_le_sum fun j hj => mbound hn (by positivity) (by nlinarith [mem_range.mp hj])
        _ = (n : ℝ) ^ 3 * (1 + 2 * Real.log n) := by simp; ring
  refine ⟨lim_sq hrow, hrow, ?_⟩
  have hlim : Tendsto (fun n : ℕ => (1 + ((∑ j ∈ range n, mass ((j + 1) * (j + 1)) : ℕ) : ℝ) / square mass n) / 2)
      atTop (𝓝 (1 / 2 : ℝ)) := by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hdiag).div_const 2
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (square mass n : ℝ) ≠ 0 := by
    have : (n : ℝ) ^ 4 ≤ 4 * square mass n := by exact_mod_cast sq_lo n
    have : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
    linarith
  have hid : 2 * (triangle mass n : ℝ) = square mass n + (∑ j ∈ range n, mass ((j + 1) * (j + 1)) : ℕ) := by
    exact_mod_cast half_id n
  field_simp; linarith

end Conjectures.DivisorRows

theorem OMA.solution : type_of% @OMA.S_oeis_a372710.main := Conjectures.DivisorRows.mass_limits
