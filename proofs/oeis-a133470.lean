import OMAStatements.S_oeis_a133470
import Mathlib

namespace LTS_A133470

open Filter OMA.S_oeis_a133470
open scoped Topology Classical

noncomputable def H (n : ℕ) : ℝ := harmonic n

theorem h_succ (n : ℕ) : H (n + 1) = H n + ((n : ℝ) + 1)⁻¹ := by
  simp [H, harmonic_succ, Nat.cast_add]

theorem b_harmonic (m : ℕ) : b m = (m : ℝ) + 3 - 2 * H (m + 2) := by
  induction m with
  | zero => norm_num [b, H, harmonic, Finset.sum_range_succ]
  | succ m ih =>
      rw [b, Finset.sum_range_succ, ← b, ih,
        show m + 1 + 2 = m + 2 + 1 by omega, h_succ (m + 2)]
      push_cast
      rw [show (m : ℝ) + 2 + 1 = (m : ℝ) + 3 by ring]
      have hn : (m : ℝ) + 3 ≠ 0 := by positivity
      field_simp
      <;> ring

theorem floor_b (m : ℕ) : ⌊b m⌋ = (m : ℤ) + 3 - ⌈2 * H (m + 2)⌉ := by
  rw [b_harmonic, show (m : ℝ) + 3 = (((m : ℤ) + 3 : ℤ) : ℝ) by push_cast <;> rfl]
  rw [sub_eq_add_neg, Int.floor_intCast_add, Int.floor_neg]
  ring

noncomputable def ceiling (j : ℕ) : ℤ := ⌈2 * H (j + 3)⌉

theorem flat_iff (j : ℕ) : flat j ↔ ceiling (j + 1) = ceiling j + 1 := by
  unfold flat
  rw [floor_b (j + 2), floor_b (j + 1)]
  change ((↑(j + 2) : ℤ) + 3 - ceiling (j + 1) = (↑(j + 1) : ℤ) + 3 - ceiling j) ↔
    ceiling (j + 1) = ceiling j + 1
  push_cast
  omega

theorem ceiling_zero : ceiling 0 = 4 := by
  unfold ceiling
  apply Int.ceil_eq_iff.mpr
  norm_num [H, harmonic, Finset.sum_range_succ]

theorem ceiling_step (j : ℕ) :
    ceiling j ≤ ceiling (j + 1) ∧ ceiling (j + 1) ≤ ceiling j + 1 := by
  have h : 2 * H (j + 4) = 2 * H (j + 3) + 2 / ((j : ℝ) + 4) := by
    rw [show j + 4 = j + 3 + 1 by omega, h_succ]
    push_cast
    rw [show (j : ℝ) + 3 + 1 = (j : ℝ) + 4 by ring]
    ring
  have hlow : 0 ≤ 2 / ((j : ℝ) + 4) := by positivity
  have hhigh : 2 / ((j : ℝ) + 4) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have : 0 ≤ (j : ℝ) := by positivity
    linarith
  unfold ceiling
  have hidx : j + 1 + 3 = j + 4 := by omega
  rw [hidx]
  constructor
  · exact Int.ceil_mono (by linarith)
  · rw [← Int.ceil_add_one]
    exact Int.ceil_mono (by linarith)

theorem count_identity (j : ℕ) : (Nat.count flat j : ℤ) + 4 = ceiling j := by
  induction j with
  | zero => simp [ceiling_zero]
  | succ j ih =>
      rw [Nat.count_succ]
      have hs := ceiling_step j
      by_cases h : flat j
      · rw [if_pos h, (flat_iff j).mp h]
        push_cast
        omega
      · rw [if_neg h, add_zero]
        have hn : ceiling (j + 1) ≠ ceiling j + 1 := fun h' => h ((flat_iff j).mpr h')
        omega

theorem flat_infinite : (Set.ofPred flat).Infinite := by
  by_contra h
  have hf := Set.not_infinite.mp h
  let m := hf.toFinset.card
  obtain ⟨j, hj⟩ := exists_nat_gt (Real.exp ((m : ℝ) + 4))
  have hcount : Nat.count flat j ≤ m := Nat.count_le_card hf j
  have hceil : ceiling j ≤ (m : ℤ) + 4 := by
    rw [← count_identity]
    exact_mod_cast (Nat.add_le_add_right hcount 4)
  have hbound : 2 * H (j + 3) ≤ (m : ℝ) + 4 := by
    have hb : 2 * H (j + 3) ≤ (ceiling j : ℝ) := Int.le_ceil _
    have hc : (ceiling j : ℝ) ≤ (m : ℝ) + 4 := by exact_mod_cast hceil
    exact hb.trans hc
  have hlog : (m : ℝ) + 4 < Real.log ((j : ℝ) + 4) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr (by linarith)
  have hharm : Real.log ((j : ℝ) + 4) ≤ H (j + 3) := by
    rw [show (j : ℝ) + 4 = (j : ℝ) + 3 + 1 by ring]
    simpa [H, Nat.cast_add] using (log_add_one_le_harmonic (j + 3))
  have : 0 ≤ (m : ℝ) := by positivity
  linarith

theorem term_ge (n : ℕ) : n ≤ term n := by
  have h : n ≤ Nat.nth flat n := Nat.le_nth fun hf => absurd hf flat_infinite
  unfold term
  omega

theorem harmonic_error (n : ℕ) :
    ‖2 * H (term n) - (n : ℝ) - 4‖ ≤ 4 / ((n : ℝ) + 1) := by
  let j := Nat.nth flat n
  have hcount : ceiling j = (n : ℤ) + 4 := by
    rw [← count_identity, Nat.count_nth_of_infinite flat_infinite]
  have hnext : ceiling (j + 1) = (n : ℤ) + 5 := by
    rw [(flat_iff j).mp (Nat.nth_mem_of_infinite flat_infinite n), hcount]
    ring
  have hup : 2 * H (j + 3) ≤ (n : ℝ) + 4 := by
    have h := Int.le_ceil (2 * H (j + 3))
    change 2 * H (j + 3) ≤ (ceiling j : ℝ) at h
    rw [hcount] at h
    exact_mod_cast h
  have hlo : (n : ℝ) + 4 < 2 * H (j + 4) := by
    have h : (n : ℤ) + 4 < ⌈2 * H (j + 4)⌉ := by
      change (n : ℤ) + 4 < ceiling (j + 1)
      omega
    have hh := Int.lt_ceil.mp h
    exact_mod_cast hh
  have h34 : H (j + 4) = H (j + 3) + ((j : ℝ) + 4)⁻¹ := by
    convert h_succ (j + 3) using 1 <;> push_cast <;> ring
  have h23 : H (j + 3) = H (j + 2) + ((j : ℝ) + 3)⁻¹ := by
    convert h_succ (j + 2) using 1 <;> push_cast <;> ring
  have hj : (n : ℝ) ≤ j := by
    exact_mod_cast (Nat.le_nth (p := flat) fun hf => absurd hf flat_infinite)
  have h1 : ((j : ℝ) + 3)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).2 (by linarith)
  have h2 : ((j : ℝ) + 4)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by positivity)).2 (by linarith)
  have hz : 0 ≤ ((j : ℝ) + 3)⁻¹ := by positivity
  change ‖2 * H (j + 2) - (n : ℝ) - 4‖ ≤ 4 / ((n : ℝ) + 1)
  rw [Real.norm_eq_abs, abs_of_nonpos (by linarith), div_eq_mul_inv]
  linarith

end LTS_A133470

open Filter OMA.S_oeis_a133470 LTS_A133470 in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a133470.main := by
  have ht : Tendsto term atTop atTop := tendsto_atTop_mono term_ge tendsto_id
  have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hc : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa [Function.comp_def, Nat.cast_add] using
      ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).comp hs)
  have hbound : Tendsto (fun n : ℕ => 4 / ((n : ℝ) + 1)) atTop (nhds 0) := by
    simpa [Function.comp_def, div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hc).const_mul (4 : ℝ)
  have herr : Tendsto (fun n : ℕ => 2 * H (term n) - (n : ℝ) - 4) atTop (nhds 0) :=
    squeeze_zero_norm harmonic_error hbound
  have hgamma := Real.tendsto_harmonic_sub_log.comp ht
  have hasym : Tendsto (fun n : ℕ => Real.log (term n) - (n : ℝ) / 2)
      atTop (nhds (2 - Real.eulerMascheroniConstant)) := by
    convert ((herr.div_const 2).sub hgamma).const_add 2 using 1
    · funext n
      simp only [Function.comp_apply, H]
      ring
    · ring
  have hdiff : Tendsto (fun n : ℕ => Real.log (term (n + 1)) - Real.log (term n))
      atTop (nhds (1 / 2 : ℝ)) := by
    convert ((hasym.comp hs).sub hasym).const_add (1 / 2) using 1
    · funext n
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    · ring
  have hsqrt : Real.exp (1 / 2) = Real.sqrt (Real.exp 1) := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [pow_two, ← Real.exp_add]
      norm_num
    rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hpos (n : ℕ) : 0 < (term n : ℝ) := by unfold term; positivity
  convert Real.continuous_exp.continuousAt.tendsto.comp hdiff using 1
  · funext n
    rw [Function.comp_apply, ← Real.log_div (hpos _).ne' (hpos _).ne',
      Real.exp_log (div_pos (hpos _) (hpos _))]
  · exact congrArg nhds hsqrt.symm
