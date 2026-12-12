import OMAStatements.S_mo_257494
import Mathlib

/-!
# Proof of mo-257494

Evaluates `F x` explicitly for `x < 0` (`F x = 0`) and `0 ≤ x ≤ 3/4`
(`F x = (3 / 4 - x) ^ 2 / 2`) by splitting `[0, 1]` at `x + 1 / 4`, and
deduces discontinuity at `0` from `F 0 = 9 / 32`.
-/

open OMA.S_mo_257494

private lemma F_neg {x : ℝ} (hx : x < 0) : F x = 0 := by
  unfold F
  have hzero : (fun v : ℝ => if 0 ≤ v + x - v then max (v - 1 / 4 - x) 0 else 0) = fun _ => 0 := by
    ext v
    have hnot : ¬ (0 ≤ v + x - v) := by linarith
    exact if_neg hnot
  rw [hzero]
  simp

private lemma F_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 3 / 4) : F x = (3 / 4 - x) ^ 2 / 2 := by
  unfold F
  have hfun : (fun v : ℝ => if 0 ≤ v + x - v then max (v - 1 / 4 - x) 0 else 0) =
      fun v : ℝ => max (v - 1 / 4 - x) 0 := by
    ext v
    have hpos : 0 ≤ v + x - v := by linarith
    exact if_pos hpos
  rw [hfun]
  set c : ℝ := x + 1 / 4
  have hint1 : IntervalIntegrable (fun v : ℝ => max (v - 1 / 4 - x) 0) MeasureTheory.volume 0 c :=
    Continuous.intervalIntegrable (by fun_prop) 0 c
  have hint2 : IntervalIntegrable (fun v : ℝ => max (v - 1 / 4 - x) 0) MeasureTheory.volume c 1 :=
    Continuous.intervalIntegrable (by fun_prop) c 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hI1 : (∫ v in (0 : ℝ)..c, max (v - 1 / 4 - x) 0) = 0 := by
    have hc0 : 0 ≤ c := by dsimp [c]; linarith
    have heq : Set.EqOn (fun v : ℝ => max (v - 1 / 4 - x) 0) (fun _ => 0) (Set.uIcc 0 c) := by
      intro v hv
      rw [Set.uIcc_of_le hc0, Set.mem_Icc] at hv
      have : v - 1 / 4 - x ≤ 0 := by dsimp [c] at hv; linarith
      exact max_eq_right this
    rw [intervalIntegral.integral_congr heq]
    simp
  have hI2 : (∫ v in c..1, max (v - 1 / 4 - x) 0) = (3 / 4 - x) ^ 2 / 2 := by
    have hc1 : c ≤ 1 := by dsimp [c]; linarith
    have heq : Set.EqOn (fun v : ℝ => max (v - 1 / 4 - x) 0)
        (fun v : ℝ => v - c) (Set.uIcc c 1) := by
      intro v hv
      rw [Set.uIcc_of_le hc1, Set.mem_Icc] at hv
      have : 0 ≤ v - 1 / 4 - x := by dsimp [c] at *; linarith
      dsimp only
      rw [max_eq_left this]
      dsimp [c]
      ring
    rw [intervalIntegral.integral_congr heq]
    have hderiv : ∀ v ∈ Set.uIcc c 1,
        HasDerivAt (fun t : ℝ => (t - c) ^ 2 / 2) (v - c) v := by
      intro v _
      have h1 : HasDerivAt (fun t : ℝ => t - c) 1 v := by
        simpa using (hasDerivAt_id v).sub_const c
      simpa [mul_comm] using (h1.pow 2).div_const 2
    have hint_lin : IntervalIntegrable (fun v : ℝ => v - c) MeasureTheory.volume c 1 :=
      (continuous_id.sub continuous_const).intervalIntegrable c 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_lin]
    dsimp [c]
    ring
  rw [hI1, hI2, zero_add]

theorem OMA.solution : type_of% @OMA.S_mo_257494.main := by
  refine ⟨fun x hx => F_neg hx, fun x hx0 hx1 => F_nonneg hx0 hx1, ?_⟩
  intro hcont
  have h0 : F 0 = (3 / 4 : ℝ) ^ 2 / 2 := by simpa using F_nonneg le_rfl (by norm_num)
  have htend : Filter.Tendsto (fun n : ℕ => F (-(1 / ((n : ℝ) + 1)))) Filter.atTop (nhds (F 0)) := by
    refine hcont.tendsto.comp ?_
    have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using hinv.neg
  have hzero : (fun n : ℕ => F (-(1 / ((n : ℝ) + 1)))) = fun _ => 0 := by
    ext n
    apply F_neg
    exact neg_lt_zero.mpr (by positivity)
  rw [hzero, h0] at htend
  have heq : (0 : ℝ) = (3 / 4 : ℝ) ^ 2 / 2 :=
    tendsto_nhds_unique (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0)) htend
  norm_num at heq
