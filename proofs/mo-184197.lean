import OMAStatements.S_mo_184197
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Filter MeasureTheory ProbabilityTheory Set Topology OMA.S_mo_184197
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_184197.main := by
  intro Ω _ P _ D R V c hc hd
  let err := fun n ω => R n ω + c * D n ω - V n ω
  let q := gaussianReal 0 1 {x : ℝ | 1 ≤ |x|}
  have hp : 0 < q := by
    apply pos_of_ne_zero
    intro hz
    have hz' := gaussianReal_absolutelyContinuous' 0 one_ne_zero hz
    have hsub : Ioo (1 : ℝ) 2 ⊆ {x : ℝ | 1 ≤ |x|} :=
      fun x hx => hx.1.le.trans (le_abs_self x)
    have h0 := measure_mono_null hsub hz'
    norm_num [Real.volume_Ioo] at h0
  have bound (n : ℕ) : q ≤ tail P c (err n) + tail P c (R n) + tail P c (V n) := by
    have e : P {ω | 1 ≤ |D n ω|} = q :=
      (hd n).measure_eq (p := fun x => 1 ≤ |x|) (measurableSet_le measurable_const measurable_id.abs)
    rw [← e]
    unfold tail
    refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
      (add_le_add_left (measure_union_le _ _) _))
    intro ω h
    change 1 ≤ |D n ω| at h
    change (|c| / 3 ≤ |err n ω| ∨ |c| / 3 ≤ |R n ω|) ∨ |c| / 3 ≤ |V n ω|
    have hl := mul_le_mul_of_nonneg_left h (abs_nonneg c)
    rw [mul_one, ← abs_mul] at hl
    have hu : |c * D n ω| ≤ |err n ω| + |R n ω| + |V n ω| := by
      rw [show c * D n ω = err n ω - R n ω + V n ω by unfold err; ring]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    by_contra! hsmall
    linarith
  refine ⟨hp, bound, ?_⟩
  intro hr hv he
  have small (Y : ℕ → Ω → ℝ) (h : TendstoInMeasure P Y atTop 0) :
      Tendsto (fun n => tail P c (Y n)) atTop (𝓝 0) := by
    simpa only [tail, Real.norm_eq_abs, Pi.zero_apply, sub_zero] using
      (tendstoInMeasure_iff_norm.mp h (|c| / 3) (by positivity))
  have hl := ((small err he).add (small R hr)).add (small V hv)
  rw [zero_add, zero_add] at hl
  exact hp.not_ge (ge_of_tendsto hl (Eventually.of_forall bound))
