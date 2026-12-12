import OMAStatements.S_mo_187811
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_187811 Set Function
open scoped NNReal

private lemma coeff (P t : ℝ) (hP : 3 ≤ P) (hQ : P ≤ 22 / 7)
    (ht : 1/7 ≤ t) (hu : t ≤ 1) :
    -0.12 ≤ vr P t ∧ vr P t ≤ 0.02 ∧ -0.28 ≤ vi P t ∧ vi P t ≤ -0.23 := by
  have tp : 0 < t := by linarith
  have pp : 0 < P := by linarith
  have Ap : 0 < 1 - t/16 := by linarith
  have sq1 : 9 ≤ P^2 := by nlinarith
  have sq2 : P^2 ≤ 10 := by nlinarith
  have b : 0 ≤ P^2*t := by positivity
  have u : P^2*t ≤ 10 := (mul_le_of_le_one_right (sq_nonneg P) hu).trans sq2
  have d : 33.75 ≤ 4 * P^2 * (1 - t/16) := by nlinarith
  have a : 0 ≤ (1.84 : ℝ)^2 / (16*t) := by positivity
  have c : (1.84 : ℝ)^2 / (16*t) ≤ 1.49 := by rw [div_le_iff₀ (by positivity)]; linarith
  have b' : P*t ≤ P := mul_le_of_le_one_right pp.le hu
  have u' : 0 ≤ P*t := by positivity
  unfold vr vi
  refine ⟨(le_div_iff₀ (by positivity)).mpr ?_, (div_le_iff₀ (by positivity)).mpr ?_,
    (le_div_iff₀ (by positivity)).mpr ?_, (div_le_iff₀ (by positivity)).mpr ?_⟩ <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_187811.main := by
  refine ⟨coeff, ?_⟩
  intro H _ _ _ e R W q he hR hW hq
  let T := step e R W q
  let S := {v : H | ‖v‖ ≤ 1}
  have r (x : H) : ‖R x‖ ≤ ‖x‖ :=
    (R.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hR)
  have w (x : H) : ‖W x‖ ≤ 1/8 * ‖x‖ :=
    (W.le_opNorm x).trans (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
  have l (x : H) : ‖q x‖ ≤ 1/8 * ‖x‖ :=
    (q.le_opNorm x).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  have shift (x : H) (hx : x ∈ S) : ‖q (e+x)‖ ≤ 1/4 := by
    change ‖x‖ ≤ 1 at hx
    linarith [l (e+x), norm_add_le e x]
  have diff (x y : H) : ‖q (e+x) - q (e+y)‖ ≤ 1/8 * ‖x-y‖ := by
    rw [← map_sub, add_sub_add_left_eq_sub]
    exact l _
  have maps : MapsTo T S S := by
    intro x hx
    have nx : ‖x‖ ≤ 1 := hx
    change ‖q (e+x) • R x - R (W (e+x))‖ ≤ 1
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have h := mul_le_mul (shift x hx) ((r x).trans nx) (norm_nonneg _) (by norm_num)
    linarith [r (W (e+x)), w (e+x), norm_add_le e x]
  have lip (x y : H) (hx : x ∈ S) (hy : y ∈ S) :
      ‖T x - T y‖ ≤ (1/2 : ℝ) * ‖x-y‖ := by
    have h : T x - T y = q (e+x) • R (x-y) + (q (e+x)-q (e+y)) • R y -
        R (W (x-y)) := by
      unfold T step
      simp only [map_add, map_sub]
      module
    rw [h]
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
    rw [norm_smul, norm_smul]
    have h₁ := mul_le_mul (shift x hx) (r (x-y)) (norm_nonneg _) (by norm_num)
    have h₂ := mul_le_mul (diff x y) ((r y).trans (show ‖y‖ ≤ 1 from hy))
      (norm_nonneg _) (by positivity)
    linarith [r (W (x-y)), w (x-y)]
  have complete : IsComplete S := (isClosed_le continuous_norm continuous_const).isComplete
  have con : ContractingWith (1/2 : ℝ≥0) (maps.restrict T S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using lip x y x.property y.property
  have hz : (0 : H) ∈ S := by simp [S]
  obtain ⟨v, hv, fix, _, _⟩ := ContractingWith.exists_fixedPoint' complete maps con hz
    (edist_ne_top _ _)
  change T v = v at fix
  refine ⟨v, hv, shift v hv, fix, ?_, ?_⟩
  · intro y hy fy
    change T y = y at fy
    have h := lip y v hy hv
    rw [fy, fix] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
  · have estimate (k : ℕ) : T^[k] 0 ∈ S ∧ ‖T^[k] 0 - v‖ ≤ (1/2 : ℝ)^k := by
      induction k with
      | zero => exact ⟨hz, by simpa using (show ‖v‖ ≤ 1 from hv)⟩
      | succ k ih =>
        rw [iterate_succ_apply', pow_succ']
        refine ⟨maps ih.1, ?_⟩
        have h := lip _ v ih.1 hv
        rw [fix] at h
        exact h.trans (mul_le_mul_of_nonneg_left ih.2 (by norm_num))
    intro k
    exact ⟨(estimate k).2, (diff _ _).trans (mul_le_mul_of_nonneg_left (estimate k).2 (by norm_num))⟩
