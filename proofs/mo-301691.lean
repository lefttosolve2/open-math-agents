import OMAStatements.S_mo_301691
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecificLimits.Normed

/-! A geometric sequence spans an eigenline for the adjoint of the standard shift. -/

namespace ShiftLine

open OMA.S_mo_301691 Submodule
noncomputable section

private def push (x : H) : ℕ → ℂ
  | 0 => 0
  | k+1 => x k

private theorem push_mem (x : H) : Memℓp (push x) 2 := by
  apply memℓp_gen
  apply (summable_nat_add_iff 1).mp
  exact x.property.summable (by norm_num)

private def lin : H →ₗ[ℂ] H where
  toFun x := ⟨push x, push_mem x⟩
  map_add' x y := by
    ext k
    cases k with
    | zero => change (0 : ℂ) = 0 + 0; simp
    | succ k => rfl
  map_smul' c x := by
    ext k
    cases k <;> simp [push]

private theorem norm_lin (x : H) : ‖lin x‖ = ‖x‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp (lin x)
  have g := lp.norm_rpow_eq_tsum hp x
  rw [((lin x).property.summable hp).tsum_eq_zero_add] at h
  change ‖lin x‖ ^ _ = ‖(0 : ℂ)‖ ^ _ + ∑' k : ℕ, ‖x k‖ ^ _ at h
  norm_num at h g
  nlinarith [norm_nonneg (lin x), norm_nonneg x]

private def shift : H →L[ℂ] H :=
  lin.mkContinuous 1 fun x => by rw [norm_lin, one_mul]

private theorem shift_zero (x : H) : shift x 0 = 0 := rfl
private theorem shift_succ (x : H) (k : ℕ) : shift x (k+1) = x k := rfl

private theorem shift_single (i : ℕ) :
    shift (lp.single 2 i (1 : ℂ)) = lp.single 2 (i+1) (1 : ℂ) := by
  ext k
  cases k with
  | zero => simp [shift_zero, lp.single_apply]
  | succ k => simp [shift_succ, lp.single_apply, Pi.single_apply]

private theorem back_apply (x : H) (k : ℕ) : shift.adjoint x k = x (k+1) := by
  have e := shift.adjoint_inner_right (lp.single 2 k (1 : ℂ)) x
  rw [shift_single, lp.inner_single_left, lp.inner_single_left] at e
  simpa using e

private def v : H :=
  ⟨fun k : ℕ => (2⁻¹ : ℂ)^k, by
    apply memℓp_gen
    have h := summable_geometric_of_lt_one (r := (1/4 : ℝ)) (by norm_num) (by norm_num)
    convert h using 1
    funext k
    simp [norm_pow]
    rw [← pow_mul, Nat.mul_comm k, pow_mul]
    norm_num⟩

private theorem v_ne : v ≠ 0 := by
  intro e
  have := congrArg (fun x : H => x 0) e
  simp [v] at this

private theorem back_v : shift.adjoint v = (2⁻¹ : ℂ) • v := by
  ext k
  rw [back_apply]
  change (2⁻¹ : ℂ)^(k+1) = 2⁻¹ * 2⁻¹^k
  rw [pow_succ, mul_comm]

private theorem back_pow (n : ℕ) :
    (shift.adjoint ^ n) v = ((2⁻¹ : ℂ)^n) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, back_v, smul_smul, pow_succ]

end

end ShiftLine

open OMA.S_mo_301691 ShiftLine

theorem OMA.solution : type_of% @OMA.S_mo_301691.main := by
  classical
  let U := Submodule.span ℂ {v}
  let q := U.starProjection
  have hv : v ∈ U := Submodule.subset_span (by simp)
  have hqv : q v = v := Submodule.starProjection_eq_self_iff.mpr hv
  refine ⟨shift, q, fun x => ⟨shift_zero x, shift_succ x⟩,
    ?_, ?_, isStarProjection_starProjection, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext k
    change shift.adjoint (shift x) k = x k
    exact (back_apply (shift x) k).trans (shift_succ x k)
  · let b : HilbertBasis ℕ ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
    refine ⟨b, b.orthonormal, b.dense_span, fun n => ?_⟩
    have hb (j : ℕ) : b j = lp.single 2 j (1 : ℂ) := by
      rw [← b.repr_symm_single j]
      rfl
    rw [hb, hb]
    exact shift_single n
  · change Module.finrank ℂ U.starProjection.range = 1
    rw [Submodule.range_starProjection]
    exact finrank_span_singleton v_ne
  · intro eqbot
    have hvmeet : v ∈ ⨅ n : ℕ, ((shift.adjoint ^ (n+1) * q).range).topologicalClosure := by
      refine (Submodule.mem_iInf _).mpr fun n => Submodule.le_topologicalClosure _ ?_
      let c := (2⁻¹ : ℂ)^(n+1)
      have hc : c ≠ 0 := by dsimp [c]; norm_num
      refine ⟨c⁻¹ • v, ?_⟩
      change (shift.adjoint ^ (n+1)) (q (c⁻¹ • v)) = v
      rw [map_smul, hqv, map_smul, back_pow, smul_smul]
      change (c⁻¹ * c) • v = v
      simp [hc]
    rw [eqbot] at hvmeet
    exact v_ne hvmeet
