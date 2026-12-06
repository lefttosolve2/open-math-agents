import OMAStatements.S_mo_117540
import Mathlib

/-!
# Disproof of OMA.S_mo_117540.main

Shows that no predicate `P : C(ℝ, ℝ) → Prop` invariant under postcomposition
with homeomorphisms `ℝ ≃ₜ ℝ` can agree with `∀ x, deriv f x ≠ 0` on all
smooth/analytic functions `f : C(ℝ, ℝ)`: the cubic map `f(x) = x ^ 3` has
`deriv f 0 = 0`, yet postcomposing `f` with the cube-root homeomorphism
`h(y) = sgn(y) * |y|^(1/3)` yields `ContinuousMap.id ℝ`, whose derivative is
identically `1 ≠ 0`.
-/

namespace OMA.Proof_mo_117540

private noncomputable def cbrtFun (y : ℝ) : ℝ :=
  if 0 ≤ y then y ^ (1 / 3 : ℝ) else -((-y) ^ (1 / 3 : ℝ))

private lemma cbrtFun_continuous : Continuous cbrtFun := by
  unfold cbrtFun
  refine Continuous.if_le ?_ ?_ continuous_const continuous_id ?_
  · exact continuous_id.rpow_const fun _ => Or.inr (by norm_num)
  · exact (continuous_id.neg.rpow_const fun _ => Or.inr (by norm_num)).neg
  · intro x hx
    have hx0 : x = 0 := hx.symm
    subst hx0
    simp

private lemma cbrtFun_cube (x : ℝ) : cbrtFun (x ^ 3) = x := by
  unfold cbrtFun
  by_cases hx : 0 ≤ x
  · have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
    rw [if_pos hx3]
    calc (x ^ 3) ^ (1 / 3 : ℝ)
        = (x ^ ((3 : ℕ) : ℝ)) ^ (1 / 3 : ℝ) := by rw [Real.rpow_natCast]
      _ = x ^ (((3 : ℕ) : ℝ) * (1 / 3 : ℝ)) := by rw [← Real.rpow_mul hx]
      _ = x ^ (1 : ℝ) := by norm_num
      _ = x := Real.rpow_one x
  · have hxlt : x < 0 := lt_of_not_ge hx
    have hx3 : ¬ 0 ≤ x ^ 3 := by
      have hneg : x ^ 3 < 0 := Odd.pow_neg (by decide) hxlt
      exact not_le_of_gt hneg
    rw [if_neg hx3]
    have hnx : 0 ≤ -x := neg_nonneg.mpr hxlt.le
    have hnegpow : -(x ^ 3) = (-x) ^ 3 := by ring
    rw [hnegpow]
    calc -(((-x) ^ 3) ^ (1 / 3 : ℝ))
        = -(((-x) ^ ((3 : ℕ) : ℝ)) ^ (1 / 3 : ℝ)) := by rw [Real.rpow_natCast]
      _ = -((-x) ^ (((3 : ℕ) : ℝ) * (1 / 3 : ℝ))) := by rw [← Real.rpow_mul hnx]
      _ = -((-x) ^ (1 : ℝ)) := by norm_num
      _ = -(-x) := by rw [Real.rpow_one]
      _ = x := neg_neg x

private lemma cube_cbrtFun (y : ℝ) : (cbrtFun y) ^ 3 = y := by
  unfold cbrtFun
  by_cases hy : 0 ≤ y
  · rw [if_pos hy]
    calc (y ^ (1 / 3 : ℝ)) ^ 3
        = (y ^ (1 / 3 : ℝ)) ^ ((3 : ℕ) : ℝ) := by rw [← Real.rpow_natCast]
      _ = y ^ ((1 / 3 : ℝ) * ((3 : ℕ) : ℝ)) := by rw [← Real.rpow_mul hy]
      _ = y ^ (1 : ℝ) := by norm_num
      _ = y := Real.rpow_one y
  · have hylt : y < 0 := lt_of_not_ge hy
    have hny : 0 ≤ -y := neg_nonneg.mpr hylt.le
    rw [if_neg hy]
    calc (-((-y) ^ (1 / 3 : ℝ))) ^ 3
        = -(((-y) ^ (1 / 3 : ℝ)) ^ 3) := by ring
      _ = -(((-y) ^ (1 / 3 : ℝ)) ^ ((3 : ℕ) : ℝ)) := by rw [← Real.rpow_natCast]
      _ = -((-y) ^ ((1 / 3 : ℝ) * ((3 : ℕ) : ℝ))) := by rw [← Real.rpow_mul hny]
      _ = -((-y) ^ (1 : ℝ)) := by norm_num
      _ = -(-y) := by rw [Real.rpow_one]
      _ = y := neg_neg y

private noncomputable def cbrtHomeomorph : ℝ ≃ₜ ℝ where
  toFun := cbrtFun
  invFun := fun x => x ^ 3
  left_inv := cube_cbrtFun
  right_inv := cbrtFun_cube
  continuous_toFun := cbrtFun_continuous
  continuous_invFun := continuous_pow 3

end OMA.Proof_mo_117540

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117540.main) := by
  rintro ⟨P, h_inv, h_smooth⟩
  let f : C(ℝ, ℝ) := ⟨fun x => x ^ 3, continuous_pow 3⟩
  have hid_smooth : ContDiff ℝ ⊤ (ContinuousMap.id ℝ) := contDiff_id
  have hf_smooth : ContDiff ℝ ⊤ f := contDiff_id.pow 3
  have hid_P : P (ContinuousMap.id ℝ) :=
    (h_smooth (ContinuousMap.id ℝ) hid_smooth).mpr fun x => by simp
  have hcomp : (⟨OMA.Proof_mo_117540.cbrtHomeomorph,
      OMA.Proof_mo_117540.cbrtHomeomorph.continuous⟩ : C(ℝ, ℝ)).comp f = ContinuousMap.id ℝ := by
    ext x
    exact OMA.Proof_mo_117540.cbrtFun_cube x
  have hf_P : P f := by
    rw [← h_inv f OMA.Proof_mo_117540.cbrtHomeomorph, hcomp]
    exact hid_P
  have hf_deriv : ∀ x : ℝ, deriv f x ≠ 0 := (h_smooth f hf_smooth).mp hf_P
  have hd0 : deriv f 0 = 0 := by
    have hderiv : HasDerivAt (fun x : ℝ => x ^ 3) ((3 : ℕ) * (0 : ℝ) ^ (3 - 1)) 0 :=
      hasDerivAt_pow 3 0
    change deriv (fun x : ℝ => x ^ 3) 0 = 0
    rw [hderiv.deriv]
    norm_num
  exact hf_deriv 0 hd0
