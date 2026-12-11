import OMAStatements.S_mo_336143
import Mathlib

/-!
# Disproof of MathOverflow 336143

We refute the conjectured strong `L^p` curvature convergence upgrade of the Cheeger–Gromov
compactness theorem using the 2-torus `T² = (ℝ / 2πℤ)²` equipped with conformal metrics
`g_k = exp(2 u_k) I₂`, where `u_k(x) = sin((k + 1) x_0) / (k + 1)²`.

These metrics satisfy uniform bounds `|sec| ≤ e²`, `diam ≤ 4πe`, and `vol ≥ 1`, yet any
`C¹`-convergent pullback subsequence to a `C¹` limit metric `g` forces any strong `L^p_loc`
curvature limit `R` to vanish a.e. (via rectangle integration by parts on `H_j` and the
flat-pullback metrics `exp(-2 u_k ∘ ψ) H_j` together with Lebesgue differentiation), contradicting
the `k`-independent positive lower bound on `∫_{[0, π]²} |K(g_k)|^p √(det g_k)` for every `p ≥ 1`.
-/

-- =========================================================================
-- Disproof of MO 336143
-- =========================================================================

namespace MO336143Disproof

open OMA.S_mo_336143 Topology Filter MeasureTheory
open scoped Matrix

lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

local instance factTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

-- =========================================================================
-- Section 1: The smooth 2-torus `T2 = (ℝ / 2πℤ)²`
-- =========================================================================

/-- The 2-torus `(ℝ / 2πℤ)²`. -/
abbrev T2 : Type := Fin 2 → AddCircle (2 * Real.pi)

/-- Covering projection `ℝ² → T2`. -/
noncomputable def projT2 (x : Rn 2) : T2 := fun i => (x i : AddCircle (2 * Real.pi))

lemma continuous_projT2 : Continuous projT2 :=
  continuous_pi fun i => (AddCircle.continuous_mk' (2 * Real.pi)).comp (continuous_apply i)

lemma projT2_add (x y : Rn 2) : projT2 (x + y) = projT2 x + projT2 y := by
  funext i; simp [projT2]

lemma projT2_sub (x y : Rn 2) : projT2 (x - y) = projT2 x - projT2 y := by
  funext i; simp [projT2]

lemma projT2_surjective : Function.Surjective projT2 := by
  intro x
  choose a ha using fun i => QuotientAddGroup.mk_surjective (x i)
  exact ⟨a, funext ha⟩

/-- One-dimensional chart `(ℝ/2πℤ) ⊃ {c - π}ᶜ → (c - π, c + π)` with `symm = (↑)`. -/
noncomputable def circleChart2Pi (a : ℝ) : OpenPartialHomeomorph (AddCircle (2 * Real.pi)) ℝ :=
  (AddCircle.openPartialHomeomorphCoe (p := 2 * Real.pi) (a - Real.pi)).symm

/-- Smooth chart on `T2` centered at `c : Rn 2`, with `symm = projT2` everywhere. -/
noncomputable def torusChart2 (c : Rn 2) : OpenPartialHomeomorph T2 (Rn 2) where
  toFun x i := circleChart2Pi (c i) (x i)
  invFun := projT2
  source := {x : T2 | ∀ i, x i ∈ (circleChart2Pi (c i)).source}
  target := {x : Rn 2 | ∀ i, x i ∈ (circleChart2Pi (c i)).target}
  map_source' x hx i := (circleChart2Pi (c i)).map_source' (hx i)
  map_target' x hx i := (circleChart2Pi (c i)).map_target' (hx i)
  left_inv' x hx := by
    funext i
    simp [projT2, circleChart2Pi]
  right_inv' x hx := by
    funext i
    simpa [projT2, circleChart2Pi] using (circleChart2Pi (c i)).right_inv' (hx i)
  open_source := by
    have hset : {x : T2 | ∀ i, x i ∈ (circleChart2Pi (c i)).source} =
        ⋂ i : Fin 2, (fun x : T2 => x i) ⁻¹' (circleChart2Pi (c i)).source := by
      ext x; simp
    rw [hset]
    exact isOpen_iInter_of_finite fun i =>
      (circleChart2Pi (c i)).open_source.preimage (continuous_apply i)
  open_target := by
    have hset : {x : Rn 2 | ∀ i, x i ∈ (circleChart2Pi (c i)).target} =
        ⋂ i : Fin 2, (fun x : Rn 2 => x i) ⁻¹' (circleChart2Pi (c i)).target := by
      ext x; simp
    rw [hset]
    exact isOpen_iInter_of_finite fun i =>
      (circleChart2Pi (c i)).open_target.preimage (continuous_apply i)
  continuousOn_toFun := by
    refine continuousOn_pi.2 fun i => ?_
    exact (circleChart2Pi (c i)).continuousOn_toFun.comp (continuous_apply i).continuousOn
      (fun x hx => hx i)
  continuousOn_invFun := continuous_projT2.continuousOn

lemma mem_torusChart2_target_self (c : Rn 2) : c ∈ (torusChart2 c).target := by
  intro i
  simp [circleChart2Pi, Set.mem_Ioo]
  constructor <;> linarith [Real.pi_pos]

lemma projT2_mem_torusChart2_source (c : Rn 2) : projT2 c ∈ (torusChart2 c).source :=
  (torusChart2 c).map_target' (mem_torusChart2_target_self c)

lemma torusChart2_comp_projT2_eventuallyEq (c x₀ : Rn 2)
    (hx₀ : projT2 x₀ ∈ (torusChart2 c).source) :
    ∃ k : Rn 2, (torusChart2 c ∘ projT2) =ᶠ[𝓝 x₀] (fun x => x + k) := by
  let k : Rn 2 := torusChart2 c (projT2 x₀) - x₀
  refine ⟨k, ?_⟩
  have hpk : projT2 k = 0 := by
    have hinv : projT2 (torusChart2 c (projT2 x₀)) = projT2 x₀ := (torusChart2 c).left_inv' hx₀
    rw [projT2_sub, hinv, sub_self]
  let W : Set (Rn 2) := (fun x => x + k) ⁻¹' (torusChart2 c).target
  have hW_open : IsOpen W :=
    (torusChart2 c).open_target.preimage (continuous_id.add continuous_const)
  have hx₀W : x₀ ∈ W := by
    change x₀ + (torusChart2 c (projT2 x₀) - x₀) ∈ (torusChart2 c).target
    rw [add_sub_cancel]
    exact (torusChart2 c).map_source' hx₀
  filter_upwards [hW_open.mem_nhds hx₀W] with x hx
  change torusChart2 c (projT2 x) = x + k
  have hpeq : projT2 (x + k) = projT2 x := by rw [projT2_add, hpk, add_zero]
  rw [← hpeq]
  exact (torusChart2 c).right_inv' hx

noncomputable instance torusChartedSpace : ChartedSpace (Rn 2) T2 where
  atlas := Set.range torusChart2
  chartAt x := torusChart2 (Classical.choose (projT2_surjective x))
  mem_chart_source x := by
    have hx := Classical.choose_spec (projT2_surjective x)
    simpa [hx] using projT2_mem_torusChart2_source (Classical.choose (projT2_surjective x))
  chart_mem_atlas x := ⟨Classical.choose (projT2_surjective x), rfl⟩

lemma torus_transition_fderiv {e₁ e₂ : OpenPartialHomeomorph T2 (Rn 2)}
    (he₁ : e₁ ∈ atlas (Rn 2) T2) (he₂ : e₂ ∈ atlas (Rn 2) T2)
    {x : Rn 2} (hx : e₁.symm x ∈ e₂.source) :
    fderiv ℝ (e₂ ∘ e₁.symm) x = ContinuousLinearMap.id ℝ (Rn 2) := by
  rcases he₁ with ⟨c₁, rfl⟩
  rcases he₂ with ⟨c₂, rfl⟩
  obtain ⟨k, hk⟩ := torusChart2_comp_projT2_eventuallyEq c₂ x hx
  have hfeq : fderiv ℝ (torusChart2 c₂ ∘ (torusChart2 c₁).symm) x =
      fderiv ℝ (fun y : Rn 2 => y + k) x := hk.fderiv_eq
  rw [hfeq]
  simp

lemma torus_transition_contDiffOn (c₁ c₂ : Rn 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) ((torusChart2 c₁).symm.trans (torusChart2 c₂))
      ((torusChart2 c₁).symm.trans (torusChart2 c₂)).source := by
  intro x hx
  obtain ⟨k, hk⟩ := torusChart2_comp_projT2_eventuallyEq c₂ x hx.2
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Rn 2 => y + k) x := contDiffAt_id.add contDiffAt_const
  exact (hcd.congr_of_eventuallyEq hk).contDiffWithinAt

noncomputable instance torusIsManifold :
    IsManifold (modelWithCornersSelf ℝ (Rn 2)) (⊤ : ℕ∞) T2 where
  compatible := by
    rintro e₁ e₂ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
    constructor
    · simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
        torus_transition_contDiffOn c₁ c₂
    · simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
        torus_transition_contDiffOn c₂ c₁

-- =========================================================================
-- Section 2: Conformal oscillating metrics `gSeq k` on `T2`
-- =========================================================================

/-- Oscillating conformal factor `u_k(x) = sin((k+1) x_0) / (k+1)^2`. -/
noncomputable def uFn (k : ℕ) (x : Rn 2) : ℝ :=
  Real.sin (((k + 1 : ℕ) : ℝ) * x 0) / (((k + 1 : ℕ) : ℝ) ^ 2)

lemma uFn_contDiff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (uFn k) := by
  unfold uFn
  refine (Real.contDiff_sin.comp
    (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Fin 2)))).div_const _

lemma uFn_abs_le (k : ℕ) (x : Rn 2) : |uFn k x| ≤ 1 / (((k + 1 : ℕ) : ℝ) ^ 2) := by
  unfold uFn
  have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    positivity
  rw [abs_div, abs_of_pos hk]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hk.le

lemma uFn_abs_le_one (k : ℕ) (x : Rn 2) : |uFn k x| ≤ 1 := by
  refine (uFn_abs_le k x).trans ?_
  have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    nlinarith
  exact div_le_one_of_le₀ h1 (by positivity)

lemma uFn_eq_of_projT2_eq (k : ℕ) {x y : Rn 2} (hxy : projT2 x = projT2 y) :
    uFn k x = uFn k y := by
  have h0 : (x 0 : AddCircle (2 * Real.pi)) = (y 0 : AddCircle (2 * Real.pi)) :=
    congrFun hxy 0
  have hsub : ((x 0 - y 0 : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
    rw [AddCircle.coe_sub, h0, sub_self]
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hsub
  rcases hsub with ⟨m, hm⟩
  have hx0 : x 0 = y 0 + (m : ℝ) * (2 * Real.pi) := by
    have hm' : (m : ℝ) * (2 * Real.pi) = x 0 - y 0 := by simpa [zsmul_eq_mul] using hm
    linarith
  unfold uFn
  rw [hx0, mul_add]
  have hper : ((k + 1 : ℕ) : ℝ) * ((m : ℝ) * (2 * Real.pi)) =
      (((k + 1 : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [hper, Real.sin_add_int_mul_two_pi]

lemma pderivR_uFn (k : ℕ) (x : Rn 2) (a : Fin 2) :
    pderivR (uFn k) x a =
      if a = 0 then Real.cos (((k + 1 : ℕ) : ℝ) * x 0) / ((k + 1 : ℕ) : ℝ) else 0 := by
  let c : ℝ := ((k + 1 : ℕ) : ℝ)
  have hc : c ≠ 0 := by positivity
  let L : Rn 2 →L[ℝ] ℝ :=
    (Real.cos (c * x 0) / c) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)
  have hfd : HasFDerivAt (uFn k) L x := by
    have h0 : HasFDerivAt (fun y : Rn 2 => c * y 0)
        (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)) x := by
      simpa using
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ)
          (0 : Fin 2)).hasFDerivAt.const_mul c
    have hsin : HasFDerivAt (fun y : Rn 2 => Real.sin (c * y 0))
        (Real.cos (c * x 0) •
          (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2))) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (c * x 0)).comp_hasFDerivAt x h0
    have hdiv : HasFDerivAt (fun y : Rn 2 => Real.sin (c * y 0) / c ^ 2)
        ((c ^ 2)⁻¹ •
          (Real.cos (c * x 0) •
            (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)))) x := by
      simpa [div_eq_inv_mul] using hsin.const_mul (c ^ 2)⁻¹
    have hL : (c ^ 2)⁻¹ •
        (Real.cos (c * x 0) •
          (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2))) = L := by
      ext v
      simp only [L, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]
      field_simp [hc]
    rw [hL] at hdiv
    exact hdiv
  rw [pderivR, hfd.fderiv]
  rcases fin2_cases a with rfl | rfl <;> simp [L, c]

lemma pderivR_pderivR_uFn (k : ℕ) (x : Rn 2) (a b : Fin 2) :
    pderivR (fun y => pderivR (uFn k) y b) x a =
      if a = 0 ∧ b = 0 then -Real.sin (((k + 1 : ℕ) : ℝ) * x 0) else 0 := by
  let c : ℝ := ((k + 1 : ℕ) : ℝ)
  have hc : c ≠ 0 := by positivity
  rcases fin2_cases b with rfl | rfl
  · have hfun : (fun y : Rn 2 => pderivR (uFn k) y 0) =
        (fun y : Rn 2 => Real.cos (c * y 0) / c) := by
      funext y; simp [pderivR_uFn, c]
    rw [hfun]
    let L : Rn 2 →L[ℝ] ℝ :=
      (-Real.sin (c * x 0)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)
    have hfd : HasFDerivAt (fun y : Rn 2 => Real.cos (c * y 0) / c) L x := by
      have h0 : HasFDerivAt (fun y : Rn 2 => c * y 0)
          (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)) x := by
        simpa using
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ)
            (0 : Fin 2)).hasFDerivAt.const_mul c
      have hcos : HasFDerivAt (fun y : Rn 2 => Real.cos (c * y 0))
          ((-Real.sin (c * x 0)) •
            (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2))) x := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_cos (c * x 0)).comp_hasFDerivAt x h0
      have hdiv : HasFDerivAt (fun y : Rn 2 => Real.cos (c * y 0) / c)
          (c⁻¹ • ((-Real.sin (c * x 0)) •
            (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)))) x := by
        simpa [div_eq_inv_mul] using hcos.const_mul c⁻¹
      have hL : c⁻¹ • ((-Real.sin (c * x 0)) •
          (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2))) = L := by
        ext v
        simp only [L, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
          smul_eq_mul]
        field_simp [hc]
      rw [hL] at hdiv
      exact hdiv
    rw [pderivR, hfd.fderiv]
    rcases fin2_cases a with rfl | rfl <;> simp [L, c]
  · have hfun : (fun y : Rn 2 => pderivR (uFn k) y 1) = fun _ => 0 := by
      funext y; simp [pderivR_uFn]
    rw [hfun, pderivR]
    simp

/-- Local matrix of `gSeq k`: `exp(2 u_k(x)) • I₂`. -/
noncomputable def gSeqMat (k : ℕ) (x : Rn 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.exp (2 * uFn k x) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Sequence of smooth Riemannian metrics `g_k = e^{2 u_k} (dx² + dy²)` on `T2`. -/
noncomputable def gSeq (k : ℕ) : RiemannianMetric 2 T2 where
  val _ := gSeqMat k
  smooth _ _ a b := by
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Rn 2 => gSeqMat k x a b) := by
      have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun x : Rn 2 => Real.exp (2 * uFn k x)) :=
        Real.contDiff_exp.comp (contDiff_const.mul (uFn_contDiff k))
      simpa [gSeqMat, Matrix.smul_apply, smul_eq_mul] using hexp.mul contDiff_const
    exact hcd.contDiffOn
  symm _ _ _ _ := by
    ext a b
    simp [gSeqMat, Matrix.one_apply, eq_comm]
  posDef _ _ x _ v hv := by
    have hq : quadForm (gSeqMat k x) v v =
        Real.exp (2 * uFn k x) * (v 0 ^ 2 + v 1 ^ 2) := by
      simp [quadForm, gSeqMat, Fin.sum_univ_two]
      ring
    rw [hq]
    refine mul_pos (Real.exp_pos _) ?_
    have hex : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
    rcases hex with h0 | h1
    · positivity
    · positivity
  compat e₁ he₁ e₂ he₂ x hx u v := by
    have hfd := torus_transition_fderiv he₁ he₂ hx.2
    rcases he₁ with ⟨c₁, rfl⟩
    rcases he₂ with ⟨c₂, rfl⟩
    have hpt : projT2 (torusChart2 c₂ (projT2 x)) = projT2 x := (torusChart2 c₂).left_inv' hx.2
    have hu : uFn k (torusChart2 c₂ (projT2 x)) = uFn k x := uFn_eq_of_projT2_eq k hpt
    rw [hfd]
    change quadForm (gSeqMat k x) u v =
      quadForm (gSeqMat k (torusChart2 c₂ (projT2 x)))
        (ContinuousLinearMap.id ℝ (Rn 2) u) (ContinuousLinearMap.id ℝ (Rn 2) v)
    simp [gSeqMat, hu]

lemma gSeqMat_inv (k : ℕ) (x : Rn 2) :
    (gSeqMat k x)⁻¹ = Real.exp (-2 * uFn k x) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hdet : (gSeqMat k x).det = Real.exp (2 * uFn k x) ^ 2 := by
    simp [gSeqMat]
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, hdet]
  ext a b
  have hexp : Real.exp (2 * uFn k x) ≠ 0 := (Real.exp_pos _).ne'
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    simp [gSeqMat, Ring.inverse_eq_inv', Real.exp_neg] <;> field_simp [hexp]

lemma pderivR_gSeqMat (k : ℕ) (x : Rn 2) (a b c : Fin 2) :
    pderivR (fun y => gSeqMat k y b c) x a =
      if b = c then 2 * Real.exp (2 * uFn k x) * pderivR (uFn k) x a else 0 := by
  by_cases hbc : b = c
  · subst hbc
    have hfun : (fun y : Rn 2 => gSeqMat k y b b) = fun y => Real.exp (2 * uFn k y) := by
      funext y; simp [gSeqMat]
    rw [hfun, if_pos rfl]
    have hu_diff : DifferentiableAt ℝ (uFn k) x :=
      (uFn_contDiff k).contDiffAt.differentiableAt (by simp)
    have hfd : HasFDerivAt (fun y : Rn 2 => Real.exp (2 * uFn k y))
        (Real.exp (2 * uFn k x) • ((2 : ℝ) • fderiv ℝ (uFn k) x)) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (2 * uFn k x)).comp_hasFDerivAt x (hu_diff.hasFDerivAt.const_mul 2)
    rw [pderivR, hfd.fderiv, pderivR]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · have hfun : (fun y : Rn 2 => gSeqMat k y b c) = fun _ => 0 := by
      funext y; simp [gSeqMat, hbc]
    rw [hfun, if_neg hbc, pderivR]
    simp

lemma christoffel_gSeqMat (k : ℕ) (x : Rn 2) (a b c : Fin 2) :
    christoffel (gSeqMat k) x a b c =
      pderivR (uFn k) x a * (if b = c then 1 else 0) +
      pderivR (uFn k) x b * (if a = c then 1 else 0) -
      pderivR (uFn k) x c * (if a = b then 1 else 0) := by
  unfold christoffel
  rw [gSeqMat_inv]
  have hexp_ne : Real.exp (2 * uFn k x) ≠ 0 := (Real.exp_pos _).ne'
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    rcases fin2_cases c with rfl | rfl <;>
    simp [pderivR_gSeqMat, Matrix.one_apply, Real.exp_neg] <;>
    field_simp [hexp_ne]

lemma riemannUp_gSeqMat (k : ℕ) (x : Rn 2) (a b c d : Fin 2) :
    riemannUp (gSeqMat k) x a b c d =
      if a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 1 then -Real.sin (((k + 1 : ℕ) : ℝ) * x 0)
      else if a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1 then Real.sin (((k + 1 : ℕ) : ℝ) * x 0)
      else if a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 0 then Real.sin (((k + 1 : ℕ) : ℝ) * x 0)
      else if a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 0 then -Real.sin (((k + 1 : ℕ) : ℝ) * x 0)
      else 0 := by
  unfold riemannUp
  have hp0 : ∀ y : Rn 2, pderivR (uFn k) y 1 = 0 := fun y => by simp [pderivR_uFn]
  have hpd_neg0 : pderivR (fun z => -pderivR (uFn k) z 0) x 0 =
      -pderivR (fun z => pderivR (uFn k) z 0) x 0 := by
    simp [pderivR]
  have hpd_neg1 : pderivR (fun z => -pderivR (uFn k) z 0) x 1 =
      -pderivR (fun z => pderivR (uFn k) z 0) x 1 := by
    simp [pderivR]
  have hpd_zero : ∀ p : Fin 2, pderivR (fun _ : Rn 2 => (0 : ℝ)) x p = 0 := fun p => by
    simp [pderivR]
  rcases fin2_cases a with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    rcases fin2_cases c with rfl | rfl <;> rcases fin2_cases d with rfl | rfl <;>
    simp [Fin.sum_univ_two, christoffel_gSeqMat, hp0, hpd_neg0, hpd_neg1, hpd_zero,
      pderivR_pderivR_uFn]

lemma secCurv_gSeqMat (k : ℕ) (x u v : Rn 2)
    (hden : 0 < quadForm (gSeqMat k x) u u * quadForm (gSeqMat k x) v v -
      (quadForm (gSeqMat k x) u v) ^ 2) :
    secCurv (gSeqMat k) x u v =
      Real.exp (-2 * uFn k x) * Real.sin (((k + 1 : ℕ) : ℝ) * x 0) := by
  unfold secCurv riemannDown
  have hnum :
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
        (∑ e : Fin 2, gSeqMat k x d e * riemannUp (gSeqMat k) x a b c e) *
          u a * v b * u c * v d) =
      -Real.exp (2 * uFn k x) * Real.sin (((k + 1 : ℕ) : ℝ) * x 0) *
        (u 0 * v 1 - u 1 * v 0) ^ 2 := by
    simp [Fin.sum_univ_two, gSeqMat, riemannUp_gSeqMat]
    ring
  have hden_eq :
      quadForm (gSeqMat k x) u u * quadForm (gSeqMat k x) v v -
        (quadForm (gSeqMat k x) u v) ^ 2 =
      Real.exp (2 * uFn k x) ^ 2 * (u 0 * v 1 - u 1 * v 0) ^ 2 := by
    simp [quadForm, gSeqMat, Fin.sum_univ_two]
    ring
  rw [hnum, hden_eq]
  have hden_ne : Real.exp (2 * uFn k x) ^ 2 * (u 0 * v 1 - u 1 * v 0) ^ 2 ≠ 0 := by
    rw [← hden_eq]; exact hden.ne'
  have hdet_ne : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    intro h0; apply hden_ne; simp [h0]
  have hexp_ne : Real.exp (2 * uFn k x) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_neg : Real.exp (-2 * uFn k x) = (Real.exp (2 * uFn k x))⁻¹ := by
    rw [show -2 * uFn k x = -(2 * uFn k x) by ring, Real.exp_neg]
  rw [hexp_neg]
  field_simp [hdet_ne, hexp_ne]

lemma hasBoundedSecCurv_gSeq (k : ℕ) : HasBoundedSecCurv 2 T2 (gSeq k) (Real.exp 2) := by
  intro e _ x _ u v hden
  change |secCurv (gSeqMat k) x u v| ≤ Real.exp 2
  rw [secCurv_gSeqMat k x u v hden, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : Real.exp (-2 * uFn k x) ≤ Real.exp 2 := by
    refine Real.exp_le_exp.mpr ?_
    have := (abs_le.mp (uFn_abs_le_one k x)).1
    linarith
  have h2 : |Real.sin (((k + 1 : ℕ) : ℝ) * x 0)| ≤ 1 := Real.abs_sin_le_one _
  nlinarith [Real.exp_pos (-2 * uFn k x), abs_nonneg (Real.sin (((k + 1 : ℕ) : ℝ) * x 0))]

lemma hasBoundedDiameter_gSeq (k : ℕ) :
    HasBoundedDiameter 2 T2 (gSeq k) (Real.exp 1 * (4 * Real.pi)) := by
  intro p q
  let a : Rn 2 := fun i => (AddCircle.equivIco (2 * Real.pi) 0 (p i) : ℝ)
  let b : Rn 2 := fun i => (AddCircle.equivIco (2 * Real.pi) 0 (q i) : ℝ)
  have ha_proj : projT2 a = p :=
    funext fun i => (AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply (p i)
  have hb_proj : projT2 b = q :=
    funext fun i => (AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply (q i)
  have ha_mem : ∀ i, a i ∈ Set.Ico 0 (2 * Real.pi) := fun i => by
    simpa [a] using (AddCircle.equivIco (2 * Real.pi) 0 (p i)).2
  have hb_mem : ∀ i, b i ∈ Set.Ico 0 (2 * Real.pi) := fun i => by
    simpa [b] using (AddCircle.equivIco (2 * Real.pi) 0 (q i)).2
  let seg : ℝ → Rn 2 := fun t i => (1 - t) * a i + t * b i
  let γ : ℝ → T2 := projT2 ∘ seg
  have hseg_cont : Continuous seg :=
    continuous_pi fun i =>
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
  have hseg_deriv : ∀ t : ℝ, HasDerivAt seg (b - a) t := by
    intro t
    rw [hasDerivAt_pi]
    intro i
    have h1 : HasDerivAt (fun s : ℝ => (1 - s) * a i + s * b i) ((0 - 1) * a i + 1 * b i) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (a i)).add
        ((hasDerivAt_id t).mul_const (b i))
    change HasDerivAt (fun s : ℝ => (1 - s) * a i + s * b i) (b i - a i) t
    convert h1 using 1
    ring
  have hγ_smooth :
      ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ (Rn 2)) (⊤ : ℕ∞) γ := by
    rw [contMDiff_iff]
    refine ⟨continuous_projT2.comp hseg_cont, fun t₀ y => ?_⟩
    intro t ht
    rcases chart_mem_atlas (Rn 2) y with ⟨c, hc⟩
    have ht' : projT2 (seg t) ∈ (torusChart2 c).source := by
      have h2 : γ t ∈ (chartAt (Rn 2) y).source := by
        simpa [extChartAt, chartAt_self_eq] using ht.2
      rw [← hc] at h2; exact h2
    obtain ⟨kVec, hkVec⟩ := torusChart2_comp_projT2_eventuallyEq c (seg t) ht'
    have hcomp : ((torusChart2 c ∘ projT2) ∘ seg) =ᶠ[𝓝 t] (fun s => seg s + kVec) :=
      hkVec.comp_tendsto hseg_cont.continuousAt
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun s : ℝ => seg s + kVec) t := by
      refine (contDiff_pi.2 fun i => ?_).contDiffAt.add contDiffAt_const
      exact ((contDiff_const.sub contDiff_id).mul contDiff_const).add
        (contDiff_id.mul contDiff_const)
    have hfun : (extChartAt (modelWithCornersSelf ℝ (Rn 2)) y ∘ γ ∘
        (extChartAt (modelWithCornersSelf ℝ ℝ) t₀).symm) = ((torusChart2 c ∘ projT2) ∘ seg) := by
      funext s
      change (chartAt (Rn 2) y) (γ s) = torusChart2 c (projT2 (seg s))
      rw [← hc]; rfl
    rw [hfun]
    exact (hcd.congr_of_eventuallyEq hcomp).contDiffWithinAt
  have hγ0 : γ 0 = p := by
    have : seg 0 = a := by funext i; simp [seg]
    simp [γ, this, ha_proj]
  have hγ1 : γ 1 = q := by
    have : seg 1 = b := by funext i; simp [seg]
    simp [γ, this, hb_proj]
  refine ⟨γ, hγ_smooth, hγ0, hγ1, ?_⟩
  -- Bound the integrand pointwise by `exp 1 * (4 * π)` and integrate over `[0, 1]`.
  unfold curveLength
  have hderiv_chart : ∀ t : ℝ, deriv (chartAt (Rn 2) (γ t) ∘ γ) t = b - a := by
    intro t
    rcases chart_mem_atlas (Rn 2) (γ t) with ⟨c, hc⟩
    have hmem : projT2 (seg t) ∈ (torusChart2 c).source := by
      rw [hc]; exact mem_chart_source (Rn 2) (γ t)
    obtain ⟨kVec, hkVec⟩ := torusChart2_comp_projT2_eventuallyEq c (seg t) hmem
    have hcomp : (chartAt (Rn 2) (γ t) ∘ γ) =ᶠ[𝓝 t] (fun s => seg s + kVec) := by
      rw [← hc]
      exact hkVec.comp_tendsto hseg_cont.continuousAt
    rw [hcomp.deriv_eq]
    exact ((hseg_deriv t).add_const kVec).deriv
  have hpt_eq : ∀ t : ℝ,
      Real.sqrt (quadForm (gSeqMat k (chartAt (Rn 2) (γ t) (γ t)))
        (deriv (chartAt (Rn 2) (γ t) ∘ γ) t) (deriv (chartAt (Rn 2) (γ t) ∘ γ) t)) =
      Real.exp (uFn k (seg t)) * Real.sqrt ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := by
    intro t
    rw [hderiv_chart t]
    rcases chart_mem_atlas (Rn 2) (γ t) with ⟨c, hc⟩
    have hpt : projT2 (chartAt (Rn 2) (γ t) (γ t)) = projT2 (seg t) := by
      have hmem := mem_chart_source (Rn 2) (γ t)
      rw [← hc] at hmem ⊢
      exact (torusChart2 c).left_inv' hmem
    have hu : uFn k (chartAt (Rn 2) (γ t) (γ t)) = uFn k (seg t) := uFn_eq_of_projT2_eq k hpt
    have hq : quadForm (gSeqMat k (chartAt (Rn 2) (γ t) (γ t))) (b - a) (b - a) =
        (Real.exp (uFn k (seg t))) ^ 2 * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := by
      simp [quadForm, gSeqMat, hu, Fin.sum_univ_two, two_mul, Real.exp_add]
      ring
    rw [hq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  have hfun_eq : (fun t : ℝ => Real.sqrt (quadForm ((gSeq k).val (chartAt (Rn 2) (γ t))
      (chartAt (Rn 2) (γ t) (γ t))) (deriv (chartAt (Rn 2) (γ t) ∘ γ) t)
      (deriv (chartAt (Rn 2) (γ t) ∘ γ) t))) =
      (fun t : ℝ => Real.exp (uFn k (seg t)) * Real.sqrt ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2)) :=
    funext hpt_eq
  rw [hfun_eq]
  have hcont : Continuous (fun t : ℝ =>
      Real.exp (uFn k (seg t)) * Real.sqrt ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2)) :=
    (Real.continuous_exp.comp ((uFn_contDiff k).continuous.comp hseg_cont)).mul continuous_const
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.exp (uFn k (seg t)) * Real.sqrt ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) ≤
        Real.exp 1 * (4 * Real.pi) := by
    intro t _
    have hexp : Real.exp (uFn k (seg t)) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr (abs_le.mp (uFn_abs_le_one k (seg t))).2
    have hdiff0 : |b 0 - a 0| ≤ 2 * Real.pi := by
      have ha0 := ha_mem 0; have hb0 := hb_mem 0
      rw [abs_le]; constructor <;> linarith [ha0.1, ha0.2, hb0.1, hb0.2]
    have hdiff1 : |b 1 - a 1| ≤ 2 * Real.pi := by
      have ha1 := ha_mem 1; have hb1 := hb_mem 1
      rw [abs_le]; constructor <;> linarith [ha1.1, ha1.2, hb1.1, hb1.2]
    have hsq : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 ≤ (4 * Real.pi) ^ 2 := by
      have s0 : (b 0 - a 0) ^ 2 ≤ (2 * Real.pi) ^ 2 := by
        nlinarith [abs_le.mp hdiff0]
      have s1 : (b 1 - a 1) ^ 2 ≤ (2 * Real.pi) ^ 2 := by
        nlinarith [abs_le.mp hdiff1]
      nlinarith [Real.pi_pos]
    have hsqrt : Real.sqrt ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) ≤ 4 * Real.pi := by
      calc Real.sqrt ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2)
          ≤ Real.sqrt ((4 * Real.pi) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 4 * Real.pi := Real.sqrt_sq (by positivity)
    exact mul_le_mul hexp hsqrt (Real.sqrt_nonneg _) (Real.exp_pos 1).le
  calc ∫ t in (0 : ℝ)..1,
        Real.exp (uFn k (seg t)) * Real.sqrt ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2)
      ≤ ∫ _t in (0 : ℝ)..1, Real.exp 1 * (4 * Real.pi) :=
        intervalIntegral.integral_mono_on zero_le_one
          (hcont.intervalIntegrable 0 1) intervalIntegrable_const hbound
    _ = Real.exp 1 * (4 * Real.pi) := by simp

/-- Reference square `[0, π] × [0, π]` inside `E0.target`. -/
def Q0 : Set (Rn 2) := {x : Rn 2 | x 0 ∈ Set.Icc 0 Real.pi ∧ x 1 ∈ Set.Icc 0 Real.pi}

/-- Reference chart on `T2` centered at `(π/2, π/2)` whose target contains `Q0`. -/
noncomputable def E0 : OpenPartialHomeomorph T2 (Rn 2) :=
  torusChart2 (fun _ => Real.pi / 2)

lemma Q0_subset_E0_target : Q0 ⊆ E0.target := by
  intro x hx i
  have hi : x i ∈ Set.Icc 0 Real.pi := by fin_cases i <;> [exact hx.1; exact hx.2]
  change x i ∈ (circleChart2Pi (Real.pi / 2)).target
  simp only [circleChart2Pi, OpenPartialHomeomorph.symm_target,
    AddCircle.openPartialHomeomorphCoe_source, Set.mem_Ioo]
  constructor <;> linarith [hi.1, hi.2, Real.pi_pos]

lemma measurableSet_Q0 : MeasurableSet Q0 :=
  (measurableSet_Icc.preimage (measurable_pi_apply 0)).inter
    (measurableSet_Icc.preimage (measurable_pi_apply 1))

lemma isCompact_Q0 : IsCompact Q0 := by
  have heq : Q0 = Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0 : ℝ) Real.pi) := by
    ext x
    simp only [Q0, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_true_left, Fin.forall_fin_two]
  rw [heq]
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- Integral of a continuous function over a box `{x | x 0 ∈ [a, b] ∧ x 1 ∈ [c, d]}` equals the
iterated interval integral. -/
lemma setIntegral_box_eq_iterated {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : Rn 2 → ℝ} (hF : ContinuousOn F {x : Rn 2 | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d}) :
    ∫ x in {x : Rn 2 | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d}, F x =
      ∫ x₀ in a..b, ∫ x₁ in c..d, F ![x₀, x₁] := by
  let B : Set (Rn 2) := {x : Rn 2 | x 0 ∈ Set.Icc a b ∧ x 1 ∈ Set.Icc c d}
  let Pset : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc c d
  have hB_eq : B = MeasurableEquiv.finTwoArrow ⁻¹' Pset := by
    ext x
    simp only [B, Pset, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq,
      MeasurableEquiv.finTwoArrow_apply]
  have hmp := MeasureTheory.volume_preserving_finTwoArrow ℝ
  have h1 : ∫ x in B, F x = ∫ p in Pset, F ![p.1, p.2] := by
    rw [hB_eq]
    have hcomp : (fun x : Rn 2 => F x) =
        (fun p : ℝ × ℝ => F ![p.1, p.2]) ∘ MeasurableEquiv.finTwoArrow := by
      funext x
      have hx : ![x 0, x 1] = x := by funext i; fin_cases i <;> rfl
      simp [MeasurableEquiv.finTwoArrow, hx]
    rw [hcomp]
    exact (hmp.setIntegral_preimage_emb (MeasurableEquiv.finTwoArrow).measurableEmbedding
      (fun p : ℝ × ℝ => F ![p.1, p.2]) Pset)
  rw [h1]
  have hF_prod : ContinuousOn (fun p : ℝ × ℝ => F ![p.1, p.2]) Pset := by
    have hmap : Continuous (fun p : ℝ × ℝ => (![p.1, p.2] : Rn 2)) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    exact hF.comp hmap.continuousOn fun p hp => ⟨hp.1, hp.2⟩
  have hint : IntegrableOn (fun p : ℝ × ℝ => F ![p.1, p.2]) Pset volume :=
    hF_prod.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [MeasureTheory.setIntegral_prod (fun p : ℝ × ℝ => F ![p.1, p.2]) hint]
  have hIcc_eq_Ioc : ∀ {u v : ℝ} (huv : u ≤ v) (g : ℝ → ℝ),
      ∫ t in Set.Icc u v, g t = ∫ t in u..v, g t := fun huv g => by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le huv]
  rw [hIcc_eq_Ioc hab]
  refine intervalIntegral.integral_congr fun x₀ _ => ?_
  exact hIcc_eq_Ioc hcd _

lemma hasVolumeLowerBound_gSeq (k : ℕ) : HasVolumeLowerBound 2 T2 (gSeq k) 1 := by
  refine ⟨1, fun _ => E0, fun _ => Q0, fun _ => ⟨_, rfl⟩, fun _ => Q0_subset_E0_target,
    fun _ => measurableSet_Q0, fun i j hij => (hij (Subsingleton.elim i j)).elim, ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hdet : ∀ x : Rn 2, Real.sqrt ((gSeq k).val E0 x).det = Real.exp (2 * uFn k x) := by
    intro x
    change Real.sqrt (gSeqMat k x).det = Real.exp (2 * uFn k x)
    have hd : (gSeqMat k x).det = Real.exp (2 * uFn k x) ^ 2 := by
      simp [gSeqMat]
    rw [hd, Real.sqrt_sq (Real.exp_pos _).le]
  simp_rw [hdet]
  have hcont : Continuous (fun x : Rn 2 => Real.exp (2 * uFn k x)) :=
    Real.continuous_exp.comp (continuous_const.mul (uFn_contDiff k).continuous)
  have hge : ∀ x ∈ Q0, Real.exp (-2) ≤ Real.exp (2 * uFn k x) := fun x _ =>
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp (uFn_abs_le_one k x)).1])
  have hint_const : IntegrableOn (fun _ : Rn 2 => Real.exp (-2)) Q0 volume :=
    continuousOn_const.integrableOn_compact isCompact_Q0
  have hint_exp : IntegrableOn (fun x : Rn 2 => Real.exp (2 * uFn k x)) Q0 volume :=
    hcont.continuousOn.integrableOn_compact isCompact_Q0
  have hmono : ∫ _x in Q0, Real.exp (-2) ≤ ∫ x in Q0, Real.exp (2 * uFn k x) :=
    MeasureTheory.setIntegral_mono_on hint_const hint_exp measurableSet_Q0 hge
  have hvol_const : ∫ _x in Q0, Real.exp (-2) = Real.pi ^ 2 * Real.exp (-2) := by
    dsimp only [Q0]
    rw [setIntegral_box_eq_iterated Real.pi_pos.le Real.pi_pos.le continuousOn_const]
    simp; ring
  rw [hvol_const] at hmono
  refine le_trans ?_ hmono
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : Real.exp 2 < 9 := by
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith [Real.exp_pos 1]
  have hinv : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
  rw [hinv]
  have h9 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
  have hpos : 0 < Real.exp 2 := Real.exp_pos 2
  rw [← div_eq_mul_inv, one_le_div hpos]
  linarith

-- =========================================================================
-- Section 3: 2D Riemannian differential geometry lemmas on `ℝ²`
-- =========================================================================

lemma det_pos_of_symm_posDef {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : A.IsSymm) (hpos : ∀ v : Rn 2, v ≠ 0 → 0 < quadForm A v v) :
    0 < A.det := by
  have h00 : 0 < A 0 0 := by
    have h := hpos ![1, 0] (by intro h; have := congrFun h 0; norm_num at this)
    simpa [quadForm, Fin.sum_univ_two] using h
  have h10 : A 1 0 = A 0 1 := by
    have := congrFun (congrFun hsym.eq 0) 1
    simpa [Matrix.transpose_apply] using this
  let v : Rn 2 := ![-A 0 1, A 0 0]
  have hv : v ≠ 0 := by
    intro h; have := congrFun h 1; simp [v] at this; linarith
  have hqv := hpos v hv
  have hcalc : quadForm A v v = A 0 0 * A.det := by
    simp [quadForm, Matrix.det_fin_two, v, h10, Fin.sum_univ_two]
    ring
  rw [hcalc] at hqv
  nlinarith

lemma inv_fin_two_eq {A : Matrix (Fin 2) (Fin 2) ℝ} (_hdet : A.det ≠ 0) :
    A⁻¹ = !![A 1 1 / A.det, -A 0 1 / A.det; -A 1 0 / A.det, A 0 0 / A.det] := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Ring.inverse_eq_inv', div_eq_inv_mul]

/-- Jacobian matrix `J(x)_{α a} = ∂_a ψ_α(x)` of a map `ψ : Rn 2 → Rn 2`. -/
noncomputable def jacMat (ψ : Rn 2 → Rn 2) (x : Rn 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun α a => pderivR (fun y => ψ y α) x a

lemma fderiv_apply_eq_jacMat {ψ : Rn 2 → Rn 2} {x : Rn 2} (hdiff : DifferentiableAt ℝ ψ x)
    (v : Rn 2) (α : Fin 2) :
    fderiv ℝ ψ x v α = ∑ a : Fin 2, jacMat ψ x α a * v a := by
  have hv : v = v 0 • Pi.single (0 : Fin 2) (1 : ℝ) + v 1 • Pi.single (1 : Fin 2) (1 : ℝ) := by
    funext i; fin_cases i <;> simp
  have hproj : ∀ a : Fin 2, fderiv ℝ ψ x (Pi.single a 1) α = jacMat ψ x α a := by
    intro a
    change fderiv ℝ ψ x (Pi.single a 1) α = fderiv ℝ (fun y => ψ y α) x (Pi.single a 1)
    have hcomp := ((ContinuousLinearMap.proj (R := ℝ) α).hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
    have := congrArg (fun L : Rn 2 →L[ℝ] ℝ => L (Pi.single a 1)) hcomp
    simpa [Function.comp_def] using this.symm
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, hproj]
  ring

lemma fderiv_det_eq_jacMat_det {ψ : Rn 2 → Rn 2} {x : Rn 2} (hdiff : DifferentiableAt ℝ ψ x) :
    (fderiv ℝ ψ x).det = (jacMat ψ x).det := by
  let b := Pi.basisFun ℝ (Fin 2)
  change (fderiv ℝ ψ x).toLinearMap.det = (jacMat ψ x).det
  rw [← LinearMap.det_toMatrix b]
  congr 1
  ext α a
  rw [LinearMap.toMatrix_apply]
  change (b.repr (fderiv ℝ ψ x (b a))) α = jacMat ψ x α a
  have hba : b a = Pi.single a (1 : ℝ) := Pi.basisFun_apply ℝ (Fin 2) a
  rw [hba, Pi.basisFun_repr]
  have := fderiv_apply_eq_jacMat hdiff (Pi.single a 1) α
  simpa [Fin.sum_univ_two, Pi.single_apply] using this

lemma pderivR_comm_of_contDiffAt {f : Rn 2 → ℝ} {x : Rn 2}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (a b : Fin 2) :
    pderivR (fun y => pderivR f y b) x a = pderivR (fun y => pderivR f y a) x b := by
  have h2 : (minSmoothness ℝ 2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  have hsym := (hf.isSymmSndFDerivAt h2).eq (Pi.single a 1) (Pi.single b 1)
  have happly : ∀ c d : Fin 2,
      pderivR (fun y => pderivR f y d) x c =
        fderiv ℝ (fderiv ℝ f) x (Pi.single c 1) (Pi.single d 1) := by
    intro c d
    have hL : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single d (1 : ℝ))).hasFDerivAt.comp x
      hL.hasFDerivAt).fderiv
    have := congrArg (fun M : Rn 2 →L[ℝ] ℝ => M (Pi.single c 1)) hcomp
    simpa [pderivR, Function.comp_def] using this
  rw [happly a b, happly b a, hsym]

lemma pderivR_contDiffOn {f : Rn 2 → ℝ} {U : Set (Rn 2)}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hU : IsOpen U) (a : Fin 2) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => pderivR f y a) U := by
  have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ))).contDiff.comp_contDiffOn hfd

lemma pderivR_continuousOn_of_c1 {f : Rn 2 → ℝ} {U : Set (Rn 2)}
    (hf : ContDiffOn ℝ 1 f U) (hU : IsOpen U) (a : Fin 2) :
    ContinuousOn (fun y => pderivR f y a) U := by
  have hfd : ContDiffOn ℝ 0 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ))).continuous.comp_continuousOn
    hfd.continuousOn

lemma diffAt_mul {f g : Rn 2 → ℝ} {x : Rn 2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun y => f y * g y) x := hf.mul hg

lemma pderivR_add_of_diff {f g : Rn 2 → ℝ} {x : Rn 2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Fin 2) :
    pderivR (fun y => f y + g y) x a = pderivR f x a + pderivR g x a := by
  have h : HasFDerivAt (fun y => f y + g y) (fderiv ℝ f x + fderiv ℝ g x) x :=
    hf.hasFDerivAt.add hg.hasFDerivAt
  simp [pderivR, h.fderiv]

lemma pderivR_sub_of_diff {f g : Rn 2 → ℝ} {x : Rn 2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Fin 2) :
    pderivR (fun y => f y - g y) x a = pderivR f x a - pderivR g x a := by
  have h : HasFDerivAt (fun y => f y - g y) (fderiv ℝ f x - fderiv ℝ g x) x :=
    hf.hasFDerivAt.sub hg.hasFDerivAt
  simp [pderivR, h.fderiv]

lemma pderivR_mul_of_diff {f g : Rn 2 → ℝ} {x : Rn 2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (a : Fin 2) :
    pderivR (fun y => f y * g y) x a = pderivR f x a * g x + f x * pderivR g x a := by
  have h : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  simp [pderivR, h.fderiv]
  ring

lemma pderivR_sum_of_diff {ι : Type*} {s : Finset ι} {f : ι → Rn 2 → ℝ} {x : Rn 2}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (a : Fin 2) :
    pderivR (fun y => ∑ i ∈ s, f i y) x a = ∑ i ∈ s, pderivR (f i) x a := by
  have hfun : (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, f i := by
    funext y; simp [Finset.sum_apply]
  rw [hfun]
  have hfd := HasFDerivAt.sum fun i hi => (hf i hi).hasFDerivAt
  simp [pderivR, hfd.fderiv]

/-- Flat pullback metric `h0(x) = J(x)ᵀ J(x)`. -/
noncomputable def flatPullbackMat (ψ : Rn 2 → Rn 2) (x : Rn 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  (jacMat ψ x)ᵀ * jacMat ψ x

lemma flatPullbackMat_apply (ψ : Rn 2 → Rn 2) (x : Rn 2) (a b : Fin 2) :
    flatPullbackMat ψ x a b = ∑ α : Fin 2, jacMat ψ x α a * jacMat ψ x α b := by
  simp [flatPullbackMat, Matrix.mul_apply, Matrix.transpose_apply]

lemma flatPullbackMat_det (ψ : Rn 2 → Rn 2) (x : Rn 2) :
    (flatPullbackMat ψ x).det = (jacMat ψ x).det ^ 2 := by
  simp [flatPullbackMat, Matrix.det_mul, Matrix.det_transpose, sq]

/-- Christoffel symbols of `h0 = Jᵀ J` satisfy `∑_c J_{α c} Γ_{ab}^c = ∂_a J_{α b}`. -/
lemma flatPullback_christoffel_eq {ψ : Rn 2 → Rn 2} {U : Set (Rn 2)} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ U) (hdet : ∀ x ∈ U, (jacMat ψ x).det ≠ 0)
    {x : Rn 2} (hx : x ∈ U) (a b c : Fin 2) :
    christoffel (flatPullbackMat ψ) x a b c =
      ∑ α : Fin 2, (jacMat ψ x)⁻¹ c α * pderivR (fun y => jacMat ψ y α b) x a := by
  have hψα : ∀ α : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ψ y α) U := fun α => by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) α).contDiff.comp_contDiffOn hψ
  have hJ_smooth : ∀ α p : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => jacMat ψ y α p) U :=
    fun α p => pderivR_contDiffOn (hψα α) hU p
  have hJ_diff : ∀ α p : Fin 2, DifferentiableAt ℝ (fun y => jacMat ψ y α p) x :=
    fun α p => ((hJ_smooth α p).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hpd_h0 : ∀ p q r : Fin 2,
      pderivR (fun y => flatPullbackMat ψ y q r) x p =
        ∑ α : Fin 2, (pderivR (fun y => jacMat ψ y α q) x p * jacMat ψ x α r +
                      jacMat ψ x α q * pderivR (fun y => jacMat ψ y α r) x p) := by
    intro p q r
    have heq : (fun y => flatPullbackMat ψ y q r) =
        fun y => ∑ α : Fin 2, jacMat ψ y α q * jacMat ψ y α r :=
      funext fun y => flatPullbackMat_apply ψ y q r
    rw [heq, pderivR_sum_of_diff (fun α _ => diffAt_mul (hJ_diff α q) (hJ_diff α r))]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact pderivR_mul_of_diff (hJ_diff α q) (hJ_diff α r) p
  have hcomm : ∀ α p q : Fin 2,
      pderivR (fun y => jacMat ψ y α q) x p = pderivR (fun y => jacMat ψ y α p) x q :=
    fun α p q => pderivR_comm_of_contDiffAt ((hψα α).contDiffAt (hU.mem_nhds hx)) p q
  have hcomb : ∀ d : Fin 2,
      pderivR (fun y => flatPullbackMat ψ y b d) x a +
      pderivR (fun y => flatPullbackMat ψ y a d) x b -
      pderivR (fun y => flatPullbackMat ψ y a b) x d =
      2 * ∑ α : Fin 2, pderivR (fun y => jacMat ψ y α b) x a * jacMat ψ x α d := by
    intro d
    rw [hpd_h0 a b d, hpd_h0 b a d, hpd_h0 d a b]
    simp only [Fin.sum_univ_two]
    rw [hcomm 0 b a, hcomm 1 b a, hcomm 0 d a, hcomm 1 d a, hcomm 0 d b, hcomm 1 d b]
    ring
  unfold christoffel
  simp_rw [hcomb]
  have hinv_mul : (flatPullbackMat ψ x)⁻¹ * (jacMat ψ x)ᵀ = (jacMat ψ x)⁻¹ := by
    have hJ : IsUnit (jacMat ψ x).det := isUnit_iff_ne_zero.mpr (hdet x hx)
    have hJt : IsUnit (jacMat ψ x)ᵀ.det := by simpa using hJ
    calc (flatPullbackMat ψ x)⁻¹ * (jacMat ψ x)ᵀ
        = ((jacMat ψ x)ᵀ * jacMat ψ x)⁻¹ * (jacMat ψ x)ᵀ := rfl
      _ = (jacMat ψ x)⁻¹ * ((jacMat ψ x)ᵀ)⁻¹ * (jacMat ψ x)ᵀ := by
          rw [Matrix.mul_inv_rev]
      _ = (jacMat ψ x)⁻¹ * (((jacMat ψ x)ᵀ)⁻¹ * (jacMat ψ x)ᵀ) := by
          rw [Matrix.mul_assoc]
      _ = (jacMat ψ x)⁻¹ * 1 := by rw [Matrix.nonsing_inv_mul _ hJt]
      _ = (jacMat ψ x)⁻¹ := Matrix.mul_one _
  have hsum :
      (1 / 2 : ℝ) * ∑ d : Fin 2, (flatPullbackMat ψ x)⁻¹ c d *
        (2 * ∑ α : Fin 2, pderivR (fun y => jacMat ψ y α b) x a * jacMat ψ x α d) =
      ∑ α : Fin 2, ((flatPullbackMat ψ x)⁻¹ * (jacMat ψ x)ᵀ) c α *
        pderivR (fun y => jacMat ψ y α b) x a := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  rw [hsum, hinv_mul]

/-- The flat pullback metric `h0 = Jᵀ J` has identically zero Riemann curvature tensor. -/
lemma flatPullback_riemannUp_zero {ψ : Rn 2 → Rn 2} {U : Set (Rn 2)} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ U) (hdet : ∀ x ∈ U, (jacMat ψ x).det ≠ 0)
    {x : Rn 2} (hx : x ∈ U) (a b c d : Fin 2) :
    riemannUp (flatPullbackMat ψ) x a b c d = 0 := by
  have hψα : ∀ α : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ψ y α) U := fun α => by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) α).contDiff.comp_contDiffOn hψ
  have hJ_smooth : ∀ α p : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => jacMat ψ y α p) U :=
    fun α p => pderivR_contDiffOn (hψα α) hU p
  have hJ_diff : ∀ α p : Fin 2, DifferentiableAt ℝ (fun y => jacMat ψ y α p) x :=
    fun α p => ((hJ_smooth α p).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  -- `Γ(h0)` is smooth on `U`.
  have hJinv_smooth : ∀ p α : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (jacMat ψ y)⁻¹ p α) U := by
    intro p α
    have hdet_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (jacMat ψ y).det) U := by
      have heq : (fun y => (jacMat ψ y).det) =
          fun y => jacMat ψ y 0 0 * jacMat ψ y 1 1 - jacMat ψ y 0 1 * jacMat ψ y 1 0 :=
        funext fun y => Matrix.det_fin_two _
      rw [heq]
      exact ((hJ_smooth 0 0).mul (hJ_smooth 1 1)).sub ((hJ_smooth 0 1).mul (hJ_smooth 1 0))
    have hcongr : Set.EqOn (fun y => (jacMat ψ y)⁻¹ p α)
        (fun y => !![jacMat ψ y 1 1 / (jacMat ψ y).det, -jacMat ψ y 0 1 / (jacMat ψ y).det;
                     -jacMat ψ y 1 0 / (jacMat ψ y).det,
                     jacMat ψ y 0 0 / (jacMat ψ y).det] p α) U :=
      fun y hy => by dsimp only; rw [inv_fin_two_eq (hdet y hy)]
    refine ContDiffOn.congr ?_ hcongr
    rcases fin2_cases p with rfl | rfl <;> rcases fin2_cases α with rfl | rfl <;> simp
    · exact (hJ_smooth 1 1).div hdet_smooth hdet
    · exact (hJ_smooth 0 1).neg.div hdet_smooth hdet
    · exact (hJ_smooth 1 0).neg.div hdet_smooth hdet
    · exact (hJ_smooth 0 0).div hdet_smooth hdet
  have hG_smooth : ∀ p q r : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => christoffel (flatPullbackMat ψ) y p q r) U := by
    intro p q r
    refine ContDiffOn.congr ?_ (fun y hy => flatPullback_christoffel_eq hU hψ hdet hy p q r)
    exact ContDiffOn.sum fun α _ =>
      (hJinv_smooth r α).mul (pderivR_contDiffOn (hJ_smooth α q) hU p)
  have hG_diff : ∀ p q r : Fin 2,
      DifferentiableAt ℝ (fun y => christoffel (flatPullbackMat ψ) y p q r) x :=
    fun p q r => ((hG_smooth p q r).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  -- Identity `∑_e J_{α e} Γ_{pq}^e = ∂_p J_{α q}` on `U`.
  have hJG : ∀ α p q : Fin 2, ∀ y ∈ U,
      (∑ e : Fin 2, jacMat ψ y α e * christoffel (flatPullbackMat ψ) y p q e) =
        pderivR (fun z => jacMat ψ z α q) y p := by
    intro α p q y hy
    simp_rw [flatPullback_christoffel_eq hU hψ hdet hy p q]
    have hmul : jacMat ψ y * (jacMat ψ y)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet y hy))
    have hstep :
        (∑ e : Fin 2, jacMat ψ y α e *
          ∑ β : Fin 2, (jacMat ψ y)⁻¹ e β * pderivR (fun z => jacMat ψ z β q) y p) =
        ∑ β : Fin 2, (jacMat ψ y * (jacMat ψ y)⁻¹) α β *
          pderivR (fun z => jacMat ψ z β q) y p := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hstep, hmul]
    rcases fin2_cases α with rfl | rfl <;> simp [Fin.sum_univ_two]
  -- Differentiate `hJG` at `x` to get `∑_e J_{α e} R_{abc}^e = 0`.
  have hJR : ∀ α : Fin 2,
      (∑ e : Fin 2, jacMat ψ x α e * riemannUp (flatPullbackMat ψ) x a b c e) = 0 := by
    intro α
    have hdiff_eq : ∀ p q : Fin 2,
        pderivR (fun y => pderivR (fun z => jacMat ψ z α c) y q) x p =
          (∑ e : Fin 2, pderivR (fun y => jacMat ψ y α e) x p *
            christoffel (flatPullbackMat ψ) x q c e) +
          (∑ e : Fin 2, jacMat ψ x α e *
            pderivR (fun y => christoffel (flatPullbackMat ψ) y q c e) x p) := by
      intro p q
      have hEv : (fun y => pderivR (fun z => jacMat ψ z α c) y q) =ᶠ[𝓝 x]
          (fun y => ∑ e : Fin 2, jacMat ψ y α e * christoffel (flatPullbackMat ψ) y q c e) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact (hJG α q c y hy).symm
      rw [pderivR, hEv.fderiv_eq]
      change pderivR (fun y => ∑ e : Fin 2, jacMat ψ y α e *
        christoffel (flatPullbackMat ψ) y q c e) x p = _
      rw [pderivR_sum_of_diff (fun e _ => diffAt_mul (hJ_diff α e) (hG_diff q c e))]
      simp_rw [pderivR_mul_of_diff (hJ_diff α _) (hG_diff q c _) p, Finset.sum_add_distrib]
    have h1 := hdiff_eq a b
    have h2 := hdiff_eq b a
    have hcomm3 :
        pderivR (fun y => pderivR (fun z => jacMat ψ z α c) y b) x a =
        pderivR (fun y => pderivR (fun z => jacMat ψ z α c) y a) x b :=
      pderivR_comm_of_contDiffAt ((hJ_smooth α c).contDiffAt (hU.mem_nhds hx)) a b
    have hJpd : ∀ p e : Fin 2,
        pderivR (fun y => jacMat ψ y α e) x p =
          ∑ r : Fin 2, jacMat ψ x α r * christoffel (flatPullbackMat ψ) x p e r :=
      fun p e => (hJG α p e x hx).symm
    have hsub : (0 : ℝ) =
        ((∑ e : Fin 2, (∑ r : Fin 2, jacMat ψ x α r * christoffel (flatPullbackMat ψ) x a e r) *
            christoffel (flatPullbackMat ψ) x b c e) +
         (∑ e : Fin 2, jacMat ψ x α e *
            pderivR (fun y => christoffel (flatPullbackMat ψ) y b c e) x a)) -
        ((∑ e : Fin 2, (∑ r : Fin 2, jacMat ψ x α r * christoffel (flatPullbackMat ψ) x b e r) *
            christoffel (flatPullbackMat ψ) x a c e) +
         (∑ e : Fin 2, jacMat ψ x α e *
            pderivR (fun y => christoffel (flatPullbackMat ψ) y a c e) x b)) := by
      simp_rw [← hJpd, ← h1, ← h2, hcomm3, sub_self]
    have hrearr :
        (∑ e : Fin 2, jacMat ψ x α e * riemannUp (flatPullbackMat ψ) x a b c e) =
        ((∑ e : Fin 2, (∑ r : Fin 2, jacMat ψ x α r * christoffel (flatPullbackMat ψ) x a e r) *
            christoffel (flatPullbackMat ψ) x b c e) +
         (∑ e : Fin 2, jacMat ψ x α e *
            pderivR (fun y => christoffel (flatPullbackMat ψ) y b c e) x a)) -
        ((∑ e : Fin 2, (∑ r : Fin 2, jacMat ψ x α r * christoffel (flatPullbackMat ψ) x b e r) *
            christoffel (flatPullbackMat ψ) x a c e) +
         (∑ e : Fin 2, jacMat ψ x α e *
            pderivR (fun y => christoffel (flatPullbackMat ψ) y a c e) x b)) := by
      unfold riemannUp
      simp only [Fin.sum_univ_two]
      ring
    rw [hrearr, ← hsub]
  -- Multiply `∑_e J_{α e} R_{abc}^e = 0` by `(J x)⁻¹ d α`.
  have hmul : (jacMat ψ x)⁻¹ * jacMat ψ x = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hcalc :
      riemannUp (flatPullbackMat ψ) x a b c d =
        ∑ α : Fin 2, (jacMat ψ x)⁻¹ d α *
          (∑ e : Fin 2, jacMat ψ x α e * riemannUp (flatPullbackMat ψ) x a b c e) := by
    have hstep :
        (∑ α : Fin 2, (jacMat ψ x)⁻¹ d α *
          (∑ e : Fin 2, jacMat ψ x α e * riemannUp (flatPullbackMat ψ) x a b c e)) =
        ∑ e : Fin 2, ((jacMat ψ x)⁻¹ * jacMat ψ x) d e *
          riemannUp (flatPullbackMat ψ) x a b c e := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hstep, hmul]
    rcases fin2_cases d with rfl | rfl <;> simp [Fin.sum_univ_two]
  rw [hcalc]
  simp [hJR]

/-- Gaussian curvature invariance for conformal pullbacks `h(x) = exp(2 u(ψ x)) • (J(x)ᵀ J(x))`. -/
lemma conformal_pullback_riemannDown {ψ : Rn 2 → Rn 2} {u : Rn 2 → ℝ} {U : Set (Rn 2)}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ U)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hdet : ∀ x ∈ U, (jacMat ψ x).det ≠ 0)
    {x : Rn 2} (hx : x ∈ U) :
    riemannDown (fun y => Real.exp (2 * u (ψ y)) • flatPullbackMat ψ y) x 0 1 0 1 =
      Real.exp (2 * u (ψ x)) * (flatPullbackMat ψ x).det *
        (pderivR (fun z => pderivR u z 0) (ψ x) 0 + pderivR (fun z => pderivR u z 1) (ψ x) 1) := by
  let v : Rn 2 → ℝ := u ∘ ψ
  let h0 : Rn 2 → Matrix (Fin 2) (Fin 2) ℝ := flatPullbackMat ψ
  let h : Rn 2 → Matrix (Fin 2) (Fin 2) ℝ := fun y => Real.exp (2 * v y) • h0 y
  have hv_smooth : ContDiffOn ℝ (⊤ : ℕ∞) v U := hu.comp_contDiffOn hψ
  have hψα : ∀ α : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ψ y α) U := fun α => by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) α).contDiff.comp_contDiffOn hψ
  have hJ_smooth : ∀ α p : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => jacMat ψ y α p) U :=
    fun α p => pderivR_contDiffOn (hψα α) hU p
  have hh0_smooth : ∀ p q : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => h0 y p q) U := fun p q => by
    have heq : (fun y => h0 y p q) = fun y => ∑ α : Fin 2, jacMat ψ y α p * jacMat ψ y α q :=
      funext fun y => flatPullbackMat_apply ψ y p q
    rw [heq]
    exact ContDiffOn.sum fun α _ => (hJ_smooth α p).mul (hJ_smooth α q)
  have hh0_det : ∀ y ∈ U, (h0 y).det ≠ 0 := fun y hy => by
    rw [flatPullbackMat_det]; exact pow_ne_zero 2 (hdet y hy)
  have hh0_symm : ∀ y : Rn 2, h0 y 1 0 = h0 y 0 1 := fun y => by
    simp [h0, flatPullbackMat_apply, Fin.sum_univ_two]; ring
  have hh0_inv_smooth : ∀ p q : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (h0 y)⁻¹ p q) U := by
    intro p q
    have hd_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (h0 y).det) U := by
      have heq : (fun y => (h0 y).det) =
          fun y => h0 y 0 0 * h0 y 1 1 - h0 y 0 1 * h0 y 1 0 :=
        funext fun y => Matrix.det_fin_two _
      rw [heq]
      exact ((hh0_smooth 0 0).mul (hh0_smooth 1 1)).sub ((hh0_smooth 0 1).mul (hh0_smooth 1 0))
    have hcongr : Set.EqOn (fun y => (h0 y)⁻¹ p q)
        (fun y => !![h0 y 1 1 / (h0 y).det, -h0 y 0 1 / (h0 y).det;
                     -h0 y 1 0 / (h0 y).det, h0 y 0 0 / (h0 y).det] p q) U :=
      fun y hy => by dsimp only; rw [inv_fin_two_eq (hh0_det y hy)]
    refine ContDiffOn.congr ?_ hcongr
    rcases fin2_cases p with rfl | rfl <;> rcases fin2_cases q with rfl | rfl <;> simp
    · exact (hh0_smooth 1 1).div hd_sm hh0_det
    · exact (hh0_smooth 0 1).neg.div hd_sm hh0_det
    · exact (hh0_smooth 1 0).neg.div hd_sm hh0_det
    · exact (hh0_smooth 0 0).div hd_sm hh0_det
  -- Step 1: Conformal Christoffel difference `T y a b c`.
  let w : Rn 2 → Fin 2 → ℝ := fun y c => ∑ d : Fin 2, (h0 y)⁻¹ c d * pderivR v y d
  let T : Rn 2 → Fin 2 → Fin 2 → Fin 2 → ℝ := fun y a b c =>
    pderivR v y a * (if b = c then 1 else 0) +
    pderivR v y b * (if a = c then 1 else 0) -
    w y c * h0 y a b
  have hchr_eq : ∀ y ∈ U, ∀ a b c : Fin 2,
      christoffel h y a b c = christoffel h0 y a b c + T y a b c := by
    intro y hy a b c
    have hexp_ne : Real.exp (2 * v y) ≠ 0 := (Real.exp_pos _).ne'
    have hexp_neg : Real.exp (-2 * v y) = (Real.exp (2 * v y))⁻¹ := by
      rw [show -2 * v y = -(2 * v y) by ring, Real.exp_neg]
    have hh_inv : (h y)⁻¹ = Real.exp (-2 * v y) • (h0 y)⁻¹ := by
      have hdet_h : (h y).det = Real.exp (2 * v y) ^ 2 * (h0 y).det := by
        simp [h, Matrix.det_fin_two]
      have hdet_h_ne : (h y).det ≠ 0 := by
        rw [hdet_h]; exact mul_ne_zero (pow_ne_zero 2 hexp_ne) (hh0_det y hy)
      rw [inv_fin_two_eq hdet_h_ne, inv_fin_two_eq (hh0_det y hy)]
      have hdiv_sc : ∀ z : ℝ,
          Real.exp (2 * v y) * z / (Real.exp (2 * v y) ^ 2 * (h0 y).det) =
            Real.exp (-2 * v y) * (z / (h0 y).det) := fun z => by
        rw [hexp_neg]; field_simp [hexp_ne, hh0_det y hy]
      ext p q
      rcases fin2_cases p with rfl | rfl <;> rcases fin2_cases q with rfl | rfl
      · simpa [h, hdet_h] using hdiv_sc (h0 y 1 1)
      · simpa [h, hdet_h, mul_neg, neg_div] using hdiv_sc (-h0 y 0 1)
      · simpa [h, hdet_h, mul_neg, neg_div] using hdiv_sc (-h0 y 1 0)
      · simpa [h, hdet_h] using hdiv_sc (h0 y 0 0)
    have hv_diff : DifferentiableAt ℝ v y :=
      (hv_smooth.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hpd_h : ∀ p q r : Fin 2,
        pderivR (fun z => h z q r) y p =
          2 * Real.exp (2 * v y) * pderivR v y p * h0 y q r +
          Real.exp (2 * v y) * pderivR (fun z => h0 z q r) y p := by
      intro p q r
      have hexp_hfd : HasFDerivAt (fun z => Real.exp (2 * v z))
          (Real.exp (2 * v y) • ((2 : ℝ) • fderiv ℝ v y)) y := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_exp (2 * v y)).comp_hasFDerivAt y (hv_diff.hasFDerivAt.const_mul 2)
      have hexp_diff : DifferentiableAt ℝ (fun z => Real.exp (2 * v z)) y :=
        hexp_hfd.differentiableAt
      have hexp_pd : pderivR (fun z => Real.exp (2 * v z)) y p =
          2 * Real.exp (2 * v y) * pderivR v y p := by
        rw [pderivR, hexp_hfd.fderiv, pderivR]
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
      have hh0_diff : DifferentiableAt ℝ (fun z => h0 z q r) y :=
        ((hh0_smooth q r).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
      have hmul := pderivR_mul_of_diff hexp_diff hh0_diff p
      simpa [h, hexp_pd] using hmul
    unfold christoffel
    rw [hh_inv]
    simp_rw [hpd_h]
    have hinv_h0 : (h0 y)⁻¹ * h0 y = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hh0_det y hy))
    have hdelta : ∀ p q : Fin 2,
        ∑ d : Fin 2, (h0 y)⁻¹ p d * h0 y q d = if p = q then 1 else 0 := by
      intro p q
      have hsym_q : ∀ d : Fin 2, h0 y q d = h0 y d q := fun d => by
        fin_cases q <;> fin_cases d <;> dsimp <;> simp [hh0_symm y]
      simp_rw [hsym_q]
      have := congrFun (congrFun hinv_h0 p) q
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have hsplit :
        (1 / 2 : ℝ) * ∑ d : Fin 2, (Real.exp (-2 * v y) • (h0 y)⁻¹) c d *
          ((2 * Real.exp (2 * v y) * pderivR v y a * h0 y b d +
            Real.exp (2 * v y) * pderivR (fun z => h0 z b d) y a) +
           (2 * Real.exp (2 * v y) * pderivR v y b * h0 y a d +
            Real.exp (2 * v y) * pderivR (fun z => h0 z a d) y b) -
           (2 * Real.exp (2 * v y) * pderivR v y d * h0 y a b +
            Real.exp (2 * v y) * pderivR (fun z => h0 z a b) y d)) =
        ((1 / 2 : ℝ) * ∑ d : Fin 2, (h0 y)⁻¹ c d *
          (pderivR (fun z => h0 z b d) y a + pderivR (fun z => h0 z a d) y b -
           pderivR (fun z => h0 z a b) y d)) +
        (pderivR v y a * (∑ d : Fin 2, (h0 y)⁻¹ c d * h0 y b d) +
         pderivR v y b * (∑ d : Fin 2, (h0 y)⁻¹ c d * h0 y a d) -
         (∑ d : Fin 2, (h0 y)⁻¹ c d * pderivR v y d) * h0 y a b) := by
      simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, hexp_neg]
      field_simp [hexp_ne]
      ring
    rw [hsplit, hdelta c b, hdelta c a]
    simp only [T, w, eq_comm]
  -- Step 2: Differentiability of `Γ0` and `T` at `x`.
  have hG0_smooth : ∀ p q r : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => christoffel h0 y p q r) U := by
    intro p q r
    unfold christoffel
    exact contDiffOn_const.mul (ContDiffOn.sum fun d _ =>
      (hh0_inv_smooth r d).mul
        (((pderivR_contDiffOn (hh0_smooth q d) hU p).add
          (pderivR_contDiffOn (hh0_smooth p d) hU q)).sub
          (pderivR_contDiffOn (hh0_smooth p q) hU d)))
  have hw_smooth : ∀ c : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => w y c) U := fun c =>
    ContDiffOn.sum fun d _ => (hh0_inv_smooth c d).mul (pderivR_contDiffOn hv_smooth hU d)
  have hT_smooth : ∀ p q r : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => T y p q r) U := fun p q r =>
    (((pderivR_contDiffOn hv_smooth hU p).mul contDiffOn_const).add
     ((pderivR_contDiffOn hv_smooth hU q).mul contDiffOn_const)).sub
      ((hw_smooth r).mul (hh0_smooth p q))
  have hG0_diff : ∀ p q r : Fin 2, DifferentiableAt ℝ (fun y => christoffel h0 y p q r) x :=
    fun p q r => ((hG0_smooth p q r).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hT_diff : ∀ p q r : Fin 2, DifferentiableAt ℝ (fun y => T y p q r) x :=
    fun p q r => ((hT_smooth p q r).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hh0_diff : ∀ p q : Fin 2, DifferentiableAt ℝ (fun y => h0 y p q) x :=
    fun p q => ((hh0_smooth p q).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hv_pd_diff : ∀ p : Fin 2, DifferentiableAt ℝ (fun y => pderivR v y p) x :=
    fun p => ((pderivR_contDiffOn hv_smooth hU p).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)
  -- Step 3: Metric compatibility `∂_p h0_{qr} = ∑_e (h0_{er} Γ0_{pq}^e + h0_{qe} Γ0_{pr}^e)`.
  have hmet_compat : ∀ p q r : Fin 2,
      pderivR (fun y => h0 y q r) x p =
        ∑ e : Fin 2, (h0 x e r * christoffel h0 x p q e + h0 x q e * christoffel h0 x p r e) := by
    intro p q r
    have hpd_chr : ∀ a b : Fin 2,
        ∑ e : Fin 2, h0 x e b * christoffel h0 x p a e =
          (1 / 2 : ℝ) * (pderivR (fun y => h0 y a b) x p + pderivR (fun y => h0 y p b) x a -
                         pderivR (fun y => h0 y p a) x b) := by
      intro a b
      unfold christoffel
      have hmul : h0 x * (h0 x)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hh0_det x hx))
      have hsym_e : ∀ e : Fin 2, h0 x e b = h0 x b e := fun e => by
        fin_cases e <;> fin_cases b <;> simp [hh0_symm x]
      simp_rw [hsym_e]
      have hstep :
          (∑ e : Fin 2, h0 x b e * ((1 / 2 : ℝ) * ∑ d : Fin 2, (h0 x)⁻¹ e d *
            (pderivR (fun y => h0 y a d) x p + pderivR (fun y => h0 y p d) x a -
             pderivR (fun y => h0 y p a) x d))) =
          (1 / 2 : ℝ) * ∑ d : Fin 2, (h0 x * (h0 x)⁻¹) b d *
            (pderivR (fun y => h0 y a d) x p + pderivR (fun y => h0 y p d) x a -
             pderivR (fun y => h0 y p a) x d) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [hstep, hmul]
      rcases fin2_cases b with rfl | rfl <;> simp [Fin.sum_univ_two]
    rw [Finset.sum_add_distrib]
    have hsym_q : ∀ e : Fin 2, h0 x q e = h0 x e q := fun e => by
      rcases fin2_cases q with rfl | rfl <;>
        rcases fin2_cases e with rfl | rfl <;> simp [hh0_symm x]
    simp_rw [hsym_q, hpd_chr q r, hpd_chr r q]
    have hsym_rq : (fun y => h0 y r q) = fun y => h0 y q r := funext fun y => by
      rcases fin2_cases q with rfl | rfl <;>
        rcases fin2_cases r with rfl | rfl <;> simp [hh0_symm y]
    rw [hsym_rq]
    ring
  -- Step 4: Express `∑_d h0_{1d} R(h)_{010}^d` in terms of `∇0_a v_b` using `h0_{1d} T_{10}^d`.
  -- and `h0_{1d} T_{00}^d`.
  have hT_contr_10 : ∀ y ∈ U, (∑ d : Fin 2, h0 y 1 d * T y 1 0 d) = pderivR v y 0 * h0 y 1 1 := by
    intro y hy
    have hmul : h0 y * (h0 y)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hh0_det y hy))
    have hw1 : ∑ d : Fin 2, h0 y 1 d * w y d = pderivR v y 1 := by
      have hstep : (∑ d : Fin 2, h0 y 1 d * ∑ e : Fin 2, (h0 y)⁻¹ d e * pderivR v y e) =
          ∑ e : Fin 2, (h0 y * (h0 y)⁻¹) 1 e * pderivR v y e := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [show (∑ d : Fin 2, h0 y 1 d * w y d) = _ from hstep, hmul]
      simp [Fin.sum_univ_two]
    have hcalc : (∑ d : Fin 2, h0 y 1 d * T y 1 0 d) =
        pderivR v y 1 * h0 y 1 0 + pderivR v y 0 * h0 y 1 1 -
          (∑ d : Fin 2, h0 y 1 d * w y d) * h0 y 1 0 := by
      simp [T, Fin.sum_univ_two]; ring
    rw [hcalc, hw1]; ring
  have hT_contr_00 : ∀ y ∈ U,
      (∑ d : Fin 2, h0 y 1 d * T y 0 0 d) =
        2 * pderivR v y 0 * h0 y 0 1 - pderivR v y 1 * h0 y 0 0 := by
    intro y hy
    have hmul : h0 y * (h0 y)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hh0_det y hy))
    have hw1 : ∑ d : Fin 2, h0 y 1 d * w y d = pderivR v y 1 := by
      have hstep : (∑ d : Fin 2, h0 y 1 d * ∑ e : Fin 2, (h0 y)⁻¹ d e * pderivR v y e) =
          ∑ e : Fin 2, (h0 y * (h0 y)⁻¹) 1 e * pderivR v y e := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
      rw [show (∑ d : Fin 2, h0 y 1 d * w y d) = _ from hstep, hmul]
      simp [Fin.sum_univ_two]
    have hcalc : (∑ d : Fin 2, h0 y 1 d * T y 0 0 d) =
        2 * pderivR v y 0 * h0 y 1 0 - (∑ d : Fin 2, h0 y 1 d * w y d) * h0 y 0 0 := by
      simp [T, Fin.sum_univ_two]; ring
    rw [hcalc, hw1, hh0_symm y]
  -- Differentiate `hT_contr_10` in direction `0` and `hT_contr_00` in direction `1`.
  have hd0_10 :
      (∑ d : Fin 2, h0 x 1 d * pderivR (fun y => T y 1 0 d) x 0) =
        pderivR (fun y => pderivR v y 0) x 0 * h0 x 1 1 +
        pderivR v x 0 * pderivR (fun y => h0 y 1 1) x 0 -
        ∑ d : Fin 2, pderivR (fun y => h0 y 1 d) x 0 * T x 1 0 d := by
    have hEv : (fun y => ∑ d : Fin 2, h0 y 1 d * T y 1 0 d) =ᶠ[𝓝 x]
        (fun y => pderivR v y 0 * h0 y 1 1) := by
      filter_upwards [hU.mem_nhds hx] with y hy; exact hT_contr_10 y hy
    have hlhs : pderivR (fun y => ∑ d : Fin 2, h0 y 1 d * T y 1 0 d) x 0 =
        (∑ d : Fin 2, pderivR (fun y => h0 y 1 d) x 0 * T x 1 0 d) +
        (∑ d : Fin 2, h0 x 1 d * pderivR (fun y => T y 1 0 d) x 0) := by
      rw [pderivR_sum_of_diff (fun d _ => diffAt_mul (hh0_diff 1 d) (hT_diff 1 0 d))]
      simp_rw [pderivR_mul_of_diff (hh0_diff 1 _) (hT_diff 1 0 _) 0, Finset.sum_add_distrib]
    have hrhs : pderivR (fun y => pderivR v y 0 * h0 y 1 1) x 0 =
        pderivR (fun y => pderivR v y 0) x 0 * h0 x 1 1 +
        pderivR v x 0 * pderivR (fun y => h0 y 1 1) x 0 :=
      pderivR_mul_of_diff (hv_pd_diff 0) (hh0_diff 1 1) 0
    have heq : pderivR (fun y => ∑ d : Fin 2, h0 y 1 d * T y 1 0 d) x 0 =
        pderivR (fun y => pderivR v y 0 * h0 y 1 1) x 0 := by
      rw [pderivR, pderivR, hEv.fderiv_eq]
    linarith
  have hd1_00 :
      (∑ d : Fin 2, h0 x 1 d * pderivR (fun y => T y 0 0 d) x 1) =
        2 * (pderivR (fun y => pderivR v y 0) x 1 * h0 x 0 1 +
             pderivR v x 0 * pderivR (fun y => h0 y 0 1) x 1) -
        (pderivR (fun y => pderivR v y 1) x 1 * h0 x 0 0 +
         pderivR v x 1 * pderivR (fun y => h0 y 0 0) x 1) -
        ∑ d : Fin 2, pderivR (fun y => h0 y 1 d) x 1 * T x 0 0 d := by
    have hEv : (fun y => ∑ d : Fin 2, h0 y 1 d * T y 0 0 d) =ᶠ[𝓝 x]
        (fun y => 2 * pderivR v y 0 * h0 y 0 1 - pderivR v y 1 * h0 y 0 0) := by
      filter_upwards [hU.mem_nhds hx] with y hy; exact hT_contr_00 y hy
    have hlhs : pderivR (fun y => ∑ d : Fin 2, h0 y 1 d * T y 0 0 d) x 1 =
        (∑ d : Fin 2, pderivR (fun y => h0 y 1 d) x 1 * T x 0 0 d) +
        (∑ d : Fin 2, h0 x 1 d * pderivR (fun y => T y 0 0 d) x 1) := by
      rw [pderivR_sum_of_diff (fun d _ => diffAt_mul (hh0_diff 1 d) (hT_diff 0 0 d))]
      simp_rw [pderivR_mul_of_diff (hh0_diff 1 _) (hT_diff 0 0 _) 1, Finset.sum_add_distrib]
    have h2v : DifferentiableAt ℝ (fun y => 2 * pderivR v y 0) x := (hv_pd_diff 0).const_mul 2
    have h2v_pd : pderivR (fun y => 2 * pderivR v y 0) x 1 =
        2 * pderivR (fun y => pderivR v y 0) x 1 := by
      simpa [pderivR] using congrArg (fun M : Rn 2 →L[ℝ] ℝ => M (Pi.single 1 1))
        ((hv_pd_diff 0).hasFDerivAt.const_mul 2).fderiv
    have hrhs : pderivR (fun y => 2 * pderivR v y 0 * h0 y 0 1 - pderivR v y 1 * h0 y 0 0) x 1 =
        2 * (pderivR (fun y => pderivR v y 0) x 1 * h0 x 0 1 +
             pderivR v x 0 * pderivR (fun y => h0 y 0 1) x 1) -
        (pderivR (fun y => pderivR v y 1) x 1 * h0 x 0 0 +
         pderivR v x 1 * pderivR (fun y => h0 y 0 0) x 1) := by
      rw [pderivR_sub_of_diff (diffAt_mul h2v (hh0_diff 0 1))
            (diffAt_mul (hv_pd_diff 1) (hh0_diff 0 0)),
        pderivR_mul_of_diff h2v (hh0_diff 0 1), h2v_pd,
        pderivR_mul_of_diff (hv_pd_diff 1) (hh0_diff 0 0)]
      ring
    have heq : pderivR (fun y => ∑ d : Fin 2, h0 y 1 d * T y 0 0 d) x 1 =
        pderivR (fun y => 2 * pderivR v y 0 * h0 y 0 1 - pderivR v y 1 * h0 y 0 0) x 1 := by
      rw [pderivR, pderivR, hEv.fderiv_eq]
    linarith
  -- Step 5: Compute `∑_d h0_{1d} R(h)_{010}^d` as
  -- `(∇0_0 v_0) h0_{11} - 2 (∇0_1 v_0) h0_{01} + (∇0_1 v_1) h0_{00}`.
  have hchr_symm : ∀ a b c : Fin 2, christoffel h0 x a b c = christoffel h0 x b a c := by
    intro a b c
    unfold christoffel
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    have hsym_ab : (fun y => h0 y b a) = fun y => h0 y a b := funext fun y => by
      fin_cases a <;> fin_cases b <;> simp [hh0_symm y]
    rw [hsym_ab]; ring
  have hpd_chr_split : ∀ p q r s : Fin 2,
      pderivR (fun y => christoffel h y q r s) x p =
        pderivR (fun y => christoffel h0 y q r s) x p + pderivR (fun y => T y q r s) x p := by
    intro p q r s
    have hEv : (fun y => christoffel h y q r s) =ᶠ[𝓝 x]
        (fun y => christoffel h0 y q r s + T y q r s) := by
      filter_upwards [hU.mem_nhds hx] with y hy; exact hchr_eq y hy q r s
    rw [pderivR, hEv.fderiv_eq]
    exact pderivR_add_of_diff (hG0_diff q r s) (hT_diff q r s) p
  have hR_flat : ∀ d : Fin 2, riemannUp h0 x 0 1 0 d = 0 :=
    fun d => flatPullback_riemannUp_zero hU hψ hdet hx 0 1 0 d
  have hR_expand :
      (∑ d : Fin 2, h0 x 1 d * riemannUp h x 0 1 0 d) =
        (pderivR (fun y => pderivR v y 0) x 0 -
          (christoffel h0 x 0 0 0 * pderivR v x 0 + christoffel h0 x 0 0 1 * pderivR v x 1)) *
          h0 x 1 1 -
        2 * (pderivR (fun y => pderivR v y 0) x 1 -
          (christoffel h0 x 1 0 0 * pderivR v x 0 + christoffel h0 x 1 0 1 * pderivR v x 1)) *
          h0 x 0 1 +
        (pderivR (fun y => pderivR v y 1) x 1 -
          (christoffel h0 x 1 1 0 * pderivR v x 0 + christoffel h0 x 1 1 1 * pderivR v x 1)) *
          h0 x 0 0 := by
    have hsplit_d : ∀ d : Fin 2,
        riemannUp h x 0 1 0 d =
          pderivR (fun y => T y 1 0 d) x 0 - pderivR (fun y => T y 0 0 d) x 1 +
          (∑ e : Fin 2, (christoffel h0 x 0 e d * T x 1 0 e + T x 0 e d * christoffel h0 x 1 0 e +
            T x 0 e d * T x 1 0 e)) -
          (∑ e : Fin 2, (christoffel h0 x 1 e d * T x 0 0 e + T x 1 e d * christoffel h0 x 0 0 e +
            T x 1 e d * T x 0 0 e)) := by
      intro d
      have h0d := hR_flat d
      unfold riemannUp at h0d ⊢
      rw [hpd_chr_split 0 1 0 d, hpd_chr_split 1 0 0 d]
      simp_rw [hchr_eq x hx]
      simp only [Fin.sum_univ_two] at h0d ⊢
      linarith
    simp_rw [hsplit_d]
    have hlin :
        (∑ d : Fin 2, h0 x 1 d *
          (pderivR (fun y => T y 1 0 d) x 0 - pderivR (fun y => T y 0 0 d) x 1 +
          (∑ e : Fin 2, (christoffel h0 x 0 e d * T x 1 0 e + T x 0 e d * christoffel h0 x 1 0 e +
            T x 0 e d * T x 1 0 e)) -
          (∑ e : Fin 2, (christoffel h0 x 1 e d * T x 0 0 e + T x 1 e d * christoffel h0 x 0 0 e +
            T x 1 e d * T x 0 0 e)))) =
        (∑ d : Fin 2, h0 x 1 d * pderivR (fun y => T y 1 0 d) x 0) -
        (∑ d : Fin 2, h0 x 1 d * pderivR (fun y => T y 0 0 d) x 1) +
        (∑ d : Fin 2, h0 x 1 d * ∑ e : Fin 2,
          (christoffel h0 x 0 e d * T x 1 0 e + T x 0 e d * christoffel h0 x 1 0 e +
            T x 0 e d * T x 1 0 e -
           (christoffel h0 x 1 e d * T x 0 0 e + T x 1 e d * christoffel h0 x 0 0 e +
            T x 1 e d * T x 0 0 e))) := by
      simp only [Fin.sum_univ_two]; ring
    rw [hlin, hd0_10, hd1_00]
    -- Substitute metric compatibility and `w` via explicit `2 × 2` inverse of `h0 x`.
    have hw_0 : w x 0 = (h0 x 1 1 * pderivR v x 0 - h0 x 0 1 * pderivR v x 1) / (h0 x).det := by
      simp only [w, inv_fin_two_eq (hh0_det x hx), Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hw_1 : w x 1 = (-h0 x 0 1 * pderivR v x 0 + h0 x 0 0 * pderivR v x 1) / (h0 x).det := by
      simp only [w, inv_fin_two_eq (hh0_det x hx), hh0_symm x, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hdet_eq : (h0 x).det = h0 x 0 0 * h0 x 1 1 - h0 x 0 1 * h0 x 0 1 := by
      rw [Matrix.det_fin_two, hh0_symm x]
    have hdet_ne : (h0 x).det ≠ 0 := hh0_det x hx
    have hmc010 := hmet_compat 0 1 0
    have hmc011 := hmet_compat 0 1 1
    have hmc100 := hmet_compat 1 0 0
    have hmc101 := hmet_compat 1 0 1
    have hmc110 := hmet_compat 1 1 0
    have hmc111 := hmet_compat 1 1 1
    have hs01 : christoffel h0 x 0 1 0 = christoffel h0 x 1 0 0 := hchr_symm 0 1 0
    have hs01' : christoffel h0 x 0 1 1 = christoffel h0 x 1 0 1 := hchr_symm 0 1 1
    have h01_ne : (0 : Fin 2) ≠ 1 := by decide
    have h10_ne : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, T, hh0_symm x, ite_true, if_neg h01_ne, if_neg h10_ne,
      mul_one, mul_zero, add_zero, zero_add] at hmc010 hmc011 hmc100 hmc101 hmc110 hmc111 ⊢
    rw [hmc010, hmc011, hmc100, hmc101, hmc110, hmc111, hs01, hs01', hw_0, hw_1]
    field_simp [hdet_ne]
    rw [hdet_eq]
    ring
  -- Step 6: Chain rule relates `∇0_a v_b` to `u_{αβ}(ψ x) J_{α a} J_{β b}`.
  have hv_chain : ∀ y ∈ U, ∀ a : Fin 2,
      pderivR v y a = ∑ α : Fin 2, pderivR u (ψ y) α * jacMat ψ y α a := by
    intro y hy a
    have hψ_diff : DifferentiableAt ℝ ψ y :=
      (hψ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hu_diff : DifferentiableAt ℝ u (ψ y) := hu.contDiffAt.differentiableAt (by simp)
    have hcomp := (hu_diff.hasFDerivAt.comp y hψ_diff.hasFDerivAt).fderiv
    have h1 : pderivR v y a = fderiv ℝ u (ψ y) (fderiv ℝ ψ y (Pi.single a 1)) := by
      simpa [v, pderivR, Function.comp_def] using
        congrArg (fun M : Rn 2 →L[ℝ] ℝ => M (Pi.single a 1)) hcomp
    rw [h1]
    let vec : Rn 2 := fderiv ℝ ψ y (Pi.single a 1)
    have hvec : vec = vec 0 • Pi.single (0 : Fin 2) (1 : ℝ) +
        vec 1 • Pi.single (1 : Fin 2) (1 : ℝ) := by
      funext i; fin_cases i <;> simp
    have hvec_eq : ∀ α : Fin 2, vec α = jacMat ψ y α a := fun α => by
      have := fderiv_apply_eq_jacMat hψ_diff (Pi.single a 1) α
      simpa [vec, Fin.sum_univ_two, Pi.single_apply] using this
    conv_lhs => rw [show fderiv ℝ ψ y (Pi.single a 1) = vec from rfl, hvec]
    simp only [map_add, map_smul, smul_eq_mul, Fin.sum_univ_two, hvec_eq, pderivR]
    ring
  have hv_hess : ∀ a b : Fin 2,
      pderivR (fun y => pderivR v y b) x a -
        (christoffel h0 x a b 0 * pderivR v x 0 + christoffel h0 x a b 1 * pderivR v x 1) =
      ∑ α : Fin 2, ∑ β : Fin 2,
        pderivR (fun z => pderivR u z α) (ψ x) β * jacMat ψ x α b * jacMat ψ x β a := by
    intro a b
    have hEv : (fun y => pderivR v y b) =ᶠ[𝓝 x]
        (fun y => ∑ α : Fin 2, pderivR u (ψ y) α * jacMat ψ y α b) := by
      filter_upwards [hU.mem_nhds hx] with y hy; exact hv_chain y hy b
    have hψ_diff : DifferentiableAt ℝ ψ x :=
      (hψ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hu_pd_sm : ∀ α : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun z => pderivR u z α) := fun α =>
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single α (1 : ℝ))).contDiff.comp
        (hu.fderiv_right (by simp))
    have hu_pd_comp_diff : ∀ α : Fin 2, DifferentiableAt ℝ (fun y => pderivR u (ψ y) α) x :=
      fun α => (((hu_pd_sm α).contDiffAt).differentiableAt (by simp)).comp x hψ_diff
    have hJ_diff : ∀ α p : Fin 2, DifferentiableAt ℝ (fun y => jacMat ψ y α p) x :=
      fun α p => ((hJ_smooth α p).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hpd_ucomp : ∀ α : Fin 2,
        pderivR (fun y => pderivR u (ψ y) α) x a =
          ∑ β : Fin 2, pderivR (fun z => pderivR u z α) (ψ x) β * jacMat ψ x β a := by
      intro α
      have hfd_u : DifferentiableAt ℝ (fun z => pderivR u z α) (ψ x) :=
        ((hu_pd_sm α).contDiffAt).differentiableAt (by simp)
      have hcomp := (hfd_u.hasFDerivAt.comp x hψ_diff.hasFDerivAt).fderiv
      have h1 : pderivR (fun y => pderivR u (ψ y) α) x a =
          fderiv ℝ (fun z => pderivR u z α) (ψ x) (fderiv ℝ ψ x (Pi.single a 1)) := by
        simpa [pderivR, Function.comp_def] using
          congrArg (fun M : Rn 2 →L[ℝ] ℝ => M (Pi.single a 1)) hcomp
      rw [h1]
      let vec : Rn 2 := fderiv ℝ ψ x (Pi.single a 1)
      have hvec : vec = vec 0 • Pi.single (0 : Fin 2) (1 : ℝ) +
          vec 1 • Pi.single (1 : Fin 2) (1 : ℝ) := by
        funext i; fin_cases i <;> simp
      have hvec_eq : ∀ β : Fin 2, vec β = jacMat ψ x β a := fun β => by
        have := fderiv_apply_eq_jacMat hψ_diff (Pi.single a 1) β
        simpa [vec, Fin.sum_univ_two, Pi.single_apply] using this
      conv_lhs => rw [show fderiv ℝ ψ x (Pi.single a 1) = vec from rfl, hvec]
      simp only [map_add, map_smul, smul_eq_mul, Fin.sum_univ_two, hvec_eq, pderivR]
      ring
    have hpd_vb :
        pderivR (fun y => pderivR v y b) x a =
          (∑ α : Fin 2, (∑ β : Fin 2, pderivR (fun z => pderivR u z α) (ψ x) β * jacMat ψ x β a) *
            jacMat ψ x α b) +
          (∑ α : Fin 2, pderivR u (ψ x) α * pderivR (fun y => jacMat ψ y α b) x a) := by
      rw [pderivR, hEv.fderiv_eq]
      change pderivR (fun y => ∑ α : Fin 2, pderivR u (ψ y) α * jacMat ψ y α b) x a = _
      rw [pderivR_sum_of_diff (fun α _ => diffAt_mul (hu_pd_comp_diff α) (hJ_diff α b))]
      simp_rw [pderivR_mul_of_diff (hu_pd_comp_diff _) (hJ_diff _ b) a, hpd_ucomp,
        Finset.sum_add_distrib]
    have hJG_cancel :
        christoffel h0 x a b 0 * pderivR v x 0 + christoffel h0 x a b 1 * pderivR v x 1 =
          ∑ α : Fin 2, pderivR u (ψ x) α * pderivR (fun y => jacMat ψ y α b) x a := by
      rw [hv_chain x hx 0, hv_chain x hx 1]
      have hJG0 : ∀ α : Fin 2,
          jacMat ψ x α 0 * christoffel h0 x a b 0 + jacMat ψ x α 1 * christoffel h0 x a b 1 =
            pderivR (fun y => jacMat ψ y α b) x a := by
        intro α
        have hmul : jacMat ψ x * (jacMat ψ x)⁻¹ = 1 :=
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet x hx))
        dsimp only [h0]
        rw [flatPullback_christoffel_eq hU hψ hdet hx a b 0,
          flatPullback_christoffel_eq hU hψ hdet hx a b 1]
        have hstep :
            jacMat ψ x α 0 * (∑ β : Fin 2, (jacMat ψ x)⁻¹ 0 β *
              pderivR (fun y => jacMat ψ y β b) x a) +
            jacMat ψ x α 1 * (∑ β : Fin 2, (jacMat ψ x)⁻¹ 1 β *
              pderivR (fun y => jacMat ψ y β b) x a) =
            ∑ β : Fin 2, (jacMat ψ x * (jacMat ψ x)⁻¹) α β *
              pderivR (fun y => jacMat ψ y β b) x a := by
          simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
        rw [hstep, hmul]
        rcases fin2_cases α with rfl | rfl <;> simp [Fin.sum_univ_two]
      simp only [Fin.sum_univ_two]
      have h0' := hJG0 0
      have h1' := hJG0 1
      linear_combination pderivR u (ψ x) 0 * h0' + pderivR u (ψ x) 1 * h1'
    rw [hpd_vb, hJG_cancel]
    simp only [Fin.sum_univ_two]; ring
  -- Step 7: Combine `hR_expand` with `hv_hess` and `h0 = Jᵀ J`.
  unfold riemannDown
  have hfactor :
      (∑ e : Fin 2, h x 1 e * riemannUp h x 0 1 0 e) =
        Real.exp (2 * v x) * ∑ e : Fin 2, h0 x 1 e * riemannUp h x 0 1 0 e := by
    simp only [h, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
  change ∑ e : Fin 2, h x 1 e * riemannUp h x 0 1 0 e = _
  rw [hfactor, hR_expand, hv_hess 0 0, hv_hess 1 0, hv_hess 1 1, flatPullbackMat_det]
  have hu_symm : pderivR (fun z => pderivR u z 0) (ψ x) 1 =
      pderivR (fun z => pderivR u z 1) (ψ x) 0 :=
    pderivR_comm_of_contDiffAt hu.contDiffAt 1 0
  simp only [h0, v, Function.comp_def, flatPullbackMat_apply, Matrix.det_fin_two,
    Fin.sum_univ_two, hu_symm]
  ring

-- =========================================================================
-- Section 4: Rectangle IBP lemma — `C^1` limit of flat metrics is flat
-- =========================================================================

/-- 1D integration by parts with a quadratic test factor vanishing at `x₀ ± r`. -/
lemma ibp_quad_1d {x₀ r : ℝ} (hr : 0 < r) {g g' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc (x₀ - r) (x₀ + r), HasDerivAt g (g' t) t)
    (hg' : ContinuousOn g' (Set.Icc (x₀ - r) (x₀ + r))) :
    ∫ t in (x₀ - r)..(x₀ + r), (r ^ 2 - (t - x₀) ^ 2) * g' t =
      ∫ t in (x₀ - r)..(x₀ + r), (2 * (t - x₀)) * g t := by
  have hg : ContinuousOn g (Set.Icc (x₀ - r) (x₀ + r)) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  let φ : ℝ → ℝ := fun t => r ^ 2 - (t - x₀) ^ 2
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (-2 * (t - x₀)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => (s - x₀) ^ 2) ((2 : ℕ) * (t - x₀) ^ (2 - 1) * 1) t :=
      ((hasDerivAt_id t).sub_const x₀).pow 2
    have h2 : HasDerivAt (fun s : ℝ => r ^ 2 - (s - x₀) ^ 2)
        (0 - (2 : ℕ) * (t - x₀) ^ (2 - 1) * 1) t :=
      (hasDerivAt_const t (r ^ 2)).sub h1
    change HasDerivAt (fun s : ℝ => r ^ 2 - (s - x₀) ^ 2) (-2 * (t - x₀)) t
    convert h2 using 1
    norm_num
  have hprod_deriv : ∀ t ∈ Set.uIcc (x₀ - r) (x₀ + r),
      HasDerivAt (fun s => φ s * g s) ((-2 * (t - x₀)) * g t + φ t * g' t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact (hφ_deriv t).mul (hderiv t ht)
  have hcont_lhs : ContinuousOn (fun t => φ t * g' t) (Set.Icc (x₀ - r) (x₀ + r)) :=
    (continuousOn_const.sub ((continuousOn_id.sub continuousOn_const).pow 2)).mul hg'
  have hcont_rhs : ContinuousOn (fun t => (-2 * (t - x₀)) * g t) (Set.Icc (x₀ - r) (x₀ + r)) :=
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul hg
  have hint_lhs : IntervalIntegrable (fun t => φ t * g' t) volume (x₀ - r) (x₀ + r) :=
    (hcont_lhs.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have hint_rhs : IntervalIntegrable (fun t => (-2 * (t - x₀)) * g t) volume (x₀ - r) (x₀ + r) :=
    (hcont_rhs.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hint_rhs.add hint_lhs)
  have hzero : φ (x₀ + r) * g (x₀ + r) - φ (x₀ - r) * g (x₀ - r) = 0 := by
    simp only [φ]; ring
  rw [hzero, intervalIntegral.integral_add hint_rhs hint_lhs] at hftc
  have hneg : ∫ t in (x₀ - r)..(x₀ + r), (-2 * (t - x₀)) * g t =
      -(∫ t in (x₀ - r)..(x₀ + r), (2 * (t - x₀)) * g t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => by ring
  linarith

/-- Uniform convergence of Christoffel symbols on a compact subset `K ⊆ U` from `C^1` convergence
of smooth non-degenerate 2D metrics `H j → G`. -/
lemma christoffel_unif_of_C1 {U : Set (Rn 2)} (hU : IsOpen U)
    {H : ℕ → Rn 2 → Matrix (Fin 2) (Fin 2) ℝ} {G : Rn 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH_det : ∀ j, ∀ x ∈ U, (H j x).det ≠ 0)
    (hG_sm : ∀ a b, ContDiffOn ℝ 1 (fun x => G x a b) U)
    (hG_det : ∀ x ∈ U, (G x).det ≠ 0)
    (hC1 : ∀ K : Set (Rn 2), IsCompact K → K ⊆ U → ∀ a b : Fin 2,
      (∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ x ∈ K, |H j x a b - G x a b| < ε) ∧
      (∀ c : Fin 2, ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ x ∈ K,
        |pderivR (fun y => H j y a b) x c - pderivR (fun y => G y a b) x c| < ε))
    {K : Set (Rn 2)} (hK_comp : IsCompact K) (hK_sub : K ⊆ U) (hK_ne : K.Nonempty)
    (p q s : Fin 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ j ≥ N, ∀ x ∈ K, |christoffel (H j) x p q s - christoffel G x p q s| < ε := by
  have hG_det_cont : ContinuousOn (fun x => |(G x).det|) K := by
    refine (((((hG_sm 0 0).continuousOn.mul (hG_sm 1 1).continuousOn).sub
      ((hG_sm 0 1).continuousOn.mul (hG_sm 1 0).continuousOn)).mono hK_sub).abs).congr ?_
    intro x _
    simp only [Matrix.det_fin_two, Pi.sub_apply, Pi.mul_apply]
  obtain ⟨x_min, hx_minK, hx_min⟩ := hK_comp.exists_isMinOn hK_ne hG_det_cont
  let m : ℝ := |(G x_min).det|
  have hm : 0 < m := abs_pos.mpr (hG_det x_min (hK_sub hx_minK))
  have hdet_lb : ∀ x ∈ K, m ≤ |(G x).det| := fun x hx => hx_min hx
  have hC0_bd : ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ K, ∀ u v : Fin 2,
      |G x u v| ≤ B ∧ ∀ w : Fin 2, |pderivR (fun y => G y u v) x w| ≤ B := by
    have hbd1 : ∀ u v : Fin 2, ∃ B : ℝ, ∀ x ∈ K, |G x u v| ≤ B := fun u v => by
      obtain ⟨xm, _, hxm⟩ := hK_comp.exists_isMaxOn hK_ne
        (((hG_sm u v).continuousOn.mono hK_sub).abs)
      exact ⟨|G xm u v|, fun x hx => hxm hx⟩
    have hbd2 : ∀ u v w : Fin 2, ∃ B : ℝ, ∀ x ∈ K, |pderivR (fun y => G y u v) x w| ≤ B :=
      fun u v w => by
        obtain ⟨xm, _, hxm⟩ := hK_comp.exists_isMaxOn hK_ne
          (((pderivR_continuousOn_of_c1 (hG_sm u v) hU w).mono hK_sub).abs)
        exact ⟨|pderivR (fun y => G y u v) xm w|, fun x hx => hxm hx⟩
    choose B1 hB1 using hbd1
    choose B2 hB2 using hbd2
    let B : ℝ := 1 + ∑ u : Fin 2, ∑ v : Fin 2, (|B1 u v| + ∑ w : Fin 2, |B2 u v w|)
    refine ⟨B, ?_, fun x hx u v => ⟨?_, fun w => ?_⟩⟩
    · have : 0 ≤ ∑ u : Fin 2, ∑ v : Fin 2, (|B1 u v| + ∑ w : Fin 2, |B2 u v w|) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      linarith
    · have h1 : |G x u v| ≤ |B1 u v| := (hB1 u v x hx).trans (le_abs_self _)
      have h2 : |B1 u v| ≤
          ∑ u' : Fin 2, ∑ v' : Fin 2, (|B1 u' v'| + ∑ w : Fin 2, |B2 u' v' w|) := by
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun u' => ∑ v' : Fin 2, (|B1 u' v'| + ∑ w : Fin 2, |B2 u' v' w|))
          (fun _ _ => Finset.sum_nonneg fun _ _ =>
            add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
          (Finset.mem_univ u))
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun v' => |B1 u v'| + ∑ w : Fin 2, |B2 u v' w|)
          (fun _ _ => add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
          (Finset.mem_univ v))
        linarith [Finset.sum_nonneg (s := Finset.univ) (fun w _ => abs_nonneg (B2 u v w))]
      linarith
    · have h1 : |pderivR (fun y => G y u v) x w| ≤ |B2 u v w| :=
        (hB2 u v w x hx).trans (le_abs_self _)
      have h2 : |B2 u v w| ≤
          ∑ u' : Fin 2, ∑ v' : Fin 2, (|B1 u' v'| + ∑ w' : Fin 2, |B2 u' v' w'|) := by
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun u' => ∑ v' : Fin 2, (|B1 u' v'| + ∑ w' : Fin 2, |B2 u' v' w'|))
          (fun _ _ => Finset.sum_nonneg fun _ _ =>
            add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
          (Finset.mem_univ u))
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun v' => |B1 u v'| + ∑ w' : Fin 2, |B2 u v' w'|)
          (fun _ _ => add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
          (Finset.mem_univ v))
        have h3 : |B2 u v w| ≤ ∑ w' : Fin 2, |B2 u v w'| :=
          Finset.single_le_sum (f := fun w' => |B2 u v w'|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ w)
        linarith [abs_nonneg (B1 u v)]
      linarith
  rcases hC0_bd with ⟨B, hB1, hB⟩
  let δ : ℝ := min 1 (min (m / (16 * B)) (ε * m ^ 2 / (200 * B ^ 3)))
  have hδ : 0 < δ := by positivity
  have hN_all : ∃ N, ∀ j ≥ N, ∀ x ∈ K, ∀ u v : Fin 2,
      |H j x u v - G x u v| < δ ∧
      ∀ w : Fin 2, |pderivR (fun y => H j y u v) x w - pderivR (fun y => G y u v) x w| < δ := by
    have h0 : ∀ u v : Fin 2, ∃ N, ∀ j ≥ N, ∀ x ∈ K, |H j x u v - G x u v| < δ :=
      fun u v => (hC1 K hK_comp hK_sub u v).1 δ hδ
    have h1 : ∀ u v w : Fin 2, ∃ N, ∀ j ≥ N, ∀ x ∈ K,
        |pderivR (fun y => H j y u v) x w - pderivR (fun y => G y u v) x w| < δ :=
      fun u v w => (hC1 K hK_comp hK_sub u v).2 w δ hδ
    choose N0 hN0 using h0
    choose N1 hN1 using h1
    let N := Finset.univ.sup (fun u : Fin 2 => Finset.univ.sup (fun v : Fin 2 =>
      max (N0 u v) (Finset.univ.sup (fun w : Fin 2 => N1 u v w))))
    refine ⟨N, fun j hj x hx u v => ⟨?_, fun w => ?_⟩⟩
    · have hle : N0 u v ≤ N := by
        refine le_trans (le_max_left (N0 u v) (Finset.univ.sup fun w : Fin 2 => N1 u v w)) ?_
        exact le_trans
          (Finset.le_sup (f := fun v' => max (N0 u v') (Finset.univ.sup fun w : Fin 2 => N1 u v' w))
            (Finset.mem_univ v))
          (Finset.le_sup (f := fun u' => Finset.univ.sup fun v' =>
            max (N0 u' v') (Finset.univ.sup fun w : Fin 2 => N1 u' v' w)) (Finset.mem_univ u))
      exact hN0 u v j (hle.trans hj) x hx
    · have hle : N1 u v w ≤ N := by
        refine le_trans (Finset.le_sup (f := fun w' => N1 u v w') (Finset.mem_univ w)) ?_
        refine le_trans (le_max_right (N0 u v) (Finset.univ.sup fun w' : Fin 2 => N1 u v w')) ?_
        exact le_trans
          (Finset.le_sup
            (f := fun v' => max (N0 u v') (Finset.univ.sup fun w' : Fin 2 => N1 u v' w'))
            (Finset.mem_univ v))
          (Finset.le_sup (f := fun u' => Finset.univ.sup fun v' =>
            max (N0 u' v') (Finset.univ.sup fun w' : Fin 2 => N1 u' v' w')) (Finset.mem_univ u))
      exact hN1 u v w j (hle.trans hj) x hx
  rcases hN_all with ⟨N, hN⟩
  refine ⟨N, fun j hj x hx => ?_⟩
  have hH_le : ∀ u v : Fin 2, |H j x u v| ≤ 2 * B := fun u v => by
    have h1 := (hN j hj x hx u v).1
    have h2 := (hB x hx u v).1
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have := abs_sub_abs_le_abs_sub (H j x u v) (G x u v)
    linarith
  have hdet_diff : |(H j x).det - (G x).det| ≤ 6 * B * δ := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]
    have hsplit : H j x 0 0 * H j x 1 1 - H j x 0 1 * H j x 1 0 -
        (G x 0 0 * G x 1 1 - G x 0 1 * G x 1 0) =
        H j x 0 0 * (H j x 1 1 - G x 1 1) + (H j x 0 0 - G x 0 0) * G x 1 1 -
        H j x 0 1 * (H j x 1 0 - G x 1 0) - (H j x 0 1 - G x 0 1) * G x 1 0 := by ring
    rw [hsplit]
    have t1 := abs_sub_le (H j x 0 0 * (H j x 1 1 - G x 1 1) + (H j x 0 0 - G x 0 0) * G x 1 1 -
      H j x 0 1 * (H j x 1 0 - G x 1 0)) 0 ((H j x 0 1 - G x 0 1) * G x 1 0)
    have t2 := abs_sub_le (H j x 0 0 * (H j x 1 1 - G x 1 1) + (H j x 0 0 - G x 0 0) * G x 1 1) 0
      (H j x 0 1 * (H j x 1 0 - G x 1 0))
    have t3 := abs_add_le (H j x 0 0 * (H j x 1 1 - G x 1 1)) ((H j x 0 0 - G x 0 0) * G x 1 1)
    simp only [sub_zero, zero_sub, abs_neg, abs_mul] at t1 t2 t3
    have p1 : |H j x 0 0| * |H j x 1 1 - G x 1 1| ≤ (2 * B) * δ :=
      mul_le_mul (hH_le 0 0) (hN j hj x hx 1 1).1.le (abs_nonneg _) (by positivity)
    have p2 : |H j x 0 0 - G x 0 0| * |G x 1 1| ≤ δ * B :=
      mul_le_mul (hN j hj x hx 0 0).1.le (hB x hx 1 1).1 (abs_nonneg _) hδ.le
    have p3 : |H j x 0 1| * |H j x 1 0 - G x 1 0| ≤ (2 * B) * δ :=
      mul_le_mul (hH_le 0 1) (hN j hj x hx 1 0).1.le (abs_nonneg _) (by positivity)
    have p4 : |H j x 0 1 - G x 0 1| * |G x 1 0| ≤ δ * B :=
      mul_le_mul (hN j hj x hx 0 1).1.le (hB x hx 1 0).1 (abs_nonneg _) hδ.le
    linarith
  have hdet_H_lb : m / 2 ≤ |(H j x).det| := by
    have hδm : δ ≤ m / (16 * B) := (min_le_right _ _).trans (min_le_left _ _)
    have h6 : 6 * B * δ ≤ m / 2 := by
      have h16 : 0 < 16 * B := by positivity
      have : δ * (16 * B) ≤ m := (le_div_iff₀ h16).mp hδm
      linarith
    have := abs_sub_abs_le_abs_sub (G x).det (H j x).det
    rw [abs_sub_comm] at this
    linarith [hdet_lb x hx]
  have hinv_diff : ∀ u v : Fin 2, |(H j x)⁻¹ u v - (G x)⁻¹ u v| ≤ 16 * B ^ 2 * δ / m ^ 2 := by
    intro u v
    have hH_det_ne := hH_det j x (hK_sub hx)
    have hG_det_ne := hG_det x (hK_sub hx)
    rw [inv_fin_two_eq hH_det_ne, inv_fin_two_eq hG_det_ne]
    have hfrac : ∀ numH numG : ℝ, |numH - numG| < δ → |numG| ≤ B →
        |numH / (H j x).det - numG / (G x).det| ≤ 16 * B ^ 2 * δ / m ^ 2 := by
      intro numH numG hnum hnumB
      have hsub : numH / (H j x).det - numG / (G x).det =
          ((numH - numG) * (G x).det - numG * ((H j x).det - (G x).det)) /
            ((H j x).det * (G x).det) := by
        field_simp [hH_det_ne, hG_det_ne]; ring
      rw [hsub, abs_div, abs_mul]
      have hGdet_le : |(G x).det| ≤ 2 * B ^ 2 := by
        rw [Matrix.det_fin_two]
        have t0 := abs_sub_le (G x 0 0 * G x 1 1) 0 (G x 0 1 * G x 1 0)
        simp only [sub_zero, zero_sub, abs_neg, abs_mul] at t0
        have q1 : |G x 0 0| * |G x 1 1| ≤ B * B :=
          mul_le_mul (hB x hx 0 0).1 (hB x hx 1 1).1 (abs_nonneg _) (by positivity)
        have q2 : |G x 0 1| * |G x 1 0| ≤ B * B :=
          mul_le_mul (hB x hx 0 1).1 (hB x hx 1 0).1 (abs_nonneg _) (by positivity)
        linarith
      have hnum_ub :
          |(numH - numG) * (G x).det - numG * ((H j x).det - (G x).det)| ≤ 8 * B ^ 2 * δ := by
        have t := abs_sub_le ((numH - numG) * (G x).det) 0 (numG * ((H j x).det - (G x).det))
        simp only [sub_zero, zero_sub, abs_neg, abs_mul] at t
        have q1 : |numH - numG| * |(G x).det| ≤ δ * (2 * B ^ 2) :=
          mul_le_mul hnum.le hGdet_le (abs_nonneg _) hδ.le
        have q2 : |numG| * |(H j x).det - (G x).det| ≤ B * (6 * B * δ) :=
          mul_le_mul hnumB hdet_diff (abs_nonneg _) (by positivity)
        linarith
      have hden_lb : m ^ 2 / 2 ≤ |(H j x).det| * |(G x).det| := by
        calc m ^ 2 / 2 = (m / 2) * m := by ring
          _ ≤ |(H j x).det| * |(G x).det| :=
            mul_le_mul hdet_H_lb (hdet_lb x hx) hm.le (by linarith)
      have hden_pos : 0 < |(H j x).det| * |(G x).det| :=
        mul_pos (by linarith) (by linarith [hdet_lb x hx])
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      calc |(numH - numG) * (G x).det - numG * ((H j x).det - (G x).det)| * m ^ 2
          ≤ (8 * B ^ 2 * δ) * m ^ 2 := mul_le_mul_of_nonneg_right hnum_ub (by positivity)
        _ = 16 * B ^ 2 * δ * (m ^ 2 / 2) := by ring
        _ ≤ 16 * B ^ 2 * δ * (|(H j x).det| * |(G x).det|) :=
          mul_le_mul_of_nonneg_left hden_lb (by positivity)
    rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl <;> simp
    · exact hfrac _ _ (hN j hj x hx 1 1).1 (hB x hx 1 1).1
    · exact hfrac (-H j x 0 1) (-G x 0 1)
        (by rw [show -H j x 0 1 - -G x 0 1 = -(H j x 0 1 - G x 0 1) by ring, abs_neg]
            exact (hN j hj x hx 0 1).1)
        (by simpa using (hB x hx 0 1).1)
    · exact hfrac (-H j x 1 0) (-G x 1 0)
        (by rw [show -H j x 1 0 - -G x 1 0 = -(H j x 1 0 - G x 1 0) by ring, abs_neg]
            exact (hN j hj x hx 1 0).1)
        (by simpa using (hB x hx 1 0).1)
    · exact hfrac _ _ (hN j hj x hx 0 0).1 (hB x hx 0 0).1
  have hinv_H_le : ∀ u v : Fin 2, |(H j x)⁻¹ u v| ≤ 4 * B / m := by
    intro u v
    rw [inv_fin_two_eq (hH_det j x (hK_sub hx))]
    have hdiv : ∀ z : ℝ, |z| ≤ 2 * B → |z / (H j x).det| ≤ 4 * B / m := by
      intro z hz
      rw [abs_div, div_le_div_iff₀ (by linarith) hm]
      calc |z| * m ≤ (2 * B) * m := mul_le_mul_of_nonneg_right hz hm.le
        _ = 4 * B * (m / 2) := by ring
        _ ≤ 4 * B * |(H j x).det| := mul_le_mul_of_nonneg_left hdet_H_lb (by positivity)
    rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl <;> simp
    · exact hdiv _ (hH_le 1 1)
    · exact hdiv (-H j x 0 1) (by simpa using hH_le 0 1)
    · exact hdiv (-H j x 1 0) (by simpa using hH_le 1 0)
    · exact hdiv _ (hH_le 0 0)
  unfold christoffel
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Finset.sum_sub_distrib]
  have hterm : ∀ e : Fin 2,
      |(H j x)⁻¹ s e *
        (pderivR (fun y => H j y q e) x p + pderivR (fun y => H j y p e) x q -
         pderivR (fun y => H j y p q) x e) -
       (G x)⁻¹ s e *
        (pderivR (fun y => G y q e) x p + pderivR (fun y => G y p e) x q -
         pderivR (fun y => G y p q) x e)| ≤
      160 * B ^ 3 * δ / m ^ 2 := by
    intro e
    let dH := pderivR (fun y => H j y q e) x p + pderivR (fun y => H j y p e) x q -
      pderivR (fun y => H j y p q) x e
    let dG := pderivR (fun y => G y q e) x p + pderivR (fun y => G y p e) x q -
      pderivR (fun y => G y p q) x e
    have hd_diff : |dH - dG| ≤ 3 * δ := by
      have h1 := (hN j hj x hx q e).2 p
      have h2 := (hN j hj x hx p e).2 q
      have h3 := (hN j hj x hx p q).2 e
      have hsplit : dH - dG =
          (pderivR (fun y => H j y q e) x p - pderivR (fun y => G y q e) x p) +
          (pderivR (fun y => H j y p e) x q - pderivR (fun y => G y p e) x q) -
          (pderivR (fun y => H j y p q) x e - pderivR (fun y => G y p q) x e) := by ring
      rw [hsplit]
      have t1 := abs_sub_le ((pderivR (fun y => H j y q e) x p - pderivR (fun y => G y q e) x p) +
        (pderivR (fun y => H j y p e) x q - pderivR (fun y => G y p e) x q)) 0
        (pderivR (fun y => H j y p q) x e - pderivR (fun y => G y p q) x e)
      have t2 := abs_add_le (pderivR (fun y => H j y q e) x p - pderivR (fun y => G y q e) x p)
        (pderivR (fun y => H j y p e) x q - pderivR (fun y => G y p e) x q)
      simp only [sub_zero, zero_sub, abs_neg] at t1
      linarith
    have hdG_le : |dG| ≤ 3 * B := by
      have h1 := (hB x hx q e).2 p
      have h2 := (hB x hx p e).2 q
      have h3 := (hB x hx p q).2 e
      have t1 := abs_sub_le (pderivR (fun y => G y q e) x p + pderivR (fun y => G y p e) x q) 0
        (pderivR (fun y => G y p q) x e)
      have t2 := abs_add_le (pderivR (fun y => G y q e) x p) (pderivR (fun y => G y p e) x q)
      simp only [sub_zero, zero_sub, abs_neg] at t1
      linarith
    have hsplit : (H j x)⁻¹ s e * dH - (G x)⁻¹ s e * dG =
        (H j x)⁻¹ s e * (dH - dG) + ((H j x)⁻¹ s e - (G x)⁻¹ s e) * dG := by ring
    rw [hsplit]
    have t := abs_add_le ((H j x)⁻¹ s e * (dH - dG)) (((H j x)⁻¹ s e - (G x)⁻¹ s e) * dG)
    rw [abs_mul, abs_mul] at t
    have h1 := hinv_H_le s e
    have h2 := hinv_diff s e
    have hm_le : m ≤ 2 * B ^ 2 := by
      show |(G x_min).det| ≤ 2 * B ^ 2
      rw [Matrix.det_fin_two]
      have t0 := abs_sub_le (G x_min 0 0 * G x_min 1 1) 0 (G x_min 0 1 * G x_min 1 0)
      simp only [sub_zero, zero_sub, abs_neg, abs_mul] at t0
      have q1 : |G x_min 0 0| * |G x_min 1 1| ≤ B * B :=
        mul_le_mul (hB x_min hx_minK 0 0).1 (hB x_min hx_minK 1 1).1 (abs_nonneg _) (by positivity)
      have q2 : |G x_min 0 1| * |G x_min 1 0| ≤ B * B :=
        mul_le_mul (hB x_min hx_minK 0 1).1 (hB x_min hx_minK 1 0).1 (abs_nonneg _) (by positivity)
      linarith
    have hp1 : |(H j x)⁻¹ s e| * |dH - dG| ≤ 12 * B * δ / m := by
      calc |(H j x)⁻¹ s e| * |dH - dG|
          ≤ (4 * B / m) * (3 * δ) := mul_le_mul h1 hd_diff (abs_nonneg _) (by positivity)
        _ = 12 * B * δ / m := by ring
    have hp1' : 12 * B * δ / m ≤ 24 * B ^ 3 * δ / m ^ 2 := by
      rw [div_le_div_iff₀ hm (by positivity)]
      calc 12 * B * δ * m ^ 2 = (12 * B * δ * m) * m := by ring
        _ ≤ (12 * B * δ * m) * (2 * B ^ 2) := mul_le_mul_of_nonneg_left hm_le (by positivity)
        _ = 24 * B ^ 3 * δ * m := by ring
    have hp2 : |(H j x)⁻¹ s e - (G x)⁻¹ s e| * |dG| ≤ 48 * B ^ 3 * δ / m ^ 2 := by
      calc |(H j x)⁻¹ s e - (G x)⁻¹ s e| * |dG|
          ≤ (16 * B ^ 2 * δ / m ^ 2) * (3 * B) :=
            mul_le_mul h2 hdG_le (abs_nonneg _) (by positivity)
        _ = 48 * B ^ 3 * δ / m ^ 2 := by ring
    have hsum72 : 24 * B ^ 3 * δ / m ^ 2 + 48 * B ^ 3 * δ / m ^ 2 ≤ 160 * B ^ 3 * δ / m ^ 2 := by
      rw [← add_div]
      have hB3δ : 0 ≤ B ^ 3 * δ := by positivity
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hsum_le : |∑ e : Fin 2, ((H j x)⁻¹ s e *
        (pderivR (fun y => H j y q e) x p + pderivR (fun y => H j y p e) x q -
         pderivR (fun y => H j y p q) x e) -
       (G x)⁻¹ s e *
        (pderivR (fun y => G y q e) x p + pderivR (fun y => G y p e) x q -
         pderivR (fun y => G y p q) x e))| ≤ 320 * B ^ 3 * δ / m ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hadd := add_le_add (hterm 0) (hterm 1)
    have h320 : 160 * B ^ 3 * δ / m ^ 2 + 160 * B ^ 3 * δ / m ^ 2 = 320 * B ^ 3 * δ / m ^ 2 := by
      ring
    simpa [Fin.sum_univ_two, h320] using hadd
  have hδe : δ ≤ ε * m ^ 2 / (200 * B ^ 3) := (min_le_right _ _).trans (min_le_right _ _)
  have h200 : 0 < 200 * B ^ 3 := by positivity
  have hmul_e : δ * (200 * B ^ 3) ≤ ε * m ^ 2 := (le_div_iff₀ h200).mp hδe
  have hfin : (1 / 2 : ℝ) * (320 * B ^ 3 * δ / m ^ 2) < ε := by
    rw [show (1 / 2 : ℝ) * (320 * B ^ 3 * δ / m ^ 2) = 160 * B ^ 3 * δ / m ^ 2 by ring,
        div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Quadratic test function `(r² - (x 0 - x₀ 0)²)(r² - (x 1 - x₀ 1)²)` vanishing on `∂([x₀±r]²)`. -/
def boxTestΦ (x₀ : Rn 2) (r : ℝ) (x : Rn 2) : ℝ :=
  (r ^ 2 - (x 0 - x₀ 0) ^ 2) * (r ^ 2 - (x 1 - x₀ 1) ^ 2)

/-- Integrated-by-parts integrand for `boxTestΦ x₀ r * riemannUp M _ a b c d`. -/
noncomputable def boxIbpIntegrand (x₀ : Rn 2) (r : ℝ) (a b c d : Fin 2)
    (M : Rn 2 → Matrix (Fin 2) (Fin 2) ℝ) (x : Rn 2) : ℝ :=
  (if a = 0 then (2 * (x 0 - x₀ 0)) * (r ^ 2 - (x 1 - x₀ 1) ^ 2)
   else (r ^ 2 - (x 0 - x₀ 0) ^ 2) * (2 * (x 1 - x₀ 1))) * christoffel M x b c d -
  (if b = 0 then (2 * (x 0 - x₀ 0)) * (r ^ 2 - (x 1 - x₀ 1) ^ 2)
   else (r ^ 2 - (x 0 - x₀ 0) ^ 2) * (2 * (x 1 - x₀ 1))) * christoffel M x a c d +
  boxTestΦ x₀ r x *
    ((∑ e : Fin 2, christoffel M x a e d * christoffel M x b c e) -
     (∑ e : Fin 2, christoffel M x b e d * christoffel M x a c e))

/-- Integration-by-parts formula for `boxTestΦ * riemannUp M` on a closed square `K ⊆ U`. -/
lemma ibp_riemannUp_box {U : Set (Rn 2)} (hU : IsOpen U) {x₀ : Rn 2} {r : ℝ} (hr : 0 < r)
    (hK_sub : {x : Rn 2 | x 0 ∈ Set.Icc (x₀ 0 - r) (x₀ 0 + r) ∧
        x 1 ∈ Set.Icc (x₀ 1 - r) (x₀ 1 + r)} ⊆ U)
    (M : Rn 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hM_chr : ∀ p q s, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel M x p q s) U)
    (a b c d : Fin 2) :
    ∫ x in {x : Rn 2 | x 0 ∈ Set.Icc (x₀ 0 - r) (x₀ 0 + r) ∧
        x 1 ∈ Set.Icc (x₀ 1 - r) (x₀ 1 + r)}, boxTestΦ x₀ r x * riemannUp M x a b c d =
      ∫ x in {x : Rn 2 | x 0 ∈ Set.Icc (x₀ 0 - r) (x₀ 0 + r) ∧
        x 1 ∈ Set.Icc (x₀ 1 - r) (x₀ 1 + r)}, boxIbpIntegrand x₀ r a b c d M x := by
  let K : Set (Rn 2) :=
    {x : Rn 2 | x 0 ∈ Set.Icc (x₀ 0 - r) (x₀ 0 + r) ∧ x 1 ∈ Set.Icc (x₀ 1 - r) (x₀ 1 + r)}
  have hK_comp : IsCompact K := by
    have heq : K = Set.pi Set.univ (fun i : Fin 2 => Set.Icc (x₀ i - r) (x₀ i + r)) := by
      ext x
      simp only [K, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
        forall_true_left, Fin.forall_fin_two]
    rw [heq]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  let φ0 : ℝ → ℝ := fun t => r ^ 2 - (t - x₀ 0) ^ 2
  let φ1 : ℝ → ℝ := fun s => r ^ 2 - (s - x₀ 1) ^ 2
  let Φ : Rn 2 → ℝ := boxTestΦ x₀ r
  have hpd_int : ∀ (dir p q idx : Fin 2),
      ∫ x in K, Φ x * pderivR (fun y => christoffel M y p q idx) x dir =
        ∫ x in K,
          (if dir = 0 then (2 * (x 0 - x₀ 0)) * φ1 (x 1)
           else φ0 (x 0) * (2 * (x 1 - x₀ 1))) * christoffel M x p q idx := by
    intro dir p q idx
    have hf_sm := hM_chr p q idx
    have hpd_sm := pderivR_contDiffOn hf_sm hU dir
    have hΦ_cont : Continuous Φ :=
      (continuous_const.sub ((continuous_apply 0 |>.sub continuous_const).pow 2)).mul
        (continuous_const.sub ((continuous_apply 1 |>.sub continuous_const).pow 2))
    have hL_cont :
        ContinuousOn (fun x => Φ x * pderivR (fun y => christoffel M y p q idx) x dir) K :=
      hΦ_cont.continuousOn.mul (hpd_sm.continuousOn.mono hK_sub)
    have hR_cont : ContinuousOn (fun x =>
        (if dir = 0 then (2 * (x 0 - x₀ 0)) * φ1 (x 1)
         else φ0 (x 0) * (2 * (x 1 - x₀ 1))) * christoffel M x p q idx) K := by
      refine ContinuousOn.mul ?_ (hf_sm.continuousOn.mono hK_sub)
      rcases fin2_cases dir with rfl | rfl <;> simp [φ0, φ1]
      · exact ((continuous_const.mul ((continuous_apply 0).sub continuous_const)).mul
          (continuous_const.sub (((continuous_apply 1).sub continuous_const).pow 2))).continuousOn
      · exact ((continuous_const.sub (((continuous_apply 0).sub continuous_const).pow 2)).mul
          (continuous_const.mul ((continuous_apply 1).sub continuous_const))).continuousOn
    rw [setIntegral_box_eq_iterated (by linarith) (by linarith) hL_cont,
        setIntegral_box_eq_iterated (by linarith) (by linarith) hR_cont]
    rcases fin2_cases dir with rfl | rfl
    · have hswap : ∀ (F : ℝ → ℝ → ℝ),
          ContinuousOn (fun z : ℝ × ℝ => F z.1 z.2)
            (Set.Icc (x₀ 0 - r) (x₀ 0 + r) ×ˢ Set.Icc (x₀ 1 - r) (x₀ 1 + r)) →
          (∫ t in (x₀ 0 - r)..(x₀ 0 + r), ∫ s in (x₀ 1 - r)..(x₀ 1 + r), F t s) =
          (∫ s in (x₀ 1 - r)..(x₀ 1 + r), ∫ t in (x₀ 0 - r)..(x₀ 0 + r), F t s) := by
        intro F hFc
        let μ0 : Measure ℝ := volume.restrict (Set.Ioc (x₀ 0 - r) (x₀ 0 + r))
        let μ1 : Measure ℝ := volume.restrict (Set.Ioc (x₀ 1 - r) (x₀ 1 + r))
        simp_rw [intervalIntegral.integral_of_le (by linarith : x₀ 0 - r ≤ x₀ 0 + r),
                 intervalIntegral.integral_of_le (by linarith : x₀ 1 - r ≤ x₀ 1 + r)]
        have hsub : Set.Ioc (x₀ 0 - r) (x₀ 0 + r) ×ˢ Set.Ioc (x₀ 1 - r) (x₀ 1 + r) ⊆
            Set.Icc (x₀ 0 - r) (x₀ 0 + r) ×ˢ Set.Icc (x₀ 1 - r) (x₀ 1 + r) :=
          Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
        have hint : Integrable (Function.uncurry F) (μ0.prod μ1) := by
          have hpeq : μ0.prod μ1 =
              volume.restrict (Set.Ioc (x₀ 0 - r) (x₀ 0 + r) ×ˢ Set.Ioc (x₀ 1 - r) (x₀ 1 + r)) := by
            dsimp [μ0, μ1]; rw [Measure.prod_restrict]; rfl
          rw [hpeq]
          exact (hFc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
        exact MeasureTheory.integral_integral_swap hint
      have hmap_cont : Continuous (fun z : ℝ × ℝ => (![z.1, z.2] : Rn 2)) :=
        continuous_pi fun i => by
          rcases fin2_cases i with rfl | rfl <;> [exact continuous_fst; exact continuous_snd]
      rw [hswap _ (hL_cont.comp hmap_cont.continuousOn (fun z hz => hz)),
          hswap _ (hR_cont.comp hmap_cont.continuousOn (fun z hz => hz))]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by linarith)] at hs
      have hslice_deriv : ∀ t ∈ Set.Icc (x₀ 0 - r) (x₀ 0 + r),
          HasDerivAt (fun t' => christoffel M ![t', s] p q idx)
            (pderivR (fun y => christoffel M y p q idx) ![t, s] 0) t := by
        intro t ht
        have hmem : ![t, s] ∈ U := hK_sub ⟨ht, hs⟩
        have hd : DifferentiableAt ℝ (fun y => christoffel M y p q idx) ![t, s] :=
          (hf_sm.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)
        have hlin : HasDerivAt (fun t' : ℝ => (![t', s] : Rn 2)) (Pi.single 0 1) t := by
          rw [hasDerivAt_pi]
          intro i; rcases fin2_cases i with rfl | rfl
          · simpa [Pi.single_apply] using hasDerivAt_id' t
          · simpa [Pi.single_apply] using hasDerivAt_const t s
        exact hd.hasFDerivAt.comp_hasDerivAt t hlin
      have hslice_cont :
          ContinuousOn (fun t => pderivR (fun y => christoffel M y p q idx) ![t, s] 0)
          (Set.Icc (x₀ 0 - r) (x₀ 0 + r)) := by
        refine (hpd_sm.continuousOn.mono hK_sub).comp ?_ (fun t ht => ⟨ht, hs⟩)
        exact (continuous_pi fun i => by
          rcases fin2_cases i with rfl | rfl <;>
            [exact continuous_id; exact continuous_const]).continuousOn
      have h1d := ibp_quad_1d hr hslice_deriv hslice_cont
      have hl : (∫ t in (x₀ 0 - r)..(x₀ 0 + r), Φ ![t, s] *
          pderivR (fun y => christoffel M y p q idx) ![t, s] 0) =
          φ1 s * ∫ t in (x₀ 0 - r)..(x₀ 0 + r), φ0 t *
            pderivR (fun y => christoffel M y p q idx) ![t, s] 0 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => by
          simp only [Φ, boxTestΦ, φ0, φ1, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [hl, h1d, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ite_true]; ring
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      have hslice_deriv : ∀ s ∈ Set.Icc (x₀ 1 - r) (x₀ 1 + r),
          HasDerivAt (fun s' => christoffel M ![t, s'] p q idx)
            (pderivR (fun y => christoffel M y p q idx) ![t, s] 1) s := by
        intro s hs
        have hmem : ![t, s] ∈ U := hK_sub ⟨ht, hs⟩
        have hd : DifferentiableAt ℝ (fun y => christoffel M y p q idx) ![t, s] :=
          (hf_sm.contDiffAt (hU.mem_nhds hmem)).differentiableAt (by simp)
        have hlin : HasDerivAt (fun s' : ℝ => (![t, s'] : Rn 2)) (Pi.single 1 1) s := by
          rw [hasDerivAt_pi]
          intro i; rcases fin2_cases i with rfl | rfl
          · simpa [Pi.single_apply] using hasDerivAt_const s t
          · simpa [Pi.single_apply] using hasDerivAt_id' s
        exact hd.hasFDerivAt.comp_hasDerivAt s hlin
      have hslice_cont :
          ContinuousOn (fun s => pderivR (fun y => christoffel M y p q idx) ![t, s] 1)
          (Set.Icc (x₀ 1 - r) (x₀ 1 + r)) := by
        refine (hpd_sm.continuousOn.mono hK_sub).comp ?_ (fun s hs => ⟨ht, hs⟩)
        exact (continuous_pi fun i => by
          rcases fin2_cases i with rfl | rfl <;>
            [exact continuous_const; exact continuous_id]).continuousOn
      have h1d := ibp_quad_1d hr hslice_deriv hslice_cont
      have hl : (∫ s in (x₀ 1 - r)..(x₀ 1 + r), Φ ![t, s] *
          pderivR (fun y => christoffel M y p q idx) ![t, s] 1) =
          φ0 t * ∫ s in (x₀ 1 - r)..(x₀ 1 + r), φ1 s *
            pderivR (fun y => christoffel M y p q idx) ![t, s] 1 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ => by
          simp only [Φ, boxTestΦ, φ0, φ1, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [hl, h1d, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          if_neg (by decide : (1 : Fin 2) ≠ 0)]; ring
  have hΦ_cont : Continuous Φ :=
    (continuous_const.sub ((continuous_apply 0 |>.sub continuous_const).pow 2)).mul
      (continuous_const.sub ((continuous_apply 1 |>.sub continuous_const).pow 2))
  have hi1 : IntegrableOn (fun x => Φ x * pderivR (fun y => christoffel M y b c d) x a) K volume :=
    (hΦ_cont.continuousOn.mul
      ((pderivR_contDiffOn (hM_chr b c d) hU a).continuousOn.mono hK_sub)).integrableOn_compact
      hK_comp
  have hi2 : IntegrableOn (fun x => Φ x * pderivR (fun y => christoffel M y a c d) x b) K volume :=
    (hΦ_cont.continuousOn.mul
      ((pderivR_contDiffOn (hM_chr a c d) hU b).continuousOn.mono hK_sub)).integrableOn_compact
      hK_comp
  have hi3 : IntegrableOn (fun x => Φ x *
      ((∑ e : Fin 2, christoffel M x a e d * christoffel M x b c e) -
      (∑ e : Fin 2, christoffel M x b e d * christoffel M x a c e))) K volume := by
    refine (hΦ_cont.continuousOn.mul ?_).integrableOn_compact hK_comp
    exact (continuousOn_finsetSum Finset.univ fun e _ =>
      ((hM_chr a e d).continuousOn.mono hK_sub).mul ((hM_chr b c e).continuousOn.mono hK_sub)).sub
      (continuousOn_finsetSum Finset.univ fun e _ =>
      ((hM_chr b e d).continuousOn.mono hK_sub).mul ((hM_chr a c e).continuousOn.mono hK_sub))
  have hmul_split : (fun x => Φ x * riemannUp M x a b c d) =
      fun x => (Φ x * pderivR (fun y => christoffel M y b c d) x a -
                Φ x * pderivR (fun y => christoffel M y a c d) x b) +
                Φ x * ((∑ e : Fin 2, christoffel M x a e d * christoffel M x b c e) -
                       (∑ e : Fin 2, christoffel M x b e d * christoffel M x a c e)) := by
    funext x; unfold riemannUp; ring
  have hr1 : IntegrableOn (fun x =>
      (if a = 0 then (2 * (x 0 - x₀ 0)) * φ1 (x 1) else φ0 (x 0) * (2 * (x 1 - x₀ 1))) *
        christoffel M x b c d) K volume := by
    refine (ContinuousOn.mul ?_
      ((hM_chr b c d).continuousOn.mono hK_sub)).integrableOn_compact hK_comp
    rcases fin2_cases a with rfl | rfl <;> simp [φ0, φ1]
    · exact ((continuous_const.mul ((continuous_apply 0).sub continuous_const)).mul
        (continuous_const.sub (((continuous_apply 1).sub continuous_const).pow 2))).continuousOn
    · exact ((continuous_const.sub (((continuous_apply 0).sub continuous_const).pow 2)).mul
        (continuous_const.mul ((continuous_apply 1).sub continuous_const))).continuousOn
  have hr2 : IntegrableOn (fun x =>
      (if b = 0 then (2 * (x 0 - x₀ 0)) * φ1 (x 1) else φ0 (x 0) * (2 * (x 1 - x₀ 1))) *
        christoffel M x a c d) K volume := by
    refine (ContinuousOn.mul ?_
      ((hM_chr a c d).continuousOn.mono hK_sub)).integrableOn_compact hK_comp
    rcases fin2_cases b with rfl | rfl <;> simp [φ0, φ1]
    · exact ((continuous_const.mul ((continuous_apply 0).sub continuous_const)).mul
        (continuous_const.sub (((continuous_apply 1).sub continuous_const).pow 2))).continuousOn
    · exact ((continuous_const.sub (((continuous_apply 0).sub continuous_const).pow 2)).mul
        (continuous_const.mul ((continuous_apply 1).sub continuous_const))).continuousOn
  have hi12 : IntegrableOn (fun x => Φ x * pderivR (fun y => christoffel M y b c d) x a -
      Φ x * pderivR (fun y => christoffel M y a c d) x b) K volume := hi1.sub hi2
  have hr12 : IntegrableOn (fun x =>
      (if a = 0 then (2 * (x 0 - x₀ 0)) * φ1 (x 1) else φ0 (x 0) * (2 * (x 1 - x₀ 1))) *
        christoffel M x b c d -
      (if b = 0 then (2 * (x 0 - x₀ 0)) * φ1 (x 1) else φ0 (x 0) * (2 * (x 1 - x₀ 1))) *
        christoffel M x a c d) K volume := hr1.sub hr2
  change ∫ x in K, Φ x * riemannUp M x a b c d = ∫ x in K, boxIbpIntegrand x₀ r a b c d M x
  rw [hmul_split, MeasureTheory.integral_add hi12 hi3,
      MeasureTheory.integral_sub hi1 hi2, hpd_int a b c d, hpd_int b a c d,
      ← MeasureTheory.integral_sub hr1 hr2, ← MeasureTheory.integral_add hr12 hi3]
  rfl

/-- Continuity of `boxIbpIntegrand` on a compact box `K ⊆ U` for a metric `M` with continuous
Christoffel symbols. -/
lemma boxIbpIntegrand_continuousOn {U : Set (Rn 2)} {x₀ : Rn 2} {r : ℝ}
    {K : Set (Rn 2)} (hK_sub : K ⊆ U) (a b c d : Fin 2)
    (M : Rn 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hM : ∀ p q s, ContinuousOn (fun x => christoffel M x p q s) U) :
    ContinuousOn (boxIbpIntegrand x₀ r a b c d M) K := by
  have hΦ_cont : Continuous (boxTestΦ x₀ r) :=
    (continuous_const.sub ((continuous_apply 0 |>.sub continuous_const).pow 2)).mul
      (continuous_const.sub ((continuous_apply 1 |>.sub continuous_const).pow 2))
  have hd_cont : ∀ dir : Fin 2, Continuous (fun x : Rn 2 =>
      if dir = 0 then (2 * (x 0 - x₀ 0)) * (r ^ 2 - (x 1 - x₀ 1) ^ 2)
      else (r ^ 2 - (x 0 - x₀ 0) ^ 2) * (2 * (x 1 - x₀ 1))) := by
    intro dir; rcases fin2_cases dir with rfl | rfl <;> simp
    · exact (continuous_const.mul ((continuous_apply 0).sub continuous_const)).mul
        (continuous_const.sub (((continuous_apply 1).sub continuous_const).pow 2))
    · exact (continuous_const.sub (((continuous_apply 0).sub continuous_const).pow 2)).mul
        (continuous_const.mul ((continuous_apply 1).sub continuous_const))
  exact (((hd_cont a).continuousOn.mul ((hM b c d).mono hK_sub)).sub
    ((hd_cont b).continuousOn.mul ((hM a c d).mono hK_sub))).add
    (hΦ_cont.continuousOn.mul
      ((continuousOn_finsetSum Finset.univ fun e _ =>
          ((hM a e d).mono hK_sub).mul ((hM b c e).mono hK_sub)).sub
       (continuousOn_finsetSum Finset.univ fun e _ =>
          ((hM b e d).mono hK_sub).mul ((hM a c e).mono hK_sub))))

/-- Pointwise stability bound for `boxIbpIntegrand` when Christoffel symbols are `ε₀`-close. -/
lemma boxIbpIntegrand_diff_bound {x₀ : Rn 2} {r C ε₀ : ℝ} (hr : 0 < r)
    (hC1 : 1 ≤ C) (hε₀ : 0 < ε₀) (hε1 : ε₀ ≤ 1) (a b c d : Fin 2)
    {M₁ M₂ : Rn 2 → Matrix (Fin 2) (Fin 2) ℝ} {x : Rn 2}
    (hx : x 0 ∈ Set.Icc (x₀ 0 - r) (x₀ 0 + r) ∧ x 1 ∈ Set.Icc (x₀ 1 - r) (x₀ 1 + r))
    (hC : ∀ p q s : Fin 2, |christoffel M₂ x p q s| ≤ C)
    (hdiff : ∀ p q s : Fin 2, |christoffel M₁ x p q s - christoffel M₂ x p q s| < ε₀) :
    |boxIbpIntegrand x₀ r a b c d M₁ x - boxIbpIntegrand x₀ r a b c d M₂ x| ≤
      20 * (1 + r ^ 4 + 2 * r ^ 3) * C * ε₀ := by
  let W : ℝ := 1 + r ^ 4 + 2 * r ^ 3
  have hW : 0 < W := by positivity
  let φ0 : ℝ → ℝ := fun t => r ^ 2 - (t - x₀ 0) ^ 2
  let φ1 : ℝ → ℝ := fun s => r ^ 2 - (s - x₀ 1) ^ 2
  have hφ0_le : |φ0 (x 0)| ≤ r ^ 2 := by
    have h0 : 0 ≤ φ0 (x 0) := by dsimp [φ0]; nlinarith [hx.1.1, hx.1.2]
    rw [abs_of_nonneg h0]; dsimp [φ0]; nlinarith [sq_nonneg (x 0 - x₀ 0)]
  have hφ1_le : |φ1 (x 1)| ≤ r ^ 2 := by
    have h1 : 0 ≤ φ1 (x 1) := by dsimp [φ1]; nlinarith [hx.2.1, hx.2.2]
    rw [abs_of_nonneg h1]; dsimp [φ1]; nlinarith [sq_nonneg (x 1 - x₀ 1)]
  have hΦ_le : |boxTestΦ x₀ r x| ≤ W := by
    have : |boxTestΦ x₀ r x| = |φ0 (x 0)| * |φ1 (x 1)| := abs_mul _ _
    rw [this]
    have hmul : |φ0 (x 0)| * |φ1 (x 1)| ≤ r ^ 2 * r ^ 2 :=
      mul_le_mul hφ0_le hφ1_le (abs_nonneg _) (by positivity)
    have hr4 : r ^ 2 * r ^ 2 = r ^ 4 := by ring
    have hr3 : 0 ≤ r ^ 3 := by positivity
    dsimp [W]; linarith
  have hdΦ_le : ∀ dir : Fin 2,
      |if dir = 0 then (2 * (x 0 - x₀ 0)) * φ1 (x 1)
       else φ0 (x 0) * (2 * (x 1 - x₀ 1))| ≤ W := by
    intro dir
    rcases fin2_cases dir with rfl | rfl <;> simp
    · have hx0 : |x 0 - x₀ 0| ≤ r := abs_le.mpr ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
      have h1 : 2 * |x 0 - x₀ 0| * |φ1 (x 1)| ≤ 2 * r * r ^ 2 :=
        mul_le_mul (by linarith) hφ1_le (abs_nonneg _) (by positivity)
      have hr4 : 0 ≤ r ^ 4 := by positivity
      have hr3 : 2 * r * r ^ 2 = 2 * r ^ 3 := by ring
      dsimp [W]; linarith
    · have hx1 : |x 1 - x₀ 1| ≤ r := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
      have h1 : |φ0 (x 0)| * (2 * |x 1 - x₀ 1|) ≤ r ^ 2 * (2 * r) :=
        mul_le_mul hφ0_le (by linarith) (by positivity) (by positivity)
      have hr4 : 0 ≤ r ^ 4 := by positivity
      have hr3 : r ^ 2 * (2 * r) = 2 * r ^ 3 := by ring
      dsimp [W]; linarith
  have hprod_diff : ∀ p q s p' q' s' : Fin 2,
      |christoffel M₁ x p q s * christoffel M₁ x p' q' s' -
       christoffel M₂ x p q s * christoffel M₂ x p' q' s'| ≤ 3 * C * ε₀ := by
    intro p q s p' q' s'
    have h1 := hdiff p q s
    have h2 := hdiff p' q' s'
    have hc1 := hC p q s
    have hc2 := hC p' q' s'
    have hH1 : |christoffel M₁ x p q s| ≤ 2 * C := by
      have := abs_sub_abs_le_abs_sub (christoffel M₁ x p q s) (christoffel M₂ x p q s)
      linarith
    have hsp : christoffel M₁ x p q s * christoffel M₁ x p' q' s' -
        christoffel M₂ x p q s * christoffel M₂ x p' q' s' =
        christoffel M₁ x p q s * (christoffel M₁ x p' q' s' - christoffel M₂ x p' q' s') +
        (christoffel M₁ x p q s - christoffel M₂ x p q s) * christoffel M₂ x p' q' s' := by ring
    rw [hsp]
    have t := abs_add_le
      (christoffel M₁ x p q s * (christoffel M₁ x p' q' s' - christoffel M₂ x p' q' s'))
      ((christoffel M₁ x p q s - christoffel M₂ x p q s) * christoffel M₂ x p' q' s')
    rw [abs_mul, abs_mul] at t
    have p1 : |christoffel M₁ x p q s| *
        |christoffel M₁ x p' q' s' - christoffel M₂ x p' q' s'| ≤ (2 * C) * ε₀ :=
      mul_le_mul hH1 h2.le (abs_nonneg _) (by positivity)
    have p2 : |christoffel M₁ x p q s - christoffel M₂ x p q s| *
        |christoffel M₂ x p' q' s'| ≤ ε₀ * C :=
      mul_le_mul h1.le hc2 (abs_nonneg _) hε₀.le
    linarith
  dsimp only [boxIbpIntegrand]
  set wa := if a = 0 then (2 * (x 0 - x₀ 0)) * φ1 (x 1) else φ0 (x 0) * (2 * (x 1 - x₀ 1))
  set wb := if b = 0 then (2 * (x 0 - x₀ 0)) * φ1 (x 1) else φ0 (x 0) * (2 * (x 1 - x₀ 1))
  have hwa : |wa| ≤ W := hdΦ_le a
  have hwb : |wb| ≤ W := hdΦ_le b
  have hsp :
      (wa * christoffel M₁ x b c d - wb * christoffel M₁ x a c d +
       boxTestΦ x₀ r x *
         ((∑ e : Fin 2, christoffel M₁ x a e d * christoffel M₁ x b c e) -
          (∑ e : Fin 2, christoffel M₁ x b e d * christoffel M₁ x a c e))) -
      (wa * christoffel M₂ x b c d - wb * christoffel M₂ x a c d +
       boxTestΦ x₀ r x *
         ((∑ e : Fin 2, christoffel M₂ x a e d * christoffel M₂ x b c e) -
          (∑ e : Fin 2, christoffel M₂ x b e d * christoffel M₂ x a c e))) =
      wa * (christoffel M₁ x b c d - christoffel M₂ x b c d) -
      wb * (christoffel M₁ x a c d - christoffel M₂ x a c d) +
      boxTestΦ x₀ r x *
        ((christoffel M₁ x a 0 d * christoffel M₁ x b c 0 -
          christoffel M₂ x a 0 d * christoffel M₂ x b c 0) +
         (christoffel M₁ x a 1 d * christoffel M₁ x b c 1 -
          christoffel M₂ x a 1 d * christoffel M₂ x b c 1) -
         (christoffel M₁ x b 0 d * christoffel M₁ x a c 0 -
          christoffel M₂ x b 0 d * christoffel M₂ x a c 0) -
         (christoffel M₁ x b 1 d * christoffel M₁ x a c 1 -
          christoffel M₂ x b 1 d * christoffel M₂ x a c 1)) := by
    simp only [Fin.sum_univ_two]; ring
  rw [hsp]
  let qExpr :=
    (christoffel M₁ x a 0 d * christoffel M₁ x b c 0 -
     christoffel M₂ x a 0 d * christoffel M₂ x b c 0) +
    (christoffel M₁ x a 1 d * christoffel M₁ x b c 1 -
     christoffel M₂ x a 1 d * christoffel M₂ x b c 1) -
    (christoffel M₁ x b 0 d * christoffel M₁ x a c 0 -
     christoffel M₂ x b 0 d * christoffel M₂ x a c 0) -
    (christoffel M₁ x b 1 d * christoffel M₁ x a c 1 -
     christoffel M₂ x b 1 d * christoffel M₂ x a c 1)
  have t1 := abs_add_le (wa * (christoffel M₁ x b c d - christoffel M₂ x b c d) -
      wb * (christoffel M₁ x a c d - christoffel M₂ x a c d)) (boxTestΦ x₀ r x * qExpr)
  have t2 := abs_sub_le (wa * (christoffel M₁ x b c d - christoffel M₂ x b c d)) 0
      (wb * (christoffel M₁ x a c d - christoffel M₂ x a c d))
  simp only [sub_zero, zero_sub, abs_neg] at t2
  rw [abs_mul, abs_mul] at t2
  rw [abs_mul] at t1
  have hquad : |qExpr| ≤ 12 * C * ε₀ := by
    have p1 := hprod_diff a 0 d b c 0
    have p2 := hprod_diff a 1 d b c 1
    have p3 := hprod_diff b 0 d a c 0
    have p4 := hprod_diff b 1 d a c 1
    have q1 := abs_sub_le ((christoffel M₁ x a 0 d * christoffel M₁ x b c 0 -
        christoffel M₂ x a 0 d * christoffel M₂ x b c 0) +
       (christoffel M₁ x a 1 d * christoffel M₁ x b c 1 -
        christoffel M₂ x a 1 d * christoffel M₂ x b c 1) -
       (christoffel M₁ x b 0 d * christoffel M₁ x a c 0 -
        christoffel M₂ x b 0 d * christoffel M₂ x a c 0)) 0
      (christoffel M₁ x b 1 d * christoffel M₁ x a c 1 -
        christoffel M₂ x b 1 d * christoffel M₂ x a c 1)
    have q2 := abs_sub_le ((christoffel M₁ x a 0 d * christoffel M₁ x b c 0 -
        christoffel M₂ x a 0 d * christoffel M₂ x b c 0) +
       (christoffel M₁ x a 1 d * christoffel M₁ x b c 1 -
        christoffel M₂ x a 1 d * christoffel M₂ x b c 1)) 0
      (christoffel M₁ x b 0 d * christoffel M₁ x a c 0 -
        christoffel M₂ x b 0 d * christoffel M₂ x a c 0)
    have q3 := abs_add_le
      (christoffel M₁ x a 0 d * christoffel M₁ x b c 0 -
        christoffel M₂ x a 0 d * christoffel M₂ x b c 0)
      (christoffel M₁ x a 1 d * christoffel M₁ x b c 1 -
        christoffel M₂ x a 1 d * christoffel M₂ x b c 1)
    simp only [sub_zero, zero_sub, abs_neg] at q1 q2
    dsimp only [qExpr]
    linarith
  have hWeC : W * ε₀ ≤ W * C * ε₀ := by
    rw [show W * C * ε₀ = (W * ε₀) * C by ring]
    exact le_mul_of_one_le_right (by positivity) hC1
  have hterm1 : |wa| * |christoffel M₁ x b c d - christoffel M₂ x b c d| ≤ W * C * ε₀ :=
    (mul_le_mul hwa (hdiff b c d).le (abs_nonneg _) hW.le).trans hWeC
  have hterm2 : |wb| * |christoffel M₁ x a c d - christoffel M₂ x a c d| ≤ W * C * ε₀ :=
    (mul_le_mul hwb (hdiff a c d).le (abs_nonneg _) hW.le).trans hWeC
  have hterm3 : |boxTestΦ x₀ r x| * |qExpr| ≤ W * (12 * C * ε₀) :=
    mul_le_mul hΦ_le hquad (abs_nonneg _) (by positivity)
  have hW_nn : 0 ≤ W * C * ε₀ := by positivity
  linarith

/-- Exact integral of the quadratic bump `boxTestΦ x₀ r` over `[x₀ 0 ± r] × [x₀ 1 ± r]`. -/
lemma boxTestΦ_integral (x₀ : Rn 2) {r : ℝ} (hr : 0 < r) :
    ∫ x in {x : Rn 2 | x 0 ∈ Set.Icc (x₀ 0 - r) (x₀ 0 + r) ∧
        x 1 ∈ Set.Icc (x₀ 1 - r) (x₀ 1 + r)}, boxTestΦ x₀ r x = (4 / 3 * r ^ 3) ^ 2 := by
  have hΦ_cont : Continuous (boxTestΦ x₀ r) :=
    (continuous_const.sub ((continuous_apply 0 |>.sub continuous_const).pow 2)).mul
      (continuous_const.sub ((continuous_apply 1 |>.sub continuous_const).pow 2))
  rw [setIntegral_box_eq_iterated (by linarith) (by linarith) hΦ_cont.continuousOn]
  have h1d : ∀ c₀ : ℝ, ∫ t in (c₀ - r)..(c₀ + r), (r ^ 2 - (t - c₀) ^ 2) = 4 / 3 * r ^ 3 := by
    intro c₀
    have hd : ∀ t ∈ Set.uIcc (c₀ - r) (c₀ + r),
        HasDerivAt (fun s => r ^ 2 * (s - c₀) - (s - c₀) ^ 3 / 3) (r ^ 2 - (t - c₀) ^ 2) t := by
      intro t _
      have h1 : HasDerivAt (fun s => r ^ 2 * (s - c₀)) (r ^ 2 * 1) t :=
        ((hasDerivAt_id' t).sub_const c₀).const_mul (r ^ 2)
      have h2 : HasDerivAt (fun s => (s - c₀) ^ 3 / 3)
          (((3 : ℕ) * (t - c₀) ^ (3 - 1) * 1) / 3) t :=
        (((hasDerivAt_id' t).sub_const c₀).pow 3).div_const 3
      have h12 : HasDerivAt (fun s => r ^ 2 * (s - c₀) - (s - c₀) ^ 3 / 3)
          (r ^ 2 * 1 - ((3 : ℕ) * (t - c₀) ^ (3 - 1) * 1) / 3) t := h1.sub h2
      convert h12 using 1
      norm_num
    have hcont : Continuous (fun t => r ^ 2 - (t - c₀) ^ 2) :=
      continuous_const.sub ((continuous_id.sub continuous_const).pow 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    ring
  have hpull : ∀ t : ℝ, ∫ s in (x₀ 1 - r)..(x₀ 1 + r), boxTestΦ x₀ r ![t, s] =
      (r ^ 2 - (t - x₀ 0) ^ 2) * ∫ s in (x₀ 1 - r)..(x₀ 1 + r), (r ^ 2 - (s - x₀ 1) ^ 2) :=
    fun t => by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => by
        simp only [boxTestΦ, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [hpull]
  rw [h1d (x₀ 1), intervalIntegral.integral_mul_const, h1d (x₀ 0), sq]

/-- On a closed square `K ⊆ U`, if smooth non-degenerate 2D metrics `H j` converge to a `C^1`
non-degenerate metric `G` in `C^1` on compact subsets of `U`, then `∫_K Φ * riemannUp (H j)`
converges to `∫_K boxIbpIntegrand G`. -/
lemma box_riemannUp_integral_tendsto {U : Set (Rn 2)} (hU : IsOpen U)
    {H : ℕ → Rn 2 → Matrix (Fin 2) (Fin 2) ℝ} {G : Rn 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH_sm : ∀ j a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => H j x a b) U)
    (hH_det : ∀ j, ∀ x ∈ U, (H j x).det ≠ 0)
    (hG_c1 : ∀ a b, ContDiffOn ℝ 1 (fun x => G x a b) U)
    (hG_det : ∀ x ∈ U, (G x).det ≠ 0)
    (hC1 : ∀ K : Set (Rn 2), IsCompact K → K ⊆ U → ∀ a b : Fin 2,
      (∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ x ∈ K, |H j x a b - G x a b| < ε) ∧
      (∀ c : Fin 2, ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ x ∈ K,
        |pderivR (fun y => H j y a b) x c - pderivR (fun y => G y a b) x c| < ε))
    {x₀ : Rn 2} {r : ℝ} (hr : 0 < r)
    (hK_sub : {x : Rn 2 | x 0 ∈ Set.Icc (x₀ 0 - r) (x₀ 0 + r) ∧
      x 1 ∈ Set.Icc (x₀ 1 - r) (x₀ 1 + r)} ⊆ U)
    (a b c d : Fin 2) :
    Filter.Tendsto
      (fun j => ∫ x in {x : Rn 2 | x 0 ∈ Set.Icc (x₀ 0 - r) (x₀ 0 + r) ∧
        x 1 ∈ Set.Icc (x₀ 1 - r) (x₀ 1 + r)}, boxTestΦ x₀ r x * riemannUp (H j) x a b c d)
      Filter.atTop
      (nhds (∫ x in {x : Rn 2 | x 0 ∈ Set.Icc (x₀ 0 - r) (x₀ 0 + r) ∧
        x 1 ∈ Set.Icc (x₀ 1 - r) (x₀ 1 + r)}, boxIbpIntegrand x₀ r a b c d G x)) := by
  let K : Set (Rn 2) :=
    {x : Rn 2 | x 0 ∈ Set.Icc (x₀ 0 - r) (x₀ 0 + r) ∧ x 1 ∈ Set.Icc (x₀ 1 - r) (x₀ 1 + r)}
  have hchr_sm : ∀ (M : Rn 2 → Matrix (Fin 2) (Fin 2) ℝ),
      (∀ p q, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => M x p q) U) →
      (∀ x ∈ U, (M x).det ≠ 0) →
      ∀ p q s, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel M x p q s) U := by
    intro M hM hMdet p q s
    have hd_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (M y).det) U := by
      have heq : (fun y => (M y).det) =
          fun y => M y 0 0 * M y 1 1 - M y 0 1 * M y 1 0 :=
        funext fun y => Matrix.det_fin_two _
      rw [heq]
      exact ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))
    have hinv_sm : ∀ u v : Fin 2, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (M y)⁻¹ u v) U := by
      intro u v
      have hcongr : Set.EqOn (fun y => (M y)⁻¹ u v)
          (fun y => !![M y 1 1 / (M y).det, -M y 0 1 / (M y).det;
                       -M y 1 0 / (M y).det, M y 0 0 / (M y).det] u v) U :=
        fun y hy => by dsimp only; rw [inv_fin_two_eq (hMdet y hy)]
      refine ContDiffOn.congr ?_ hcongr
      rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl <;> simp
      · exact (hM 1 1).div hd_sm hMdet
      · exact (hM 0 1).neg.div hd_sm hMdet
      · exact (hM 1 0).neg.div hd_sm hMdet
      · exact (hM 0 0).div hd_sm hMdet
    unfold christoffel
    exact contDiffOn_const.mul (ContDiffOn.sum fun e _ =>
      (hinv_sm s e).mul
        (((pderivR_contDiffOn (hM q e) hU p).add
          (pderivR_contDiffOn (hM p e) hU q)).sub
          (pderivR_contDiffOn (hM p q) hU e)))
  have hG_chr_cont : ∀ p q s, ContinuousOn (fun x => christoffel G x p q s) U := by
    intro p q s
    have hd_cont : ContinuousOn (fun y => (G y).det) U := by
      have heq : (fun y => (G y).det) =
          fun y => G y 0 0 * G y 1 1 - G y 0 1 * G y 1 0 :=
        funext fun y => Matrix.det_fin_two _
      rw [heq]
      exact ((hG_c1 0 0).continuousOn.mul (hG_c1 1 1).continuousOn).sub
        ((hG_c1 0 1).continuousOn.mul (hG_c1 1 0).continuousOn)
    have hinv_cont : ∀ u v : Fin 2, ContinuousOn (fun y => (G y)⁻¹ u v) U := by
      intro u v
      have hcongr : Set.EqOn (fun y => (G y)⁻¹ u v)
          (fun y => !![G y 1 1 / (G y).det, -G y 0 1 / (G y).det;
                       -G y 1 0 / (G y).det, G y 0 0 / (G y).det] u v) U :=
        fun y hy => by dsimp only; rw [inv_fin_two_eq (hG_det y hy)]
      refine ContinuousOn.congr ?_ hcongr
      rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl <;> simp
      · exact (hG_c1 1 1).continuousOn.div hd_cont hG_det
      · exact (hG_c1 0 1).continuousOn.neg.div hd_cont hG_det
      · exact (hG_c1 1 0).continuousOn.neg.div hd_cont hG_det
      · exact (hG_c1 0 0).continuousOn.div hd_cont hG_det
    unfold christoffel
    exact continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun e _ =>
      (hinv_cont s e).mul
        (((pderivR_continuousOn_of_c1 (hG_c1 q e) hU p).add
          (pderivR_continuousOn_of_c1 (hG_c1 p e) hU q)).sub
          (pderivR_continuousOn_of_c1 (hG_c1 p q) hU e)))
  have hH_chr_sm := fun j => hchr_sm (H j) (hH_sm j) (hH_det j)
  have hK_comp : IsCompact K := by
    have heq : K = Set.pi Set.univ (fun i : Fin 2 => Set.Icc (x₀ i - r) (x₀ i + r)) := by
      ext x
      simp only [K, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ,
        forall_true_left, Fin.forall_fin_two]
    rw [heq]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hK_ne : K.Nonempty := ⟨x₀, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hK_meas : MeasurableSet K :=
    (measurableSet_Icc.preimage (measurable_pi_apply 0)).inter
      (measurableSet_Icc.preimage (measurable_pi_apply 1))
  have hchr_unif : ∀ p q s : Fin 2, ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ x ∈ K,
      |christoffel (H j) x p q s - christoffel G x p q s| < ε := fun p q s ε hε =>
    christoffel_unif_of_C1 hU hH_det hG_c1 hG_det hC1 hK_comp hK_sub hK_ne p q s ε hε
  have hM_chrG : ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K, ∀ p q s : Fin 2, |christoffel G x p q s| ≤ C := by
    have h1 : ∀ p q s : Fin 2, ∃ B : ℝ, ∀ x ∈ K, |christoffel G x p q s| ≤ B := fun p q s => by
      obtain ⟨xm, _, hxm⟩ := hK_comp.exists_isMaxOn hK_ne
        (((hG_chr_cont p q s).mono hK_sub).abs)
      exact ⟨|christoffel G xm p q s|, fun x hx => hxm hx⟩
    choose B hB using h1
    let C := 1 + ∑ p : Fin 2, ∑ q : Fin 2, ∑ s : Fin 2, |B p q s|
    refine ⟨C, ?_, fun x hx p q s => ?_⟩
    · have : 0 ≤ ∑ p : Fin 2, ∑ q : Fin 2, ∑ s : Fin 2, |B p q s| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    · have hle1 : |christoffel G x p q s| ≤ |B p q s| := (hB p q s x hx).trans (le_abs_self _)
      have hle2 : |B p q s| ≤ ∑ p' : Fin 2, ∑ q' : Fin 2, ∑ s' : Fin 2, |B p' q' s'| := by
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun p' => ∑ q' : Fin 2, ∑ s' : Fin 2, |B p' q' s'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ p))
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun q' => ∑ s' : Fin 2, |B p q' s'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ q))
        exact Finset.single_le_sum (f := fun s' => |B p q s'|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ s)
      linarith
  rcases hM_chrG with ⟨C, hC1_le, hC⟩
  let W : ℝ := 1 + r ^ 4 + 2 * r ^ 3
  have hW : 0 < W := by positivity
  let volK : ℝ := (2 * r) ^ 2
  have hvolK : 0 < volK := by positivity
  have hcont_G :=
    boxIbpIntegrand_continuousOn (x₀ := x₀) (r := r) hK_sub a b c d G hG_chr_cont
  rw [Metric.tendsto_atTop]
  intro η hη
  let ε₀ : ℝ := min 1 (η / (40 * W * C * volK))
  have hε₀ : 0 < ε₀ := by positivity
  choose Np hNp using fun p q s => hchr_unif p q s ε₀ hε₀
  let N := Finset.univ.sup fun p : Fin 2 => Finset.univ.sup fun q : Fin 2 =>
    Finset.univ.sup fun s : Fin 2 => Np p q s
  refine ⟨N, fun j hj => ?_⟩
  rw [Real.dist_eq, ibp_riemannUp_box hU hr hK_sub (H j) (hH_chr_sm j) a b c d]
  have hN : ∀ x ∈ K, ∀ p q s : Fin 2, |christoffel (H j) x p q s - christoffel G x p q s| < ε₀ :=
    fun x hx p q s => by
      have hle : Np p q s ≤ N :=
        le_trans (Finset.le_sup (f := fun s' => Np p q s') (Finset.mem_univ s))
          (le_trans (Finset.le_sup
              (f := fun q' => Finset.univ.sup fun s' => Np p q' s') (Finset.mem_univ q))
            (Finset.le_sup
              (f := fun p' => Finset.univ.sup fun q' => Finset.univ.sup fun s' => Np p' q' s')
              (Finset.mem_univ p)))
      exact hNp p q s j (hle.trans hj) x hx
  have hpt_bound : ∀ x ∈ K,
      |boxIbpIntegrand x₀ r a b c d (H j) x - boxIbpIntegrand x₀ r a b c d G x| ≤
        20 * W * C * ε₀ :=
    fun x hx => boxIbpIntegrand_diff_bound hr hC1_le hε₀ (min_le_left _ _) a b c d hx
      (hC x hx) (hN x hx)
  have hcont_Hj :=
    boxIbpIntegrand_continuousOn (x₀ := x₀) (r := r) hK_sub a b c d (H j)
      (fun p q s => (hH_chr_sm j p q s).continuousOn)
  have hint_diff : IntegrableOn
      (fun x => boxIbpIntegrand x₀ r a b c d (H j) x - boxIbpIntegrand x₀ r a b c d G x)
      K volume :=
    (hcont_Hj.sub hcont_G).integrableOn_compact hK_comp
  rw [← MeasureTheory.integral_sub (hcont_Hj.integrableOn_compact hK_comp)
    (hcont_G.integrableOn_compact hK_comp)]
  have h1 : |∫ x in K, (boxIbpIntegrand x₀ r a b c d (H j) x -
      boxIbpIntegrand x₀ r a b c d G x)| ≤
      ∫ x in K, |boxIbpIntegrand x₀ r a b c d (H j) x - boxIbpIntegrand x₀ r a b c d G x| :=
    MeasureTheory.abs_integral_le_integral_abs
  have h2 : ∫ x in K, |boxIbpIntegrand x₀ r a b c d (H j) x - boxIbpIntegrand x₀ r a b c d G x| ≤
      ∫ _x in K, (20 * W * C * ε₀) :=
    MeasureTheory.setIntegral_mono_on hint_diff.abs
      (continuousOn_const.integrableOn_compact hK_comp) hK_meas hpt_bound
  have h3 : ∫ _x in K, (20 * W * C * ε₀) = 20 * W * C * ε₀ * volK := by
    dsimp only [K]
    rw [setIntegral_box_eq_iterated (by linarith) (by linarith) continuousOn_const]
    simp only [intervalIntegral.integral_const, smul_eq_mul, volK]; ring
  have h40 : 0 < 40 * W * C * volK := by positivity
  have hmul40 : ε₀ * (40 * W * C * volK) ≤ η := (le_div_iff₀ h40).mp (min_le_right _ _)
  linarith

/-- If `f` is locally `L^p` (`p ≥ 1`) on an open set `U ⊆ ℝ²` and integrates to `0` against
every quadratic bump `boxTestΦ x₀ r` supported in `U`, then `f = 0` a.e. on each compact `K ⊆ U`. -/
lemma ae_eq_zero_of_boxTestΦ_integral_eq_zero {U : Set (Rn 2)} (hU : IsOpen U)
    {f : Rn 2 → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf_lp : ∀ K : Set (Rn 2), IsCompact K → K ⊆ U →
      MemLp f (ENNReal.ofReal p) (volume.restrict K))
    (hint : ∀ (x₀ : Rn 2) (r : ℝ), 0 < r →
      {x : Rn 2 | x 0 ∈ Set.Icc (x₀ 0 - r) (x₀ 0 + r) ∧
        x 1 ∈ Set.Icc (x₀ 1 - r) (x₀ 1 + r)} ⊆ U →
      ∫ x in {x : Rn 2 | x 0 ∈ Set.Icc (x₀ 0 - r) (x₀ 0 + r) ∧
        x 1 ∈ Set.Icc (x₀ 1 - r) (x₀ 1 + r)}, boxTestΦ x₀ r x * f x = 0)
    {K : Set (Rn 2)} (hK : IsCompact K) (hKsub : K ⊆ U) :
    ∀ᵐ x ∂(volume.restrict K), f x = 0 := by
  have hball_ex : ∀ x ∈ K, ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall x ρ ⊆ U := fun x hx => by
    rcases Metric.isOpen_iff.mp hU x (hKsub hx) with ⟨δ, hδ, hsub⟩
    exact ⟨δ / 2, half_pos hδ, fun y hy => hsub (lt_of_le_of_lt hy (half_lt_self hδ))⟩
  choose ρ hρ_pos hρ_sub using fun x : K => hball_ex x.1 x.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => Metric.ball x.1 (ρ x))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hρ_pos ⟨x, hx⟩)⟩)
  let K1 : Set (Rn 2) := ⋃ x ∈ t, Metric.closedBall x.1 (ρ x)
  have hK1_comp : IsCompact K1 := t.isCompact_biUnion fun x _ => isCompact_closedBall x.1 (ρ x)
  have hK1_sub : K1 ⊆ U := Set.iUnion₂_subset fun x _ => hρ_sub x
  have hK_intK1 : K ⊆ interior K1 := by
    refine ht.trans ?_
    exact interior_maximal
      (Set.iUnion₂_mono fun x _ => Metric.ball_subset_closedBall)
      (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
  haveI : IsFiniteMeasure (volume.restrict K1) :=
    ⟨(Measure.restrict_apply_univ K1).trans_lt hK1_comp.measure_lt_top⟩
  have hf_intK1 : IntegrableOn f K1 volume :=
    memLp_one_iff_integrable.mp ((hf_lp K1 hK1_comp hK1_sub).mono_exponent
      (ENNReal.one_le_ofReal.mpr hp))
  let f1 : Rn 2 → ℝ := K1.indicator f
  have hf1_int : Integrable f1 volume := hf_intK1.integrable_indicator hK1_comp.measurableSet
  have hB_eq : ∀ (x₀ : Rn 2) (r : ℝ), 0 ≤ r →
      Metric.closedBall x₀ r =
        {x : Rn 2 | x 0 ∈ Set.Icc (x₀ 0 - r) (x₀ 0 + r) ∧
          x 1 ∈ Set.Icc (x₀ 1 - r) (x₀ 1 + r)} := by
    intro x₀ r hr
    ext x
    simp only [Metric.mem_closedBall, dist_pi_le_iff hr, Fin.forall_fin_two, Real.dist_eq,
      abs_le, Set.mem_setOf_eq, Set.mem_Icc]
    constructor <;> intro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> constructor <;> constructor <;> linarith
  have hleb := (Besicovitch.vitaliFamily (volume : Measure (Rn 2))).ae_tendsto_average_norm_sub
    hf1_int.locallyIntegrable
  rw [MeasureTheory.ae_restrict_iff' hK.measurableSet]
  filter_upwards [hleb] with x₀ hx₀ hx₀K
  have hx₀_int : x₀ ∈ interior K1 := hK_intK1 hx₀K
  rcases Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int with ⟨r₀, hr₀, hr₀_sub⟩
  have htend : Filter.Tendsto
      (fun r => (4 : ℝ) * ⨍ y in Metric.closedBall x₀ r, ‖f1 y - f1 x₀‖ ∂volume)
      (𝓝[>] 0) (nhds 0) := by
    simpa using (hx₀.comp (Besicovitch.tendsto_filterAt volume x₀)).const_mul (4 : ℝ)
  have hle_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (16 / 9 : ℝ) * |f x₀| ≤ (4 : ℝ) * ⨍ y in Metric.closedBall x₀ r, ‖f1 y - f1 x₀‖ ∂volume := by
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    have hpos : 0 < r := hr.1
    let B := Metric.closedBall x₀ r
    have hB_K1 : B ⊆ K1 := fun y hy => interior_subset (hr₀_sub (lt_of_le_of_lt hy hr.2))
    have hB_U : B ⊆ U := hB_K1.trans hK1_sub
    have hB_box : B = {x : Rn 2 | x 0 ∈ Set.Icc (x₀ 0 - r) (x₀ 0 + r) ∧
        x 1 ∈ Set.Icc (x₀ 1 - r) (x₀ 1 + r)} := hB_eq x₀ r hpos.le
    have hB_meas : MeasurableSet B := measurableSet_closedBall
    have hB_comp : IsCompact B := isCompact_closedBall x₀ r
    have hΦ_cont : Continuous (boxTestΦ x₀ r) :=
      (continuous_const.sub ((continuous_apply 0 |>.sub continuous_const).pow 2)).mul
        (continuous_const.sub ((continuous_apply 1 |>.sub continuous_const).pow 2))
    have hΦ_nn : ∀ y ∈ B, 0 ≤ boxTestΦ x₀ r y := fun y hy => by
      rw [hB_box] at hy
      exact mul_nonneg (by nlinarith [hy.1.1, hy.1.2]) (by nlinarith [hy.2.1, hy.2.2])
    have hΦ_le : ∀ y ∈ B, boxTestΦ x₀ r y ≤ r ^ 4 := fun y hy => by
      rw [hB_box] at hy
      have h0 : 0 ≤ r ^ 2 - (y 0 - x₀ 0) ^ 2 := by nlinarith [hy.1.1, hy.1.2]
      have h1 : 0 ≤ r ^ 2 - (y 1 - x₀ 1) ^ 2 := by nlinarith [hy.2.1, hy.2.2]
      have h0' : r ^ 2 - (y 0 - x₀ 0) ^ 2 ≤ r ^ 2 := by nlinarith
      have h1' : r ^ 2 - (y 1 - x₀ 1) ^ 2 ≤ r ^ 2 := by nlinarith
      calc boxTestΦ x₀ r y = (r ^ 2 - (y 0 - x₀ 0) ^ 2) * (r ^ 2 - (y 1 - x₀ 1) ^ 2) := rfl
        _ ≤ r ^ 2 * r ^ 2 := mul_le_mul h0' h1' h1 (by positivity)
        _ = r ^ 4 := by ring
    have hΦ_int : ∫ y in B, boxTestΦ x₀ r y = (4 / 3 * r ^ 3) ^ 2 := by
      rw [hB_box]; exact boxTestΦ_integral x₀ hpos
    have hf_zero_int : ∫ y in B, boxTestΦ x₀ r y * f1 y = 0 := by
      have hcongr : ∫ y in B, boxTestΦ x₀ r y * f1 y = ∫ y in B, boxTestΦ x₀ r y * f y :=
        MeasureTheory.setIntegral_congr_fun hB_meas fun y hy => by
          simp only [f1, Set.indicator_of_mem (hB_K1 hy)]
      rw [hcongr, hB_box]
      exact hint x₀ r hpos (hB_box ▸ hB_U)
    have hf1_B : IntegrableOn f1 B volume := hf1_int.integrableOn
    have hΦf1_int : IntegrableOn (fun y => boxTestΦ x₀ r y * f1 y) B volume := by
      refine Integrable.mono' (hf1_B.norm.const_mul (r ^ 4))
        (hΦ_cont.aestronglyMeasurable.mul hf1_B.aestronglyMeasurable) ?_
      rw [MeasureTheory.ae_restrict_iff' hB_meas]
      exact Filter.Eventually.of_forall fun y hy => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΦ_nn y hy), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hΦ_le y hy) (abs_nonneg _)
    have hΦc_int : IntegrableOn (fun y => boxTestΦ x₀ r y * f1 x₀) B volume :=
      (hΦ_cont.continuousOn.mul continuousOn_const).integrableOn_compact hB_comp
    have hdiff_eq : -(f1 x₀ * ∫ y in B, boxTestΦ x₀ r y) =
        ∫ y in B, boxTestΦ x₀ r y * (f1 y - f1 x₀) := by
      have hsp : (fun y => boxTestΦ x₀ r y * (f1 y - f1 x₀)) =
          fun y => boxTestΦ x₀ r y * f1 y - boxTestΦ x₀ r y * f1 x₀ := funext fun y => mul_sub _ _ _
      rw [hsp, MeasureTheory.integral_sub hΦf1_int hΦc_int, hf_zero_int, zero_sub,
        MeasureTheory.integral_mul_const]
      ring
    have hbound : |f1 x₀| * (4 / 3 * r ^ 3) ^ 2 ≤ r ^ 4 * ∫ y in B, ‖f1 y - f1 x₀‖ := by
      have hΦ_int_nn : 0 ≤ ∫ y in B, boxTestΦ x₀ r y := by rw [hΦ_int]; positivity
      rw [← hΦ_int, ← abs_of_nonneg hΦ_int_nn, ← abs_mul, ← abs_neg, hdiff_eq]
      calc |∫ y in B, boxTestΦ x₀ r y * (f1 y - f1 x₀)|
          ≤ ∫ y in B, |boxTestΦ x₀ r y * (f1 y - f1 x₀)| :=
            MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ y in B, r ^ 4 * ‖f1 y - f1 x₀‖ := by
            refine MeasureTheory.setIntegral_mono_on (hΦf1_int.sub hΦc_int |>.congr_fun
              (fun y _ => (mul_sub _ _ _).symm) hB_meas).abs
              ((hf1_B.sub (integrableOn_const hB_comp.measure_lt_top.ne)).norm.const_mul (r ^ 4))
              hB_meas fun y hy => ?_
            rw [abs_mul, abs_of_nonneg (hΦ_nn y hy), Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hΦ_le y hy) (abs_nonneg _)
        _ = r ^ 4 * ∫ y in B, ‖f1 y - f1 x₀‖ := MeasureTheory.integral_const_mul _ _
    have hvol : volume.real B = (2 * r) ^ 2 := by
      have h1 : ∫ _y in B, (1 : ℝ) = (2 * r) ^ 2 := by
        rw [hB_box, setIntegral_box_eq_iterated (by linarith) (by linarith) continuousOn_const]
        simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
      simpa [MeasureTheory.setIntegral_const, smul_eq_mul] using h1
    have havg : ∫ y in B, ‖f1 y - f1 x₀‖ = (2 * r) ^ 2 * ⨍ y in B, ‖f1 y - f1 x₀‖ ∂volume := by
      rw [MeasureTheory.setAverage_eq, hvol, smul_eq_mul]
      field_simp [hpos.ne']
    have hf1_eq : f1 x₀ = f x₀ := Set.indicator_of_mem (interior_subset hx₀_int) f
    have h16 : (16 / 9 : ℝ) * |f x₀| * r ^ 6 ≤
        (4 * ⨍ y in Metric.closedBall x₀ r, ‖f1 y - f1 x₀‖ ∂volume) * r ^ 6 := by
      calc (16 / 9 : ℝ) * |f x₀| * r ^ 6
          = |f1 x₀| * (4 / 3 * r ^ 3) ^ 2 := by rw [hf1_eq]; ring
        _ ≤ r ^ 4 * ∫ y in B, ‖f1 y - f1 x₀‖ := hbound
        _ = r ^ 4 * ((2 * r) ^ 2 * ⨍ y in B, ‖f1 y - f1 x₀‖ ∂volume) := by rw [havg]
        _ = (4 * ⨍ y in Metric.closedBall x₀ r, ‖f1 y - f1 x₀‖ ∂volume) * r ^ 6 := by
            dsimp only [B]; ring
    exact le_of_mul_le_mul_right h16 (by positivity)
  have hle0 : (16 / 9 : ℝ) * |f x₀| ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend hle_ev
  exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))

-- =========================================================================
-- Section 5: Pullback representation on `T2` and final contradiction
-- =========================================================================

/-- Smoothness and Jacobian invertibility of `e' ∘ f ∘ e.symm` on its open domain. -/
lemma diffeo_chart_contDiffOn {M : Type} [TopologicalSpace M] [ChartedSpace (Rn 2) M]
    [IsManifold (modelWithCornersSelf ℝ (Rn 2)) (⊤ : ℕ∞) M]
    (f : SmoothDiffeo 2 M T2)
    {e : OpenPartialHomeomorph M (Rn 2)} (he : e ∈ atlas (Rn 2) M)
    {e' : OpenPartialHomeomorph T2 (Rn 2)} (he' : e' ∈ atlas (Rn 2) T2) :
    IsOpen (e.target ∩ e.symm ⁻¹' (f.toEquiv ⁻¹' e'.source)) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (e' ∘ f.toEquiv ∘ e.symm)
      (e.target ∩ e.symm ⁻¹' (f.toEquiv ⁻¹' e'.source)) ∧
    ∀ x ∈ e.target ∩ e.symm ⁻¹' (f.toEquiv ⁻¹' e'.source),
      (jacMat (e' ∘ f.toEquiv ∘ e.symm) x).det ≠ 0 := by
  have hcont_f : Continuous f.toEquiv := f.smooth_toFun.continuous
  have hcont_fi : Continuous f.toEquiv.symm := f.smooth_invFun.continuous
  let s : Set M := e.source ∩ f.toEquiv ⁻¹' e'.source
  have hs_open : IsOpen s := e.open_source.inter (e'.open_source.preimage hcont_f)
  have himg_eq : e '' s = e.target ∩ e.symm ⁻¹' (f.toEquiv ⁻¹' e'.source) := by
    ext x
    constructor
    · rintro ⟨m, ⟨hm_e, hm_f⟩, rfl⟩
      refine ⟨e.map_source hm_e, ?_⟩
      change f.toEquiv (e.symm (e m)) ∈ e'.source
      rw [e.left_inv hm_e]; exact hm_f
    · rintro ⟨hx_t, hx_f⟩
      exact ⟨e.symm x, ⟨e.map_target hx_t, hx_f⟩, e.right_inv hx_t⟩
  have hopen_dom : IsOpen (e.target ∩ e.symm ⁻¹' (f.toEquiv ⁻¹' e'.source)) := by
    rw [← himg_eq]
    exact e.isOpen_image_of_subset_source hs_open Set.inter_subset_left
  have hcd_fwd : ContDiffOn ℝ (⊤ : ℕ∞) (e' ∘ f.toEquiv ∘ e.symm)
      (e.target ∩ e.symm ⁻¹' (f.toEquiv ⁻¹' e'.source)) := by
    have hiff := (contMDiffOn_iff_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas he) (IsManifold.subset_maximalAtlas he')
      (s := s) Set.inter_subset_left (fun _ hm => hm.2)).mp f.smooth_toFun.contMDiffOn
    have h2 := hiff.2
    simpa [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, himg_eq] using h2
  -- Similarly for the inverse `e ∘ f.symm ∘ e'.symm`.
  let s' : Set T2 := e'.source ∩ f.toEquiv.symm ⁻¹' e.source
  have hs'_open : IsOpen s' := e'.open_source.inter (e.open_source.preimage hcont_fi)
  have himg'_eq : e' '' s' = e'.target ∩ e'.symm ⁻¹' (f.toEquiv.symm ⁻¹' e.source) := by
    ext y
    constructor
    · rintro ⟨t, ⟨ht_e, ht_f⟩, rfl⟩
      refine ⟨e'.map_source ht_e, ?_⟩
      change f.toEquiv.symm (e'.symm (e' t)) ∈ e.source
      rw [e'.left_inv ht_e]; exact ht_f
    · rintro ⟨hy_t, hy_f⟩
      exact ⟨e'.symm y, ⟨e'.map_target hy_t, hy_f⟩, e'.right_inv hy_t⟩
  have hopen'_dom : IsOpen (e'.target ∩ e'.symm ⁻¹' (f.toEquiv.symm ⁻¹' e.source)) := by
    rw [← himg'_eq]
    exact e'.isOpen_image_of_subset_source hs'_open Set.inter_subset_left
  have hcd_bwd : ContDiffOn ℝ (⊤ : ℕ∞) (e ∘ f.toEquiv.symm ∘ e'.symm)
      (e'.target ∩ e'.symm ⁻¹' (f.toEquiv.symm ⁻¹' e.source)) := by
    have hiff := (contMDiffOn_iff_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas he') (IsManifold.subset_maximalAtlas he)
      (s := s') Set.inter_subset_left (fun _ hm => hm.2)).mp f.smooth_invFun.contMDiffOn
    have h2 := hiff.2
    simpa [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, himg'_eq] using h2
  refine ⟨hopen_dom, hcd_fwd, fun x hx => ?_⟩
  let ψ := e' ∘ f.toEquiv ∘ e.symm
  let φ := e ∘ f.toEquiv.symm ∘ e'.symm
  have hψ_at : DifferentiableAt ℝ ψ x :=
    (hcd_fwd.contDiffAt (hopen_dom.mem_nhds hx)).differentiableAt (by simp)
  have hy_mem : ψ x ∈ e'.target ∩ e'.symm ⁻¹' (f.toEquiv.symm ⁻¹' e.source) := by
    refine ⟨e'.map_source hx.2, ?_⟩
    change f.toEquiv.symm (e'.symm (e' (f.toEquiv (e.symm x)))) ∈ e.source
    rw [e'.left_inv hx.2, Equiv.symm_apply_apply]
    exact e.map_target hx.1
  have hφ_at : DifferentiableAt ℝ φ (ψ x) :=
    (hcd_bwd.contDiffAt (hopen'_dom.mem_nhds hy_mem)).differentiableAt (by simp)
  have hcomp_ev : (φ ∘ ψ) =ᶠ[𝓝 x] id := by
    filter_upwards [hopen_dom.mem_nhds hx] with z hz
    change e (f.toEquiv.symm (e'.symm (e' (f.toEquiv (e.symm z))))) = z
    rw [e'.left_inv hz.2, Equiv.symm_apply_apply, e.right_inv hz.1]
  have hfd_comp : (fderiv ℝ φ (ψ x)).comp (fderiv ℝ ψ x) = ContinuousLinearMap.id ℝ (Rn 2) := by
    have h1 := (hφ_at.hasFDerivAt.comp x hψ_at.hasFDerivAt).fderiv
    rw [hcomp_ev.fderiv_eq] at h1
    simpa using h1.symm
  have hdet_mul : (fderiv ℝ φ (ψ x)).det * (fderiv ℝ ψ x).det = 1 := by
    have := congrArg (fun L : Rn 2 →L[ℝ] Rn 2 => L.toLinearMap.det) hfd_comp
    simpa [LinearMap.det_comp] using this
  rw [← fderiv_det_eq_jacMat_det hψ_at]
  intro h0
  rw [h0, mul_zero] at hdet_mul
  norm_num at hdet_mul

/-- Chart-independent representation of `pullbackMetricVal f (gSeq k)` in any torus chart `e'`. -/
lemma pullbackMetricVal_gSeq_eq {M : Type} [TopologicalSpace M] [ChartedSpace (Rn 2) M]
    [IsManifold (modelWithCornersSelf ℝ (Rn 2)) (⊤ : ℕ∞) M]
    (f : SmoothDiffeo 2 M T2) (k : ℕ)
    {e : OpenPartialHomeomorph M (Rn 2)} (he : e ∈ atlas (Rn 2) M)
    {e' : OpenPartialHomeomorph T2 (Rn 2)} (he' : e' ∈ atlas (Rn 2) T2)
    {x : Rn 2} (hx : x ∈ e.target) (hfx : f.toEquiv (e.symm x) ∈ e'.source) :
    pullbackMetricVal f (gSeq k) e x =
      Real.exp (2 * uFn k (e' (f.toEquiv (e.symm x)))) •
        flatPullbackMat (e' ∘ f.toEquiv ∘ e.symm) x := by
  let y := f.toEquiv (e.symm x)
  let e₀ := chartAt (Rn 2) y
  have he₀ : e₀ ∈ atlas (Rn 2) T2 := chart_mem_atlas (Rn 2) y
  have hy₀ : y ∈ e₀.source := mem_chart_source (Rn 2) y
  obtain ⟨hopen0, hcd0, _⟩ := diffeo_chart_contDiffOn f he he₀
  obtain ⟨hopen', hcd', _⟩ := diffeo_chart_contDiffOn f he he'
  have hdiff0 : DifferentiableAt ℝ (e₀ ∘ f.toEquiv ∘ e.symm) x :=
    (hcd0.contDiffAt (hopen0.mem_nhds ⟨hx, hy₀⟩)).differentiableAt (by simp)
  have hdiff' : DifferentiableAt ℝ (e' ∘ f.toEquiv ∘ e.symm) x :=
    (hcd'.contDiffAt (hopen'.mem_nhds ⟨hx, hfx⟩)).differentiableAt (by simp)
  -- `e' ∘ e₀.symm` is locally a constant translation at `e₀ y`, so `fderiv` agrees!
  have htr_ev : (e' ∘ f.toEquiv ∘ e.symm) =ᶠ[𝓝 x] ((e' ∘ e₀.symm) ∘ (e₀ ∘ f.toEquiv ∘ e.symm)) := by
    filter_upwards [hopen0.mem_nhds ⟨hx, hy₀⟩] with z hz
    change e' (f.toEquiv (e.symm z)) = e' (e₀.symm (e₀ (f.toEquiv (e.symm z))))
    rw [e₀.left_inv hz.2]
  rcases he₀ with ⟨c₀, hc₀⟩
  rcases he' with ⟨c', hc'⟩
  have htr_diff : DifferentiableAt ℝ (e' ∘ e₀.symm) (e₀ y) := by
    have hmem : projT2 (e₀ y) ∈ (torusChart2 c').source := by
      have h1 : e₀.symm (e₀ y) = y := e₀.left_inv hy₀
      have h1' : projT2 (e₀ y) = y := by rw [← hc₀] at h1 ⊢; exact h1
      rw [h1', hc']
      exact hfx
    obtain ⟨kVec, hkVec⟩ := torusChart2_comp_projT2_eventuallyEq c' (e₀ y) hmem
    have hEq : (e' ∘ e₀.symm) =ᶠ[𝓝 (e₀ y)] (fun z => z + kVec) := by
      rw [← hc₀] at hkVec
      rw [← hc', ← hc₀]
      exact hkVec
    exact (differentiableAt_id.add (differentiableAt_const kVec)).congr_of_eventuallyEq hEq
  have htr_fd : fderiv ℝ (e' ∘ e₀.symm) (e₀ y) = ContinuousLinearMap.id ℝ (Rn 2) := by
    refine torus_transition_fderiv ⟨c₀, hc₀⟩ ⟨c', hc'⟩ ?_
    simpa [e₀.left_inv hy₀] using hfx
  have hfd_eq : fderiv ℝ (e' ∘ f.toEquiv ∘ e.symm) x = fderiv ℝ (e₀ ∘ f.toEquiv ∘ e.symm) x := by
    rw [htr_ev.fderiv_eq, (htr_diff.hasFDerivAt.comp x hdiff0.hasFDerivAt).fderiv, htr_fd]
    simp
  have hu_eq : uFn k (e₀ y) = uFn k (e' y) := by
    refine uFn_eq_of_projT2_eq k ?_
    have h1 : projT2 (e₀ y) = y := by
      have h0 := e₀.left_inv hy₀; rw [← hc₀] at h0 ⊢; exact h0
    have h2 : projT2 (e' y) = y := by
      have h0 := e'.left_inv hfx; rw [← hc'] at h0 ⊢; exact h0
    rw [h1, h2]
  ext a b
  simp only [pullbackMetricVal, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    flatPullbackMat_apply]
  change quadForm (gSeqMat k (e₀ y))
      (fderiv ℝ (e₀ ∘ f.toEquiv ∘ e.symm) x (Pi.single a 1))
      (fderiv ℝ (e₀ ∘ f.toEquiv ∘ e.symm) x (Pi.single b 1)) = _
  rw [← hfd_eq]
  have hja : ∀ α, fderiv ℝ (e' ∘ f.toEquiv ∘ e.symm) x (Pi.single a 1) α =
      jacMat (e' ∘ f.toEquiv ∘ e.symm) x α a := fun α => by
    simpa [Fin.sum_univ_two, Pi.single_apply] using
      fderiv_apply_eq_jacMat hdiff' (Pi.single a 1) α
  have hjb : ∀ α, fderiv ℝ (e' ∘ f.toEquiv ∘ e.symm) x (Pi.single b 1) α =
      jacMat (e' ∘ f.toEquiv ∘ e.symm) x α b := fun α => by
    simpa [Fin.sum_univ_two, Pi.single_apply] using
      fderiv_apply_eq_jacMat hdiff' (Pi.single b 1) α
  simp [quadForm, gSeqMat, hu_eq, Fin.sum_univ_two, hja, hjb]
  ring

/-- The flat torus metric `g0 = I₂` on `T2`. -/
noncomputable def gFlat : RiemannianMetric 2 T2 where
  val _ _ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  smooth _ _ _ _ := contDiffOn_const
  symm _ _ _ _ := by ext a b; simp [Matrix.one_apply, eq_comm]
  posDef _ _ _ _ v hv := by
    have hq : quadForm (1 : Matrix (Fin 2) (Fin 2) ℝ) v v = v 0 ^ 2 + v 1 ^ 2 := by
      simp [quadForm, Fin.sum_univ_two]; ring
    rw [hq]
    have hex : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
    rcases hex with h0 | h1 <;> positivity
  compat e₁ he₁ e₂ he₂ x hx u v := by
    rw [torus_transition_fderiv he₁ he₂ hx.2]
    simp

/-- `pullbackMetricVal f gFlat e x` equals `flatPullbackMat (e' ∘ f ∘ e.symm) x`
in any chart `e'`. -/
lemma pullbackMetricVal_gFlat_eq {M : Type} [TopologicalSpace M] [ChartedSpace (Rn 2) M]
    [IsManifold (modelWithCornersSelf ℝ (Rn 2)) (⊤ : ℕ∞) M]
    (f : SmoothDiffeo 2 M T2)
    {e : OpenPartialHomeomorph M (Rn 2)} (he : e ∈ atlas (Rn 2) M)
    {e' : OpenPartialHomeomorph T2 (Rn 2)} (he' : e' ∈ atlas (Rn 2) T2)
    {x : Rn 2} (hx : x ∈ e.target) (hfx : f.toEquiv (e.symm x) ∈ e'.source) :
    pullbackMetricVal f gFlat e x = flatPullbackMat (e' ∘ f.toEquiv ∘ e.symm) x := by
  let y := f.toEquiv (e.symm x)
  let e₀ := chartAt (Rn 2) y
  have he₀ : e₀ ∈ atlas (Rn 2) T2 := chart_mem_atlas (Rn 2) y
  have hy₀ : y ∈ e₀.source := mem_chart_source (Rn 2) y
  obtain ⟨hopen0, hcd0, _⟩ := diffeo_chart_contDiffOn f he he₀
  obtain ⟨hopen', hcd', _⟩ := diffeo_chart_contDiffOn f he he'
  have hdiff0 : DifferentiableAt ℝ (e₀ ∘ f.toEquiv ∘ e.symm) x :=
    (hcd0.contDiffAt (hopen0.mem_nhds ⟨hx, hy₀⟩)).differentiableAt (by simp)
  have hdiff' : DifferentiableAt ℝ (e' ∘ f.toEquiv ∘ e.symm) x :=
    (hcd'.contDiffAt (hopen'.mem_nhds ⟨hx, hfx⟩)).differentiableAt (by simp)
  have htr_ev : (e' ∘ f.toEquiv ∘ e.symm) =ᶠ[𝓝 x] ((e' ∘ e₀.symm) ∘ (e₀ ∘ f.toEquiv ∘ e.symm)) := by
    filter_upwards [hopen0.mem_nhds ⟨hx, hy₀⟩] with z hz
    change e' (f.toEquiv (e.symm z)) = e' (e₀.symm (e₀ (f.toEquiv (e.symm z))))
    rw [e₀.left_inv hz.2]
  rcases he₀ with ⟨c₀, hc₀⟩
  rcases he' with ⟨c', hc'⟩
  have htr_diff : DifferentiableAt ℝ (e' ∘ e₀.symm) (e₀ y) := by
    have hmem : projT2 (e₀ y) ∈ (torusChart2 c').source := by
      have h1 : e₀.symm (e₀ y) = y := e₀.left_inv hy₀
      have h1' : projT2 (e₀ y) = y := by rw [← hc₀] at h1 ⊢; exact h1
      rw [h1', hc']
      exact hfx
    obtain ⟨kVec, hkVec⟩ := torusChart2_comp_projT2_eventuallyEq c' (e₀ y) hmem
    have hEq : (e' ∘ e₀.symm) =ᶠ[𝓝 (e₀ y)] (fun z => z + kVec) := by
      rw [← hc₀] at hkVec
      rw [← hc', ← hc₀]
      exact hkVec
    exact (differentiableAt_id.add (differentiableAt_const kVec)).congr_of_eventuallyEq hEq
  have htr_fd : fderiv ℝ (e' ∘ e₀.symm) (e₀ y) = ContinuousLinearMap.id ℝ (Rn 2) := by
    refine torus_transition_fderiv ⟨c₀, hc₀⟩ ⟨c', hc'⟩ ?_
    simpa [e₀.left_inv hy₀] using hfx
  have hfd_eq : fderiv ℝ (e' ∘ f.toEquiv ∘ e.symm) x = fderiv ℝ (e₀ ∘ f.toEquiv ∘ e.symm) x := by
    rw [htr_ev.fderiv_eq, (htr_diff.hasFDerivAt.comp x hdiff0.hasFDerivAt).fderiv, htr_fd]
    simp
  ext a b
  simp only [pullbackMetricVal, Matrix.of_apply, flatPullbackMat_apply]
  change quadForm (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (fderiv ℝ (e₀ ∘ f.toEquiv ∘ e.symm) x (Pi.single a 1))
      (fderiv ℝ (e₀ ∘ f.toEquiv ∘ e.symm) x (Pi.single b 1)) = _
  rw [← hfd_eq]
  have hja : ∀ α, fderiv ℝ (e' ∘ f.toEquiv ∘ e.symm) x (Pi.single a 1) α =
      jacMat (e' ∘ f.toEquiv ∘ e.symm) x α a := fun α => by
    simpa [Fin.sum_univ_two, Pi.single_apply] using
      fderiv_apply_eq_jacMat hdiff' (Pi.single a 1) α
  have hjb : ∀ α, fderiv ℝ (e' ∘ f.toEquiv ∘ e.symm) x (Pi.single b 1) α =
      jacMat (e' ∘ f.toEquiv ∘ e.symm) x α b := fun α => by
    simpa [Fin.sum_univ_two, Pi.single_apply] using
      fderiv_apply_eq_jacMat hdiff' (Pi.single b 1) α
  simp [quadForm, Fin.sum_univ_two, hja, hjb]

/-- Positive lower bound on `∫_0^π |sin((k+1) t)|^p dt` independent of `k`. -/
lemma integral_abs_sin_mul_pos (p : ℝ) (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
      c ≤ ∫ t in (0 : ℝ)..Real.pi, |Real.sin (((k + 1 : ℕ) : ℝ) * t)| ^ p := by
  let m : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ)
  have hpos_one : 0 < ∫ t in (0 : ℝ)..Real.pi, |Real.sin t| ^ p := by
    have hcont : Continuous (fun t : ℝ => |Real.sin t| ^ p) :=
      (Real.continuous_sin.abs).rpow_const fun _ => Or.inr (by linarith)
    have hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ |Real.sin t| ^ p := fun t _ =>
      Real.rpow_nonneg (abs_nonneg _) _
    have hsub : ∀ t ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4),
        (1 / 2 : ℝ) ^ p ≤ |Real.sin t| ^ p := by
      intro t ht
      refine Real.rpow_le_rpow (by norm_num) ?_ (by linarith)
      have hs : (1 / 2 : ℝ) ≤ Real.sin t := by
        have h1 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
        have h2 : (1 / 2 : ℝ) ≤ Real.sqrt 2 / 2 := by
          have : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
          linarith
        rcases le_total t (Real.pi / 2) with hle | hge
        · have hm := Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos, ht.1]) hle ht.1
          linarith
        · have ht' : Real.pi - t ∈ Set.Icc (Real.pi / 4) (Real.pi / 2) :=
            ⟨by linarith [ht.2], by linarith⟩
          have hm := Real.sin_le_sin_of_le_of_le_pi_div_two
            (by linarith [Real.pi_pos, ht'.1]) ht'.2 ht'.1
          rw [Real.sin_pi_sub] at hm
          linarith
      exact hs.trans (le_abs_self _)
    have hmono1 : ∫ t in (Real.pi / 4)..(3 * Real.pi / 4), |Real.sin t| ^ p ≤
        ∫ t in (0 : ℝ)..Real.pi, |Real.sin t| ^ p := by
      have hA : ∫ t in (0 : ℝ)..Real.pi, |Real.sin t| ^ p =
          (∫ t in (0 : ℝ)..(Real.pi / 4), |Real.sin t| ^ p) +
          (∫ t in (Real.pi / 4)..(3 * Real.pi / 4), |Real.sin t| ^ p) +
          (∫ t in (3 * Real.pi / 4)..Real.pi, |Real.sin t| ^ p) := by
        rw [intervalIntegral.integral_add_adjacent_intervals
              (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
            intervalIntegral.integral_add_adjacent_intervals
              (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
      have hn1 : 0 ≤ ∫ t in (0 : ℝ)..(Real.pi / 4), |Real.sin t| ^ p :=
        intervalIntegral.integral_nonneg (by positivity)
          (fun t _ => Real.rpow_nonneg (abs_nonneg _) _)
      have hn3 : 0 ≤ ∫ t in (3 * Real.pi / 4)..Real.pi, |Real.sin t| ^ p :=
        intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
          (fun t _ => Real.rpow_nonneg (abs_nonneg _) _)
      linarith
    have hmono2 : (Real.pi / 2) * (1 / 2 : ℝ) ^ p ≤
        ∫ t in (Real.pi / 4)..(3 * Real.pi / 4), |Real.sin t| ^ p := by
      calc (Real.pi / 2) * (1 / 2 : ℝ) ^ p
          = ∫ _t in (Real.pi / 4)..(3 * Real.pi / 4), (1 / 2 : ℝ) ^ p := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ t in (Real.pi / 4)..(3 * Real.pi / 4), |Real.sin t| ^ p :=
              intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
                intervalIntegrable_const (hcont.intervalIntegrable _ _) hsub
    have hpos : 0 < (Real.pi / 2) * (1 / 2 : ℝ) ^ p :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _)
    linarith
  refine ⟨∫ t in (0 : ℝ)..Real.pi, |Real.sin t| ^ p, hpos_one, fun k => ?_⟩
  have hmk : 0 < m k := by dsimp [m]; positivity
  -- Substitute `s = m k * t` and use `π`-periodicity of `|sin s|^p`.
  have hsub_var : ∫ t in (0 : ℝ)..Real.pi, |Real.sin (m k * t)| ^ p =
      (m k)⁻¹ * ∫ s in (0 : ℝ)..(m k * Real.pi), |Real.sin s| ^ p := by
    have h := intervalIntegral.integral_comp_mul_left (fun s : ℝ => |Real.sin s| ^ p) hmk.ne'
      (a := (0 : ℝ)) (b := Real.pi)
    simpa [smul_eq_mul] using h
  have hper_int : ∀ n : ℕ,
      ∫ s in (0 : ℝ)..((n : ℝ) * Real.pi), |Real.sin s| ^ p =
        (n : ℝ) * ∫ s in (0 : ℝ)..Real.pi, |Real.sin s| ^ p := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcont : Continuous (fun s : ℝ => |Real.sin s| ^ p) :=
        (Real.continuous_sin.abs).rpow_const fun _ => Or.inr (by linarith)
      have hsplit : ((n + 1 : ℕ) : ℝ) * Real.pi = (n : ℝ) * Real.pi + Real.pi := by
        push_cast; ring
      rw [hsplit, ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _), ih]
      have hshift : ∫ s in ((n : ℝ) * Real.pi)..((n : ℝ) * Real.pi + Real.pi), |Real.sin s| ^ p =
          ∫ s in (0 : ℝ)..Real.pi, |Real.sin s| ^ p := by
        have hcomp := intervalIntegral.integral_comp_add_left (fun s : ℝ => |Real.sin s| ^ p)
          ((n : ℝ) * Real.pi) (a := (0 : ℝ)) (b := Real.pi)
        simp only [add_zero] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun s _ => ?_
        have hsin : |Real.sin ((n : ℝ) * Real.pi + s)| = |Real.sin s| := by
          rw [add_comm, Real.sin_add_nat_mul_pi]
          simp [abs_mul]
        rw [hsin]
      rw [hshift]
      push_cast; ring
  rw [hsub_var, hper_int (k + 1)]
  dsimp [m]
  rw [← mul_assoc, inv_mul_cancel₀ hmk.ne', one_mul]

/-- Gaussian curvature `K = -R_{0101} / det(G)` in a 2D coordinate chart. -/
noncomputable def gaussCurv (G : Rn 2 → Matrix (Fin 2) (Fin 2) ℝ) (x : Rn 2) : ℝ :=
  -riemannDown G x 0 1 0 1 / (G x).det

/-- Step 1 of the contradiction: the `C^1` limit `g` of pullbacks of `gSeq (sub j)` is flat. -/
lemma pullback_gSeq_flat_limit
    (M : Type) [TopologicalSpace M] [ChartedSpace (Rn 2) M]
    [IsManifold (modelWithCornersSelf ℝ (Rn 2)) (⊤ : ℕ∞) M]
    (g : LimitMetricC1 2 M) (sub : ℕ → ℕ) (f : ℕ → SmoothDiffeo 2 M T2)
    (hsub : StrictMono sub)
    (hC1 : MetricConvergesC1 2 M (fun j => pullbackMetricVal (f j) (gSeq (sub j))) g)
    (p : ℝ) (hp : 1 ≤ p)
    (R : OpenPartialHomeomorph M (Rn 2) → Rn 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hLp : CurvatureConvergesStrongLp 2 M (fun j => pullbackMetricVal (f j) (gSeq (sub j))) R p) :
    ∀ e ∈ atlas (Rn 2) M, ∀ K : Set (Rn 2), IsCompact K → K ⊆ e.target →
      ∀ a b c d : Fin 2, ∀ᵐ x ∂(volume.restrict K), R e x a b c d = 0 := by
  let H : ℕ → OpenPartialHomeomorph M (Rn 2) → Rn 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun j => pullbackMetricVal (f j) (gSeq (sub j))
  let H0 : ℕ → OpenPartialHomeomorph M (Rn 2) → Rn 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun j => pullbackMetricVal (f j) gFlat
  -- Smoothness, nonvanishing determinant, and flatness of `H0 j e` on `e.target`.
  have hH0_props : ∀ j (e : OpenPartialHomeomorph M (Rn 2)), e ∈ atlas (Rn 2) M →
      (∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => H0 j e x a b) e.target) ∧
      (∀ x ∈ e.target, (H0 j e x).det ≠ 0) ∧
      (∀ x ∈ e.target, ∀ a b c d, riemannUp (H0 j e) x a b c d = 0) := by
    intro j e he
    have hlocal : ∀ x ∈ e.target,
        ∃ (e' : OpenPartialHomeomorph T2 (Rn 2)) (V : Set (Rn 2)),
          e' ∈ atlas (Rn 2) T2 ∧ IsOpen V ∧ x ∈ V ∧ V ⊆ e.target ∧
          (∀ y ∈ V, (f j).toEquiv (e.symm y) ∈ e'.source) ∧
          (∀ y ∈ V, H0 j e y = flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm) y) ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (e' ∘ (f j).toEquiv ∘ e.symm) V ∧
          (∀ y ∈ V, (jacMat (e' ∘ (f j).toEquiv ∘ e.symm) y).det ≠ 0) := by
      intro x hx
      let e' := chartAt (Rn 2) ((f j).toEquiv (e.symm x))
      have he' : e' ∈ atlas (Rn 2) T2 := chart_mem_atlas (Rn 2) _
      obtain ⟨hopen, hcd, hdet⟩ := diffeo_chart_contDiffOn (f j) he he'
      let V := e.target ∩ e.symm ⁻¹' ((f j).toEquiv ⁻¹' e'.source)
      have hxV : x ∈ V := ⟨hx, mem_chart_source (Rn 2) ((f j).toEquiv (e.symm x))⟩
      exact ⟨e', V, he', hopen, hxV, Set.inter_subset_left, fun _ hy => hy.2,
        fun y hy => pullbackMetricVal_gFlat_eq (f j) he he' hy.1 hy.2, hcd, hdet⟩
    refine ⟨fun a b x hx => ?_, fun x hx => ?_, fun x hx a b c d => ?_⟩
    · rcases hlocal x hx with ⟨e', V, _, hV, hxV, _, _, hEq, hcd, _⟩
      have hψα : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (e' ∘ (f j).toEquiv ∘ e.symm) y α) V :=
        fun α => by
          simpa [Function.comp_def] using
            (ContinuousLinearMap.proj (R := ℝ) α).contDiff.comp_contDiffOn hcd
      have hflat_sm : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm) y a b) V := by
        have : (fun y => flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm) y a b) =
            fun y => ∑ α : Fin 2, jacMat (e' ∘ (f j).toEquiv ∘ e.symm) y α a *
              jacMat (e' ∘ (f j).toEquiv ∘ e.symm) y α b :=
          funext fun y => flatPullbackMat_apply _ y a b
        rw [this]
        exact ContDiffOn.sum fun α _ =>
          (pderivR_contDiffOn (hψα α) hV a).mul (pderivR_contDiffOn (hψα α) hV b)
      have hEv : (fun y => H0 j e y a b) =ᶠ[𝓝 x]
          (fun y => flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm) y a b) := by
        filter_upwards [hV.mem_nhds hxV] with y hy; rw [hEq y hy]
      exact ((hflat_sm.contDiffAt (hV.mem_nhds hxV)).congr_of_eventuallyEq hEv).contDiffWithinAt
    · rcases hlocal x hx with ⟨e', V, _, _, hxV, _, _, hEq, _, hdet⟩
      rw [hEq x hxV, flatPullbackMat_det]
      exact pow_ne_zero 2 (hdet x hxV)
    · rcases hlocal x hx with ⟨e', V, _, hV, hxV, _, _, hEq, hcd, hdet⟩
      have hchr_ev : ∀ p q r : Fin 2,
          (fun y => christoffel (H0 j e) y p q r) =ᶠ[𝓝 x]
          (fun y => christoffel (flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm)) y p q r) := by
        intro p q r
        filter_upwards [hV.mem_nhds hxV] with y hy
        unfold christoffel
        rw [hEq y hy]
        congr 1
        refine Finset.sum_congr rfl fun s _ => ?_
        have hev_m : ∀ u v, (fun z => H0 j e z u v) =ᶠ[𝓝 y]
            (fun z => flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm) z u v) := fun u v => by
          filter_upwards [hV.mem_nhds hy] with z hz; rw [hEq z hz]
        simp only [pderivR, (hev_m _ _).fderiv_eq]
      have hR_eq : riemannUp (H0 j e) x a b c d =
          riemannUp (flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm)) x a b c d := by
        unfold riemannUp
        rw [pderivR, (hchr_ev b c d).fderiv_eq, pderivR, (hchr_ev a c d).fderiv_eq]
        simp only [pderivR, (hchr_ev _ _ _).eq_of_nhds]
      rw [hR_eq]
      exact flatPullback_riemannUp_zero hV hcd hdet hxV a b c d
  -- Step 1: `H0 j e → g.val e` and `H j e → g.val e` in `C^1` on compact subsets of `e.target`,
  -- so `∫_K boxTestΦ * R e = 0` on every closed square `K ⊆ e.target`, hence `R e = 0` a.e.
  have hG_flat : ∀ e ∈ atlas (Rn 2) M, ∀ K : Set (Rn 2), IsCompact K → K ⊆ e.target →
      ∀ a b c d : Fin 2, ∀ᵐ x ∂(volume.restrict K), R e x a b c d = 0 := by
    intro e he K0 hK0 hK0sub a b c d
    have hH_props : ∀ j,
        (∀ u v, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => H j e x u v) e.target) ∧
        (∀ x ∈ e.target, (H j e x).det ≠ 0) := by
      intro j
      refine ⟨fun u v x hx => ?_, fun x hx => ?_⟩
      · let e' := chartAt (Rn 2) ((f j).toEquiv (e.symm x))
        have he' : e' ∈ atlas (Rn 2) T2 := chart_mem_atlas (Rn 2) _
        obtain ⟨hopen, hcd, _⟩ := diffeo_chart_contDiffOn (f j) he he'
        let V := e.target ∩ e.symm ⁻¹' ((f j).toEquiv ⁻¹' e'.source)
        have hxV : x ∈ V := ⟨hx, mem_chart_source (Rn 2) ((f j).toEquiv (e.symm x))⟩
        have hexp : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun y => Real.exp (2 * uFn (sub j) ((e' ∘ (f j).toEquiv ∘ e.symm) y))) V := by
          simpa [Function.comp_def] using (Real.contDiff_exp.comp
            (contDiff_const.mul (uFn_contDiff (sub j)))).comp_contDiffOn hcd
        have hfl := (hH0_props j e he).1 u v |>.mono (Set.inter_subset_left (t := e.symm ⁻¹'
          ((f j).toEquiv ⁻¹' e'.source)))
        have hEv : (fun y => H j e y u v) =ᶠ[𝓝 x]
            (fun y => Real.exp (2 * uFn (sub j) ((e' ∘ (f j).toEquiv ∘ e.symm) y)) *
              H0 j e y u v) := by
          filter_upwards [hopen.mem_nhds hxV] with y hy
          have h1 := pullbackMetricVal_gSeq_eq (f j) (sub j) he he' hy.1 hy.2
          have h2 := pullbackMetricVal_gFlat_eq (f j) he he' hy.1 hy.2
          change pullbackMetricVal (f j) (gSeq (sub j)) e y u v = _ *
            pullbackMetricVal (f j) gFlat e y u v
          rw [h1, h2]; rfl
        exact (((hexp.mul hfl).contDiffAt (hopen.mem_nhds hxV)).congr_of_eventuallyEq
          hEv).contDiffWithinAt
      · let e' := chartAt (Rn 2) ((f j).toEquiv (e.symm x))
        have he' : e' ∈ atlas (Rn 2) T2 := chart_mem_atlas (Rn 2) _
        obtain ⟨_, _, hdet⟩ := diffeo_chart_contDiffOn (f j) he he'
        have hx2 : (f j).toEquiv (e.symm x) ∈ e'.source := mem_chart_source (Rn 2) _
        have h1 := pullbackMetricVal_gSeq_eq (f j) (sub j) he he' hx hx2
        change (pullbackMetricVal (f j) (gSeq (sub j)) e x).det ≠ 0
        rw [h1]
        have hd : (Real.exp (2 * uFn (sub j) (e' ((f j).toEquiv (e.symm x)))) •
            flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm) x).det =
            Real.exp (2 * uFn (sub j) (e' ((f j).toEquiv (e.symm x)))) ^ 2 *
              (jacMat (e' ∘ (f j).toEquiv ∘ e.symm) x).det ^ 2 := by
          rw [← flatPullbackMat_det]; simp [Matrix.det_fin_two]
        rw [hd]
        exact mul_ne_zero (pow_ne_zero 2 (Real.exp_pos _).ne') (pow_ne_zero 2 (hdet x ⟨hx, hx2⟩))
    have hH0_C1 : ∀ K : Set (Rn 2), IsCompact K → K ⊆ e.target → ∀ u v : Fin 2,
        (∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ y ∈ K, |H0 j e y u v - g.val e y u v| < ε) ∧
        (∀ w : Fin 2, ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ y ∈ K,
          |pderivR (fun z => H0 j e z u v) y w - pderivR (fun z => g.val e z u v) y w| < ε) := by
      intro K hK hKsub u v
      by_cases hKne : K.Nonempty
      · -- Bound `|g.val e y a b|` and `|pderivR (g.val e _ a b) y w|` on compact `K`.
        have hg_bd : ∃ B : ℝ, 1 ≤ B ∧ ∀ y ∈ K, ∀ p q : Fin 2,
            |g.val e y p q| ≤ B ∧ ∀ w : Fin 2, |pderivR (fun z => g.val e z p q) y w| ≤ B := by
          have hb1 : ∀ p q : Fin 2, ∃ B, ∀ y ∈ K, |g.val e y p q| ≤ B := fun p q => by
            obtain ⟨ym, _, hym⟩ :=
              hK.exists_isMaxOn hKne (((g.c1 e he p q).continuousOn.mono hKsub).abs)
            exact ⟨|g.val e ym p q|, fun y hy => hym hy⟩
          have hb2 : ∀ p q w : Fin 2, ∃ B, ∀ y ∈ K, |pderivR (fun z => g.val e z p q) y w| ≤ B :=
            fun p q w => by
              obtain ⟨ym, _, hym⟩ := hK.exists_isMaxOn hKne
                (((pderivR_continuousOn_of_c1 (g.c1 e he p q) e.open_target w).mono
                  hKsub).abs)
              exact ⟨|pderivR (fun z => g.val e z p q) ym w|, fun y hy => hym hy⟩
          choose B1 hB1 using hb1
          choose B2 hB2 using hb2
          let B := 1 + ∑ p : Fin 2, ∑ q : Fin 2, (|B1 p q| + ∑ w : Fin 2, |B2 p q w|)
          refine ⟨B, ?_, fun y hy p q => ⟨?_, fun w => ?_⟩⟩
          · have : 0 ≤ ∑ p : Fin 2, ∑ q : Fin 2, (|B1 p q| + ∑ w : Fin 2, |B2 p q w|) :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            linarith
          · have h1 := (hB1 p q y hy).trans (le_abs_self _)
            have h2 : |B1 p q| ≤
                ∑ p' : Fin 2, ∑ q' : Fin 2, (|B1 p' q'| + ∑ w : Fin 2, |B2 p' q' w|) := by
              refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
                add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
                (Finset.mem_univ p))
              refine le_trans ?_ (Finset.single_le_sum (fun _ _ =>
                add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
                (Finset.mem_univ q))
              linarith [Finset.sum_nonneg (s := Finset.univ) (fun w _ => abs_nonneg (B2 p q w))]
            linarith
          · have h1 := (hB2 p q w y hy).trans (le_abs_self _)
            have h2 : |B2 p q w| ≤
                ∑ p' : Fin 2, ∑ q' : Fin 2, (|B1 p' q'| + ∑ w' : Fin 2, |B2 p' q' w'|) := by
              refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
                add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
                (Finset.mem_univ p))
              refine le_trans ?_ (Finset.single_le_sum (fun _ _ =>
                add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
                (Finset.mem_univ q))
              have h3 : |B2 p q w| ≤ ∑ w' : Fin 2, |B2 p q w'| :=
                Finset.single_le_sum (f := fun w' => |B2 p q w'|) (fun _ _ => abs_nonneg _)
                  (Finset.mem_univ w)
              linarith [abs_nonneg (B1 p q)]
            linarith
        rcases hg_bd with ⟨B, hB1, hB⟩
        -- Express `H0 j e` locally in terms of `H j e` and `u_k ∘ ψ`.
        have hrel : ∀ j (y : Rn 2), y ∈ e.target →
            let e' := chartAt (Rn 2) ((f j).toEquiv (e.symm y))
            let ψ := e' ∘ (f j).toEquiv ∘ e.symm
            let k := sub j
            H0 j e y u v = Real.exp (-2 * uFn k (ψ y)) * H j e y u v ∧
            (∀ w : Fin 2,
              pderivR (fun z => H0 j e z u v) y w =
                -2 * Real.exp (-2 * uFn k (ψ y)) *
                  (pderivR (uFn k) (ψ y) 0 * jacMat ψ y 0 w) * H j e y u v +
                Real.exp (-2 * uFn k (ψ y)) * pderivR (fun z => H j e z u v) y w) ∧
            (∀ w : Fin 2, jacMat ψ y 0 w ^ 2 ≤ Real.exp 2 * H j e y w w) := by
          intro j y hy
          let e' := chartAt (Rn 2) ((f j).toEquiv (e.symm y))
          have he' : e' ∈ atlas (Rn 2) T2 := chart_mem_atlas (Rn 2) _
          let ψ := e' ∘ (f j).toEquiv ∘ e.symm
          let k := sub j
          obtain ⟨hopen, hcd, _⟩ := diffeo_chart_contDiffOn (f j) he he'
          have hy_dom : y ∈ e.target ∩ e.symm ⁻¹' ((f j).toEquiv ⁻¹' e'.source) :=
            ⟨hy, mem_chart_source (Rn 2) ((f j).toEquiv (e.symm y))⟩
          have hEv_H : ∀ z ∈ e.target ∩ e.symm ⁻¹' ((f j).toEquiv ⁻¹' e'.source),
              H j e z u v = Real.exp (2 * uFn k (ψ z)) * H0 j e z u v := fun z hz => by
            have h1 := pullbackMetricVal_gSeq_eq (f j) k he he' hz.1 hz.2
            have h2 := pullbackMetricVal_gFlat_eq (f j) he he' hz.1 hz.2
            change pullbackMetricVal (f j) (gSeq k) e z u v = _
            rw [h1, ← h2]; rfl
          have hEv_H0 : (fun z => H0 j e z u v) =ᶠ[𝓝 y]
              (fun z => Real.exp (-2 * uFn k (ψ z)) * H j e z u v) := by
            filter_upwards [hopen.mem_nhds hy_dom] with z hz
            rw [hEv_H z hz, ← mul_assoc, ← Real.exp_add]
            simp
          have hEq_y : H0 j e y u v = Real.exp (-2 * uFn k (ψ y)) * H j e y u v :=
            hEv_H0.eq_of_nhds
          refine ⟨hEq_y, fun w => ?_, fun w => ?_⟩
          · have hψ_diff : DifferentiableAt ℝ ψ y :=
              (hcd.contDiffAt (hopen.mem_nhds hy_dom)).differentiableAt (by simp)
            have hu_comp_diff : DifferentiableAt ℝ (fun z => uFn k (ψ z)) y :=
              ((uFn_contDiff k).contDiffAt.differentiableAt (by simp)).comp y hψ_diff
            have hexp_hfd : HasFDerivAt (fun z => Real.exp (-2 * uFn k (ψ z)))
                (Real.exp (-2 * uFn k (ψ y)) •
                  ((-2 : ℝ) • fderiv ℝ (fun z => uFn k (ψ z)) y)) y := by
              simpa only [Function.comp_def] using
                (Real.hasDerivAt_exp (-2 * uFn k (ψ y))).comp_hasFDerivAt y
                  (hu_comp_diff.hasFDerivAt.const_mul (-2))
            have hexp_diff : DifferentiableAt ℝ (fun z => Real.exp (-2 * uFn k (ψ z))) y :=
              hexp_hfd.differentiableAt
            have hH0_diff : DifferentiableAt ℝ (fun z => H0 j e z u v) y :=
              (((hH0_props j e he).1 u v).contDiffAt
                (e.open_target.mem_nhds hy)).differentiableAt (by simp)
            have hH_diff : DifferentiableAt ℝ (fun z => H j e z u v) y := by
              have hEv_pos : (fun z => H j e z u v) =ᶠ[𝓝 y]
                  (fun z => Real.exp (2 * uFn k (ψ z)) * H0 j e z u v) := by
                filter_upwards [hopen.mem_nhds hy_dom] with z hz; exact hEv_H z hz
              have hexp_pos : DifferentiableAt ℝ (fun z => Real.exp (2 * uFn k (ψ z))) y := by
                have hpos_hfd : HasFDerivAt (fun z => Real.exp (2 * uFn k (ψ z)))
                    (Real.exp (2 * uFn k (ψ y)) •
                      ((2 : ℝ) • fderiv ℝ (fun z => uFn k (ψ z)) y)) y := by
                  simpa [Function.comp_def] using
                    (Real.hasDerivAt_exp (2 * uFn k (ψ y))).comp_hasFDerivAt y
                      (hu_comp_diff.hasFDerivAt.const_mul 2)
                exact hpos_hfd.differentiableAt
              exact (hexp_pos.mul hH0_diff).congr_of_eventuallyEq hEv_pos
            have hexp_pd : pderivR (fun z => Real.exp (-2 * uFn k (ψ z))) y w =
                -2 * Real.exp (-2 * uFn k (ψ y)) * (pderivR (uFn k) (ψ y) 0 * jacMat ψ y 0 w) := by
              have hu_pd : pderivR (fun z => uFn k (ψ z)) y w =
                  pderivR (uFn k) (ψ y) 0 * jacMat ψ y 0 w := by
                have hcomp :=
                  (((uFn_contDiff k).contDiffAt.differentiableAt (by simp)).hasFDerivAt.comp
                  y hψ_diff.hasFDerivAt).fderiv
                have h1 : pderivR (fun z => uFn k (ψ z)) y w =
                    fderiv ℝ (uFn k) (ψ y) (fderiv ℝ ψ y (Pi.single w 1)) := by
                  simpa [pderivR, Function.comp_def] using
                    congrArg (fun M : Rn 2 →L[ℝ] ℝ => M (Pi.single w 1)) hcomp
                rw [h1]
                let vec := fderiv ℝ ψ y (Pi.single w 1)
                have hvec : vec = vec 0 • Pi.single (0 : Fin 2) (1 : ℝ) +
                    vec 1 • Pi.single (1 : Fin 2) (1 : ℝ) := by
                  funext i; fin_cases i <;> simp
                have hvec0 : vec 0 = jacMat ψ y 0 w := by
                  simpa [vec, Fin.sum_univ_two, Pi.single_apply] using
                    fderiv_apply_eq_jacMat hψ_diff (Pi.single w 1) 0
                conv_lhs => rw [show fderiv ℝ ψ y (Pi.single w 1) = vec from rfl, hvec]
                simp only [map_add, map_smul, smul_eq_mul, hvec0]
                change _ * pderivR (uFn k) (ψ y) 0 + _ * pderivR (uFn k) (ψ y) 1 = _
                simp [pderivR_uFn]
                ring
              rw [pderivR, hexp_hfd.fderiv]
              simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
              change Real.exp (-2 * uFn k (ψ y)) * (-2 * pderivR (fun z => uFn k (ψ z)) y w) = _
              rw [hu_pd]; ring
            rw [pderivR, hEv_H0.fderiv_eq]
            change pderivR (fun z => Real.exp (-2 * uFn k (ψ z)) * H j e z u v) y w = _
            rw [pderivR_mul_of_diff hexp_diff hH_diff w, hexp_pd]
          · have h1 := pullbackMetricVal_gSeq_eq (f j) k he he' hy_dom.1 hy_dom.2
            have hww : H j e y w w =
                Real.exp (2 * uFn k (ψ y)) * (jacMat ψ y 0 w ^ 2 + jacMat ψ y 1 w ^ 2) := by
              change pullbackMetricVal (f j) (gSeq k) e y w w = _
              rw [h1]
              simp [ψ, flatPullbackMat_apply, Fin.sum_univ_two, sq]
            have hexp_ge : Real.exp (-2) ≤ Real.exp (2 * uFn k (ψ y)) :=
              Real.exp_le_exp.mpr (by linarith [(abs_le.mp (uFn_abs_le_one k (ψ y))).1])
            have hle1 : jacMat ψ y 0 w ^ 2 ≤ jacMat ψ y 0 w ^ 2 + jacMat ψ y 1 w ^ 2 :=
              le_add_of_nonneg_right (sq_nonneg _)
            have hle2 : Real.exp (-2) * jacMat ψ y 0 w ^ 2 ≤ H j e y w w := by
              rw [hww]
              exact mul_le_mul hexp_ge hle1 (sq_nonneg _) (Real.exp_pos _).le
            have hprod : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
            have hmul := mul_le_mul_of_nonneg_left hle2 (Real.exp_pos 2).le
            nlinarith [hprod]
        -- Helper: `|exp t - 1| ≤ 3 * |t|` for `|t| ≤ 1`.
        have hexp_lip : ∀ t : ℝ, |t| ≤ 1 → |Real.exp t - 1| ≤ 3 * |t| := by
          intro t ht
          have h1 : Real.exp t - 1 ≤ 3 * |t| := by
            have hpos := Real.exp_le_exp.mpr (le_abs_self t)
            have h2 := Real.add_one_le_exp (-|t|)
            -- Use `Real.exp_bound` or `exp(|t|) - 1 ≤ |t| * exp(|t|) ≤ 3 * |t|` via MVT!
            have hmvt : ∀ s ≥ (0 : ℝ), s ≤ 1 → Real.exp s - 1 ≤ 3 * s := by
              intro s hs0 hs1
              have hsub : Real.exp s - 1 = ∫ r in (0 : ℝ)..s, Real.exp r := by
                rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
                  (fun r _ => Real.hasDerivAt_exp r) (Real.continuous_exp.intervalIntegrable 0 s),
                  Real.exp_zero]
              rw [hsub]
              have hle : ∫ r in (0 : ℝ)..s, Real.exp r ≤ ∫ _r in (0 : ℝ)..s, (3 : ℝ) := by
                refine intervalIntegral.integral_mono_on hs0
                  (Real.continuous_exp.intervalIntegrable 0 s) intervalIntegrable_const ?_
                intro r hr
                exact (Real.exp_le_exp.mpr (hr.2.trans hs1)).trans
                  (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
              rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
              linarith
            linarith [hmvt |t| (abs_nonneg t) ht]
          have h2 : -(3 * |t|) ≤ Real.exp t - 1 := by
            have h3 := Real.add_one_le_exp t
            have := neg_abs_le t
            linarith
          exact abs_le.mpr ⟨h2, h1⟩
        constructor
        · intro ε hε
          obtain ⟨N1, hN1⟩ := (hC1 e he K hK hKsub u v).1 (min 1 (ε / 2)) (by positivity)
          obtain ⟨N2, hN2⟩ : ∃ N2, 1 ≤ N2 ∧ ∀ j ≥ N2,
              12 * B / (((sub j + 1 : ℕ) : ℝ) ^ 2) < ε / 2 := by
            obtain ⟨M0, hM0⟩ := exists_nat_gt (24 * B / ε)
            refine ⟨max 1 M0, le_max_left _ _, fun j hj => ?_⟩
            have hsj : (M0 : ℝ) ≤ ((sub j + 1 : ℕ) : ℝ) := by
              have h1 : M0 ≤ j := (le_max_right _ _).trans hj
              exact_mod_cast le_trans h1 (Nat.le_succ_of_le (hsub.id_le j))
            have hsq : ((sub j + 1 : ℕ) : ℝ) ≤ ((sub j + 1 : ℕ) : ℝ) ^ 2 := by
              have h1 : (1 : ℝ) ≤ ((sub j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
              nlinarith
            have hgt : 24 * B / ε < ((sub j + 1 : ℕ) : ℝ) ^ 2 := lt_of_lt_of_le hM0 (hsj.trans hsq)
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hε).mp hgt
            linarith
          refine ⟨max N1 N2, fun j hj y hy => ?_⟩
          have hj1 : N1 ≤ j := (le_max_left _ _).trans hj
          have hj2 : N2 ≤ j := (le_max_right _ _).trans hj
          have hr1 := (hrel j y (hKsub hy)).1
          have hH_close := hN1 j hj1 y hy
          have hH_le : |H j e y u v| ≤ 2 * B := by
            have := abs_sub_abs_le_abs_sub (H j e y u v) (g.val e y u v)
            linarith [(hB y hy u v).1, min_le_left (1 : ℝ) (ε / 2)]
          let t := -2 * uFn (sub j) ((chartAt (Rn 2) ((f j).toEquiv (e.symm y)) ∘
            (f j).toEquiv ∘ e.symm) y)
          have hsj1 : 1 ≤ sub j := le_trans hN2.1 (le_trans hj2 (hsub.id_le j))
          have ht_le : |t| ≤ 2 / (((sub j + 1 : ℕ) : ℝ) ^ 2) := by
            dsimp [t]; rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hu1 := uFn_abs_le (sub j) ((chartAt (Rn 2) ((f j).toEquiv (e.symm y)) ∘
              (f j).toEquiv ∘ e.symm) y)
            dsimp only [Function.comp_def] at hu1
            calc 2 * |uFn (sub j)
                  (chartAt (Rn 2) ((f j).toEquiv (e.symm y)) ((f j).toEquiv (e.symm y)))|
                ≤ 2 * (1 / (((sub j + 1 : ℕ) : ℝ) ^ 2)) := by linarith
              _ = 2 / (((sub j + 1 : ℕ) : ℝ) ^ 2) := by ring
          have ht_le1 : |t| ≤ 1 := by
            refine ht_le.trans ?_
            have h2 : (2 : ℝ) ≤ ((sub j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hsj1
            rw [div_le_one (by positivity)]; nlinarith
          have hexp_diff : |Real.exp t - 1| ≤ 6 / (((sub j + 1 : ℕ) : ℝ) ^ 2) := by
            calc |Real.exp t - 1| ≤ 3 * |t| := hexp_lip t ht_le1
              _ ≤ 3 * (2 / (((sub j + 1 : ℕ) : ℝ) ^ 2)) := by linarith
              _ = 6 / (((sub j + 1 : ℕ) : ℝ) ^ 2) := by ring
          have hsp : H0 j e y u v - g.val e y u v =
              (Real.exp t - 1) * H j e y u v + (H j e y u v - g.val e y u v) := by
            rw [hr1]; ring
          rw [hsp]
          have tri := abs_add_le ((Real.exp t - 1) * H j e y u v) (H j e y u v - g.val e y u v)
          rw [abs_mul] at tri
          have hp1 : |Real.exp t - 1| * |H j e y u v| ≤ 12 * B / (((sub j + 1 : ℕ) : ℝ) ^ 2) := by
            calc |Real.exp t - 1| * |H j e y u v|
                ≤ (6 / (((sub j + 1 : ℕ) : ℝ) ^ 2)) * (2 * B) :=
                  mul_le_mul hexp_diff hH_le (abs_nonneg _) (by positivity)
              _ = 12 * B / (((sub j + 1 : ℕ) : ℝ) ^ 2) := by ring
          have hlt2 := hN2.2 j hj2
          have hlt1 : |H j e y u v - g.val e y u v| < ε / 2 :=
            lt_of_lt_of_le hH_close (min_le_right _ _)
          linarith
        · intro w ε hε
          obtain ⟨N1, hN1⟩ := (hC1 e he K hK hKsub u v).1 1 zero_lt_one
          obtain ⟨N2, hN2⟩ := (hC1 e he K hK hKsub w w).1 1 zero_lt_one
          obtain ⟨N3, hN3⟩ := (hC1 e he K hK hKsub u v).2 w (min 1 (ε / 3)) (by positivity)
          obtain ⟨N4, hN4⟩ : ∃ N4, 1 ≤ N4 ∧ ∀ j ≥ N4,
              (12 * B / (((sub j + 1 : ℕ) : ℝ) ^ 2) < ε / 3) ∧
              (160 * B ^ 2 / ((sub j + 1 : ℕ) : ℝ) < ε / 3) := by
            obtain ⟨M1, hM1⟩ := exists_nat_gt (36 * B / ε)
            obtain ⟨M2, hM2⟩ := exists_nat_gt (480 * B ^ 2 / ε)
            refine ⟨max 1 (max M1 M2), le_max_left _ _, fun j hj => ?_⟩
            have hsj : ((sub j + 1 : ℕ) : ℝ) ≥ (max M1 M2 : ℝ) := by
              have h1 : max M1 M2 ≤ j := (le_max_right _ _).trans hj
              exact_mod_cast le_trans h1 (Nat.le_succ_of_le (hsub.id_le j))
            have hsq : ((sub j + 1 : ℕ) : ℝ) ≤ ((sub j + 1 : ℕ) : ℝ) ^ 2 := by
              have h1 : (1 : ℝ) ≤ ((sub j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
              nlinarith
            constructor
            · have hgt : 36 * B / ε < ((sub j + 1 : ℕ) : ℝ) ^ 2 :=
                lt_of_lt_of_le (lt_of_lt_of_le hM1 (by exact_mod_cast le_max_left M1 M2))
                  (hsj.trans hsq)
              rw [div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ hε).mp hgt
              linarith
            · have hgt : 480 * B ^ 2 / ε < ((sub j + 1 : ℕ) : ℝ) :=
                lt_of_lt_of_le (lt_of_lt_of_le hM2 (by exact_mod_cast le_max_right M1 M2)) hsj
              rw [div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ hε).mp hgt
              linarith
          refine ⟨max (max N1 N2) (max N3 N4), fun j hj y hy => ?_⟩
          have hj1 : N1 ≤ j := le_trans (le_max_left _ _) ((le_max_left _ _).trans hj)
          have hj2 : N2 ≤ j := le_trans (le_max_right _ _) ((le_max_left _ _).trans hj)
          have hj3 : N3 ≤ j := le_trans (le_max_left _ _) ((le_max_right _ _).trans hj)
          have hj4 : N4 ≤ j := le_trans (le_max_right _ _) ((le_max_right _ _).trans hj)
          have hrel_y := hrel j y (hKsub hy)
          have hpd_eq := hrel_y.2.1 w
          have hJ_sq := hrel_y.2.2 w
          let e' := chartAt (Rn 2) ((f j).toEquiv (e.symm y))
          let ψ := e' ∘ (f j).toEquiv ∘ e.symm
          let k := sub j
          let t := -2 * uFn k (ψ y)
          have hk1 : 1 ≤ k := le_trans hN4.1 (le_trans hj4 (hsub.id_le j))
          have ht_le : |t| ≤ 2 / (((k + 1 : ℕ) : ℝ) ^ 2) := by
            dsimp [t]; rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hu1 := uFn_abs_le k (ψ y)
            calc 2 * |uFn k (ψ y)| ≤ 2 * (1 / (((k + 1 : ℕ) : ℝ) ^ 2)) := by linarith
              _ = 2 / (((k + 1 : ℕ) : ℝ) ^ 2) := by ring
          have ht_le1 : |t| ≤ 1 := by
            refine ht_le.trans ?_
            have h2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hk1
            rw [div_le_one (by positivity)]; nlinarith
          have hexp_diff : |Real.exp t - 1| ≤ 6 / (((k + 1 : ℕ) : ℝ) ^ 2) := by
            calc |Real.exp t - 1| ≤ 3 * |t| := hexp_lip t ht_le1
              _ ≤ 3 * (2 / (((k + 1 : ℕ) : ℝ) ^ 2)) := by linarith
              _ = 6 / (((k + 1 : ℕ) : ℝ) ^ 2) := by ring
          have hexp_le : Real.exp t ≤ 3 :=
            (Real.exp_le_exp.mpr ((le_abs_self t).trans ht_le1)).trans
              (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
          have hH_le : |H j e y u v| ≤ 2 * B := by
            have := abs_sub_abs_le_abs_sub (H j e y u v) (g.val e y u v)
            linarith [hN1 j hj1 y hy, (hB y hy u v).1]
          have hHww_le : H j e y w w ≤ 2 * B := by
            have := abs_sub_abs_le_abs_sub (H j e y w w) (g.val e y w w)
            have hle : |H j e y w w| ≤ 2 * B := by linarith [hN2 j hj2 y hy, (hB y hy w w).1]
            exact (le_abs_self _).trans hle
          have hJ_le : |jacMat ψ y 0 w| ≤ 5 * B := by
            have he2 : Real.exp 2 < 9 := by
              have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
              have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
              rw [this]; nlinarith [Real.exp_pos 1]
            have hsq : jacMat ψ y 0 w ^ 2 ≤ (5 * B) ^ 2 := by
              have : Real.exp 2 * H j e y w w ≤ 9 * (2 * B) := by
                have hHnn : 0 ≤ H j e y w w := by
                  nlinarith [sq_nonneg (jacMat ψ y 0 w), Real.exp_pos 2]
                nlinarith
              nlinarith
            rw [← Real.sqrt_sq_eq_abs]
            calc Real.sqrt (jacMat ψ y 0 w ^ 2) ≤ Real.sqrt ((5 * B) ^ 2) := Real.sqrt_le_sqrt hsq
              _ = 5 * B := Real.sqrt_sq (by positivity)
          have hpdH_le : |pderivR (fun z => H j e z u v) y w| ≤ 2 * B := by
            have := abs_sub_abs_le_abs_sub (pderivR (fun z => H j e z u v) y w)
              (pderivR (fun z => g.val e z u v) y w)
            linarith [hN3 j hj3 y hy, (hB y hy u v).2 w, min_le_left (1 : ℝ) (ε / 3)]
          have hu_pd_le : |pderivR (uFn k) (ψ y) 0| ≤ 1 / ((k + 1 : ℕ) : ℝ) := by
            rw [pderivR_uFn]
            simp only [if_true, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℕ))]
            exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
          have hsp : pderivR (fun z => H0 j e z u v) y w - pderivR (fun z => g.val e z u v) y w =
              (-2 * Real.exp t * (pderivR (uFn k) (ψ y) 0 * jacMat ψ y 0 w) * H j e y u v) +
              ((Real.exp t - 1) * pderivR (fun z => H j e z u v) y w) +
              (pderivR (fun z => H j e z u v) y w - pderivR (fun z => g.val e z u v) y w) := by
            rw [hpd_eq]; dsimp [t, k, ψ, e']; ring
          rw [hsp]
          have tri1 := abs_add_le
            ((-2 * Real.exp t * (pderivR (uFn k) (ψ y) 0 * jacMat ψ y 0 w) * H j e y u v) +
             ((Real.exp t - 1) * pderivR (fun z => H j e z u v) y w))
            (pderivR (fun z => H j e z u v) y w - pderivR (fun z => g.val e z u v) y w)
          have tri2 := abs_add_le
            (-2 * Real.exp t * (pderivR (uFn k) (ψ y) 0 * jacMat ψ y 0 w) * H j e y u v)
            ((Real.exp t - 1) * pderivR (fun z => H j e z u v) y w)
          have hbA : |-2 * Real.exp t * (pderivR (uFn k) (ψ y) 0 * jacMat ψ y 0 w) * H j e y u v| ≤
              160 * B ^ 2 / ((k + 1 : ℕ) : ℝ) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos (Real.exp_pos _)]
            calc 2 * Real.exp t * (|pderivR (uFn k) (ψ y) 0| * |jacMat ψ y 0 w|) * |H j e y u v|
                ≤ 2 * 3 * ((1 / ((k + 1 : ℕ) : ℝ)) * (5 * B)) * (2 * B) := by
                  have h1 : |pderivR (uFn k) (ψ y) 0| * |jacMat ψ y 0 w| ≤
                      (1 / ((k + 1 : ℕ) : ℝ)) * (5 * B) :=
                    mul_le_mul hu_pd_le hJ_le (abs_nonneg _) (by positivity)
                  have h2 : 2 * Real.exp t * (|pderivR (uFn k) (ψ y) 0| * |jacMat ψ y 0 w|) ≤
                      2 * 3 * ((1 / ((k + 1 : ℕ) : ℝ)) * (5 * B)) :=
                    mul_le_mul (by linarith) h1 (by positivity) (by positivity)
                  exact mul_le_mul h2 hH_le (abs_nonneg _) (by positivity)
              _ = 60 * B ^ 2 / ((k + 1 : ℕ) : ℝ) := by ring
              _ ≤ 160 * B ^ 2 / ((k + 1 : ℕ) : ℝ) := by
                  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
          have hbB : |(Real.exp t - 1) * pderivR (fun z => H j e z u v) y w| ≤
              12 * B / (((k + 1 : ℕ) : ℝ) ^ 2) := by
            rw [abs_mul]
            calc |Real.exp t - 1| * |pderivR (fun z => H j e z u v) y w|
                ≤ (6 / (((k + 1 : ℕ) : ℝ) ^ 2)) * (2 * B) :=
                  mul_le_mul hexp_diff hpdH_le (abs_nonneg _) (by positivity)
              _ = 12 * B / (((k + 1 : ℕ) : ℝ) ^ 2) := by ring
          have hbC : |pderivR (fun z => H j e z u v) y w - pderivR (fun z => g.val e z u v) y w| <
              ε / 3 := lt_of_lt_of_le (hN3 j hj3 y hy) (min_le_right _ _)
          have h4 := hN4.2 j hj4
          linarith [h4.1, h4.2]
      · simp only [Set.not_nonempty_iff_eq_empty] at hKne
        subst hKne
        exact ⟨fun _ _ => ⟨0, fun _ _ _ hy => hy.elim⟩, fun _ _ _ => ⟨0, fun _ _ _ hy => hy.elim⟩⟩
    refine ae_eq_zero_of_boxTestΦ_integral_eq_zero e.open_target hp
      (fun K hK hKsub => (hLp e he K hK hKsub a b c d).1) (fun x₀ r hr hbox_sub => ?_) hK0 hK0sub
    let Kbox : Set (Rn 2) :=
      {x : Rn 2 | x 0 ∈ Set.Icc (x₀ 0 - r) (x₀ 0 + r) ∧ x 1 ∈ Set.Icc (x₀ 1 - r) (x₀ 1 + r)}
    have hKbox_comp : IsCompact Kbox := by
      have heq : Kbox = Set.pi Set.univ (fun i : Fin 2 => Set.Icc (x₀ i - r) (x₀ i + r)) := by
        ext x
        simp only [Kbox, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ,
          forall_true_left, Fin.forall_fin_two]
      rw [heq]
      exact isCompact_univ_pi fun _ => isCompact_Icc
    have hKbox_meas : MeasurableSet Kbox := hKbox_comp.measurableSet
    have hG_det : ∀ y ∈ e.target, (g.val e y).det ≠ 0 := fun y hy =>
      (det_pos_of_symm_posDef (g.symm e he y hy) (g.posDef e he y hy)).ne'
    have ht_H := box_riemannUp_integral_tendsto e.open_target
      (fun j => (hH_props j).1) (fun j => (hH_props j).2) (g.c1 e he) hG_det
      (hC1 e he) hr hbox_sub a b c d
    have ht_H0 := box_riemannUp_integral_tendsto e.open_target
      (fun j => (hH0_props j e he).1) (fun j => (hH0_props j e he).2.1) (g.c1 e he) hG_det
      hH0_C1 hr hbox_sub a b c d
    have hH0_zero : ∫ x in Kbox, boxIbpIntegrand x₀ r a b c d (g.val e) x = 0 := by
      have hz : (fun j => ∫ x in Kbox, boxTestΦ x₀ r x * riemannUp (H0 j e) x a b c d) =
          fun _ => 0 := funext fun j =>
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
          rw [(hH0_props j e he).2.2 x (hbox_sub hx) a b c d, mul_zero]
      exact tendsto_nhds_unique ht_H0 (hz ▸ tendsto_const_nhds)
    rw [hH0_zero] at ht_H
    have ht_R : Filter.Tendsto
        (fun j => ∫ x in Kbox, boxTestΦ x₀ r x * riemannUp (H j e) x a b c d)
        Filter.atTop (nhds (∫ x in Kbox, boxTestΦ x₀ r x * R e x a b c d)) := by
      haveI : IsFiniteMeasure (volume.restrict Kbox) :=
        ⟨(Measure.restrict_apply_univ Kbox).trans_lt hKbox_comp.measure_lt_top⟩
      obtain ⟨hR_mem, hR_tend⟩ := hLp e he Kbox hKbox_comp hbox_sub a b c d
      have hR_int : IntegrableOn (fun x => R e x a b c d) Kbox volume :=
        memLp_one_iff_integrable.mp (hR_mem.mono_exponent (ENNReal.one_le_ofReal.mpr hp))
      have hΦ_cont : Continuous (boxTestΦ x₀ r) :=
        (continuous_const.sub ((continuous_apply 0 |>.sub continuous_const).pow 2)).mul
          (continuous_const.sub ((continuous_apply 1 |>.sub continuous_const).pow 2))
      have hΦ_abs : ∀ x ∈ Kbox, |boxTestΦ x₀ r x| ≤ r ^ 4 := fun x hx => by
        have h0 : 0 ≤ r ^ 2 - (x 0 - x₀ 0) ^ 2 := by nlinarith [hx.1.1, hx.1.2]
        have h1 : 0 ≤ r ^ 2 - (x 1 - x₀ 1) ^ 2 := by nlinarith [hx.2.1, hx.2.2]
        have h0' : r ^ 2 - (x 0 - x₀ 0) ^ 2 ≤ r ^ 2 := by nlinarith
        have h1' : r ^ 2 - (x 1 - x₀ 1) ^ 2 ≤ r ^ 2 := by nlinarith
        dsimp only [boxTestΦ]
        rw [abs_of_nonneg (mul_nonneg h0 h1)]
        calc (r ^ 2 - (x 0 - x₀ 0) ^ 2) * (r ^ 2 - (x 1 - x₀ 1) ^ 2)
            ≤ r ^ 2 * r ^ 2 := mul_le_mul h0' h1' h1 (by positivity)
          _ = r ^ 4 := by ring
      have hΦR_int : IntegrableOn (fun x => boxTestΦ x₀ r x * R e x a b c d) Kbox volume := by
        refine Integrable.mono' (hR_int.norm.const_mul (r ^ 4))
          (hΦ_cont.aestronglyMeasurable.mul hR_int.aestronglyMeasurable) ?_
        rw [MeasureTheory.ae_restrict_iff' hKbox_meas]
        exact Filter.Eventually.of_forall fun x hx => by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hΦ_abs x hx) (abs_nonneg _)
      have hvol : ∫ _x in Kbox, (1 : ℝ) = (2 * r) ^ 2 := by
        dsimp only [Kbox]
        rw [setIntegral_box_eq_iterated (by linarith) (by linarith) continuousOn_const]
        simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [Metric.tendsto_atTop] at hR_tend ⊢
      intro ε hε
      let volK := (2 * r) ^ 2
      have hr4 : 0 < r ^ 4 := by positivity
      have hvolK : 0 < volK := by positivity
      let δ : ℝ := ε / (2 * r ^ 4 * volK)
      have hδ : 0 < δ := by positivity
      obtain ⟨N, hN⟩ := hR_tend (ε * δ ^ (p - 1) / (2 * r ^ 4)) (by positivity)
      refine ⟨N, fun j hj => ?_⟩
      have hRj_cont : ContinuousOn (fun x => riemannUp (H j e) x a b c d) e.target := by
        have hchr : ∀ u v s, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel (H j e) x u v s)
            e.target := fun u v s => by
          have hM := (hH_props j).1
          have hMd := (hH_props j).2
          have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (H j e y).det) e.target := by
            have heq : (fun y => (H j e y).det) =
                fun y => H j e y 0 0 * H j e y 1 1 - H j e y 0 1 * H j e y 1 0 :=
              funext fun y => Matrix.det_fin_two _
            rw [heq]; exact ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))
          have hinv : ∀ u' v', ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (H j e y)⁻¹ u' v') e.target :=
            fun u' v' => by
              have hcongr : Set.EqOn (fun y => (H j e y)⁻¹ u' v')
                  (fun y => !![H j e y 1 1 / (H j e y).det, -H j e y 0 1 / (H j e y).det;
                               -H j e y 1 0 / (H j e y).det,
                               H j e y 0 0 / (H j e y).det] u' v') e.target :=
                fun y hy => by dsimp only; rw [inv_fin_two_eq (hMd y hy)]
              refine ContDiffOn.congr ?_ hcongr
              rcases fin2_cases u' with rfl | rfl <;> rcases fin2_cases v' with rfl | rfl <;> simp
              · exact (hM 1 1).div hd hMd
              · exact (hM 0 1).neg.div hd hMd
              · exact (hM 1 0).neg.div hd hMd
              · exact (hM 0 0).div hd hMd
          unfold christoffel
          exact contDiffOn_const.mul (ContDiffOn.sum fun q _ =>
            (hinv s q).mul (((pderivR_contDiffOn (hM v q) e.open_target u).add
              (pderivR_contDiffOn (hM u q) e.open_target v)).sub
              (pderivR_contDiffOn (hM u v) e.open_target q)))
        unfold riemannUp
        exact (((pderivR_contDiffOn (hchr b c d) e.open_target a).sub
          (pderivR_contDiffOn (hchr a c d) e.open_target b)).add
          (ContDiffOn.sum fun q _ => (hchr a q d).mul (hchr b c q))).sub
          (ContDiffOn.sum fun q _ => (hchr b q d).mul (hchr a c q)) |>.continuousOn
      have hRj_int : IntegrableOn (fun x => riemannUp (H j e) x a b c d) Kbox volume :=
        (hRj_cont.mono hbox_sub).integrableOn_compact hKbox_comp
      have hΦRj_int : IntegrableOn (fun x => boxTestΦ x₀ r x * riemannUp (H j e) x a b c d)
          Kbox volume :=
        (hΦ_cont.continuousOn.mul (hRj_cont.mono hbox_sub)).integrableOn_compact hKbox_comp
      have hRj_mem : MemLp (fun x => riemannUp (H j e) x a b c d) (ENNReal.ofReal p)
          (volume.restrict Kbox) := by
        obtain ⟨xm, _, hxm⟩ := hKbox_comp.exists_isMaxOn
          ⟨x₀, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
          ((hRj_cont.mono hbox_sub).abs)
        exact MemLp.of_bound ((hRj_cont.mono hbox_sub).aestronglyMeasurable hKbox_meas)
          |riemannUp (H j e) xm a b c d| (by
            rw [MeasureTheory.ae_restrict_iff' hKbox_meas]
            exact Filter.Eventually.of_forall fun x hx => by
              simpa [Real.norm_eq_abs] using hxm hx)
      have hrpow_int : IntegrableOn (fun x => |riemannUp (H j e) x a b c d - R e x a b c d| ^ p)
          Kbox volume := by
        have h := (hRj_mem.sub hR_mem).integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
        change Integrable _ (volume.restrict Kbox)
        simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using h
      have hpt : ∀ x ∈ Kbox, |riemannUp (H j e) x a b c d - R e x a b c d| ≤
          δ + |riemannUp (H j e) x a b c d - R e x a b c d| ^ p / δ ^ (p - 1) := fun x _ => by
        set t := |riemannUp (H j e) x a b c d - R e x a b c d|
        by_cases ht : t ≤ δ
        · linarith [div_nonneg (Real.rpow_nonneg (abs_nonneg (riemannUp (H j e) x a b c d -
            R e x a b c d)) p) (Real.rpow_nonneg hδ.le (p - 1))]
        · push_neg at ht
          have h1 : (1 : ℝ) ≤ t / δ := (one_le_div hδ).mpr ht.le
          have h2 : (t / δ) ^ (1 : ℝ) ≤ (t / δ) ^ p :=
            Real.rpow_le_rpow_of_exponent_le h1 hp
          rw [Real.rpow_one, Real.div_rpow (by linarith) hδ.le] at h2
          have h3 : t ≤ t ^ p / δ ^ (p - 1) := by
            have hmul := (div_le_div_iff₀ hδ (Real.rpow_pos_of_pos hδ p)).mp h2
            rw [le_div_iff₀ (Real.rpow_pos_of_pos hδ (p - 1))]
            have hpow : δ ^ (p - 1) * δ = δ ^ p := by
              rw [← Real.rpow_add_one hδ.ne']; ring_nf
            nlinarith
          linarith
      have hc_int : Integrable (fun _ : Rn 2 => δ) (volume.restrict Kbox) :=
        integrableOn_const hKbox_comp.measure_lt_top.ne
      have hr_int : Integrable (fun x => |riemannUp (H j e) x a b c d - R e x a b c d| ^ p /
          δ ^ (p - 1)) (volume.restrict Kbox) :=
        hrpow_int.div_const (δ ^ (p - 1))
      have hint_l1 : ∫ x in Kbox, |riemannUp (H j e) x a b c d - R e x a b c d| ≤
          δ * volK + (∫ x in Kbox, |riemannUp (H j e) x a b c d - R e x a b c d| ^ p) /
            δ ^ (p - 1) := by
        calc ∫ x in Kbox, |riemannUp (H j e) x a b c d - R e x a b c d|
            ≤ ∫ x in Kbox, (δ + |riemannUp (H j e) x a b c d - R e x a b c d| ^ p /
                δ ^ (p - 1)) :=
              MeasureTheory.setIntegral_mono_on (hRj_int.sub hR_int).abs
                (hc_int.add hr_int) hKbox_meas hpt
          _ = (∫ _x in Kbox, δ) + (∫ x in Kbox,
                |riemannUp (H j e) x a b c d - R e x a b c d| ^ p) / δ ^ (p - 1) := by
              rw [MeasureTheory.integral_add hc_int hr_int]
              congr 1
              exact MeasureTheory.integral_div _ _
          _ = δ * volK + _ := by
              have hc : ∫ _x in Kbox, δ = δ * ∫ _x in Kbox, (1 : ℝ) := by
                rw [MeasureTheory.setIntegral_const, MeasureTheory.setIntegral_const,
                  smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
              rw [hc, hvol]
      have hNj := hN j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.setIntegral_nonneg hKbox_meas
        fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)] at hNj
      rw [Real.dist_eq, ← MeasureTheory.integral_sub hΦRj_int hΦR_int]
      have hdiff_le : |∫ x in Kbox, (boxTestΦ x₀ r x * riemannUp (H j e) x a b c d -
          boxTestΦ x₀ r x * R e x a b c d)| ≤
          r ^ 4 * ∫ x in Kbox, |riemannUp (H j e) x a b c d - R e x a b c d| := by
        calc |∫ x in Kbox, (boxTestΦ x₀ r x * riemannUp (H j e) x a b c d -
              boxTestΦ x₀ r x * R e x a b c d)|
            ≤ ∫ x in Kbox, |boxTestΦ x₀ r x * riemannUp (H j e) x a b c d -
                boxTestΦ x₀ r x * R e x a b c d| := MeasureTheory.abs_integral_le_integral_abs
          _ ≤ ∫ x in Kbox, r ^ 4 * |riemannUp (H j e) x a b c d - R e x a b c d| :=
              MeasureTheory.setIntegral_mono_on (hΦRj_int.sub hΦR_int).abs
                ((hRj_int.sub hR_int).abs.const_mul (r ^ 4)) hKbox_meas fun x hx => by
                rw [← mul_sub, abs_mul]
                exact mul_le_mul_of_nonneg_right (hΦ_abs x hx) (abs_nonneg _)
          _ = r ^ 4 * ∫ x in Kbox, |riemannUp (H j e) x a b c d - R e x a b c d| :=
              MeasureTheory.integral_const_mul _ _
      have ht1 : r ^ 4 * (δ * volK) = ε / 2 := by dsimp only [δ]; field_simp [hr4.ne', hvolK.ne']
      have ht2 : r ^ 4 * ((∫ x in Kbox, |riemannUp (H j e) x a b c d - R e x a b c d| ^ p) /
          δ ^ (p - 1)) < ε / 2 := by
        rw [div_eq_mul_inv, ← mul_assoc]
        have hpos_p : 0 < r ^ 4 * (δ ^ (p - 1))⁻¹ := by positivity
        calc r ^ 4 * (∫ x in Kbox, |riemannUp (H j e) x a b c d - R e x a b c d| ^ p) *
              (δ ^ (p - 1))⁻¹
            = (r ^ 4 * (δ ^ (p - 1))⁻¹) *
              (∫ x in Kbox, |riemannUp (H j e) x a b c d - R e x a b c d| ^ p) := by ring
          _ < (r ^ 4 * (δ ^ (p - 1))⁻¹) * (ε * δ ^ (p - 1) / (2 * r ^ 4)) :=
              mul_lt_mul_of_pos_left hNj hpos_p
          _ = ε / 2 := by field_simp [hr4.ne', (Real.rpow_pos_of_pos hδ (p - 1)).ne']
      nlinarith
    exact tendsto_nhds_unique ht_R ht_H
  exact hG_flat

/-- Step 3: On every compact subset `K ⊆ e.target`, strong `L^p` curvature convergence to a flat
limit forces `∫_K |gaussCurv (H j e)|^p √(det H j e) → 0`. -/
lemma chart_gaussCurv_tendsto_zero
    (M : Type) [TopologicalSpace M] [ChartedSpace (Rn 2) M]
    [IsManifold (modelWithCornersSelf ℝ (Rn 2)) (⊤ : ℕ∞) M]
    (g : LimitMetricC1 2 M) (sub : ℕ → ℕ) (f : ℕ → SmoothDiffeo 2 M T2)
    (hC1 : MetricConvergesC1 2 M (fun j => pullbackMetricVal (f j) (gSeq (sub j))) g)
    (p : ℝ) (hp : 1 ≤ p)
    (R : OpenPartialHomeomorph M (Rn 2) → Rn 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hLp : CurvatureConvergesStrongLp 2 M (fun j => pullbackMetricVal (f j) (gSeq (sub j))) R p)
    (hG_flat : ∀ e ∈ atlas (Rn 2) M, ∀ K : Set (Rn 2), IsCompact K → K ⊆ e.target →
      ∀ a b c d : Fin 2, ∀ᵐ x ∂(volume.restrict K), R e x a b c d = 0)
    (e : OpenPartialHomeomorph M (Rn 2)) (he : e ∈ atlas (Rn 2) M)
    (K : Set (Rn 2)) (hK : IsCompact K) (hKsub : K ⊆ e.target) :
    Filter.Tendsto
      (fun j => ∫ x in K, |gaussCurv (pullbackMetricVal (f j) (gSeq (sub j)) e) x| ^ p *
        Real.sqrt (pullbackMetricVal (f j) (gSeq (sub j)) e x).det)
      Filter.atTop (nhds 0) := by
  let H : ℕ → OpenPartialHomeomorph M (Rn 2) → Rn 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun j => pullbackMetricVal (f j) (gSeq (sub j))
  change Filter.Tendsto (fun j => ∫ x in K, |gaussCurv (H j e) x| ^ p *
    Real.sqrt (H j e x).det) Filter.atTop (nhds 0)
  by_cases hKne : K.Nonempty
  · -- Bounds on `g.val e` and `det(g.val e)` on compact `K`.
    have hg_det_cont : ContinuousOn (fun x => (g.val e x).det) K := by
      have heq : (fun x => (g.val e x).det) =
          fun x => g.val e x 0 0 * g.val e x 1 1 - g.val e x 0 1 * g.val e x 1 0 :=
        funext fun x => Matrix.det_fin_two _
      rw [heq]
      exact (((g.c1 e he 0 0).continuousOn.mul (g.c1 e he 1 1).continuousOn).sub
        ((g.c1 e he 0 1).continuousOn.mul (g.c1 e he 1 0).continuousOn)).mono hKsub
    obtain ⟨xm, hxmK, hxm⟩ := hK.exists_isMinOn hKne hg_det_cont
    let dmin : ℝ := (g.val e xm).det
    have hdmin : 0 < dmin :=
      det_pos_of_symm_posDef (g.symm e he xm (hKsub hxmK)) (g.posDef e he xm (hKsub hxmK))
    have hb_all : ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ K, ∀ u v : Fin 2, |g.val e x u v| ≤ B := by
      have h1 : ∀ u v : Fin 2, ∃ B, ∀ x ∈ K, |g.val e x u v| ≤ B := fun u v => by
        obtain ⟨ym, _, hym⟩ :=
          hK.exists_isMaxOn hKne (((g.c1 e he u v).continuousOn.mono hKsub).abs)
        exact ⟨|g.val e ym u v|, fun x hx => hym hx⟩
      choose B1 hB1 using h1
      refine ⟨1 + ∑ u : Fin 2, ∑ v : Fin 2, |B1 u v|, ?_, fun x hx u v => ?_⟩
      · linarith [Finset.sum_nonneg (s := Finset.univ) fun u _ =>
          Finset.sum_nonneg (s := Finset.univ) fun v _ => abs_nonneg (B1 u v)]
      · have hle1 := (hB1 u v x hx).trans (le_abs_self _)
        have hle2 : |B1 u v| ≤ ∑ u' : Fin 2, ∑ v' : Fin 2, |B1 u' v'| :=
          le_trans
            (Finset.single_le_sum (f := fun v' => |B1 u v'|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ v))
            (Finset.single_le_sum (f := fun u' => ∑ v' : Fin 2, |B1 u' v'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u))
        linarith
    rcases hb_all with ⟨B, hB1, hB⟩
    -- Eventually on `K`, `|H j e x u v| ≤ 2 B` and `dmin / 2 ≤ (H j e x).det ≤ 8 B²`.
    have hEv_bd : ∀ᶠ j in Filter.atTop, ∀ x ∈ K,
        (∀ u v : Fin 2, |H j e x u v| ≤ 2 * B) ∧
        dmin / 2 ≤ (H j e x).det ∧ (H j e x).det ≤ 8 * B ^ 2 := by
      let δ := min 1 (dmin / (12 * B))
      have hδ : 0 < δ := by positivity
      choose N0 hN0 using fun u v => (hC1 e he K hK hKsub u v).1 δ hδ
      let N := Finset.univ.sup fun u : Fin 2 => Finset.univ.sup fun v : Fin 2 => N0 u v
      rw [Filter.eventually_atTop]
      refine ⟨N, fun j hj x hx => ?_⟩
      have hclose : ∀ u v : Fin 2, |H j e x u v - g.val e x u v| < δ := fun u v =>
        hN0 u v j (le_trans (Finset.le_sup (Finset.mem_univ v))
          ((Finset.le_sup (Finset.mem_univ u)).trans hj)) x hx
      have hHle : ∀ u v : Fin 2, |H j e x u v| ≤ 2 * B := fun u v => by
        have := abs_sub_abs_le_abs_sub (H j e x u v) (g.val e x u v)
        linarith [hclose u v, hB x hx u v, min_le_left (1 : ℝ) (dmin / (12 * B))]
      have hdet_diff : |(H j e x).det - (g.val e x).det| ≤ 6 * B * δ := by
        rw [Matrix.det_fin_two, Matrix.det_fin_two]
        have hsp : H j e x 0 0 * H j e x 1 1 - H j e x 0 1 * H j e x 1 0 -
            (g.val e x 0 0 * g.val e x 1 1 - g.val e x 0 1 * g.val e x 1 0) =
            H j e x 0 0 * (H j e x 1 1 - g.val e x 1 1) +
            (H j e x 0 0 - g.val e x 0 0) * g.val e x 1 1 -
            H j e x 0 1 * (H j e x 1 0 - g.val e x 1 0) -
            (H j e x 0 1 - g.val e x 0 1) * g.val e x 1 0 := by ring
        rw [hsp]
        have t1 := abs_sub_le (H j e x 0 0 * (H j e x 1 1 - g.val e x 1 1) +
            (H j e x 0 0 - g.val e x 0 0) * g.val e x 1 1 -
            H j e x 0 1 * (H j e x 1 0 - g.val e x 1 0)) 0
          ((H j e x 0 1 - g.val e x 0 1) * g.val e x 1 0)
        have t2 := abs_sub_le (H j e x 0 0 * (H j e x 1 1 - g.val e x 1 1) +
            (H j e x 0 0 - g.val e x 0 0) * g.val e x 1 1) 0
          (H j e x 0 1 * (H j e x 1 0 - g.val e x 1 0))
        have t3 := abs_add_le (H j e x 0 0 * (H j e x 1 1 - g.val e x 1 1))
          ((H j e x 0 0 - g.val e x 0 0) * g.val e x 1 1)
        simp only [sub_zero, zero_sub, abs_neg, abs_mul] at t1 t2 t3
        have p1 : |H j e x 0 0| * |H j e x 1 1 - g.val e x 1 1| ≤ (2 * B) * δ :=
          mul_le_mul (hHle 0 0) (hclose 1 1).le (abs_nonneg _) (by positivity)
        have p2 : |H j e x 0 0 - g.val e x 0 0| * |g.val e x 1 1| ≤ δ * B :=
          mul_le_mul (hclose 0 0).le (hB x hx 1 1) (abs_nonneg _) hδ.le
        have p3 : |H j e x 0 1| * |H j e x 1 0 - g.val e x 1 0| ≤ (2 * B) * δ :=
          mul_le_mul (hHle 0 1) (hclose 1 0).le (abs_nonneg _) (by positivity)
        have p4 : |H j e x 0 1 - g.val e x 0 1| * |g.val e x 1 0| ≤ δ * B :=
          mul_le_mul (hclose 0 1).le (hB x hx 1 0) (abs_nonneg _) hδ.le
        linarith
      have h6 : 6 * B * δ ≤ dmin / 2 := by
        have h12 : 0 < 12 * B := by positivity
        have hδ_le : δ ≤ dmin / (12 * B) := min_le_right _ _
        have : δ * (12 * B) ≤ dmin := (le_div_iff₀ h12).mp hδ_le
        linarith
      have hdet_lb : dmin / 2 ≤ (H j e x).det := by
        have h1 := (abs_le.mp hdet_diff).1
        have h2 : dmin ≤ (g.val e x).det := hxm hx
        linarith
      have hdet_ub : (H j e x).det ≤ 8 * B ^ 2 := by
        rw [Matrix.det_fin_two]
        have h1 := abs_sub_le (H j e x 0 0 * H j e x 1 1) 0 (H j e x 0 1 * H j e x 1 0)
        simp only [sub_zero, zero_sub, abs_neg, abs_mul] at h1
        have hle := le_abs_self (H j e x 0 0 * H j e x 1 1 - H j e x 0 1 * H j e x 1 0)
        have p1 : |H j e x 0 0| * |H j e x 1 1| ≤ (2 * B) * (2 * B) :=
          mul_le_mul (hHle 0 0) (hHle 1 1) (abs_nonneg _) (by positivity)
        have p2 : |H j e x 0 1| * |H j e x 1 0| ≤ (2 * B) * (2 * B) :=
          mul_le_mul (hHle 0 1) (hHle 1 0) (abs_nonneg _) (by positivity)
        linarith
      exact ⟨hHle, hdet_lb, hdet_ub⟩
    -- Pointwise bound:
    -- `|gaussCurv (H j e) x|^p * √(det H j e x) ≤ C * (|R 0 1 0 0|^p + |R 0 1 0 1|^p)`.
    let C_m : ℝ := Real.sqrt (8 * B ^ 2) * (8 * B / dmin) ^ p
    have hC_m_nn : 0 ≤ C_m := by positivity
    have htend_d : ∀ d : Fin 2, Filter.Tendsto
        (fun j => ∫ x in K, |riemannUp (H j e) x 0 1 0 d| ^ p) Filter.atTop (nhds 0) := by
      intro d
      have h := (hLp e he K hK hKsub 0 1 0 d).2
      have hR_zero := hG_flat e he K hK hKsub 0 1 0 d
      refine h.congr fun j => ?_
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hR_zero] with x hx
      rw [hx, sub_zero]
    have htend_rhs : Filter.Tendsto
        (fun j => C_m * ((∫ x in K, |riemannUp (H j e) x 0 1 0 0| ^ p) +
                         (∫ x in K, |riemannUp (H j e) x 0 1 0 1| ^ p)))
        Filter.atTop (nhds 0) := by
      have := ((htend_d 0).add (htend_d 1)).const_mul C_m
      simpa using this
    refine squeeze_zero' ?_ ?_ htend_rhs
    · exact Filter.Eventually.of_forall fun j =>
        MeasureTheory.setIntegral_nonneg hK.measurableSet fun x _ =>
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.sqrt_nonneg _)
    · filter_upwards [hEv_bd] with j hj
      have hR_cont : ∀ d : Fin 2, ContinuousOn (fun x => |riemannUp (H j e) x 0 1 0 d| ^ p) K := by
        intro d
        have hsm : ContinuousOn (fun x => riemannUp (H j e) x 0 1 0 d) e.target := by
          intro x hx
          let e' := chartAt (Rn 2) ((f j).toEquiv (e.symm x))
          have he' : e' ∈ atlas (Rn 2) T2 := chart_mem_atlas (Rn 2) _
          obtain ⟨hopen, hcd, hdet⟩ := diffeo_chart_contDiffOn (f j) he he'
          let V := e.target ∩ e.symm ⁻¹' ((f j).toEquiv ⁻¹' e'.source)
          have hxV : x ∈ V := ⟨hx, mem_chart_source (Rn 2) ((f j).toEquiv (e.symm x))⟩
          have hH_sm : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => H j e y a b) V := fun a b => by
            have hEq : Set.EqOn (fun y => H j e y a b)
                (fun y => Real.exp (2 * uFn (sub j) ((e' ∘ (f j).toEquiv ∘ e.symm) y)) *
                  flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm) y a b) V := fun y hy => by
              have := pullbackMetricVal_gSeq_eq (f j) (sub j) he he' hy.1 hy.2
              change pullbackMetricVal (f j) (gSeq (sub j)) e y a b = _
              rw [this]; rfl
            refine ContDiffOn.congr ?_ hEq
            have hexp : ContDiffOn ℝ (⊤ : ℕ∞)
                (fun y => Real.exp (2 * uFn (sub j) ((e' ∘ (f j).toEquiv ∘ e.symm) y))) V := by
              simpa [Function.comp_def] using (Real.contDiff_exp.comp
                (contDiff_const.mul (uFn_contDiff (sub j)))).comp_contDiffOn hcd
            have hψα : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (e' ∘ (f j).toEquiv ∘ e.symm) y α) V :=
              fun α => by
                simpa [Function.comp_def] using
                  (ContinuousLinearMap.proj (R := ℝ) α).contDiff.comp_contDiffOn hcd
            have hfl : ContDiffOn ℝ (⊤ : ℕ∞)
                (fun y => flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm) y a b) V := by
              have : (fun y => flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm) y a b) =
                  fun y => ∑ α : Fin 2, jacMat (e' ∘ (f j).toEquiv ∘ e.symm) y α a *
                    jacMat (e' ∘ (f j).toEquiv ∘ e.symm) y α b :=
                funext fun y => flatPullbackMat_apply _ y a b
              rw [this]
              exact ContDiffOn.sum fun α _ =>
                (pderivR_contDiffOn (hψα α) hopen a).mul (pderivR_contDiffOn (hψα α) hopen b)
            exact hexp.mul hfl
          have hH_det_V : ∀ y ∈ V, (H j e y).det ≠ 0 := fun y hy => by
            have h1 := pullbackMetricVal_gSeq_eq (f j) (sub j) he he' hy.1 hy.2
            change (pullbackMetricVal (f j) (gSeq (sub j)) e y).det ≠ 0
            rw [h1]
            have hd : (Real.exp (2 * uFn (sub j) (e' ((f j).toEquiv (e.symm y)))) •
                flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm) y).det =
                Real.exp (2 * uFn (sub j) (e' ((f j).toEquiv (e.symm y)))) ^ 2 *
                  (jacMat (e' ∘ (f j).toEquiv ∘ e.symm) y).det ^ 2 := by
              rw [← flatPullbackMat_det]
              simp [Matrix.det_fin_two]
            rw [hd]
            exact mul_ne_zero (pow_ne_zero 2 (Real.exp_pos _).ne') (pow_ne_zero 2 (hdet y hy))
          have hdet_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (H j e y).det) V := by
            have : (fun y => (H j e y).det) =
                fun y => H j e y 0 0 * H j e y 1 1 - H j e y 0 1 * H j e y 1 0 :=
              funext fun y => Matrix.det_fin_two _
            rw [this]
            exact ((hH_sm 0 0).mul (hH_sm 1 1)).sub ((hH_sm 0 1).mul (hH_sm 1 0))
          have hinv_sm : ∀ u v, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (H j e y)⁻¹ u v) V := fun u v => by
            have hcongr : Set.EqOn (fun y => (H j e y)⁻¹ u v)
                (fun y => !![H j e y 1 1 / (H j e y).det, -H j e y 0 1 / (H j e y).det;
                             -H j e y 1 0 / (H j e y).det, H j e y 0 0 / (H j e y).det] u v) V :=
              fun y hy => by dsimp only; rw [inv_fin_two_eq (hH_det_V y hy)]
            refine ContDiffOn.congr ?_ hcongr
            rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl <;> simp
            · exact (hH_sm 1 1).div hdet_sm hH_det_V
            · exact (hH_sm 0 1).neg.div hdet_sm hH_det_V
            · exact (hH_sm 1 0).neg.div hdet_sm hH_det_V
            · exact (hH_sm 0 0).div hdet_sm hH_det_V
          have hchr_sm : ∀ p q s, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => christoffel (H j e) y p q s) V :=
            fun p q s => contDiffOn_const.mul (ContDiffOn.sum fun t _ =>
              (hinv_sm s t).mul (((pderivR_contDiffOn (hH_sm q t) hopen p).add
                (pderivR_contDiffOn (hH_sm p t) hopen q)).sub
                (pderivR_contDiffOn (hH_sm p q) hopen t)))
          have hR_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => riemannUp (H j e) y 0 1 0 d) V :=
            (((pderivR_contDiffOn (hchr_sm 1 0 d) hopen 0).sub
              (pderivR_contDiffOn (hchr_sm 0 0 d) hopen 1)).add
              (ContDiffOn.sum fun t _ => (hchr_sm 0 t d).mul (hchr_sm 1 0 t))).sub
              (ContDiffOn.sum fun t _ => (hchr_sm 1 t d).mul (hchr_sm 0 0 t))
          exact (hR_sm.continuousOn.continuousAt (hopen.mem_nhds hxV)).continuousWithinAt
        exact ((hsm.mono hKsub).abs).rpow_const fun _ _ => Or.inr (by linarith)
      have hGC_cont : ContinuousOn
          (fun x => |gaussCurv (H j e) x| ^ p * Real.sqrt (H j e x).det) K := by
        have hH_cont : ∀ u v, ContinuousOn (fun x => H j e x u v) K := fun u v x hx => by
          let e' := chartAt (Rn 2) ((f j).toEquiv (e.symm x))
          have he' : e' ∈ atlas (Rn 2) T2 := chart_mem_atlas (Rn 2) _
          obtain ⟨hopen, hcd, _⟩ := diffeo_chart_contDiffOn (f j) he he'
          let V := e.target ∩ e.symm ⁻¹' ((f j).toEquiv ⁻¹' e'.source)
          have hxV : x ∈ V := ⟨hKsub hx, mem_chart_source (Rn 2) ((f j).toEquiv (e.symm x))⟩
          have hEq : (fun y => H j e y u v) =ᶠ[𝓝 x]
              (fun y => Real.exp (2 * uFn (sub j) ((e' ∘ (f j).toEquiv ∘ e.symm) y)) *
                flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm) y u v) := by
            filter_upwards [hopen.mem_nhds hxV] with y hy
            have := pullbackMetricVal_gSeq_eq (f j) (sub j) he he' hy.1 hy.2
            change pullbackMetricVal (f j) (gSeq (sub j)) e y u v = _
            rw [this]; rfl
          have hψα : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (e' ∘ (f j).toEquiv ∘ e.symm) y α) V :=
            fun α => by
              simpa [Function.comp_def] using
                (ContinuousLinearMap.proj (R := ℝ) α).contDiff.comp_contDiffOn hcd
          have hfl : ContDiffOn ℝ (⊤ : ℕ∞)
              (fun y => flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm) y u v) V := by
            have : (fun y => flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm) y u v) =
                fun y => ∑ α : Fin 2, jacMat (e' ∘ (f j).toEquiv ∘ e.symm) y α u *
                  jacMat (e' ∘ (f j).toEquiv ∘ e.symm) y α v :=
              funext fun y => flatPullbackMat_apply _ y u v
            rw [this]
            exact ContDiffOn.sum fun α _ =>
              (pderivR_contDiffOn (hψα α) hopen u).mul (pderivR_contDiffOn (hψα α) hopen v)
          have hexp : ContDiffOn ℝ (⊤ : ℕ∞)
              (fun y => Real.exp (2 * uFn (sub j) ((e' ∘ (f j).toEquiv ∘ e.symm) y))) V := by
            simpa [Function.comp_def] using (Real.contDiff_exp.comp
              (contDiff_const.mul (uFn_contDiff (sub j)))).comp_contDiffOn hcd
          exact (((hexp.mul hfl).continuousOn.continuousAt (hopen.mem_nhds hxV)).congr
            hEq.symm).continuousWithinAt
        have hdet_cont : ContinuousOn (fun x => (H j e x).det) K := by
          have : (fun x => (H j e x).det) =
              fun x => H j e x 0 0 * H j e x 1 1 - H j e x 0 1 * H j e x 1 0 :=
            funext fun x => Matrix.det_fin_two _
          rw [this]
          exact ((hH_cont 0 0).mul (hH_cont 1 1)).sub ((hH_cont 0 1).mul (hH_cont 1 0))
        have hR_c : ∀ d : Fin 2, ContinuousOn (fun x => riemannUp (H j e) x 0 1 0 d) K := by
          intro d x hx
          let e' := chartAt (Rn 2) ((f j).toEquiv (e.symm x))
          have he' : e' ∈ atlas (Rn 2) T2 := chart_mem_atlas (Rn 2) _
          obtain ⟨hopen, hcd, hdet⟩ := diffeo_chart_contDiffOn (f j) he he'
          let V := e.target ∩ e.symm ⁻¹' ((f j).toEquiv ⁻¹' e'.source)
          have hxV : x ∈ V := ⟨hKsub hx, mem_chart_source (Rn 2) ((f j).toEquiv (e.symm x))⟩
          have hH_sm : ∀ a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => H j e y a b) V := fun a b => by
            have hEq : Set.EqOn (fun y => H j e y a b)
                (fun y => Real.exp (2 * uFn (sub j) ((e' ∘ (f j).toEquiv ∘ e.symm) y)) *
                  flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm) y a b) V := fun y hy => by
              have := pullbackMetricVal_gSeq_eq (f j) (sub j) he he' hy.1 hy.2
              change pullbackMetricVal (f j) (gSeq (sub j)) e y a b = _
              rw [this]; rfl
            refine ContDiffOn.congr ?_ hEq
            have hexp : ContDiffOn ℝ (⊤ : ℕ∞)
                (fun y => Real.exp (2 * uFn (sub j) ((e' ∘ (f j).toEquiv ∘ e.symm) y))) V := by
              simpa [Function.comp_def] using (Real.contDiff_exp.comp
                (contDiff_const.mul (uFn_contDiff (sub j)))).comp_contDiffOn hcd
            have hψα : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (e' ∘ (f j).toEquiv ∘ e.symm) y α) V :=
              fun α => by
                simpa [Function.comp_def] using
                  (ContinuousLinearMap.proj (R := ℝ) α).contDiff.comp_contDiffOn hcd
            have hfl : ContDiffOn ℝ (⊤ : ℕ∞)
                (fun y => flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm) y a b) V := by
              have : (fun y => flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm) y a b) =
                  fun y => ∑ α : Fin 2, jacMat (e' ∘ (f j).toEquiv ∘ e.symm) y α a *
                    jacMat (e' ∘ (f j).toEquiv ∘ e.symm) y α b :=
                funext fun y => flatPullbackMat_apply _ y a b
              rw [this]
              exact ContDiffOn.sum fun α _ =>
                (pderivR_contDiffOn (hψα α) hopen a).mul (pderivR_contDiffOn (hψα α) hopen b)
            exact hexp.mul hfl
          have hH_det_V : ∀ y ∈ V, (H j e y).det ≠ 0 := fun y hy => by
            have h1 := pullbackMetricVal_gSeq_eq (f j) (sub j) he he' hy.1 hy.2
            change (pullbackMetricVal (f j) (gSeq (sub j)) e y).det ≠ 0
            rw [h1]
            have hd : (Real.exp (2 * uFn (sub j) (e' ((f j).toEquiv (e.symm y)))) •
                flatPullbackMat (e' ∘ (f j).toEquiv ∘ e.symm) y).det =
                Real.exp (2 * uFn (sub j) (e' ((f j).toEquiv (e.symm y)))) ^ 2 *
                  (jacMat (e' ∘ (f j).toEquiv ∘ e.symm) y).det ^ 2 := by
              rw [← flatPullbackMat_det]; simp [Matrix.det_fin_two]
            rw [hd]
            exact mul_ne_zero (pow_ne_zero 2 (Real.exp_pos _).ne') (pow_ne_zero 2 (hdet y hy))
          have hdet_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (H j e y).det) V := by
            have : (fun y => (H j e y).det) =
                fun y => H j e y 0 0 * H j e y 1 1 - H j e y 0 1 * H j e y 1 0 :=
              funext fun y => Matrix.det_fin_two _
            rw [this]
            exact ((hH_sm 0 0).mul (hH_sm 1 1)).sub ((hH_sm 0 1).mul (hH_sm 1 0))
          have hinv_sm : ∀ u v, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (H j e y)⁻¹ u v) V := fun u v => by
            have hcongr : Set.EqOn (fun y => (H j e y)⁻¹ u v)
                (fun y => !![H j e y 1 1 / (H j e y).det, -H j e y 0 1 / (H j e y).det;
                             -H j e y 1 0 / (H j e y).det, H j e y 0 0 / (H j e y).det] u v) V :=
              fun y hy => by dsimp only; rw [inv_fin_two_eq (hH_det_V y hy)]
            refine ContDiffOn.congr ?_ hcongr
            rcases fin2_cases u with rfl | rfl <;> rcases fin2_cases v with rfl | rfl <;> simp
            · exact (hH_sm 1 1).div hdet_sm hH_det_V
            · exact (hH_sm 0 1).neg.div hdet_sm hH_det_V
            · exact (hH_sm 1 0).neg.div hdet_sm hH_det_V
            · exact (hH_sm 0 0).div hdet_sm hH_det_V
          have hchr_sm : ∀ p q s, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => christoffel (H j e) y p q s) V :=
            fun p q s => contDiffOn_const.mul (ContDiffOn.sum fun t _ =>
              (hinv_sm s t).mul (((pderivR_contDiffOn (hH_sm q t) hopen p).add
                (pderivR_contDiffOn (hH_sm p t) hopen q)).sub
                (pderivR_contDiffOn (hH_sm p q) hopen t)))
          have hR_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => riemannUp (H j e) y 0 1 0 d) V :=
            (((pderivR_contDiffOn (hchr_sm 1 0 d) hopen 0).sub
              (pderivR_contDiffOn (hchr_sm 0 0 d) hopen 1)).add
              (ContDiffOn.sum fun t _ => (hchr_sm 0 t d).mul (hchr_sm 1 0 t))).sub
              (ContDiffOn.sum fun t _ => (hchr_sm 1 t d).mul (hchr_sm 0 0 t))
          exact (hR_sm.continuousOn.continuousAt (hopen.mem_nhds hxV)).continuousWithinAt
        have hRd_c : ContinuousOn (fun x => riemannDown (H j e) x 0 1 0 1) K := by
          have : (fun x => riemannDown (H j e) x 0 1 0 1) =
              fun x => H j e x 1 0 * riemannUp (H j e) x 0 1 0 0 +
                H j e x 1 1 * riemannUp (H j e) x 0 1 0 1 := by
            funext x; simp [riemannDown, Fin.sum_univ_two]
          rw [this]
          exact ((hH_cont 1 0).mul (hR_c 0)).add ((hH_cont 1 1).mul (hR_c 1))
        have hgc_c : ContinuousOn (fun x => gaussCurv (H j e) x) K :=
          hRd_c.neg.div hdet_cont fun x hx => (lt_of_lt_of_le (half_pos hdmin) (hj x hx).2.1).ne'
        exact ((hgc_c.abs).rpow_const fun _ _ => Or.inr (by linarith)).mul hdet_cont.sqrt
      have hpt : ∀ x ∈ K,
          |gaussCurv (H j e) x| ^ p * Real.sqrt (H j e x).det ≤
            C_m * (|riemannUp (H j e) x 0 1 0 0| ^ p + |riemannUp (H j e) x 0 1 0 1| ^ p) := by
        intro x hx
        rcases hj x hx with ⟨hHle, hdlb, hdub⟩
        have hdet_pos : 0 < (H j e x).det := lt_of_lt_of_le (half_pos hdmin) hdlb
        have hgc_le : |gaussCurv (H j e) x| ≤
            (4 * B / dmin) * (|riemannUp (H j e) x 0 1 0 0| + |riemannUp (H j e) x 0 1 0 1|) := by
          dsimp [gaussCurv]
          rw [abs_div, abs_neg, abs_of_pos hdet_pos]
          have hnum : |riemannDown (H j e) x 0 1 0 1| ≤
              2 * B * (|riemannUp (H j e) x 0 1 0 0| + |riemannUp (H j e) x 0 1 0 1|) := by
            have hsp : riemannDown (H j e) x 0 1 0 1 =
                H j e x 1 0 * riemannUp (H j e) x 0 1 0 0 +
                H j e x 1 1 * riemannUp (H j e) x 0 1 0 1 := by
              simp [riemannDown, Fin.sum_univ_two]
            rw [hsp]
            have tri := abs_add_le (H j e x 1 0 * riemannUp (H j e) x 0 1 0 0)
              (H j e x 1 1 * riemannUp (H j e) x 0 1 0 1)
            rw [abs_mul, abs_mul] at tri
            have q1 : |H j e x 1 0| * |riemannUp (H j e) x 0 1 0 0| ≤
                (2 * B) * |riemannUp (H j e) x 0 1 0 0| :=
              mul_le_mul_of_nonneg_right (hHle 1 0) (abs_nonneg _)
            have q2 : |H j e x 1 1| * |riemannUp (H j e) x 0 1 0 1| ≤
                (2 * B) * |riemannUp (H j e) x 0 1 0 1| :=
              mul_le_mul_of_nonneg_right (hHle 1 1) (abs_nonneg _)
            linarith
          rw [div_le_iff₀ hdet_pos]
          have h1 : (4 * B / dmin) * (|riemannUp (H j e) x 0 1 0 0| +
              |riemannUp (H j e) x 0 1 0 1|) * (dmin / 2) =
              2 * B * (|riemannUp (H j e) x 0 1 0 0| + |riemannUp (H j e) x 0 1 0 1|) := by
            field_simp [hdmin.ne']; ring
          have h2 : (4 * B / dmin) * (|riemannUp (H j e) x 0 1 0 0| +
              |riemannUp (H j e) x 0 1 0 1|) * (dmin / 2) ≤
              (4 * B / dmin) * (|riemannUp (H j e) x 0 1 0 0| +
              |riemannUp (H j e) x 0 1 0 1|) * (H j e x).det :=
            mul_le_mul_of_nonneg_left hdlb (by positivity)
          linarith
        -- `(u + v)^p ≤ 2^p * (u^p + v^p)` for `u, v ≥ 0`, `p ≥ 1`:
        have hpow_sum : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (u + v) ^ p ≤ 2 ^ p * (u ^ p + v ^ p) := by
          intro u v hu hv
          rcases le_total u v with huv | hvu
          · calc (u + v) ^ p ≤ (2 * v) ^ p :=
                  Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
              _ = 2 ^ p * v ^ p := Real.mul_rpow (by norm_num) hv
              _ ≤ 2 ^ p * (u ^ p + v ^ p) :=
                mul_le_mul_of_nonneg_left
                  (le_add_of_nonneg_left (Real.rpow_nonneg hu _)) (by positivity)
          · calc (u + v) ^ p ≤ (2 * u) ^ p :=
                  Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
              _ = 2 ^ p * u ^ p := Real.mul_rpow (by norm_num) hu
              _ ≤ 2 ^ p * (u ^ p + v ^ p) :=
                mul_le_mul_of_nonneg_left
                  (le_add_of_nonneg_right (Real.rpow_nonneg hv _)) (by positivity)
        have hgc_p : |gaussCurv (H j e) x| ^ p ≤
            (8 * B / dmin) ^ p *
              (|riemannUp (H j e) x 0 1 0 0| ^ p + |riemannUp (H j e) x 0 1 0 1| ^ p) := by
          calc |gaussCurv (H j e) x| ^ p
              ≤ ((4 * B / dmin) * (|riemannUp (H j e) x 0 1 0 0| +
                  |riemannUp (H j e) x 0 1 0 1|)) ^ p :=
                Real.rpow_le_rpow (abs_nonneg _) hgc_le (by linarith)
            _ = (4 * B / dmin) ^ p *
                  (|riemannUp (H j e) x 0 1 0 0| + |riemannUp (H j e) x 0 1 0 1|) ^ p :=
                Real.mul_rpow (by positivity) (by positivity)
            _ ≤ (4 * B / dmin) ^ p * (2 ^ p *
                  (|riemannUp (H j e) x 0 1 0 0| ^ p + |riemannUp (H j e) x 0 1 0 1| ^ p)) :=
                mul_le_mul_of_nonneg_left
                  (hpow_sum _ _ (abs_nonneg _) (abs_nonneg _)) (by positivity)
            _ = ((4 * B / dmin) * 2) ^ p *
                  (|riemannUp (H j e) x 0 1 0 0| ^ p + |riemannUp (H j e) x 0 1 0 1| ^ p) := by
                rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by norm_num)]
            _ = (8 * B / dmin) ^ p *
                  (|riemannUp (H j e) x 0 1 0 0| ^ p + |riemannUp (H j e) x 0 1 0 1| ^ p) := by
                congr 2; ring
        have hsq : Real.sqrt (H j e x).det ≤ Real.sqrt (8 * B ^ 2) := Real.sqrt_le_sqrt hdub
        calc |gaussCurv (H j e) x| ^ p * Real.sqrt (H j e x).det
            ≤ ((8 * B / dmin) ^ p *
                (|riemannUp (H j e) x 0 1 0 0| ^ p + |riemannUp (H j e) x 0 1 0 1| ^ p)) *
                Real.sqrt (8 * B ^ 2) :=
              mul_le_mul hgc_p hsq (Real.sqrt_nonneg _) (by positivity)
          _ = C_m * (|riemannUp (H j e) x 0 1 0 0| ^ p + |riemannUp (H j e) x 0 1 0 1| ^ p) := by
              dsimp [C_m]; ring
      have hi0 := (hR_cont 0).integrableOn_compact (μ := volume) hK
      have hi1 := (hR_cont 1).integrableOn_compact (μ := volume) hK
      calc ∫ x in K, |gaussCurv (H j e) x| ^ p * Real.sqrt (H j e x).det
          ≤ ∫ x in K,
              C_m * (|riemannUp (H j e) x 0 1 0 0| ^ p + |riemannUp (H j e) x 0 1 0 1| ^ p) :=
            MeasureTheory.setIntegral_mono_on (hGC_cont.integrableOn_compact hK)
              ((hi0.add hi1).const_mul C_m) hK.measurableSet hpt
        _ = C_m * ((∫ x in K, |riemannUp (H j e) x 0 1 0 0| ^ p) +
                   (∫ x in K, |riemannUp (H j e) x 0 1 0 1| ^ p)) := by
            rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hi0 hi1]
  · simp only [Set.not_nonempty_iff_eq_empty] at hKne
    simp [hKne]

/-- Step 4: Positive `L^p` curvature lower bound on `Q0` in chart `E0` of `T2`, uniform in `k`. -/
lemma Q0_gaussCurv_lower_bound (p : ℝ) (hp : 1 ≤ p) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ k : ℕ,
      c0 ≤ ∫ y in Q0, |gaussCurv (gSeqMat k) y| ^ p * Real.sqrt (gSeqMat k y).det := by
  obtain ⟨cSin, hcSin_pos, hcSin⟩ := integral_abs_sin_mul_pos p hp
  let c0 : ℝ := Real.exp (-2 * p - 2) * Real.pi * cSin
  have hc0_pos : 0 < c0 := by positivity
  refine ⟨c0, hc0_pos, fun k => ?_⟩
  have hpt_eq : ∀ y : Rn 2,
      |gaussCurv (gSeqMat k) y| ^ p * Real.sqrt (gSeqMat k y).det =
        Real.exp ((2 - 2 * p) * uFn k y) * |Real.sin (((k + 1 : ℕ) : ℝ) * y 0)| ^ p := by
    intro y
    have hdet : (gSeqMat k y).det = Real.exp (2 * uFn k y) ^ 2 := by
      simp [gSeqMat]
    have hRd : riemannDown (gSeqMat k) y 0 1 0 1 =
        -Real.exp (2 * uFn k y) * Real.sin (((k + 1 : ℕ) : ℝ) * y 0) := by
      simp [riemannDown, gSeqMat, riemannUp_gSeqMat]
    have hgc : gaussCurv (gSeqMat k) y =
        Real.exp (-2 * uFn k y) * Real.sin (((k + 1 : ℕ) : ℝ) * y 0) := by
      dsimp [gaussCurv]
      rw [hRd, hdet]
      have hexp_ne : Real.exp (2 * uFn k y) ≠ 0 := (Real.exp_pos _).ne'
      have hexp_neg : Real.exp (-2 * uFn k y) = (Real.exp (2 * uFn k y))⁻¹ := by
        rw [show -2 * uFn k y = -(2 * uFn k y) by ring, Real.exp_neg]
      rw [hexp_neg]; field_simp [hexp_ne]
    rw [hgc, hdet, Real.sqrt_sq (Real.exp_pos _).le, abs_mul,
        abs_of_pos (Real.exp_pos _), Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _),
        ← Real.exp_mul]
    have : Real.exp (-2 * uFn k y * p) * |Real.sin (((k + 1 : ℕ) : ℝ) * y 0)| ^ p *
        Real.exp (2 * uFn k y) =
        (Real.exp (-2 * uFn k y * p) * Real.exp (2 * uFn k y)) *
          |Real.sin (((k + 1 : ℕ) : ℝ) * y 0)| ^ p := by ring
    rw [this, ← Real.exp_add]
    congr 2; ring
  simp_rw [hpt_eq]
  have hpt_ge : ∀ y ∈ Q0,
      Real.exp (-2 * p - 2) * |Real.sin (((k + 1 : ℕ) : ℝ) * y 0)| ^ p ≤
        Real.exp ((2 - 2 * p) * uFn k y) * |Real.sin (((k + 1 : ℕ) : ℝ) * y 0)| ^ p := by
    intro y _
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg (abs_nonneg _) _)
    have hu := abs_le.mp (uFn_abs_le_one k y)
    nlinarith [hu.1, hu.2]
  have hcont_rhs : Continuous (fun y : Rn 2 =>
      Real.exp ((2 - 2 * p) * uFn k y) * |Real.sin (((k + 1 : ℕ) : ℝ) * y 0)| ^ p) :=
    (Real.continuous_exp.comp (continuous_const.mul (uFn_contDiff k).continuous)).mul
      (((Real.continuous_sin.comp (continuous_const.mul (continuous_apply 0))).abs).rpow_const
        fun _ => Or.inr (by linarith))
  have hcont_lhs : Continuous (fun y : Rn 2 =>
      Real.exp (-2 * p - 2) * |Real.sin (((k + 1 : ℕ) : ℝ) * y 0)| ^ p) :=
    continuous_const.mul
      (((Real.continuous_sin.comp (continuous_const.mul (continuous_apply 0))).abs).rpow_const
        fun _ => Or.inr (by linarith))
  have hmono := MeasureTheory.setIntegral_mono_on
    (hcont_lhs.continuousOn.integrableOn_compact (μ := volume) isCompact_Q0)
    (hcont_rhs.continuousOn.integrableOn_compact (μ := volume) isCompact_Q0) measurableSet_Q0 hpt_ge
  have hlhs_eq : ∫ y in Q0, Real.exp (-2 * p - 2) * |Real.sin (((k + 1 : ℕ) : ℝ) * y 0)| ^ p =
      Real.exp (-2 * p - 2) * Real.pi *
        ∫ t in (0 : ℝ)..Real.pi, |Real.sin (((k + 1 : ℕ) : ℝ) * t)| ^ p := by
    dsimp only [Q0]
    rw [setIntegral_box_eq_iterated Real.pi_pos.le Real.pi_pos.le hcont_lhs.continuousOn]
    simp only [Matrix.cons_val_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [show (fun x₀ : ℝ => Real.pi * (Real.exp (-2 * p - 2) *
        |Real.sin (((k + 1 : ℕ) : ℝ) * x₀)| ^ p)) =
        fun x₀ : ℝ => (Real.exp (-2 * p - 2) * Real.pi) *
          |Real.sin (((k + 1 : ℕ) : ℝ) * x₀)| ^ p by funext x₀; ring,
        intervalIntegral.integral_const_mul]
  rw [hlhs_eq] at hmono
  refine le_trans ?_ hmono
  exact mul_le_mul_of_nonneg_left (hcSin k) (by positivity)

/-- Main contradiction: no compact limit `(M, g)` can witness `C^1` metric convergence together
with strong `L^p` Riemann curvature convergence for any subsequence of `(T2, gSeq k)`. -/
lemma not_strong_convergence
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (Rn 2) M] [IsManifold (modelWithCornersSelf ℝ (Rn 2)) (⊤ : ℕ∞) M]
    (g : LimitMetricC1 2 M) (sub : ℕ → ℕ) (f : ℕ → SmoothDiffeo 2 M T2)
    (hsub : StrictMono sub)
    (hC1 : MetricConvergesC1 2 M (fun j => pullbackMetricVal (f j) (gSeq (sub j))) g)
    (p : ℝ) (hp : 1 ≤ p)
    (R : OpenPartialHomeomorph M (Rn 2) → Rn 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hLp : CurvatureConvergesStrongLp 2 M (fun j => pullbackMetricVal (f j) (gSeq (sub j))) R p) :
    False := by
  let H : ℕ → OpenPartialHomeomorph M (Rn 2) → Rn 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun j => pullbackMetricVal (f j) (gSeq (sub j))
  have hG_flat := pullback_gSeq_flat_limit M g sub f hsub hC1 p hp R hLp
  -- Step 2: Cover compact `M` by finitely many open balls `V_m` with `closure V_m ⊆ e_m.target`.
  have hcover : ∃ (r : ℕ) (ec : Fin r → OpenPartialHomeomorph M (Rn 2))
      (Vc : Fin r → Set (Rn 2)) (Kc : Fin r → Set (Rn 2)),
      (∀ m, ec m ∈ atlas (Rn 2) M) ∧
      (∀ m, IsOpen (Vc m)) ∧
      (∀ m, IsCompact (Kc m)) ∧
      (∀ m, Vc m ⊆ Kc m) ∧
      (∀ m, Kc m ⊆ (ec m).target) ∧
      (⋃ m : Fin r, (ec m).symm '' Vc m) = Set.univ := by
    have hpt : ∀ x : M, ∃ (V K : Set (Rn 2)), IsOpen V ∧ IsCompact K ∧ V ⊆ K ∧
        K ⊆ (chartAt (Rn 2) x).target ∧ chartAt (Rn 2) x x ∈ V := by
      intro x
      let e := chartAt (Rn 2) x
      have hx : e x ∈ e.target := e.map_source (mem_chart_source (Rn 2) x)
      rcases Metric.isOpen_iff.mp e.open_target (e x) hx with ⟨ρ, hρ, hball⟩
      refine ⟨Metric.ball (e x) (ρ / 2), Metric.closedBall (e x) (ρ / 2),
        Metric.isOpen_ball, isCompact_closedBall _ _, Metric.ball_subset_closedBall, ?_,
        Metric.mem_ball_self (half_pos hρ)⟩
      intro y hy
      exact hball (lt_of_le_of_lt hy (half_lt_self hρ))
    choose Vf Kf hV_op hK_cp hVK hKt hmemV using hpt
    have hopen_cov : ∀ x : M, IsOpen ((chartAt (Rn 2) x).symm '' Vf x) := fun x =>
      (chartAt (Rn 2) x).symm.isOpen_image_of_subset_source (hV_op x) ((hVK x).trans (hKt x))
    have huniv : (Set.univ : Set M) ⊆ ⋃ x : M, (chartAt (Rn 2) x).symm '' Vf x := fun x _ =>
      Set.mem_iUnion.mpr ⟨x, chartAt (Rn 2) x x, hmemV x,
        (chartAt (Rn 2) x).left_inv (mem_chart_source (Rn 2) x)⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun x : M => (chartAt (Rn 2) x).symm '' Vf x) hopen_cov huniv
    let eqv := t.equivFin
    refine ⟨t.card, fun m => chartAt (Rn 2) (eqv.symm m).1,
      fun m => Vf (eqv.symm m).1, fun m => Kf (eqv.symm m).1,
      fun m => chart_mem_atlas (Rn 2) _,
      fun m => hV_op _, fun m => hK_cp _, fun m => hVK _, fun m => hKt _, ?_⟩
    ext x
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion]
    have hx := ht (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨y, hy, hxy⟩
    exact ⟨eqv ⟨y, hy⟩, by simpa using hxy⟩
  rcases hcover with ⟨r, ec, Vc, Kc, hec, hVc_op, hKc_cp, hVc_sub, hKc_sub, hcov_univ⟩
  have hchart_zero : ∀ m : Fin r,
      Filter.Tendsto
        (fun j => ∫ x in Kc m, |gaussCurv (H j (ec m)) x| ^ p *
          Real.sqrt (H j (ec m) x).det)
        Filter.atTop (nhds 0) := fun m =>
    chart_gaussCurv_tendsto_zero M g sub f hC1 p hp R hLp hG_flat
      (ec m) (hec m) (Kc m) (hKc_cp m) (hKc_sub m)
  obtain ⟨c0, hc0_pos, hQ0_lb_k⟩ := Q0_gaussCurv_lower_bound p hp
  have hQ0_lb : ∀ j : ℕ, c0 ≤
      ∫ y in Q0, |gaussCurv (gSeqMat (sub j)) y| ^ p * Real.sqrt (gSeqMat (sub j) y).det :=
    fun j => hQ0_lb_k (sub j)
  -- Step 5: Change of variables on each chart `ec m` bounds `∫_{Q0}` by `∑_m ∫_{Kc m}`.
  have hQ0_ub : ∀ j : ℕ,
      (∫ y in Q0, |gaussCurv (gSeqMat (sub j)) y| ^ p * Real.sqrt (gSeqMat (sub j) y).det) ≤
        ∑ m : Fin r,
          ∫ x in Kc m, |gaussCurv (H j (ec m)) x| ^ p * Real.sqrt (H j (ec m) x).det := by
    intro j
    let k := sub j
    let F_T : Rn 2 → ℝ := fun y => |gaussCurv (gSeqMat k) y| ^ p * Real.sqrt (gSeqMat k y).det
    have hF_nn : ∀ y, 0 ≤ F_T y := fun y =>
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.sqrt_nonneg _)
    have hF_int : IntegrableOn F_T Q0 volume := by
      have hpt_eq : ∀ y : Rn 2, F_T y =
          Real.exp ((2 - 2 * p) * uFn k y) * |Real.sin (((k + 1 : ℕ) : ℝ) * y 0)| ^ p := by
        intro y
        have hdet : (gSeqMat k y).det = Real.exp (2 * uFn k y) ^ 2 := by
          simp [gSeqMat]
        have hRd : riemannDown (gSeqMat k) y 0 1 0 1 =
            -Real.exp (2 * uFn k y) * Real.sin (((k + 1 : ℕ) : ℝ) * y 0) := by
          simp [riemannDown, gSeqMat, riemannUp_gSeqMat]
        have hgc : gaussCurv (gSeqMat k) y =
            Real.exp (-2 * uFn k y) * Real.sin (((k + 1 : ℕ) : ℝ) * y 0) := by
          dsimp [gaussCurv]; rw [hRd, hdet]
          have hexp_ne : Real.exp (2 * uFn k y) ≠ 0 := (Real.exp_pos _).ne'
          have hexp_neg : Real.exp (-2 * uFn k y) = (Real.exp (2 * uFn k y))⁻¹ := by
            rw [show -2 * uFn k y = -(2 * uFn k y) by ring, Real.exp_neg]
          rw [hexp_neg]; field_simp [hexp_ne]
        dsimp [F_T]
        rw [hgc, hdet, Real.sqrt_sq (Real.exp_pos _).le, abs_mul, abs_of_pos (Real.exp_pos _),
            Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _), ← Real.exp_mul]
        have : Real.exp (-2 * uFn k y * p) * |Real.sin (((k + 1 : ℕ) : ℝ) * y 0)| ^ p *
            Real.exp (2 * uFn k y) =
            (Real.exp (-2 * uFn k y * p) * Real.exp (2 * uFn k y)) *
              |Real.sin (((k + 1 : ℕ) : ℝ) * y 0)| ^ p := by ring
        rw [this, ← Real.exp_add]; congr 2; ring
      have hcont : Continuous F_T := by
        rw [show F_T = _ from funext hpt_eq]
        exact (Real.continuous_exp.comp (continuous_const.mul (uFn_contDiff k).continuous)).mul
          (((Real.continuous_sin.comp (continuous_const.mul (continuous_apply 0))).abs).rpow_const
            fun _ => Or.inr (by linarith))
      exact hcont.continuousOn.integrableOn_compact isCompact_Q0
    -- Define `ψ m = E0 ∘ f j ∘ (ec m).symm` and `S m = Vc m ∩ dom_m ∩ ψ m ⁻¹' Q0`.
    let ψ : Fin r → Rn 2 → Rn 2 := fun m => E0 ∘ (f j).toEquiv ∘ (ec m).symm
    let dom : Fin r → Set (Rn 2) :=
      fun m => (ec m).target ∩ (ec m).symm ⁻¹' ((f j).toEquiv ⁻¹' E0.source)
    let S : Fin r → Set (Rn 2) := fun m => Vc m ∩ dom m ∩ (ψ m) ⁻¹' Q0
    have hE0_mem : E0 ∈ atlas (Rn 2) T2 := ⟨_, rfl⟩
    -- `Q0 ⊆ ⋃ m, ψ m '' S m`.
    have hQ0_cov : Q0 ⊆ ⋃ m : Fin r, ψ m '' S m := by
      intro y hy
      have hyE0 : y ∈ E0.target := Q0_subset_E0_target hy
      let xM : M := (f j).toEquiv.symm (E0.symm y)
      have hxM : xM ∈ ⋃ m : Fin r, (ec m).symm '' Vc m := by
        rw [hcov_univ]; trivial
      rcases Set.mem_iUnion.mp hxM with ⟨m, x, hxV, hxm⟩
      refine Set.mem_iUnion.mpr ⟨m, x, ?_, ?_⟩
      · have hx_t : x ∈ (ec m).target := hKc_sub m (hVc_sub m hxV)
        have hfx_eq : (f j).toEquiv ((ec m).symm x) = E0.symm y := by
          rw [hxm]; exact Equiv.apply_symm_apply _ _
        have hfx_src : (f j).toEquiv ((ec m).symm x) ∈ E0.source := by
          rw [hfx_eq]; exact E0.map_target hyE0
        have hψx : ψ m x = y := by
          dsimp [ψ]; rw [hfx_eq, E0.right_inv hyE0]
        exact ⟨⟨hxV, hx_t, hfx_src⟩, by simpa [hψx] using hy⟩
      · have hfx_eq : (f j).toEquiv ((ec m).symm x) = E0.symm y := by
          rw [hxm]; exact Equiv.apply_symm_apply _ _
        dsimp [ψ]; rw [hfx_eq, E0.right_inv hyE0]
    have hS_meas : ∀ m : Fin r, MeasurableSet (S m) := by
      intro m
      obtain ⟨hopen, hcd, _⟩ := diffeo_chart_contDiffOn (f j) (hec m) hE0_mem
      have hopen_V : IsOpen (Vc m ∩ dom m) := (hVc_op m).inter hopen
      have hsub_dom : Vc m ∩ dom m ⊆ dom m := Set.inter_subset_right
      have hcont_V : ContinuousOn (ψ m) (Vc m ∩ dom m) := hcd.continuousOn.mono hsub_dom
      -- `S m = (Vc m ∩ dom m) ∩ (ψ m)⁻¹(Q0)` is closed in the open set `Vc m ∩ dom m`!
      have hclosed_rel : IsClosed ((Subtype.val : ↥(Vc m ∩ dom m) → Rn 2) ⁻¹' (S m)) := by
        have hEq : (Subtype.val : ↥(Vc m ∩ dom m) → Rn 2) ⁻¹' (S m) =
            (fun z : ↥(Vc m ∩ dom m) => ψ m z.1) ⁻¹' Q0 := by
          ext ⟨z, hz⟩
          simp only [Set.mem_preimage, S, Set.mem_inter_iff]
          exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
        rw [hEq]
        exact isCompact_Q0.isClosed.preimage (continuousOn_iff_continuous_domRestrict.mp hcont_V)
      -- Every relatively closed subset of an open set is `F ∩ U` for closed `F`, hence measurable.
      rcases isClosed_induced_iff.mp hclosed_rel with ⟨F, hF, hFEq⟩
      have hSEq : S m = (Vc m ∩ dom m) ∩ F := by
        ext z
        constructor
        · intro hz
          refine ⟨hz.1, ?_⟩
          have : (⟨z, hz.1⟩ : ↥(Vc m ∩ dom m)) ∈ Subtype.val ⁻¹' F := by
            rw [hFEq]; exact hz
          exact this
        · rintro ⟨hzV, hzF⟩
          have : (⟨z, hzV⟩ : ↥(Vc m ∩ dom m)) ∈ Subtype.val ⁻¹' (S m) := by
            rw [← hFEq]; exact hzF
          exact this
      rw [hSEq]
      exact hopen_V.measurableSet.inter hF.measurableSet
    have himg_sub : ∀ m : Fin r, ψ m '' S m ⊆ Q0 := fun m => by
      rintro _ ⟨x, hx, rfl⟩; exact hx.2
    have hinj : ∀ m : Fin r, Set.InjOn (ψ m) (S m) := by
      intro m x₁ hx₁ x₂ hx₂ heq
      have h1 : (f j).toEquiv ((ec m).symm x₁) = (f j).toEquiv ((ec m).symm x₂) := by
        have := congrArg E0.symm heq
        dsimp [ψ] at this
        rwa [E0.left_inv hx₁.1.2.2, E0.left_inv hx₂.1.2.2] at this
      have h2 : (ec m).symm x₁ = (ec m).symm x₂ := (f j).toEquiv.injective h1
      have := congrArg (ec m) h2
      rwa [(ec m).right_inv hx₁.1.2.1, (ec m).right_inv hx₂.1.2.1] at this
    -- Subadditivity: `∫_{Q0} F_T ≤ ∑_m ∫_{ψ m '' S m} F_T`.
    have hsubadd : (∫ y in Q0, F_T y) ≤ ∑ m : Fin r, ∫ y in ψ m '' S m, F_T y := by
      have hmeas_img : ∀ m : Fin r, MeasurableSet (ψ m '' S m) := fun m => by
        obtain ⟨_, hcd, _⟩ := diffeo_chart_contDiffOn (f j) (hec m) hE0_mem
        exact (hS_meas m).image_of_continuousOn_injOn
          (hcd.continuousOn.mono fun _ hx => hx.1.2) (hinj m)
      have hcov_eq : Q0 = ⋃ m : Fin r, ψ m '' S m :=
        Set.Subset.antisymm hQ0_cov (Set.iUnion_subset himg_sub)
      have hbound_fin : ∀ (t : Finset (Fin r)),
          (∫ y in (⋃ m ∈ t, ψ m '' S m), F_T y) ≤ ∑ m ∈ t, ∫ y in ψ m '' S m, F_T y := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a t hat ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
          have hA : MeasurableSet (ψ a '' S a) := hmeas_img a
          have hB : MeasurableSet (⋃ m ∈ t, ψ m '' S m) :=
            Finset.measurableSet_biUnion t fun m _ => hmeas_img m
          have hiA : IntegrableOn F_T (ψ a '' S a) volume := hF_int.mono_set (himg_sub a)
          have hiB : IntegrableOn F_T (⋃ m ∈ t, ψ m '' S m) volume :=
            hF_int.mono_set (Set.iUnion₂_subset fun m _ => himg_sub m)
          have hunion : ∫ y in (ψ a '' S a ∪ ⋃ m ∈ t, ψ m '' S m), F_T y ≤
              (∫ y in ψ a '' S a, F_T y) + ∫ y in (⋃ m ∈ t, ψ m '' S m), F_T y := by
            have hdisj : ψ a '' S a ∪ ⋃ m ∈ t, ψ m '' S m =
                (ψ a '' S a) ∪ ((⋃ m ∈ t, ψ m '' S m) \ (ψ a '' S a)) :=
              (Set.union_sdiff_self).symm
            rw [hdisj, MeasureTheory.setIntegral_union disjoint_sdiff_self_right
              (hB.diff hA) hiA (hiB.mono_set Set.sdiff_subset)]
            refine add_le_add le_rfl ?_
            exact MeasureTheory.setIntegral_mono_set hiB
              (Filter.Eventually.of_forall hF_nn) Set.sdiff_subset.eventuallyLE
          linarith
      rw [hcov_eq]
      have hbi : (⋃ m : Fin r, ψ m '' S m) = ⋃ m ∈ (Finset.univ : Finset (Fin r)), ψ m '' S m := by
        simp
      rw [hbi]
      exact hbound_fin Finset.univ
    -- Change of variables on each `S m ⊆ Kc m`.
    have hcov_m : ∀ m : Fin r,
        (∫ y in ψ m '' S m, F_T y) ≤
          ∫ x in Kc m, |gaussCurv (H j (ec m)) x| ^ p * Real.sqrt (H j (ec m) x).det := by
      intro m
      obtain ⟨hopen, hcd, hdet⟩ := diffeo_chart_contDiffOn (f j) (hec m) hE0_mem
      have hfd_w : ∀ x ∈ S m, HasFDerivWithinAt (ψ m) (fderiv ℝ (ψ m) x) (S m) x := fun x hx =>
        ((hcd.contDiffAt
          (hopen.mem_nhds hx.1.2)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
      rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
            (hS_meas m) hfd_w (hinj m) F_T]
      -- Identify `|(fderiv ℝ (ψ m) x).det| * F_T (ψ m x)` with
      -- `|gaussCurv (H j (ec m)) x|^p * √(det H j (ec m) x)` on `S m`.
      have hpt_id : ∀ x ∈ S m,
          |(fderiv ℝ (ψ m) x).det| • F_T (ψ m x) =
            |gaussCurv (H j (ec m)) x| ^ p * Real.sqrt (H j (ec m) x).det := by
        intro x hx
        have hdiff : DifferentiableAt ℝ (ψ m) x :=
          (hcd.contDiffAt (hopen.mem_nhds hx.1.2)).differentiableAt (by simp)
        have hH_eq : ∀ z ∈ dom m, H j (ec m) z =
            Real.exp (2 * uFn k (ψ m z)) • flatPullbackMat (ψ m) z := fun z hz =>
          pullbackMetricVal_gSeq_eq (f j) k (hec m) hE0_mem hz.1 hz.2
        have hH_ev : H j (ec m) =ᶠ[𝓝 x]
            (fun z => Real.exp (2 * uFn k (ψ m z)) • flatPullbackMat (ψ m) z) := by
          filter_upwards [hopen.mem_nhds hx.1.2] with z hz; exact hH_eq z hz
        have hRd_eq : riemannDown (H j (ec m)) x 0 1 0 1 =
            riemannDown (fun z =>
              Real.exp (2 * uFn k (ψ m z)) • flatPullbackMat (ψ m) z) x 0 1 0 1 := by
          let M1 := H j (ec m)
          let M2 := fun z => Real.exp (2 * uFn k (ψ m z)) • flatPullbackMat (ψ m) z
          have hchr_ev : ∀ a b c : Fin 2,
              (fun z => christoffel M1 z a b c) =ᶠ[𝓝 x] (fun z => christoffel M2 z a b c) := by
            intro a b c
            filter_upwards [hopen.mem_nhds hx.1.2] with z hz
            unfold christoffel
            rw [show M1 z = M2 z from hH_eq z hz]
            congr 1
            refine Finset.sum_congr rfl fun s _ => ?_
            have hev_entry : ∀ u v, (fun w => M1 w u v) =ᶠ[𝓝 z] (fun w => M2 w u v) := fun u v => by
              filter_upwards [hopen.mem_nhds hz] with w hw; dsimp only [M1, M2]; rw [hH_eq w hw]
            simp only [pderivR, (hev_entry _ _).fderiv_eq]
          change riemannDown M1 x 0 1 0 1 = riemannDown M2 x 0 1 0 1
          unfold riemannDown riemannUp
          rw [show M1 x = M2 x from hH_eq x hx.1.2]
          refine Finset.sum_congr rfl fun e1 _ => ?_
          congr 1
          rw [pderivR, (hchr_ev 1 0 e1).fderiv_eq, pderivR, (hchr_ev 0 0 e1).fderiv_eq]
          simp only [pderivR, (hchr_ev _ _ _).eq_of_nhds]
        have hRd_conf := conformal_pullback_riemannDown hopen hcd (uFn_contDiff k) hdet hx.1.2
        have hdet_H : (H j (ec m) x).det =
            Real.exp (2 * uFn k (ψ m x)) ^ 2 * (flatPullbackMat (ψ m) x).det := by
          rw [hH_eq x hx.1.2]; simp [Matrix.det_fin_two]
        have hgc_eq : gaussCurv (H j (ec m)) x = gaussCurv (gSeqMat k) (ψ m x) := by
          have hlap : pderivR (fun z => pderivR (uFn k) z 0) (ψ m x) 0 +
              pderivR (fun z => pderivR (uFn k) z 1) (ψ m x) 1 =
              -Real.sin (((k + 1 : ℕ) : ℝ) * (ψ m x) 0) := by
            simp [pderivR_pderivR_uFn]
          have hgc_rhs : gaussCurv (gSeqMat k) (ψ m x) =
              Real.exp (-2 * uFn k (ψ m x)) * Real.sin (((k + 1 : ℕ) : ℝ) * (ψ m x) 0) := by
            dsimp [gaussCurv]
            have hd : (gSeqMat k (ψ m x)).det = Real.exp (2 * uFn k (ψ m x)) ^ 2 := by
              simp [gSeqMat]
            have hrd : riemannDown (gSeqMat k) (ψ m x) 0 1 0 1 =
                -Real.exp (2 * uFn k (ψ m x)) * Real.sin (((k + 1 : ℕ) : ℝ) * (ψ m x) 0) := by
              simp [riemannDown, gSeqMat, riemannUp_gSeqMat]
            rw [hrd, hd]
            have hexp_ne : Real.exp (2 * uFn k (ψ m x)) ≠ 0 := (Real.exp_pos _).ne'
            have hexp_neg : Real.exp (-2 * uFn k (ψ m x)) = (Real.exp (2 * uFn k (ψ m x)))⁻¹ := by
              rw [show -2 * uFn k (ψ m x) = -(2 * uFn k (ψ m x)) by ring, Real.exp_neg]
            rw [hexp_neg]; field_simp [hexp_ne]
          rw [hgc_rhs]
          dsimp [gaussCurv]
          rw [hRd_eq, hRd_conf, hlap, hdet_H]
          have hfl_ne : (flatPullbackMat (ψ m) x).det ≠ 0 := by
            rw [flatPullbackMat_det]; exact pow_ne_zero 2 (hdet x hx.1.2)
          have hexp_ne : Real.exp (2 * uFn k (ψ m x)) ≠ 0 := (Real.exp_pos _).ne'
          have hexp_neg : Real.exp (-2 * uFn k (ψ m x)) = (Real.exp (2 * uFn k (ψ m x)))⁻¹ := by
            rw [show -2 * uFn k (ψ m x) = -(2 * uFn k (ψ m x)) by ring, Real.exp_neg]
          rw [hexp_neg]
          dsimp only [ψ] at hfl_ne hexp_ne ⊢
          field_simp [hfl_ne, hexp_ne]
        have hsqrt_eq : Real.sqrt (H j (ec m) x).det =
            |(fderiv ℝ (ψ m) x).det| * Real.sqrt (gSeqMat k (ψ m x)).det := by
          have hd_g : (gSeqMat k (ψ m x)).det = Real.exp (2 * uFn k (ψ m x)) ^ 2 := by
            simp [gSeqMat]
          rw [hdet_H, flatPullbackMat_det, hd_g, fderiv_det_eq_jacMat_det hdiff,
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le,
              Real.sqrt_sq_eq_abs, mul_comm]
        simp only [smul_eq_mul, F_T, hgc_eq, hsqrt_eq]; ring
      rw [MeasureTheory.setIntegral_congr_fun (hS_meas m) hpt_id]
      have hS_sub_K : S m ⊆ Kc m := fun x hx => hVc_sub m hx.1.1
      -- Show integrand is integrable on `Kc m` (continuous on compact `Kc m`).
      have hint_K : IntegrableOn
          (fun x => |gaussCurv (H j (ec m)) x| ^ p * Real.sqrt (H j (ec m) x).det)
          (Kc m) volume := by
        refine ContinuousOn.integrableOn_compact (hKc_cp m) ?_
        intro x hx
        let e' := chartAt (Rn 2) ((f j).toEquiv ((ec m).symm x))
        have he' : e' ∈ atlas (Rn 2) T2 := chart_mem_atlas (Rn 2) _
        obtain ⟨hopen', hcd', hdet'⟩ := diffeo_chart_contDiffOn (f j) (hec m) he'
        let V' := (ec m).target ∩ (ec m).symm ⁻¹' ((f j).toEquiv ⁻¹' e'.source)
        have hxV' : x ∈ V' :=
          ⟨hKc_sub m hx, mem_chart_source (Rn 2) ((f j).toEquiv ((ec m).symm x))⟩
        have hEv_id :
            (fun z => |gaussCurv (H j (ec m)) z| ^ p * Real.sqrt (H j (ec m) z).det) =ᶠ[𝓝 x]
            (fun z => |(jacMat (e' ∘ (f j).toEquiv ∘ (ec m).symm) z).det| *
              F_T ((e' ∘ (f j).toEquiv ∘ (ec m).symm) z)) := by
          filter_upwards [hopen'.mem_nhds hxV'] with z hz
          let ψ' := e' ∘ (f j).toEquiv ∘ (ec m).symm
          have hH_eq : ∀ w ∈ V', H j (ec m) w =
              Real.exp (2 * uFn k (ψ' w)) • flatPullbackMat ψ' w := fun w hw =>
            pullbackMetricVal_gSeq_eq (f j) k (hec m) he' hw.1 hw.2
          have hRd_eq : riemannDown (H j (ec m)) z 0 1 0 1 =
              riemannDown (fun w =>
                Real.exp (2 * uFn k (ψ' w)) • flatPullbackMat ψ' w) z 0 1 0 1 := by
            let M1 := H j (ec m)
            let M2 := fun w => Real.exp (2 * uFn k (ψ' w)) • flatPullbackMat ψ' w
            have hchr_ev : ∀ a b c : Fin 2,
                (fun w => christoffel M1 w a b c) =ᶠ[𝓝 z] (fun w => christoffel M2 w a b c) := by
              intro a b c
              filter_upwards [hopen'.mem_nhds hz] with w hw
              unfold christoffel
              rw [show M1 w = M2 w from hH_eq w hw]
              congr 1
              refine Finset.sum_congr rfl fun s _ => ?_
              have hev_entry : ∀ u v, (fun y => M1 y u v) =ᶠ[𝓝 w] (fun y => M2 y u v) :=
                fun u v => by
                filter_upwards [hopen'.mem_nhds hw] with y hy; dsimp only [M1, M2]; rw [hH_eq y hy]
              simp only [pderivR, (hev_entry _ _).fderiv_eq]
            change riemannDown M1 z 0 1 0 1 = riemannDown M2 z 0 1 0 1
            unfold riemannDown riemannUp
            rw [show M1 z = M2 z from hH_eq z hz]
            refine Finset.sum_congr rfl fun e1 _ => ?_
            congr 1
            rw [pderivR, (hchr_ev 1 0 e1).fderiv_eq, pderivR, (hchr_ev 0 0 e1).fderiv_eq]
            simp only [pderivR, (hchr_ev _ _ _).eq_of_nhds]
          have hRd_conf := conformal_pullback_riemannDown hopen' hcd' (uFn_contDiff k) hdet' hz
          have hdet_H : (H j (ec m) z).det =
              Real.exp (2 * uFn k (ψ' z)) ^ 2 * (flatPullbackMat ψ' z).det := by
            rw [hH_eq z hz]; simp [Matrix.det_fin_two]
          have hgc_eq : gaussCurv (H j (ec m)) z = gaussCurv (gSeqMat k) (ψ' z) := by
            have hlap : pderivR (fun w => pderivR (uFn k) w 0) (ψ' z) 0 +
                pderivR (fun w => pderivR (uFn k) w 1) (ψ' z) 1 =
                -Real.sin (((k + 1 : ℕ) : ℝ) * (ψ' z) 0) := by simp [pderivR_pderivR_uFn]
            have hgc_rhs : gaussCurv (gSeqMat k) (ψ' z) =
                Real.exp (-2 * uFn k (ψ' z)) * Real.sin (((k + 1 : ℕ) : ℝ) * (ψ' z) 0) := by
              dsimp [gaussCurv]
              have hd : (gSeqMat k (ψ' z)).det = Real.exp (2 * uFn k (ψ' z)) ^ 2 := by
                simp [gSeqMat]
              have hrd : riemannDown (gSeqMat k) (ψ' z) 0 1 0 1 =
                  -Real.exp (2 * uFn k (ψ' z)) * Real.sin (((k + 1 : ℕ) : ℝ) * (ψ' z) 0) := by
                simp [riemannDown, gSeqMat, riemannUp_gSeqMat]
              rw [hrd, hd]
              have hexp_ne : Real.exp (2 * uFn k (ψ' z)) ≠ 0 := (Real.exp_pos _).ne'
              have hexp_neg : Real.exp (-2 * uFn k (ψ' z)) = (Real.exp (2 * uFn k (ψ' z)))⁻¹ := by
                rw [show -2 * uFn k (ψ' z) = -(2 * uFn k (ψ' z)) by ring, Real.exp_neg]
              rw [hexp_neg]; field_simp [hexp_ne]
            rw [hgc_rhs]
            dsimp [gaussCurv]
            rw [hRd_eq, hRd_conf, hlap, hdet_H]
            have hfl_ne : (flatPullbackMat ψ' z).det ≠ 0 := by
              rw [flatPullbackMat_det]; exact pow_ne_zero 2 (hdet' z hz)
            have hexp_ne : Real.exp (2 * uFn k (ψ' z)) ≠ 0 := (Real.exp_pos _).ne'
            have hexp_neg : Real.exp (-2 * uFn k (ψ' z)) = (Real.exp (2 * uFn k (ψ' z)))⁻¹ := by
              rw [show -2 * uFn k (ψ' z) = -(2 * uFn k (ψ' z)) by ring, Real.exp_neg]
            rw [hexp_neg]
            dsimp only [ψ'] at hfl_ne hexp_ne ⊢
            field_simp [hfl_ne, hexp_ne]
          have hsqrt_eq : Real.sqrt (H j (ec m) z).det =
              |(jacMat ψ' z).det| * Real.sqrt (gSeqMat k (ψ' z)).det := by
            have hd_g : (gSeqMat k (ψ' z)).det = Real.exp (2 * uFn k (ψ' z)) ^ 2 := by
              simp [gSeqMat]
            rw [hdet_H, flatPullbackMat_det, hd_g, Real.sqrt_mul (sq_nonneg _),
                Real.sqrt_sq (Real.exp_pos _).le, Real.sqrt_sq_eq_abs, mul_comm]
          dsimp [F_T]; rw [hgc_eq, hsqrt_eq]; dsimp [ψ']; ring
        have hψα : ∀ α,
            ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (e' ∘ (f j).toEquiv ∘ (ec m).symm) z α) V' :=
          fun α => by
            simpa [Function.comp_def] using
              (ContinuousLinearMap.proj (R := ℝ) α).contDiff.comp_contDiffOn hcd'
        have hdet_c :
            ContinuousOn (fun z => |(jacMat (e' ∘ (f j).toEquiv ∘ (ec m).symm) z).det|) V' := by
          refine ((((pderivR_contDiffOn (hψα 0) hopen' 0).continuousOn.mul
            (pderivR_contDiffOn (hψα 1) hopen' 1).continuousOn).sub
            ((pderivR_contDiffOn (hψα 0) hopen' 1).continuousOn.mul
            (pderivR_contDiffOn (hψα 1) hopen' 0).continuousOn)).abs).congr ?_
          intro z _
          simp only [Matrix.det_fin_two, Pi.sub_apply, Pi.mul_apply]
          rfl
        have hFT_cont : Continuous F_T := by
          have hpt_eq : ∀ y : Rn 2, F_T y =
              Real.exp ((2 - 2 * p) * uFn k y) * |Real.sin (((k + 1 : ℕ) : ℝ) * y 0)| ^ p := by
            intro y
            have hdet : (gSeqMat k y).det = Real.exp (2 * uFn k y) ^ 2 := by
              simp [gSeqMat]
            have hRd : riemannDown (gSeqMat k) y 0 1 0 1 =
                -Real.exp (2 * uFn k y) * Real.sin (((k + 1 : ℕ) : ℝ) * y 0) := by
              simp [riemannDown, gSeqMat, riemannUp_gSeqMat]
            have hgc : gaussCurv (gSeqMat k) y =
                Real.exp (-2 * uFn k y) * Real.sin (((k + 1 : ℕ) : ℝ) * y 0) := by
              dsimp [gaussCurv]; rw [hRd, hdet]
              have hexp_ne : Real.exp (2 * uFn k y) ≠ 0 := (Real.exp_pos _).ne'
              have hexp_neg : Real.exp (-2 * uFn k y) = (Real.exp (2 * uFn k y))⁻¹ := by
                rw [show -2 * uFn k y = -(2 * uFn k y) by ring, Real.exp_neg]
              rw [hexp_neg]; field_simp [hexp_ne]
            dsimp [F_T]
            rw [hgc, hdet, Real.sqrt_sq (Real.exp_pos _).le, abs_mul, abs_of_pos (Real.exp_pos _),
                Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _), ← Real.exp_mul]
            have : Real.exp (-2 * uFn k y * p) * |Real.sin (((k + 1 : ℕ) : ℝ) * y 0)| ^ p *
                Real.exp (2 * uFn k y) =
                (Real.exp (-2 * uFn k y * p) * Real.exp (2 * uFn k y)) *
                  |Real.sin (((k + 1 : ℕ) : ℝ) * y 0)| ^ p := by ring
            rw [this, ← Real.exp_add]; congr 2; ring
          rw [show F_T = _ from funext hpt_eq]
          exact (Real.continuous_exp.comp (continuous_const.mul (uFn_contDiff k).continuous)).mul
            (((Real.continuous_sin.comp (continuous_const.mul (continuous_apply 0))).abs).rpow_const
              fun _ => Or.inr (by linarith))
        have hprod_c := (hdet_c.mul (hFT_cont.comp_continuousOn hcd'.continuousOn)).continuousAt
          (hopen'.mem_nhds hxV')
        exact (hprod_c.congr hEv_id.symm).continuousWithinAt
      exact MeasureTheory.setIntegral_mono_set hint_K
        (Filter.Eventually.of_forall fun x =>
          mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.sqrt_nonneg _))
        hS_sub_K.eventuallyLE
    exact hsubadd.trans (Finset.sum_le_sum fun m _ => hcov_m m)
  -- Step 6: `c0 ≤ ∑_m ∫_{Kc m} ... → 0` gives `c0 ≤ 0`, contradicting `0 < c0`!
  have hsum_zero : Filter.Tendsto
      (fun j => ∑ m : Fin r, ∫ x in Kc m, |gaussCurv (H j (ec m)) x| ^ p *
        Real.sqrt (H j (ec m) x).det)
      Filter.atTop (nhds 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin r)) fun m _ => hchart_zero m
    simpa using this
  have hle0 : c0 ≤ 0 :=
    ge_of_tendsto hsum_zero (Filter.Eventually.of_forall fun j => (hQ0_lb j).trans (hQ0_ub j))
  linarith

theorem disproof_aux :
    ¬ (∀ (n : ℕ), 2 ≤ n →
      ∀ (Mseq : ℕ → Type)
        [∀ i, TopologicalSpace (Mseq i)] [∀ i, T2Space (Mseq i)]
        [∀ i, CompactSpace (Mseq i)] [∀ i, ConnectedSpace (Mseq i)]
        [∀ i, ChartedSpace (Rn n) (Mseq i)]
        [∀ i, IsManifold (modelWithCornersSelf ℝ (Rn n)) (⊤ : ℕ∞) (Mseq i)]
        (gseq : ∀ i, RiemannianMetric n (Mseq i))
        (K₀ D₀ V₀ : ℝ), 0 < K₀ → 0 < D₀ → 0 < V₀ →
        (∀ i, HasBoundedSecCurv n (Mseq i) (gseq i) K₀) →
        (∀ i, HasBoundedDiameter n (Mseq i) (gseq i) D₀) →
        (∀ i, HasVolumeLowerBound n (Mseq i) (gseq i) V₀) →
        ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
          (_ : CompactSpace M) (_ : ConnectedSpace M)
          (_ : ChartedSpace (Rn n) M)
          (_ : IsManifold (modelWithCornersSelf ℝ (Rn n)) (⊤ : ℕ∞) M)
          (g : LimitMetricC1 n M)
          (sub : ℕ → ℕ) (f : ∀ j, SmoothDiffeo n M (Mseq (sub j))),
          StrictMono sub ∧
          MetricConvergesC1 n M (fun j => pullbackMetricVal (f j) (gseq (sub j))) g ∧
          ∃ (p : ℝ)
            (R : OpenPartialHomeomorph M (Rn n) → Rn n → Fin n → Fin n → Fin n → Fin n → ℝ),
            1 ≤ p ∧
            CurvatureConvergesStrongLp n M
              (fun j => pullbackMetricVal (f j) (gseq (sub j))) R p) := by
  intro hMain
  obtain ⟨M, _, _, _, _, _, _, g, sub, f, hsub, hC1, p, R, hp, hLp⟩ :=
    hMain 2 le_rfl (fun _ => T2) gSeq (Real.exp 2) (Real.exp 1 * (4 * Real.pi)) 1
      (Real.exp_pos 2) (by positivity) zero_lt_one
      hasBoundedSecCurv_gSeq hasBoundedDiameter_gSeq hasVolumeLowerBound_gSeq
  exact not_strong_convergence M g sub f hsub hC1 p hp R hLp

end MO336143Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336143.main) :=
  MO336143Disproof.disproof_aux
