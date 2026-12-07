import OMAStatements.S_mo_354948
import Mathlib

/-!
# MathOverflow 354948: no L² weak solution for a degenerate wave equation

Write `a = coeff` and `f = forcing`. Suppose `ut, ux ∈ L²` solve the weak equation. Test it with
`φ(x, y) = ψ_δ(x) η_R(y)`, where:

* `ψ_δ` is a smooth cutoff equal to `1` on `[2δ, 1 - 2δ]`, supported in `[δ, 1 - δ]`, with `|ψ_δ'| ≲ 1/δ`;
* `η_R(y) = s(2 - y²/R²)`, where `s` is the smooth step; it equals `1` on `[-R, R]` and has `|η_R'| ≲ 1/R`.

For `δ ≤ 1/8` and `R ≥ 1`, `φ = 1` on the support of `f`, so `∫ f φ = |box| = 1/4`. Hence
`∫ a ut ψ_δ' η_R - ∫ a ux ψ_δ η_R' = 1/4`.

* `ψ_δ'` lives where `x ∈ [δ, 2δ] ∪ [1 - 2δ, 1 - δ]`, and there `a ≤ 4δ² e^{-y²}`. So the first term
  is at most `8Mδ ∫ e^{-y²}|ut|`, which is `O(δ)` because `e^{-y²} ∈ L²`.
* `a·ux ∈ L¹` (as `a ∈ L²`), so the second term is `O(1/R)`.

Choosing `δ` small and `R` large gives `1/4 < 1/4`.

The statement in this batch writes `ContDiff ℝ (⊤ : ℕ∞) φ` (smooth test functions). The bare `⊤` in
the previous version meant `ω` (analytic), and an analytic compactly supported test function is
zero, which made the statement false for a trivial reason.
-/
namespace OMA.M354948

open MeasureTheory Set Filter Real OMA.S_mo_354948
open scoped Topology

local notation "μD" => (volume.restrict Domain : Measure Plane)

/-! ## The smooth step -/

lemma sm_hasDeriv (u : ℝ) : HasDerivAt smoothTransition (deriv smoothTransition u) u :=
  ((smoothTransition.contDiff (n := 1)).differentiable (by simp) u).hasDerivAt

lemma sm_deriv_zero {u : ℝ} (hu : u ∉ Icc (0 : ℝ) 1) : deriv smoothTransition u = 0 := by
  simp only [mem_Icc, not_and_or, not_le] at hu
  rcases hu with h | h
  · have : smoothTransition =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with v hv
      exact smoothTransition.zero_of_nonpos (le_of_lt hv)
    rw [this.deriv_eq, deriv_const]
  · have : smoothTransition =ᶠ[𝓝 u] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h] with v hv
      exact smoothTransition.one_of_one_le (le_of_lt hv)
    rw [this.deriv_eq, deriv_const]

lemma sm_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ u, |deriv smoothTransition u| ≤ M := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv (by exact_mod_cast le_rfl)
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun u => ?_⟩
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · have := hM u hu
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · rw [sm_deriv_zero hu, abs_zero]; exact le_max_right _ _

/-! ## The cutoff in `x` -/

noncomputable def psi (δ x : ℝ) : ℝ :=
  smoothTransition ((x - δ) / δ) * smoothTransition ((1 - δ - x) / δ)

noncomputable def psi' (δ x : ℝ) : ℝ :=
  deriv smoothTransition ((x - δ) / δ) * (1 / δ) * smoothTransition ((1 - δ - x) / δ) +
    smoothTransition ((x - δ) / δ) * (deriv smoothTransition ((1 - δ - x) / δ) * (-1 / δ))

lemma psi_hasDeriv (δ x : ℝ) : HasDerivAt (psi δ) (psi' δ x) x := by
  have h1 : HasDerivAt (fun x => (x - δ) / δ) (1 / δ) x :=
    ((hasDerivAt_id x).sub_const δ).div_const δ
  have h2 : HasDerivAt (fun x => (1 - δ - x) / δ) (-1 / δ) x :=
    ((hasDerivAt_id x).const_sub (1 - δ)).div_const δ
  exact ((sm_hasDeriv _).comp x h1).mul ((sm_hasDeriv _).comp x h2)

lemma psi_contDiff (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (psi δ) := by
  unfold psi
  exact (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul
    (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ))

lemma psi_zero_left {δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ δ) : psi δ x = 0 := by
  unfold psi
  rw [smoothTransition.zero_of_nonpos (x := (x - δ) / δ) (by rw [div_le_iff₀ hδ]; linarith),
    zero_mul]

lemma psi_zero_right {δ x : ℝ} (hδ : 0 < δ) (hx : 1 - δ ≤ x) : psi δ x = 0 := by
  unfold psi
  rw [smoothTransition.zero_of_nonpos (x := (1 - δ - x) / δ) (by rw [div_le_iff₀ hδ]; linarith),
    mul_zero]

lemma psi_one {δ x : ℝ} (hδ : 0 < δ) (h1 : 2 * δ ≤ x) (h2 : x ≤ 1 - 2 * δ) : psi δ x = 1 := by
  unfold psi
  rw [smoothTransition.one_of_one_le (x := (x - δ) / δ) (by rw [le_div_iff₀ hδ]; linarith),
    smoothTransition.one_of_one_le (x := (1 - δ - x) / δ) (by rw [le_div_iff₀ hδ]; linarith),
    one_mul]

lemma psi_abs_le (δ x : ℝ) : |psi δ x| ≤ 1 := by
  unfold psi
  rw [abs_of_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))]
  exact mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
    (smoothTransition.le_one _)

lemma key1 {δ M : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hM : ∀ u, |deriv smoothTransition u| ≤ M) (x y : ℝ) :
    |coeff (x, y)| * |deriv smoothTransition ((x - δ) / δ)| ≤ 4 * δ ^ 2 * exp (-(y ^ 2)) * M := by
  have e := exp_pos (-(y ^ 2))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  by_cases hu : (x - δ) / δ ∈ Icc (0 : ℝ) 1
  · have h1 : δ ≤ x := by have := hu.1; rw [le_div_iff₀ hδ] at this; linarith
    have h2 : x ≤ 2 * δ := by have := hu.2; rw [div_le_iff₀ hδ] at this; linarith
    have hx1 : x ≠ 1 := by intro h; linarith
    have hc : coeff (x, y) = x ^ 2 * (x - 1) ^ 2 * exp (-(y ^ 2)) := by simp [coeff, hx1]
    have hcb : |coeff (x, y)| ≤ 4 * δ ^ 2 * exp (-(y ^ 2)) := by
      rw [hc, abs_of_nonneg (by positivity)]
      have a1 : x ^ 2 ≤ 4 * δ ^ 2 := by nlinarith
      have a2 : (x - 1) ^ 2 ≤ 1 := by nlinarith
      have : x ^ 2 * (x - 1) ^ 2 ≤ 4 * δ ^ 2 :=
        calc x ^ 2 * (x - 1) ^ 2 ≤ 4 * δ ^ 2 * 1 :=
              mul_le_mul a1 a2 (sq_nonneg _) (by positivity)
          _ = 4 * δ ^ 2 := mul_one _
      exact mul_le_mul_of_nonneg_right this e.le
    exact mul_le_mul hcb (hM _) (abs_nonneg _) (by positivity)
  · rw [sm_deriv_zero hu, abs_zero, mul_zero]; positivity

lemma key2 {δ M : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hM : ∀ u, |deriv smoothTransition u| ≤ M) (x y : ℝ) :
    |coeff (x, y)| * |deriv smoothTransition ((1 - δ - x) / δ)| ≤
      4 * δ ^ 2 * exp (-(y ^ 2)) * M := by
  have e := exp_pos (-(y ^ 2))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  by_cases hu : (1 - δ - x) / δ ∈ Icc (0 : ℝ) 1
  · have h1 : x ≤ 1 - δ := by have := hu.1; rw [le_div_iff₀ hδ] at this; linarith
    have h2 : 1 - 2 * δ ≤ x := by have := hu.2; rw [div_le_iff₀ hδ] at this; linarith
    have hx1 : x ≠ 1 := by intro h; linarith
    have hc : coeff (x, y) = x ^ 2 * (x - 1) ^ 2 * exp (-(y ^ 2)) := by simp [coeff, hx1]
    have hcb : |coeff (x, y)| ≤ 4 * δ ^ 2 * exp (-(y ^ 2)) := by
      rw [hc, abs_of_nonneg (by positivity)]
      have a1 : x ^ 2 ≤ 1 := by nlinarith
      have a2 : (x - 1) ^ 2 ≤ 4 * δ ^ 2 := by nlinarith
      have : x ^ 2 * (x - 1) ^ 2 ≤ 4 * δ ^ 2 :=
        calc x ^ 2 * (x - 1) ^ 2 ≤ 1 * (4 * δ ^ 2) :=
              mul_le_mul a1 a2 (sq_nonneg _) zero_le_one
          _ = 4 * δ ^ 2 := one_mul _
      exact mul_le_mul_of_nonneg_right this e.le
    exact mul_le_mul hcb (hM _) (abs_nonneg _) (by positivity)
  · rw [sm_deriv_zero hu, abs_zero, mul_zero]; positivity

lemma psi'_bound {δ M : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hM : ∀ u, |deriv smoothTransition u| ≤ M) (x y : ℝ) :
    |coeff (x, y) * psi' δ x| ≤ 8 * M * δ * exp (-(y ^ 2)) := by
  have k1 := key1 hδ hδ8 hM x y
  have k2 := key2 hδ hδ8 hM x y
  set P := |deriv smoothTransition ((x - δ) / δ)|
  set Q := |deriv smoothTransition ((1 - δ - x) / δ)|
  have hP : 0 ≤ P := abs_nonneg _
  have hQ : 0 ≤ Q := abs_nonneg _
  have hB : |smoothTransition ((1 - δ - x) / δ)| ≤ 1 :=
    abs_le.2 ⟨by linarith [smoothTransition.nonneg ((1 - δ - x) / δ)], smoothTransition.le_one _⟩
  have hC : |smoothTransition ((x - δ) / δ)| ≤ 1 :=
    abs_le.2 ⟨by linarith [smoothTransition.nonneg ((x - δ) / δ)], smoothTransition.le_one _⟩
  have htri : |psi' δ x| ≤ P / δ + Q / δ := by
    unfold psi'
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_div, abs_one, abs_neg, abs_one,
      abs_of_pos hδ]
    have i1 : P * (1 / δ) * |smoothTransition ((1 - δ - x) / δ)| ≤ P / δ := by
      rw [div_eq_mul_one_div P δ]
      exact mul_le_of_le_one_right (by positivity) hB
    have i2 : |smoothTransition ((x - δ) / δ)| * (Q * (1 / δ)) ≤ Q / δ := by
      rw [div_eq_mul_one_div Q δ]
      exact mul_le_of_le_one_left (by positivity) hC
    linarith
  rw [abs_mul]
  calc |coeff (x, y)| * |psi' δ x| ≤ |coeff (x, y)| * (P / δ + Q / δ) :=
        mul_le_mul_of_nonneg_left htri (abs_nonneg _)
    _ = (|coeff (x, y)| * P + |coeff (x, y)| * Q) / δ := by ring
    _ ≤ (4 * δ ^ 2 * exp (-(y ^ 2)) * M + 4 * δ ^ 2 * exp (-(y ^ 2)) * M) / δ := by
        gcongr
    _ = 8 * M * δ * exp (-(y ^ 2)) := by field_simp; ring

/-! ## The cutoff in `y` -/

noncomputable def eta (R y : ℝ) : ℝ := smoothTransition (2 - y ^ 2 / R ^ 2)

noncomputable def eta' (R y : ℝ) : ℝ :=
  deriv smoothTransition (2 - y ^ 2 / R ^ 2) * (-(2 * y / R ^ 2))

lemma eta_hasDeriv (R y : ℝ) : HasDerivAt (eta R) (eta' R y) y := by
  have h : HasDerivAt (fun y : ℝ => 2 - y ^ 2 / R ^ 2) (-(2 * y / R ^ 2)) y := by
    exact (((hasDerivAt_pow 2 y).div_const (R ^ 2)).const_sub 2).congr_deriv (by norm_num)
  exact (sm_hasDeriv _).comp y h

lemma eta_contDiff (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (eta R) := by
  unfold eta
  exact smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_id.pow 2).div_const _))

lemma eta_zero {R y : ℝ} (hR : 0 < R) (hy : 2 * R ^ 2 ≤ y ^ 2) : eta R y = 0 := by
  unfold eta
  apply smoothTransition.zero_of_nonpos
  rw [sub_nonpos, le_div_iff₀ (by positivity)]
  linarith

lemma eta_one {R y : ℝ} (hR : 0 < R) (hy : y ^ 2 ≤ R ^ 2) : eta R y = 1 := by
  unfold eta
  apply smoothTransition.one_of_one_le
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  linarith

lemma eta_abs_le (R y : ℝ) : |eta R y| ≤ 1 := by
  unfold eta
  rw [abs_of_nonneg (smoothTransition.nonneg _)]
  exact smoothTransition.le_one _

lemma eta'_bound {R M : ℝ} (hR : 0 < R) (hM : ∀ u, |deriv smoothTransition u| ≤ M) (y : ℝ) :
    |eta' R y| ≤ 4 * M / R := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  unfold eta'
  by_cases hw : 2 - y ^ 2 / R ^ 2 ∈ Icc (0 : ℝ) 1
  · have h1 : y ^ 2 ≤ 2 * R ^ 2 := by
      have := hw.1
      rw [sub_nonneg, div_le_iff₀ (by positivity)] at this
      linarith
    have h2 : |y| ≤ 2 * R := by nlinarith [abs_nonneg y, sq_abs y]
    rw [abs_mul, abs_neg, abs_div, abs_mul, abs_two, abs_of_pos (by positivity : (0 : ℝ) < R ^ 2)]
    calc |deriv smoothTransition (2 - y ^ 2 / R ^ 2)| * (2 * |y| / R ^ 2)
        ≤ M * (2 * (2 * R) / R ^ 2) := by
          gcongr
          exact hM _
      _ = 4 * M / R := by field_simp; ring
  · rw [sm_deriv_zero hw, zero_mul, abs_zero]; positivity

/-! ## The test function -/

noncomputable def phi (δ R : ℝ) (z : Plane) : ℝ := psi δ z.1 * eta R z.2

lemma phi_contDiff (δ R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (phi δ R) :=
  ((psi_contDiff δ).comp contDiff_fst).mul ((eta_contDiff R).comp contDiff_snd)

lemma phi_fderiv (δ R : ℝ) (z : Plane) :
    fderiv ℝ (phi δ R) z (1, 0) = psi' δ z.1 * eta R z.2 ∧
    fderiv ℝ (phi δ R) z (0, 1) = psi δ z.1 * eta' R z.2 := by
  have h1 : HasFDerivAt (fun z : Plane => psi δ z.1)
      (psi' δ z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (psi_hasDeriv δ z.1).comp_hasFDerivAt z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : Plane => eta R z.2)
      (eta' R z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (eta_hasDeriv R z.2).comp_hasFDerivAt z hasFDerivAt_snd
  have h := h1.mul h2
  rw [show phi δ R = (fun z : Plane => psi δ z.1) * (fun z : Plane => eta R z.2) from rfl, h.fderiv]
  constructor <;> simp <;> ring

lemma phi_compact {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) : HasCompactSupport (phi δ R) := by
  apply HasCompactSupport.intro
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-(2 * R)) (2 * R)))
  intro z hz
  simp only [mem_prod, mem_Icc, not_and_or, not_le] at hz
  unfold phi
  rcases hz with (h | h) | (h | h)
  · rw [psi_zero_left hδ (by linarith : z.1 ≤ δ), zero_mul]
  · rw [psi_zero_right hδ (by linarith : 1 - δ ≤ z.1), zero_mul]
  · rw [eta_zero hR (by nlinarith : 2 * R ^ 2 ≤ z.2 ^ 2), mul_zero]
  · rw [eta_zero hR (by nlinarith : 2 * R ^ 2 ≤ z.2 ^ 2), mul_zero]

lemma phi_tsupport {δ R : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) : tsupport (phi δ R) ⊆ Domain := by
  have hs : Function.support (phi δ R) ⊆ Icc δ (1 - δ) ×ˢ (univ : Set ℝ) := by
    intro z hz
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · by_contra h
      push_neg at h
      exact hz (by unfold phi; rw [psi_zero_left hδ h.le, zero_mul])
    · by_contra h
      push_neg at h
      exact hz (by unfold phi; rw [psi_zero_right hδ h.le, zero_mul])
  refine (closure_minimal hs (isClosed_Icc.prod isClosed_univ)).trans ?_
  rintro z ⟨⟨h1, h2⟩, -⟩
  exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩

/-! ## Data of the problem -/

lemma measDomain : MeasurableSet Domain := measurableSet_Ioo.prod MeasurableSet.univ

lemma measBox : MeasurableSet (Ioo (1 / 4 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1) :=
  measurableSet_Ioo.prod measurableSet_Ioo

lemma coeff_pos : ∀ z ∈ Domain, 0 < coeff z := by
  intro z hz
  obtain ⟨⟨h0, h2⟩, -⟩ := hz
  unfold coeff
  refine mul_pos ?_ (exp_pos _)
  split_ifs with h
  · norm_num
  · have : z.1 - 1 ≠ 0 := sub_ne_zero.2 h
    exact mul_pos (by positivity) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 this)))

lemma coeff_meas : Measurable coeff := by
  unfold coeff
  refine Measurable.mul ?_ (by fun_prop)
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) (by fun_prop)
    (by fun_prop)

lemma gauss_memLp : MemLp (fun z : Plane => exp (-(z.2 ^ 2))) 2 μD := by
  have hm : Continuous (fun z : Plane => exp (-(z.2 ^ 2))) := by fun_prop
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have e : (fun z : Plane => exp (-(z.2 ^ 2)) ^ 2) =
      fun z => (fun _ : ℝ => (1 : ℝ)) z.1 * (fun y : ℝ => exp (-2 * y ^ 2)) z.2 := by
    funext z
    rw [← exp_nat_mul, one_mul]
    congr 1
    push_cast
    ring
  rw [e]
  have hD : (volume.restrict Domain : Measure Plane) =
      (volume.restrict (Ioo (0 : ℝ) 2)).prod (volume.restrict (univ : Set ℝ)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  rw [hD, Measure.restrict_univ]
  exact (integrable_const (1 : ℝ)).mul_prod (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2))

lemma coeff_le (z : Plane) (hz : z ∈ Domain) : |coeff z| ≤ 4 * exp (-(z.2 ^ 2)) := by
  obtain ⟨⟨h0, h2⟩, -⟩ := hz
  have e := exp_pos (-(z.2 ^ 2))
  unfold coeff
  rw [abs_mul, abs_of_pos e]
  apply mul_le_mul_of_nonneg_right _ e.le
  split_ifs
  · norm_num
  · rw [abs_of_nonneg (by positivity)]
    have ha : z.1 ^ 2 ≤ 4 := by nlinarith
    have hb : (z.1 - 1) ^ 2 ≤ 1 := by nlinarith
    calc z.1 ^ 2 * (z.1 - 1) ^ 2 ≤ 4 * (z.1 - 1) ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
      _ ≤ 4 := by linarith

lemma coeff_memLp : MemLp coeff 2 μD := by
  refine (gauss_memLp.const_mul 4).of_le coeff_meas.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measDomain fun z hz => ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 4 * exp (-(z.2 ^ 2)))]
  exact coeff_le z hz

lemma box_finite : μD (Ioo (1 / 4 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1) ≠ ⊤ :=
  ne_top_of_le_ne_top
    ((Metric.isBounded_Ioo _ _).prod (Metric.isBounded_Ioo _ _)).measure_lt_top.ne
    (Measure.restrict_apply_le _ _)

lemma forcing_memLp' (p : ENNReal) : MemLp forcing p μD := by
  unfold forcing
  exact memLp_indicator_const p measBox (1 : ℝ) (Or.inr box_finite)

lemma forcing_compact : HasCompactSupport forcing := by
  unfold forcing
  apply HasCompactSupport.intro
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (1 / 4 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) 1))
  intro z hz
  apply indicator_of_notMem
  rintro ⟨h1, h2⟩
  exact hz ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩

lemma forcing_integral : ∫ z, forcing z ∂μD = 1 / 4 := by
  unfold forcing
  rw [integral_indicator measBox, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply measBox]
  have hsub : (Ioo (1 / 4 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1) ∩ Domain =
      Ioo (1 / 4 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1 := by
    apply inter_eq_left.2
    rintro z ⟨⟨h1, h2⟩, -⟩
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  rw [hsub, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  norm_num

lemma forcing_mul {δ R : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hR1 : 1 ≤ R) (z : Plane) :
    forcing z * phi δ R z = forcing z := by
  unfold forcing
  by_cases hz : z ∈ Ioo (1 / 4 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hz]
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
    unfold phi
    rw [psi_one hδ (by linarith) (by linarith), eta_one (by linarith) (by nlinarith)]
    norm_num
  · rw [indicator_of_notMem hz, zero_mul]

/-! ## No weak solution -/

lemma no_solution (ut ux : Plane → ℝ) (hut : MemLp ut 2 μD) (hux : MemLp ux 2 μD)
    (hw : ∀ φ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Domain →
      (∫ z, coeff z * (-ut z * (fderiv ℝ φ z) (1, 0) + ux z * (fderiv ℝ φ z) (0, 1)) +
        forcing z * φ z ∂μD) = 0) : False := by
  obtain ⟨M, hM0, hM⟩ := sm_deriv_bound
  have hA : Integrable (fun z => coeff z * ut z) μD := coeff_memLp.integrable_mul hut
  have hB : Integrable (fun z => coeff z * ux z) μD := coeff_memLp.integrable_mul hux
  have hG : Integrable (fun z : Plane => exp (-(z.2 ^ 2)) * ‖ut z‖) μD :=
    gauss_memLp.integrable_mul hut.norm
  have hf : Integrable forcing μD := memLp_one_iff_integrable.1 (forcing_memLp' 1)
  set P := ∫ z, exp (-(z.2 ^ 2)) * ‖ut z‖ ∂μD with hPdef
  set Q := ∫ z, ‖coeff z * ux z‖ ∂μD with hQdef
  have hP : 0 ≤ P := integral_nonneg fun z => by positivity
  have hQ : 0 ≤ Q := integral_nonneg fun z => norm_nonneg _
  have hMP : 0 ≤ M * P := mul_nonneg hM0 hP
  have hMQ : 0 ≤ M * Q := mul_nonneg hM0 hQ
  set δ : ℝ := 1 / (8 * (1 + 8 * M * P)) with hδdef
  set R : ℝ := 8 * (1 + 4 * M * Q) with hRdef
  have hD : 0 < 8 * (1 + 8 * M * P) := by nlinarith
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδD : δ * (8 * (1 + 8 * M * P)) = 1 := by rw [hδdef]; field_simp
  have hδ8 : δ ≤ 1 / 8 := by nlinarith
  have hR1 : 1 ≤ R := by nlinarith
  have hR : 0 < R := by linarith
  have h := hw (phi δ R) (phi_contDiff δ R) (phi_compact hδ hR) (phi_tsupport hδ hδ8)
  -- the two directional derivatives
  have hXc : Continuous fun z => fderiv ℝ (phi δ R) z (1, 0) :=
    ((phi_contDiff δ R).continuous_fderiv (by simp)).clm_apply continuous_const
  have hYc : Continuous fun z => fderiv ℝ (phi δ R) z (0, 1) :=
    ((phi_contDiff δ R).continuous_fderiv (by simp)).clm_apply continuous_const
  have hb1 : ∀ᵐ z ∂μD, ‖coeff z * ut z * fderiv ℝ (phi δ R) z (1, 0)‖ ≤
      8 * M * δ * (exp (-(z.2 ^ 2)) * ‖ut z‖) := by
    refine ae_restrict_of_forall_mem measDomain fun z hz => ?_
    rw [(phi_fderiv δ R z).1, Real.norm_eq_abs, Real.norm_eq_abs,
      show coeff z * ut z * (psi' δ z.1 * eta R z.2) = (coeff z * psi' δ z.1) * eta R z.2 * ut z
        by ring, abs_mul, abs_mul]
    have h1 : |coeff z * psi' δ z.1| ≤ 8 * M * δ * exp (-(z.2 ^ 2)) :=
      psi'_bound hδ hδ8 hM z.1 z.2
    have h2 := eta_abs_le R z.2
    calc |coeff z * psi' δ z.1| * |eta R z.2| * |ut z|
        ≤ 8 * M * δ * exp (-(z.2 ^ 2)) * 1 * |ut z| := by gcongr
      _ = _ := by ring
  have hb2 : ∀ᵐ z ∂μD, ‖coeff z * ux z * fderiv ℝ (phi δ R) z (0, 1)‖ ≤
      4 * M / R * ‖coeff z * ux z‖ := by
    refine ae_of_all _ fun z => ?_
    rw [(phi_fderiv δ R z).2, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul (coeff z * ux z),
      abs_mul (psi δ z.1)]
    have h1 := psi_abs_le δ z.1
    have h2 := eta'_bound hR hM z.2
    calc |coeff z * ux z| * (|psi δ z.1| * |eta' R z.2|) ≤ |coeff z * ux z| * (1 * (4 * M / R)) := by
          gcongr
      _ = _ := by ring
  have hF1 : Integrable (fun z => coeff z * ut z * fderiv ℝ (phi δ R) z (1, 0)) μD :=
    Integrable.mono' (hG.const_mul (8 * M * δ))
      (hA.aestronglyMeasurable.mul hXc.aestronglyMeasurable) hb1
  have hF2 : Integrable (fun z => coeff z * ux z * fderiv ℝ (phi δ R) z (0, 1)) μD :=
    Integrable.mono' (hB.norm.const_mul (4 * M / R))
      (hB.aestronglyMeasurable.mul hYc.aestronglyMeasurable) hb2
  have hfun : (fun z => coeff z * (-ut z * (fderiv ℝ (phi δ R) z) (1, 0) +
        ux z * (fderiv ℝ (phi δ R) z) (0, 1)) + forcing z * phi δ R z) =
      fun z => -(coeff z * ut z * fderiv ℝ (phi δ R) z (1, 0)) +
        coeff z * ux z * fderiv ℝ (phi δ R) z (0, 1) + forcing z := by
    funext z
    rw [forcing_mul hδ hδ8 hR1 z]
    ring
  have e3 : ∫ z, (-(coeff z * ut z * fderiv ℝ (phi δ R) z (1, 0)) +
        coeff z * ux z * fderiv ℝ (phi δ R) z (0, 1) + forcing z) ∂μD =
      -(∫ z, coeff z * ut z * fderiv ℝ (phi δ R) z (1, 0) ∂μD) +
        (∫ z, coeff z * ux z * fderiv ℝ (phi δ R) z (0, 1) ∂μD) + 1 / 4 := by
    rw [integral_add, integral_add, integral_neg, forcing_integral]
    all_goals first | exact hF1.neg | exact hF2 | exact hF1.neg.add hF2 | exact hf
  rw [hfun, e3] at h
  set I1 := ∫ z, coeff z * ut z * fderiv ℝ (phi δ R) z (1, 0) ∂μD
  set I2 := ∫ z, coeff z * ux z * fderiv ℝ (phi δ R) z (0, 1) ∂μD
  have e1 : |I1| ≤ 8 * M * δ * P := by
    have := norm_integral_le_of_norm_le (hG.const_mul (8 * M * δ)) hb1
    rw [integral_const_mul, Real.norm_eq_abs] at this
    exact this
  have e2 : |I2| ≤ 4 * M / R * Q := by
    have := norm_integral_le_of_norm_le (hB.norm.const_mul (4 * M / R)) hb2
    rw [integral_const_mul, Real.norm_eq_abs] at this
    exact this
  have s1 : 8 * M * δ * P < 1 / 8 := by nlinarith
  have s2 : 4 * M / R * Q < 1 / 8 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hR]
    nlinarith
  linarith [le_abs_self I1, neg_le_abs I2]

theorem main_proof : type_of% @OMA.S_mo_354948.main := by
  intro μ
  refine ⟨coeff_pos, coeff_memLp, forcing_memLp' 2, forcing_compact, ?_⟩
  rintro ⟨ut, ux, hut, hux, hw⟩
  exact no_solution ut ux hut hux hw

end OMA.M354948

theorem OMA.solution : type_of% @OMA.S_mo_354948.main := OMA.M354948.main_proof
