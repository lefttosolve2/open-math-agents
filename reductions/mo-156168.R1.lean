import OMAStatements.S_mo_156168

-- Credit: @para1lel

/-!
The upper bound follows from Cauchy–Schwarz and the two coordinate derivatives.
For the lower bound, a bounded right inverse of the divergence on smooth, compactly
supported data supplies admissible test fields. A separate density hypothesis passes
from those smooth data to all mean-zero square-integrable functions on the square.
The right-inverse input is the usual Bogovskii estimate on a star-shaped domain.
-/

namespace OMA.R_mo_156168_R1

open MeasureTheory OMA.S_mo_156168

private noncomputable abbrev squareMeasure : Measure E := volume.restrict S

private theorem l2_nonneg (v : E → ℝ) : 0 ≤ l2Norm v := Real.sqrt_nonneg _

private theorem integral_sq (v : E → ℝ) :
    (∫ x, (v x)^2 ∂squareMeasure) = l2Norm v ^ 2 :=
  (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm

private theorem cauchy_schwarz {v w : E → ℝ}
    (hv : MemLp v 2 squareMeasure) (hw : MemLp w 2 squareMeasure) :
    |∫ x, v x * w x ∂squareMeasure| ≤ l2Norm v * l2Norm w := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := squareMeasure) (f := v) (g := w)
    Real.HolderConjugate.two_two (by simpa using hv) (by simpa using hw)
  apply (abs_integral_le_integral_abs (f := fun x => v x * w x)).trans
  simpa only [abs_mul, Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow,
    l2Norm, squareMeasure] using h

private theorem partial_continuous {φ : E → E} (hφ : φ ∈ testFields) (i : Fin 2) :
    Continuous (partialDeriv φ i) := by
  unfold partialDeriv
  exact (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem partial_compact {φ : E → E} (hφ : φ ∈ testFields) (i : Fin 2) :
    HasCompactSupport (partialDeriv φ i) :=
  (hφ.2.1.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] E => L (EuclideanSpace.single i 1)) (by simp)

private theorem divergence_continuous {φ : E → E} (hφ : φ ∈ testFields) :
    Continuous (div φ) := by
  unfold div
  exact continuous_finsetSum _ fun i _ =>
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp (partial_continuous hφ i)

private theorem divergence_memLp {φ : E → E} (hφ : φ ∈ testFields) :
    MemLp (div φ) 2 squareMeasure := by
  apply (divergence_continuous hφ).memLp_of_hasCompactSupport
  refine (hφ.2.1.fderiv ℝ).mono ?_
  intro x hx
  by_contra hz
  exact hx (by simp [div, partialDeriv, Function.notMem_support.mp hz])

private theorem divergence_bound {φ : E → E} (hφ : φ ∈ testFields) :
    l2Norm (div φ) ≤ 2 * h1Norm φ := by
  let energy : E → ℝ := fun x => ‖φ x‖ ^ 2 + ∑ i, ‖partialDeriv φ i x‖ ^ 2
  have hcomp (f : E → E) (hf : HasCompactSupport f) :
      HasCompactSupport (fun x => ‖f x‖ ^ 2) :=
    hf.comp_left (g := fun y : E => ‖y‖ ^ 2) (by simp)
  have henergy : Integrable energy squareMeasure := by
    have hi (f : E → E) (hc : Continuous f) (hs : HasCompactSupport f) :
        Integrable (fun x => ‖f x‖ ^ 2) squareMeasure :=
      (hc.norm.pow 2).integrable_of_hasCompactSupport (hcomp f hs)
    have h₀ := hi φ hφ.1.continuous hφ.2.1
    have h₁ := hi _ (partial_continuous hφ 0) (partial_compact hφ 0)
    have h₂ := hi _ (partial_continuous hφ 1) (partial_compact hφ 1)
    have hs := h₀.add (h₁.add h₂)
    change Integrable (fun x => ‖φ x‖ ^ 2 +
      (‖partialDeriv φ 0 x‖ ^ 2 + ‖partialDeriv φ 1 x‖ ^ 2)) squareMeasure at hs
    simpa only [energy, Fin.sum_univ_two] using hs
  have hpoint (x : E) : div φ x ^ 2 ≤ 4 * energy x := by
    have hcoord (i : Fin 2) : (partialDeriv φ i x i) ^ 2 ≤ ‖partialDeriv φ i x‖ ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (partialDeriv φ i x) i) 2
    simp only [div, energy, Fin.sum_univ_two]
    nlinarith [hcoord 0, hcoord 1, sq_nonneg (partialDeriv φ 0 x 0 - partialDeriv φ 1 x 1),
      sq_nonneg ‖φ x‖, sq_nonneg ‖partialDeriv φ 0 x‖, sq_nonneg ‖partialDeriv φ 1 x‖]
  have hib := integral_mono (divergence_memLp hφ).integrable_sq (henergy.const_mul 4) hpoint
  rw [integral_const_mul, integral_sq] at hib
  have henergy₀ : 0 ≤ ∫ x, energy x ∂squareMeasure :=
    integral_nonneg fun x => add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have heq : h1Norm φ ^ 2 = ∫ x, energy x ∂squareMeasure := Real.sq_sqrt henergy₀
  rw [← heq] at hib
  have hn : 0 ≤ h1Norm φ := Real.sqrt_nonneg _
  nlinarith [l2_nonneg (div φ), mul_nonneg (l2_nonneg (div φ)) hn]

private theorem test_smul {φ : E → E} (hφ : φ ∈ testFields) (a : ℝ) :
    (fun x => a • φ x) ∈ testFields :=
  ⟨hφ.1.const_smul a, hφ.2.1.smul_left (f := fun _ => a),
    (tsupport_smul_subset_right (fun _ => a) φ).trans hφ.2.2⟩

private theorem partial_smul {φ : E → E} (hφ : φ ∈ testFields) (a : ℝ) (i : Fin 2) (x : E) :
    partialDeriv (fun y => a • φ y) i x = a • partialDeriv φ i x := by
  unfold partialDeriv
  have h := fderiv_const_smul (hφ.1.differentiable (by norm_num) x) a
  exact congrArg (fun L : E →L[ℝ] E => L (EuclideanSpace.single i 1)) h

private theorem divergence_smul {φ : E → E} (hφ : φ ∈ testFields) (a : ℝ) (x : E) :
    div (fun y => a • φ y) x = a * div φ x := by
  simp only [div, partial_smul hφ, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]

private theorem h1_smul {φ : E → E} (hφ : φ ∈ testFields) (a : ℝ) :
    h1Norm (fun x => a • φ x) = |a| * h1Norm φ := by
  unfold h1Norm
  simp_rw [partial_smul hφ, norm_smul, Real.norm_eq_abs, mul_pow, ← Finset.mul_sum, ← mul_add]
  rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

private theorem test_value_le {v : E → ℝ} (hv : MemLp v 2 squareMeasure)
    {φ : E → E} (hφ : φ ∈ testFields) (hφ₁ : h1Norm φ ≤ 1) :
    -(∫ x, v x * div φ x ∂squareMeasure) ≤ 2 * l2Norm v := by
  calc
    _ ≤ |∫ x, v x * div φ x ∂squareMeasure| := neg_le_abs _
    _ ≤ l2Norm v * l2Norm (div φ) := cauchy_schwarz hv (divergence_memLp hφ)
    _ ≤ 2 * l2Norm v := by
      rw [mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left ((divergence_bound hφ).trans (by linarith)) (l2_nonneg v)

private theorem zero_test : (fun _ : E => (0 : E)) ∈ testFields := by
  refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
  simp

private theorem zero_value (v : E → ℝ) :
    (0 : ℝ) ∈ {t | ∃ φ ∈ testFields, h1Norm φ ≤ 1 ∧ t = -∫ x in S, v x * div φ x} := by
  refine ⟨fun _ => 0, zero_test, ?_, ?_⟩
  · norm_num [h1Norm, partialDeriv, fderiv_const]
  · simp [div, partialDeriv]

private theorem smooth_pair {v w : E → ℝ}
    (hv : MemLp v 2 squareMeasure) (hw : MemLp w 2 squareMeasure)
    (hc : l2Norm (fun x => v x - w x) ≤ l2Norm v / 2) :
    l2Norm w ≤ 2 * l2Norm v ∧
      l2Norm v ^ 2 / 2 ≤ ∫ x, v x * w x ∂squareMeasure := by
  let e : E → ℝ := fun x => v x - w x
  have he : MemLp e 2 squareMeasure := hv.sub hw
  have he₀ : 0 ≤ l2Norm e := l2_nonneg _
  have hv₀ := l2_nonneg v
  have hw₀ := l2_nonneg w
  constructor
  · have hb := integral_mono hw.integrable_sq ((hv.integrable_sq.const_mul 2).add
          (he.integrable_sq.const_mul 2)) (fun x => by dsimp [e]; nlinarith [sq_nonneg (v x + (v x - w x))])
    change (∫ x, w x ^ 2 ∂squareMeasure) ≤
      ∫ x, (2 * v x ^ 2 + 2 * e x ^ 2) ∂squareMeasure at hb
    rw [integral_add (hv.integrable_sq.const_mul 2) (he.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul, integral_sq, integral_sq, integral_sq] at hb
    change l2Norm e ≤ l2Norm v / 2 at hc
    have hsq := pow_le_pow_left₀ he₀ hc 2
    nlinarith
  · have hh := cauchy_schwarz hv he
    have hi : (∫ x, v x * e x ∂squareMeasure) = l2Norm v ^ 2 - ∫ x, v x * w x ∂squareMeasure := by
      simp_rw [e, mul_sub, ← pow_two]
      have hwv : Integrable (fun x => v x * w x) squareMeasure := hv.integrable_mul hw
      rw [integral_sub hv.integrable_sq hwv, integral_sq]
    rw [hi] at hh
    have hb := (le_abs_self _).trans hh
    change l2Norm e ≤ l2Norm v / 2 at hc
    have hp := mul_le_mul_of_nonneg_left hc hv₀
    nlinarith

/-- A divergence right inverse which preserves compact support in the square. -/
def H1 : Prop := ∃ B : ℝ, 0 < B ∧ ∀ w : E → ℝ,
  (ContDiff ℝ (⊤ : ℕ∞) w ∧ HasCompactSupport w ∧ tsupport w ⊆ S ∧ (∫ x in S, w x) = 0) →
  ∃ φ ∈ testFields, div φ = w ∧ h1Norm φ ≤ B * l2Norm w

/-- Density of smooth scalar data with compact support and integral zero. -/
def H2 : Prop := ∀ v ∈ M, ∀ ε : ℝ, 0 < ε →
  ∃ w : E → ℝ,
    (ContDiff ℝ (⊤ : ℕ∞) w ∧ HasCompactSupport w ∧ tsupport w ⊆ S ∧ (∫ x in S, w x) = 0) ∧
    l2Norm (fun x => v x - w x) < ε

/-- The lower estimate uses a rescaled inverse-divergence test field. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_156168.main := by
  rintro ⟨B, hB, hsolve⟩ happrox
  refine ⟨1 / (4 * B), 2, by positivity, by norm_num, ?_⟩
  intro v hv
  let values := {t | ∃ φ ∈ testFields, h1Norm φ ≤ 1 ∧ t = -∫ x in S, v x * div φ x}
  have hup : ∀ t ∈ values, t ≤ 2 * l2Norm v := by
    rintro t ⟨φ, hφ, hφ₁, rfl⟩
    exact test_value_le hv.1 hφ hφ₁
  have hbound : BddAbove values := ⟨2 * l2Norm v, hup⟩
  change (1 / (4 * B)) * l2Norm v ≤ sSup values ∧ sSup values ≤ 2 * l2Norm v
  refine ⟨?_, csSup_le ⟨0, zero_value v⟩ hup⟩
  by_cases hv₀ : l2Norm v = 0
  · rw [hv₀, mul_zero]
    exact le_csSup hbound (zero_value v)
  have hpos := lt_of_le_of_ne (l2_nonneg v) (Ne.symm hv₀)
  obtain ⟨w, hw, hclose⟩ := happrox v hv (l2Norm v / 2) (by positivity)
  have hw₂ : MemLp w 2 squareMeasure := hw.1.continuous.memLp_of_hasCompactSupport hw.2.1
  have ⟨hwn, hpair⟩ := smooth_pair hv.1 hw₂ hclose.le
  obtain ⟨φ, hφ, hdiv, hnorm⟩ := hsolve w hw
  let d := B * (2 * l2Norm v)
  have hd : 0 < d := by dsimp [d]; positivity
  let ψ := fun x => (-d⁻¹) • φ x
  have hψ : ψ ∈ testFields := test_smul hφ _
  have hψ₁ : h1Norm ψ ≤ 1 := by
    rw [show h1Norm ψ = |(-d⁻¹)| * h1Norm φ from h1_smul hφ _, abs_neg,
      abs_of_pos (inv_pos.mpr hd)]
    have h := hnorm.trans (mul_le_mul_of_nonneg_left hwn hB.le)
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hd.le)).trans_eq (inv_mul_cancel₀ hd.ne')
  have hval : -(∫ x, v x * div ψ x ∂squareMeasure) = (∫ x, v x * w x ∂squareMeasure) / d := by
    simp_rw [ψ, divergence_smul hφ, hdiv, ← mul_assoc, mul_comm (v _) (-d⁻¹), mul_assoc]
    rw [integral_const_mul]
    ring
  have hsup : -(∫ x, v x * div ψ x ∂squareMeasure) ≤ negNorm v :=
    le_csSup hbound ⟨ψ, hψ, hψ₁, rfl⟩
  apply le_trans _ hsup
  rw [hval, le_div_iff₀ hd]
  calc
    _ = l2Norm v ^ 2 / 2 := by dsimp [d]; field_simp; ring
    _ ≤ _ := hpair

end OMA.R_mo_156168_R1
