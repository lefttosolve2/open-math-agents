import OMAStatements.S_mo_173099
import Mathlib

open Filter Topology OMA.S_mo_173099

namespace Mo173099Proof

noncomputable def density (κ x : ℝ) : ℝ := Real.exp (κ * Real.cos x)

lemma continuous_density (κ : ℝ) : Continuous (density κ) := by
  unfold density; fun_prop

lemma density_pos (κ x : ℝ) : 0 < density κ x := Real.exp_pos _

lemma density_periodic (κ : ℝ) : Function.Periodic (density κ) (2 * Real.pi) := by
  intro x
  unfold density
  rw [Real.cos_add_two_pi]

lemma besselI0_pos (κ : ℝ) : 0 < besselI0 κ := by
  unfold besselI0
  apply mul_pos (inv_pos.mpr (by positivity))
  exact intervalIntegral.integral_pos (by positivity)
    (continuous_density κ).continuousOn
    (fun x _ => (density_pos κ x).le)
    ⟨0, ⟨le_refl _, by positivity⟩, density_pos κ 0⟩

lemma normConst_pos (κ : ℝ) : 0 < (2 * Real.pi * besselI0 κ) := by
  have h1 : 0 < 2 * Real.pi := by positivity
  exact mul_pos h1 (besselI0_pos κ)

lemma integral_density_period (κ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), density κ t = 2 * Real.pi * besselI0 κ := by
  unfold besselI0 density
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [h2pi]

noncomputable def cdf (κ x : ℝ) : ℝ :=
  (2 * Real.pi * besselI0 κ)⁻¹ * ∫ t in (0 : ℝ)..x, density κ t

lemma hasDerivAt_cdf (κ x : ℝ) :
    HasDerivAt (cdf κ) ((2 * Real.pi * besselI0 κ)⁻¹ * density κ x) x := by
  unfold cdf
  have h1 : HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, density κ t) (density κ x) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_density κ).intervalIntegrable _ _)
      ((continuous_density κ).stronglyMeasurableAtFilter _ _)
      (continuous_density κ).continuousAt
  exact h1.const_mul _

lemma deriv_cdf_pos (κ x : ℝ) : 0 < (2 * Real.pi * besselI0 κ)⁻¹ * density κ x :=
  mul_pos (inv_pos.mpr (normConst_pos κ)) (density_pos κ x)

lemma strictMono_cdf (κ : ℝ) : StrictMono (cdf κ) := by
  refine strictMono_of_deriv_pos fun x => ?_
  rw [(hasDerivAt_cdf κ x).deriv]
  exact deriv_cdf_pos κ x

lemma cdf_add_two_pi (κ x : ℝ) : cdf κ (x + 2 * Real.pi) = cdf κ x + 1 := by
  unfold cdf
  have hsplit : ∫ t in (0 : ℝ)..(x + 2 * Real.pi), density κ t =
      (∫ t in (0 : ℝ)..x, density κ t) + (∫ t in x..(x + 2 * Real.pi), density κ t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_density κ).intervalIntegrable _ _)
      ((continuous_density κ).intervalIntegrable _ _)).symm
  have hper : ∫ t in x..(x + 2 * Real.pi), density κ t =
      ∫ t in (0 : ℝ)..(2 * Real.pi), density κ t := by
    simpa [zero_add] using (density_periodic κ).intervalIntegral_add_eq x 0
  rw [hsplit, hper, integral_density_period κ, mul_add,
      inv_mul_cancel₀ (normConst_pos κ).ne']

lemma cdf_zero (κ : ℝ) : cdf κ 0 = 0 := by
  simp [cdf]

lemma cdf_add_zsmul_two_pi (κ x : ℝ) (n : ℤ) :
    cdf κ (x + (n : ℝ) * (2 * Real.pi)) = cdf κ x + (n : ℝ) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have harg : x + (((k : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
        (x + ((k : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [harg, cdf_add_two_pi, ih]
    push_cast; ring
  | pred k ih =>
    have harg : (x + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi =
        x + ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    have hstep := cdf_add_two_pi κ (x + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
    rw [harg, ih] at hstep
    push_cast at hstep ⊢
    linarith

lemma cdf_surjective (κ : ℝ) : Function.Surjective (cdf κ) := by
  intro y
  let m : ℤ := ⌊y⌋
  have hm1 : (m : ℝ) ≤ y := Int.floor_le y
  have hm2 : y ≤ (m : ℝ) + 1 := (Int.lt_floor_add_one y).le
  have hcont : ContinuousOn (cdf κ) (Set.Icc ((m : ℝ) * (2 * Real.pi)) (((m : ℝ) + 1) * (2 * Real.pi))) :=
    (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_cdf κ x).continuousAt).continuousOn
  have ha : cdf κ ((m : ℝ) * (2 * Real.pi)) = (m : ℝ) := by
    have := cdf_add_zsmul_two_pi κ 0 m
    simpa [cdf_zero] using this
  have hb : cdf κ (((m : ℝ) + 1) * (2 * Real.pi)) = (m : ℝ) + 1 := by
    have := cdf_add_zsmul_two_pi κ 0 (m + 1)
    simpa [cdf_zero] using this
  have hle : (m : ℝ) * (2 * Real.pi) ≤ ((m : ℝ) + 1) * (2 * Real.pi) := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    nlinarith
  have hmem : y ∈ Set.Icc (cdf κ ((m : ℝ) * (2 * Real.pi))) (cdf κ (((m : ℝ) + 1) * (2 * Real.pi))) := by
    rw [ha, hb]; exact ⟨hm1, hm2⟩
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hle hcont hmem
  exact ⟨x, hx⟩

noncomputable def cdfIso (κ : ℝ) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (cdf κ) (strictMono_cdf κ) (cdf_surjective κ)

lemma cdfIso_apply (κ x : ℝ) : cdfIso κ x = cdf κ x := rfl

lemma continuous_cdfIso_symm (κ : ℝ) : Continuous (cdfIso κ).symm :=
  (cdfIso κ).toHomeomorph.symm.continuous

lemma hasDerivAt_cdfIso_symm (κ y : ℝ) :
    HasDerivAt (cdfIso κ).symm ((2 * Real.pi * besselI0 κ) * (density κ ((cdfIso κ).symm y))⁻¹) y := by
  let x := (cdfIso κ).symm y
  have hderiv : HasDerivAt (cdf κ) ((2 * Real.pi * besselI0 κ)⁻¹ * density κ x) x :=
    hasDerivAt_cdf κ x
  have hne : (2 * Real.pi * besselI0 κ)⁻¹ * density κ x ≠ 0 := (deriv_cdf_pos κ x).ne'
  have hinv := HasDerivAt.of_local_left_inverse (continuous_cdfIso_symm κ).continuousAt hderiv hne
    (Filter.Eventually.of_forall fun z => (cdfIso κ).apply_symm_apply z)
  have heq : ((2 * Real.pi * besselI0 κ)⁻¹ * density κ x)⁻¹ =
      (2 * Real.pi * besselI0 κ) * (density κ x)⁻¹ := by
    rw [mul_inv_rev, inv_inv, mul_comm]
  rwa [heq] at hinv

end Mo173099Proof

theorem OMA.solution : type_of% @OMA.S_mo_173099.main := by
  intro κ hκ
  let T : ℝ → ℝ := fun x => (Mo173099Proof.cdfIso 1).symm (Mo173099Proof.cdf κ x)
  let Tinv : ℝ → ℝ := fun y => (Mo173099Proof.cdfIso κ).symm (Mo173099Proof.cdf 1 y)
  have hT_left : ∀ x : ℝ, Tinv (T x) = x := by
    intro x
    dsimp [T, Tinv]
    have h1 : Mo173099Proof.cdf 1 ((Mo173099Proof.cdfIso 1).symm (Mo173099Proof.cdf κ x)) =
        Mo173099Proof.cdf κ x := (Mo173099Proof.cdfIso 1).apply_symm_apply _
    rw [h1]
    exact (Mo173099Proof.cdfIso κ).symm_apply_apply x
  have hT_right : ∀ y : ℝ, T (Tinv y) = y := by
    intro y
    dsimp [T, Tinv]
    have h1 : Mo173099Proof.cdf κ ((Mo173099Proof.cdfIso κ).symm (Mo173099Proof.cdf 1 y)) =
        Mo173099Proof.cdf 1 y := (Mo173099Proof.cdfIso κ).apply_symm_apply _
    rw [h1]
    exact (Mo173099Proof.cdfIso 1).symm_apply_apply y
  have hT_shift : ∀ (x : ℝ) (n : ℤ), T (x + (n : ℝ) * (2 * Real.pi)) = T x + (n : ℝ) * (2 * Real.pi) := by
    intro x n
    apply (Mo173099Proof.strictMono_cdf 1).injective
    have hL : Mo173099Proof.cdf 1 (T (x + (n : ℝ) * (2 * Real.pi))) =
        Mo173099Proof.cdf κ (x + (n : ℝ) * (2 * Real.pi)) :=
      (Mo173099Proof.cdfIso 1).apply_symm_apply _
    have hR : Mo173099Proof.cdf 1 (T x) = Mo173099Proof.cdf κ x :=
      (Mo173099Proof.cdfIso 1).apply_symm_apply _
    rw [hL, Mo173099Proof.cdf_add_zsmul_two_pi, Mo173099Proof.cdf_add_zsmul_two_pi, hR]
  have hTinv_shift : ∀ (y : ℝ) (n : ℤ), Tinv (y + (n : ℝ) * (2 * Real.pi)) = Tinv y + (n : ℝ) * (2 * Real.pi) := by
    intro y n
    apply (Mo173099Proof.strictMono_cdf κ).injective
    have hL : Mo173099Proof.cdf κ (Tinv (y + (n : ℝ) * (2 * Real.pi))) =
        Mo173099Proof.cdf 1 (y + (n : ℝ) * (2 * Real.pi)) :=
      (Mo173099Proof.cdfIso κ).apply_symm_apply _
    have hR : Mo173099Proof.cdf κ (Tinv y) = Mo173099Proof.cdf 1 y :=
      (Mo173099Proof.cdfIso κ).apply_symm_apply _
    rw [hL, Mo173099Proof.cdf_add_zsmul_two_pi, Mo173099Proof.cdf_add_zsmul_two_pi, hR]
  have hT_deriv : ∀ x : ℝ, HasDerivAt T
      ((2 * Real.pi * besselI0 1) * (Mo173099Proof.density 1 (T x))⁻¹ *
        ((2 * Real.pi * besselI0 κ)⁻¹ * Mo173099Proof.density κ x)) x := by
    intro x
    exact (Mo173099Proof.hasDerivAt_cdfIso_symm 1 (Mo173099Proof.cdf κ x)).comp x
      (Mo173099Proof.hasDerivAt_cdf κ x)
  refine ⟨T, fun x => (hT_deriv x).differentiableAt, ?_, ?_⟩
  · -- Circle bijection S descending from T
    have hT_respect : ∀ x₁ x₂ : ℝ,
        (x₁ : AddCircle (2 * Real.pi)) = (x₂ : AddCircle (2 * Real.pi)) →
        (T x₁ : AddCircle (2 * Real.pi)) = (T x₂ : AddCircle (2 * Real.pi)) := by
      intro x₁ x₂ h
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h ⊢
      obtain ⟨n, hn⟩ := h
      refine ⟨n, ?_⟩
      have hx2 : x₂ = x₁ + (n : ℝ) * (2 * Real.pi) := by
        rw [zsmul_eq_mul] at hn
        linarith
      rw [hx2, hT_shift, zsmul_eq_mul]
      ring
    have hTinv_respect : ∀ y₁ y₂ : ℝ,
        (y₁ : AddCircle (2 * Real.pi)) = (y₂ : AddCircle (2 * Real.pi)) →
        (Tinv y₁ : AddCircle (2 * Real.pi)) = (Tinv y₂ : AddCircle (2 * Real.pi)) := by
      intro y₁ y₂ h
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h ⊢
      obtain ⟨n, hn⟩ := h
      refine ⟨n, ?_⟩
      have hy2 : y₂ = y₁ + (n : ℝ) * (2 * Real.pi) := by
        rw [zsmul_eq_mul] at hn
        linarith
      rw [hy2, hTinv_shift, zsmul_eq_mul]
      ring
    let S : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) :=
      Quotient.lift (fun x : ℝ => (T x : AddCircle (2 * Real.pi)))
        (fun x₁ x₂ h => hT_respect x₁ x₂ (Quotient.sound h))
    let Sinv : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) :=
      Quotient.lift (fun y : ℝ => (Tinv y : AddCircle (2 * Real.pi)))
        (fun y₁ y₂ h => hTinv_respect y₁ y₂ (Quotient.sound h))
    refine ⟨S, Function.bijective_iff_has_inverse.mpr ⟨Sinv, ?_, ?_⟩, fun _ => rfl⟩
    · intro z
      induction z using QuotientAddGroup.induction_on with
      | H x =>
        change (Tinv (T x) : AddCircle (2 * Real.pi)) = (x : AddCircle (2 * Real.pi))
        rw [hT_left]
    · intro z
      induction z using QuotientAddGroup.induction_on with
      | H y =>
        change (T (Tinv y) : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi))
        rw [hT_right]
  · intro x
    rw [(hT_deriv x).deriv]
    have hpos : 0 < (2 * Real.pi * besselI0 1) * (Mo173099Proof.density 1 (T x))⁻¹ *
        ((2 * Real.pi * besselI0 κ)⁻¹ * Mo173099Proof.density κ x) :=
      mul_pos (mul_pos (Mo173099Proof.normConst_pos 1) (inv_pos.mpr (Mo173099Proof.density_pos 1 (T x))))
        (Mo173099Proof.deriv_cdf_pos κ x)
    rw [abs_of_pos hpos]
    unfold Mo173099Proof.density
    rw [one_mul]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hI1 : besselI0 1 ≠ 0 := (Mo173099Proof.besselI0_pos 1).ne'
    have hIk : besselI0 κ ≠ 0 := (Mo173099Proof.besselI0_pos κ).ne'
    have hexp : Real.exp (Real.cos (T x)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [h2pi, hI1, hIk, hexp]
