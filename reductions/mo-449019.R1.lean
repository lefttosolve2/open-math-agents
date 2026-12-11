import OMAStatements.S_mo_449019

-- Reduction mo-449019.R1 of Are Sobolev isometries in Minkowski space smooth
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_449019_R1

open scoped ContDiff
open MeasureTheory
open OMA.S_mo_449019

/-- The distributional Piola step. For an orientation-preserving Lorentz differential `A`,
the cofactor is `η A η`, where `η = diag(-1, 1, …, 1)`. The row-wise Piola identity
therefore gives the weak wave equation for each scalar linear projection. -/
def H1 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Fin (d + 1) → ℝ)) (f : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ),
    IsOpen Ω → LocallyLipschitzOn Ω f →
    (∀ᵐ x, x ∈ Ω → IsProperLorentz (fderiv ℝ f x)) →
    ∀ (w : Fin (d + 1) → ℝ) (φ : (Fin (d + 1) → ℝ) → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, minkowski (f x) w *
        (-(iteratedFDeriv ℝ 2 φ x (fun _ => Pi.single 0 1)) +
          ∑ i : Fin d, iteratedFDeriv ℝ 2 φ x (fun _ => Pi.single i.succ 1)) = 0

/-- Scalar wave-eikonal rigidity. A weak wave solution whose differential is represented
almost everywhere by a unit timelike vector is smooth. The Minkowski form identifies the
differential with that vector, with either time orientation allowed. -/
def H2 : Prop :=
  ∀ (d : ℕ) (Ω : Set (Fin (d + 1) → ℝ)) (u : (Fin (d + 1) → ℝ) → ℝ),
    IsOpen Ω → LocallyLipschitzOn Ω u →
    (∀ φ : (Fin (d + 1) → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω →
      ∫ x, u x * (-(iteratedFDeriv ℝ 2 φ x (fun _ => Pi.single 0 1)) +
        ∑ i : Fin d, iteratedFDeriv ℝ 2 φ x (fun _ => Pi.single i.succ 1)) = 0) →
    (∀ᵐ x, x ∈ Ω → ∃ v : Fin (d + 1) → ℝ,
      minkowski v v = -1 ∧ ∀ z, fderiv ℝ u x z = minkowski z v) →
    ContDiffOn ℝ ∞ u Ω

theorem main : H1 → H2 → type_of% @OMA.S_mo_449019.main := by
  intro hWave hScalar d Ω f hOpen hLip hLorentz
  have hProjection (w : Fin (d + 1) → ℝ) (hw : minkowski w w = -1) :
      ContDiffOn ℝ ∞ (fun x => minkowski (f x) w) Ω := by
    let ℓ : (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
      (-w 0) • ContinuousLinearMap.proj 0 +
        ∑ i : Fin d, w i.succ • ContinuousLinearMap.proj i.succ
    have hℓ (z : Fin (d + 1) → ℝ) : ℓ z = minkowski z w := by
      simp [ℓ, minkowski, mul_comm]
    have hFun : (fun y => minkowski (f y) w) = (fun y => ℓ (f y)) :=
      funext fun y => (hℓ (f y)).symm
    apply hScalar d Ω _ hOpen
    · intro x hx
      obtain ⟨K, t, ht, hlip⟩ := hLip hx
      refine ⟨‖ℓ‖₊ * K, t, ht, ?_⟩
      rw [hFun]
      exact ℓ.lipschitz.comp_lipschitzOnWith hlip
    · exact hWave d Ω f hOpen hLip hLorentz w
    · filter_upwards [hLorentz] with x hx hxΩ
      obtain ⟨hPres, hDet⟩ := hx hxΩ
      have hDet' : LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0 := hDet ▸ one_ne_zero
      have hKer : LinearMap.ker (fderiv ℝ f x).toLinearMap = ⊥ := by
        by_contra h
        exact hDet' (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
      have hSurj := LinearMap.range_eq_top.mp (LinearMap.ker_eq_bot_iff_range_eq_top.mp hKer)
      obtain ⟨v, hv⟩ := hSurj w
      change (fderiv ℝ f x) v = w at hv
      have hDiff : DifferentiableAt ℝ f x := by
        by_contra h
        have hzero := fderiv_zero_of_not_differentiableAt h
        rw [hzero] at hv
        have hw' : w = 0 := by simpa using hv.symm
        simp [hw', minkowski] at hw
      refine ⟨v, ?_, fun z => ?_⟩
      · rw [← hPres v v, hv, hw]
      · have hDeriv : fderiv ℝ (fun y => ℓ (f y)) x = ℓ.comp (fderiv ℝ f x) :=
          (ℓ.hasFDerivAt.comp x hDiff.hasFDerivAt).fderiv
        rw [hFun, hDeriv, ContinuousLinearMap.comp_apply, hℓ, ← hv, hPres]
  have ht : ContDiffOn ℝ ∞ (fun x => f x 0) Ω := by
    simpa [minkowski] using hProjection (Fin.cons (-1) fun _ => 0) (by simp [minkowski])
  apply contDiffOn_pi.mpr
  intro j
  refine Fin.cases ht ?_ j
  intro i
  have hi (z : Fin (d + 1) → ℝ) (i : Fin d) :
      minkowski z (Fin.cons (-5 / 3) (Pi.single i (4 / 3))) =
        (5 / 3) * z 0 + (4 / 3) * z i.succ := by
    simp [minkowski, Pi.single_apply, mul_ite, mul_comm]
    <;> ring
  have hunit : minkowski (Fin.cons (-5 / 3) (Pi.single i (4 / 3)))
      (Fin.cons (-5 / 3) (Pi.single i (4 / 3))) = -1 := by
    rw [hi]
    simp
    <;> norm_num
  have h := hProjection _ hunit
  simp only [hi] at h
  have hRecover (x : Fin (d + 1) → ℝ) :
      (3 / 4 : ℝ) * (((5 / 3 : ℝ) * f x 0 + (4 / 3 : ℝ) * f x i.succ) -
        (5 / 3 : ℝ) * f x 0) = f x i.succ := by ring
  simpa only [hRecover] using (contDiffOn_const (c := (3 / 4 : ℝ))).mul
    (h.sub ((contDiffOn_const (c := (5 / 3 : ℝ))).mul ht))

end OMA.R_mo_449019_R1
