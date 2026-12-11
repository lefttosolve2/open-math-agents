import OMAStatements.S_mo_221591

/-!
The admissible radii form a closed subset of the nonnegative half-line:
at each boundary point, compactness of the unit sphere lets us project
the closed set of feasible radius-direction pairs onto the radius axis.
The isoperimetric area bound then lets us transfer an endpoint estimate
at the largest radius to every smaller admissible radius.
-/

namespace OMA.R_mo_221591_R1

open OMA.S_mo_221591 MeasureTheory Set Metric
open scoped ContDiff ENNReal

private theorem admissible_radii_closed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (f : E → ℝ) :
    IsClosed {r : ℝ | 0 ≤ r ∧ ∀ p, f p = 0 →
      ∃ c, dist c p = r ∧ ∀ y ∈ ball c r, 0 ≤ f y} := by
  let S := sphere (0 : E) 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let D (p : E) : Set (ℝ × S) := {a | 0 ≤ a.1 ∧ ∀ y, f y < 0 →
    a.1 ≤ dist (p + a.1 • (a.2 : E)) y}
  have hD (p : E) : IsClosed (D p) := by
    have hsets (y : {y : E // f y < 0}) :
        IsClosed {a : ℝ × S | a.1 ≤ dist (p + a.1 • (a.2 : E)) y.val} :=
      isClosed_le continuous_fst (by fun_prop)
    have hEq : D p = Prod.fst ⁻¹' Ici 0 ∩
        ⋂ y : {y : E // f y < 0}, {a : ℝ × S | a.1 ≤ dist (p + a.1 • (a.2 : E)) y.val} := by
      ext a
      simp [D, Subtype.forall]
    rw [hEq]
    exact (isClosed_Ici.preimage continuous_fst).inter (isClosed_iInter hsets)
  have hdescr (p : E) :
      {r : ℝ | 0 ≤ r ∧ ∃ c, dist c p = r ∧ ∀ y ∈ ball c r, 0 ≤ f y} =
        {0} ∪ Prod.fst '' D p := by
    ext r
    constructor
    · rintro ⟨hr, c, hdist, hc⟩
      rcases hr.eq_or_lt with rfl | hr
      · exact Or.inl rfl
      · refine Or.inr ⟨(r, ⟨r⁻¹ • (c - p), ?_⟩), ⟨hr.le, ?_⟩, rfl⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm, hdist, inv_mul_cancel₀ hr.ne']
        · intro y hy
          change r ≤ dist (p + r • (r⁻¹ • (c - p))) y
          rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_comm p, sub_add_cancel]
          by_contra! hlt
          exact (not_le_of_gt hy) (hc y (mem_ball.mpr (by rwa [dist_comm])))
    · rintro (hr | ⟨⟨t, u⟩, ht, rfl⟩)
      · change r = 0 at hr
        subst r
        exact ⟨le_rfl, p, dist_self _, fun y hy => (not_lt_of_ge dist_nonneg hy).elim⟩
      · refine ⟨ht.1, p + t • (u : E), ?_, fun y hy => ?_⟩
        · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg ht.1, mem_sphere_zero_iff_norm.mp u.property, mul_one]
        · by_contra! hf
          have h := ht.2 y hf
          rw [dist_comm] at h
          exact (not_lt_of_ge h) hy
  let R (p : E) := {r : ℝ | 0 ≤ r ∧ ∃ c, dist c p = r ∧ ∀ y ∈ ball c r, 0 ≤ f y}
  have hR (p : E) : IsClosed (R p) := by
    change IsClosed {r : ℝ | 0 ≤ r ∧ ∃ c, dist c p = r ∧ ∀ y ∈ ball c r, 0 ≤ f y}
    rw [hdescr p]
    exact isClosed_singleton.union (isClosedMap_fst_of_compactSpace _ (hD p))
  have hEq : {r : ℝ | 0 ≤ r ∧ ∀ p, f p = 0 →
      ∃ c, dist c p = r ∧ ∀ y ∈ ball c r, 0 ≤ f y} =
      Ici 0 ∩ ⋂ p : {p : E // f p = 0}, R p.val := by
    ext r
    simp only [mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_iInter, Subtype.forall, R]
    exact ⟨fun h => ⟨h.1, fun p hp => ⟨h.1, h.2 p hp⟩⟩,
      fun h => ⟨h.1, fun p hp => (h.2 p hp).2⟩⟩
  rw [hEq]
  exact isClosed_Ici.inter (isClosed_iInter (fun p => hR p.val))

/-- Smooth normalized level sets have finite area, integrable mean curvature,
and area at least that of the radius-one sphere. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ ∞ φ → (∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0) →
    Bornology.IsBounded {x | φ x < 0} →
    volume {x | φ x < 0} = volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
    let μ := μH[(n : ℝ) - 1]
    let S := φ ⁻¹' {0}
    μ S < ⊤ ∧ IntegrableOn (meanCurvature φ) S μ ∧
    (μ (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ≤ (μ S).toReal

/-- Prove the mean-curvature estimate using the largest admissible finite exterior radius. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ ∞ φ → (∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0) →
    Bornology.IsBounded {x | φ x < 0} →
    volume {x | φ x < 0} = volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
    let R := {r : ℝ | 0 ≤ r ∧ ∀ p, φ p = 0 →
      ∃ c, dist c p = r ∧ ∀ y ∈ ball c r, 0 ≤ φ y}
    ∀ r : ℝ, 0 < r → IsGreatest R r →
      let μ := μH[(n : ℝ) - 1]
      let a := (μ (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
      let b := (μ (φ ⁻¹' {0})).toReal
      ((n : ℝ) - 1) * a ≤ (∫ x in φ ⁻¹' {0}, meanCurvature φ x ∂μ) +
        (((n : ℝ) - 1) / r) * (b - a)

/-- Prove the unshifted mean-curvature bound when the exterior radii are unbounded. -/
def H3 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ,
    ContDiff ℝ ∞ φ → (∀ x, φ x = 0 → fderiv ℝ φ x ≠ 0) →
    Bornology.IsBounded {x | φ x < 0} →
    volume {x | φ x < 0} = volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) →
    ¬ BddAbove {r : ℝ | 0 ≤ r ∧ ∀ p, φ p = 0 →
      ∃ c, dist c p = r ∧ ∀ y ∈ ball c r, 0 ≤ φ y} →
    let μ := μH[(n : ℝ) - 1]
    ((n : ℝ) - 1) * (μ (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal ≤
      ∫ x in φ ⁻¹' {0}, meanCurvature φ x ∂μ

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_221591.main := by
  intro harea hfinite hunbounded n hn r hr φ hφ hreg hbound hvol hext
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := μH[(n : ℝ) - 1]
  let S := φ ⁻¹' {0}
  let a := (μ (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  let b := (μ S).toReal
  let h := ∫ x in S, meanCurvature φ x ∂μ
  let k := (n : ℝ) - 1
  obtain ⟨hmeasure, hintegrable, hab⟩ := harea n hn φ hφ hreg hbound hvol
  let _ : IsFiniteMeasure (μ.restrict S) := ⟨by simpa only [Measure.restrict_apply_univ] using hmeasure⟩
  have hkn : 0 ≤ k := by dsimp [k]; exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  have hgap : 0 ≤ b - a := sub_nonneg.mpr hab
  have hestimate : k * a ≤ h + (k / r) * (b - a) := by
    let R := {t : ℝ | 0 ≤ t ∧ ∀ p, φ p = 0 →
      ∃ c, dist c p = t ∧ ∀ y ∈ ball c t, 0 ≤ φ y}
    have hrR : r ∈ R := ⟨hr.le, hext⟩
    by_cases hbounded : BddAbove R
    · have hmax : IsGreatest R (sSup R) :=
        ⟨(admissible_radii_closed φ).csSup_mem ⟨r, hrR⟩ hbounded,
          fun _ ht => le_csSup hbounded ht⟩
      have hrs := hmax.2 hrR
      have hm := hfinite n hn φ hφ hreg hbound hvol (sSup R) (hr.trans_le hrs) hmax
      exact hm.trans (add_le_add_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hkn hr hrs) hgap) h)
    · exact (hunbounded n hn φ hφ hreg hbound hvol hbounded).trans
        (le_add_of_nonneg_right (mul_nonneg (div_nonneg hkn hr.le) hgap))
  change (k + k / r) * a ≤ ∫ x in S, (meanCurvature φ x + k / r) ∂μ
  rw [integral_add hintegrable (integrable_const _), integral_const]
  change (k + k / r) * a ≤ h + (μ.restrict S).real univ * (k / r)
  rw [Measure.real, Measure.restrict_apply_univ]
  change (k + k / r) * a ≤ h + b * (k / r)
  nlinarith

end OMA.R_mo_221591_R1
