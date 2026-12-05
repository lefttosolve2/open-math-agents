import OMAStatements.S_mo_414620

/-!
# Proof for mo-414620: Exponential families closed under affine transformations

We prove `OMA.S_mo_414620.main`:
- When `k = 0`, `Fin 0 → ℝ` is a subsingleton, so every affine map `x ↦ A x + b` is the
  identity and preserves every probability measure in `InFamily μ φ U`.
- When `k ≠ 0`, `μ` lies in `InFamily μ φ U` (using `C = 1`, `x = 0 ∈ U`). Taking `A = 0`
  and `b = fun _ => r` for any `r : ℝ` forces `Measure.dirac b = μ.map (fun _ => b)` to
  lie in `InFamily μ φ U`, hence to be absolutely continuous with respect to `μ`, so
  `0 < μ {fun _ => r}` for all `r : ℝ`, contradicting countability of disjoint atoms of
  a finite measure and uncountability of `ℝ`.
-/

namespace OMA.P_mo_414620

open MeasureTheory OMA.S_mo_414620

private lemma mem_inFamily_self {k n : ℕ} (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ]
    (φ : Fin n → (Fin k → ℝ) → ℝ) {U : Set (Fin n → ℝ)} (hU : 0 ∈ U) :
    InFamily μ φ U μ := by
  refine ⟨inferInstance, 1, one_pos, 0, hU, ?_⟩
  have hfun : (fun ω : Fin k → ℝ => ENNReal.ofReal (1 * Real.exp (-∑ i, (0 : Fin n → ℝ) i * φ i ω))) =
      1 := by
    ext ω
    simp
  rw [exponentialTilt, hfun, withDensity_one]

private lemma exists_zero_measure_const_point {k : ℕ} (hk : k ≠ 0)
    (μ : Measure (Fin k → ℝ)) [IsProbabilityMeasure μ] :
    ∃ r : ℝ, μ {fun _ : Fin k => r} = 0 := by
  let k₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  let As : ℝ → Set (Fin k → ℝ) := fun r => {fun _ : Fin k => r}
  have hmble : ∀ r : ℝ, MeasurableSet (As r) := fun r => measurableSet_singleton _
  have hdisj : Pairwise (fun r s => Disjoint (As r) (As s)) := by
    intro r s hrs
    rw [Set.disjoint_singleton]
    intro h
    exact hrs (congrFun h k₀)
  have hcnt : Set.Countable {r : ℝ | 0 < μ (As r)} :=
    Measure.countable_meas_pos_of_disjoint_iUnion hmble hdisj
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ¬ 0 < μ (As r) := by
    by_contra h
    push Not at h
    have hc : Countable ℝ := Set.countable_univ_iff.mp (hcnt.mono fun r _ => h r)
    exact not_countable hc
  exact ⟨r, le_antisymm (not_lt.mp hr) zero_le⟩

end OMA.P_mo_414620

open MeasureTheory OMA.S_mo_414620 OMA.P_mo_414620

/-- Full proof of `OMA.S_mo_414620.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_414620.main := by
  intro k n μ _ φ _ U _ _ hU
  constructor
  · intro hclosed
    by_contra hk
    obtain ⟨r, hr0⟩ := exists_zero_measure_const_point hk μ
    let b : Fin k → ℝ := fun _ => r
    have hμ : InFamily μ φ U μ := mem_inFamily_self μ φ hU
    have hdirac_fam : InFamily μ φ U (μ.map fun x => (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) x + b) :=
      hclosed μ hμ 0 b
    have hmap_eq : (μ.map fun x => (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) x + b) = Measure.dirac b := by
      have hconst : (fun x => (0 : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) x + b) = fun _ => b := by
        ext x i
        simp
      rw [hconst, Measure.map_const, measure_univ, one_smul]
    rw [hmap_eq] at hdirac_fam
    obtain ⟨_, C, _, x, _, htil⟩ := hdirac_fam
    have hac : Measure.dirac b ≪ μ := by
      rw [htil]
      exact withDensity_absolutelyContinuous μ _
    have hzero : Measure.dirac b {b} = 0 := hac hr0
    simp at hzero
  · intro hk ν hν A b
    subst hk
    have hfun : (fun x : Fin 0 → ℝ => A x + b) = id := funext fun x => Subsingleton.elim _ _
    rwa [hfun, Measure.map_id]
