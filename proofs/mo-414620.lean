import OMAStatements.S_mo_414620

open OMA.S_mo_414620
open scoped BigOperators

open MeasureTheory

private theorem tilt_null {k n : ℕ} (μ : Measure (Fin k → ℝ))
    (φ : Fin n → (Fin k → ℝ) → ℝ) (hφ : ∀ i, Measurable (φ i))
    (C : ℝ) (hC : 0 < C) (x : Fin n → ℝ) {s : Set (Fin k → ℝ)}
    (hs : MeasurableSet s) (h : exponentialTilt μ φ C x s = 0) : μ s = 0 := by
  let w (ω : Fin k → ℝ) := ENNReal.ofReal (C * Real.exp (-∑ i, x i * φ i ω))
  have hw' : Measurable fun ω => ∑ i, x i * φ i ω :=
    Finset.measurable_sum _ fun i _ => measurable_const.mul (hφ i)
  have hw : Measurable w :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (hw'.neg.exp))
  change μ.withDensity w s = 0 at h
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff hw] at h
  have hpos (ω : Fin k → ℝ) : w ω ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos hC (Real.exp_pos _)))
  have hf : (∀ᵐ _ ∂μ.restrict s, False) :=
    h.mono fun ω hω => hpos ω hω
  simpa [ae_iff, Measure.restrict_apply MeasurableSet.univ] using hf

theorem OMA.solution : type_of% @OMA.S_mo_414620.main := by
  intro k n μ hμ φ hφ U _ _ hU
  have mem : InFamily μ φ U μ := by
    refine ⟨hμ, 1, one_pos, 0, hU, ?_⟩
    simp [exponentialTilt]
  constructor
  · intro closed
    by_contra hk
    let b : Fin k → ℝ := fun _ => 1
    have hb : (0 : Fin k → ℝ) ≠ b := by
      intro eq
      have := congrFun eq ⟨0, Nat.pos_of_ne_zero hk⟩
      norm_num [b] at this
    have hnull (z : Fin k → ℝ) : μ ({z}ᶜ) = 0 := by
      obtain ⟨_, C, hC, x, _, hx⟩ := closed μ mem 0 z
      have hm : μ.map (fun _ : Fin k → ℝ => z) = Measure.dirac z := by
        simp
      simp only [LinearMap.zero_apply, zero_add] at hx
      rw [hm] at hx
      apply tilt_null μ φ hφ C hC x (measurableSet_singleton z).compl
      rw [← hx, Measure.dirac_apply' _ (measurableSet_singleton z).compl]
      simp
    have hcover : ({0}ᶜ : Set (Fin k → ℝ)) ∪ {b}ᶜ = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ,
        iff_true]
      by_cases h : x = 0
      · right
        simpa [h] using hb
      · exact Or.inl h
    have hz := measure_union_null (hnull 0) (hnull b)
    rw [hcover, measure_univ] at hz
    exact one_ne_zero hz
  · rintro rfl ν hv A b
    have heq : (fun x => A x + b) = (id : (Fin 0 → ℝ) → _) :=
      funext fun _ => Subsingleton.elim _ _
    rw [heq, Measure.map_id]
    exact hv
