import OMAStatements.S_mo_312334

-- Problem: Controlling Mean Difference Between Product and Joint Distributions Using Optimal Transportation
-- Upstream: formal-conjectures statements/mo-312334.lean:0 (declaration OMA.S_mo_312334.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Part 1 (the easy Kantorovich–Rubinstein bound). For any coupling `π` of `P ⊗ Q` and `J`,
`∫ f d(P ⊗ Q) - ∫ f dJ = ∫ (f z₁ - f z₂) dπ`, and `|f z₁ - f z₂| ≤ K d(z₁, z₂)`; taking the
infimum over couplings gives `|meanGap| ≤ K · W₁(P ⊗ Q, J)`.

Part 2 (no bound in terms of `W₁(P, Q)` alone). On `ℝ` take the `2`-Lipschitz
`f(x, y) = |x - y|`, `P = Q = (δ₀ + δₙ)/2` and the diagonal coupling `J`. Then `W₁(P, P) = 0`,
`∫ f dJ = 0` but `∫ f d(P ⊗ P) = n/2`, so the gap is unbounded while `W₁(P, Q)` stays `0`.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.MO312334Proof
open OMA.S_mo_312334

lemma part1 (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (J : Measure (X × X)) (hJ : IsCoupling P Q J) (K : ℝ≥0) (f : X × X → ℝ)
    (hf : LipschitzWith K f) (h1 : Integrable f (P.prod Q)) (h2 : Integrable f J) :
    ENNReal.ofReal (meanGap P Q J f) ≤ K * W₁ (P.prod Q) J := by
  have key : ∀ π : {π : Measure ((X × X) × (X × X)) // IsCoupling (P.prod Q) J π},
      ENNReal.ofReal (meanGap P Q J f) ≤ K * ∫⁻ z, edist z.1 z.2 ∂π.val := by
    rintro ⟨π, hπ1, hπ2⟩
    have h1' : Integrable f (Measure.map Prod.fst π) := hπ1 ▸ h1
    have h2' : Integrable f (Measure.map Prod.snd π) := hπ2 ▸ h2
    have i1 : Integrable (fun z : (X × X) × (X × X) => f z.1) π :=
      (integrable_map_measure h1'.aestronglyMeasurable measurable_fst.aemeasurable).1 h1'
    have i2 : Integrable (fun z : (X × X) × (X × X) => f z.2) π :=
      (integrable_map_measure h2'.aestronglyMeasurable measurable_snd.aemeasurable).1 h2'
    have e1 : ∫ x, f x ∂P.prod Q = ∫ z, f z.1 ∂π := by
      rw [← hπ1, integral_map measurable_fst.aemeasurable h1'.aestronglyMeasurable]
    have e2 : ∫ x, f x ∂J = ∫ z, f z.2 ∂π := by
      rw [← hπ2, integral_map measurable_snd.aemeasurable h2'.aestronglyMeasurable]
    show ENNReal.ofReal |(∫ x, f x ∂P.prod Q) - ∫ x, f x ∂J| ≤ _
    rw [e1, e2, ← integral_sub i1 i2, ← Real.enorm_eq_ofReal_abs]
    calc ‖∫ z, (f z.1 - f z.2) ∂π‖ₑ ≤ ∫⁻ z, ‖f z.1 - f z.2‖ₑ ∂π :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ z, (K : ℝ≥0∞) * edist z.1 z.2 ∂π := by
          apply lintegral_mono
          intro z
          show ‖f z.1 - f z.2‖ₑ ≤ (K : ℝ≥0∞) * edist z.1 z.2
          rw [← edist_eq_enorm_sub]
          exact hf.edist_le_mul _ _
      _ = K * ∫⁻ z, edist z.1 z.2 ∂π := lintegral_const_mul' _ _ ENNReal.coe_ne_top
  by_cases hK : K = 0
  · -- a product coupling exists
    have hJuniv : J Set.univ = 1 := by
      have := congrArg (fun m : Measure X => m Set.univ) hJ.1
      rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at this
      rw [this, measure_univ]
    haveI : IsProbabilityMeasure J := ⟨hJuniv⟩
    have hc : IsCoupling (P.prod Q) J ((P.prod Q).prod J) := by
      constructor
      · rw [Measure.map_fst_prod, hJuniv, one_smul]
      · rw [Measure.map_snd_prod, measure_univ, one_smul]
    have := key ⟨_, hc⟩
    rw [hK, ENNReal.coe_zero, zero_mul] at this
    rw [nonpos_iff_eq_zero.1 this]
    exact bot_le
  · unfold W₁
    rw [ENNReal.mul_iInf_of_ne (by exact_mod_cast hK) ENNReal.coe_ne_top]
    exact le_iInf key

lemma part2 : ¬ ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (f : X × X → ℝ), LipschitzWith 2 f →
      ∃ B : ℝ≥0∞ → ℝ,
        ∀ (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
          (J : Measure (X × X)), IsCoupling P Q J → J ≠ P.prod Q →
          Integrable f (P.prod Q) → Integrable f J →
          meanGap P Q J f ≤ B (W₁ P Q) := by
  intro H
  let f : ℝ × ℝ → ℝ := fun z => |z.1 - z.2|
  have hfc : Continuous f := by fun_prop
  have hf : LipschitzWith 2 f := LipschitzWith.of_dist_le_mul fun a b => by
    simp only [f, Real.dist_eq, Prod.dist_eq]
    have h1 := abs_abs_sub_abs_le_abs_sub (a.1 - a.2) (b.1 - b.2)
    have h2 : |a.1 - a.2 - (b.1 - b.2)| ≤ |a.1 - b.1| + |a.2 - b.2| := by
      rw [show a.1 - a.2 - (b.1 - b.2) = (a.1 - b.1) - (a.2 - b.2) by ring]
      exact abs_sub _ _
    have h3 := le_max_left |a.1 - b.1| |a.2 - b.2|
    have h4 := le_max_right |a.1 - b.1| |a.2 - b.2|
    push_cast
    linarith
  obtain ⟨B, hB⟩ := H ℝ f hf
  obtain ⟨n, hn⟩ := exists_nat_gt (max (2 * B 0) 0)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  let P : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac (n : ℝ))
  haveI hP : IsProbabilityMeasure P := ⟨by
    simp only [P, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul]
    rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  let J : Measure (ℝ × ℝ) := Measure.map (fun x : ℝ => (x, x)) P
  have hdiag : Measurable (fun x : ℝ => (x, x)) := measurable_id.prodMk measurable_id
  have hJc : IsCoupling P P J := by
    constructor
    · rw [Measure.map_map measurable_fst hdiag]; exact Measure.map_id
    · rw [Measure.map_map measurable_snd hdiag]; exact Measure.map_id
  have hint_d : ∀ z : ℝ × ℝ, Integrable f (Measure.dirac z) := fun z =>
    integrable_dirac' hfc.stronglyMeasurable (by simp)
  have hint_dr : ∀ z : ℝ, Integrable (fun x => f (x, x)) (Measure.dirac z) := fun z =>
    integrable_dirac' (hfc.comp (continuous_id.prodMk continuous_id)).stronglyMeasurable (by simp)
  have hPP : P.prod P = (2 : ℝ≥0∞)⁻¹ •
      ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac ((0 : ℝ), (0 : ℝ)) + Measure.dirac ((n : ℝ), (0 : ℝ))) +
        (2 : ℝ≥0∞)⁻¹ • (Measure.dirac ((0 : ℝ), (n : ℝ)) + Measure.dirac ((n : ℝ), (n : ℝ)))) := by
    simp only [P, Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_add,
      Measure.add_prod, Measure.dirac_prod_dirac]
  have hA : Integrable f ((2 : ℝ≥0∞)⁻¹ •
      (Measure.dirac ((0 : ℝ), (0 : ℝ)) + Measure.dirac ((n : ℝ), (0 : ℝ)))) :=
    ((hint_d _).add_measure (hint_d _)).smul_measure (by simp)
  have hB' : Integrable f ((2 : ℝ≥0∞)⁻¹ •
      (Measure.dirac ((0 : ℝ), (n : ℝ)) + Measure.dirac ((n : ℝ), (n : ℝ)))) :=
    ((hint_d _).add_measure (hint_d _)).smul_measure (by simp)
  have hint1 : Integrable f (P.prod P) := by
    rw [hPP]
    exact (hA.add_measure hB').smul_measure (by simp)
  have hint2 : Integrable f J := by
    rw [integrable_map_measure hfc.aestronglyMeasurable hdiag.aemeasurable]
    exact ((hint_dr _).add_measure (hint_dr _)).smul_measure (by simp)
  have hJ0 : ∫ z, f z ∂J = 0 := by
    rw [integral_map hdiag.aemeasurable hfc.aestronglyMeasurable]
    simp [f]
  have hPPi : ∫ z, f z ∂(P.prod P) = n / 2 := by
    rw [hPP, integral_smul_measure, integral_add_measure hA hB', integral_smul_measure,
      integral_smul_measure, integral_add_measure (hint_d _) (hint_d _),
      integral_add_measure (hint_d _) (hint_d _)]
    simp only [integral_dirac, f, sub_self, abs_zero, zero_sub, sub_zero, abs_neg,
      Nat.abs_cast, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring
  have hne : J ≠ P.prod P := by
    intro h
    have := hJ0
    rw [h, hPPi] at this
    linarith
  have hW : W₁ P P = 0 := by
    apply le_antisymm _ bot_le
    refine iInf_le_of_le ⟨J, hJc⟩ (le_of_eq ?_)
    show ∫⁻ z, edist z.1 z.2 ∂J = 0
    rw [lintegral_map' (by fun_prop) hdiag.aemeasurable]
    simp
  have hb := hB P P J hJc hne hint1 hint2
  rw [hW] at hb
  have hgap : meanGap P P J f = n / 2 := by
    show |(∫ z, f z ∂P.prod P) - ∫ z, f z ∂J| = n / 2
    rw [hPPi, hJ0, sub_zero, abs_of_pos (by positivity)]
  rw [hgap] at hb
  have := le_max_left (2 * B 0) 0
  linarith

end OMA.MO312334Proof

theorem OMA.solution : type_of% @OMA.S_mo_312334.main :=
  ⟨fun X _ _ _ P Q _ _ J hJ _ K f hf h1 h2 =>
    OMA.MO312334Proof.part1 X P Q J hJ K f hf h1 h2, OMA.MO312334Proof.part2⟩
