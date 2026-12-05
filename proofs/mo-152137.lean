import OMAStatements.S_mo_152137

/-!
# MathOverflow 152137: modifications vs. equality as generalized processes

1. A modification is equal as a generalized process: by joint measurability the set
   `{(ω, t) | X ω t ≠ Y ω t}` is measurable, and each of its `t`-sections is `P`-null, so it is
   null for `P ⊗ volume` (`Measure.prod_apply_symm`). Hence for `P`-a.e. `ω` the paths agree
   Lebesgue-a.e. (`Measure.ae_ae_of_ae_prod`), so all pairings agree (`integral_congr_ae`).
2. The converse fails: on `Ω = Unit` with `d = 1`, take `X = 0` and `Y = indicator of {0}`.
   `Y` vanishes Lebesgue-a.e., so all pairings agree, but `P (X 0 = Y 0) = 0`.
3. For continuous paths it holds: on the full-outer-measure event of equal pairings, the
   fundamental lemma of distributions (`ae_eq_of_integral_contDiff_smul_eq`) gives `X ω = Y ω`
   a.e., and continuity upgrades this to equality everywhere (`Continuous.ae_eq_iff_eq`); the
   event `{X t = Y t}` contains that event, so it has measure `1`.
-/

namespace OMA.S_mo_152137
open MeasureTheory

section W4

lemma w4full {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (S : Set Ω)
    (h : ∀ᵐ ω ∂P, ω ∈ S) : P S = 1 := by
  apply le_antisymm prob_le_one
  have h0 : P Sᶜ = 0 := by rw [ae_iff] at h; exact h
  calc (1 : ENNReal) = P Set.univ := measure_univ.symm
    _ ≤ P S + P Sᶜ := by rw [← Set.union_compl_self S]; exact measure_union_le _ _
    _ = P S := by rw [h0, add_zero]

lemma w4part1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ)
    (X Y : Ω → (Fin d → ℝ) → ℝ) (hX : Admissible X) (hY : Admissible Y)
    (hm : IsModification P X Y) : GenEq P X Y := by
  have hD : MeasurableSet {p : Ω × (Fin d → ℝ) | Function.uncurry X p = Function.uncurry Y p} :=
    measurableSet_eq_fun hX.1 hY.1
  have hprod : ∀ᵐ p ∂(P.prod (volume : Measure (Fin d → ℝ))),
      Function.uncurry X p = Function.uncurry Y p := by
    rw [ae_iff]
    have e : {a : Ω × (Fin d → ℝ) | ¬ Function.uncurry X a = Function.uncurry Y a} =
        {p : Ω × (Fin d → ℝ) | Function.uncurry X p = Function.uncurry Y p}ᶜ := rfl
    rw [e, Measure.prod_apply_symm hD.compl]
    have : ∀ t : Fin d → ℝ, P ((fun ω => (ω, t)) ⁻¹'
        {p : Ω × (Fin d → ℝ) | Function.uncurry X p = Function.uncurry Y p}ᶜ) = 0 := by
      intro t
      have hmt : MeasurableSet {ω | X ω t = Y ω t} :=
        measurableSet_eq_fun (hX.1.comp measurable_prodMk_right) (hY.1.comp measurable_prodMk_right)
      have := (prob_compl_eq_zero_iff hmt).mpr (hm t)
      simpa using this
    simp only [this, lintegral_zero]
  have hae := Measure.ae_ae_of_ae_prod hprod
  unfold GenEq
  apply w4full
  filter_upwards [hae] with ω hω
  intro φ _ _
  unfold pairing
  apply integral_congr_ae
  filter_upwards [hω] with t ht
  simp only [Function.uncurry_apply_pair] at ht
  rw [ht]

lemma w4part3 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ)
    (X Y : Ω → (Fin d → ℝ) → ℝ) (hX : Admissible X) (hY : Admissible Y)
    (hXc : ∀ ω, Continuous (X ω)) (hYc : ∀ ω, Continuous (Y ω))
    (hg : GenEq P X Y) : IsModification P X Y := by
  intro t
  apply le_antisymm prob_le_one
  rw [← hg]
  apply measure_mono
  intro ω hω
  have hae : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), X ω x = Y ω x := by
    apply ae_eq_of_integral_contDiff_smul_eq (hX.2 ω) (hY.2 ω)
    intro g hg1 hg2
    have := hω g hg1 hg2
    unfold pairing at this
    simpa [smul_eq_mul, mul_comm] using this
  have := (Continuous.ae_eq_iff_eq volume (hXc ω) (hYc ω)).mp hae
  show X ω t = Y ω t
  rw [this]

lemma w4part2 : ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ)
        (X Y : Ω → (Fin d → ℝ) → ℝ), Admissible X → Admissible Y →
        GenEq P X Y → IsModification P X Y) := by
  intro h
  let X : Unit → (Fin 1 → ℝ) → ℝ := fun _ _ => 0
  let Y : Unit → (Fin 1 → ℝ) → ℝ := fun _ t => if t = 0 then 1 else 0
  have hY0 : ∀ ω, Y ω =ᵐ[volume] 0 := by
    intro ω
    rw [Filter.EventuallyEq, ae_iff]
    apply measure_mono_null (t := {(0 : Fin 1 → ℝ)})
    · intro t ht
      rw [Set.mem_singleton_iff]
      by_contra hne
      apply ht
      simp [Y, hne]
    · exact measure_singleton _
  have hXa : Admissible X := ⟨measurable_const, fun _ => locallyIntegrable_zero⟩
  have hYa : Admissible Y := by
    refine ⟨?_, fun ω => (locallyIntegrable_zero).congr (hY0 ω).symm⟩
    apply Measurable.ite _ measurable_const measurable_const
    exact measurableSet_eq_fun measurable_snd measurable_const
  have hgen : GenEq (Measure.dirac ()) X Y := by
    unfold GenEq
    have : {ω : Unit | ∀ φ : (Fin 1 → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
        HasCompactSupport φ → pairing X ω φ = pairing Y ω φ} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro φ _ _
      unfold pairing
      apply integral_congr_ae
      filter_upwards [hY0 ω] with t ht
      simp [X, ht]
    rw [this, measure_univ]
  have := h Unit (Measure.dirac ()) 1 X Y hXa hYa hgen 0
  simp [X, Y] at this
end W4

theorem w4main :
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ)
        (X Y : Ω → (Fin d → ℝ) → ℝ), Admissible X → Admissible Y →
        IsModification P X Y → GenEq P X Y) ∧
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ)
        (X Y : Ω → (Fin d → ℝ) → ℝ), Admissible X → Admissible Y →
        GenEq P X Y → IsModification P X Y) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ)
        (X Y : Ω → (Fin d → ℝ) → ℝ), Admissible X → Admissible Y →
        (∀ ω, Continuous (X ω)) → (∀ ω, Continuous (Y ω)) →
        GenEq P X Y → IsModification P X Y) :=
  ⟨w4part1, w4part2, w4part3⟩

end OMA.S_mo_152137

theorem OMA.solution : type_of% @OMA.S_mo_152137.main := by
  exact OMA.S_mo_152137.w4main
