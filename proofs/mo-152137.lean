import OMAStatements.S_mo_152137
import Mathlib

namespace OMA.MO152137

open MeasureTheory OMA.S_mo_152137

theorem forward (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ)
    (X Y : Ω → (Fin d → ℝ) → ℝ) (hX : Admissible X) (hY : Admissible Y)
    (h : IsModification P X Y) : GenEq P X Y := by
  have hmeas : MeasurableSet {p : Ω × (Fin d → ℝ) | X p.1 p.2 = Y p.1 p.2} :=
    measurableSet_eq_fun hX.1 hY.1
  have h1 : ∀ t : Fin d → ℝ, ∀ᵐ ω ∂P, X ω t = Y ω t := by
    intro t
    have hs : MeasurableSet {ω | X ω t = Y ω t} :=
      measurableSet_eq_fun (hX.1.comp (measurable_id.prodMk measurable_const))
        (hY.1.comp (measurable_id.prodMk measurable_const))
    have := (prob_compl_eq_zero_iff hs).mpr (h t)
    rw [ae_iff]
    simpa [Set.compl_def] using this
  have h2 : ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume : Measure (Fin d → ℝ)), X ω t = Y ω t :=
    (Measure.ae_ae_comm (μ := P) (ν := (volume : Measure (Fin d → ℝ))) hmeas).mpr
      (Filter.Eventually.of_forall h1)
  have h3 : ∀ᵐ ω ∂P, ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      HasCompactSupport φ → pairing X ω φ = pairing Y ω φ := by
    filter_upwards [h2] with ω hω
    intro φ _ _
    unfold pairing
    apply integral_congr_ae
    filter_upwards [hω] with t ht
    rw [ht]
  unfold GenEq
  rw [measure_congr (ae_eq_univ.mpr ?_), measure_univ]
  exact mem_ae_iff.mp h3

theorem converse_fails : ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (d : ℕ)
    (X Y : Ω → (Fin d → ℝ) → ℝ), Admissible X → Admissible Y →
    GenEq P X Y → IsModification P X Y) := by
  intro H
  let Y : Unit → (Fin 1 → ℝ) → ℝ := fun _ t => if t = 0 then 1 else 0
  have hYae : ∀ ω, Y ω =ᵐ[volume] (fun _ => (0 : ℝ)) := by
    intro ω
    have hnull : (volume : Measure (Fin 1 → ℝ)) {0} = 0 := measure_singleton 0
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null ?_ hnull
    intro t ht
    simp only [Set.mem_ofPred_eq, Y] at ht
    by_contra hne
    exact ht (if_neg hne)
  have hX : Admissible (fun (_ : Unit) (_ : Fin 1 → ℝ) => (0 : ℝ)) :=
    ⟨measurable_const, fun _ => locallyIntegrable_zero⟩
  have hY : Admissible Y := by
    refine ⟨?_, fun ω => locallyIntegrable_zero.congr (hYae ω).symm⟩
    have : Function.uncurry Y = fun p : Unit × (Fin 1 → ℝ) => if p.2 = 0 then (1 : ℝ) else 0 := by
      funext p; rfl
    rw [this]
    exact Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_const
      measurable_const
  have hG : GenEq (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1 → ℝ) => (0 : ℝ)) Y := by
    unfold GenEq
    have : {ω : Unit | ∀ φ : (Fin 1 → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
        HasCompactSupport φ →
        pairing (fun (_ : Unit) (_ : Fin 1 → ℝ) => (0 : ℝ)) ω φ = pairing Y ω φ} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro φ _ _
      unfold pairing
      apply integral_congr_ae
      filter_upwards [hYae ω] with t ht
      simp [ht]
    rw [this, measure_univ]
  have := H Unit (Measure.dirac ()) 1 _ Y hX hY hG 0
  simp [Y] at this

theorem continuous_case (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d : ℕ) (X Y : Ω → (Fin d → ℝ) → ℝ) (hX : Admissible X) (hY : Admissible Y)
    (hcX : ∀ ω, Continuous (X ω)) (hcY : ∀ ω, Continuous (Y ω))
    (h : GenEq P X Y) : IsModification P X Y := by
  intro t
  apply le_antisymm prob_le_one
  rw [← h]
  apply measure_mono
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hae : X ω =ᵐ[volume] Y ω := by
    apply ae_eq_of_integral_contDiff_smul_eq (hX.2 ω) (hY.2 ω)
    intro g hg hgs
    have := hω g hg hgs
    unfold pairing at this
    simp only [smul_eq_mul]
    simpa [mul_comm] using this
  have := (Continuous.ae_eq_iff_eq volume (hcX ω) (hcY ω)).mp hae
  rw [this]

end OMA.MO152137

theorem OMA.solution : type_of% @OMA.S_mo_152137.main :=
  ⟨OMA.MO152137.forward, OMA.MO152137.converse_fails, OMA.MO152137.continuous_case⟩
