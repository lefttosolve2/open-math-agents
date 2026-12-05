import OMAStatements.S_arxiv_2203_06713
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_06713.main := by
  intro S Ω _ _ _ _ _ μ _ Y hY T hstochastic rank hrank hcover hcompat hlaw
  -- Step A: almost surely every step is a covering step
  have hA : ∀ᵐ ω ∂μ, ∀ n, Y n ω ⋖ Y (n + 1) ω := by
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    apply measure_mono_null
      (t := ⋃ (xs : Fin (n + 1) → S), ⋃ (y : S), ⋃ (_ : ¬ xs (Fin.last n) ⋖ y),
        (OMA.S_arxiv_2203_06713.history Y xs ∩ {ω | Y (n + 1) ω = y}))
    · intro ω hω
      simp only [Set.mem_iUnion]
      refine ⟨fun i => Y i ω, Y (n + 1) ω, ?_, ?_, rfl⟩
      · simpa using hω
      · intro i
        rfl
    · rw [measure_iUnion_null_iff]
      intro xs
      rw [measure_iUnion_null_iff]
      intro y
      rw [measure_iUnion_null_iff]
      intro hxy
      rw [hlaw]
      have hT : T (xs (Fin.last n)) y = 0 := by
        by_contra h
        exact hxy ((hcompat _ _).mp h)
      rw [hT, mul_zero]
  -- Step B: the rank grows by one at each step
  have h1 : ∀ᵐ ω ∂μ, ∀ n, rank (Y n ω) = rank (Y 0 ω) + n := by
    filter_upwards [hA] with ω hω n
    induction n with
    | zero => rfl
    | succ k ih =>
      have hk := hcover _ _ (hω k)
      omega
  refine ⟨h1, ?_⟩
  -- Step C: the time-n marginal is the hitting distribution on the rank layer
  intro x hx n
  have hmeas : ∀ s : Set S, MeasurableSet s := fun s => (Set.to_countable s).measurableSet
  refine ⟨Measure.map (Y n) μ, Measure.isProbabilityMeasure_map (hY n).aemeasurable, ?_, ?_⟩
  · rw [Measure.map_apply (hY n) (hmeas _)]
    have hu : (Y n ⁻¹' {y | rank y = rank x + n}) =ᵐ[μ] Set.univ := by
      rw [Filter.eventuallyEq_univ]
      filter_upwards [h1, hx] with ω hω h0
      have hn := hω n
      rw [h0] at hn
      exact hn
    rw [measure_congr hu, measure_univ]
  · intro y hy
    rw [Measure.map_apply (hY n) (hmeas _)]
    apply measure_congr
    rw [Filter.eventuallyEq_set]
    filter_upwards [h1, hx] with ω hω h0
    constructor
    · intro h
      exact ⟨n, h⟩
    · rintro ⟨k, hk⟩
      have hkk := hω k
      rw [h0, hk] at hkk
      have hkn : k = n := by omega
      subst hkn
      exact hk
