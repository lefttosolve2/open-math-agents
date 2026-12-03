import OMAStatements.S_arxiv_2203_06713
import Mathlib

/-!
A non-covering step at time `n` lies in a countable union of sets
`history Y xs ∩ {Y (n+1) = y}` with `xs (last) ⋖ y` false, each of measure
`μ (history Y xs) * 0 = 0`. So almost surely every step is a covering step and the rank grows by
one at each time. For the second part take `ν = μ.map (Y n)`: it is concentrated on the rank layer
`rank x + n`, and on that layer `Y n ω = y` and `∃ k, Y k ω = y` agree almost surely.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_06713.main := by
  intro S Ω _ _ _ _ _ μ _ Y hY T _ rank _ hcover hcompat hlaw
  have hA : ∀ n, ∀ᵐ ω ∂μ, Y n ω ⋖ Y (n + 1) ω := by
    intro n
    rw [ae_iff]
    have hU : μ (⋃ xs : Fin (n + 1) → S, ⋃ y : S,
        OMA.S_arxiv_2203_06713.history Y xs ∩
          {ω | Y (n + 1) ω = y ∧ ¬ (xs (Fin.last n) ⋖ y)}) = 0 := by
      refine measure_iUnion_null fun xs => measure_iUnion_null fun y => ?_
      by_cases h : xs (Fin.last n) ⋖ y
      · refine measure_mono_null (fun ω hω => ?_) measure_empty
        exact (hω.2.2 h).elim
      · have hT : T (xs (Fin.last n)) y = 0 := by
          by_contra hne
          exact h ((hcompat _ _).mp hne)
        have h0 : μ (OMA.S_arxiv_2203_06713.history Y xs ∩ {ω | Y (n + 1) ω = y}) = 0 := by
          rw [hlaw, hT, mul_zero]
        refine measure_mono_null (fun ω hω => ?_) h0
        exact ⟨hω.1, hω.2.1⟩
    refine measure_mono_null (fun ω hω => ?_) hU
    exact Set.mem_iUnion.mpr ⟨fun i => Y i ω,
      Set.mem_iUnion.mpr ⟨Y (n + 1) ω, fun _ => rfl, rfl, hω⟩⟩
  have hall : ∀ᵐ ω ∂μ, ∀ n, Y n ω ⋖ Y (n + 1) ω := ae_all_iff.mpr hA
  have hB : ∀ᵐ ω ∂μ, ∀ n, rank (Y n ω) = rank (Y 0 ω) + n := by
    filter_upwards [hall] with ω hω n
    induction n with
    | zero => rfl
    | succ k ih =>
      have := hcover _ _ (hω k)
      omega
  refine ⟨hB, fun x hx n => ?_⟩
  have hms : ∀ s : Set S, MeasurableSet s := fun s => s.to_countable.measurableSet
  have hrk : ∀ᵐ ω ∂μ, ∀ k, rank (Y k ω) = rank x + k := by
    filter_upwards [hB, hx] with ω h1 h2 k
    rw [h1, h2]
  refine ⟨μ.map (Y n), Measure.isProbabilityMeasure_map (hY n).aemeasurable, ?_, fun y hy => ?_⟩
  · rw [Measure.map_apply (hY n) (hms _)]
    have hmeas : MeasurableSet {ω | rank (Y n ω) = rank x + n} := (hY n) (hms {y | rank y = rank x + n})
    show μ {ω | rank (Y n ω) = rank x + n} = 1
    rw [← measure_univ (μ := μ)]
    exact (ae_iff_measure_eq hmeas.nullMeasurableSet).mp (hrk.mono fun ω hω => hω n)
  · rw [Measure.map_apply (hY n) (hms _)]
    apply measure_congr
    filter_upwards [hrk] with ω hω
    show (Y n ω = y) = (∃ k, Y k ω = y)
    apply propext
    constructor
    · intro h
      exact ⟨n, h⟩
    · rintro ⟨k, hk⟩
      have h1 := hω k
      rw [hk, hy] at h1
      have hkn : k = n := by omega
      rw [← hkn]
      exact hk
