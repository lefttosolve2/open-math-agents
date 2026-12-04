import OMAStatements.S_arxiv_2203_06713

namespace OMA.X_arxiv_2203_06713
open MeasureTheory OMA.S_arxiv_2203_06713
open scoped ENNReal

theorem step_cover {S Ω : Type*} [PartialOrder S] [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : ℕ → Ω → S) (T : S → S → ℝ≥0∞)
    (hcompat : ∀ u v, T u v ≠ 0 ↔ u ⋖ v)
    (hlaw : ∀ (n : ℕ) (xs : Fin (n + 1) → S) (y : S),
      μ (history Y xs ∩ {ω | Y (n + 1) ω = y}) =
        μ (history Y xs) * T (xs (Fin.last n)) y) (n : ℕ) :
    ∀ᵐ ω ∂μ, Y n ω ⋖ Y (n + 1) ω := by
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ (xs : Fin (n + 1) → S) (y : S),
    ⋃ (_ : ¬ xs (Fin.last n) ⋖ y), history Y xs ∩ {ω | Y (n + 1) ω = y}) ?_ ?_
  · intro ω hω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun i => Y i ω, Y (n + 1) ω, ?_, ?_, rfl⟩
    · simpa using hω
    · intro i; rfl
  · refine measure_iUnion_null fun xs => measure_iUnion_null fun y => measure_iUnion_null fun h => ?_
    rw [hlaw]
    have : T (xs (Fin.last n)) y = 0 := by
      by_contra h'
      exact h ((hcompat _ _).mp h')
    rw [this, mul_zero]

end OMA.X_arxiv_2203_06713

open MeasureTheory OMA.X_arxiv_2203_06713 OMA.S_arxiv_2203_06713 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_06713.main := by
  intro S Ω _ _ _ _ _ μ _ Y hY T hstoch rank hrank hcover hcompat hlaw
  have hall : ∀ᵐ ω ∂μ, ∀ n, Y n ω ⋖ Y (n + 1) ω :=
    ae_all_iff.mpr (step_cover μ Y T hcompat hlaw)
  have hA : ∀ᵐ ω ∂μ, ∀ n, rank (Y n ω) = rank (Y 0 ω) + n := by
    filter_upwards [hall] with ω hω n
    induction n with
    | zero => simp
    | succ k ih => rw [← hcover _ _ (hω k), ih]; ring
  refine ⟨hA, fun x hx n => ?_⟩
  have hgood : ∀ᵐ ω ∂μ, ∀ k, rank (Y k ω) = rank x + k := by
    filter_upwards [hA, hx] with ω h1 h2 k
    rw [h1, h2]
  have hms : ∀ s : Set S, MeasurableSet s := fun s => s.to_countable.measurableSet
  have : IsProbabilityMeasure (μ.map (Y n)) := Measure.isProbabilityMeasure_map (hY n).aemeasurable
  refine ⟨μ.map (Y n), inferInstance, ?_, ?_⟩
  · rw [Measure.map_apply (hY n) (hms _)]
    rw [← prob_compl_eq_zero_iff ((hY n) (hms _))]
    exact ae_iff.mp (by filter_upwards [hgood] with ω hω; exact hω n)
  · intro y hy
    rw [Measure.map_apply (hY n) (hms _)]
    apply measure_congr
    filter_upwards [hgood] with ω hω
    apply propext
    show Y n ω = y ↔ ∃ k, Y k ω = y
    constructor
    · intro h; exact ⟨n, h⟩
    · rintro ⟨k, hk⟩
      have := hω k
      rw [hk, hy] at this
      have hkn : k = n := by omega
      rw [← hkn]; exact hk
