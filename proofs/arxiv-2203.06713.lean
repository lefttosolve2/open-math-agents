import OMAStatements.S_arxiv_2203_06713

-- Problem: Joint $q$-moments and shift invariance for the multi-species $q$-TAZRP on the infinite line
-- Upstream: formal-conjectures statements/arxiv-2203.06713.lean:0 (declaration OMA.S_arxiv_2203_06713.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory
open scoped ENNReal
open OMA.S_arxiv_2203_06713

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_06713.main := by
  intro S Ω _ _ _ _ _ μ _ Y hY T _ rank _ hcover hcompat hlaw
  classical
  have hA : ∀ n, ∀ᵐ ω ∂μ, Y n ω ⋖ Y (n + 1) ω := by
    intro n
    rw [ae_iff]
    let B : (Fin (n + 1) → S) × S → Set Ω := fun p =>
      if p.1 (Fin.last n) ⋖ p.2 then ∅ else history Y p.1 ∩ {ω | Y (n + 1) ω = p.2}
    apply measure_mono_null (t := ⋃ p, B p)
    · intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      rw [Set.mem_iUnion]
      refine ⟨(fun i => Y i ω, Y (n + 1) ω), ?_⟩
      simp only [B, Fin.val_last]
      rw [if_neg hω]
      exact ⟨fun i => rfl, rfl⟩
    · apply measure_iUnion_null
      intro p
      simp only [B]
      split_ifs with h
      · simp
      · rw [hlaw]
        have : T (p.1 (Fin.last n)) p.2 = 0 := by
          by_contra h'
          exact h ((hcompat _ _).mp h')
        rw [this, mul_zero]
  have hB : ∀ᵐ ω ∂μ, ∀ n, rank (Y n ω) = rank (Y 0 ω) + n := by
    have := ae_all_iff.mpr hA
    filter_upwards [this] with ω hω
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← hcover _ _ (hω n), ih]; ring
  refine ⟨hB, ?_⟩
  intro x h0 n
  have hmeas : ∀ s : Set S, MeasurableSet s := fun s => s.to_countable.measurableSet
  refine ⟨μ.map (Y n), Measure.isProbabilityMeasure_map (hY n).aemeasurable, ?_, ?_⟩
  · rw [Measure.map_apply (hY n) (hmeas _)]
    have hae : ∀ᵐ ω ∂μ, ω ∈ Y n ⁻¹' {y | rank y = rank x + n} := by
      filter_upwards [hB, h0] with ω hω h0ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [hω n, h0ω]
    have h2 := (ae_iff_measure_eq ((hY n) (hmeas _)).nullMeasurableSet).mp hae
    rw [measure_univ] at h2
    exact h2
  · intro y hy
    rw [Measure.map_apply (hY n) (hmeas _)]
    apply measure_congr
    rw [Filter.eventuallyEq_set]
    filter_upwards [hB, h0] with ω hω h0ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · intro h; exact ⟨n, h⟩
    · rintro ⟨k, hk⟩
      have h1 := hω k
      rw [hk, h0ω, hy] at h1
      have : k = n := by omega
      rw [← this]; exact hk
