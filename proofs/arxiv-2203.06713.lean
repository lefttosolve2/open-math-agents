import OMAStatements.S_arxiv_2203_06713

open MeasureTheory
open OMA.S_arxiv_2203_06713 (history)

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_06713.main := by
  classical
  intro S Ω _ _ _ _ _ μ _ Y hY T hstochastic rank hrank hcover hcompat hlaw
  have hstep : ∀ᵐ ω ∂μ, ∀ n : ℕ, Y n ω ⋖ Y (n + 1) ω := by
    apply ae_all_iff.mpr
    intro n
    rw [ae_iff]
    let bad : {p : (Fin (n + 1) → S) × S // ¬ (p.1 (Fin.last n) ⋖ p.2)} → Set Ω :=
      fun p => history Y p.val.1 ∩ {ω | Y (n + 1) ω = p.val.2}
    have hnull : ∀ p, μ (bad p) = 0 := by
      intro p
      have hzero : T (p.val.1 (Fin.last n)) p.val.2 = 0 := by
        by_contra hnonzero
        exact p.property ((hcompat _ _).mp hnonzero)
      change μ (history Y p.val.1 ∩ {ω | Y (n + 1) ω = p.val.2}) = 0
      rw [hlaw, hzero, mul_zero]
    apply measure_mono_null _ (measure_iUnion_null_iff.mpr hnull)
    intro ω hω
    change ¬ Y n ω ⋖ Y (n + 1) ω at hω
    let p : {p : (Fin (n + 1) → S) × S // ¬ (p.1 (Fin.last n) ⋖ p.2)} :=
      ⟨⟨fun i => Y i ω, Y (n + 1) ω⟩, by simpa only [Fin.val_last] using hω⟩
    exact Set.mem_iUnion.mpr ⟨p, ⟨fun _ => rfl, rfl⟩⟩
  have hranks : ∀ᵐ ω ∂μ, ∀ n : ℕ, rank (Y n ω) = rank (Y 0 ω) + n := by
    filter_upwards [hstep] with ω hω
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        rank (Y (n + 1) ω) = rank (Y n ω) + 1 := (hcover _ _ (hω n)).symm
        _ = rank (Y 0 ω) + (n + 1) := by rw [ih, Nat.add_assoc]
  refine ⟨hranks, ?_⟩
  intro x hx n
  refine ⟨μ.map (Y n), Measure.isProbabilityMeasure_map (hY n).aemeasurable, ?_, ?_⟩
  · have hlayer : MeasurableSet {y : S | rank y = rank x + n} :=
      (Set.to_countable _).measurableSet
    rw [Measure.map_apply (hY n) hlayer, ← measure_univ (μ := μ)]
    apply measure_congr
    filter_upwards [hranks, hx] with ω hω hxω
    change (rank (Y n ω) = rank x + n) = True
    simp [hω n, hxω]
  · intro y hy
    rw [Measure.map_apply (hY n) (measurableSet_singleton y)]
    apply measure_congr
    filter_upwards [hranks, hx] with ω hω hxω
    change (Y n ω = y) = (∃ k, Y k ω = y)
    apply propext
    constructor
    · exact fun heq => ⟨n, heq⟩
    · rintro ⟨k, hk⟩
      have hr := hω k
      rw [hk, hxω, hy] at hr
      have hkn : k = n := (Nat.add_left_cancel hr).symm
      simpa only [hkn] using hk
