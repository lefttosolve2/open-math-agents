import OMAStatements.S_arxiv_2203_06713

/-!
# Hitting probabilities at a fixed rank
Credit: @Oceanswave

Following Kuan, Lemma 4.6, the chain takes one covering step at each time.
Each forbidden extension of a finite history is null by the prescribed
transition law. Countability allows all these exclusions simultaneously,
so the rank on almost every entire path determines the time of any visit.
-/

open MeasureTheory Filter OMA.S_arxiv_2203_06713

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_06713.main := by
  intro S Ω _ _ _ _ _ μ _ Y hY T _ rank _ hcover hcompat hlaw
  have good (n : ℕ) (xs : Fin (n+1) → S) (y : S) :
      ∀ᵐ ω ∂μ, ω ∈ history Y xs → Y (n+1) ω=y → xs (Fin.last n) ⋖ y := by
    by_cases h : xs (Fin.last n) ⋖ y
    · exact Eventually.of_forall (fun _ _ _ => h)
    · have zero : T (xs (Fin.last n)) y = 0 := by
        by_contra hT
        exact h ((hcompat _ _).1 hT)
      have null := hlaw n xs y
      rw [zero,mul_zero] at null
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with ω hω
      exact fun hx hy => (hω ⟨hx,hy⟩).elim
  have steps (n : ℕ) : ∀ᵐ ω ∂μ, Y n ω ⋖ Y (n+1) ω := by
    have H : ∀ᵐ ω ∂μ, ∀ (xs : Fin (n+1) → S) (y : S),
        ω ∈ history Y xs → Y (n+1) ω=y → xs (Fin.last n) ⋖ y := by
      exact ae_all_iff.mpr (fun xs => ae_all_iff.mpr (good n xs))
    filter_upwards [H] with ω h
    exact h (fun i => Y i.val ω) (Y (n+1) ω) (fun _ => rfl) rfl
  have ranks : ∀ᵐ ω ∂μ, ∀ n, rank (Y n ω) = rank (Y 0 ω)+n := by
    filter_upwards [ae_all_iff.mpr steps] with ω h n
    induction n with
    | zero => simp
    | succ n => have := hcover _ _ (h n); omega
  refine ⟨ranks,?_⟩
  intro x start n
  let ν := Measure.map (Y n) μ
  have prob : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hY n).aemeasurable
  refine ⟨ν,prob,?_,?_⟩
  · let layer := {y | rank y=rank x+n}
    have meas : MeasurableSet layer := (Set.to_countable layer).measurableSet
    change μ.map (Y n) layer = 1
    rw [Measure.map_apply (hY n) meas]
    apply (mem_ae_iff_prob_eq_one (meas.preimage (hY n))).mp
    filter_upwards [ranks,start] with ω hr hs
    exact (hr n).trans (by rw [hs])
  · intro y hy
    change μ.map (Y n) {y} = _
    rw [Measure.map_apply (hY n) (measurableSet_singleton y)]
    apply measure_congr
    filter_upwards [ranks,start] with ω hr hs
    apply propext
    change (Y n ω=y) ↔ ∃ k, Y k ω=y
    constructor
    · exact fun h => ⟨n,h⟩
    · rintro ⟨k,h⟩
      have eqn := hr k
      rw [h,hy,hs] at eqn
      exact (show k=n by omega) ▸ h
