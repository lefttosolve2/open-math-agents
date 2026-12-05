import OMAStatements.S_arxiv_2203_06713

namespace OMA.P_arxiv_2203_06713

open OMA.S_arxiv_2203_06713 MeasureTheory
open scoped ENNReal

theorem solution : type_of% @OMA.S_arxiv_2203_06713.main := by
  intro S Ω _ _ _ _ _ μ _ Y hY T _ rank _ hcover hcompat hlaw
  have hstep : ∀ n : ℕ, ∀ᵐ ω ∂μ, Y n ω ⋖ Y (n + 1) ω := by
    intro n
    rw [ae_iff]
    have hsub : {ω : Ω | ¬ (Y n ω ⋖ Y (n + 1) ω)} ⊆
        ⋃ p : {p : (Fin (n + 1) → S) × S // ¬ (p.1 (Fin.last n) ⋖ p.2)},
          (history Y p.1.1 ∩ {ω | Y (n + 1) ω = p.1.2}) := by
      intro ω hω
      refine Set.mem_iUnion.mpr ⟨⟨(fun i : Fin (n + 1) => Y i.val ω, Y (n + 1) ω), ?_⟩, ?_⟩
      · simpa [Fin.val_last] using hω
      · exact ⟨fun _ => rfl, rfl⟩
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun p => ?_
    rw [hlaw n p.1.1 p.1.2]
    have hT0 : T (p.1.1 (Fin.last n)) p.1.2 = 0 := by
      by_contra hne
      exact p.2 ((hcompat _ _).mp hne)
    rw [hT0, mul_zero]
  have hrank_ae : ∀ᵐ ω ∂μ, ∀ n : ℕ, rank (Y n ω) = rank (Y 0 ω) + n := by
    filter_upwards [ae_all_iff.mpr hstep] with ω hω n
    induction n with
    | zero => simp
    | succ k ih =>
      have hk := hcover _ _ (hω k)
      omega
  refine ⟨hrank_ae, ?_⟩
  intro x hx0 n
  refine ⟨μ.map (Y n), Measure.isProbabilityMeasure_map (hY n).aemeasurable, ?_, ?_⟩
  · have hmeas : MeasurableSet {y : S | rank y = rank x + n} :=
      MeasurableSet.of_discrete
    rw [Measure.map_apply (hY n) hmeas]
    have hae : ∀ᵐ ω ∂μ, ω ∈ Y n ⁻¹' {y : S | rank y = rank x + n} := by
      filter_upwards [hrank_ae, hx0] with ω hr h0
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hr n, h0]
    have hcompl : μ (Y n ⁻¹' {y : S | rank y = rank x + n})ᶜ = 0 := by
      rwa [ae_iff] at hae
    have huniv : μ (Y n ⁻¹' {y : S | rank y = rank x + n}) +
        μ (Y n ⁻¹' {y : S | rank y = rank x + n})ᶜ = μ Set.univ :=
      measure_add_measure_compl ((hY n) hmeas)
    rw [hcompl, add_zero, measure_univ] at huniv
    exact huniv
  · intro y hy
    rw [Measure.map_apply (hY n) (measurableSet_singleton y)]
    refine measure_congr ?_
    filter_upwards [hrank_ae, hx0] with ω hr h0
    simp only [eq_iff_iff]
    constructor
    · intro hYn
      exact ⟨n, hYn⟩
    · rintro ⟨k, hYk⟩
      have hk : rank x + k = rank x + n := by
        calc
          rank x + k = rank (Y 0 ω) + k := by rw [h0]
          _ = rank (Y k ω) := (hr k).symm
          _ = rank y := by rw [hYk]
          _ = rank x + n := hy
      have hkn : k = n := by omega
      rwa [← hkn]

end OMA.P_arxiv_2203_06713

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_06713.main :=
  OMA.P_arxiv_2203_06713.solution
