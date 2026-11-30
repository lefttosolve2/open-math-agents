import OMAStatements.S_mo_289832

-- Problem: Recognizing "complete" $\sigma$-algebras
-- Upstream: formal-conjectures statements/mo-289832.lean:0 (declaration OMA.S_mo_289832.main)
-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_289832.main := by
  classical
  intro α _ X hne hdown hunion hcomp
  have hempty : (∅ : Set α) ∈ X := by
    rcases hne with ⟨A, hA⟩
    exact hdown A hA ∅ (Set.empty_subset A)
  have hunion2 : ∀ A B : Set α, A ∈ X → B ∈ X → A ∪ B ∈ X := by
    intro A B hA hB
    let f : ℕ → Set α := fun n => if n = 0 then A else B
    have hf : ∀ n, f n ∈ X := by
      intro n
      by_cases h0 : n = 0 <;> simp [f, h0, hA, hB]
    have hU : (⋃ n, f n) ∈ X := hunion f hf
    have heq : A ∪ B = ⋃ n, f n := by
      ext x
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (hx | hx)
        · exact ⟨0, by simp [f, hx]⟩
        · exact ⟨1, by simp [f, hx]⟩
      · rintro ⟨n, hn⟩
        by_cases h0 : n = 0
        · left; simpa [f, h0] using hn
        · right; simpa [f, h0] using hn
    rwa [heq]
  let m : (s : Set α) → MeasurableSet s → ℝ≥0∞ := fun s _ => if s ∈ X then 0 else ⊤
  have hm_empty : m ∅ MeasurableSet.empty = 0 := by
    simp [m, hempty]
  have hm_iUnion :
      ∀ (f : ℕ → Set α) (hf : ∀ i, MeasurableSet (f i)),
        Pairwise (Function.onFun Disjoint f) →
        m (⋃ i, f i) (MeasurableSet.iUnion hf) = ∑' i, m (f i) (hf i) := by
    intro f hf _
    by_cases hall : ∀ i, f i ∈ X
    · have hU : (⋃ i, f i) ∈ X := hunion f hall
      simp [m, hU, hall]
    · push_neg at hall
      rcases hall with ⟨i₀, hi₀⟩
      have hU : (⋃ i, f i) ∉ X := by
        intro hmem
        exact hi₀ (hdown _ hmem (f i₀) (Set.subset_iUnion f i₀))
      have htsum : (∑' i, m (f i) (hf i)) = ⊤ := by
        refine top_le_iff.mp ?_
        have hle : m (f i₀) (hf i₀) ≤ ∑' i, m (f i) (hf i) := ENNReal.le_tsum i₀
        simpa [m, hi₀] using hle
      simp [m, hU, htsum]
  refine ⟨MeasureTheory.Measure.ofMeasurable m hm_empty hm_iUnion, ?_⟩
  ext N
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hN
    rcases hcomp N hN with ⟨N', hN', _, hmeas⟩
    refine ⟨N ∪ N', hmeas, Set.subset_union_left, ?_⟩
    rw [MeasureTheory.Measure.ofMeasurable_apply _ hmeas]
    simp [m, hunion2 N N' hN hN']
  · rintro ⟨N', hmeas, hsub, hzero⟩
    rw [MeasureTheory.Measure.ofMeasurable_apply _ hmeas] at hzero
    have hN'X : N' ∈ X := by
      by_contra hnot
      simp [m, hnot] at hzero
    exact hdown N' hN'X N hsub
