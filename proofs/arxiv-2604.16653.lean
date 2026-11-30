import OMAStatements.S_arxiv_2604_16653

open MeasureTheory
open scoped BigOperators ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_16653.main := by
  classical
  intro X Y _ _ _ _ _ _ _ _ μ f g hμ hfg
  obtain ⟨m, a, x, _, hinj, rfl⟩ := hμ
  have hmap (h : X → Y) :
      Measure.map h (∑ i, a i • Measure.dirac (x i)) =
        ∑ i, a i • Measure.dirac (h (x i)) := by
    have haemeas : AEMeasurable h (∑ i, a i • Measure.dirac (x i)) := by
      rw [← Measure.sum_fintype, aemeasurable_sum_measure_iff]
      intro i
      exact aemeasurable_dirac.smul_measure (a i)
    rw [Measure.map_finset_sum' haemeas]
    simp
  rw [hmap f, hmap g] at hfg
  have hmass (h : Fin m → Y) (z : Y) :
      (∑ i, a i • Measure.dirac (h i)) {z} =
        ∑ i ∈ Finset.univ.filter (fun i => h i = z), a i := by
    rw [Measure.finsetSum_apply, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : h i = z <;> simp [Measure.smul_apply, hi]
  have hsupport : (∑ i, a i • Measure.dirac (x i)).support ⊆ Set.range x := by
    apply Measure.support_subset_of_isClosed (Set.finite_range x).isClosed
    change (∑ i, a i • Measure.dirac (x i)) (Set.range x)ᶜ = 0
    rw [Measure.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro i _
    simp [Measure.smul_apply]
  intro y hy
  obtain ⟨i, rfl⟩ := hsupport hy
  have heq := congrArg (fun ν : Measure Y => ν {f (x i)}) hfg
  change (∑ i, a i • Measure.dirac ((f ∘ x) i)) {f (x i)} =
    (∑ i, a i • Measure.dirac ((g ∘ x) i)) {f (x i)} at heq
  rw [hmass (f ∘ x), hmass (g ∘ x)] at heq
  have hsets := hinj heq
  have hi : i ∈ Finset.univ.filter (fun j => f (x j) = f (x i)) := by simp
  have hi' := hsets ▸ hi
  exact (Finset.mem_filter.mp hi').2.symm
