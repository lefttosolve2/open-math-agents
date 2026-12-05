import OMAStatements.S_arxiv_2103_00102

namespace OMA.P_arxiv_2103_00102

open Filter OMA.S_arxiv_2103_00102
open scoped Topology

theorem solution : type_of% @OMA.S_arxiv_2103_00102.main := by
  intro X _ _ F V α _ hV _ hunion hα_pos hα_F htend hcont
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hxF : x ∈ F
  · rw [ContinuousAt, hα_F x hxF, Metric.tendsto_nhds]
    intro ε hε
    have hexp_cont : ContinuousAt Real.exp 0 := Real.continuous_exp.continuousAt
    rw [Metric.continuousAt_iff] at hexp_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := hexp_cont ε hε
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend δ hδ_pos
    let U : Set X := (⋃ n ∈ Finset.range N, V n)ᶜ
    have hU_open : IsOpen U :=
      (isClosed_biUnion_finset fun n _ => (hV n).1.isClosed).isOpen_compl
    have hxU : x ∈ U := by
      simp only [U, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      intro n _ hxV
      have hxFc : x ∈ Fᶜ := by rw [← hunion]; exact Set.mem_iUnion.mpr ⟨n, hxV⟩
      exact hxFc hxF
    refine Filter.mem_of_superset (hU_open.mem_nhds hxU) fun y hyU => ?_
    by_cases hyF : y ∈ F
    · simpa [hα_F y hyF] using hε
    · have hy_union : y ∈ ⋃ n, V n := by rw [hunion]; exact hyF
      obtain ⟨n, hyn⟩ := Set.mem_iUnion.mp hy_union
      have hn_ge : N ≤ n := by
        by_contra hlt
        apply hyU
        exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_of_not_ge hlt), hyn⟩
      have hlog_bdd : BddAbove (insert (0 : ℝ) ((fun z => |Real.log (α z)|) '' V n)) := by
        have hcompV : IsCompact (V n) := (hV n).1.isClosed.isCompact
        have hcont_log : ContinuousOn (fun z => |Real.log (α z)|) (V n) :=
          ((hcont n).log (fun z _ => (hα_pos z).ne')).abs
        exact (hcompV.image_of_continuousOn hcont_log).bddAbove.insert 0
      have hlog_le : |Real.log (α y)| ≤ logBound α (V n) :=
        le_csSup hlog_bdd (Set.mem_insert_of_mem 0 ⟨y, hyn, rfl⟩)
      have hbound_lt : logBound α (V n) < δ := by
        have h1 := hN n hn_ge
        rw [Real.dist_eq, sub_zero] at h1
        exact lt_of_le_of_lt (le_abs_self _) h1
      have hlog_lt : dist (Real.log (α y)) 0 < δ := by
        rw [Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt hlog_le hbound_lt
      have hexp := hδ hlog_lt
      simpa [Real.exp_log (hα_pos y), Real.exp_zero] using hexp
  · have hxU : x ∈ ⋃ n, V n := by rw [hunion]; exact hxF
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxU
    exact (hcont n).continuousAt ((hV n).1.isOpen.mem_nhds hxn)

end OMA.P_arxiv_2103_00102

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00102.main :=
  OMA.P_arxiv_2103_00102.solution
