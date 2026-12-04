import OMAStatements.S_arxiv_2103_00102

-- Problem: A characterization of the product of the rationals and complete Erdos space (a gluing lemma)
-- Upstream: formal-conjectures statements/arxiv-2103.00102.lean:0 (declaration OMA.S_arxiv_2103_00102.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)
-- Off F the point lies in an open piece V n where alpha is continuous. At a point of F, given eps take
-- N with logBound (V n) < log (1 + eps) for n >= N; the complement of V 0, ..., V (N-1) is an open
-- neighbourhood on which alpha is within eps of 1. Compactness only makes the suprema genuine.

open OMA.S_arxiv_2103_00102 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00102.main := by
  intro X _ _ F V α hF hV hdisj hunion hpos hF1 hlim hcont
  have bdd : ∀ n, BddAbove (insert 0 ((fun x => |Real.log (α x)|) '' V n)) := fun n =>
    ((hV n).1.1.isCompact.bddAbove_image
      (((hcont n).log fun x _ => (hpos x).ne').abs)).insert 0
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ F
  · rw [ContinuousAt, hF1 x hx, Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
    have hxU : x ∈ ⋂ n ∈ Finset.range N, (V n)ᶜ := by
      refine Set.mem_iInter₂.mpr fun n _ hxn => ?_
      have : x ∈ Fᶜ := by
        rw [← hunion]
        exact Set.mem_iUnion.mpr ⟨n, hxn⟩
      exact this hx
    have hU : IsOpen (⋂ n ∈ Finset.range N, (V n)ᶜ) :=
      isOpen_biInter_finset fun n _ => (hV n).1.1.isOpen_compl
    filter_upwards [hU.mem_nhds hxU] with y hy
    by_cases hyF : y ∈ F
    · rw [hF1 y hyF]
      simpa using hε
    · have hyU : y ∈ ⋃ n, V n := by
        rw [hunion]
        exact hyF
      obtain ⟨n, hyn⟩ := Set.mem_iUnion.mp hyU
      have hnN : N ≤ n := by
        by_contra h
        exact (Set.mem_iInter₂.mp hy n (Finset.mem_range.mpr (not_le.mp h))) hyn
      have hle : |Real.log (α y)| ≤ logBound α (V n) :=
        le_csSup (bdd n) (Set.mem_insert_of_mem _ ⟨y, hyn, rfl⟩)
      have hlt := lt_of_le_of_lt hle (hN n hnN)
      rw [abs_lt] at hlt
      have h1 : α y < 1 + ε := (Real.log_lt_log_iff (hpos y) (by linarith)).mp hlt.2
      have h2 : (1 + ε)⁻¹ < α y := by
        have h3 : Real.log ((1 + ε)⁻¹) < Real.log (α y) := by
          rw [Real.log_inv]
          exact hlt.1
        exact (Real.log_lt_log_iff (inv_pos.mpr (by linarith)) (hpos y)).mp h3
      have h4 : 1 - ε ≤ (1 + ε)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith)]
        nlinarith
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  · have hxU : x ∈ ⋃ n, V n := by
      rw [hunion]
      exact hx
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxU
    exact (hcont n).continuousAt ((hV n).1.2.mem_nhds hxn)
