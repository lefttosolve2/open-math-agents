import OMAStatements.S_arxiv_2103_00102

open Filter Set OMA.S_arxiv_2103_00102
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00102.main := by
  intro X _ _ F V α hF hV _ hcover hpos hα htail hcont
  let g (x : X) := Real.log (α x)
  have hgOn (n : ℕ) : ContinuousOn g (V n) := by
    intro x hx
    exact (Real.continuousAt_log (hpos x).ne').comp_continuousWithinAt (hcont n x hx)
  have hb (n : ℕ) {x : X} (hx : x ∈ V n) : |g x| ≤ logBound α (V n) := by
    have hc := (hV n).1.isClosed.isCompact.image_of_continuousOn (hgOn n).abs
    exact le_csSup (hc.bddAbove.insert _) (mem_insert_of_mem _ (mem_image_of_mem _ hx))
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ F
    · have hzero : g x = 0 := by simp [g,hα x hx]
      change Tendsto g (𝓝 x) (𝓝 (g x))
      rw [hzero]
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      have hN := (Metric.tendsto_nhds.mp htail) ε hε
      obtain ⟨N,hN⟩ := eventually_atTop.mp hN
      let S := ⋂ n ∈ Finset.range N, (V n)ᶜ
      have hS : IsOpen S := isOpen_biInter_finset fun n _ => (hV n).1.isClosed.isOpen_compl
      have hsx : x ∈ S := by
        have hnx (n : ℕ) : x ∉ V n := by
          intro hn
          exact (show x ∈ Fᶜ by rw [← hcover]; exact mem_iUnion.mpr ⟨n,hn⟩) hx
        simpa [S] using fun n (_ : n < N) => hnx n
      filter_upwards [hS.mem_nhds hsx] with y hy
      by_cases hyF : y ∈ F
      · simp [g, hα y hyF, hε]
      · obtain ⟨n,hn⟩ : ∃ n, y ∈ V n := by
          have : y ∈ ⋃ n, V n := hcover.symm ▸ hyF
          exact mem_iUnion.mp this
        have hge : N ≤ n := by
          by_contra! hn'
          exact (mem_iInter.mp (mem_iInter.mp hy n) (Finset.mem_range.mpr hn')) hn
        rw [Real.dist_eq, sub_zero]
        apply (hb n hn).trans_lt
        have h := hN n hge
        rw [Real.dist_eq, sub_zero] at h
        exact (le_abs_self _).trans_lt h
    · obtain ⟨n,hn⟩ : ∃ n, x ∈ V n := by
        have : x ∈ ⋃ n, V n := hcover.symm ▸ hx
        exact mem_iUnion.mp this
      exact (hgOn n x hn).continuousAt ((hV n).1.isOpen.mem_nhds hn)
  have he : Real.exp ∘ g = α := funext fun x => Real.exp_log (hpos x)
  rw [← he]
  exact Real.continuous_exp.comp hg
