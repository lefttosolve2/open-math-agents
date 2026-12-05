import OMAStatements.S_arxiv_2103_00102
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00102.main := by
  intro X _ _ F V α hF hV hdisj hU hpos hF1 hlim hcont
  have hA : ∀ n, ∀ y ∈ V n,
      |Real.log (α y)| ≤ OMA.S_arxiv_2103_00102.logBound α (V n) := by
    intro n y hy
    have hc : ContinuousOn (fun x => |Real.log (α x)|) (V n) :=
      ((hcont n).log (fun x _ => (hpos x).ne')).abs
    have hb : BddAbove ((fun x => |Real.log (α x)|) '' V n) :=
      ((hV n).1.isClosed.isCompact).bddAbove_image hc
    exact le_csSup (hb.insert 0) (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hy))
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ F
  · have hlog : Tendsto (fun y => Real.log (α y)) (𝓝 x) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
      have hcl : IsClosed (⋃ n ∈ Finset.range N, V n) :=
        isClosed_biUnion_finset (fun n _ => (hV n).1.isClosed)
      have hxU : x ∈ (⋃ n ∈ Finset.range N, V n)ᶜ := by
        intro hx'
        obtain ⟨n, _, hn⟩ := Set.mem_iUnion₂.mp hx'
        have h3 : x ∈ Fᶜ := by
          rw [← hU]
          exact Set.mem_iUnion.mpr ⟨n, hn⟩
        exact h3 hx
      filter_upwards [hcl.isOpen_compl.mem_nhds hxU] with y hy
      by_cases hyF : y ∈ F
      · simp [hF1 y hyF, hε]
      · have hy2 : y ∈ ⋃ n, V n := by
          rw [hU]
          exact hyF
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy2
        have hnN : N ≤ n := by
          by_contra hlt
          push_neg at hlt
          exact hy (Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hlt, hn⟩)
        have h1 := hN n hnN
        have h2 := hA n y hn
        rw [Real.dist_eq, sub_zero] at h1 ⊢
        exact lt_of_le_of_lt h2 (lt_of_le_of_lt (le_abs_self _) h1)
    have hexp := (Real.continuous_exp.tendsto 0).comp hlog
    have hexp2 : Tendsto α (𝓝 x) (𝓝 (Real.exp 0)) :=
      hexp.congr (fun y => Real.exp_log (hpos y))
    rw [Real.exp_zero, ← hF1 x hx] at hexp2
    exact hexp2
  · have hx2 : x ∈ ⋃ n, V n := by
      rw [hU]
      exact hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx2
    exact (hcont n).continuousAt ((hV n).1.isOpen.mem_nhds hn)
