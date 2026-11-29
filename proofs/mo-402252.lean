import OMAStatements.S_mo_402252

theorem OMA.solution : type_of% @OMA.S_mo_402252.main := by
  intro X _ _ K a
  obtain ⟨b, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := a) (fun n => Set.mem_univ _)
  refine ⟨φ, hφ, b, ?_⟩
  have hsum : Filter.Tendsto (fun n => ∑ i, dist (a (φ n) i) (b i)) Filter.atTop (nhds 0) := by
    have : Filter.Tendsto (fun n => ∑ i, dist (a (φ n) i) (b i)) Filter.atTop
        (nhds (∑ i : Fin K, dist (b i) (b i))) := by
      apply tendsto_finset_sum
      intro i _
      exact (tendsto_pi_nhds.mp hlim i).dist tendsto_const_nhds
    simpa using this
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hsum
  · exact Real.iInf_nonneg (fun τ => Finset.sum_nonneg (fun i _ => dist_nonneg))
  · have hb : BddBelow (Set.range fun τ : Equiv.Perm (Fin K) =>
        ∑ i, dist (a (φ n) i) (b (τ i))) :=
      ⟨0, by rintro _ ⟨τ, rfl⟩; exact Finset.sum_nonneg (fun i _ => dist_nonneg)⟩
    have := ciInf_le hb (1 : Equiv.Perm (Fin K))
    simpa [OMA.S_mo_402252.rho] using this
