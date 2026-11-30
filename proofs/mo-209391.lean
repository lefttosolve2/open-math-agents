import OMAStatements.S_mo_209391

open Topology Set Filter OMA.S_mo_209391

theorem OMA.solution : type_of% @OMA.S_mo_209391.main := by
  classical
  constructor
  · intro X _ _ h hT
    obtain ⟨f, hf, hd, hs⟩ := h
    have hc : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
    exact hs (range_eq_univ.mp (hc.closure_eq.symm.trans hd.closure_eq))
  · let e : ℕ ≃ CofiniteTopology ℕ := CofiniteTopology.of
    let g : CofiniteTopology ℕ → CofiniteTopology ℕ := e ∘ Nat.succ ∘ e.symm
    have hg : Function.Injective g := e.injective.comp (Nat.succ_injective.comp e.symm.injective)
    have hs : ¬ Function.Surjective g := by
      intro h
      obtain ⟨y, hy⟩ := h (e 0)
      exact Nat.succ_ne_zero _ (e.injective hy)
    refine ⟨g, ⟨isInducing_iff_nhds.mpr ?_, hg⟩, ?_, hs⟩
    · intro x
      rw [CofiniteTopology.nhds_eq, CofiniteTopology.nhds_eq, Filter.comap_sup,
        Filter.comap_pure, (show g ⁻¹' {g x} = {x} from Set.ext fun y => hg.eq_iff), Filter.principal_singleton,
        hg.comap_cofinite_eq]
    · have hi : (range g).Infinite := infinite_range_of_injective hg
      have hc := CofiniteTopology.isClosed_iff.mp (isClosed_closure : IsClosed (closure (range g)))
      exact dense_iff_closure_eq.mpr (hc.resolve_right (fun h => hi (h.subset subset_closure)))
