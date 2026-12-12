import OMAStatements.S_mo_317181

open OMA.S_mo_317181

theorem OMA.solution : type_of% @OMA.S_mo_317181.main := by
  intro p hp G _ _ M _ _ _ _ _ _ _ X _ _ _ _ _ _ I S q r hs h
  classical
  have hr : Away I S r := fun l _ g hg => h.away l (by simp) g hg
  let a : M →+ X := q.liftOfSurjective hs.onto ⟨r, hs.universal r h.cont hr⟩
  have ha (g : G) : a (q g) = r g := by
    dsimp only [a, AddMonoidHom.liftOfSurjective]
    rw [AddMonoidHom.liftOfRightInverse_comp_apply]
  have hac : Continuous a := by
    apply (hs.cont.isClosedMap.isQuotientMap hs.cont hs.onto).continuous_iff.mpr
    have he : (a : M → X) ∘ q = r := funext ha
    rw [he]
    exact h.cont
  let f : M →ₗ[ℤ_[p]] X :=
    { a with
      map_smul' := by
        intro c m
        have he : (fun t : ℤ_[p] => a (t • m)) = (fun t : ℤ_[p] => t • a m) := by
          apply PadicInt.denseRange_natCast.equalizer
          · exact hac.comp (continuous_id.smul continuous_const)
          · exact continuous_id.smul continuous_const
          · funext n
            simp only [Function.comp_apply, Nat.cast_smul_eq_nsmul, map_nsmul]
        exact congrFun he c }
  have hf (g : G) : f (q g) = r g := ha g
  have hfc : Continuous f := hac
  have hfs : Function.Surjective f := by
    intro x
    obtain ⟨g, rfl⟩ := h.onto x
    exact ⟨q g, hf g⟩
  let K := inertiaSpan (p := p) I S q
  have hm (l : ℕ) (hl : l ∈ S) (g : G) (hg : g ∈ I l) : q g ∈ K :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, hl, g, hg, rfl⟩)
  have hk : LinearMap.ker f = K := by
    apply le_antisymm
    · haveI : IsClosed (K : Set M) := Submodule.isClosed_topologicalClosure _
      let s : G →+ M ⧸ K := K.mkQ.toAddMonoidHom.comp q
      have hsc : Continuous s := K.continuous_mkQ.comp hs.cont
      have hsa : Away I ∅ s := by
        intro l _ g hg
        change K.mkQ (q g) = 0
        by_cases hl : l ∈ S
        · have hh := hm l hl g hg
          rw [← K.ker_mkQ] at hh
          exact LinearMap.mem_ker.mp hh
        · rw [hs.away l hl g hg, map_zero]
      have hle := h.universal s hsc hsa
      intro m hfm
      obtain ⟨g, rfl⟩ := hs.onto m
      have hg : g ∈ r.ker := AddMonoidHom.mem_ker.mpr ((hf g).symm.trans
        (LinearMap.mem_ker.mp hfm))
      have hz : K.mkQ (q g) = 0 := AddMonoidHom.mem_ker.mp (hle hg)
      rw [← K.ker_mkQ]
      exact LinearMap.mem_ker.mpr hz
    · refine Submodule.topologicalClosure_minimal _ ?_ ?_
      · apply Submodule.span_le.mpr
        rintro x ⟨l, _, g, hg, rfl⟩
        exact LinearMap.mem_ker.mpr ((hf g).trans (h.away l (by simp) g hg))
      · change IsClosed {x : M | f x = 0}
        exact isClosed_eq hfc continuous_const
  refine ⟨⟨f, hfc, hfs, hf, hk⟩, f.rank_le_of_surjective hfs, ?_⟩
  change Module.rank ℤ_[p] M = Module.rank ℤ_[p] X + Module.rank ℤ_[p] K
  rw [← hk]
  exact LinearMap.rank_eq_of_surjective hfs
