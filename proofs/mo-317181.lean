import OMAStatements.S_mo_317181

open OMA.S_mo_317181

theorem OMA.solution : type_of% @OMA.S_mo_317181.main := by
  intro p hp G _ _ M _ _ _ _ _ _ _ X _ _ _ _ _ _ I S q r hs h
  have sub : q.ker ≤ r.ker :=
    hs.universal r h.cont (fun l _ => h.away l (by simp))
  have agree : ∀ a b, q a = q b → r a = r b := by
    intro a b hab
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply sub
    change q (a - b) = 0
    rw [map_sub, hab, sub_self]
  let u : M → X := fun x => r (hs.onto x).choose
  have fac : ∀ g, u (q g) = r g := fun g => agree _ _ (hs.onto (q g)).choose_spec
  have cu : Continuous u := by
    apply (hs.cont.isClosedMap.isQuotientMap hs.cont hs.onto).continuous_iff.mpr
    rw [show u ∘ q = r from funext fac]
    exact h.cont
  let a : M →+ X := {
    toFun := u
    map_zero' := by simpa using fac 0
    map_add' := by
      intro x y
      obtain ⟨b, rfl⟩ := hs.onto x
      obtain ⟨c, rfl⟩ := hs.onto y
      rw [← map_add, fac, fac, fac, map_add] }
  have ca : Continuous a := cu
  let f : M →ₗ[ℤ_[p]] X := {
    toFun := a
    map_add' := map_add a
    map_smul' := by
      intro z x
      have e : (fun t : ℤ_[p] => a (t • x)) = (fun t : ℤ_[p] => t • a x) := by
        apply PadicInt.denseRange_intCast.equalizer
          (ca.comp (continuous_id.smul continuous_const)) (continuous_id.smul continuous_const)
        funext n
        change a ((n : ℤ_[p]) • x) = (n : ℤ_[p]) • a x
        rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]
      exact congrFun e z }
  have cf : Continuous f := cu
  have fq : ∀ g, f (q g) = r g := fac
  have sf : Function.Surjective f := by
    intro x
    obtain ⟨g, rfl⟩ := h.onto x
    exact ⟨q g, fq g⟩
  let N := inertiaSpan (p := p) I S q
  have hk : LinearMap.ker f = N := by
    apply le_antisymm
    · have : IsClosed (N : Set M) := Submodule.isClosed_topologicalClosure _
      let b := N.mkQ.toAddMonoidHom.comp q
      have hb : Away I ∅ b := by
        intro l _ g hg
        change N.mkQ (q g) = 0
        by_cases hl : l ∈ S
        · apply (Submodule.Quotient.mk_eq_zero N).mpr
          apply Submodule.le_topologicalClosure
          exact Submodule.subset_span ⟨l, hl, g, hg, rfl⟩
        · rw [hs.away l hl g hg, map_zero]
      have kr := h.universal b (N.continuous_mkQ.comp hs.cont) hb
      intro x hx
      obtain ⟨g, rfl⟩ := hs.onto x
      apply (Submodule.Quotient.mk_eq_zero N).mp
      apply kr
      change r g = 0
      rw [← fq]
      exact hx
    · apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro _ ⟨l, _, g, hg, rfl⟩
        exact (fq g).trans (h.away l (by simp) g hg)
      · exact isClosed_singleton.preimage cf
  refine ⟨⟨f, cf, sf, fq, hk⟩, ?_⟩
  have eq := f.rank_range_add_rank_ker
  rw [LinearMap.range_eq_top.mpr sf, rank_top, hk] at eq
  exact ⟨le_self_add.trans_eq eq, eq.symm⟩
