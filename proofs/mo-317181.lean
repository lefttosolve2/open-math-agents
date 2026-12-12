import OMAStatements.S_mo_317181
import Mathlib
-- Credit: @pankajarm

namespace OMA.P317181
open OMA.S_mo_317181

theorem key {p : ℕ} [Fact p.Prime] {G : Type} [AddGroup G] [TopologicalSpace G]
    {M : Type} [AddCommGroup M] [Module ℤ_[p] M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul ℤ_[p] M] [CompactSpace G] [T2Space M]
    {X : Type} [AddCommGroup X] [Module ℤ_[p] X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℤ_[p] X] [T2Space X]
    (I : ℕ → Set G) (S : Finset ℕ) (q : G →+ M) (r : G →+ X)
    (hs : Maximal p I S q) (h : Maximal p I ∅ r) :
    (∃ f : M →ₗ[ℤ_[p]] X, Continuous f ∧ Function.Surjective f ∧
      (∀ g, f (q g) = r g) ∧ LinearMap.ker f = inertiaSpan (p := p) I S q) ∧
    Module.rank ℤ_[p] X ≤ Module.rank ℤ_[p] M ∧
    Module.rank ℤ_[p] M = Module.rank ℤ_[p] X +
      Module.rank ℤ_[p] (inertiaSpan (p := p) I S q) := by
  classical
  have hrAway : Away I S r := fun l _ g hg => h.away l (Finset.notMem_empty l) g hg
  have hker : q.ker ≤ r.ker := hs.universal r h.cont hrAway
  have hqq : Topology.IsQuotientMap q :=
    (hs.cont.isClosedMap).isQuotientMap hs.cont hs.onto
  have hwd : ∀ a b, q a = q b → r a = r b := by
    intro a b hab
    have h1 : a - b ∈ q.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hab, sub_self]
    have h2 := hker h1
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at h2
    exact h2
  let F : M → X := fun m => r (hs.onto m).choose
  have hF : ∀ g, F (q g) = r g := fun g => hwd _ _ (hs.onto (q g)).choose_spec
  have hFadd : ∀ a b, F (a + b) = F a + F b := by
    intro a b
    obtain ⟨x, rfl⟩ := hs.onto a
    obtain ⟨y, rfl⟩ := hs.onto b
    rw [← map_add, hF, hF, hF, map_add]
  have hFc : Continuous F := hqq.continuous_iff.mpr (by
    have e : F ∘ q = r := funext hF
    rw [e]; exact h.cont)
  let F0 : M →+ X :=
    { toFun := F, map_zero' := by simpa using hF 0, map_add' := hFadd }
  have hsmul : ∀ (c : ℤ_[p]) (m : M), F (c • m) = c • F m := by
    intro c m
    have h1 : Continuous fun c : ℤ_[p] => F (c • m) :=
      hFc.comp (continuous_id.smul continuous_const)
    have h2 : Continuous fun c : ℤ_[p] => c • F m := continuous_id.smul continuous_const
    have e := (PadicInt.denseRange_intCast (p := p)).equalizer h1 h2 (funext fun n => by
      simp only [Function.comp_apply, Int.cast_smul_eq_zsmul]
      exact map_zsmul F0 n m)
    exact congrFun e c
  let f : M →ₗ[ℤ_[p]] X := { toFun := F, map_add' := hFadd, map_smul' := hsmul }
  have hfs : Function.Surjective f := by
    intro x
    obtain ⟨g, rfl⟩ := h.onto x
    exact ⟨q g, hF g⟩
  have hkerf : LinearMap.ker f = inertiaSpan (p := p) I S q := by
    set N := inertiaSpan (p := p) I S q with hN
    apply le_antisymm
    · intro m hm
      obtain ⟨g, rfl⟩ := hs.onto m
      have hg : g ∈ r.ker := by
        rw [AddMonoidHom.mem_ker, ← hF g]; exact hm
      have : IsClosed (N : Set M) := Submodule.isClosed_topologicalClosure _
      let k : G →+ M ⧸ N := (N.mkQ.toAddMonoidHom).comp q
      have hk : Away I ∅ k := by
        intro l _ g' hg'
        show N.mkQ (q g') = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        by_cases hl : l ∈ S
        · exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, hl, g', hg', rfl⟩)
        · rw [hs.away l hl g' hg']; exact N.zero_mem
      have hkc : Continuous k := continuous_quot_mk.comp hs.cont
      have := h.universal k hkc hk hg
      rw [AddMonoidHom.mem_ker] at this
      have e : N.mkQ (q g) = 0 := this
      rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at e
    · apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro _ ⟨l, hl, g, hg, rfl⟩
        show F (q g) = 0
        rw [hF]; exact h.away l (Finset.notMem_empty l) g hg
      · exact isClosed_singleton.preimage hFc
  have hrk : Module.rank ℤ_[p] M = Module.rank ℤ_[p] X +
      Module.rank ℤ_[p] (inertiaSpan (p := p) I S q) := by
    have e := LinearMap.rank_range_add_rank_ker f
    rw [LinearMap.range_eq_top.mpr hfs, rank_top, hkerf] at e
    exact e.symm
  refine ⟨⟨f, hFc, hfs, hF, hkerf⟩, ?_, hrk⟩
  rw [hrk]; exact le_self_add

end OMA.P317181

theorem OMA.solution : type_of% @OMA.S_mo_317181.main := by
  intro p _ G _ _ M _ _ _ _ _ _ _ X _ _ _ _ _ _ I S q r hs h
  exact OMA.P317181.key I S q r hs h
