import OMAStatements.S_mo_242374
import Mathlib

/-!
Pure linear algebra about the surjective linear map `d`. If `ker d` and `P` are complements, `d`
restricted to `P` is a linear equivalence onto the target, and its inverse followed by the inclusion
of `P` is the unique section with range `P`. Conversely a section `s` with range `P` gives the
decomposition `v = (v - s (d v)) + s (d v)` and `ker d ⊓ range s = ⊥`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_242374.main := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ d hsurj P
  clear_value d
  constructor
  · intro hc
    have hinj : Function.Injective (d.domRestrict P) := by
      intro a b hab
      have h1 : a.1 - b.1 ∈ LinearMap.ker d := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact hab
      have h2 : a.1 - b.1 ∈ P := P.sub_mem a.2 b.2
      exact Subtype.ext (sub_eq_zero.mp (Submodule.disjoint_def.mp hc.disjoint _ h1 h2))
    have hsurj' : Function.Surjective (d.domRestrict P) := by
      intro w
      obtain ⟨v, rfl⟩ := hsurj w
      have hv : v ∈ LinearMap.ker d ⊔ P := by
        rw [hc.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨k, hk, q, hq, rfl⟩ := Submodule.mem_sup.mp hv
      refine ⟨⟨q, hq⟩, ?_⟩
      rw [LinearMap.mem_ker] at hk
      show d q = d (k + q)
      rw [map_add, hk, zero_add]
    let e := LinearEquiv.ofBijective (d.domRestrict P) ⟨hinj, hsurj'⟩
    have he : ∀ w, d (e.symm w).1 = w := fun w => e.apply_symm_apply w
    refine ⟨P.subtype ∘ₗ e.symm.toLinearMap, ⟨LinearMap.ext fun w => he w, ?_⟩, ?_⟩
    · apply le_antisymm
      · rintro _ ⟨w, rfl⟩
        exact (e.symm w).2
      · intro q hq
        refine ⟨e ⟨q, hq⟩, ?_⟩
        show (e.symm (e ⟨q, hq⟩)).1 = q
        rw [e.symm_apply_apply]
    · rintro s' ⟨hds', hrange'⟩
      apply LinearMap.ext
      intro w
      have h1 : s' w ∈ P := by
        rw [← hrange']
        exact LinearMap.mem_range_self s' w
      have h2 : (⟨s' w, h1⟩ : P) = e.symm w := hinj (by
        show d (s' w) = d (e.symm w).1
        rw [he]
        exact LinearMap.congr_fun hds' w)
      exact congrArg Subtype.val h2
  · rintro ⟨s, ⟨hds, hrange⟩, -⟩
    have hs : ∀ w, d (s w) = w := fun w => LinearMap.congr_fun hds w
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx hxP
      rw [← hrange] at hxP
      obtain ⟨w, rfl⟩ := hxP
      rw [LinearMap.mem_ker, hs] at hx
      rw [hx, map_zero]
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro v
      rw [← sub_add_cancel v (s (d v))]
      refine Submodule.add_mem_sup ?_ ?_
      · rw [LinearMap.mem_ker, map_sub, hs, sub_self]
      · rw [← hrange]
        exact LinearMap.mem_range_self s (d v)
