import OMAStatements.S_arxiv_2106_00618
import Mathlib

open OMA.S_arxiv_2106_00618 in
theorem OMA.arxiv2106_00618_B (S : Set FreeUltrafilter) [DiscreteTopology S] (u : S) :
    ∃ B : Set ℕ, B ∈ u.val.val ∧ ∀ v : S, B ∈ v.val.val → v = u := by
  have ho : IsOpen ({u} : Set S) := isOpen_discrete _
  rw [isOpen_induced_iff] at ho
  obtain ⟨U, hU, hUe⟩ := ho
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV, hVe⟩ := hU
  have hmem : u.val.val ∈ V := by
    have h1 : u ∈ Subtype.val ⁻¹' U := by rw [hUe]; rfl
    have h2 : u.val ∈ Subtype.val ⁻¹' V := by rw [hVe]; exact h1
    exact h2
  obtain ⟨_, ⟨B, rfl⟩, huB, hBV⟩ := ultrafilterBasis_is_basis.exists_subset_of_mem_open hmem hV
  refine ⟨B, huB, fun v hv => ?_⟩
  have h3 : v.val ∈ Subtype.val ⁻¹' V := hBV hv
  rw [hVe] at h3
  have h4 : v ∈ Subtype.val ⁻¹' U := h3
  rw [hUe] at h4
  exact h4

open OMA.S_arxiv_2106_00618 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_00618.main := by
  intro S hS
  constructor
  · rintro ⟨A, hA, hdisj⟩
    rw [discreteTopology_iff_isOpen_singleton]
    intro u
    have he : ({u} : Set S) = (fun v : S => v.val.val) ⁻¹' {w | A u ∈ w} := by
      ext v
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_setOf_eq]
      constructor
      · rintro rfl
        exact hA v
      · intro hv
        by_contra hne
        have hd := hdisj hne
        have hi := (v.val.val : Filter ℕ).inter_mem (hA v) hv
        rw [hd.inter_eq] at hi
        exact Ultrafilter.empty_notMem hi
    rw [he]
    exact (ultrafilter_isOpen_basic (A u)).preimage
      (continuous_subtype_val.comp continuous_subtype_val)
  · intro hd
    choose B hBu hBuniq using OMA.arxiv2106_00618_B S
    have : Countable S := hS.to_subtype
    obtain ⟨e, he⟩ := Countable.exists_injective_nat S
    refine ⟨fun u => B u ∩ ⋂ v ∈ {v : S | e v < e u}, (B v)ᶜ, ?_, ?_⟩
    · intro u
      have hfin : {v : S | e v < e u}.Finite := (Set.finite_lt_nat (e u)).preimage he.injOn
      refine (u.val.val : Filter ℕ).inter_mem (hBu u) ?_
      rw [Filter.biInter_mem hfin]
      intro v hv
      have hv' : e v < e u := hv
      have hne : v ≠ u := fun h => by rw [h] at hv'; exact lt_irrefl _ hv'
      exact Ultrafilter.compl_mem_iff_notMem.mpr (fun h => hne (hBuniq v u h).symm)
    · intro u v huv
      rcases lt_or_gt_of_ne (fun h => huv (he h)) with h | h
      · rw [Set.disjoint_left]
        intro x hxu hxv
        have hx : x ∈ (B u)ᶜ := Set.mem_iInter₂.mp hxv.2 u h
        exact hx hxu.1
      · rw [Set.disjoint_left]
        intro x hxu hxv
        have hx : x ∈ (B v)ᶜ := Set.mem_iInter₂.mp hxu.2 v h
        exact hx hxv.1
