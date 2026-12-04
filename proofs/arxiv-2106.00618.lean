import OMAStatements.S_arxiv_2106_00618
import Mathlib

open OMA.S_arxiv_2106_00618 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_00618.main := by
  intro S hS
  have hind : Topology.IsInducing (fun u : S => u.val.val) :=
    Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal
  constructor
  · rintro ⟨A, hA, hdisj⟩
    rw [discreteTopology_iff_isOpen_singleton]
    intro u
    rw [hind.isOpen_iff]
    refine ⟨{w : Ultrafilter ℕ | A u ∈ w}, ultrafilter_isOpen_basic _, ?_⟩
    ext v
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro hv
      by_contra hne
      have h := (hdisj hne).symm
      have : A u ∩ A v ∈ (v.val.val : Filter ℕ) := Filter.inter_mem hv (hA v)
      rw [Set.disjoint_iff_inter_eq_empty.mp h] at this
      exact Ultrafilter.empty_notMem (f := v.val.val) this
    · intro h; rw [h]; exact hA u
  · intro hdisc
    have hiso : ∀ u : S, ∃ C : Set ℕ, C ∈ u.val.val ∧ ∀ v : S, C ∈ v.val.val → v = u := by
      intro u
      have hopen : IsOpen ({u} : Set S) := isOpen_discrete _
      rw [hind.isOpen_iff] at hopen
      obtain ⟨t, ht, hpre⟩ := hopen
      have hut : u.val.val ∈ t := by
        have : u ∈ (fun u : S => u.val.val) ⁻¹' t := by rw [hpre]; rfl
        exact this
      obtain ⟨b, ⟨C, rfl⟩, hub, hbt⟩ :=
        ultrafilterBasis_is_basis.exists_subset_of_mem_open hut ht
      refine ⟨C, hub, fun v hv => ?_⟩
      have : v ∈ (fun u : S => u.val.val) ⁻¹' t := hbt hv
      rw [hpre] at this
      exact this
    choose C hCu hCv using hiso
    haveI : Countable S := hS.to_subtype
    obtain ⟨e, he⟩ := exists_injective_nat S
    let T : S → Set S := fun u => {v | e v < e u}
    have hT : ∀ u, (T u).Finite := fun u =>
      (Set.finite_Iio (e u)).preimage he.injOn
    refine ⟨fun u => C u ∩ ⋂ v ∈ T u, (C v)ᶜ, fun u => ?_, fun u v huv => ?_⟩
    · refine Filter.inter_mem (f := (u.val.val : Filter ℕ)) (hCu u) ((Filter.biInter_mem (hT u)).mpr fun v hv => ?_)
      show (C v)ᶜ ∈ u.val.val
      rw [Ultrafilter.compl_mem_iff_notMem]
      intro hcv
      have := hCv v u hcv
      subst this
      exact lt_irrefl (e u) hv
    · rcases lt_or_gt_of_ne (fun h => huv (he h)) with h | h
      · rw [Set.disjoint_left]
        intro x hxu hxv
        have : x ∈ (C u)ᶜ := (Set.mem_iInter₂.mp hxv.2) u h
        exact this hxu.1
      · rw [Set.disjoint_left]
        intro x hxu hxv
        have : x ∈ (C v)ᶜ := (Set.mem_iInter₂.mp hxu.2) v h
        exact this hxv.1
