import OMAStatements.S_arxiv_2106_00618
namespace OMA.X_arxiv_2106_00618
open OMA.S_arxiv_2106_00618
theorem isolated (S : Set FreeUltrafilter) [DiscreteTopology S] (u : S) :
    ∃ B : Set ℕ, B ∈ u.val.val ∧ ∀ v : S, B ∈ v.val.val → v = u := by
  have hemb : Topology.IsEmbedding (fun w : S => w.val.val) :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have ho : IsOpen ({u} : Set S) := isOpen_discrete _
  rw [hemb.isInducing.isOpen_iff] at ho
  obtain ⟨t, ht, hts⟩ := ho
  have hu : u.val.val ∈ t := by
    have : u ∈ (fun w : S => w.val.val) ⁻¹' t := by rw [hts]; rfl
    exact this
  obtain ⟨_, ⟨B, rfl⟩, hB, hBt⟩ := ultrafilterBasis_is_basis.exists_subset_of_mem_open hu ht
  refine ⟨B, hB, fun v hv => ?_⟩
  have : v ∈ (fun w : S => w.val.val) ⁻¹' t := hBt hv
  rw [hts] at this
  exact this
end OMA.X_arxiv_2106_00618
open OMA.X_arxiv_2106_00618 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_00618.main := by
  intro S hS
  have hcont : Continuous (fun w : S => w.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  constructor
  · rintro ⟨A, hA, hdisj⟩
    rw [discreteTopology_iff_isOpen_singleton]
    intro u
    have hset : ({u} : Set S) = (fun w : S => w.val.val) ⁻¹' {w : Ultrafilter ℕ | A u ∈ w} := by
      ext v
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro rfl; exact hA v
      · intro hv
        by_contra hne
        have h := hdisj hne
        have h2 : A v ∩ A u ∈ v.val.val := Filter.inter_mem (hA v) hv
        rw [Set.disjoint_iff_inter_eq_empty.mp h] at h2
        exact Ultrafilter.empty_notMem h2
    rw [hset]
    exact (ultrafilter_isOpen_basic _).preimage hcont
  · intro hD
    have : Countable S := hS.to_subtype
    obtain ⟨e, he⟩ := exists_injective_nat S
    choose B hB hBu using isolated S
    refine ⟨fun u => B u ∩ ⋂ v ∈ {v : S | e v < e u}, (B v)ᶜ, ?_, ?_⟩
    · intro u
      refine Filter.inter_mem (hB u) ?_
      have hfin : ({v : S | e v < e u} : Set S).Finite := by
        have : ({v : S | e v < e u} : Set S) = e ⁻¹' (Set.Iio (e u)) := rfl
        rw [this]
        exact (Set.finite_Iio (e u)).preimage he.injOn
      rw [Filter.biInter_mem hfin]
      intro v hv
      refine (Ultrafilter.compl_mem_iff_notMem (f := u.val.val)).mpr ?_
      intro hvu
      have := hBu v u hvu
      subst this
      exact lt_irrefl (e u) hv
    · intro u v huv
      have hne : e u ≠ e v := fun h => huv (he h)
      rw [Set.disjoint_left]
      rcases lt_or_gt_of_ne hne with h | h
      · intro x hxu hxv
        have : x ∈ (B u)ᶜ := by
          have := hxv.2
          simp only [Set.mem_iInter] at this
          exact this u h
        exact this hxu.1
      · intro x hxu hxv
        have : x ∈ (B v)ᶜ := by
          have := hxu.2
          simp only [Set.mem_iInter] at this
          exact this v h
        exact this hxv.1
