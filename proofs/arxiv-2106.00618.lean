import OMAStatements.S_arxiv_2106_00618

namespace OMA.P_arxiv_2106_00618

open OMA.S_arxiv_2106_00618

theorem solution : type_of% @OMA.S_arxiv_2106_00618.main := by
  intro S hS
  constructor
  · rintro ⟨A, hA_mem, hA_disj⟩
    rw [discreteTopology_iff_isOpen_singleton]
    intro u
    -- The set {v : Ultrafilter ℕ | A u ∈ v} is open in Ultrafilter ℕ!
    let U : Set (Ultrafilter ℕ) := {v | A u ∈ v}
    have hU_open : IsOpen U := ultrafilter_isOpen_basic (A u)
    have hpre : (Subtype.val ∘ Subtype.val : S → Ultrafilter ℕ) ⁻¹' U = {u} := by
      ext v
      simp only [Set.mem_preimage, Function.comp_apply, U, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hv
        by_contra hne
        have hdisj : Disjoint (A u) (A v) := hA_disj (Ne.symm hne)
        have hboth : A u ∩ A v ∈ v.val.val := Filter.inter_mem hv (hA_mem v)
        rw [hdisj.inter_eq] at hboth
        exact v.val.val.empty_notMem hboth
      · rintro rfl
        exact hA_mem v
    rw [← hpre]
    exact hU_open.preimage (continuous_subtype_val.comp continuous_subtype_val)
  · intro hdisc
    have hS_count : Countable S := hS.to_subtype
    -- Since S is discrete, for each u ∈ S there is B u ∈ u.val.val such that ∀ v ∈ S, B u ∈ v.val.val → v = u!
    have hexB : ∀ u : S, ∃ B : Set ℕ, B ∈ u.val.val ∧ ∀ v : S, B ∈ v.val.val → v = u := by
      intro u
      have hopen : IsOpen ({u} : Set S) := isOpen_discrete {u}
      rw [isOpen_induced_iff] at hopen
      obtain ⟨W, hW_open, hW_eq⟩ := hopen
      rw [isOpen_induced_iff] at hW_open
      obtain ⟨V, hV_open, hV_eq⟩ := hW_open
      have huV : u.val.val ∈ V := by
        have hu1 : u ∈ Subtype.val ⁻¹' W := by rw [hW_eq]; rfl
        have hu2 : u.val ∈ Subtype.val ⁻¹' V := by rwa [hV_eq]
        exact hu2
      -- Ultrafilter topology basis consists of basic open sets {v | B ∈ v}!
      obtain ⟨_, ⟨B, rfl⟩, huB, hBV⟩ := ultrafilterBasis_is_basis.isOpen_iff.mp hV_open u.val.val huV
      refine ⟨B, huB, fun v hvB => ?_⟩
      have hvV : v.val.val ∈ V := hBV hvB
      have hvW : v.val ∈ W := by rw [← hV_eq]; exact hvV
      have hvu : v ∈ ({u} : Set S) := by rw [← hW_eq]; exact hvW
      exact hvu
    choose B hB_mem hB_uniq using hexB
    -- Enumerate S via an injection e : S → ℕ (from Countable S)!
    obtain ⟨e, he_inj⟩ := @exists_injective_nat S hS_count
    let A : S → Set ℕ := fun u => B u \ ⋃ (v : S) (_ : e v < e u), B v
    refine ⟨A, ?_, ?_⟩
    · intro u
      -- The union over {v : S | e v < e u} is a finite union!
      have hfin : {v : S | e v < e u}.Finite :=
        (Set.finite_lt_nat (e u)).preimage he_inj.injOn
      have hcompl : (⋃ v ∈ {v : S | e v < e u}, B v)ᶜ ∈ u.val.val := by
        rw [Set.compl_iUnion₂]
        exact (Filter.biInter_mem hfin).mpr fun v hv => by
          have hlt : e v < e u := hv
          have hne : u ≠ v := fun heq => by subst heq; exact lt_irrefl _ hlt
          have hnot : B v ∉ u.val.val := fun hmem => hne (hB_uniq v u hmem)
          exact Ultrafilter.compl_mem_iff_notMem.mpr hnot
      have heq : A u = B u ∩ (⋃ v ∈ {v : S | e v < e u}, B v)ᶜ := by
        ext n
        simp [A]
      rw [heq]
      exact Filter.inter_mem (hB_mem u) hcompl
    · intro u v huv
      rw [Set.disjoint_left]
      intro n hnu hnv
      have hne : e u ≠ e v := he_inj.ne huv
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hnv.2 (Set.mem_iUnion₂.mpr ⟨u, hlt, hnu.1⟩)
      · exact hnu.2 (Set.mem_iUnion₂.mpr ⟨v, hgt, hnv.1⟩)

end OMA.P_arxiv_2106_00618

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_00618.main :=
  OMA.P_arxiv_2106_00618.solution
