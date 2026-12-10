import OMAStatements.S_mo_374627

theorem OMA.solution : type_of% @OMA.S_mo_374627.main := by
  rintro ⟨U, _, hU, K, tK, hT2, hCompact, hConnected, e, he, hd⟩
  have hopen (n : ℕ) : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) := by
    simpa only [Set.image_singleton] using
      OnePoint.isOpenMap_coe ({n} : Set ℕ) (isOpen_discrete {n})
  have hmem (n : ℕ) : (n : OnePoint ℕ) ∈ U := by
    obtain ⟨x, hx, hxn⟩ := hU.exists_mem_open (hopen n) ⟨_, rfl⟩
    exact (Set.mem_singleton_iff.mp hxn) ▸ hx
  let a : U := ⟨(0 : ℕ), hmem 0⟩
  let b : U := ⟨(1 : ℕ), hmem 1⟩
  have hab : a ≠ b := by
    intro h
    exact Nat.zero_ne_one (OnePoint.coe_injective (congrArg Subtype.val h))
  have ha : IsOpen ({a} : Set U) := by
    refine isOpen_induced_iff.mpr ⟨{a.val}, hopen 0, ?_⟩
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.val_inj]
  obtain ⟨V, hV, hpre⟩ := he.isInducing.isOpen_iff.mp ha
  have hclosed : IsClosed ({e a} : Set K) := isClosed_singleton
  have hsub : V ⊆ ({e a} : Set K) := by
    simpa only [hpre, Set.image_singleton, hclosed.closure_eq] using
      hd.subset_closure_image_preimage_of_isOpen hV
  have hea : e a ∈ V := by
    change a ∈ e ⁻¹' V
    rw [hpre]
    exact rfl
  have hEq : V = ({e a} : Set K) :=
    Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hea)
  have hall : ({e a} : Set K) = Set.univ :=
    (show IsClopen ({e a} : Set K) from ⟨hclosed, hEq ▸ hV⟩).eq_univ ⟨e a, rfl⟩
  have hb : e b ∈ ({e a} : Set K) := by rw [hall]; trivial
  exact hab (he.injective (Set.mem_singleton_iff.mp hb).symm)
