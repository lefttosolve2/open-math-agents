import OMAStatements.S_mo_265118

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_265118.main := by
  classical
  intro n C i
  have binary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  constructor
  · rintro ⟨T, ⟨c, hc⟩, he⟩
    have hi : ∏ c ∈ T, c.val i = 1 := by
      simpa using congrFun he i
    refine ⟨⟨c, ?_⟩, fun j hj => ?_⟩
    · rcases binary (c.val i) with hz | ho
      · have h := Finset.prod_eq_zero (f := fun (c : C) => c.val i) hc hz
        rw [hi] at h
        exact (one_ne_zero h).elim
      · exact ho
    · by_contra! hn
      have heq : ∏ c ∈ T, c.val j = 0 := by
        simpa [Pi.single_eq_of_ne hj] using congrFun he j
      rw [Finset.prod_congr rfl (fun c _ => (hn c).symm), hi] at heq
      exact one_ne_zero heq
  · rintro ⟨⟨d, hd⟩, hsep⟩
    let _ := Fintype.ofFinite C
    let T : Finset C := Finset.univ.filter fun c => c.val i = 1
    refine ⟨T, ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩, ?_⟩
    funext j
    by_cases hji : j = i
    · subst j
      simpa using Finset.prod_eq_one (fun (c : C) (hc : c ∈ T) => (Finset.mem_filter.mp hc).2)
    · rw [Pi.single_eq_of_ne hji]
      obtain ⟨c, hc⟩ := hsep j hji
      have hw : ∃ w : C, w.val i = 1 ∧ w.val j = 0 := by
        rcases binary (c.val i) with hci | hci <;>
          rcases binary (c.val j) with hcj | hcj
        · exact (hc (hci.trans hcj.symm)).elim
        · rcases binary (d.val j) with hdj | hdj
          · exact ⟨d, hd, hdj⟩
          · refine ⟨d + c, ?_, ?_⟩
            · change d.val i + c.val i = 1
              simp [hd, hci]
            · change d.val j + c.val j = 0
              rw [hdj, hcj]
              decide
        · exact ⟨c, hci, hcj⟩
        · exact (hc (hci.trans hcj.symm)).elim
      obtain ⟨w, hwi, hwj⟩ := hw
      exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩) hwj
