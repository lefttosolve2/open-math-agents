import OMAStatements.S_mo_180697

theorem OMA.solution : type_of% @OMA.S_mo_180697.main := by
  intro p hp hp4 A hA
  haveI := Fact.mk hp
  have h2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare h2
  have hc0 : c ≠ 0 := by
    rintro rfl; exact hc ⟨0, by simp⟩
  have hcard : (A ×ˢ A).card ≤ (Finset.univ : Finset (ZMod p)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x.1 + c * x.2)
    · intro x _; exact Finset.mem_coe.2 (Finset.mem_univ _)
    · intro x hx y hy hxy
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hx hy
      simp only at hxy
      by_cases hb : x.2 = y.2
      · have h1 : x.1 = y.1 := by rw [hb] at hxy; exact add_right_cancel hxy
        exact Prod.ext h1 hb
      · exfalso
        have hsq1 : IsSquare (y.2 - x.2) := hA _ hy.2 _ hx.2 (Ne.symm hb)
        have hne2 : y.2 - x.2 ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
        have e : x.1 - y.1 = c * (y.2 - x.2) := by linear_combination hxy
        have hne : x.1 ≠ y.1 := by
          intro h
          rw [h, sub_self] at e
          exact mul_ne_zero hc0 hne2 e.symm
        have hsq2 : IsSquare (x.1 - y.1) := hA _ hx.1 _ hy.1 hne
        have hcq : c = (x.1 - y.1) / (y.2 - x.2) := by
          rw [e]; field_simp
        exact hc (hcq ▸ hsq2.div hsq1)
  rw [Finset.card_product, Finset.card_univ, ZMod.card] at hcard
  simpa [sq] using hcard
