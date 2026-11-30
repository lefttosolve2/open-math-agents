import OMAStatements.S_mo_297733

-- Credit: @Oceanswave
/-! Direct proof of `mo-297733`: Euclides' prime-product-plus-one closure of `{1}` is `{1, 2, 3, 7, 43}`. -/

theorem OMA.solution : type_of% @OMA.S_mo_297733.main := by
  have hchk : ∀ T ∈ ({1, 2, 3, 7, 43} : Finset ℕ).powerset,
      (∏ x ∈ T, x + 1) ∈ ({1, 2, 3, 7, 43} : Finset ℕ) ∨
        ∃ d ∈ ({2, 3, 7, 13} : Finset ℕ), 2 ≤ d ∧ d ∣ ∏ x ∈ T, x + 1 ∧ d < ∏ x ∈ T, x + 1 := by decide
  have hstep : ∀ T : Finset ℕ, T.Nonempty → (∀ x ∈ T, OMA.S_mo_297733.Reach x) →
      ∀ m, ∏ x ∈ T, x + 1 = m → m.Prime → OMA.S_mo_297733.Reach m := fun T hne h m hm hp =>
    hm ▸ OMA.S_mo_297733.Reach.step T hne h (hm.symm ▸ hp)
  have r1 : OMA.S_mo_297733.Reach 1 := OMA.S_mo_297733.Reach.base
  have r2 : OMA.S_mo_297733.Reach 2 := hstep {1} ⟨1, by decide⟩ (fun _ hx => (Finset.mem_singleton.mp hx).symm ▸ r1) 2 (by decide) (by norm_num)
  have r3 : OMA.S_mo_297733.Reach 3 := hstep {2} ⟨2, by decide⟩ (fun _ hx => (Finset.mem_singleton.mp hx).symm ▸ r2) 3 (by decide) (by norm_num)
  have r7 : OMA.S_mo_297733.Reach 7 := hstep {2, 3} ⟨2, by decide⟩ (fun _ hx => (Finset.mem_insert.mp hx).elim (fun h => h.symm ▸ r2) fun h => (Finset.mem_singleton.mp h).symm ▸ r3) 7 (by decide) (by norm_num)
  have r43 : OMA.S_mo_297733.Reach 43 := hstep {2, 3, 7} ⟨2, by decide⟩ (fun _ hx => (Finset.mem_insert.mp hx).elim (fun h => h.symm ▸ r2) fun h => (Finset.mem_insert.mp h).elim (fun h => h.symm ▸ r3) fun h => (Finset.mem_singleton.mp h).symm ▸ r7) 43 (by decide) (by norm_num)
  intro n; refine ⟨fun h => ?_, fun h => (Finset.mem_insert.mp h).elim (fun h => h.symm ▸ r1) fun h => (Finset.mem_insert.mp h).elim (fun h => h.symm ▸ r2) fun h => (Finset.mem_insert.mp h).elim (fun h => h.symm ▸ r3) fun h => (Finset.mem_insert.mp h).elim (fun h => h.symm ▸ r7) fun h => (Finset.mem_singleton.mp h).symm ▸ r43⟩
  induction h with
  | base => decide
  | step T _ _ hp ih => exact (hchk T (Finset.mem_powerset.mpr ih)).elim id fun ⟨_, _, hd2, hdvd, hlt⟩ => (Nat.not_prime_of_dvd_of_lt hdvd hd2 hlt hp).elim
