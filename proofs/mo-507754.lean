import OMAStatements.S_mo_507754

theorem OMA.solution : type_of% @OMA.S_mo_507754.main := by
  intro F _ G _
  obtain ⟨t, ht⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf t = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers ht
  refine ⟨t, hord, ?_⟩
  intro i
  by_cases hdvd : Fintype.card G ∣ i
  · rw [if_pos hdvd]
    have h1 : ∀ g : G, (g.val.val : F) ^ i = 1 := by
      intro g
      obtain ⟨c, rfl⟩ := hdvd
      have h2 : g ^ (Fintype.card G * c) = 1 := by rw [pow_mul, pow_card_eq_one, one_pow]
      have h3 := congrArg (fun x : G => (x.val.val : F)) h2
      simpa using h3
    rw [Finset.sum_congr rfl (fun g _ => h1 g)]
    simp
  · rw [if_neg hdvd]
    let f : G →* F := ((Units.coeHom F).comp G.subtype).comp (powMonoidHom i)
    have hf : f ≠ 1 := by
      intro h
      have h1 : f t = 1 := by rw [h]; rfl
      have h2 : ((t ^ i : G).val.val : F) = 1 := h1
      have h3 : t ^ i = 1 := by
        apply Subtype.ext
        apply Units.ext
        simpa using h2
      exact hdvd (hord ▸ orderOf_dvd_of_pow_eq_one h3)
    have hsum := sum_hom_units_eq_zero f hf
    have h4 : ∀ g : G, f g = (g.val.val : F) ^ i := by
      intro g
      simp [f]
    rw [← hsum]
    exact Finset.sum_congr rfl (fun g _ => (h4 g).symm)
