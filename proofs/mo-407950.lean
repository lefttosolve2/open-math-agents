import OMAStatements.S_mo_407950

theorem OMA.solution : type_of% @OMA.S_mo_407950.main := by
  intro M f h
  classical
  set A := Finset.univ.filter (fun σ : Fin 4 → Bool => ∀ m : Fin M, ∃ i : Fin 3, σ (f m i).1 = (f m i).2)
    with hA
  have hc : (Finset.univ \ A).card = 1 := by
    rw [Finset.card_univ_diff, h]; simp
  obtain ⟨σ0, hσ0⟩ := Finset.card_eq_one.mp hc
  have h0 : σ0 ∉ A := (Finset.mem_sdiff.mp (hσ0 ▸ Finset.mem_singleton_self σ0)).2
  rw [hA, Finset.mem_filter] at h0
  push Not at h0
  obtain ⟨m, hm⟩ := h0 (Finset.mem_univ _)
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, ∀ i : Fin 3, (f m i).1 ≠ j := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (Fin 4)) ⊆ Finset.univ.image (fun i : Fin 3 => (f m i).1) := by
      intro j _
      obtain ⟨i, hi⟩ := hcon j
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
    have := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3))) (f := fun i => (f m i).1)
    simp at this h2
    omega
  set σ1 := Function.update σ0 j (!σ0 j)
  have h1 : σ1 ∈ Finset.univ \ A := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hA, Finset.mem_filter]
    push Not
    refine fun _ => ⟨m, fun i => ?_⟩
    simp only [σ1]; rw [Function.update_of_ne (hj i)]
    exact hm i
  rw [hσ0, Finset.mem_singleton] at h1
  have := congrFun h1 j
  simp [σ1] at this
