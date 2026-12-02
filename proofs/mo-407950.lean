import OMAStatements.S_mo_407950

theorem OMA.solution : type_of% @OMA.S_mo_407950.main := by
  intro M f h
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 4 → Bool)))
    (fun σ : Fin 4 → Bool => ∀ m : Fin M, ∃ i : Fin 3, σ (f m i).1 = (f m i).2)
  have hcard : (Finset.univ : Finset (Fin 4 → Bool)).card = 16 := by
    simp
  rw [h, hcard] at hsum
  have hcompl : (Finset.univ.filter (fun σ : Fin 4 → Bool =>
      ¬ ∀ m : Fin M, ∃ i : Fin 3, σ (f m i).1 = (f m i).2)).card = 1 := by
    omega
  obtain ⟨σ0, hσ0⟩ := Finset.card_eq_one.mp hcompl
  have h0 : σ0 ∈ Finset.univ.filter (fun σ : Fin 4 → Bool =>
      ¬ ∀ m : Fin M, ∃ i : Fin 3, σ (f m i).1 = (f m i).2) := by
    rw [hσ0]; simp
  rw [Finset.mem_filter] at h0
  have h0' := h0.2
  push Not at h0'
  obtain ⟨m, hm⟩ := h0'
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, ∀ i : Fin 3, (f m i).1 ≠ j := by
    by_contra hcon
    push Not at hcon
    have hle := Fintype.card_le_of_surjective (fun i : Fin 3 => (f m i).1) hcon
    simp at hle
  have h1 : Function.update σ0 j (!σ0 j) ∈ Finset.univ.filter (fun σ : Fin 4 → Bool =>
      ¬ ∀ m : Fin M, ∃ i : Fin 3, σ (f m i).1 = (f m i).2) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    push Not
    refine ⟨m, fun i => ?_⟩
    rw [Function.update_of_ne (hj i)]
    exact hm i
  rw [hσ0, Finset.mem_singleton] at h1
  have h2 := congrFun h1 j
  simp at h2
