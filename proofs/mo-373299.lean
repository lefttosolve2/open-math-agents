import OMAStatements.S_mo_373299

open OMA.S_mo_373299

private lemma mem_step {m : Fin 6 → Fin 6} {S : Finset (Fin 6)} {v : Fin 6} :
    v ∈ step m S ↔ v ∈ S ∨ m v ∈ S := by
  simp [step]

private lemma step_eq_union_image {m : Fin 6 → Fin 6} (hm : IsPM m) (S : Finset (Fin 6)) :
    step m S = S ∪ S.image m := by
  ext v
  simp only [mem_step, Finset.mem_union, Finset.mem_image]
  refine or_congr_right ⟨?_, ?_⟩
  · intro hv
    exact ⟨m v, hv, (hm v).1⟩
  · rintro ⟨w, hw, rfl⟩
    simpa only [(hm w).1] using hw

private lemma card_after_two {m1 m2 : Fin 6 → Fin 6} (h1 : IsPM m1) (h2 : IsPM m2)
    (h12 : ∀ v, m1 v ≠ m2 v) : (step m2 (step m1 {0})).card = 4 := by
  have hfirst : step m1 {0} = {0, m1 0} := by
    rw [step_eq_union_image h1, Finset.image_singleton, Finset.singleton_union]
  have hzero : (0 : Fin 6) ≠ m2 (m1 0) := by
    intro h
    apply h12 0
    simpa only [(h2 (m1 0)).1] using congrArg m2 h.symm
  have hinj : Function.Injective m2 :=
    Function.Involutive.injective (fun v => (h2 v).1)
  have hpartners : m2 0 ≠ m2 (m1 0) := fun h => (h1 0).2 (hinj h).symm
  rw [hfirst, step_eq_union_image h2, Finset.image_insert, Finset.image_singleton,
    Finset.insert_union, Finset.singleton_union]
  simp [Finset.card_insert_of_notMem, (h1 0).2.symm, (h2 0).2.symm, hzero, h12 0,
    (h2 (m1 0)).2.symm, hpartners]

private lemma infect_after_three {m1 m2 m3 : Fin 6 → Fin 6}
    (h1 : IsPM m1) (h2 : IsPM m2) (h3 : IsPM m3)
    (h12 : ∀ v, m1 v ≠ m2 v) (h23 : ∀ v, m2 v ≠ m3 v) :
    step m3 (step m2 (step m1 {0})) = Finset.univ := by
  let S := step m2 (step m1 {0})
  have hcompl : Sᶜ.card = 2 := by
    simp only [S, Finset.card_compl, Fintype.card_fin, card_after_two h1 h2 h12]
  apply Finset.eq_univ_of_forall
  intro v
  change v ∈ step m3 S
  rw [mem_step]
  by_contra! h
  obtain ⟨hv, hv3⟩ := h
  -- The second matching preserves the set of vertices uninfected after two rounds.
  have hv2 : m2 v ∉ S := by
    have hmem : m2 v ∈ S ↔ v ∈ S := by
      simp only [S, mem_step, (h2 v).1, or_comm]
    exact fun h => hv (hmem.mp h)
  let T : Finset (Fin 6) := {v, m2 v, m3 v}
  have hsub : T ⊆ Sᶜ := by
    simp only [T, Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_compl]
    exact ⟨hv, hv2, hv3⟩
  have hcard : T.card = 3 := by
    simp [T, Finset.card_insert_of_notMem, (h2 v).2.symm, (h3 v).2.symm, h23 v]
  have hle := Finset.card_le_card hsub
  omega

theorem OMA.solution : type_of% @OMA.S_mo_373299.main := by
  constructor
  · intro m1 m2 m3 h1 h2 h3 h12 _ h23
    exact infect_after_three h1 h2 h3 h12 h23
  · -- Using PoissonSummation's split into pairs, each round matches one pair internally
    -- and joins the other two pairs to each other.
    let m1 : Fin 6 → Fin 6 := ![1, 0, 4, 5, 2, 3]
    let m2 : Fin 6 → Fin 6 := ![2, 3, 0, 1, 5, 4]
    let m3 : Fin 6 → Fin 6 := ![4, 5, 3, 2, 0, 1]
    have h1 : IsPM m1 := by
      intro v
      fin_cases v <;> decide
    have h2 : IsPM m2 := by
      intro v
      fin_cases v <;> decide
    have h3 : IsPM m3 := by
      intro v
      fin_cases v <;> decide
    have h12 : ∀ v, m1 v ≠ m2 v := by
      intro v
      fin_cases v <;> decide
    have h13 : ∀ v, m1 v ≠ m3 v := by
      intro v
      fin_cases v <;> decide
    have h23 : ∀ v, m2 v ≠ m3 v := by
      intro v
      fin_cases v <;> decide
    refine ⟨m1, m2, m3, h1, h2, h3, h12, h13, h23, ?_,
      infect_after_three h1 h2 h3 h12 h23⟩
    intro hfull
    have hcard := card_after_two h1 h2 h12
    rw [hfull, Finset.card_univ, Fintype.card_fin] at hcard
    omega
