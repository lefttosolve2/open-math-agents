import OMAStatements.S_wp_babai_s_problem

theorem OMA.solution : type_of% @OMA.S_wp_babai_s_problem.main := by
  intro S T hS hT sS sT f hf
  have hcard : S.card = T.card := by
    refine Finset.card_bij (fun y _ => f y - f 0) ?_ ?_ ?_
    · intro y hy
      have := (hf 0 y).mp (by simpa using hy)
      exact this
    · intro y1 _ y2 _ h
      exact f.injective (sub_left_inj.mp h)
    · intro z hz
      refine ⟨f.symm (z + f 0), ?_, by simp⟩
      have h := (hf 0 (f.symm (z + f 0))).mpr (by simpa using hz)
      simpa using h
  have hS4 : (4 : Fin 5) ∈ S ↔ (1 : Fin 5) ∈ S := by
    rw [show (4 : Fin 5) = -1 from rfl]
    exact (sS 1).symm
  have hS3 : (3 : Fin 5) ∈ S ↔ (2 : Fin 5) ∈ S := by
    rw [show (3 : Fin 5) = -2 from rfl]
    exact (sS 2).symm
  have hT4 : (4 : Fin 5) ∈ T ↔ (1 : Fin 5) ∈ T := by
    rw [show (4 : Fin 5) = -1 from rfl]
    exact (sT 1).symm
  have hT3 : (3 : Fin 5) ∈ T ↔ (2 : Fin 5) ∈ T := by
    rw [show (3 : Fin 5) = -2 from rfl]
    exact (sT 2).symm
  have hcard_eq : ∀ A : Finset (Fin 5),
      A.card = (if (0 : Fin 5) ∈ A then 1 else 0) + (if (1 : Fin 5) ∈ A then 1 else 0) +
        (if (2 : Fin 5) ∈ A then 1 else 0) + (if (3 : Fin 5) ∈ A then 1 else 0) +
        (if (4 : Fin 5) ∈ A then 1 else 0) := by
    intro A
    have : A.card = ∑ x : Fin 5, if x ∈ A then 1 else 0 := by simp
    rw [this, Fin.sum_univ_five]
  rw [hcard_eq S, hcard_eq T] at hcard
  by_cases h1 : (1 : Fin 5) ∈ S <;> by_cases h2 : (2 : Fin 5) ∈ S <;>
    by_cases h3 : (1 : Fin 5) ∈ T <;> by_cases h4 : (2 : Fin 5) ∈ T
  · refine ⟨1, by decide, fun x => ?_⟩
    fin_cases x <;> simp_all
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · refine ⟨1, by decide, fun x => ?_⟩
    fin_cases x <;> simp_all
  · refine ⟨2, by decide, fun x => ?_⟩
    fin_cases x <;> simp_all
  · simp_all
  · simp_all
  · refine ⟨2, by decide, fun x => ?_⟩
    fin_cases x <;> simp_all
  · refine ⟨1, by decide, fun x => ?_⟩
    fin_cases x <;> simp_all
  · simp_all
  · simp_all
  · simp_all
  · simp_all
  · refine ⟨1, by decide, fun x => ?_⟩
    fin_cases x <;> simp_all
