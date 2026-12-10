import OMAStatements.S_mo_407425

open scoped BigOperators

private lemma pathWeight_eq_pow {n : ℕ} (P : Matrix (OMA.S_mo_407425.Letter n) (OMA.S_mo_407425.Letter n) ℝ) :
    ∀ t i j, OMA.S_mo_407425.pathWeight P t i j = (P ^ t) i j
  | 0, i, j => by
    simp [OMA.S_mo_407425.pathWeight, Matrix.one_apply]
  | t + 1, i, j => by
    simp only [OMA.S_mo_407425.pathWeight, pow_succ', Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [pathWeight_eq_pow P t z j]

private lemma afterObservation_eq {n : ℕ}
    (P : Matrix (OMA.S_mo_407425.Letter n) (OMA.S_mo_407425.Letter n) ℝ)
    (last : OMA.S_mo_407425.Letter n → ℝ) :
    ∀ (rest : List (ℕ × OMA.S_mo_407425.Letter n)) (i : OMA.S_mo_407425.Letter n),
      OMA.S_mo_407425.afterObservation P last i rest =
      OMA.S_mo_407425.matrixObservations P last i rest
  | [], _ => rfl
  | (t, j) :: rest, i => by
    simp only [OMA.S_mo_407425.afterObservation, OMA.S_mo_407425.matrixObservations,
      pathWeight_eq_pow, afterObservation_eq P last rest j]

theorem OMA.solution : type_of% @OMA.S_mo_407425.main := by
  intro n P μ τ s k r i j rest
  simp_rw [pathWeight_eq_pow, afterObservation_eq]
  refine ⟨trivial, ?_⟩
  intro h1 h2
  have h1' : (∑ a, μ a * (P ^ (s + k)) a j) ≠ 0 := ne_of_gt h1
  have h2' : (∑ b, (P ^ r) j b * τ b) ≠ 0 := ne_of_gt h2
  field_simp
