import OMAStatements.S_mo_272570

open OMA.S_mo_272570

private def F : BinaryQuadraticForm := ⟨2, 0, 3⟩
private def G : BinaryQuadraticForm := ⟨1, 0, 6⟩

private theorem equivOf {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (hd : IsUnit M.det)
    (he : ∀ x y : R,
      F.eval (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) =
        M.det * G.eval x y) : F.TwistedEquiv R G := by
  obtain ⟨T, hT⟩ := (Matrix.isUnit_iff_isUnit_det M).2 hd
  subst M
  refine ⟨T, ?_⟩
  intro x y
  unfold BinaryQuadraticForm.twistedEval
  rw [he]
  let u := Matrix.GeneralLinearGroup.det T
  change (↑(u⁻¹) : R) * ((↑u : R) * G.eval x y) = _
  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private theorem localEquiv (R : Type*) [CommRing R] [IsLocalRing R] : F.TwistedEquiv R G := by
  have h := IsLocalRing.isUnit_or_isUnit_of_add_one (a := (3 : R)) (b := -(2 : R)) (by ring)
  rcases h with h | h
  · apply equivOf (!![0, -3; 1, 0] : Matrix (Fin 2) (Fin 2) R)
    · simpa [Matrix.det_fin_two_of] using h
    · intro x y
      simp [Matrix.det_fin_two_of, BinaryQuadraticForm.eval, F, G]
      ring
  · apply equivOf (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) R)
    · simpa [Matrix.det_fin_two_of] using h
    · intro x y
      simp [Matrix.det_fin_two_of, BinaryQuadraticForm.eval, F, G]
      ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272570.main) := by
  intro H
  have hn : ¬ IsSquare F.disc := by
    rintro ⟨z, hz⟩
    change (-24 : ℤ) = z * z at hz
    nlinarith [sq_nonneg z]
  obtain ⟨T, ht⟩ := H F G (by decide) hn (fun p _ => localEquiv ℤ_[p])
  have he := ht 1 0
  simp [BinaryQuadraticForm.twistedEval, BinaryQuadraticForm.eval, F, G] at he
  change ((Matrix.GeneralLinearGroup.det T : ℤˣ) : ℤ) *
    (2 * T.val 0 0 ^ 2 + 3 * T.val 1 0 ^ 2) = 1 at he
  rcases Int.units_eq_one_or T.det with h | h <;> rw [h] at he <;> simp at he
  · by_cases ha : T.val 0 0 = 0
    · rw [ha] at he
      simp at he
      omega
    · have hp : 0 < T.val 0 0 ^ 2 := sq_pos_of_ne_zero ha
      have hp' : 1 ≤ T.val 0 0 ^ 2 := by omega
      nlinarith [sq_nonneg (T.val 1 0)]
  · nlinarith [sq_nonneg (T.val 0 0), sq_nonneg (T.val 1 0)]
