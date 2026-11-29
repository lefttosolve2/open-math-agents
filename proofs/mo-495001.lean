import OMAStatements.S_mo_495001

/-!
# Disproof of mo-495001

We disprove `OMA.S_mo_495001.main` using the local ring `R = TrivSqZeroExt ℚ (Fin 3 → ℚ)`
in which `2` is a unit, and the 3x3 symmetric matrix `A` of units whose scalar part is
the all-ones matrix and whose nilpotent part has linearly independent entries `(e0, e1; e1, e2)`
in the bottom-right 2x2 block and zeros elsewhere.

If `P * A * P.transpose` is diagonal for an invertible `P`, then the scalar part `P0` is
invertible and its row sums `v i` satisfy `v i * v j = 0` for all `i ≠ j`, forcing
`v i = v j = 0` for some distinct `i ≠ j`. The nilpotent part of `(P * A * P.transpose) i j = 0`
then yields `P0 i 1 * P0 j 1 = 0`, `P0 i 1 * P0 j 2 + P0 i 2 * P0 j 1 = 0`, and
`P0 i 2 * P0 j 2 = 0`, which forces either row `i` or row `j` of `P0` to be identically zero,
contradicting `P0.det ≠ 0`.
-/

namespace OMA.P_mo_495001

abbrev R : Type := TrivSqZeroExt ℚ (Fin 3 → ℚ)

private lemma isUnit_R_iff (x : R) : IsUnit x ↔ x.fst ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h
    have h1 : (u.val * u.inv).fst = 1 := by simp
    rw [TrivSqZeroExt.fst_mul, h, zero_mul] at h1
    exact zero_ne_one h1
  · intro hx
    refine isUnit_iff_exists_inv.mpr ⟨TrivSqZeroExt.inl x.fst⁻¹ +
      TrivSqZeroExt.inr (-(x.fst⁻¹ * x.fst⁻¹) • x.snd), ?_⟩
    refine TrivSqZeroExt.ext ?_ (funext fun k => ?_)
    · simp [hx]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_one, add_zero, zero_add,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, op_smul_eq_smul]
      field_simp [hx]
      ring

private instance : Nontrivial R :=
  ⟨⟨1, 0, fun h => zero_ne_one (congrArg TrivSqZeroExt.fst h).symm⟩⟩

private instance : IsLocalRing R :=
  IsLocalRing.of_nonunits_add fun a b ha hb => by
    simp only [mem_nonunits_iff, isUnit_R_iff, not_not] at ha hb ⊢
    simp [ha, hb]

private def M : Matrix (Fin 3) (Fin 3) (Fin 3 → ℚ)
  | 1, 1 => Pi.single 0 1
  | 1, 2 => Pi.single 1 1
  | 2, 1 => Pi.single 1 1
  | 2, 2 => Pi.single 2 1
  | _, _ => 0

private def A : Matrix (Fin 3) (Fin 3) R :=
  fun i j => TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (M i j)

private lemma A_transpose : A.transpose = A :=
  Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

private lemma A_isUnit : ∀ i j, IsUnit (A i j) := by
  intro i j
  rw [isUnit_R_iff]
  simp [A]

private lemma two_isUnit : IsUnit (2 : R) := by
  rw [isUnit_R_iff, ← one_add_one_eq_two]
  simp

end OMA.P_mo_495001

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495001.main) := by
  open OMA.P_mo_495001 in
  intro h
  obtain ⟨P, hP, hdiag⟩ := h R two_isUnit 3 A A_transpose A_isUnit
  let P0 : Matrix (Fin 3) (Fin 3) ℚ := fun i j => (P i j).fst
  let P1 : Matrix (Fin 3) (Fin 3) (Fin 3 → ℚ) := fun i j => (P i j).snd
  obtain ⟨Q, hPQ⟩ := isUnit_iff_exists_inv.mp hP
  let Q0 : Matrix (Fin 3) (Fin 3) ℚ := fun i j => (Q i j).fst
  have hP0Q0 : P0 * Q0 = 1 := by
    ext i j
    have hij := congrArg (fun X : Matrix (Fin 3) (Fin 3) R => (X i j).fst) hPQ
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul] at hij ⊢
    split_ifs at hij ⊢ <;> simpa [P0, Q0] using hij
  have hP0_det : P0.det ≠ 0 := by
    intro hdet
    have h1 : (P0 * Q0).det = 1 := by rw [hP0Q0, Matrix.det_one]
    rw [Matrix.det_mul, hdet, zero_mul] at h1
    exact zero_ne_one h1
  let v : Fin 3 → ℚ := fun i => P0 i 0 + P0 i 1 + P0 i 2
  have hv : ∀ i j : Fin 3, i ≠ j → v i * v j = 0 := by
    intro i j hij
    have h0 := congrArg TrivSqZeroExt.fst (hdiag i j hij)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_zero,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, A, add_zero, mul_one] at h0
    dsimp only [v, P0]
    linear_combination h0
  have hex : ∃ i j : Fin 3, i ≠ j ∧ v i = 0 ∧ v j = 0 := by
    by_cases h0 : v 0 = 0
    · by_cases h1 : v 1 = 0
      · exact ⟨0, 1, by decide, h0, h1⟩
      · have h2 : v 2 = 0 := (mul_eq_zero.mp (hv 1 2 (by decide))).resolve_left h1
        exact ⟨0, 2, by decide, h0, h2⟩
    · have h1 : v 1 = 0 := (mul_eq_zero.mp (hv 0 1 (by decide))).resolve_left h0
      have h2 : v 2 = 0 := (mul_eq_zero.mp (hv 0 2 (by decide))).resolve_left h0
      exact ⟨1, 2, by decide, h1, h2⟩
  obtain ⟨i, j, hij, hvi, hvj⟩ := hex
  have hsnd : ∀ c : Fin 3, ((P * A * P.transpose) i j).snd c = 0 := by
    intro c
    rw [hdiag i j hij]
    rfl
  have hc0 := hsnd 0
  have hc1 := hsnd 1
  have hc2 := hsnd 2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add,
    TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
    TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, A, M, Pi.add_apply,
    Pi.smul_apply, Pi.zero_apply, smul_eq_mul, op_smul_eq_smul,
    Pi.single_apply, Fin.isValue, Fin.reduceEq, ite_false, ite_true,
    add_zero, zero_add, mul_one, mul_zero] at hc0 hc1 hc2
  have hvi' : P0 i 0 + P0 i 1 + P0 i 2 = 0 := hvi
  have hvj' : P0 j 0 + P0 j 1 + P0 j 2 = 0 := hvj
  have e0 : P0 i 1 * P0 j 1 = 0 := by
    dsimp only [P0] at hvi' hvj' ⊢
    linear_combination hc0 - (P1 j 0 0 + P1 j 1 0 + P1 j 2 0) * hvi' -
      (P1 i 0 0 + P1 i 1 0 + P1 i 2 0) * hvj'
  have e1 : P0 i 1 * P0 j 2 + P0 i 2 * P0 j 1 = 0 := by
    dsimp only [P0] at hvi' hvj' ⊢
    linear_combination hc1 - (P1 j 0 1 + P1 j 1 1 + P1 j 2 1) * hvi' -
      (P1 i 0 1 + P1 i 1 1 + P1 i 2 1) * hvj'
  have e2 : P0 i 2 * P0 j 2 = 0 := by
    dsimp only [P0] at hvi' hvj' ⊢
    linear_combination hc2 - (P1 j 0 2 + P1 j 1 2 + P1 j 2 2) * hvi' -
      (P1 i 0 2 + P1 i 1 2 + P1 i 2 2) * hvj'
  have hrow : (∀ k : Fin 3, P0 i k = 0) ∨ (∀ k : Fin 3, P0 j k = 0) := by
    rcases mul_eq_zero.mp e0 with hi1 | hj1
    · rcases mul_eq_zero.mp e2 with hi2 | hj2
      · left; intro k; fin_cases k
        · dsimp; linarith [hvi']
        · exact hi1
        · exact hi2
      · rw [hi1, zero_mul, zero_add] at e1
        rcases mul_eq_zero.mp e1 with hi2 | hj1'
        · left; intro k; fin_cases k
          · dsimp; linarith [hvi']
          · exact hi1
          · exact hi2
        · right; intro k; fin_cases k
          · dsimp; linarith [hvj']
          · exact hj1'
          · exact hj2
    · rcases mul_eq_zero.mp e2 with hi2 | hj2
      · rw [hj1, mul_zero, add_zero] at e1
        rcases mul_eq_zero.mp e1 with hi1' | hj2'
        · left; intro k; fin_cases k
          · dsimp; linarith [hvi']
          · exact hi1'
          · exact hi2
        · right; intro k; fin_cases k
          · dsimp; linarith [hvj']
          · exact hj1
          · exact hj2'
      · right; intro k; fin_cases k
        · dsimp; linarith [hvj']
        · exact hj1
        · exact hj2
  rcases hrow with hi0 | hj0
  · exact hP0_det (Matrix.det_eq_zero_of_row_eq_zero i hi0)
  · exact hP0_det (Matrix.det_eq_zero_of_row_eq_zero j hj0)
