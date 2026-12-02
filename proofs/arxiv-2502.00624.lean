import OMAStatements.S_arxiv_2502_00624

open Matrix

private theorem nilpotent_power {K : Type} [Field K] (m : ℕ)
    (A : Matrix (Fin m) (Fin m) K) (hA : ∀ i j, i ≤ j → A i j = 0) :
    A ^ m = 0 := by
  have hz (k : ℕ) : ∀ i j : Fin m, i.val < j.val + k → (A ^ k) i j = 0 := by
    induction k with
    | zero =>
        intro i j hij
        have hne : i ≠ j := by
          rintro rfl
          omega
        simp [hne]
    | succ k ih =>
        intro i j hij
        rw [pow_succ, Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro l _
        by_cases hlj : l ≤ j
        · rw [hA l j hlj, mul_zero]
        · have hij' : i.val < l.val + k := by
            have hlt : j.val < l.val := lt_of_not_ge hlj
            omega
          rw [ih i l hij', zero_mul]
  ext i j
  exact hz m i j (by have := i.isLt; omega)

private theorem geometric_inverse {K : Type} [Field K] (m : ℕ)
    (A : Matrix (Fin m) (Fin m) K) (hA : ∀ i j, i ≤ j → A i j = 0) :
    (1 + A) * (∑ k ∈ Finset.range m, (-A) ^ k) = 1 := by
  have hn := nilpotent_power m (-A) (fun i j hij => by simp [hA i j hij])
  simpa only [sub_neg_eq_add, hn, sub_zero] using mul_neg_geom_sum (-A) m

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_00624.main := by
  intro K _ m L d hL hd
  dsimp
  let D : Matrix (Fin m) (Fin m) K := diagonal d
  let B : Matrix (Fin m) (Fin m) K := diagonal (fun i => (d i)⁻¹)
  have hDB : D * B = 1 := by
    dsimp [D, B]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [hd i]
    · simp [hij]
  have hB : D⁻¹ = B := Matrix.inv_eq_right_inv hDB
  have hz : ∀ i j, i ≤ j → (B * L) i j = 0 := by
    intro i j hij
    rw [show B = diagonal (fun i => (d i)⁻¹) from rfl, Matrix.diagonal_mul, hL i j hij, mul_zero]
  have hfactor : D + L = D * (1 + B * L) := by
    simp only [mul_add, mul_one, ← mul_assoc, hDB, one_mul]
  constructor
  · exact Matrix.inv_eq_right_inv (geometric_inverse m L hL)
  · change (D + L)⁻¹ = (∑ k ∈ Finset.range m, (-(D⁻¹ * L)) ^ k) * D⁻¹
    rw [hB]
    apply Matrix.inv_eq_right_inv
    rw [hfactor, mul_assoc, ← mul_assoc (1 + B * L), geometric_inverse m (B * L) hz, one_mul, hDB]
