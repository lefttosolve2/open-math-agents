import OMAStatements.S_mo_325410

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_325410.main := by
  intro m n e A d
  dsimp only
  set C : Matrix (Fin m) (Fin m) ℂ :=
    Aᴴ * OMA.S_mo_325410.selected e * A + diagonal (fun i => (d i : ℂ))
  set U : Matrix (Fin n) (Fin m) ℂ := OMA.S_mo_325410.rows e A
  have hADA : Aᴴ * OMA.S_mo_325410.selected e * A = Uᴴ * U := by
    ext j k
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hinner : ∀ x : Fin m,
        (Aᴴ * OMA.S_mo_325410.selected e) j x =
          if x ∈ Set.range e then star (A x j) else 0 := by
      intro x
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single x]
      · simp only [Matrix.conjTranspose_apply, OMA.S_mo_325410.selected, Matrix.diagonal_apply, ↓reduceIte]
        split_ifs <;> simp
      · intro y _ hyx
        simp [OMA.S_mo_325410.selected, Matrix.diagonal_apply, hyx]
      · intro h; exact absurd (Finset.mem_univ x) h
    simp_rw [hinner]
    have hsum_range : (∑ x : Fin m, (if x ∈ Set.range e then star (A x j) else 0) * A x k) =
        ∑ x ∈ Finset.univ.image e, star (A x j) * A x k := by
      have hite : ∀ x : Fin m,
          (if x ∈ Set.range e then star (A x j) else 0) * A x k =
            if x ∈ Finset.univ.image e then star (A x j) * A x k else 0 := by
        intro x
        by_cases hx : x ∈ Set.range e
        · have hx' : x ∈ Finset.univ.image e := by simpa using hx
          rw [if_pos hx, if_pos hx']
        · have hx' : x ∉ Finset.univ.image e := by simpa using hx
          rw [if_neg hx, if_neg hx', zero_mul]
      simp_rw [hite]
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp
    rw [hsum_range, Finset.sum_image (fun a _ b _ h => e.injective h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [U, OMA.S_mo_325410.rows, Matrix.conjTranspose_apply]
  have hformula : ∀ t : ℂ, (∀ i, t ≠ (d i : ℂ)) →
      C.charpoly.eval t = (∏ i, (t - (d i : ℂ))) *
        (1 - U * diagonal (fun i => (t - (d i : ℂ))⁻¹) * Uᴴ).det := by
    intro t ht
    rw [Matrix.eval_charpoly]
    let D : Matrix (Fin m) (Fin m) ℂ := diagonal (fun i => t - (d i : ℂ))
    let Dinv : Matrix (Fin m) (Fin m) ℂ := diagonal (fun i => (t - (d i : ℂ))⁻¹)
    have hDDinv : D * Dinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin m => (t - (d i : ℂ)) * (t - (d i : ℂ))⁻¹) = fun _ => 1 := by
        ext i
        exact mul_inv_cancel₀ (sub_ne_zero.mpr (ht i))
      rw [h1, Matrix.diagonal_one]
    have hmat : Matrix.scalar (Fin m) t - C = D * (1 - Dinv * Uᴴ * U) := by
      have hscal : Matrix.scalar (Fin m) t - diagonal (fun i => (d i : ℂ)) = D := by
        ext i j
        simp [D, Matrix.scalar_apply, Matrix.diagonal_apply]
        split_ifs <;> simp
      calc Matrix.scalar (Fin m) t - C
          = (Matrix.scalar (Fin m) t - diagonal (fun i => (d i : ℂ))) -
              (Aᴴ * OMA.S_mo_325410.selected e * A) := by
                simp only [C]; abel
        _ = D - Uᴴ * U := by rw [hscal, hADA]
        _ = D * 1 - (D * Dinv) * (Uᴴ * U) := by rw [Matrix.mul_one, hDDinv, Matrix.one_mul]
        _ = D * (1 - Dinv * Uᴴ * U) := by
              rw [Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    have hchar : (C.charpoly.eval t) = (Matrix.scalar (Fin m) t - C).det := by
      rw [Matrix.eval_charpoly]
    rw [← hchar, Matrix.eval_charpoly] at *
    -- Use Matrix.det_one_add_mul_comm (Sylvester determinant identity)
    have hdet_eq : (Matrix.scalar (Fin m) t - C).det =
        (∏ i, (t - (d i : ℂ))) * (1 - U * Dinv * Uᴴ).det := by
      rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
      congr 1
      have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) - Dinv * Uᴴ * U =
          1 + (-(Dinv * Uᴴ)) * U := by
        simp [sub_eq_add_neg, Matrix.neg_mul]
      have h2 : (1 : Matrix (Fin n) (Fin n) ℂ) - U * Dinv * Uᴴ =
          1 + U * (-(Dinv * Uᴴ)) := by
        simp [sub_eq_add_neg, Matrix.mul_neg, Matrix.mul_assoc]
      rw [h1, h2]
      exact Matrix.det_one_add_mul_comm (-(Dinv * Uᴴ)) U
    simpa [Matrix.eval_charpoly] using hdet_eq
  refine ⟨hformula, ?_⟩
  intro p hp
  apply Polynomial.eq_of_infinite_eval_eq
  have hinf : (Set.univ \ Set.range (fun i : Fin m => (d i : ℂ))).Infinite :=
    Set.infinite_univ.diff (Set.finite_range _)
  refine hinf.mono fun t ht => ?_
  have hne : ∀ i : Fin m, t ≠ (d i : ℂ) := by
    intro i hi
    exact ht.2 ⟨i, hi.symm⟩
  show p.eval t = C.charpoly.eval t
  rw [hp t hne, hformula t hne]
