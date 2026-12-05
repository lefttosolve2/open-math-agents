import OMAStatements.S_mo_325410
import Mathlib

open OMA.S_mo_325410 Matrix

private theorem selected_eq {m n : ℕ} (e : Fin n ↪ Fin m)
    (A : Matrix (Fin m) (Fin m) ℂ) :
    Aᴴ * selected e * A = (rows e A)ᴴ * rows e A := by
  classical
  ext i j
  unfold selected
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  have he : ∀ k : Fin m,
      star (A k i) * (if k ∈ Set.range e then 1 else 0) * A k j =
        if k ∈ Set.range e then star (A k i) * A k j else 0 := by
    intro k
    split <;> simp_all
  simp_rw [he, ← Finset.sum_filter]
  have hf : (Finset.univ.filter (· ∈ Set.range e) : Finset (Fin m)) =
      Finset.univ.map e := by
    ext k
    simp
  rw [hf, Finset.sum_map]
  rfl

private theorem reduced {m n : ℕ} (U : Matrix (Fin n) (Fin m) ℂ)
    (d : Fin m → ℝ) (t : ℂ) (ht : ∀ i, t ≠ (d i : ℂ)) :
    (Uᴴ * U + diagonal (fun i => (d i : ℂ))).charpoly.eval t =
      (∏ i, (t - (d i : ℂ))) *
        (1 - U * diagonal (fun i => (t - (d i : ℂ))⁻¹) * Uᴴ).det := by
  let D : Matrix (Fin m) (Fin m) ℂ := diagonal (fun i => t - (d i : ℂ))
  have hD : IsUnit D.det := by
    change IsUnit (diagonal (fun i : Fin m => t - (d i : ℂ))).det
    rw [isUnit_iff_ne_zero, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (ht i))
  have he : scalar (Fin m) t - (Uᴴ * U + diagonal (fun i => (d i : ℂ))) =
      D + (-Uᴴ) * U := by
    rw [Matrix.neg_mul]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [D]
      ring
    · simp [D, hij, Matrix.scalar_apply, Matrix.diagonal_apply_ne]
  have hinv : D⁻¹ = diagonal (fun i => (t - (d i : ℂ))⁻¹) := by
    apply Matrix.inv_eq_right_inv
    change diagonal (fun i : Fin m => t - (d i : ℂ)) *
      diagonal (fun i : Fin m => (t - (d i : ℂ))⁻¹) = 1
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => mul_inv_cancel₀ (sub_ne_zero.mpr (ht i)))
  rw [eval_charpoly, he, det_add_mul _ _ hD, hinv]
  simp [D, Matrix.mul_neg, sub_eq_add_neg]

theorem OMA.solution : type_of% @OMA.S_mo_325410.main := by
  intro m n e A d
  dsimp only
  rw [selected_eq]
  refine ⟨reduced _ d, fun p hp => ?_⟩
  apply Polynomial.eq_of_infinite_eval_eq
  have hi : (Set.range (fun i : Fin m => (d i : ℂ)))ᶜ.Infinite :=
    (Set.finite_range _).infinite_compl
  apply hi.mono
  intro t h
  have ht (i : Fin m) : t ≠ (d i : ℂ) := fun he => h ⟨i, he.symm⟩
  exact (hp t ht).trans (reduced _ d t ht).symm
