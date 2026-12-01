import OMAStatements.S_mo_498613

open OMA.S_mo_498613

theorem sqrt_norm_add (x y : ℂ) : Real.sqrt ‖x + y‖ ≤ Real.sqrt ‖x‖ + Real.sqrt ‖y‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt (norm_nonneg x), Real.sq_sqrt (norm_nonneg y),
    Real.sqrt_nonneg ‖x‖, Real.sqrt_nonneg ‖y‖, norm_add_le x y,
    mul_nonneg (Real.sqrt_nonneg ‖x‖) (Real.sqrt_nonneg ‖y‖)]

theorem sqrt_norm_sum {ι : Type} (s : Finset ι) (g : ι → ℂ) :
    Real.sqrt ‖∑ k ∈ s, g k‖ ≤ ∑ k ∈ s, Real.sqrt ‖g k‖ :=
  Finset.le_sum_of_subadditive (fun x : ℂ => Real.sqrt ‖x‖) (by simp) sqrt_norm_add s g

theorem Z_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Z (A * B) ≤ Z A * Z B := by
  unfold Z
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ∑ j, Real.sqrt ‖(A * B) i j‖
      ≤ ∑ j, ∑ k, Real.sqrt ‖A i k‖ * Real.sqrt ‖B k j‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        refine (sqrt_norm_sum _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_mul, Real.sqrt_mul (norm_nonneg _)]
    _ = ∑ k, Real.sqrt ‖A i k‖ * ∑ j, Real.sqrt ‖B k j‖ := by
        rw [Finset.sum_comm]
        simp [Finset.mul_sum]
    _ ≤ ∑ k, Real.sqrt ‖A i k‖ * ∑ k', ∑ j, Real.sqrt ‖B k' j‖ := by
        refine Finset.sum_le_sum fun k _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact Finset.single_le_sum (f := fun k' => ∑ j, Real.sqrt ‖B k' j‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ k)
    _ = _ := by rw [Finset.sum_mul]

theorem OMA.solution : type_of% @OMA.S_mo_498613.main := by
  intro n A B c
  refine ⟨?_, ?_, Z_mul_le A B, ?_⟩
  · unfold Z
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sqrt_norm_add _ _
  · unfold Z
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Real.sqrt_mul (norm_nonneg _)]
  · intro h
    have h1 := Z_mul_le A B
    rw [h] at h1
    refine le_trans (le_of_eq ?_) h1
    unfold Z
    have key : ∀ i j : Fin n, Real.sqrt ‖(if i = j then (1 : ℂ) else 0)‖ = if i = j then 1 else 0 := by
      intro i j
      split_ifs <;> simp
    simp [Matrix.one_apply, key]
