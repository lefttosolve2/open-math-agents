import OMAStatements.S_mo_427521

namespace OMA.P_mo_427521

open OMA.S_mo_427521 MeasureTheory Set

theorem solution : type_of% @OMA.S_mo_427521.main := by
  intro f hf N
  dsimp only
  let V : Matrix (Fin N) (Fin N) ℝ := Matrix.vandermonde (fun k : Fin N => (k.val : ℝ))
  let U : Matrix (Fin N) (Fin N) ℝ := fun j n =>
    if j.val ≤ n.val then
      (n.val.choose j.val : ℝ) * ∫ x in Icc (0 : ℝ) 1, f x * x ^ (n.val - j.val)
    else 0
  have hf_pow : ∀ m : ℕ, IntegrableOn (fun x : ℝ => f x * x ^ m) (Icc (0 : ℝ) 1) := by
    intro m
    have hmul := hf.bdd_mul (c := (1 : ℝ)) (continuous_pow m).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => by
        rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
        exact pow_le_one₀ hx.1 hx.2)
    change Integrable (fun x : ℝ => f x * x ^ m) (volume.restrict (Icc (0 : ℝ) 1))
    simpa [mul_comm] using hmul
  have hA : (fun (k n : Fin N) => ∫ x in Icc (0 : ℝ) 1, f x * (x + (k.val : ℝ)) ^ n.val) = V * U := by
    ext k n
    rw [Matrix.mul_apply]
    have hexp : ∀ x : ℝ, f x * (x + (k.val : ℝ)) ^ n.val =
        ∑ j : Fin N, (if j.val ≤ n.val then
          ((k.val : ℝ) ^ j.val * (n.val.choose j.val : ℝ)) * (f x * x ^ (n.val - j.val))
        else 0) := by
      intro x
      rw [add_comm, add_pow, Finset.mul_sum]
      rw [← Finset.sum_filter]
      refine (Finset.sum_bij (fun (j : ℕ) (hj : j ∈ Finset.range (n.val + 1)) =>
        (⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.succ_le_of_lt n.isLt)⟩ : Fin N))
        ?_ ?_ ?_ ?_).trans (by rfl)
      · intro j hj
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)⟩
      · intro j₁ _ j₂ _ h
        exact congrArg Fin.val h
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact ⟨j.val, Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2), rfl⟩
      · intro j _
        dsimp only
        ring
    simp_rw [hexp]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [V, U, Matrix.vandermonde, Matrix.of_apply]
      split_ifs with hjn
      · rw [integral_const_mul]
        ring
      · simp
    · intro j _
      split_ifs with hjn
      · exact (hf_pow (n.val - j.val)).const_mul _
      · exact integrable_zero _ _ _
  rw [hA, Matrix.det_mul]
  have hU_tri : U.BlockTriangular id := by
    intro i j hij
    dsimp only [id, U] at hij ⊢
    rw [if_neg (not_le.mpr (Fin.lt_def.mp hij))]
  have hU_det : U.det = (∫ x in Icc (0 : ℝ) 1, f x) ^ N := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    have hdiag : ∀ i : Fin N, U i i = ∫ x in Icc (0 : ℝ) 1, f x := by
      intro i
      dsimp only [U]
      rw [if_pos le_rfl, Nat.choose_self, Nat.sub_self]
      simp
    simp [hdiag]
  rw [hU_det, Matrix.det_vandermonde, mul_comm]

end OMA.P_mo_427521

theorem OMA.solution : type_of% @OMA.S_mo_427521.main :=
  OMA.P_mo_427521.solution
