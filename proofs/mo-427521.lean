import OMAStatements.S_mo_427521

open MeasureTheory Set Finset

theorem OMA.solution : type_of% @OMA.S_mo_427521.main := by
  intro f hf N
  dsimp only
  let I := Icc (0 : ℝ) 1
  let μ (j : ℕ) : ℝ := ∫ x in I, f x * x ^ j
  let C (j n : ℕ) : ℝ := if j ≤ n then (n.choose j : ℝ) * μ (n - j) else 0
  let B : Matrix (Fin N) (Fin N) ℝ := fun j n => C j.val n.val
  let v (j : Fin N) : ℝ := j.val
  have hmoment (j : ℕ) : IntegrableOn (fun x : ℝ => f x * x ^ j) I :=
    hf.mul_continuousOn ((continuous_id.pow j).continuousOn) isCompact_Icc
  have hentry (k n : Fin N) :
      (∫ x in I, f x * (x + v k) ^ n.val) =
        ∑ j ∈ range (n.val + 1), v k ^ j * C j n.val := by
    calc
      _ = ∫ x in I, ∑ j ∈ range (n.val + 1),
        (v k ^ j * (n.val.choose j : ℝ)) * (f x * x ^ (n.val - j)) := by
          congr 1
          funext x
          rw [add_comm x, add_pow, mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ = _ := by
        rw [integral_finsetSum _ (fun j _ => (hmoment (n.val - j)).const_mul _)]
        refine sum_congr rfl fun j hj => ?_
        rw [integral_const_mul]
        have hj' : j ≤ n.val := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
        simp only [C, if_pos hj', μ, mul_assoc]
  have hmatrix :
      (fun k n : Fin N => ∫ x in I, f x * (x + v k) ^ n.val) = Matrix.vandermonde v * B := by
    ext k n
    rw [hentry, Matrix.mul_apply]
    change _ = ∑ j : Fin N, v k ^ j.val * C j.val n.val
    rw [Fin.sum_univ_eq_sum_range (fun j => v k ^ j * C j n.val)]
    apply sum_subset (range_mono n.isLt)
    intro j _ hj
    have hnj : ¬ j ≤ n.val := by
      simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
    simp [C, hnj]
  have ht : B.IsUpperTriangular := by
    intro i j h
    exact if_neg (not_le_of_gt h)
  have hdiag (i : Fin N) : B i i = ∫ x in I, f x := by
    simp [B, C, μ]
  change Matrix.det (fun k n : Fin N => ∫ x in I, f x * (x + v k) ^ n.val) = _
  rw [hmatrix, Matrix.det_mul, Matrix.det_of_isUpperTriangular ht, Matrix.det_vandermonde]
  simp only [hdiag, prod_const, card_univ, Fintype.card_fin]
  exact mul_comm _ _
