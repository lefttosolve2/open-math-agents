import OMAStatements.S_mo_427521

open Finset Matrix MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_427521.main := by
  intro f hf N
  dsimp only
  let moment : ℕ → ℝ := fun d => ∫ x in Icc (0 : ℝ) 1, f x * x ^ d
  let A : Matrix (Fin N) (Fin N) ℝ := fun k n =>
    ∫ x in Icc (0 : ℝ) 1, f x * (x + (k.val : ℝ)) ^ n.val
  let V := vandermonde (fun i : Fin N => (i.val : ℝ))
  let B : Matrix (Fin N) (Fin N) ℝ :=
    fun i j => (j.val.choose i.val : ℝ) * moment (j.val - i.val)
  have hm (d : ℕ) : IntegrableOn (fun x => f x * x ^ d) (Icc 0 1) :=
    hf.mul_continuousOn (continuous_id.pow d).continuousOn isCompact_Icc
  have hAB : A = V * B := by
    ext k j
    let p (i : ℕ) := (k.val : ℝ) ^ i * (j.val.choose i : ℝ)
    have hzero (i : ℕ) (hi : ¬ i < j.val + 1) : p i = 0 := by
      simp [p, Nat.choose_eq_zero_of_lt (show j.val < i by omega)]
    change (∫ x in Icc (0 : ℝ) 1, f x * (x + (k.val : ℝ)) ^ j.val) =
      (∑ i : Fin N, (k.val : ℝ) ^ i.val * ((j.val.choose i.val : ℝ) * moment (j.val - i.val)))
    simp_rw [← mul_assoc]
    change _ = ∑ i : Fin N, p i.val * moment (j.val - i.val)
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => p i * moment (j.val - i))]
    have hsub : range (j.val + 1) ⊆ range N := range_mono (Nat.succ_le_of_lt j.isLt)
    rw [← sum_subset hsub (fun i _ hi => by rw [hzero i (mem_range.not.mp hi), zero_mul])]
    calc
      _ = ∫ x in Icc (0 : ℝ) 1,
          ∑ i ∈ range (j.val + 1), p i * (f x * x ^ (j.val - i)) := by
        congr 1
        funext x
        rw [add_comm x, add_pow, mul_sum]
        exact sum_congr rfl fun i _ => by unfold p; ring
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => (hm (j.val - i)).const_mul (p i))]
        simp_rw [integral_const_mul, moment]
  have hB : B.IsUpperTriangular := by
    intro i j hij
    exact (show B i j = 0 by
      simp [B, Nat.choose_eq_zero_of_lt (show j.val < i.val from hij)])
  have hdiag (i : Fin N) : B i i = moment 0 := by simp [B]
  change A.det = _
  rw [hAB, det_mul, det_of_isUpperTriangular hB, det_vandermonde]
  simp [hdiag, moment, mul_comm]
