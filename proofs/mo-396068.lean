import OMAStatements.S_mo_396068

theorem OMA.solution : type_of% @OMA.S_mo_396068.main := by
  intro a X C hX hs hC j
  have h (i : ℕ) : |a i j * X i| ≤ |a i j| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (hX i) (abs_nonneg (a i j))
  have ht : Summable (fun i => |a i j * X i|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) h (hs j)
  calc
    |∑' i, a i j * X i| ≤ ∑' i, |a i j * X i| := by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (f := fun i => a i j * X i) (by simpa only [Real.norm_eq_abs] using ht))
    _ ≤ ∑' i, |a i j| := ht.tsum_le_tsum h (hs j)
    _ ≤ C := hC j
