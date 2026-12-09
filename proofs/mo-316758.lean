import OMAStatements.S_mo_316758

open OMA.S_mo_316758


theorem OMA.solution : type_of% @OMA.S_mo_316758.main := by
  intro n A B hAdeg hBdeg hA hB i
  constructor
  · rw [Polynomial.coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hA x.1) (hB x.2)
  · rw [Polynomial.coeff_mul]
    rw [Finset.sum_pos_iff_of_nonneg (fun x _ => mul_nonneg (hA x.1) (hB x.2))]
    constructor
    · rintro ⟨x, hx, hxpos⟩
      exact ⟨x.1, x.2, by simpa [Finset.mem_antidiagonal] using hx,
        pos_of_mul_pos_left hxpos (hB x.2), pos_of_mul_pos_right hxpos (hA x.1)⟩
    · rintro ⟨j, k, hjk, hj, hk⟩
      exact ⟨(j, k), by simpa [Finset.mem_antidiagonal] using hjk, mul_pos hj hk⟩
