import OMAStatements.S_mo_262264

theorem OMA.solution : type_of% @OMA.S_mo_262264.main := by
  intro q φ
  calc _ ≤ ∑ x ∈ (Finset.Icc 1 q).filter (fun x => Nat.Coprime x q),
        ‖Complex.exp ((φ x : ℂ) * Complex.I)‖ := norm_sum_le _ _
    _ = _ := by simp [Complex.norm_exp_ofReal_mul_I]
