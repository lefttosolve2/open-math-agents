import OMAStatements.S_mo_149436

theorem OMA.solution : type_of% @OMA.S_mo_149436.main := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_⟩
  · intro x
    have h1 : Real.exp (-x ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [sq_nonneg x]
    linarith
  · have hd1 : deriv (fun x : ℝ => 3 * Real.exp (-x ^ 2)) =
        fun x : ℝ => -6 * x * Real.exp (-x ^ 2) := by
      funext x
      have hsq : HasDerivAt (fun s : ℝ => -s ^ 2) (-(2 * x ^ 1)) x := (hasDerivAt_pow 2 x).neg
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s ^ 2))
          (Real.exp (-x ^ 2) * (-(2 * x ^ 1))) x := hsq.exp
      have h3 : HasDerivAt (fun s : ℝ => 3 * Real.exp (-s ^ 2))
          (3 * (Real.exp (-x ^ 2) * (-(2 * x ^ 1)))) x := hexp.const_mul (3 : ℝ)
      rw [h3.deriv]
      ring
    have hd2 : HasDerivAt (fun x : ℝ => -6 * x * Real.exp (-x ^ 2)) (-6) 0 := by
      have ha : HasDerivAt (fun x : ℝ => -6 * x) (-6) 0 := by
        have := (hasDerivAt_id (0 : ℝ)).const_mul (-6 : ℝ)
        simpa using this
      have hb : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) 0 0 := by
        have hsq : HasDerivAt (fun s : ℝ => -s ^ 2) (-(2 * (0 : ℝ) ^ 1)) 0 :=
          (hasDerivAt_pow 2 (0 : ℝ)).neg
        have he : HasDerivAt (fun s : ℝ => Real.exp (-s ^ 2))
            (Real.exp (-(0 : ℝ) ^ 2) * (-(2 * (0 : ℝ) ^ 1))) 0 := hsq.exp
        simpa using he
      have hm : HasDerivAt (fun x : ℝ => (-6 * x) * Real.exp (-x ^ 2))
          ((-6) * Real.exp (-(0 : ℝ) ^ 2) + (-6 * (0 : ℝ)) * 0) 0 := ha.mul hb
      simpa using hm
    rw [hd1, hd2.deriv]
    norm_num
