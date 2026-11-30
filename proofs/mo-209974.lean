import OMAStatements.S_mo_209974

open OMA.S_mo_209974

theorem OMA.solution : type_of% @OMA.S_mo_209974.main := by
  refine ⟨?_, fun z hz => hasSum_geometric_of_norm_lt_one hz, ?_, ?_⟩
  · intro s
    have hn : ‖(2/3 : ℂ)‖ < 1 := by norm_num [norm_div, Complex.norm_ofNat]
    have h := hasSum_geometric_of_norm_lt_one hn
    have hv : (1-(2/3 : ℂ))⁻¹ = 3 := by norm_num
    simpa only [hv, pow_zero, mul_one] using h
  · intro z hz
    exact (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.mpr (Ne.symm hz))
  · have he (k : ℕ) : row k (1/2 : ℂ) = 1 := by
      have hb : (∑ j ∈ Finset.range (k+1), (k.choose j : ℂ) * (1/2 : ℂ)^j) =
          ((1/2 : ℂ) + 1)^k := by
        simpa only [one_pow, mul_one, one_mul, mul_comm] using (add_pow (1/2 : ℂ) 1 k).symm
      rw [row, hb, ← mul_pow]
      norm_num
    simpa only [he, summable_const_iff] using (one_ne_zero : (1 : ℂ) ≠ 0)
