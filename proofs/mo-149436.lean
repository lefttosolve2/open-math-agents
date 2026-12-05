import OMAStatements.S_mo_149436

namespace OMA.P_mo_149436

theorem solution : type_of% @OMA.S_mo_149436.main := by
  let f : ℝ → ℝ := fun x => 3 * Real.exp (-x ^ 2)
  refine ⟨by simp [f], fun x => ?_, ?_⟩
  · have hle : Real.exp (-x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    dsimp only [f]
    linarith
  · have hf1 : ∀ x : ℝ, HasDerivAt f (-6 * x * Real.exp (-x ^ 2)) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => -y ^ 2) (-(2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).fun_neg
      have h2 : HasDerivAt (fun y : ℝ => 3 * Real.exp (-y ^ 2))
          (3 * (Real.exp (-x ^ 2) * -(2 * x))) x := (h1.exp).const_mul (3 : ℝ)
      have h3 : 3 * (Real.exp (-x ^ 2) * -(2 * x)) = -6 * x * Real.exp (-x ^ 2) := by ring
      rwa [h3] at h2
    have hdf : deriv f = fun x => -6 * x * Real.exp (-x ^ 2) :=
      funext fun x => (hf1 x).deriv
    have hf2 : HasDerivAt (deriv f) (-6) 0 := by
      rw [hdf]
      have h1 : HasDerivAt (fun y : ℝ => -6 * y) (-6) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-6 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2)) 0 0 := by
        have hq : HasDerivAt (fun y : ℝ => -y ^ 2) (-(2 * (0 : ℝ))) 0 := by
          simpa using (hasDerivAt_pow 2 (0 : ℝ)).fun_neg
        simpa using hq.exp
      simpa using h1.fun_mul h2
    rw [hf2.deriv, (hf1 0).deriv]
    norm_num [f]

end OMA.P_mo_149436

theorem OMA.solution : type_of% @OMA.S_mo_149436.main :=
  OMA.P_mo_149436.solution
