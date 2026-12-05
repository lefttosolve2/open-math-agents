import OMAStatements.S_mo_250647

open intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_250647.main := by
  have inner (x : ℝ) : (∫ y in (0 : ℝ)..1, (x-y)^2) = x^2 - x + 1/3 := by
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ => (y-x)^3/3) ((x-y)^2) y := by
      intro y hy
      convert (((hasDerivAt_id y).sub_const x).pow 3).div_const 3 using 1 <;> (try simp only [id_eq]) <;> first | rfl | (ext z; ring) | ring
    have hi : IntervalIntegrable (fun y : ℝ => (x-y)^2) MeasureTheory.volume 0 1 := by
      apply Continuous.intervalIntegrable <;> fun_prop
    have h := integral_eq_sub_of_hasDerivAt hd hi
    convert h using 1 <;> norm_num <;> ring
  simp_rw [inner]
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => x^3/3 - x^2/2 + x/3) (x^2-x+1/3) x := by
    intro x hx
    convert ((((hasDerivAt_id x).pow 3).div_const 3).sub (((hasDerivAt_id x).pow 2).div_const 2)).add ((hasDerivAt_id x).div_const 3) using 1 <;> (try simp only [id_eq]) <;> first | rfl | (ext z; ring) | ring
  have hi : IntervalIntegrable (fun x : ℝ => x^2-x+1/3) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable <;> fun_prop
  have h := integral_eq_sub_of_hasDerivAt hd hi
  norm_num at h ⊢