import OMAStatements.S_mo_402483

theorem OMA.solution : type_of% @OMA.S_mo_402483.main := by
  intro f g x b hpos hf hg
  have hn : f x ≠ 0 := ne_of_gt hpos
  have hp : 0 < (f x)^3 := pow_pos hpos _
  constructor
  · have h := hf.inv hn
    convert h using 1 <;> (try simp only [neg_div]) <;> first | rfl | (ext t; rfl)
  · constructor
    · have h := hg.neg.div (hf.pow 2) (pow_ne_zero 2 hn)
      have heq : ((-b)*(f x)^2 - (-(g x))*(2*(f x)^1*(g x))) / ((f x)^2)^2 =
          (2*(g x)^2-f x*b)/(f x)^3 := by
        field_simp
        <;> ring
      change HasDerivAt (fun t => -(g t)/(f t)^2)
        (((-b)*(f x)^2 - (-(g x))*(2*(f x)^1*(g x))) / ((f x)^2)^2) x at h
      rw [heq] at h
      exact h
    · constructor
      · intro h
        exact div_nonneg (by linarith) hp.le
      · intro h
        have hm := mul_nonneg h hp.le
        have heq : ((2*(g x)^2-f x*b)/(f x)^3) * (f x)^3 = 2*(g x)^2-f x*b := by field_simp
        rw [heq] at hm
        linarith