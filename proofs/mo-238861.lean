import OMAStatements.S_mo_238861

/-! The diagonal quotient for the kernel question of Panagiotis Betzios.
The canonical calculation was stated by Genbox. -/
theorem OMA.solution : type_of% @OMA.S_mo_238861.main := by
  intro f g a hf hg
  constructor
  · intro x y
    rw [show f y * g x - f x * g y = -(f x * g y - f y * g x) by ring,
      show y - x = -(x - y) by ring, neg_div_neg_eq]
  · have h := (hf.hasDerivAt.mul_const (g a)).sub (hg.hasDerivAt.const_mul (f a))
    change HasDerivAt (fun x => f x * g a - f a * g x) _ a at h
    have hs : slope (fun x => f x * g a - f a * g x) a =
        (fun x => (f x * g a - f a * g x) / (x - a)) := by
      funext x
      simp [slope_def_field]
    rw [← hs]
    exact h.tendsto_slope
