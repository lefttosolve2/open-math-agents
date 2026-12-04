import OMAStatements.S_mo_368321

theorem OMA.solution : type_of% @OMA.S_mo_368321.main := by
  intro f g T x t b hf hg hvalue hT
  constructor
  · simpa only [hvalue] using hT.exp
  · have hcoeff : (Real.exp (f x) * g x) * g x + Real.exp (f x) * b =
        Real.exp (f x) * (b + (g x)^2) := by ring
    rw [← hcoeff]
    exact (hf x).exp.mul hg
