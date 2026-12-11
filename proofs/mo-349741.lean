import OMAStatements.S_mo_349741
open MvPolynomial
theorem OMA.solution : type_of% @OMA.S_mo_349741.main := by
  rintro n hn a b x y z S T hS hT ⟨f, hfb, hf⟩
  have e := hf b
  rw [hS, map_mul, hfb, hT] at e
  have := congrArg (eval (fun i : Fin n => if i.val = 2 then (1 : ZMod 2) else 0)) e
  simp [y, z, x] at this
