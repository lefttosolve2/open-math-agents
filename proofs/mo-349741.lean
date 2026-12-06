import OMAStatements.S_mo_349741
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_349741.main := by
  intro n hn a b x y z S T hS hT ⟨f, hfb, hf⟩
  have h := hf b
  rw [hS, map_mul, hfb, hT] at h
  have := congrArg (MvPolynomial.eval (fun i : Fin n => if i.val = 2 then (1 : ZMod 2) else 0)) h
  simp [x, y, z] at this
