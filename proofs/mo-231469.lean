import OMAStatements.S_mo_231469

open OMA.S_mo_231469 intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_231469.main := by
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : ∀ x : ℝ, (h x)^2 = 1/2 := by
    intro x
    unfold h
    split <;> simp [div_pow, hs] <;> norm_num
  have hf : (fun x : ℝ => (h x)^2) = (fun _ => (1/2 : ℝ)) := funext hp
  rw [hf]
  norm_num