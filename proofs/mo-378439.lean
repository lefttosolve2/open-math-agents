import OMAStatements.S_mo_378439

open OMA.S_mo_378439

theorem OMA.solution : type_of% @OMA.S_mo_378439.main := by
  intro x y
  have h1 : (fun t : ℝ => u t y) = fun _ => y := rfl
  have h2 : (fun s : ℝ => deriv (fun t : ℝ => u t y) s) = fun _ => (0 : ℝ) := by
    funext s; exact deriv_const s y
  have h3 : (fun s : ℝ => deriv (fun t : ℝ => u x t) s) = fun _ => (1 : ℝ) := by
    funext s; exact (hasDerivAt_id s).deriv
  rw [h2, h3, deriv_const, deriv_const]
  exact ⟨by norm_num, rfl, rfl⟩
