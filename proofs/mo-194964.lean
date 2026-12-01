import OMAStatements.S_mo_194964
open OMA.S_mo_194964
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194964.main) := by
  intro h
  let f : ℝ → State → State := fun t u _ => -1 + (u 0 + t)^2
  let x : ℝ → State := fun t _ => -t
  have hc : Continuous (fun tx : ℝ × State => f tx.1 tx.2) := by
    dsimp [f]
    fun_prop
  have hn : Nonlinear f := by
    refine ⟨0, (fun _ => 1), (fun _ => 1), ?_⟩
    intro he
    have he0 := congrFun he 0
    norm_num [f] at he0
  have hx : Continuous x := by
    dsimp [x]
    fun_prop
  have hd : ∀ t : ℝ, 0 ≤ t → Caputo 1 x t = f t (x t) := by
    intro t ht
    ext i
    simp [Caputo, x, f]
  have hi : ∀ i, 0 ≤ x 0 i := by simp [x]
  have hh := h 1 (by norm_num) (by norm_num) f hc hn x hx hd hi 1 (by norm_num) 0
  norm_num [x] at hh
