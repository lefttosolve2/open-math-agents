import OMAStatements.S_mo_194964
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194964.main) := by
  intro h
  let f : ℝ → OMA.S_mo_194964.State → OMA.S_mo_194964.State :=
    fun _ u => fun _ => -1 + (u 0 - u 1) ^ 2
  let x : ℝ → OMA.S_mo_194964.State := fun s => fun _ => -s
  have hf : Continuous (fun tx : ℝ × OMA.S_mo_194964.State => f tx.1 tx.2) := by
    simp only [f]
    fun_prop
  have hnl : OMA.S_mo_194964.Nonlinear f := by
    refine ⟨0, Pi.single 1 1, Pi.single 1 1, ?_⟩
    intro heq
    have := congrFun heq 0
    simp [f] at this
    norm_num at this
  have hx : Continuous x := by
    simp only [x]
    fun_prop
  have hsol : ∀ t : ℝ, 0 ≤ t → OMA.S_mo_194964.Caputo 1 x t = f t (x t) := by
    intro t _
    funext i
    simp [OMA.S_mo_194964.Caputo, x, f]
  have h0 : ∀ i, 0 ≤ x 0 i := by
    intro i
    simp [x]
  have := h 1 one_pos le_rfl f hf hnl x hx hsol h0 1 zero_le_one 0
  simp [x] at this
  norm_num at this
