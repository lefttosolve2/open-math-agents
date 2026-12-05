import OMAStatements.S_mo_392342
import Mathlib

/-!
Counterexample: n = 1, T = {0}, φ the constant function 1, F = id. The left side averages
(1/2) * |±1| = 1/2 over the signs, the right side is |0| = 0, and 1/2 ≤ 0 fails.
-/

theorem OMA.solution : type_of% @OMA.S_mo_392342.main := by
  intro h
  have hab : ∀ b : Bool, |(if b then (1 : ℝ) else -1)| = 1 := by
    intro b
    cases b <;> simp
  have := h 1 {0} Bornology.isBounded_singleton (Set.singleton_nonempty _) (fun _ _ => 1)
    (fun _ => (LipschitzWith.const 1).weaken zero_le_one) id (fun _ hx => hx) monotoneOn_id (convexOn_id (convex_Ici 0))
  simp [hab] at this
  norm_num at this
