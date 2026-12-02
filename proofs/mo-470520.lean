import OMAStatements.S_mo_470520
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470520.main) := by
  intro h
  classical
  let f : Bool × Bool → ℝ := fun p => if p = ⊥ then 0 else 1
  have hmono : Monotone f := by
    intro p q hpq
    simp only [f]
    split_ifs with h1 h2 h2 <;> norm_num
    exact h1 (le_bot_iff.mp (by rw [h2] at hpq; exact hpq))
  obtain ⟨μ, hμ0, hμ1, hμ⟩ := h (Bool × Bool) f hmono
    (fun p => by simp only [f]; split_ifs <;> norm_num)
    (fun p => by simp only [f]; split_ifs <;> norm_num)
    (by simp [f])
  have a := hμ (true, false)
  have b := hμ (false, true)
  have c := hμ (false, false)
  have t1 : ¬ (true ≤ false) := by decide
  have bot : (⊥ : Bool × Bool) = (false, false) := rfl
  simp [f, t1, bot, Fintype.sum_prod_type, Finset.sum_filter] at a b c hμ1
  have := hμ0 (true, true)
  linarith
