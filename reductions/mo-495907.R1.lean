import OMAStatements.S_mo_495907

-- Reduction mo-495907.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_495907_R1

open OMA.S_mo_495907

def H1 : Prop := (∀ i j : ℕ, i ≠ 0 → j ≠ 0 → entry i j = if rad i ∣ j then (rad i : ℤ) else 0)

def H2 : Prop := (∀ n : ℕ, (signs n).charpoly = ∏ i : Fin n, (X - C (count n (i.val+1) : ℝ)))

def H3 : Prop := (∀ n : ℕ, (symmSigns n).charpoly = (signs n).charpoly)

def H4 : Prop := (∀ n : ℕ, (raw n).charpoly =
       ∏ i : Fin n, (X - C ((i.val+1 : ℕ) * count n (i.val+1) : ℝ))) ∧ IsGreatest (eigs (signs 48)) 6 ∧ ¬ (∀ n : ℕ, 2 ≤ n → IsGreatest (eigs (signs n)) (Nat.log 2 n : ℝ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_495907.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_495907_R1
