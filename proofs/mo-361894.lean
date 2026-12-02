import OMAStatements.S_mo_361894
import Mathlib

namespace OMA.S_mo_361894.Sol

/-- Integer weights, zero outside the chosen finite set. -/
def cz (a : ℕ) : ℤ := (([(1, 1), (2, -2), (3, -2), (4, 1), (6, 3), (8, -2), (9, 1), (12, -2), (16, 2), (18, -2), (24, 3), (27, -1), (32, -2), (36, 2), (48, -3), (54, 1), (64, 1), (72, -2), (96, 3), (108, -1), (128, -1), (144, 2), (192, -2), (216, 1), (256, 1), (288, -2), (384, 1), (432, -1), (576, 1), (768, -1), (864, 1)] : List (ℕ × ℤ)).lookup a).getD 0

def S : Finset ℕ := {1, 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, 27, 32, 36, 48, 54, 64, 72, 96, 108, 128, 144, 192, 216, 256, 288, 384, 432, 576, 768, 864}

def Q : ℚ := ∑ a ∈ S, ∑ b ∈ S, ((cz a : ℚ) * (cz b : ℚ)) * (1 / (rad (a * b * (a + b) / Nat.gcd a b ^ 3) : ℚ))

theorem Q_neg : Q < 0 := by
  unfold Q S cz
  decide +kernel

theorem cast_eq : ∑ a ∈ S, ∑ b ∈ S, (fun a => (cz a : ℝ)) a * (fun a => (cz a : ℝ)) b * k a b = (Q : ℝ) := by
  unfold Q
  push_cast
  rfl

end OMA.S_mo_361894.Sol

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361894.main) := by
  intro h
  have h1 := h OMA.S_mo_361894.Sol.S (fun a => (OMA.S_mo_361894.Sol.cz a : ℝ)) (by
    unfold OMA.S_mo_361894.Sol.S
    decide +kernel)
  rw [OMA.S_mo_361894.Sol.cast_eq] at h1
  have h2 : ((OMA.S_mo_361894.Sol.Q : ℚ) : ℝ) < 0 := by
    exact_mod_cast OMA.S_mo_361894.Sol.Q_neg
  linarith
