import Mathlib
/-! # A228804: Denominators omitted by continued fractions on 1 and 2
https://oeis.org/A228804 -/
namespace OMA.S_oeis_a228804
def tailCF : List ℕ → ℚ
  | [] => 0
  | a :: s => 1 / ((a : ℚ) + tailCF s)
def words : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => [] :: ((words n).map (1 :: ·) ++ (words n).map (2 :: ·))
def omitted (n : ℕ) : Bool := !((words n).any fun s => (tailCF s).den == n)
theorem main : ∀ n : ℕ, 0 < n → (omitted n = true ↔ ¬ ∃ a : ℕ, ∃ s : List ℕ, (a = 1 ∨ a = 2) ∧ (∀ b ∈ s, b = 1 ∨ b = 2) ∧ ((a : ℚ) + tailCF s).den = n) := by sorry
end OMA.S_oeis_a228804
