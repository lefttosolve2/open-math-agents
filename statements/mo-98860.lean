import Mathlib

theorem main : (∀ n : ℕ, ((Finset.range (n+1) ×ˢ Finset.range (n+1)).filter (fun p : ℕ × ℕ => p.1 + p.2 ≤ n)).card = (n+1)*(n+2)/2) ∧ ((Finset.range 8 ×ˢ Finset.range 8).filter (fun p : ℕ × ℕ => p.1 + p.2 ≤ 7)).card = 36 := by sorry