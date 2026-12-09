import Mathlib

namespace OMA.S_mo_413145

noncomputable def average (δ : ℝ) : ℕ → (Finset ℕ → ℝ) → ℝ
  | 0, f => f ∅
  | n+1, f => (1-δ) * average δ n f + δ * average δ n (fun s => f (insert n s))

noncomputable def signedSum (n : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ t ∈ Finset.range (n+1), (-1 : ℝ) ^ (s.filter (· < t)).card

noncomputable def tailEvent (n : ℕ) (ε : ℝ) (s : Finset ℕ) : ℝ :=
  if |signedSum n s| ≤ (1-ε) * (n+1) then 1 else 0

noncomputable def oneFlipPositions (n : ℕ) (ε : ℝ) : ℕ :=
  ((Finset.range n).filter fun j : ℕ =>
    |2*((j:ℝ)+1) - (n+1)| ≤ (1-ε)* (n+1)).card

theorem main : ∀ (n : ℕ) (δ ε : ℝ), 0 ≤ δ → δ ≤ 1 → 0 < ε → ε ≤ 1 →
    |average δ n (tailEvent n ε) - δ * oneFlipPositions n ε| ≤ (n:ℝ)^2 * δ^2 ∧
    |average δ n (tailEvent n ε) - δ * (n+1) * (1-ε)| ≤ (n:ℝ)^2 * δ^2 + 2*δ := by sorry

end OMA.S_mo_413145
