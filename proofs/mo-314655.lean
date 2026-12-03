import OMAStatements.S_mo_314655

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_314655.main := by
  intro α s Φ Ψ U _ h n x
  let P (k : ℕ) := ∏ j ∈ range k, Ψ (x-(j : ℝ)*α) / (s-Φ (x-(j : ℝ)*α))
  let A (k : ℕ) := 1/(s-Φ (x-(k : ℝ)*α))
  change U x = (∑ k ∈ range n, P k * A k) + P n * U (x-(n : ℝ)*α)
  induction n with
  | zero => simp [P]
  | succ n ih =>
    rw [sum_range_succ, ih]
    have e : P (n+1) = P n * (Ψ (x-(n : ℝ)*α)/(s-Φ (x-(n : ℝ)*α))) := prod_range_succ _ _
    have en : x - ((n+1 : ℕ) : ℝ)*α = (x-(n : ℝ)*α)-α := by push_cast; ring
    rw [e,en,h (x-(n : ℝ)*α)]
    unfold A
    ring
