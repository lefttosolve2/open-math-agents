import OMAStatements.S_mo_68365

open Polynomial

/-- Due to precedence, `2 ≤ m → 2 ≤ n → P ↔ Q` parses as `(2 ≤ m → 2 ≤ n → P) ↔ Q`.
For `m = n = 1` the left side is vacuous, but `Criterion` fails for the matrix `[[-1]]`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68365.main) := by
  intro h
  have h1 := (h.1 1 1 (fun _ _ => C (-1 : ℝ))).1 (by intro h2; omega)
  have h2 := h1.1 0 0 0
  simp at h2
  linarith
