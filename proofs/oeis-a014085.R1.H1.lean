import OMAReductions.R_oeis_a014085_R1

open Nat

theorem OMA.solution : OMA.R_oeis_a014085_R1.H1 := by
  intro n h0 h1
  obtain ⟨p, hp, e⟩ := (by decide +kernel : ∀ n ≤ 1000, 0 < n → ∃ p ∈ List.range' (n ^ 2 + 2) n, p.Coprime n !) n h1 h0
  simp at hp
  refine ⟨p, ?_, by omega, by linarith⟩
  by_contra c
  nlinarith [(coprime_factorial_iff (by omega)).1 e, minFac_sq_le_self (by omega) c]
