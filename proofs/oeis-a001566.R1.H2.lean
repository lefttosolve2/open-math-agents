import OMAReductions.R_oeis_a001566_R1

/-!
A001566: the exact H2 step and the complete divisibility parity law.
Original conjecture: Gerald McGarvey (2004), OEIS A001566.
Statement and reduction: upstream open-math-agents, Apache-2.0.
Independent proof: science-prince (WZMStudio), 2026-12-01.
-/

open OMA.S_oeis_a001566

private theorem term_lower (n : ℕ) : 3 ≤ term n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hs : 9 ≤ term n ^ 2 := Nat.pow_le_pow_left ih 2
    change 3 ≤ term n ^ 2 - 2
    omega

private theorem advance {n r : ℕ} (hr : term n % 440 = r) :
    (term (n + 1) + 2) % 440 = r ^ 2 % 440 := by
  have hs : 9 ≤ term n ^ 2 := Nat.pow_le_pow_left (term_lower n) 2
  have hrec : term (n + 1) + 2 = term n ^ 2 :=
    Nat.sub_add_cancel (by omega)
  rw [hrec, Nat.pow_mod, hr]

theorem term_residues (k : ℕ) :
    term (2 * k + 1) % 440 = 7 ∧ term (2 * k + 2) % 440 = 47 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 := advance ih.2
    change (term (2 * k + 2 + 1) + 2) % 440 = 9 at h1
    rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega] at h1
    have hm1 : term (2 * k + 3) % 440 = 7 := by omega
    have h2 := advance hm1
    change (term (2 * k + 3 + 1) + 2) % 440 = 49 at h2
    rw [show 2 * k + 3 + 1 = 2 * k + 4 by omega] at h2
    have hm2 : term (2 * k + 4) % 440 = 47 := by omega
    have e1 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    have e2 : 2 * (k + 1) + 2 = 2 * k + 4 := by omega
    rw [e1, e2]
    exact ⟨hm1, hm2⟩

theorem OMA.solution : OMA.R_oeis_a001566_R1.H2 := fun k => by
  have := (term_residues k).1
  unfold a
  omega
