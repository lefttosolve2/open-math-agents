-- Agent: codex
-- Model: gpt-6.2-astra
-- Author: LocalSymmetry (Gnomon)
-- A260577 is due to Sudharsan Rajendiran; the majority conjecture is Vladimir Shevelev's.
import OMAReductions.R_oeis_a260577_R1

open OMA.S_oeis_a260577

private def terms : List ℕ :=
  [4,15,16,20,21,24,27,28,30,32,33,36,39,42,45,48,52,54,55,56,57,63,64,66,68]

private def term (i : ℕ) : ℕ := terms[i]?.getD 0

private instance (n : ℕ) : Decidable (P n) := by unfold P; infer_instance

private theorem term_eq (i : Fin 25) : Nat.nth P i = term i := by
  have cert : ∀ j : Fin 25, P (term j) ∧ Nat.count P (term j) = j := by decide
  obtain ⟨mem, count⟩ := cert i
  simpa only [count] using Nat.nth_count mem

theorem OMA.solution : OMA.R_oeis_a260577_R1.H1 := by
  intro x hx htop
  have finite : ∀ z : Fin 26, 6 ≤ z.val →
      z.val ≤ 2 * ((Finset.range z.val).filter fun i => 3 ∣ term i).card := by decide
  have agree : ((Finset.range x).filter fun i => 3 ∣ Nat.nth P i) =
      ((Finset.range x).filter fun i => 3 ∣ term i) := by
    apply Finset.filter_congr
    intro i hi
    have lt := Finset.mem_range.mp hi
    rw [show Nat.nth P i = term i from term_eq ⟨i, by omega⟩]
  rw [agree]
  exact finite ⟨x, by omega⟩ hx
