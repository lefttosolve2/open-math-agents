import OMAReductions.R_oeis_a237284_R1_H2_R1
import Mathlib

def OMA.P237284.S : Finset ℕ := {3, 5, 11, 17, 31, 41, 59, 67, 83, 109, 127, 157, 179, 191, 211, 241, 283}

open OMA.S_oeis_a237284 OMA.P237284 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a237284_R1_H2_R1.H1 := by
  intro n h1 h2 h
  have hS : ∀ p ∈ S, p.Prime ∧ (Nat.primeCounting p).Prime := by decide +kernel
  rcases (by decide +kernel : ∀ n < 279, 21 ≤ n → n ∈ ({3, 6, 13, 16, 19, 28, 34, 40, 61, 166, 278} : Finset ℕ) ∨
    1 < (S.filter fun p => p < 2 * n ∧ (2 * n - p).Prime).card) n (by omega) h1 with h' | h'
  · exact h'
  have := Finset.card_le_card (s := S.filter fun p => p < 2 * n ∧ (2 * n - p).Prime) (t := (Finset.range (2 * n)).filter
      (fun p => p.Prime ∧ (2 * n - p).Prime ∧ (Nat.primeCounting p).Prime)) fun p hp => by
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_range.2 hp.2.1, (hS p hp.1).1, hp.2.2, (hS p hp.1).2⟩
  unfold a at h
  omega
