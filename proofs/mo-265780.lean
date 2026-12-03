import OMAStatements.S_mo_265780
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_265780.main := by
  intro n hn
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    rw [Nat.mem_divisorsAntidiagonal] at hp
    rw [Nat.mem_divisors]
    exact ⟨⟨p.2, hp.1.symm⟩, hp.2⟩
  · intro p1 hp1 p2 hp2 heq
    rw [Nat.mem_divisorsAntidiagonal] at hp1 hp2
    have hp1_pos : 0 < p1.1 := by
      rcases Nat.eq_zero_or_pos p1.1 with h0 | hpos
      · exfalso; rw [h0, zero_mul] at hp1; exact hp1.2 hp1.1.symm
      · exact hpos
    have h2 : p1.2 = p2.2 := by
      have hmul : p1.1 * p1.2 = p1.1 * p2.2 := by rw [hp1.1, ← heq, hp2.1]
      exact Nat.eq_of_mul_eq_mul_left hp1_pos hmul
    exact Prod.ext heq h2
  · intro d hd
    rw [Nat.mem_divisors] at hd
    rcases hd.1 with ⟨k, hk⟩
    refine ⟨(d, k), ?_, rfl⟩
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨hk.symm, hd.2⟩
