import OMAReductions.R_Erdos1059_erdos_1059_R1
import Mathlib

-- Step Erdos1059.erdos_1059.R1.H1: hypothesis H1 of reduction Erdos1059.erdos_1059.R1
-- Credit: @ehsanmok

open scoped Nat

theorem OMA.solution : OMA.R_Erdos1059_erdos_1059_R1.H1 := by
  intro h
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨p, hp, hpp, hk⟩ := h (M + 1)
  have hmem : p ∈ {p | p.Prime ∧ Erdos1059.AllFactorialSubtractionsComposite p} := by
    refine ⟨hpp, ?_⟩
    rintro d ⟨hd, k, rfl⟩
    have key : ∃ j : ℕ, 1 ≤ j ∧ j ! = k ! := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exact ⟨1, le_refl _, by simp [h0]⟩
      · exact ⟨k, h0, rfl⟩
    obtain ⟨j, hj1, hjk⟩ := key
    rw [← hjk] at hd ⊢
    obtain ⟨a, b, ha, hb, hab⟩ := hk j hj1 hd
    rw [← hab]
    refine ⟨?_, Nat.not_prime_mul (by omega) (by omega)⟩
    nlinarith
  have := hM hmem
  omega
