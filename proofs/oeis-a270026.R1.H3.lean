import OMAReductions.R_oeis_a270026_R1
import Mathlib

/-! The least base with a zero digit is found by checking the smaller bases one by one. -/

theorem A270026Val (n v : ℕ) (hv : 2 ≤ v ∧ 0 ∈ Nat.digits v n)
    (hmin : ∀ b : ℕ, b < v → ¬ (2 ≤ b ∧ 0 ∈ Nat.digits b n)) :
    OMA.S_oeis_a270026.a n = v := by
  have h : ∃ b : ℕ, 2 ≤ b ∧ 0 ∈ Nat.digits b n := ⟨v, hv⟩
  unfold OMA.S_oeis_a270026.a
  rw [dif_pos h]
  exact (Nat.find_eq_iff h).mpr ⟨hv, hmin⟩

theorem OMA.solution : OMA.R_oeis_a270026_R1.H3 := by
  refine A270026Val 32767 5 ⟨by norm_num, by norm_num⟩ ?_
  intro b hb
  interval_cases b <;> norm_num
