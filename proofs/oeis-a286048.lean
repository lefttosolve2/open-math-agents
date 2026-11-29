import OMAStatements.S_oeis_a286048
import Mathlib

-- Problem: A286048: Positions of 1 in A286046; complement of A286047.
-- Upstream: formal-conjectures statements/oeis-a286048.lean:0 (declaration OMA.S_oeis_a286048.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! The Thue-Morse word is a concatenation of the pairs t(2j) t(2j+1) = 01 or 10. A 011 never
starts at an odd position 2j+1 (it would need t(2j+2) = t(2j+3) = 1). By induction the scan
reaches every even output index 2k at an even position 2j of t. From there either 011 starts at 2j
(output 1, then the letter t(2j+3) = 1 - t(2j+2) = 0 is copied, and the scan goes on at 2j+4), or
the pair t(2j) t(2j+1) is copied (and the scan goes on at 2j+2). In both cases the output pair
w(2k) w(2k+1) contains exactly one 1, so the n-th 1 is at index 2n-2 or 2n-1. The structure of
the argument follows the merged proof proofs/oeis-a286050.lean on main (rule 110 -> 1); the lemma
`tm_pair` is reused from it. -/

open OMA.S_oeis_a286048

namespace ThueMorseOnes

private theorem tm_pair (j : ℕ) : tm (2*j) + tm (2*j+1) = 1 := by
  have h : Nat.digits 2 (2*j+1) = 1 :: Nat.digits 2 j := by
    simpa [Nat.add_comm] using Nat.digits_add 2 (by decide) 1 j (by decide) (Or.inl (by decide))
  by_cases hz : j = 0
  · subst j
    decide
  · unfold tm
    rw [h, Nat.digits_base_mul (by decide) (Nat.pos_of_ne_zero hz)]
    simp only [List.count_cons, beq_self_eq_true, show (0 == (1 : ℕ)) = false by decide,
      Bool.false_eq_true, ↓reduceIte, add_zero]
    omega

private theorem no_fire_odd (i : ℕ) :
    ¬ (tm (2*i+1) = 0 ∧ tm (2*i+1+1) = 1 ∧ tm (2*i+1+2) = 1) := by
  have hp := tm_pair (i+1)
  have e2 : 2*(i+1)+1 = 2*i+1+2 := by omega
  have e1 : 2*(i+1) = 2*i+1+1 := by omega
  rw [e2, e1] at hp
  omega

private theorem step_even (k j : ℕ) (h : pos (2*k) = 2*j) :
    (tm (2*j) = 0 ∧ tm (2*j+1) = 1 ∧ tm (2*j+2) = 1 ∧ pos (2*k+1) = 2*(j+1)+1 ∧
        pos (2*k+2) = 2*(j+2) ∧ w (2*k) = 1 ∧ w (2*k+1) = 0) ∨
      (pos (2*k+1) = 2*j+1 ∧ pos (2*k+2) = 2*(j+1) ∧ w (2*k) = tm (2*j) ∧
        w (2*k+1) = tm (2*j+1)) := by
  by_cases hf : tm (2*j) = 0 ∧ tm (2*j+1) = 1 ∧ tm (2*j+2) = 1
  · left
    have e1 : pos (2*k+1) = 2*(j+1)+1 := by
      rw [pos, h, if_pos hf]; omega
    have hnf := no_fire_odd (j+1)
    have e2 : pos (2*k+2) = 2*(j+2) := by
      rw [show 2*k+2 = (2*k+1)+1 by omega, pos, e1, if_neg hnf]; omega
    refine ⟨hf.1, hf.2.1, hf.2.2, e1, e2, ?_, ?_⟩
    · rw [w, h, if_pos hf]
    · rw [w, e1, if_neg hnf]
      have hq := tm_pair (j+1)
      have e3 : 2*(j+1)+1 = 2*j+2+1 := by omega
      have e4 : 2*(j+1) = 2*j+2 := by omega
      rw [e3, e4] at hq
      rw [e3]
      omega
  · right
    have e1 : pos (2*k+1) = 2*j+1 := by
      rw [pos, h, if_neg hf]
    have hnf := no_fire_odd j
    have e2 : pos (2*k+2) = 2*(j+1) := by
      rw [show 2*k+2 = (2*k+1)+1 by omega, pos, e1, if_neg hnf]; omega
    refine ⟨e1, e2, ?_, ?_⟩
    · rw [w, h, if_neg hf]
    · rw [w, e1, if_neg hnf]

private theorem at_pair (k : ℕ) : ∃ j, pos (2*k) = 2*j := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih
    rcases step_even k j hj with h | h
    · exact ⟨j+2, by rw [show 2*(k+1) = 2*k+2 by omega]; exact h.2.2.2.2.1⟩
    · exact ⟨j+1, by rw [show 2*(k+1) = 2*k+2 by omega]; exact h.2.1⟩

private theorem w_pair (k : ℕ) : w (2*k) + w (2*k+1) = 1 := by
  obtain ⟨j, hj⟩ := at_pair k
  rcases step_even k j hj with h | h
  · rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2]
  · rw [h.2.2.1, h.2.2.2]
    exact tm_pair j

private theorem count_pairs (k : ℕ) : Nat.count (fun i => w i = 1) (2*k) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega, Nat.count_succ, Nat.count_succ, ih]
    have hp := w_pair k
    split_ifs <;> omega

private theorem nth_one (k : ℕ) :
    Nat.nth (fun i => w i = 1) k = 2*k ∨ Nat.nth (fun i => w i = 1) k = 2*k+1 := by
  have hc := count_pairs k
  by_cases hz : w (2*k) = 1
  · left
    simpa only [hc] using Nat.nth_count (p := fun i => w i = 1) hz
  · have hp := w_pair k
    have h₁ : w (2*k+1) = 1 := by omega
    have hc' : Nat.count (fun i => w i = 1) (2*k+1) = k := by
      rw [Nat.count_succ, hc, if_neg hz, add_zero]
    right
    simpa only [hc'] using Nat.nth_count (p := fun i => w i = 1) h₁

theorem result (n : ℕ) (hn : 1 ≤ n) :
    2 * (n : ℤ) - a n = 0 ∨ 2 * (n : ℤ) - a n = 1 := by
  unfold a
  rcases nth_one (n-1) with h | h <;> omega

end ThueMorseOnes

theorem OMA.solution : type_of% @OMA.S_oeis_a286048.main := ThueMorseOnes.result
