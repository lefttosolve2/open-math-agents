import OMAReductions.R_oeis_a317688_R1
import Mathlib

/-!
The digit lists that are permutations of `[1, 9, 9]` give `991`, `919`, `199`, all prime, and
`991` has the digit `9`, so it is not a repunit.
-/

theorem OMA.solution : OMA.R_oeis_a317688_R1.H1 := by
  change OMA.S_oeis_a317688.IsAbsolutePrime 991 ∧ ¬ OMA.S_oeis_a317688.IsRepunit 991
  have hd : Nat.digits 10 991 = [1, 9, 9] := by norm_num
  refine ⟨?_, ?_⟩
  · intro l hl
    change (Nat.ofDigits 10 l).Prime
    rw [hd] at hl
    have hlen : l.length = 3 := hl.length_eq
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 hlen
    have ha : a ∈ ([1, 9, 9] : List ℕ) := hl.subset (by simp)
    have hb : b ∈ ([1, 9, 9] : List ℕ) := hl.subset (by simp)
    have hc : c ∈ ([1, 9, 9] : List ℕ) := hl.subset (by simp)
    have hc1 := hl.count_eq 1
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      first
        | (norm_num [Nat.ofDigits]; done)
        | (exfalso; revert hc1; decide)
  · intro h
    change ∀ d ∈ Nat.digits 10 991, d = 1 at h
    have := h 9 (by rw [hd]; simp)
    omega
