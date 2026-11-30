import OMAReductions.R_oeis_a073659_R1
import Mathlib

/-!
The greedy sequence exists: the partial sums stay odd, so for any finite set of used values a
large prime p gives an unused positive even m = p - S with S + m prime, and the least such m can
be chosen at every step.
-/

namespace A073659Greedy

open OMA.S_oeis_a073659
open Classical

/-- Eligibility in terms of the used set and the current sum. -/
def elig (U : Finset ℕ) (S m : ℕ) : Prop := 0 < m ∧ Even m ∧ m ∉ U ∧ (S + m).Prime

theorem exists_elig (U : Finset ℕ) (S : ℕ) (hS : Odd S) : ∃ m, elig U S m := by
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (S + U.sup id + 3)
  refine ⟨p - S, by omega, ?_, ?_, ?_⟩
  · have hodd : Odd p := hpp.odd_of_ne_two (by omega)
    exact Nat.Odd.sub_odd hodd hS
  · intro hmem
    have h := Finset.le_sup (f := id) hmem
    simp only [id] at h
    omega
  · rw [Nat.add_sub_cancel' (by omega)]
    exact hpp

/-- The least eligible value. -/
noncomputable def pick (U : Finset ℕ) (S : ℕ) : ℕ :=
  if h : ∃ m, elig U S m then Nat.find h else 0

theorem pick_spec (U : Finset ℕ) (S : ℕ) (hS : Odd S) :
    elig U S (pick U S) ∧ ∀ m, elig U S m → pick U S ≤ m := by
  have h := exists_elig U S hS
  unfold pick
  rw [dif_pos h]
  exact ⟨Nat.find_spec h, fun m hm => Nat.find_min' h hm⟩

/-- State after k + 1 terms: used set, partial sum, last term. -/
noncomputable def st : ℕ → Finset ℕ × ℕ × ℕ
  | 0 => ({1}, 1, 1)
  | k + 1 => (insert (pick (st k).1 (st k).2.1) (st k).1,
      (st k).2.1 + pick (st k).1 (st k).2.1, pick (st k).1 (st k).2.1)

/-- The greedy sequence. -/
noncomputable def a (n : ℕ) : ℕ := (st (n - 1)).2.2

theorem a_succ (k : ℕ) : a (k + 2) = pick (st k).1 (st k).2.1 := rfl

theorem used_succ (b : ℕ → ℕ) (n : ℕ) : used b (n + 1) = insert (b (n + 1)) (used b n) := by
  unfold used
  rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) from by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega, Finset.image_insert]

theorem sum_succ (b : ℕ → ℕ) (n : ℕ) : partialSum b (n + 1) = partialSum b n + b (n + 1) := by
  unfold partialSum
  exact Finset.sum_Icc_succ_top (by omega) _

theorem inv (k : ℕ) :
    (st k).1 = used a (k + 1) ∧ (st k).2.1 = partialSum a (k + 1) ∧ Odd (st k).2.1 := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · show ({1} : Finset ℕ) = used a 1
      simp [used, a, st]
    · show 1 = partialSum a 1
      simp [partialSum, a, st]
    · show Odd 1
      exact odd_one
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hp := (pick_spec (st k).1 (st k).2.1 h3).1
    refine ⟨?_, ?_, ?_⟩
    · rw [used_succ, a_succ, ← h1]
      rfl
    · rw [sum_succ, a_succ, ← h2]
      rfl
    · show Odd ((st k).2.1 + pick (st k).1 (st k).2.1)
      exact h3.add_even hp.2.1

theorem greedy : IsGreedy a := by
  refine ⟨rfl, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h1, h2, h3⟩ := inv k
  have hp := pick_spec (st k).1 (st k).2.1 h3
  rw [a_succ]
  rw [h1, h2] at hp ⊢
  exact hp

end A073659Greedy

theorem OMA.solution : OMA.R_oeis_a073659_R1.H1 := ⟨A073659Greedy.a, A073659Greedy.greedy⟩
