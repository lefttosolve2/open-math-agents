import OMAReductions.R_oeis_a212294_R1
import Mathlib

/-!
# A212294, step R1.H1: every integer from 10 through 65 is a sum of distinct twin primes

All summands come from the twin primes `3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 43, 59, 61`.
Each integer in the range gets an explicit set of at most four of them.
-/

open OMA.S_oeis_a212294 in
theorem OMA.solution : OMA.R_oeis_a212294_R1.H1 := by
  have htp : ∀ p ∈ ({3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 43, 59, 61} : Finset ℕ),
      isTwinPrime p := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [isTwinPrime]
  have key : ∀ (s : Finset ℕ) (m : ℕ),
      s ⊆ ({3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 43, 59, 61} : Finset ℕ) →
      ∑ p ∈ s, p = m → isSum m :=
    fun s m hs hm => ⟨s, fun p hp => htp p (hs hp), hm⟩
  intro n h1 h2
  interval_cases n
  · exact key {3, 7} 10 (by decide) (by decide)
  · exact key {11} 11 (by decide) (by decide)
  · exact key {5, 7} 12 (by decide) (by decide)
  · exact key {13} 13 (by decide) (by decide)
  · exact key {3, 11} 14 (by decide) (by decide)
  · exact key {3, 5, 7} 15 (by decide) (by decide)
  · exact key {3, 13} 16 (by decide) (by decide)
  · exact key {17} 17 (by decide) (by decide)
  · exact key {5, 13} 18 (by decide) (by decide)
  · exact key {19} 19 (by decide) (by decide)
  · exact key {3, 17} 20 (by decide) (by decide)
  · exact key {3, 5, 13} 21 (by decide) (by decide)
  · exact key {3, 19} 22 (by decide) (by decide)
  · exact key {3, 7, 13} 23 (by decide) (by decide)
  · exact key {5, 19} 24 (by decide) (by decide)
  · exact key {3, 5, 17} 25 (by decide) (by decide)
  · exact key {7, 19} 26 (by decide) (by decide)
  · exact key {3, 5, 19} 27 (by decide) (by decide)
  · exact key {11, 17} 28 (by decide) (by decide)
  · exact key {29} 29 (by decide) (by decide)
  · exact key {11, 19} 30 (by decide) (by decide)
  · exact key {31} 31 (by decide) (by decide)
  · exact key {3, 29} 32 (by decide) (by decide)
  · exact key {3, 11, 19} 33 (by decide) (by decide)
  · exact key {3, 31} 34 (by decide) (by decide)
  · exact key {3, 13, 19} 35 (by decide) (by decide)
  · exact key {5, 31} 36 (by decide) (by decide)
  · exact key {3, 5, 29} 37 (by decide) (by decide)
  · exact key {7, 31} 38 (by decide) (by decide)
  · exact key {3, 5, 31} 39 (by decide) (by decide)
  · exact key {11, 29} 40 (by decide) (by decide)
  · exact key {41} 41 (by decide) (by decide)
  · exact key {11, 31} 42 (by decide) (by decide)
  · exact key {43} 43 (by decide) (by decide)
  · exact key {3, 41} 44 (by decide) (by decide)
  · exact key {3, 11, 31} 45 (by decide) (by decide)
  · exact key {3, 43} 46 (by decide) (by decide)
  · exact key {3, 13, 31} 47 (by decide) (by decide)
  · exact key {5, 43} 48 (by decide) (by decide)
  · exact key {3, 5, 41} 49 (by decide) (by decide)
  · exact key {7, 43} 50 (by decide) (by decide)
  · exact key {3, 5, 43} 51 (by decide) (by decide)
  · exact key {11, 41} 52 (by decide) (by decide)
  · exact key {3, 7, 43} 53 (by decide) (by decide)
  · exact key {11, 43} 54 (by decide) (by decide)
  · exact key {3, 11, 41} 55 (by decide) (by decide)
  · exact key {13, 43} 56 (by decide) (by decide)
  · exact key {3, 11, 43} 57 (by decide) (by decide)
  · exact key {17, 41} 58 (by decide) (by decide)
  · exact key {59} 59 (by decide) (by decide)
  · exact key {17, 43} 60 (by decide) (by decide)
  · exact key {61} 61 (by decide) (by decide)
  · exact key {3, 59} 62 (by decide) (by decide)
  · exact key {3, 17, 43} 63 (by decide) (by decide)
  · exact key {3, 61} 64 (by decide) (by decide)
  · exact key {3, 19, 43} 65 (by decide) (by decide)
