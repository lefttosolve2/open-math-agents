import OMAReductions.R_Erdos386_erdos_386_variants_two_R1_H2_R1
import Mathlib

/-! Primes in a value interval are the image of an index interval of the prime enumeration. -/

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1.H2 := by
  intro a b
  have hinf := Nat.infinite_setOfPred_prime
  refine ⟨Nat.count Nat.Prime a, Nat.count Nat.Prime (b + 1), ?_⟩
  ext r
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨har, hrb⟩, hr⟩
    refine ⟨Nat.count Nat.Prime r, ⟨Nat.count_monotone _ har, ?_⟩, Nat.nth_count hr⟩
    rw [Nat.lt_nth_iff_count_lt hinf, Nat.nth_count hr]
    omega
  · rintro ⟨i, ⟨hai, hib⟩, rfl⟩
    exact ⟨⟨(Nat.count_le_iff_le_nth hinf).mp hai,
      Nat.lt_succ_iff.mp ((Nat.lt_nth_iff_count_lt hinf).mp hib)⟩, Nat.nth_mem_of_infinite hinf i⟩
