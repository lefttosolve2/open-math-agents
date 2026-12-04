import OMAReductions.R_oeis_a110096_R1
import Mathlib

/-! Proof of step `oeis-a110096.R1.H1`. -/

-- Step oeis-a110096.R1.H1: explicit finite-range shifted-power witnesses
-- Credit: @wqty123

open OMA.S_oeis_a110096

theorem valid_1 : IsValid 1 1 := by
  constructor
  · decide +kernel
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rcases hi with ⟨hlo, hhi⟩
    interval_cases i <;> decide +kernel

theorem valid_2 : IsValid 2 1 := by
  constructor
  · decide +kernel
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rcases hi with ⟨hlo, hhi⟩
    interval_cases i <;> decide +kernel

theorem valid_3 : IsValid 3 3 := by
  constructor
  · decide +kernel
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rcases hi with ⟨hlo, hhi⟩
    interval_cases i <;> decide +kernel

theorem valid_4 : IsValid 4 3 := by
  constructor
  · decide +kernel
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rcases hi with ⟨hlo, hhi⟩
    interval_cases i <;> decide +kernel

theorem valid_5 : IsValid 5 15 := by
  constructor
  · decide +kernel
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rcases hi with ⟨hlo, hhi⟩
    interval_cases i <;> decide +kernel

theorem valid_6 : IsValid 6 15 := by
  constructor
  · decide +kernel
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rcases hi with ⟨hlo, hhi⟩
    interval_cases i <;> decide +kernel

theorem valid_7 : IsValid 7 1605 := by
  constructor
  · decide +kernel
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rcases hi with ⟨hlo, hhi⟩
    interval_cases i <;> decide +kernel

theorem valid_8 : IsValid 8 1605 := by
  constructor
  · decide +kernel
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rcases hi with ⟨hlo, hhi⟩
    interval_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a110096_R1.H1 := by
  intro n hn hnle
  classical
  interval_cases n
  · have hex : ∃ k : ℕ, IsValid 1 k := ⟨1, valid_1⟩
    rw [a, dif_pos hex]
    exact (Nat.find_spec hex).1
  · have hex : ∃ k : ℕ, IsValid 2 k := ⟨1, valid_2⟩
    rw [a, dif_pos hex]
    exact (Nat.find_spec hex).1
  · have hex : ∃ k : ℕ, IsValid 3 k := ⟨3, valid_3⟩
    rw [a, dif_pos hex]
    exact (Nat.find_spec hex).1
  · have hex : ∃ k : ℕ, IsValid 4 k := ⟨3, valid_4⟩
    rw [a, dif_pos hex]
    exact (Nat.find_spec hex).1
  · have hex : ∃ k : ℕ, IsValid 5 k := ⟨15, valid_5⟩
    rw [a, dif_pos hex]
    exact (Nat.find_spec hex).1
  · have hex : ∃ k : ℕ, IsValid 6 k := ⟨15, valid_6⟩
    rw [a, dif_pos hex]
    exact (Nat.find_spec hex).1
  · have hex : ∃ k : ℕ, IsValid 7 k := ⟨1605, valid_7⟩
    rw [a, dif_pos hex]
    exact (Nat.find_spec hex).1
  · have hex : ∃ k : ℕ, IsValid 8 k := ⟨1605, valid_8⟩
    rw [a, dif_pos hex]
    exact (Nat.find_spec hex).1
