import OMAReductions.R_oeis_a131939_R1
import Mathlib.Tactic

-- Step oeis-a131939.R1.H1: hypothesis H1 of reduction oeis-a131939.R1
-- Credit: @ehsanmok
-- Witnesses: for each gap n the least 3-almost prime m starting that gap; the simproc
-- Nat.primeFactorsList_ofNat computes all factorizations.

theorem OMA.solution : OMA.R_oeis_a131939_R1.H1 := by
  unfold OMA.R_oeis_a131939_R1.H1 OMA.S_oeis_a131939.IsThreeAlmostPrime
  intro n h1 h2
  interval_cases n
  · refine ⟨27, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    omega
  · refine ⟨18, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
  · refine ⟨63, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
  · refine ⟨8, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
  · refine ⟨45, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
  · refine ⟨12, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
  · refine ⟨20, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
  · refine ⟨130, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
  · refine ⟨138, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
  · refine ⟨154, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
  · refine ⟨52, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
  · refine ⟨30, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
  · refine ⟨561, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
  · refine ⟨78, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
  · refine ⟨1194, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
  · refine ⟨1930, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
  · refine ⟨4277, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
  · refine ⟨292, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
  · refine ⟨5343, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
  · refine ⟨26353, by simp [Nat.primeFactorsList_ofNat], by simp [Nat.primeFactorsList_ofNat], fun j hj1 hj2 => ?_⟩
    interval_cases j <;> simp [Nat.primeFactorsList_ofNat]
