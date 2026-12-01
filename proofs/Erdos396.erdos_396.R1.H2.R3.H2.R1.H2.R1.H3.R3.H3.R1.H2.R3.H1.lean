import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3_H3_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R3.H3.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R3.H3.R1.H2.R3
-- Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R3.H3.R1.H2.R3. Credit: @palvimaki.
-- H1 := ∀ m p : ℕ, p.Prime → p ∣ m → m ≠ 0 → padicValNat p m = padicValNat p (m / p) + 1
--
-- Idea. Write m = p * (m / p). The factorization of a product is the sum of the factorizations.
-- At the prime p, the factor p contributes 1.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3_H3_R1_H2_R3.H1 := by
  intro m p hp hdm hm
  have hm2 : m = p * (m / p) := (Nat.mul_div_cancel' hdm).symm
  have h1 : m / p ≠ 0 := fun h => hm (by rw [hm2, h, mul_zero])
  have h3 : (p * (m / p)).factorization p = 1 + (m / p).factorization p := by
    rw [Nat.factorization_mul hp.ne_zero h1]
    simp [Nat.Prime.factorization_self hp]
  have h4 : (m / p).factorization p = padicValNat p (m / p) := Nat.factorization_def _ hp
  have h5 : (p * (m / p)).factorization p = padicValNat p (p * (m / p)) := Nat.factorization_def _ hp
  rw [h4, h5, ← hm2] at h3
  omega
