import OMAReductions.R_Erdos1003_erdos_1003_R1
import Mathlib

-- Step Erdos1003.erdos_1003.R1.H1: hypothesis H1 of reduction Erdos1003.erdos_1003.R1
-- Credit: @shenxicao
-- With P, Q the products of the prime factors of n and n + 1, phi n * P = n * prod (p - 1) and
-- phi (n + 1) * Q = (n + 1) * prod (q - 1); the hypothesis then says phi n * P * Q = phi (n + 1) * Q * P,
-- and cancelling P * Q > 0 gives phi n = phi (n + 1) for arbitrarily large n.

open scoped Nat

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R1.H1 := by
  intro h
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, hn, -, hid⟩ := h (a + 1)
  refine ⟨n, ?_, by omega⟩
  show φ n = φ (n + 1)
  have e1 := Nat.totient_mul_prod_primeFactors n
  have e2 := Nat.totient_mul_prod_primeFactors (n + 1)
  have hP : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos (fun p hp => Nat.pos_of_mem_primeFactors hp)
  have hQ : 0 < ∏ q ∈ (n + 1).primeFactors, q :=
    Finset.prod_pos (fun q hq => Nat.pos_of_mem_primeFactors hq)
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hP hQ)
  calc φ n * ((∏ p ∈ n.primeFactors, p) * ∏ q ∈ (n + 1).primeFactors, q)
      = (φ n * ∏ p ∈ n.primeFactors, p) * ∏ q ∈ (n + 1).primeFactors, q := by ring
    _ = n * (∏ p ∈ n.primeFactors, (p - 1)) * ∏ q ∈ (n + 1).primeFactors, q := by rw [e1]
    _ = (n + 1) * (∏ q ∈ (n + 1).primeFactors, (q - 1)) * ∏ p ∈ n.primeFactors, p := hid
    _ = (φ (n + 1) * ∏ q ∈ (n + 1).primeFactors, q) * ∏ p ∈ n.primeFactors, p := by rw [e2]
    _ = φ (n + 1) * ((∏ p ∈ n.primeFactors, p) * ∏ q ∈ (n + 1).primeFactors, q) := by ring
