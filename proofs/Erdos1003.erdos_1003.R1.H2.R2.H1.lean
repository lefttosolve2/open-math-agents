import OMAReductions.R_Erdos1003_erdos_1003_R1_H2_R2
import Mathlib.Tactic
-- Step Erdos1003.erdos_1003.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1003.erdos_1003.R1.H2.R2
-- Credit: @ehsanmok
-- If every prime of m divides n then phi (n * m) = m * phi n. With phi R = u g, phi S = v g this gives
-- phi (R v) = v u g = phi (S u) = phi (R v + 1); the size bounds follow from u, v >= 1.

namespace OMA.AErdos1003H1

open Nat

theorem totient_mul_of_subset {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : m.primeFactors ⊆ n.primeFactors) : φ (n * m) = m * φ n := by
  have hpf : (n * m).primeFactors = n.primeFactors := by
    rw [Nat.primeFactors_mul hn.ne' hm.ne', Finset.union_eq_left.mpr h]
  have e1 := Nat.totient_mul_prod_primeFactors (n * m)
  have e2 := Nat.totient_mul_prod_primeFactors n
  rw [hpf] at e1
  have hP : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  apply Nat.eq_of_mul_eq_mul_right hP
  rw [e1, mul_assoc m (φ n), e2]
  ring

end OMA.AErdos1003H1

open Nat OMA.AErdos1003H1

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R1_H2_R2.H1 := by
  intro R S hR hS g u v hv hu heq
  have hR0 : 0 < R := Nat.pos_of_ne_zero hR.ne_zero
  have hS0 : 0 < S := Nat.pos_of_ne_zero hS.ne_zero
  have hpR : 0 < φ R := Nat.totient_pos.mpr hR0
  have hpS : 0 < φ S := Nat.totient_pos.mpr hS0
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hpR
  have huR : φ R = u * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have hvS : φ S = v * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  have hu0 : 0 < u := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at huR; omega
  have hv0 : 0 < v := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hvS; omega
  refine ⟨Nat.mul_pos hR0 hv0, ?_, ?_⟩
  · rw [heq]
    have : R * S * 1 ≤ R * S * (v * u) := Nat.mul_le_mul_left _ (Nat.mul_pos hv0 hu0)
    calc R * S = R * S * 1 := (mul_one _).symm
      _ ≤ R * S * (v * u) := this
      _ = R * v * (S * u) := by ring
  · rw [heq, totient_mul_of_subset hR0 hv0 hv, totient_mul_of_subset hS0 hu0 hu, huR, hvS]
    ring
