import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R2_H1_R1
import Mathlib
open OMA.R_Erdos1052_erdos_1052_R1 (mem_udiv self_mem_udiv proper_eq_erase factorization_of_mem_udiv ppart_ne_zero factorization_ppart primeFactors_ppart ppart_mem_udiv eq_ppart_of_mem_udiv)

-- Reused from the merged proof file proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R3.H1.lean of this repository (Apache 2.0): its lemmas up to prod_eq_two_mul, adapted to this step.

namespace OMA.SWMaster
open Finset

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hn : n ≠ 0 := hpos.ne'
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [proper_eq_erase] at hs
    have hadd := Finset.sum_erase_add (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors)
      (fun d => d) (self_mem_udiv hn)
    omega
  rw [← hsum, Finset.prod_one_add]
  symm
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

end OMA.SWMaster

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R2_H1_R1.H1 := fun _ h => OMA.SWMaster.prod_eq_two_mul h
