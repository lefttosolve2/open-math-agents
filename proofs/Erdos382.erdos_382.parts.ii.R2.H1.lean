import OMAReductions.R_Erdos382_erdos_382_parts_ii_R2
import Mathlib

-- Step Erdos382.erdos_382.parts.ii.R2.H1: intervals [u, v] whose members have all prime factors
-- at most a prime p, with p^2 dividing a member or p dividing two members, are intervals in which
-- the largest prime of the product is repeated.

/-!
In both cases p^2 divides the product P of the interval (in the second, m1 * m2 divides P). The
largest prime factor of P divides some member, so it is at most p; it is at least p because p
divides P. Hence it equals p, and its square divides P.
-/

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R2.H1 := by
  intro h k
  obtain ⟨u, v, p, hu, huv, hv, hk, hp, hsm, hcase⟩ := h k
  refine ⟨u, v, ?_, hk⟩
  unfold Erdos382.LargestPrimeRepeated
  refine ⟨hu, huv, hv, ?_⟩
  have hP0 : ∏ m ∈ Finset.Icc u v, m ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun m hm => by have := (Finset.mem_Icc.1 hm).1; omega
  have hsq : p ^ 2 ∣ ∏ m ∈ Finset.Icc u v, m := by
    rcases hcase with ⟨m, hm, hpm⟩ | ⟨m₁, h1, m₂, h2, hne, hp1, hp2⟩
    · exact hpm.trans (Finset.dvd_prod_of_mem _ hm)
    · rw [← Finset.mul_prod_erase _ _ h1, sq]
      exact mul_dvd_mul hp1 (hp2.trans (Finset.dvd_prod_of_mem _
        (Finset.mem_erase.2 ⟨hne.symm, h2⟩)))
  have hpP : p ∣ ∏ m ∈ Finset.Icc u v, m := (dvd_pow_self p two_ne_zero).trans hsq
  have hP1 : 1 < ∏ m ∈ Finset.Icc u v, m :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) hpP)
  have hq := Nat.prime_maxPrimeFac_of_one_lt _ hP1
  obtain ⟨m, hm, hqm⟩ := hq.prime.exists_mem_finset_dvd
    (Nat.maxPrimeFac_dvd (n := ∏ m ∈ Finset.Icc u v, m))
  have hle : Nat.maxPrimeFac (∏ m ∈ Finset.Icc u v, m) ≤ p := hsm m hm _ hq hqm
  have hge : p ≤ Nat.maxPrimeFac (∏ m ∈ Finset.Icc u v, m) := Nat.le_maxPrimeFac hP0 hp hpP
  rw [le_antisymm hle hge]
  exact hsq
