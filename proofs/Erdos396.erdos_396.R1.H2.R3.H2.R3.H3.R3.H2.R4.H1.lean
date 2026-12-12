import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R4
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H2.R4.H1`

For odd `k ≥ 5` and `B ≥ k + 1`, let `M = (k + 1)! ^ 2 * ∏_{q ≤ B, prime} q`.
For every prime `p` with `k < p ≤ B`, since `k` is odd we have `p ≠ k + 1` and thus `k + 1 < p`.
Since `p ∣ M ∣ n + 1`, we have `n % p = p - 1`, so `p ∣ n - i` (`i ≤ k`) is actually impossible
because `n + 1 = (n - i) + (i + 1)` would force `p ∣ i + 1` despite `0 < i + 1 ≤ k + 1 < p`!
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R4.H1 := by
  intro k B hk hodd hkB
  let P := (range (B + 1)).filter Nat.Prime
  let M := (Nat.factorial (k + 1)) ^ 2 * ∏ q ∈ P, q
  have hP_pos : 0 < ∏ q ∈ P, q := Finset.prod_pos fun q hq => (mem_filter.mp hq).2.pos
  have hfac_ge : k + 1 ≤ Nat.factorial (k + 1) := Nat.self_le_factorial (k + 1)
  have hfac_gt1 : 1 < Nat.factorial (k + 1) := by omega
  have hM_gt : k + 1 < M := by
    have hsq : k + 1 < (Nat.factorial (k + 1)) ^ 2 := by nlinarith
    have hmul : (Nat.factorial (k + 1)) ^ 2 ≤ M := Nat.le_mul_of_pos_right _ hP_pos
    omega
  refine ⟨hM_gt, dvd_mul_right _ _, ?_, ?_⟩
  · intro p hp hpdvd
    rcases hp.dvd_mul.mp hpdvd with hfac_sq | hprim
    · have hfac : p ∣ Nat.factorial (k + 1) := hp.dvd_of_dvd_pow hfac_sq
      have hp_le : p ≤ k + 1 := hp.dvd_factorial.mp hfac
      omega
    · obtain ⟨q, hqP, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hprim
      have hq := mem_filter.mp hqP
      have hpeq := (Nat.prime_dvd_prime_iff_eq hp hq.2).mp hpq
      subst hpeq
      exact Nat.lt_succ_iff.mp (mem_range.mp hq.1)
  · intro t
    let n := M * (t + 1) - 1
    have hM_le : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hkn : k < n := by dsimp [n]; omega
    refine ⟨hkn, fun p hp hkp hpB i hik hpdvd => ?_⟩
    exfalso
    have hne_k1 : p ≠ k + 1 := by
      intro heq
      obtain ⟨m, hm⟩ := hodd
      have h2dvd : 2 ∣ p := ⟨m + 1, by omega⟩
      have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2dvd
      omega
    have hk1_lt_p : k + 1 < p := by omega
    have hp_mem : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
    have hp_dvd_M : p ∣ M := (Finset.dvd_prod_of_mem id hp_mem).trans (dvd_mul_left _ _)
    have hn1 : n + 1 = M * (t + 1) := by dsimp [n]; omega
    have hp_dvd_n1 : p ∣ n + 1 := by
      rw [hn1]
      exact hp_dvd_M.trans (dvd_mul_right M (t + 1))
    have hsplit : (n - i) + (i + 1) = n + 1 := by omega
    have hp_dvd_i1 : p ∣ i + 1 :=
      (Nat.dvd_add_right hpdvd).mp (hsplit.symm ▸ hp_dvd_n1)
    have hle := Nat.le_of_dvd (Nat.succ_pos i) hp_dvd_i1
    omega

