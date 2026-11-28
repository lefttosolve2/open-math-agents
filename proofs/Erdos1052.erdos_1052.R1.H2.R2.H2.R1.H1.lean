import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R2.H2.R1.H1

Write `m = n / 2 ^ a`. Since `m` is odd and not squarefree, some odd prime `r` satisfies
`r * r ∣ m ∣ n`, giving `r ∈ n.primeFactors`, `r ≠ 2`, and `2 ≤ n.factorization r`.

Credit: @DPS0340
-/

namespace ProofR1H2R2H2R1H1

theorem h1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1.H1 := by
  intro n hn hnsq
  have hn0 : n ≠ 0 := hn.2.ne'
  let a := padicValNat 2 n
  have h2pow : 2 ^ a ∣ n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact pow_padicValNat_dvd
  have hmul : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' h2pow
  have hmdvd : n / 2 ^ a ∣ n := ⟨2 ^ a, by rw [mul_comm, hmul]⟩
  have hnot2m : ¬ 2 ∣ n / 2 ^ a := by
    intro h2m
    have hpow1 : 2 ^ (a + 1) ∣ n := by
      rw [pow_succ, ← hmul]
      exact Nat.mul_dvd_mul_left (2 ^ a) h2m
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hle : a + 1 ≤ padicValNat 2 n := (padicValNat_dvd_iff_le hn0).mp hpow1
    omega
  by_contra hnone
  apply hnsq
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hnot2m ((dvd_mul_right 2 2).trans hpp)
  have hpn : p ∣ n := ((dvd_mul_right p p).trans hpp).trans hmdvd
  have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have hsqn : p ^ 2 ∣ n := by
    rw [sq]
    exact hpp.trans hmdvd
  have hge2 : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hsqn
  exact hnone ⟨p, hpmem, hp2, hge2⟩

end ProofR1H2R2H2R1H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1.H1 :=
  ProofR1H2R2H2R1H1.h1
