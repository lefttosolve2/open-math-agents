import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R2.H2.R2.H3

1. Splitting the exact 2-adic valuation sum over `R`, `S ∩ {p % 4 = 3}`, and `S ∩ {p % 4 ≠ 3}`
   gives `(S.filter (· % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1`.
2. Non-squarefreeness of `n / 2 ^ a` supplies a prime `r ∈ R`, giving `1 ≤ R.card`.

Credit: @DPS0340
-/

namespace ProofR1H2R2H2R2H3

theorem h3 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2.H3 := by
  intro n hn hnsq
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro hsum2 hge1
  have hmod3 : ∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2 := by
    intro p _ hp3
    have h4 : 2 ^ 2 ∣ 1 + p := by omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4
  have hodd_part : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisjRS : Disjoint R S := by
    refine Finset.disjoint_left.mpr fun p hpR hpS => ?_
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hS_eq : ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ S, (1 + p).factorization 2 :=
    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hR_lb : R.card ≤ ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2 := by
    calc R.card = ∑ _q ∈ R, 1 := by simp
      _ ≤ ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2 :=
        Finset.sum_le_sum fun q hq => hge1 q (hodd_part.symm ▸ Finset.mem_union_left S hq)
  have hS3_lb : 2 * (S.filter (fun p => p % 4 = 3)).card ≤
      ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 + p).factorization 2 := by
    calc 2 * (S.filter (fun p => p % 4 = 3)).card = ∑ _p ∈ S.filter (fun p => p % 4 = 3), 2 := by
          simp [mul_comm]
      _ ≤ ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 + p).factorization 2 :=
        Finset.sum_le_sum fun p hp => hmod3 p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  have hS1_lb : (S.filter (fun p => ¬ p % 4 = 3)).card ≤
      ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 + p).factorization 2 := by
    calc (S.filter (fun p => ¬ p % 4 = 3)).card = ∑ _p ∈ S.filter (fun p => ¬ p % 4 = 3), 1 := by simp
      _ ≤ ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 + p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
        have h1 := hge1 p (hodd_part.symm ▸ Finset.mem_union_right R hpS)
        rwa [(Finset.mem_filter.mp hpS).2.2, pow_one] at h1
  have hSsplit_sum : ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 + p).factorization 2 +
      ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 + p).factorization 2 =
      ∑ p ∈ S, (1 + p).factorization 2 :=
    Finset.sum_filter_add_sum_filter_not S (fun p => p % 4 = 3) _
  have hSsplit_card : (S.filter (fun p => p % 4 = 3)).card +
      (S.filter (fun p => ¬ p % 4 = 3)).card = S.card := by
    simpa using Finset.sum_filter_add_sum_filter_not S (fun p => p % 4 = 3) (fun _ => (1 : ℕ))
  have hsum_union : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2) + ∑ p ∈ S, (1 + p).factorization 2 := by
    rw [hodd_part, Finset.sum_union hdisjRS, hS_eq]
  have hwt : (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 := by omega
  have hR1 : 1 ≤ R.card := by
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
    by_contra h0
    have hRemp : R = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hnsq
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hnot2m ((dvd_mul_right 2 2).trans hpp)
    have hpn : p ∣ n := ((dvd_mul_right p p).trans hpp).trans hmdvd
    have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
    have hsqn : p ^ 2 ∣ n := by rw [sq]; exact hpp.trans hmdvd
    have hge2 : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn0).mp hsqn
    have hpR : p ∈ R := Finset.mem_filter.mpr ⟨hpmem, hp2, by omega⟩
    rw [hRemp] at hpR
    exact Finset.notMem_empty p hpR
  exact ⟨hwt, hR1⟩

end ProofR1H2R2H2R2H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2.H3 :=
  ProofR1H2R2H2R2H3.h3
