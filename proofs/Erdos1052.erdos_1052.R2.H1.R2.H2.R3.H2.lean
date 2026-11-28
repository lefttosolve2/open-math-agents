import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R2.H1.R2.H2.R3.H2

1. For odd `q` and even `e = 2k`, `q ^ 2 ≡ 1 (mod 4)` implies `1 + q ^ e ≡ 2 (mod 4)`, so
   `v_2(1 + q ^ e) = 1`.
2. For `p ∈ S` with `p % 4 = 3`, `4 ∣ 1 + p`, so `2 ≤ v_2(1 + p)`.
3. Splitting the exact two-adic sum over `R`, `S ∩ {p % 4 = 3}`, and `S ∩ {p % 4 ≠ 3}` gives
   `(S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1`.

Credit: @DPS0340
-/

namespace ProofR2H1R2H2R3H2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3.H2 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro _ hsum2 hge1
  have heven : ∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1 := by
    intro q hq hEv
    obtain ⟨hqpf, hq2, _⟩ := Finset.mem_filter.mp hq
    have hqodd : Odd q := (Nat.prime_of_mem_primeFactors hqpf).odd_of_ne_two hq2
    obtain ⟨m, rfl⟩ := hqodd
    obtain ⟨k, hk⟩ := hEv
    have hsq : (2 * m + 1) ^ 2 % 4 = 1 := by
      have h : (2 * m + 1) ^ 2 = 4 * (m * m + m) + 1 := by ring
      omega
    have hpowmod : (2 * m + 1) ^ n.factorization (2 * m + 1) % 4 = 1 := by
      rw [hk, ← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]
      norm_num
    have h2dvd : 2 ∣ 1 + (2 * m + 1) ^ n.factorization (2 * m + 1) := by omega
    have hnot4 : ¬ (2 ^ 2 ∣ 1 + (2 * m + 1) ^ n.factorization (2 * m + 1)) := by omega
    have hlo : 1 ≤ (1 + (2 * m + 1) ^ n.factorization (2 * m + 1)).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2dvd
    have hhi : ¬ 2 ≤ (1 + (2 * m + 1) ^ n.factorization (2 * m + 1)).factorization 2 := fun hle =>
      hnot4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hle)
    omega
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
  refine ⟨heven, hmod3, ?_⟩
  omega

end ProofR2H1R2H2R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3.H2 :=
  ProofR2H1R2H2R3H2.h2
