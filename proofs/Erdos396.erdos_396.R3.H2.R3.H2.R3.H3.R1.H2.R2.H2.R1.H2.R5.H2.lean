import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R5

/-
A square multiplier supplies the aligned endpoint. To seek one write
  y = 210^5 x,  n = y² − 1.
For d = 1, 4, 9 the two linear factors of y² − d allow an inexpensive
first sieve. Each candidate must pass Kummer's carry test for every
prime dividing any of the ten terms.

The proof adapts @e-zl's nine-factor certificate in the parent reduction,
uses the Lucas verifier of its parent, and follows the carry criterion in
@Smart-turtle's desk notes 2432357 and 2432358. All arithmetic is checked
in the kernel.
-/

open Finset

private lemma certify {n : ℕ} (F : List ℕ) (D : ℕ) (value : D = n.descFactorial 10)
    (positive : 0 < D) (div : D ∣ F.prod) (primes : ∀ q ∈ F, q.Prime)
    (tests : ∀ q ∈ F, ¬ q ^ (((Ico 1 (Nat.log q (2*n)+1)).filter
      fun j => q^j ≤ 2*(n%q^j)).card+1) ∣ D) : n.descFactorial 10 ∣ n.centralBinom := by
  rw [← value, ← Nat.factorization_le_iff_dvd positive.ne' (Nat.centralBinom_pos n).ne']
  intro p
  by_cases hd : p ∣ D
  · by_cases hp : p.Prime
    · obtain ⟨q, hq, pq⟩ := hp.prime.dvd_prod_iff.mp (hd.trans div)
      have eq := ((Nat.dvd_prime (primes q hq)).mp pq).resolve_left hp.ne_one
      subst q
      have no := tests p hq
      rw [Nat.centralBinom_eq_two_mul_choose, two_mul n,
        Nat.factorization_choose' hp (b := Nat.log p (n+n)+1) (Nat.lt_succ_self _)]
      simp only [two_mul] at no
      by_contra! larger
      exact no ((hp.pow_dvd_iff_le_factorization positive.ne').mpr larger)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p521 : Nat.Prime 521 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 521 3 [2, 2, 2, 5, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p571 : Nat.Prime 571 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 571 3 [2, 3, 5, 19] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p839 : Nat.Prime 839 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 839 11 [2, 419] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1093 : Nat.Prime 1093 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1093 5 [2, 2, 3, 7, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1451 : Nat.Prime 1451 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1451 2 [2, 5, 5, 29] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1979 : Nat.Prime 1979 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1979 2 [2, 23, 43] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p3313 : Nat.Prime 3313 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 3313 10 [2, 2, 2, 2, 3, 3, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p11369 : Nat.Prime 11369 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 11369 3 [2, 2, 2, 7, 7, 29] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p11789 : Nat.Prime 11789 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 11789 2 [2, 2, 7, 421] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p19759 : Nat.Prime 19759 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 19759 3 [2, 3, 37, 89] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p3637 : Nat.Prime 3637 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 3637 2 [2, 2, 3, 3, 101] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p58193 : Nat.Prime 58193 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 58193 3 [2, 2, 2, 2, 3637] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p3637

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p2213 : Nat.Prime 2213 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 2213 2 [2, 2, 7, 79] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p30983 : Nat.Prime 30983 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 30983 5 [2, 7, 2213] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p2213

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p61967 : Nat.Prime 61967 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 61967 5 [2, 30983] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · decide +kernel
  · exact p30983

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p4751 : Nat.Prime 4751 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 4751 19 [2, 5, 5, 5, 19] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p123527 : Nat.Prime 123527 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 123527 5 [2, 13, 4751] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p4751

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p155201 : Nat.Prime 155201 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 155201 3 [2, 2, 2, 2, 2, 2, 5, 5, 97] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p244351 : Nat.Prime 244351 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 244351 3 [2, 3, 3, 3, 5, 5, 181] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p4153 : Nat.Prime 4153 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 4153 5 [2, 2, 2, 3, 173] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p24919 : Nat.Prime 24919 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 24919 3 [2, 3, 4153] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p4153

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p847247 : Nat.Prime 847247 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 847247 5 [2, 17, 24919] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p24919

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p4211 : Nat.Prime 4211 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 4211 6 [2, 5, 421] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p867467 : Nat.Prime 867467 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 867467 2 [2, 103, 4211] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p4211

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p797 : Nat.Prime 797 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 797 2 [2, 2, 199] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p4783 : Nat.Prime 4783 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 4783 6 [2, 3, 797] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p797

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1167053 : Nat.Prime 1167053 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1167053 2 [2, 2, 61, 4783] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p4783

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p7717007 : Nat.Prime 7717007 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 7717007 5 [2, 11, 23, 101, 151] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p20571769 : Nat.Prime 20571769 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 20571769 23 [2, 2, 2, 3, 3, 7, 7, 7, 7, 7, 17] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1289 : Nat.Prime 1289 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1289 6 [2, 2, 2, 7, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p10313 : Nat.Prime 10313 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 10313 3 [2, 2, 2, 1289] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p1289

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p742537 : Nat.Prime 742537 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 742537 7 [2, 2, 2, 3, 3, 10313] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p10313

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p4455223 : Nat.Prime 4455223 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 4455223 5 [2, 3, 742537] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p742537

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p26731339 : Nat.Prime 26731339 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 26731339 3 [2, 3, 4455223] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p4455223

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p7237 : Nat.Prime 7237 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 7237 2 [2, 2, 3, 3, 3, 67] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p130267 : Nat.Prime 130267 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 130267 5 [2, 3, 3, 7237] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p7237

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p42988111 : Nat.Prime 42988111 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 42988111 17 [2, 3, 5, 11, 130267] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p130267

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1447 : Nat.Prime 1447 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1447 3 [2, 3, 241] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p55831049 : Nat.Prime 55831049 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 55831049 3 [2, 2, 2, 7, 13, 53, 1447] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p1447

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p2887 : Nat.Prime 2887 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 2887 5 [2, 3, 13, 37] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p47219773 : Nat.Prime 47219773 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 47219773 2 [2, 2, 3, 29, 47, 2887] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p2887

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p283318639 : Nat.Prime 283318639 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 283318639 7 [2, 3, 47219773] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p47219773

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1303 : Nat.Prime 1303 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1303 6 [2, 3, 7, 31] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p14385121 : Nat.Prime 14385121 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 14385121 19 [2, 2, 2, 2, 2, 3, 5, 23, 1303] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p1303

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p402783389 : Nat.Prime 402783389 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 402783389 2 [2, 2, 7, 14385121] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p14385121

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p719 : Nat.Prime 719 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 719 11 [2, 359] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p4583 : Nat.Prime 4583 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 4583 5 [2, 29, 79] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1021504871 : Nat.Prime 1021504871 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1021504871 14 [2, 5, 31, 719, 4583] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p719
  · exact p4583

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1697 : Nat.Prime 1697 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1697 3 [2, 2, 2, 2, 2, 53] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p695771 : Nat.Prime 695771 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 695771 2 [2, 5, 41, 1697] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p1697

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1541828537 : Nat.Prime 1541828537 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1541828537 3 [2, 2, 2, 277, 695771] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p695771

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1109 : Nat.Prime 1109 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1109 2 [2, 2, 277] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p5010463 : Nat.Prime 5010463 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 5010463 3 [2, 3, 3, 251, 1109] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p1109

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p10852662859 : Nat.Prime 10852662859 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 10852662859 2 [2, 3, 19, 19, 5010463] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p5010463

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p43410651437 : Nat.Prime 43410651437 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 43410651437 2 [2, 2, 10852662859] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p10852662859

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p4463 : Nat.Prime 4463 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 4463 5 [2, 23, 97] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p643 : Nat.Prime 643 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 643 11 [2, 3, 107] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p7717 : Nat.Prime 7717 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 7717 2 [2, 2, 3, 643] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p643

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1234721 : Nat.Prime 1234721 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1234721 3 [2, 2, 2, 2, 2, 5, 7717] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p7717

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p55105598231 : Nat.Prime 55105598231 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 55105598231 13 [2, 5, 4463, 1234721] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p4463
  · exact p1234721

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p3833 : Nat.Prime 3833 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 3833 3 [2, 2, 2, 479] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p27996233 : Nat.Prime 27996233 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 27996233 5 [2, 2, 2, 11, 83, 3833] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p3833

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p74917919509 : Nat.Prime 74917919509 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 74917919509 6 [2, 2, 3, 223, 27996233] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p27996233

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1741 : Nat.Prime 1741 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1741 2 [2, 2, 3, 5, 29] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p3207949 : Nat.Prime 3207949 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 3207949 2 [2, 2, 3, 23, 59, 197] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p167551176271 : Nat.Prime 167551176271 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 167551176271 13 [2, 3, 5, 1741, 3207949] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p1741
  · exact p3207949

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p5651 : Nat.Prime 5651 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 5651 2 [2, 5, 5, 113] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p11801 : Nat.Prime 11801 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 11801 3 [2, 2, 2, 5, 5, 59] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p141613 : Nat.Prime 141613 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 141613 2 [2, 2, 3, 11801] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p11801

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p336107126461 : Nat.Prime 336107126461 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 336107126461 18 [2, 2, 3, 5, 7, 5651, 141613] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p5651
  · exact p141613

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p7039 : Nat.Prime 7039 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 7039 3 [2, 3, 3, 17, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p787 : Nat.Prime 787 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 787 2 [2, 3, 131] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p173141 : Nat.Prime 173141 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 173141 2 [2, 2, 5, 11, 787] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p787

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p2437478999 : Nat.Prime 2437478999 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 2437478999 7 [2, 7039, 173141] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · exact p7039
  · exact p173141

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p4874957999 : Nat.Prime 4874957999 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 4874957999 7 [2, 2437478999] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · decide +kernel
  · exact p2437478999

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p3129723035359 : Nat.Prime 3129723035359 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 3129723035359 15 [2, 3, 107, 4874957999] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p4874957999

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1229 : Nat.Prime 1229 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1229 2 [2, 2, 307] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p4261 : Nat.Prime 4261 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 4261 2 [2, 2, 3, 5, 71] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p9638383 : Nat.Prime 9638383 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 9638383 5 [2, 3, 13, 29, 4261] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p4261

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p9594913892671 : Nat.Prime 9594913892671 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 9594913892671 7 [2, 3, 3, 3, 3, 5, 1229, 9638383] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p1229
  · exact p9638383

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p5081 : Nat.Prime 5081 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 5081 3 [2, 2, 2, 5, 127] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p10163 : Nat.Prime 10163 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 10163 2 [2, 5081] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · decide +kernel
  · exact p5081

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p54137233 : Nat.Prime 54137233 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 54137233 5 [2, 2, 2, 2, 3, 3, 19, 47, 421] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p27509834948951 : Nat.Prime 27509834948951 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 27509834948951 11 [2, 5, 5, 10163, 54137233] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p10163
  · exact p54137233

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p2393 : Nat.Prime 2393 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 2393 3 [2, 2, 2, 13, 23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p4787 : Nat.Prime 4787 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 4787 2 [2, 2393] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · decide +kernel
  · exact p2393

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p31978710989 : Nat.Prime 31978710989 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 31978710989 2 [2, 2, 7, 19, 29, 433, 4787] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p4787

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p139171350224129 : Nat.Prime 139171350224129 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 139171350224129 3 [2, 2, 2, 2, 2, 2, 2, 2, 17, 31978710989] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p31978710989

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p2657 : Nat.Prime 2657 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 2657 3 [2, 2, 2, 2, 2, 83] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p621739 : Nat.Prime 621739 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 621739 2 [2, 3, 3, 13, 2657] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p2657

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p857 : Nat.Prime 857 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 857 3 [2, 2, 2, 107] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p452497 : Nat.Prime 452497 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 452497 5 [2, 2, 2, 2, 3, 11, 857] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p857

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p2714983 : Nat.Prime 2714983 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 2714983 3 [2, 3, 452497] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p452497

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1090454986772303 : Nat.Prime 1090454986772303 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1090454986772303 5 [2, 17, 19, 621739, 2714983] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p621739
  · exact p2714983

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p733 : Nat.Prime 733 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 733 6 [2, 2, 3, 61] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1669 : Nat.Prime 1669 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1669 2 [2, 2, 3, 139] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p9491 : Nat.Prime 9491 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 9491 2 [2, 5, 13, 73] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p98972149 : Nat.Prime 98972149 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 98972149 2 [2, 2, 3, 11, 79, 9491] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p9491

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1452963008726077 : Nat.Prime 1452963008726077 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1452963008726077 2 [2, 2, 3, 733, 1669, 98972149] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p733
  · exact p1669
  · exact p98972149

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1193 : Nat.Prime 1193 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1193 3 [2, 2, 2, 149] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p10903 : Nat.Prime 10903 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 10903 3 [2, 3, 23, 79] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p260145581 : Nat.Prime 260145581 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 260145581 3 [2, 2, 5, 1193, 10903] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p1193
  · exact p10903

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p313137756140863 : Nat.Prime 313137756140863 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 313137756140863 6 [2, 3, 17, 11801, 260145581] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p11801
  · exact p260145581

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1878826536845179 : Nat.Prime 1878826536845179 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1878826536845179 2 [2, 3, 313137756140863] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p313137756140863

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1787 : Nat.Prime 1787 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1787 2 [2, 19, 47] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p3329 : Nat.Prime 3329 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 3329 3 [2, 2, 2, 2, 2, 2, 2, 2, 13] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p24972271 : Nat.Prime 24972271 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 24972271 3 [2, 3, 5, 19, 193, 227] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p366938549765908511 : Nat.Prime 366938549765908511 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 366938549765908511 23 [2, 5, 13, 19, 1787, 3329, 24972271] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p1787
  · exact p3329
  · exact p24972271

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p997 : Nat.Prime 997 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 997 7 [2, 2, 3, 83] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p9871 : Nat.Prime 9871 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 9871 3 [2, 3, 5, 7, 47] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p98711 : Nat.Prime 98711 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 98711 13 [2, 5, 9871] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p9871

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p197423 : Nat.Prime 197423 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 197423 5 [2, 98711] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · decide +kernel
  · exact p98711

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p12240227 : Nat.Prime 12240227 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 12240227 2 [2, 31, 197423] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p197423

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p5697874629409 : Nat.Prime 5697874629409 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 5697874629409 19 [2, 2, 2, 2, 2, 3, 13, 373, 12240227] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p12240227

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p2442735832373932391 : Nat.Prime 2442735832373932391 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 2442735832373932391 7 [2, 5, 43, 997, 5697874629409] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p997
  · exact p5697874629409

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p2557 : Nat.Prime 2557 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 2557 2 [2, 2, 3, 3, 71] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p138079 : Nat.Prime 138079 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 138079 3 [2, 3, 3, 3, 2557] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p2557

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p552317 : Nat.Prime 552317 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 552317 2 [2, 2, 138079] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p138079

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1546381117 : Nat.Prime 1546381117 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1546381117 2 [2, 2, 3, 3, 7, 131, 139, 337] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p2290676297945674699 : Nat.Prime 2290676297945674699 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 2290676297945674699 2 [2, 3, 3, 149, 552317, 1546381117] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p552317
  · exact p1546381117

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p9162705191782698797 : Nat.Prime 9162705191782698797 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 9162705191782698797 2 [2, 2, 2290676297945674699] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p2290676297945674699

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p5227 : Nat.Prime 5227 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 5227 2 [2, 3, 13, 67] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p1061 : Nat.Prime 1061 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 1061 2 [2, 2, 5, 53] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p6367 : Nat.Prime 6367 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 6367 3 [2, 3, 1061] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p1061

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p63671 : Nat.Prime 63671 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 63671 11 [2, 5, 6367] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · exact p6367

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p15281041 : Nat.Prime 15281041 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 15281041 41 [2, 2, 2, 2, 3, 5, 63671] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p63671

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p523 : Nat.Prime 523 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 523 2 [2, 3, 3, 29] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p647 : Nat.Prime 647 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 647 5 [2, 17, 19] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p114372779 : Nat.Prime 114372779 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 114372779 2 [2, 13, 13, 523, 647] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p523
  · exact p647

set_option maxRecDepth 30000 in
set_option maxHeartbeats 800000 in
private lemma p18270822998662444307 : Nat.Prime 18270822998662444307 := by
  apply OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1.prime_of_cert 18270822998662444307 2 [2, 5227, 15281041, 114372779] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · decide +kernel
  · exact p5227
  · exact p15281041
  · exact p114372779

private lemma chunk0 : ∀ q ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29] : List ℕ), q.Prime := by
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private lemma chunk1 : ∀ q ∈ ([37, 47, 59, 71, 191, 281, 521, 571, 839, 1093] : List ℕ), q.Prime := by
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact p521
  · exact p571
  · exact p839
  · exact p1093

private lemma chunk2 : ∀ q ∈ ([1451, 1979, 3313, 11369, 11789, 19759, 58193, 61967, 123527, 155201] : List ℕ), q.Prime := by
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p1451
  · exact p1979
  · exact p3313
  · exact p11369
  · exact p11789
  · exact p19759
  · exact p58193
  · exact p61967
  · exact p123527
  · exact p155201

private lemma chunk3 : ∀ q ∈ ([244351, 847247, 867467, 1167053, 7717007, 20571769, 26731339, 42988111, 55831049, 283318639] : List ℕ), q.Prime := by
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p244351
  · exact p847247
  · exact p867467
  · exact p1167053
  · exact p7717007
  · exact p20571769
  · exact p26731339
  · exact p42988111
  · exact p55831049
  · exact p283318639

private lemma chunk4 : ∀ q ∈ ([402783389, 1021504871, 1541828537, 43410651437, 55105598231, 74917919509, 167551176271, 336107126461, 3129723035359, 9594913892671] : List ℕ), q.Prime := by
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p402783389
  · exact p1021504871
  · exact p1541828537
  · exact p43410651437
  · exact p55105598231
  · exact p74917919509
  · exact p167551176271
  · exact p336107126461
  · exact p3129723035359
  · exact p9594913892671

private lemma chunk5 : ∀ q ∈ ([27509834948951, 139171350224129, 1090454986772303, 1452963008726077, 1878826536845179, 366938549765908511, 2442735832373932391, 9162705191782698797, 18270822998662444307] : List ℕ), q.Prime := by
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p27509834948951
  · exact p139171350224129
  · exact p1090454986772303
  · exact p1452963008726077
  · exact p1878826536845179
  · exact p366938549765908511
  · exact p2442735832373932391
  · exact p9162705191782698797
  · exact p18270822998662444307

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3200000 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R5.H2 := by
  refine ⟨330903786^2, by decide +kernel, ?_⟩
  change (18264021914592646278307483809959999999999 : ℕ).descFactorial 10 ∣ (18264021914592646278307483809959999999999 : ℕ).centralBinom
  apply certify [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 11, 13, 17, 19, 23, 29, 37, 47, 59, 71, 191, 281, 521, 571, 839, 1093, 1451, 1979, 3313, 11369, 11789, 19759, 58193, 61967, 123527, 155201, 244351, 847247, 867467, 1167053, 7717007, 20571769, 26731339, 42988111, 55831049, 283318639, 402783389, 1021504871, 1541828537, 43410651437, 55105598231, 74917919509, 167551176271, 336107126461, 3129723035359, 9594913892671, 27509834948951, 139171350224129, 1090454986772303, 1452963008726077, 1878826536845179, 366938549765908511, 2442735832373932391, 9162705191782698797, 18270822998662444307] ((18264021914592646278307483809959999999999 : ℕ).descFactorial 10) rfl (by decide +kernel) (by decide +kernel)
  · intro q hq
    have listed := (by decide +kernel : ∀ r ∈ ([2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 11, 13, 17, 19, 23, 29, 37, 47, 59, 71, 191, 281, 521, 571, 839, 1093, 1451, 1979, 3313, 11369, 11789, 19759, 58193, 61967, 123527, 155201, 244351, 847247, 867467, 1167053, 7717007, 20571769, 26731339, 42988111, 55831049, 283318639, 402783389, 1021504871, 1541828537, 43410651437, 55105598231, 74917919509, 167551176271, 336107126461, 3129723035359, 9594913892671, 27509834948951, 139171350224129, 1090454986772303, 1452963008726077, 1878826536845179, 366938549765908511, 2442735832373932391, 9162705191782698797, 18270822998662444307] : List ℕ),
      r ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29] : List ℕ) ∨
      r ∈ ([37, 47, 59, 71, 191, 281, 521, 571, 839, 1093] : List ℕ) ∨
      r ∈ ([1451, 1979, 3313, 11369, 11789, 19759, 58193, 61967, 123527, 155201] : List ℕ) ∨
      r ∈ ([244351, 847247, 867467, 1167053, 7717007, 20571769, 26731339, 42988111, 55831049, 283318639] : List ℕ) ∨
      r ∈ ([402783389, 1021504871, 1541828537, 43410651437, 55105598231, 74917919509, 167551176271, 336107126461, 3129723035359, 9594913892671] : List ℕ) ∨
      r ∈ ([27509834948951, 139171350224129, 1090454986772303, 1452963008726077, 1878826536845179, 366938549765908511, 2442735832373932391, 9162705191782698797, 18270822998662444307] : List ℕ)) q hq
    rcases listed with h | h | h | h | h | h
    · exact chunk0 q h
    · exact chunk1 q h
    · exact chunk2 q h
    · exact chunk3 q h
    · exact chunk4 q h
    · exact chunk5 q h
  · decide +kernel
