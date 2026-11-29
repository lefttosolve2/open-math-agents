import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H3_R1

-- Proof of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H3.R1.H2
-- Credit: @0xa2d

/-!
Proves step `H2` of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H3.R1`
(unique repeated odd prime `53`, `padicValNat 2 n % 4 = 2`, `n.factorization 53 % 4096 = 2048`).
The Lucas-certified prime `25995071489` divides `1 + 53 ^ 2048 ∣ 1 + 53 ^ e`, forcing it into the
simple odd prime set `P`; yet `5 ∣ 25995071489 + 1` while `5 ∣ 2 ^ a + 1`, contradicting `facts`.
-/

namespace OMA.StepProof53H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one five_dvd_two_pow_add_one
  prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1 (prime_of_cert)

set_option maxRecDepth 25000 in
theorem prime_25995071489 : Nat.Prime 25995071489 := by
  apply prime_of_cert 25995071489 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 59, 263, 409]
    (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private theorem square_residue53 (p k : ℕ) :
    53 ^ (2 ^ k) % p = ((fun x : ℕ => (x * x) % p)^[k]) (53 % p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      53 ^ (2 ^ (k + 1)) % p = ((53 ^ (2 ^ k) % p) * (53 ^ (2 ^ k) % p)) % p := by
        rw [pow_succ (2 : ℕ) k, pow_mul, pow_two, Nat.mul_mod]
      _ = _ := by rw [ih, Function.iterate_succ_apply']

set_option maxRecDepth 25000 in
theorem dvd_one_add_53_pow_2048 : 25995071489 ∣ 1 + 53 ^ 2048 := by
  refine Nat.dvd_iff_mod_eq_zero.mpr ?_
  rw [Nat.add_mod, show (2048 : ℕ) = 2 ^ 11 by norm_num, square_residue53]
  decide +kernel

end OMA.StepProof53H2

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H3_R1.H2 := by
  refine ⟨0, fun n hn hS ha4 _ _ _ he2048 _ _ _ _ _ _ => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨h53n, hs⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have h53pf : 53 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h53n, hn0⟩
  obtain ⟨hP, E⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn h53pf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ)) = P at hP E
  obtain ⟨_, _, _, lock2, _, _, seed, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hP
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow
        (e := n.factorization 53) (by norm_num : Nat.Prime 53)) E
  have h5m : 5 ∣ 2 ^ padicValNat 2 n + 1 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one ha4
  have hd_e : 1 + 53 ^ 2048 ∣ 1 + 53 ^ n.factorization 53 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z := 53) (e0 := 2048)
      (by simpa using he2048)
  have hqP : 25995071489 ∈ P :=
    seed 25995071489 OMA.StepProof53H2.prime_25995071489 (by norm_num)
      (fun hm => absurd (Finset.mem_singleton.mp hm) (by norm_num))
      (OMA.StepProof53H2.dvd_one_add_53_pow_2048.trans hd_e)
  exact lock2 5 (by norm_num) (by norm_num)
    (fun hm => absurd (Finset.mem_singleton.mp hm) (by norm_num)) h5m 25995071489 hqP
    ⟨5199014298, by norm_num⟩
