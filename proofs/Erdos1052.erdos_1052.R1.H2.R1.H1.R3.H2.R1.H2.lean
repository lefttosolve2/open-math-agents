import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H2.R1
-- Credit: @HomelessNoodles

/-
* The balance equation (product of 1 + p ^ e over the prime powers exactly dividing n equals 2 n)
  has the odd factor 2 ^ a + 1 at p = 2, so 2 ^ a + 1 divides n = 2 ^ a * (n / 2 ^ a); it is coprime
  to 2 ^ a, so it divides n / 2 ^ a.
* For q in S, q ^ e divides the right side of the split balance, hence its left side, which is
  (1 + q ^ e) times the displayed product. Since q ^ e and 1 + q ^ e are coprime, q ^ e divides the
  displayed product.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R1.H2 := by
  intro n hn ha S hS
  dsimp only
  intro hbal
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have ha0 : padicValNat 2 n ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have h2n : 2 ∣ n := (dvd_pow_self 2 ha0).trans pow_padicValNat_dvd
    have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
    have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    have hcomp : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
      rw [← hprod, ← hfac]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
    have hodd : Odd (2 ^ padicValNat 2 n + 1) :=
      Even.add_one ((Nat.even_pow' ha0).mpr even_two)
    have hcop2 : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 := Nat.coprime_two_right.mpr hodd
    have hdn : 2 ^ padicValNat 2 n + 1 ∣ n := by
      rw [add_comm] at hcop2
      rw [add_comm]
      exact hcop2.dvd_of_dvd_mul_left hcomp
    have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ padicValNat 2 n) := by
      rw [add_comm]
      exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
    have h' : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) := by
      rw [Nat.mul_div_cancel' pow_padicValNat_dvd]
      exact hdn
    exact hcop.dvd_of_dvd_mul_left h'
  · intro q hq
    have hRHS : q ^ n.factorization q ∣
        2 ^ (padicValNat 2 n + 1) * (∏ q ∈ S, q ^ n.factorization q) *
          (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) :=
      Dvd.dvd.mul_right (Dvd.dvd.mul_left
        (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hq) _) _
    rw [← hbal, ← Finset.mul_prod_erase S _ hq] at hRHS
    have hre : (1 + 2 ^ padicValNat 2 n) * ((1 + q ^ n.factorization q) *
          ∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) *
          (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) =
        (1 + q ^ n.factorization q) * ((1 + 2 ^ padicValNat 2 n) *
          (∏ r ∈ S.erase q, (1 + r ^ n.factorization r)) *
          (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p))) := by
      ring
    rw [hre] at hRHS
    have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) :=
      Nat.coprime_add_self_right.mpr (Nat.coprime_one_right _)
    exact hcop.dvd_of_dvd_mul_left hRHS
