import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1
import Mathlib

/-! Proof of odd-part divisibility and coprime cross-divisibility. -/

namespace ProofR1H2R2H2R1H3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R2

theorem h3 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1.H3 := by
  intro n hn hmod S R hbal
  have hnpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hnpos.ne'
  have ha2 : 2 ≤ padicValNat 2 n := by omega
  constructor
  · let x := 2 ^ padicValNat 2 n + 1
    let m := n / 2 ^ padicValNat 2 n
    have hx2n : x ∣ 2 * n := two_pow_add_one_dvd_two_mul hn
    have hevenpow : Even (2 ^ padicValNat 2 n) :=
      even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : padicValNat 2 n ≠ 0))
    have hxodd : Odd x := by
      dsimp [x]
      exact hevenpow.add_one
    have hxn : x ∣ n := (hxodd.coprime_two_right).dvd_of_dvd_mul_left hx2n
    have hmuleq : 2 ^ padicValNat 2 n * m = n := by
      dsimp [m]
      exact Nat.ordProj_mul_ordCompl_eq_self n 2
    have hxprod : x ∣ 2 ^ padicValNat 2 n * m := by rwa [hmuleq]
    have hcop : Nat.Coprime x (2 ^ padicValNat 2 n) :=
      hxodd.coprime_two_right.pow_right _
    exact hcop.dvd_of_dvd_mul_left hxprod
  · intro q hq
    let e := n.factorization q
    let A := 1 + 2 ^ padicValNat 2 n
    let B := ∏ r ∈ R.erase q, (1 + r ^ n.factorization r)
    let C := ∏ p ∈ S, (1 + p)
    have hqR : q ∈ R := hq
    have hqprod : q ^ e ∣ ∏ r ∈ R, r ^ n.factorization r := by
      dsimp [e]
      exact Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) hqR
    have hdvd_rhs : q ^ e ∣
        2 ^ (padicValNat 2 n + 1) * (∏ r ∈ R, r ^ n.factorization r) * (∏ p ∈ S, p) := by
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hqprod _) _
    have hdvd_lhs : q ^ e ∣
        A * (∏ r ∈ R, (1 + r ^ n.factorization r)) * C := by
      dsimp [A, C]
      rw [hbal]
      exact hdvd_rhs
    have hspl := Finset.mul_prod_erase R (fun r => 1 + r ^ n.factorization r) hqR
    have hfactor :
        A * (∏ r ∈ R, (1 + r ^ n.factorization r)) * C =
          (1 + q ^ e) * (A * B * C) := by
      dsimp [B, e]
      rw [← hspl]
      ring
    have hdvd_factored : q ^ e ∣ (1 + q ^ e) * (A * B * C) := by
      rwa [← hfactor]
    have hcop : Nat.Coprime (q ^ e) (1 + q ^ e) := by
      rw [add_comm]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    have hout := hcop.dvd_of_dvd_mul_left hdvd_factored
    dsimp [A, B, C] at hout
    exact hout

end ProofR1H2R2H2R1H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1.H3 :=
  ProofR1H2R2H2R1H3.h3
