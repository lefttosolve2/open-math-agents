import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R1_H2_R1_H2_R1

/-! Small prime powers in the product of consecutive integers below a factorial multiple.
Statement from Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R3.H3.R1.H2.R1.H2.R1
by @idyllize, Apache-2.0. -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R3_H3_R1_H2_R1_H2_R1.H1 := by
  intro p k n hp hpk hkn hdiv
  have hfac : (k + 1).factorial ∣ n + 1 :=
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hdiv
  have hsum : (∑ i ∈ range (k + 1), (n - i).factorization p) ≤
      ∑ i ∈ range (k + 1), (i + 1).factorization p := by
    apply sum_le_sum
    intro i hi
    have hik := mem_range.mp hi
    by_contra! hlarge
    have hnext : p ^ ((i + 1).factorization p + 1) ∣ n + 1 := by
      apply dvd_trans _ hdiv
      rw [pow_succ, sq]
      exact mul_dvd_mul ((Nat.ordProj_dvd (i + 1) p).trans
        (Nat.dvd_factorial (by omega) (by omega))) (Nat.dvd_factorial hp.pos hpk)
    have hterm := (hp.pow_dvd_iff_le_factorization (n := n - i) (by omega)).2 hlarge
    apply Nat.pow_succ_factorization_not_dvd (by omega : i + 1 ≠ 0) hp
    have hdiff := Nat.dvd_sub hnext hterm
    rwa [show n + 1 - (n - i) = i + 1 by omega] at hdiff
  have hprod := Nat.factorization_prod_apply (p := p) (S := range (k + 1))
    (g := fun i ↦ i + 1) (fun i _ ↦ Nat.succ_ne_zero i)
  rw [prod_range_add_one_eq_factorial] at hprod
  rw [← hprod] at hsum
  exact ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).2 hsum).trans hfac
