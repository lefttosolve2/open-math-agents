import OMAReductions.R_Erdos396_erdos_396_R2
import Mathlib.Data.Nat.Factorial.BigOperators

/-! Use the Catalan divisibility for the central coefficient and
factor the descending product directly. The factorial modulus is
the one used in SulkBash's merged proof. -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2.H1 := by
  intro k B Btwo _
  let m := k + 1
  let M := B.factorial ^ (m ^ 2)
  have one : 1 ≤ m := by dsimp [m]; omega
  have exponent : m ≤ m ^ 2 := by
    simpa only [pow_two, mul_one] using Nat.mul_le_mul_left m one
  have factorial_two := Btwo.trans (Nat.self_le_factorial B)
  have large : m < M := Nat.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) exponent).trans
      (Nat.pow_le_pow_left factorial_two _))
  refine ⟨M, large, fun p hp d => hp.dvd_factorial.mp (hp.dvd_of_dvd_pow d), ?_⟩
  intro t p hp pB
  let n := M * (t+1) - 1
  change (n.descFactorial m).factorization p ≤ n.centralBinom.factorization p
  have grow : M ≤ M*(t+1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have big := large.trans_le grow
  have next : n+1 = M*(t+1) := Nat.sub_add_cancel (one.trans big.le)
  have fits : m ≤ n := by omega
  have anchor : p^(m^2) ∣ n+1 := by
    rw [next]
    exact (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr pB) _).mul_right _
  have lower := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
    (anchor.trans (Nat.succ_dvd_centralBinom n))
  have close : p^m ∣ n+1 := (pow_dvd_pow p exponent).trans anchor
  have span : m < p^m := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _)
  have nonzero (i : ℕ) (im : i ∈ range m) : n-i ≠ 0 :=
    (Nat.sub_pos_of_lt ((Finset.mem_range.mp im).trans_le fits)).ne'
  have term (i : ℕ) (im : i ∈ range m) : (n-i).factorization p ≤ k := by
    have im' := Finset.mem_range.mp im
    by_contra! big
    have div := (hp.pow_dvd_iff_le_factorization (nonzero i im)).mpr
      (show m ≤ (n-i).factorization p by omega)
    have diff := Nat.dvd_sub close div
    rw [show n+1-(n-i)=i+1 by omega] at diff
    have impossible := Nat.le_of_dvd (by omega : 0 < i+1) diff
    omega
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply nonzero]
  have sum := Finset.sum_le_sum term
  have bound : (∑ i ∈ range m, (n-i).factorization p) ≤ m*k := by simpa using sum
  have cap : m*k ≤ m^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left m (Nat.le_succ k)
  exact bound.trans (cap.trans lower)
