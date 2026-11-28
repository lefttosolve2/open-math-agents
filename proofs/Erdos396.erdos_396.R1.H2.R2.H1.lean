import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2
import Mathlib

/-!
# Pre-verified proof of PR #39864 H1 (`Erdos396.erdos_396.R1.H2.R2.H1`)
Kummer base-p carry formula for central binomial coefficients via Legendre's formula.
Credit: @DPS0340
-/

namespace Scratch39864H1

open Finset

private lemma two_mul_div_eq_carry (n m : ℕ) (hm : 0 < m) :
    (2 * n) / m = 2 * (n / m) + if m ≤ 2 * (n % m) then 1 else 0 := by
  have hdiv : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
  have hlt : n % m < m := Nat.mod_lt n hm
  set q := n / m
  set r := n % m
  split_ifs with h
  · have h2 : 2 * n = m * (2 * q + 1) + (2 * r - m) := by
      have : m * (2 * q + 1) = 2 * (m * q) + m := by ring
      omega
    rw [h2, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : 2 * r - m < m), add_zero]
  · have h2 : 2 * n = m * (2 * q) + 2 * r := by
      have : m * (2 * q) = 2 * (m * q) := by ring
      omega
    rw [h2, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : 2 * r < m), add_zero]

private lemma factorization_centralBinom_eq_carries {p n b : ℕ} (hp : p.Prime)
    (hb : Nat.log p (2 * n) < b) :
    (Nat.centralBinom n).factorization p =
      ((Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have : Fact p.Prime := ⟨hp⟩
  have hcb_pos : 0 < n.centralBinom := Nat.centralBinom_pos n
  have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
  have hmul : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n n)
    simpa [two_mul, Nat.add_sub_cancel] using h
  have hval_mul :
      padicValNat p n.centralBinom + padicValNat p n.factorial + padicValNat p n.factorial =
        padicValNat p (2 * n).factorial := by
    rw [← padicValNat.mul hcb_pos.ne' hfac_pos.ne',
        ← padicValNat.mul (Nat.mul_pos hcb_pos hfac_pos).ne' hfac_pos.ne', hmul]
  have hlog_le : Nat.log p n < b := (Nat.log_mono_right (by omega : n ≤ 2 * n)).trans_lt hb
  rw [padicValNat_factorial hb, padicValNat_factorial hlog_le] at hval_mul
  have hsum_eq :
      ∑ j ∈ Ico 1 b, (2 * n) / p ^ j =
        2 * (∑ j ∈ Ico 1 b, n / p ^ j) +
          ((Ico 1 b).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
    have hpt : ∀ j ∈ Ico 1 b,
        (2 * n) / p ^ j = 2 * (n / p ^ j) + if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 :=
      fun j _ => two_mul_div_eq_carry n (p ^ j) (pow_pos hp.pos j)
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp
  rw [Nat.factorization_def _ hp]
  omega

theorem h1 :
    ∀ (p n : ℕ), p.Prime →
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤
        (Nat.centralBinom n).factorization p := by
  intro p n hp
  rw [factorization_centralBinom_eq_carries hp (Nat.lt_succ_self _)]
  have heq : Finset.Icc 1 (Nat.log p (2 * n)) = Finset.Ico 1 (Nat.log p (2 * n) + 1) := rfl
  rw [heq]

end Scratch39864H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2.H1 := Scratch39864H1.h1
