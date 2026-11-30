import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Central

/-!
# Carry criterion for prime divisibility of central binomial coefficients

Proves `OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1.H1`:
a carry in `v + v` at base-`p` place `j ≥ 1` implies `p ∣ v.centralBinom`.
-/

-- Credit: @matheusjunior

open Finset

private lemma two_mul_div_le (v m : ℕ) : 2 * (v / m) ≤ (2 * v) / m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.le_div_iff_mul_le hm]
    calc
      2 * (v / m) * m = 2 * (v / m * m) := by ring
      _ ≤ 2 * v := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self v m)

private lemma one_le_carry_diff {v m : ℕ} (hm : 0 < m) (hc : m ≤ 2 * (v % m)) :
    1 ≤ (2 * v) / m - 2 * (v / m) := by
  have hmul : (2 * (v / m) + 1) * m ≤ 2 * v := by
    have hdm := Nat.div_add_mod v m
    calc
      (2 * (v / m) + 1) * m = 2 * (m * (v / m)) + m := by ring
      _ ≤ 2 * (m * (v / m)) + 2 * (v % m) := Nat.add_le_add_left hc _
      _ = 2 * (m * (v / m) + v % m) := by ring
      _ = 2 * v := by rw [hdm]
  have hdiv : 2 * (v / m) + 1 ≤ (2 * v) / m := (Nat.le_div_iff_mul_le hm).2 hmul
  omega

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro p v j hp hj hcarry
  have : Fact p.Prime := ⟨hp⟩
  have hcb_mul : v.centralBinom * v.factorial * v.factorial = (2 * v).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (show v ≤ 2 * v by omega)
    rwa [show 2 * v - v = v by omega] at h
  have hval_eq :
      padicValNat p v.centralBinom + 2 * padicValNat p v.factorial =
        padicValNat p (2 * v).factorial := by
    have h1 := congrArg (padicValNat p) hcb_mul
    rw [padicValNat.mul (mul_ne_zero (Nat.centralBinom_ne_zero v) (Nat.factorial_ne_zero v))
          (Nat.factorial_ne_zero v),
        padicValNat.mul (Nat.centralBinom_ne_zero v) (Nat.factorial_ne_zero v)] at h1
    omega
  let b := max (Nat.log p (2 * v) + 1) (j + 1)
  have h2v : padicValNat p (2 * v).factorial = ∑ i ∈ Ico 1 b, (2 * v) / p ^ i :=
    padicValNat_factorial (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
  have hv : padicValNat p v.factorial = ∑ i ∈ Ico 1 b, v / p ^ i := by
    have hlog : Nat.log p v < b :=
      lt_of_le_of_lt (Nat.log_mono_right (by omega))
        (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
    exact padicValNat_factorial hlog
  have hsum_add :
      (∑ i ∈ Ico 1 b, ((2 * v) / p ^ i - 2 * (v / p ^ i))) +
          2 * ∑ i ∈ Ico 1 b, v / p ^ i =
        ∑ i ∈ Ico 1 b, (2 * v) / p ^ i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Nat.sub_add_cancel (two_mul_div_le v (p ^ i))
  have hval_sum :
      padicValNat p v.centralBinom =
        ∑ i ∈ Ico 1 b, ((2 * v) / p ^ i - 2 * (v / p ^ i)) := by
    rw [h2v, hv] at hval_eq
    omega
  have hj_mem : j ∈ Ico 1 b := Finset.mem_Ico.mpr ⟨hj, lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)⟩
  have hterm : 1 ≤ (2 * v) / p ^ j - 2 * (v / p ^ j) :=
    one_le_carry_diff (pow_pos hp.pos j) hcarry
  have hle : 1 ≤ padicValNat p v.centralBinom := by
    rw [hval_sum]
    exact hterm.trans
      (Finset.single_le_sum (f := fun i => (2 * v) / p ^ i - 2 * (v / p ^ i))
        (fun _ _ => Nat.zero_le _) hj_mem)
  have hdvd : p ^ 1 ∣ v.centralBinom :=
    (padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero v)).2 hle
  simpa using hdvd
