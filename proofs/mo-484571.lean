import OMAStatements.S_mo_484571
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

-- 70² = 4 · 25 · 49. Modulo 4, 25 and 49, x^(k+P) = x^k for k ≥ 2 with P = 2, 20, 42
-- (checked on all residues), so the sum only depends on 2p mod P; the remaining finitely many
-- residues of p (p odd, 3 ∤ p) are checked directly.

namespace OMA.P484571

def S (M k : ℕ) : ZMod M := ∑ n ∈ Finset.Icc (1 : ℕ) 24, (n : ZMod M) ^ k

theorem per {M P : ℕ} (h : ∀ x : ZMod M, x ^ (2 + P) = x ^ 2) (k q : ℕ) (hk : 2 ≤ k) :
    S M (k + P * q) = S M k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← ih, S, S]
    refine Finset.sum_congr rfl fun n _ => ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [show j + 2 + P * (q + 1) = (j + P * q) + (2 + P) by ring, pow_add, h, ← pow_add]
    ring_nf

theorem h4 : ∀ x : ZMod 4, x ^ (2 + 2) = x ^ 2 := by decide
theorem h25 : ∀ x : ZMod 25, x ^ (2 + 20) = x ^ 2 := by decide
theorem h49 : ∀ x : ZMod 49, x ^ (2 + 42) = x ^ 2 := by decide

theorem c4 : S 4 2 = 0 := by unfold S; decide +kernel
theorem c25 : S 25 2 = 0 ∧ S 25 6 = 0 ∧ S 25 10 = 0 ∧ S 25 14 = 0 ∧ S 25 18 = 0 := by
  unfold S; decide +kernel
theorem c49 : S 49 2 = 0 ∧ S 49 4 = 0 ∧ S 49 8 = 0 ∧ S 49 10 = 0 ∧ S 49 14 = 0 ∧
    S 49 16 = 0 ∧ S 49 20 = 0 ∧ S 49 22 = 0 ∧ S 49 26 = 0 ∧ S 49 28 = 0 ∧ S 49 32 = 0 ∧
    S 49 34 = 0 ∧ S 49 38 = 0 ∧ S 49 40 = 0 := by
  unfold S; decide +kernel

theorem dvd_of_S (M k : ℕ) (h : S M k = 0) : M ∣ ∑ n ∈ Finset.Icc 1 24, n ^ k := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  simp only [Nat.cast_pow]
  exact h

theorem combine (k : ℕ) (a : 4 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ k)
    (b : 25 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ k) (c : 49 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ k) :
    70 ^ 2 ∣ ∑ n ∈ Finset.Icc 1 24, n ^ k := by
  have hab := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) a b
  have := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) hab c
  norm_num at this ⊢
  exact this

end OMA.P484571

open OMA.P484571 in
theorem OMA.solution : type_of% @OMA.S_mo_484571.main := by
  refine ⟨combine _ (dvd_of_S _ _ c4) (dvd_of_S _ _ c25.1) (dvd_of_S _ _ c49.1), ?_⟩
  intro p hp hp3
  have hodd : p % 2 = 1 := by
    rcases Nat.even_or_odd p with he | ho
    · exact absurd ((Nat.Prime.even_iff hp).1 he) (by omega)
    · exact Nat.odd_iff.1 ho
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h))
    omega
  refine combine _ ?_ ?_ ?_
  · apply dvd_of_S
    have := per h4 2 (p - 1) le_rfl
    rw [show 2 + 2 * (p - 1) = 2 * p by omega] at this
    rw [this, c4]
  · apply dvd_of_S
    have := per h25 (2 * (p % 10)) (p / 10) (by omega)
    rw [show 2 * (p % 10) + 20 * (p / 10) = 2 * p by omega] at this
    rw [this]
    have hr : p % 10 < 10 := Nat.mod_lt _ (by norm_num)
    have ho : p % 10 % 2 = 1 := by omega
    obtain ⟨e1, e2, e3, e4, e5⟩ := c25
    interval_cases hq : p % 10 <;> simp_all
  · apply dvd_of_S
    have := per h49 (2 * (p % 21)) (p / 21) (by omega)
    rw [show 2 * (p % 21) + 42 * (p / 21) = 2 * p by omega] at this
    rw [this]
    have hr : p % 21 < 21 := Nat.mod_lt _ (by norm_num)
    have ho : p % 21 % 3 ≠ 0 := by omega
    have hpos : p % 21 ≠ 0 := by omega
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := c49
    interval_cases hq : p % 21 <;> simp_all
