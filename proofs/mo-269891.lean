import OMAStatements.S_mo_269891
import Mathlib

/-!
# Proof of resultant of two trinomials via root recurrence (`mo-269891`)

For any root `a` of `f = X ^ n - X ^ s - 1` (`s < n`), `a ^ n = a ^ s + 1`, so
strong induction on `k` yields `trinomialPower n s hs a k = a ^ k`. Because `f`
is monic of degree `n` and splits over `ℂ`, and `g = X ^ i - X ^ j - 1` (`j < i`)
has degree `i`, `Polynomial.resultant_eq_prod_eval` equates `f.resultant g n i`
to the product of `g.eval a` over `f.roots`, matching the recurrence expression.
-/

namespace OMA.P_mo_269891

open OMA.S_mo_269891
open Polynomial

private lemma trinomialPower_eq_pow (n s : ℕ) (hs : s < n) (a : ℂ) (ha : a ^ n = a ^ s + 1) :
    ∀ k : ℕ, trinomialPower n s hs a k = a ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rw [trinomialPower]
    by_cases hk : n ≤ k
    · rw [dif_pos hk, ih (k - n + s) (by omega), ih (k - n) (by omega)]
      have hk_eq : k = (k - n) + n := by omega
      conv_rhs => rw [hk_eq, pow_add, ha, mul_add, mul_one, ← pow_add]
    · rw [dif_neg hk]

private lemma trinomial_natDegree {n s : ℕ} (hs : s < n) :
    (X ^ n - X ^ s - (1 : ℂ[X])).natDegree = n := by
  have h1 : (X ^ s + (1 : ℂ[X])).natDegree ≤ s :=
    le_trans (natDegree_add_le _ _) (max_le (natDegree_X_pow_le s) (by simp))
  have hlt : (X ^ s + (1 : ℂ[X])).natDegree < (X ^ n : ℂ[X]).natDegree := by
    rw [natDegree_X_pow]
    omega
  rw [sub_sub, natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma trinomial_monic {n s : ℕ} (hs : s < n) :
    (X ^ n - X ^ s - (1 : ℂ[X])).Monic := by
  have h1 : (X ^ s + (1 : ℂ[X])).natDegree ≤ s :=
    le_trans (natDegree_add_le _ _) (max_le (natDegree_X_pow_le s) (by simp))
  have hlt : (X ^ s + (1 : ℂ[X])).natDegree < (X ^ n : ℂ[X]).natDegree := by
    rw [natDegree_X_pow]
    omega
  have hdeg : (X ^ s + (1 : ℂ[X])).degree < (X ^ n : ℂ[X]).degree := by
    by_cases h0 : (X ^ s + (1 : ℂ[X])) = 0
    · rw [h0, degree_zero, degree_eq_natDegree (pow_ne_zero n X_ne_zero)]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree h0, degree_eq_natDegree (pow_ne_zero n X_ne_zero)]
      exact WithBot.coe_lt_coe.mpr hlt
  rw [sub_sub]
  exact (monic_X_pow n).sub_of_left hdeg

private lemma solve_main :
    ∀ (n s i j : ℕ) (hs : s < n), j < i →
      let f : ℂ[X] := X ^ n - X ^ s - 1
      let g : ℂ[X] := X ^ i - X ^ j - 1
      f.resultant g n i =
        (f.roots.map fun a => trinomialPower n s hs a i - trinomialPower n s hs a j - 1).prod := by
  intro n s i j hs hj
  dsimp
  have hf_deg : (X ^ n - X ^ s - (1 : ℂ[X])).natDegree = n := trinomial_natDegree hs
  have hf_monic : (X ^ n - X ^ s - (1 : ℂ[X])).Monic := trinomial_monic hs
  have hg_deg : (X ^ i - X ^ j - (1 : ℂ[X])).natDegree = i := trinomial_natDegree hj
  have hf_splits : (X ^ n - X ^ s - (1 : ℂ[X])).Splits := IsAlgClosed.splits _
  have hres := Polynomial.resultant_eq_prod_eval
    (X ^ n - X ^ s - (1 : ℂ[X])) (X ^ i - X ^ j - (1 : ℂ[X])) i hg_deg.le hf_splits
  rw [hf_deg, hf_monic.leadingCoeff, one_pow, one_mul] at hres
  rw [hres]
  congr 1
  refine Multiset.map_congr rfl fun a ha => ?_
  have hroot : (X ^ n - X ^ s - (1 : ℂ[X])).IsRoot a := isRoot_of_mem_roots ha
  have hev : a ^ n - a ^ s - 1 = 0 := by
    simpa [IsRoot] using hroot
  have hpow : a ^ n = a ^ s + 1 := by
    calc
      a ^ n = (a ^ n - a ^ s - 1) + (a ^ s + 1) := by ring
      _ = 0 + (a ^ s + 1) := by rw [hev]
      _ = a ^ s + 1 := by ring
  rw [trinomialPower_eq_pow n s hs a hpow i, trinomialPower_eq_pow n s hs a hpow j]
  simp

end OMA.P_mo_269891

theorem OMA.solution : type_of% @OMA.S_mo_269891.main :=
  OMA.P_mo_269891.solve_main
