import OMAStatements.S_mo_48705
import Mathlib
open OMA.S_mo_48705
open Polynomial
namespace OMAAux_S_mo_48705
open Polynomial

lemma irr : Irreducible (X ^ 6 + C (0 : ZMod 7) * X + C (2 : ZMod 7)) := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  set p : (ZMod 7)[X] := X ^ 6 + C (0 : ZMod 7) * X + C (2 : ZMod 7) with hp
  have e : p = X ^ 6 + C (2 : ZMod 7) := by rw [hp, map_zero, zero_mul, add_zero]
  have pm : p.Monic := by
    rw [e]
    exact monic_X_pow_add_C _ (by norm_num)
  have pd : p.natDegree = 6 := by
    rw [e]
    exact natDegree_X_pow_add_C
  have pu : ¬ IsUnit p := fun h => by
    have := natDegree_eq_zero_of_isUnit h
    omega
  obtain ⟨q, qm, qi, qd⟩ := exists_monic_irreducible_factor p pu
  haveI : Fact (Irreducible q) := ⟨qi⟩
  have q0 : q ≠ 0 := qm.ne_zero
  let K := AdjoinRoot q
  have : Module.Finite (ZMod 7) K := (AdjoinRoot.powerBasis q0).finite
  have : Finite K := Module.finite_of_finite (ZMod 7)
  have : Fintype K := Fintype.ofFinite K
  have : CharP K 7 := charP_of_injective_algebraMap (algebraMap (ZMod 7) K).injective 7
  have dim : Module.finrank (ZMod 7) K = q.natDegree := by
    rw [(AdjoinRoot.powerBasis q0).finrank, AdjoinRoot.powerBasis_dim]
  have card : Fintype.card K = 7 ^ q.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod 7), ZMod.card, dim]
  set α : K := AdjoinRoot.root q with hα
  have seven : (7 : K) = 0 := by
    have := CharP.cast_eq_zero K 7
    simpa using this
  have h6 : α ^ 6 = 5 := by
    have h0 : aeval α p = 0 := by
      have : aeval α q = 0 := by
        rw [hα, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      exact aeval_eq_zero_of_dvd_aeval_eq_zero qd this
    rw [e, map_add, map_pow, aeval_X, aeval_C, map_ofNat] at h0
    linear_combination h0 - seven
  have ne1 : ∀ n : ℕ, 0 < n → n < 7 → (n : K) ≠ 0 := by
    intro n hn hn7 h
    have := (CharP.cast_eq_zero_iff K 7 n).mp h
    have := Nat.le_of_dvd hn this
    omega
  have h12 : α ^ 12 ≠ 1 := by
    intro h
    have e4 : α ^ 12 = 4 := by
      rw [show (12 : ℕ) = 6 * 2 from rfl, pow_mul, h6]
      linear_combination (3 : K) * seven
    apply ne1 3 (by norm_num) (by norm_num)
    rw [e4] at h
    push_cast
    linear_combination h
  have h18 : α ^ 18 ≠ 1 := by
    intro h
    have e6 : α ^ 18 = 6 := by
      rw [show (18 : ℕ) = 6 * 3 from rfl, pow_mul, h6]
      linear_combination (17 : K) * seven
    apply ne1 5 (by norm_num) (by norm_num)
    rw [e6] at h
    push_cast
    linear_combination h
  have h36 : α ^ 36 = 1 := by
    rw [show (36 : ℕ) = 6 * 6 from rfl, pow_mul, h6]
    linear_combination (2232 : K) * seven
  have α0 : α ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at h36
    exact zero_ne_one h36
  have ord : orderOf α = 36 := by
    have all : ∀ d ∈ Nat.divisors 36, d = 36 ∨ d ∣ 12 ∨ d ∣ 18 := by decide
    rcases all _ (Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one h36, by norm_num⟩) with h | h | h
    · exact h
    · exact absurd (orderOf_dvd_iff_pow_eq_one.mp h) h12
    · exact absurd (orderOf_dvd_iff_pow_eq_one.mp h) h18
  have div : 36 ∣ 7 ^ q.natDegree - 1 := by
    rw [← ord, ← card]
    exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one α α0)
  have le : q.natDegree ≤ 6 := pd ▸ natDegree_le_of_dvd qd pm.ne_zero
  have pos : 0 < q.natDegree := qi.natDegree_pos
  have six : q.natDegree = 6 := by
    have key : ∀ d, d ≤ 6 → 0 < d → 36 ∣ 7 ^ d - 1 → d = 6 := by decide
    exact key _ le pos div
  have : q = p := eq_of_monic_of_dvd_of_natDegree_le qm pm qd (by omega) |>.symm
  rw [← this]
  exact qi
theorem main_aux : ¬ (∀ a b : ZMod 7, ¬ Irreducible (X ^ 6 + C a * X + C b)) := by
  intro h
  exact h 0 2 irr
end OMAAux_S_mo_48705

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_48705.main) := by exact @OMAAux_S_mo_48705.main_aux
