import OMAStatements.S_mse_3821760
import Mathlib

-- Problem: Math.SE 3821760 (real polynomial with n nonconstant terms: nonnegative roots, complex root).
-- Proof: the support has at most n + 1 elements, so there are at most n sign variations and by
-- Descartes' rule at most n positive roots, hence at most n + 1 nonnegative ones. The degree is
-- positive, so a complex root exists because the complex numbers are algebraically closed.

namespace OMA.P_mse_3821760
open OMA.S_mse_3821760
open Polynomial

theorem aux_sv : ∀ (c : ℕ) (P : ℝ[X]), P.support.card ≤ c + 1 → signVariations P ≤ c := by
  intro c
  induction c with
  | zero =>
    intro P hP
    rcases Nat.lt_or_ge P.support.card 1 with h | h
    · have : P = 0 := by
        have h0 : P.support.card = 0 := by omega
        rwa [Finset.card_eq_zero, support_eq_empty] at h0
      simp [this]
    · have h1 : P.support.card = 1 := by omega
      obtain ⟨k, x, hx, rfl⟩ := card_support_eq_one.mp h1
      rw [C_mul_X_pow_eq_monomial, signVariations_monomial]
  | succ c ih =>
    intro P hP
    have h1 := signVariations_le_eraseLead_succ P
    have h2 : P.eraseLead.support.card ≤ c + 1 := by
      rw [card_support_eraseLead]; omega
    have h3 := ih _ h2
    omega

end OMA.P_mse_3821760

open Polynomial in
open OMA.S_mse_3821760 OMA.P_mse_3821760 in
theorem OMA.solution : type_of% @OMA.S_mse_3821760.main := by
  intro n hn a₀ a b hb p hp hdeg
  have hdpos : 0 < p.natDegree := by rw [hdeg]; exact hb _
  have hp0 : p ≠ 0 := by
    rintro rfl; simp at hdpos
  have hsupp : p.support ⊆ insert 0 (Finset.univ.image b) := by
    intro m hm
    rw [mem_support_iff] at hm
    by_contra hmem
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hmem
    apply hm
    rw [hp, coeff_add, coeff_C, if_neg hmem.1, zero_add, finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_C_mul, coeff_X_pow, if_neg (fun h => hmem.2 i h.symm), mul_zero]
  have hcard : p.support.card ≤ n + 1 := by
    calc p.support.card ≤ (insert 0 (Finset.univ.image b)).card := Finset.card_le_card hsupp
      _ ≤ (Finset.univ.image b).card + 1 := Finset.card_insert_le _ _
      _ ≤ n + 1 := by
        have := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := b)
        simp at this
        omega
  have hsv : signVariations p ≤ n := aux_sv n p hcard
  have hpos : p.roots.countP (0 < ·) ≤ n := (roots_countP_pos_le_signVariations p).trans hsv
  have hsub : {t : ℝ | 0 ≤ t ∧ p.eval t = 0} ⊆
      ↑(insert (0 : ℝ) (p.roots.toFinset.filter (0 < ·))) := by
    intro t ht
    obtain ⟨ht0, hroot⟩ := ht
    rcases ht0.eq_or_lt with h | h
    · simp [← h]
    · simp only [Finset.coe_insert, Finset.coe_filter, Multiset.mem_toFinset, Set.mem_insert_iff,
        Set.mem_setOf_eq]
      right
      exact ⟨(mem_roots hp0).mpr hroot, h⟩
  have hfc : (p.roots.toFinset.filter (0 < ·)).card ≤ n := by
    refine le_trans ?_ hpos
    rw [Multiset.countP_eq_card_filter]
    have : (p.roots.toFinset.filter (0 < ·)).val ≤ p.roots.filter (0 < ·) := by
      rw [Finset.filter_val]
      exact Multiset.filter_le_filter _ (Multiset.dedup_le _)
    exact Multiset.card_le_card this
  refine ⟨⟨(Finset.finite_toSet _).subset hsub, ?_⟩, ?_⟩
  · calc {t : ℝ | 0 ≤ t ∧ p.eval t = 0}.ncard
        ≤ (↑(insert (0 : ℝ) (p.roots.toFinset.filter (0 < ·))) : Set ℝ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (insert (0 : ℝ) (p.roots.toFinset.filter (0 < ·))).card := Set.ncard_coe_finset _
      _ ≤ (p.roots.toFinset.filter (0 < ·)).card + 1 := Finset.card_insert_le _ _
      _ ≤ n + 1 := by omega
  · have hdeg' : 0 < (p.map (algebraMap ℝ ℂ)).degree := by
      rw [degree_map]
      exact natDegree_pos_iff_degree_pos.mp hdpos
    obtain ⟨z, hz⟩ := Complex.exists_root hdeg'
    refine ⟨z, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map]
    exact hz
