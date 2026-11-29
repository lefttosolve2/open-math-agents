import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2_H1_R1
import Mathlib

namespace OMA.Cov

open Finset

theorem pick (N : ℕ) (S U : Finset ℕ) (hS : S ⊆ Icc 1 N) (hU : U ⊆ Icc 1 N) :
    ∃ t : ℕ, U.card * S.card ≤ 2 * N * (U.filter (fun x => ∃ b ∈ S, x + N = t + b)).card := by
  classical
  by_contra hc
  push Not at hc
  have h1 : ∑ t ∈ Icc 1 (2 * N), (U.filter (fun x => ∃ b ∈ S, x + N = t + b)).card
      = ∑ x ∈ U, ((Icc 1 (2 * N)).filter (fun t => ∃ b ∈ S, x + N = t + b)).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := fun t x => ∃ b ∈ S, x + N = t + b)
  have h2 : ∀ x ∈ U, S.card ≤ ((Icc 1 (2 * N)).filter (fun t => ∃ b ∈ S, x + N = t + b)).card := by
    intro x hx
    have hx' := mem_Icc.mp (hU hx)
    apply card_le_card_of_injOn (fun b => x + N - b)
    · intro b hb
      have hb' := mem_Icc.mp (hS hb)
      change x + N - b ∈ _
      rw [mem_coe, mem_filter, mem_Icc]
      exact ⟨⟨by omega, by omega⟩, b, hb, by omega⟩
    · intro b hb b' hb' h
      have h1 := mem_Icc.mp (hS hb)
      have h2 := mem_Icc.mp (hS hb')
      change x + N - b = x + N - b' at h
      omega
  have h3 : U.card * S.card ≤ ∑ x ∈ U, ((Icc 1 (2 * N)).filter (fun t => ∃ b ∈ S, x + N = t + b)).card := by
    calc U.card * S.card = ∑ x ∈ U, S.card := by simp
      _ ≤ _ := sum_le_sum h2
  rw [← h1] at h3
  have h4 : ∑ t ∈ Icc 1 (2 * N), (2 * N * (U.filter (fun x => ∃ b ∈ S, x + N = t + b)).card + 1)
      ≤ ∑ t ∈ Icc 1 (2 * N), U.card * S.card := sum_le_sum (fun t _ => hc t)
  rw [sum_add_distrib, ← mul_sum] at h4
  simp only [sum_const, Nat.card_Icc, smul_eq_mul, mul_one, add_tsub_cancel_right] at h4
  have h5 : 2 * N * (U.card * S.card) ≤ 2 * N * ∑ t ∈ Icc 1 (2 * N), (U.filter (fun x => ∃ b ∈ S, x + N = t + b)).card :=
    Nat.mul_le_mul_left _ h3
  have hN : N = 0 := by omega
  subst hN
  have hU0 : U = ∅ := by
    apply subset_empty.mp
    intro x hx
    have := mem_Icc.mp (hU hx)
    omega
  subst hU0
  have := hc 0
  simp at this

theorem cover (N : ℕ) (hN : 0 < N) (S : Finset ℕ) (hS : S ⊆ Icc 1 N) :
    ∀ j : ℕ, ∃ T : Finset ℕ, T.card ≤ j ∧
      (((Icc 1 N).filter (fun x => ¬ ∃ t ∈ T, ∃ b ∈ S, x + N = t + b)).card : ℝ)
        ≤ N * (1 - (S.card : ℝ) / (2 * N)) ^ j := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hσ : 0 ≤ 1 - (S.card : ℝ) / (2 * N) := by
    have : (S.card : ℝ) ≤ N := by exact_mod_cast (card_le_card hS).trans (by simp)
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  intro j
  induction j with
  | zero =>
    refine ⟨∅, by simp, ?_⟩
    have : ((Icc 1 N).filter (fun x => ¬ ∃ t ∈ (∅ : Finset ℕ), ∃ b ∈ S, x + N = t + b)).card ≤ N :=
      (card_filter_le _ _).trans (by simp)
    simpa using this
  | succ j ih =>
    obtain ⟨T, hT, hU⟩ := ih
    obtain ⟨U, hUdef⟩ : ∃ U, U = (Icc 1 N).filter (fun x => ¬ ∃ t ∈ T, ∃ b ∈ S, x + N = t + b) :=
      ⟨_, rfl⟩
    rw [← hUdef] at hU
    obtain ⟨t, ht⟩ := pick N S U hS (hUdef ▸ filter_subset _ _)
    refine ⟨insert t T, (card_insert_le _ _).trans (by omega), ?_⟩
    have hsub : (Icc 1 N).filter (fun x => ¬ ∃ t' ∈ insert t T, ∃ b ∈ S, x + N = t' + b)
        ⊆ U.filter (fun x => ¬ ∃ b ∈ S, x + N = t + b) := by
      intro x hx
      rw [mem_filter] at hx
      rw [mem_filter, hUdef, mem_filter]
      exact ⟨⟨hx.1, fun ⟨t', ht', h⟩ => hx.2 ⟨t', mem_insert_of_mem ht', h⟩⟩,
        fun h => hx.2 ⟨t, mem_insert_self _ _, h⟩⟩
    have hcard := card_filter_add_card_filter_not (s := U) (fun x => ∃ b ∈ S, x + N = t + b)
    have hle := card_le_card hsub
    have e0 : ((U.filter (fun x => ∃ b ∈ S, x + N = t + b)).card : ℝ)
        + (U.filter (fun x => ¬ ∃ b ∈ S, x + N = t + b)).card = U.card := by exact_mod_cast hcard
    have e2 : (U.card : ℝ) * S.card ≤ 2 * N * (U.filter (fun x => ∃ b ∈ S, x + N = t + b)).card := by
      exact_mod_cast ht
    have e4 : (U.card : ℝ) * (S.card / (2 * N)) ≤ (U.filter (fun x => ∃ b ∈ S, x + N = t + b)).card := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    have e3 : ((U.filter (fun x => ¬ ∃ b ∈ S, x + N = t + b)).card : ℝ)
        ≤ U.card * (1 - S.card / (2 * N)) := by linarith
    calc (((Icc 1 N).filter (fun x => ¬ ∃ t' ∈ insert t T, ∃ b ∈ S, x + N = t' + b)).card : ℝ)
        ≤ (U.filter (fun x => ¬ ∃ b ∈ S, x + N = t + b)).card := by exact_mod_cast hle
      _ ≤ U.card * (1 - S.card / (2 * N)) := e3
      _ ≤ (N * (1 - (S.card : ℝ) / (2 * N)) ^ j) * (1 - S.card / (2 * N)) :=
        mul_le_mul_of_nonneg_right hU hσ
      _ = N * (1 - (S.card : ℝ) / (2 * N)) ^ (j + 1) := by ring

end OMA.Cov

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2_H1_R1.H2 := by
  classical
  intro N q S hN hq hS hlt
  obtain ⟨T, hT, hU⟩ := OMA.Cov.cover N hN S hS q
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hσ : 0 ≤ 1 - (S.card : ℝ) / (2 * N) := by
    have : (S.card : ℝ) ≤ N := by exact_mod_cast (card_le_card hS).trans (by simp)
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  have hempty : ((Icc 1 N).filter (fun x => ¬ ∃ t ∈ T, ∃ b ∈ S, x + N = t + b)).card = 0 := by
    have h1 : (1 - (S.card : ℝ) / (2 * N)) ^ q ≤ Real.exp (-(q * (S.card / (2 * N)))) := by
      calc (1 - (S.card : ℝ) / (2 * N)) ^ q ≤ (Real.exp (-(S.card / (2 * N)))) ^ q :=
            pow_le_pow_left₀ hσ (Real.one_sub_le_exp_neg _) q
        _ = Real.exp (-(q * (S.card / (2 * N)))) := by
            rw [← Real.exp_nat_mul]
            ring_nf
    have h2 : Real.exp (-(q * (S.card / (2 * N)))) < Real.exp (-(Real.log N)) := by
      apply Real.exp_lt_exp.mpr
      have : Real.log N < q * (S.card / (2 * N)) := by
        rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
        linarith
      linarith
    have h3 : Real.exp (-(Real.log N)) = (N : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hN']
    have h4 : (((Icc 1 N).filter (fun x => ¬ ∃ t ∈ T, ∃ b ∈ S, x + N = t + b)).card : ℝ) < 1 := by
      calc _ ≤ N * (1 - (S.card : ℝ) / (2 * N)) ^ q := hU
        _ < N * (N : ℝ)⁻¹ := by
            apply mul_lt_mul_of_pos_left _ hN'
            rw [← h3]
            exact lt_of_le_of_lt h1 h2
        _ = 1 := mul_inv_cancel₀ hN'.ne'
    have h5 : ((Icc 1 N).filter (fun x => ¬ ∃ t ∈ T, ∃ b ∈ S, x + N = t + b)).card < 1 := by
      exact_mod_cast h4
    omega
  rw [card_eq_zero, filter_eq_empty_iff] at hempty
  refine ⟨fun i => T.toList.getD i 0, fun x hx => ?_⟩
  obtain ⟨t, ht, b, hb, h⟩ := not_not.mp (hempty hx)
  obtain ⟨i, hi, hti⟩ := List.getElem_of_mem (mem_toList.mpr ht)
  have hi' := hi
  rw [length_toList] at hi'
  refine ⟨⟨i, by omega⟩, b, hb, ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hti]
  exact h
