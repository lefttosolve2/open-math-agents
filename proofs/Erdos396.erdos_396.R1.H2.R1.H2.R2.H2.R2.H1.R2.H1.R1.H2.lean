import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1
import Mathlib

open Finset
open scoped Classical

private lemma cheb_bound (A : ℕ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, A * ((range X).filter Nat.Prime).card ≤ X := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop,
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x :=
    Chebyshev.eventually_primeCounting_le one_pos
  have h2 : Filter.Tendsto (fun X : ℕ => (A : ℝ) * (Real.log 4 + 1) / Real.log (X : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1n : ∀ᶠ X : ℕ in Filter.atTop,
      (Nat.primeCounting ⌊(X : ℝ)⌋₊ : ℝ) ≤ (Real.log 4 + 1) * (X : ℝ) / Real.log (X : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually h1
  have h2n : ∀ᶠ X : ℕ in Filter.atTop,
      (A : ℝ) * (Real.log 4 + 1) / Real.log (X : ℝ) < 1 :=
    h2.eventually (gt_mem_nhds one_pos)
  obtain ⟨X₀, hX₀⟩ :=
    Filter.eventually_atTop.mp (h1n.and (h2n.and (Filter.eventually_ge_atTop 2)))
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hpi, hsmall, hX2⟩ := hX₀ X hX
  rw [Nat.floor_natCast] at hpi
  have hcard_le : ((range X).filter Nat.Prime).card ≤ Nat.primeCounting X := by
    rw [← Nat.count_eq_card_filter_range]
    exact Nat.monotone_primeCounting' (Nat.le_succ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hmul1 : (A : ℝ) * (((range X).filter Nat.Prime).card : ℝ) ≤
      (A : ℝ) * ((Real.log 4 + 1) * (X : ℝ) / Real.log (X : ℝ)) := by
    have hc : (((range X).filter Nat.Prime).card : ℝ) ≤ (Nat.primeCounting X : ℝ) := by
      exact_mod_cast hcard_le
    exact mul_le_mul_of_nonneg_left (hc.trans hpi) (Nat.cast_nonneg A)
  have hmul2 : (A : ℝ) * ((Real.log 4 + 1) * (X : ℝ) / Real.log (X : ℝ)) ≤ (X : ℝ) := by
    rw [show (A : ℝ) * ((Real.log 4 + 1) * (X : ℝ) / Real.log (X : ℝ)) =
      ((A : ℝ) * (Real.log 4 + 1) / Real.log (X : ℝ)) * (X : ℝ) by ring]
    nlinarith [hsmall.le]
  exact_mod_cast hmul1.trans hmul2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1.H2 := by
  intro C hC
  obtain ⟨X₀, hX₀⟩ := cheb_bound (360 * C)
  refine ⟨max (max X₀ 36) (36 * C), fun N hN => ?_⟩
  have hNX₀ : X₀ ≤ 2 * N := by
    have : X₀ ≤ N := (le_max_left X₀ 36).trans ((le_max_left _ _).trans hN)
    omega
  have hN36 : 36 ≤ N := (le_max_right X₀ 36).trans ((le_max_left _ _).trans hN)
  have hNC : 36 * C ≤ N := (le_max_right _ _).trans hN
  let Bad := (range N).filter (fun m => ∃ t ∈ Icc (m - 8) (m + 9),
    ∃ p : ℕ, p.Prime ∧ N < 4 * p ∧ p ∣ t)
  let Pr := (range (2 * N)).filter Nat.Prime
  have hsub : Bad ⊆ range 9 ∪ Pr.biUnion (fun p =>
      (Icc 1 4).biUnion (fun q => Icc (p * q - 9) (p * q + 8))) := by
    intro m hm
    by_cases hm9 : m < 9
    · exact mem_union_left _ (mem_range.mpr hm9)
    · apply mem_union_right
      simp only [Bad, mem_filter] at hm
      obtain ⟨hmN, t, ht, p, hp, h4p, q, rfl⟩ := hm
      have hm_lt : m < N := mem_range.mp hmN
      obtain ⟨ht_lo, ht_hi⟩ := mem_Icc.mp ht
      have hp10 : 10 ≤ p := by omega
      have hq1 : 1 ≤ q := by
        rcases q with _ | q
        · simp at ht_lo
          omega
        · omega
      have hq4 : q ≤ 4 := by
        have hlt : p * q < 5 * p := by omega
        nlinarith
      have hp2N : p < 2 * N := by nlinarith
      rw [mem_biUnion]
      refine ⟨p, mem_filter.mpr ⟨mem_range.mpr hp2N, hp⟩, ?_⟩
      rw [mem_biUnion]
      refine ⟨q, mem_Icc.mpr ⟨hq1, hq4⟩, ?_⟩
      rw [mem_Icc]
      omega
  have hcard : Bad.card ≤ 9 + 72 * Pr.card := by
    have h1 : Bad.card ≤ (range 9).card + (Pr.biUnion (fun p =>
        (Icc 1 4).biUnion (fun q => Icc (p * q - 9) (p * q + 8)))).card :=
      (card_le_card hsub).trans (card_union_le _ _)
    have h2 : (Pr.biUnion (fun p =>
        (Icc 1 4).biUnion (fun q => Icc (p * q - 9) (p * q + 8)))).card ≤
        72 * Pr.card := by
      calc (Pr.biUnion (fun p =>
            (Icc 1 4).biUnion (fun q => Icc (p * q - 9) (p * q + 8)))).card
          ≤ ∑ p ∈ Pr, ((Icc 1 4).biUnion (fun q => Icc (p * q - 9) (p * q + 8))).card :=
            card_biUnion_le
        _ ≤ ∑ _p ∈ Pr, 72 := by
            apply sum_le_sum
            intro p _
            calc ((Icc 1 4).biUnion (fun q => Icc (p * q - 9) (p * q + 8))).card
                ≤ ∑ q ∈ Icc 1 4, (Icc (p * q - 9) (p * q + 8)).card :=
                  card_biUnion_le
              _ ≤ ∑ _q ∈ Icc 1 4, 18 := by
                  apply sum_le_sum
                  intro q _
                  rw [Nat.card_Icc]
                  omega
              _ = 72 := by simp
        _ = 72 * Pr.card := by simp [Nat.mul_comm]
    have hr9 : (range 9).card = 9 := card_range 9
    omega
  have hpi := hX₀ (2 * N) hNX₀
  have hgoal : C * Bad.card ≤ N := by nlinarith
  convert hgoal
