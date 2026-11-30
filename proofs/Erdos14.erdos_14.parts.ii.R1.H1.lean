import OMAReductions.R_Erdos14_erdos_14_parts_ii_R1
import Mathlib

-- Step Erdos14.erdos_14.parts.ii.R1.H1: hypothesis H1 of reduction Erdos14.erdos_14.parts.ii.R1
-- Credit: @shenxicao
-- nonUniqueSumCount A N is exactly the number U of n in [1, N] without a unique representation (the
-- two set descriptions agree). For c > 0 pick m > 1/c; eventually m^2 U^2 <= N, so U <= sqrt N / m
-- <= c sqrt N, which is the little-o bound against squareRoot.

open Asymptotics Filter
open scoped Classical

lemma OMA.count_eq14 (A : Set ℕ) (N : ℕ) : Erdos14.nonUniqueSumCount A N =
    (((Finset.Icc 1 N).filter (fun n =>
        ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
          ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a))).card : ℝ) := by
  unfold Erdos14.nonUniqueSumCount
  congr 1
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp only [Set.mem_diff, Set.mem_Icc, Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq,
    allUniqueSums]
  constructor
  · rintro ⟨hn, hnu⟩
    refine ⟨hn, fun ⟨a, ha, b, hb, hab, huniq⟩ => hnu ⟨(a, b), ha, hb, hab, huniq⟩⟩
  · rintro ⟨hn, hnu⟩
    refine ⟨hn, fun ⟨p, h1, h2, h3, h4⟩ => hnu ⟨p.1, h1, p.2, h2, h3, h4⟩⟩

theorem OMA.solution : OMA.R_Erdos14_erdos_14_parts_ii_R1.H1 := by
  rintro ⟨A, hA⟩
  refine ⟨A, ?_⟩
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm; simp at hm; linarith [div_pos one_pos hc]
    · exact h
  obtain ⟨N₀, hN₀⟩ := hA m hm1
  rw [eventually_atTop]
  refine ⟨N₀, fun N hN => ?_⟩
  have hb := hN₀ N hN
  rw [OMA.count_eq14]
  set U := ((Finset.Icc 1 N).filter (fun n =>
        ¬ ∃ a ∈ A, ∃ b ∈ A, a + b = n ∧
          ∀ c ∈ A, ∀ d ∈ A, c + d = n → (c = a ∧ d = b) ∨ (c = b ∧ d = a))).card
  unfold Erdos14.squareRoot
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hbR : ((m : ℝ) * U) ^ 2 ≤ (N : ℝ) := by
    have : ((m ^ 2 * U ^ 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hb
    push_cast at this; nlinarith
  have hsq : (m : ℝ) * U ≤ Real.sqrt N := Real.le_sqrt_of_sq_le hbR
  have hcm : 1 ≤ c * m := by rw [div_lt_iff₀ hc] at hm; linarith
  have hU : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have hs : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  nlinarith
