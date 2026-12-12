import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H2_R1
import Mathlib
open scoped Classical

namespace Go2

theorem key (T : Finset (ℝ × ℝ)) (E : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (hE : E ⊆ T ×ˢ T)
    (δ : ℝ) (hδ : 0 < δ) (h : δ * (T.card : ℝ) ^ 2 ≤ E.card) :
    δ ^ 4 * (T.card : ℝ) ^ 4 ≤
      ∑ p ∈ T ×ˢ T, ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ) ^ 2 := by
  have h1 : ∑ p ∈ T ×ˢ T, ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ)
      = ∑ z ∈ T, ((T.filter (fun x => (x, z) ∈ E)).card : ℝ) ^ 2 := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_product, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h1 : (x, z) ∈ E <;> by_cases h2 : (y, z) ∈ E <;> simp [h1, h2]
  have h2 : ∑ z ∈ T, ((T.filter (fun x => (x, z) ∈ E)).card : ℝ) = (E.card : ℝ) := by
    have hEc : (E.card : ℝ) = ∑ p ∈ T ×ˢ T, if p ∈ E then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hE]
      simp
    rw [hEc, Finset.sum_product, Finset.sum_comm]
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have cs1 : (∑ z ∈ T, ((T.filter (fun x => (x, z) ∈ E)).card : ℝ)) ^ 2 ≤
      (T.card : ℝ) * ∑ z ∈ T, ((T.filter (fun x => (x, z) ∈ E)).card : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have cs2 : (∑ p ∈ T ×ˢ T, ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ)) ^ 2 ≤
      ((T.card : ℝ) * (T.card : ℝ)) *
        ∑ p ∈ T ×ˢ T, ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := T ×ˢ T)
      (f := fun p => ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ))
    simpa [Finset.card_product] using this
  have hS2 : 0 ≤ ∑ p ∈ T ×ˢ T,
      ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hS1 : 0 ≤ ∑ p ∈ T ×ˢ T,
      ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [h2, ← h1] at cs1
  generalize (∑ p ∈ T ×ˢ T,
      ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ) ^ 2) = S2 at *
  generalize (∑ p ∈ T ×ˢ T,
      ((T.filter (fun z => (p.1, z) ∈ E ∧ (p.2, z) ∈ E)).card : ℝ)) = S1 at *
  have hn0 : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
  generalize (T.card : ℝ) = n at *
  generalize (E.card : ℝ) = e at *
  rcases hn0.eq_or_lt with hn | hn
  · subst hn
    simpa using hS2
  · have a1 : δ ^ 2 * n ^ 3 ≤ S1 := by
      have t : n * (δ ^ 2 * n ^ 3) ≤ n * S1 := by
        calc n * (δ ^ 2 * n ^ 3) = (δ * n ^ 2) ^ 2 := by ring
          _ ≤ e ^ 2 := pow_le_pow_left₀ (by positivity) h 2
          _ ≤ n * S1 := cs1
      exact le_of_mul_le_mul_left t hn
    have t : n ^ 2 * (δ ^ 4 * n ^ 4) ≤ n ^ 2 * S2 := by
      calc n ^ 2 * (δ ^ 4 * n ^ 4) = (δ ^ 2 * n ^ 3) ^ 2 := by ring
        _ ≤ S1 ^ 2 := pow_le_pow_left₀ (by positivity) a1 2
        _ ≤ n * n * S2 := cs2
        _ = n ^ 2 * S2 := by ring
    exact le_of_mul_le_mul_left t (by positivity)

end Go2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2_H2_R1.H2 := by
  intro T E hE δ hδ h
  exact Go2.key T E hE δ hδ h
