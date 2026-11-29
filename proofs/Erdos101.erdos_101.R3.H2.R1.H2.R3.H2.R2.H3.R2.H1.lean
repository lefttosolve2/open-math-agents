import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R2.H3.R2.H1 (dense bipartite graphs).
-- A bipartite graph E ⊆ X × Y with |X|, |Y| ≤ n and at least η n ^ 2 edges has at least
-- κ n ^ 2 ordered pairs of distinct left vertices with at least κ n common neighbours,
-- for κ = η ^ 2 / 4 and n ≥ 2 / η ^ 2.
-- Proof. With d(t) the degree of t ∈ Y and cod(c) the number of common neighbours of the
-- pair c, double counting gives ∑_c cod(c) = ∑_t d(t) ^ 2, and Cauchy-Schwarz gives
-- |E| ^ 2 ≤ |Y| ∑_t d(t) ^ 2, so η ^ 2 n ^ 4 ≤ n ∑_c cod(c). On the other hand
-- cod(c) ≤ n on good pairs and on the diagonal, and cod(c) < κ n on the other pairs, so
-- ∑_c cod(c) ≤ |G| n + n ^ 2 + κ n ^ 3. Hence |G| ≥ (3/4) η ^ 2 n ^ 2 - n ≥ κ n ^ 2.

namespace OMA.S43B

open Finset

/-- The counting lemma, for any vertex type and any decidability instances. -/
theorem count_good {α : Type*} (η : ℝ) (hη : 0 < η) (n : ℕ) (hn2 : 2 ≤ η ^ 2 * (n : ℝ))
    (X Y : Finset α) (E : Finset (α × α))
    [I2 : ∀ c : α × α, DecidablePred (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)]
    [I1 : DecidablePred (fun c : α × α => c.1 ≠ c.2 ∧
      η ^ 2 / 4 * (n : ℝ) ≤ ((Y.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card : ℝ))]
    (hX : X.card ≤ n) (hY : Y.card ≤ n) (hE : E ⊆ X ×ˢ Y)
    (hdense : η * (n : ℝ) ^ 2 ≤ E.card) :
    η ^ 2 / 4 * (n : ℝ) ^ 2 ≤ (((X ×ˢ X).filter (fun c => c.1 ≠ c.2 ∧
      η ^ 2 / 4 * (n : ℝ) ≤
        ((Y.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card : ℝ))).card : ℝ) := by
  classical
  have hη2 : 0 < η ^ 2 := by positivity
  have hm : (0 : ℝ) < (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      norm_num at hn2
    · exact_mod_cast h
  have hXr : (X.card : ℝ) ≤ n := by exact_mod_cast hX
  have hYr : (Y.card : ℝ) ≤ n := by exact_mod_cast hY
  generalize hG : (X ×ˢ X).filter (fun c => c.1 ≠ c.2 ∧
      η ^ 2 / 4 * (n : ℝ) ≤
        ((Y.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card : ℝ)) = G
  have hGmem : ∀ c ∈ X ×ˢ X, c.1 ≠ c.2 →
      η ^ 2 / 4 * (n : ℝ) ≤
        ((Y.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card : ℝ) → c ∈ G := by
    intro c hc h1 h2
    rw [← hG]
    exact Finset.mem_filter.mpr ⟨hc, h1, h2⟩
  -- double counting
  have hcod : ∀ c : α × α,
      (((Y.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card : ℕ) : ℝ) =
      ∑ t ∈ Y, (if (c.1, t) ∈ E then (1 : ℝ) else 0) * (if (c.2, t) ∈ E then (1 : ℝ) else 0) := by
    intro c
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : (c.1, t) ∈ E <;> by_cases h2 : (c.2, t) ∈ E <;> simp [h1, h2]
  have hA : ∑ c ∈ X ×ˢ X,
      (((Y.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card : ℕ) : ℝ) =
      ∑ t ∈ Y, (∑ x ∈ X, if (x, t) ∈ E then (1 : ℝ) else 0) ^ 2 := by
    simp_rw [hcod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [sq, Finset.sum_mul_sum, Finset.sum_product]
  have hB : ∑ t ∈ Y, (∑ x ∈ X, if (x, t) ∈ E then (1 : ℝ) else 0) = (E.card : ℝ) := by
    have h1 : ∑ q ∈ X ×ˢ Y, (if q ∈ E then (1 : ℝ) else 0) = (E.card : ℝ) := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hE]
      simp
    rw [← h1, Finset.sum_product, Finset.sum_comm]
  have hC := sq_sum_le_card_mul_sum_sq (s := Y)
    (f := fun t => ∑ x ∈ X, if (x, t) ∈ E then (1 : ℝ) else 0)
  rw [hB, ← hA] at hC
  -- upper bound for the sum of the codegrees
  have hpt : ∀ c ∈ X ×ˢ X,
      (((Y.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card : ℕ) : ℝ) ≤
      (if c ∈ G then (n : ℝ) else 0) + (if c.1 = c.2 then (n : ℝ) else 0) +
        η ^ 2 / 4 * (n : ℝ) := by
    intro c hc
    have hκ0 : 0 ≤ η ^ 2 / 4 * (n : ℝ) := by positivity
    have hle : (((Y.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card : ℕ) : ℝ) ≤ n :=
      le_trans (by exact_mod_cast Finset.card_filter_le _ _) hYr
    by_cases hcG : c ∈ G
    · rw [if_pos hcG]
      have h0 : (0 : ℝ) ≤ (if c.1 = c.2 then (n : ℝ) else 0) := by
        split_ifs
        · exact hm.le
        · exact le_rfl
      linarith
    · rw [if_neg hcG]
      by_cases hd : c.1 = c.2
      · rw [if_pos hd]
        linarith
      · rw [if_neg hd]
        have hlt : (((Y.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card : ℕ) : ℝ) <
            η ^ 2 / 4 * (n : ℝ) :=
          lt_of_not_ge fun h => hcG (hGmem c hc hd h)
        linarith
  have hD := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hD
  have h1 : ∑ c ∈ X ×ˢ X, (if c ∈ G then (n : ℝ) else 0) ≤ (G.card : ℝ) * n := by
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) hm.le
  have h2 : ∑ c ∈ X ×ˢ X, (if c.1 = c.2 then (n : ℝ) else 0) = (X.card : ℝ) * n := by
    rw [Finset.sum_product]
    have hrow : ∀ x ∈ X, ∑ y ∈ X, (if (x, y).1 = (x, y).2 then (n : ℝ) else 0) = n := by
      intro x hx
      simp [hx]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul]
  have h3 : ((X ×ˢ X).card : ℝ) ≤ (n : ℝ) * n := by
    rw [Finset.card_product]
    push_cast
    exact mul_le_mul hXr hXr (by positivity) hm.le
  generalize hSdef : ∑ c ∈ X ×ˢ X,
      (((Y.filter (fun t => (c.1, t) ∈ E ∧ (c.2, t) ∈ E)).card : ℕ) : ℝ) = S at hC hD
  have hS0 : 0 ≤ S := by
    rw [← hSdef]
    exact Finset.sum_nonneg fun c _ => Nat.cast_nonneg _
  have key1 : η ^ 2 * (n : ℝ) ^ 4 ≤ (n : ℝ) * S := by
    have e1 : (η * (n : ℝ) ^ 2) ^ 2 ≤ (E.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdense 2
    have e2 : (Y.card : ℝ) * S ≤ (n : ℝ) * S := mul_le_mul_of_nonneg_right hYr hS0
    have e3 : (η * (n : ℝ) ^ 2) ^ 2 = η ^ 2 * (n : ℝ) ^ 4 := by ring
    linarith
  have key2 : S ≤ (G.card : ℝ) * n + (n : ℝ) * n + (n : ℝ) * n * (η ^ 2 / 4 * (n : ℝ)) := by
    have e1 : (X.card : ℝ) * n ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_right hXr hm.le
    have e2 : ((X ×ˢ X).card : ℝ) * (η ^ 2 / 4 * (n : ℝ)) ≤
        (n : ℝ) * n * (η ^ 2 / 4 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    rw [h2] at hD
    linarith
  have key2' := mul_le_mul_of_nonneg_left key2 hm.le
  have h4 : (n : ℝ) ^ 3 * 2 ≤ (n : ℝ) ^ 3 * (η ^ 2 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hn2 (by positivity)
  have key3 : (n : ℝ) ^ 2 * (η ^ 2 / 4 * (n : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 * (G.card : ℝ) := by
    linarith
  exact le_of_mul_le_mul_left key3 (by positivity)

end OMA.S43B

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2.H1 := by
  intro η hη
  refine ⟨η ^ 2 / 4, by positivity, ⌈2 / η ^ 2⌉₊, ?_⟩
  intro n X Y E hN hX hY hE hdense
  have hη2 : 0 < η ^ 2 := by positivity
  have hn2 : 2 ≤ η ^ 2 * (n : ℝ) := by
    have h1 : 2 / η ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have h2 := (div_le_iff₀ hη2).mp h1
    linarith
  apply OMA.S43B.count_good
  · exact hη
  · exact hn2
  · exact hX
  · exact hY
  · exact hE
  · exact hdense
