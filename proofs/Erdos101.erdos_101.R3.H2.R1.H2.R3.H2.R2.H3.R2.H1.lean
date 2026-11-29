import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R2.H3.R2
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2.H1
  intro η hη
  refine ⟨η^2/4, by positivity, ⌈2/η^2⌉₊ + 1, ?_⟩
  intro n X Y E hN hX hY hE hdense
  have hN1 : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hN
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hN1
  have hn0 : (0:ℝ) < n := by linarith
  have hnη : 2 ≤ η^2 * (n:ℝ) := by
    have h1 : 2/η^2 ≤ (⌈2/η^2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2/η^2⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hN
    push_cast at h2
    have h3 : 2/η^2 ≤ (n:ℝ) := by linarith
    have hη2 : 0 < η^2 := by positivity
    rw [div_le_iff₀ hη2] at h3
    linarith
  -- degree of t
  have hEc : (E.card : ℝ) = ∑ t ∈ Y, ∑ x ∈ X, (if (x,t) ∈ E then (1:ℝ) else 0) := by
    have h2 : (X ×ˢ Y).filter (fun p => p ∈ E) = E := by
      ext p; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hE h, h⟩⟩
    have h3 : (((X ×ˢ Y).filter (fun p => p ∈ E)).card : ℝ)
        = ∑ p ∈ X ×ˢ Y, (if p ∈ E then (1:ℝ) else 0) := by
      rw [Finset.sum_boole]
    rw [h2] at h3
    rw [h3, Finset.sum_product]
    exact Finset.sum_comm
  have hcd : ∀ c : ℝ² × ℝ², (((Y.filter (fun t => (c.1,t) ∈ E ∧ (c.2,t) ∈ E)).card : ℝ))
      = ∑ t ∈ Y, (if (c.1,t) ∈ E then (1:ℝ) else 0) * (if (c.2,t) ∈ E then (1:ℝ) else 0) := by
    intro c
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    by_cases h1 : (c.1,t) ∈ E <;> by_cases h2 : (c.2,t) ∈ E <;> simp [h1, h2]
  have hS : ∑ c ∈ X ×ˢ X, (((Y.filter (fun t => (c.1,t) ∈ E ∧ (c.2,t) ∈ E)).card : ℝ))
      = ∑ t ∈ Y, (∑ x ∈ X, (if (x,t) ∈ E then (1:ℝ) else 0))^2 := by
    rw [Finset.sum_congr rfl (fun c _ => hcd c)]
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_product, sq, Finset.sum_mul_sum]
  have hCS : (∑ t ∈ Y, ∑ x ∈ X, (if (x,t) ∈ E then (1:ℝ) else 0))^2
      ≤ (Y.card : ℝ) * ∑ t ∈ Y, (∑ x ∈ X, (if (x,t) ∈ E then (1:ℝ) else 0))^2 := by
    first
    | exact sq_sum_le_card_mul_sum_sq
    | exact Finset.sq_sum_le_card_mul_sum_sq
    | exact (sq_sum_le_card_mul_sum_sq (s := Y) (f := fun t => ∑ x ∈ X, (if (x,t) ∈ E then (1:ℝ) else 0)))
  set S : ℝ := ∑ c ∈ X ×ˢ X, (((Y.filter (fun t => (c.1,t) ∈ E ∧ (c.2,t) ∈ E)).card : ℝ)) with hSdef
  have hSnn : 0 ≤ ∑ t ∈ Y, (∑ x ∈ X, (if (x,t) ∈ E then (1:ℝ) else 0))^2 :=
    Finset.sum_nonneg (fun t _ => sq_nonneg _)
  have hYn : (Y.card : ℝ) ≤ n := by exact_mod_cast hY
  have hXn : (X.card : ℝ) ≤ n := by exact_mod_cast hX
  have hEsq : (η * (n:ℝ)^2)^2 ≤ (E.card : ℝ)^2 := by
    have : 0 ≤ η * (n:ℝ)^2 := by positivity
    exact pow_le_pow_left₀ this hdense 2
  have h1 : (η * (n:ℝ)^2)^2 ≤ (n:ℝ) * S := by
    rw [hS]
    calc (η * (n:ℝ)^2)^2 ≤ (E.card : ℝ)^2 := hEsq
      _ = (∑ t ∈ Y, ∑ x ∈ X, (if (x,t) ∈ E then (1:ℝ) else 0))^2 := by rw [hEc]
      _ ≤ (Y.card : ℝ) * ∑ t ∈ Y, (∑ x ∈ X, (if (x,t) ∈ E then (1:ℝ) else 0))^2 := hCS
      _ ≤ (n:ℝ) * ∑ t ∈ Y, (∑ x ∈ X, (if (x,t) ∈ E then (1:ℝ) else 0))^2 :=
          mul_le_mul_of_nonneg_right hYn hSnn
  have h1' : η^2 * (n:ℝ)^3 ≤ S := by
    have : (n:ℝ) * (η^2 * (n:ℝ)^3) ≤ (n:ℝ) * S := by
      have e : (n:ℝ) * (η^2 * (n:ℝ)^3) = (η * (n:ℝ)^2)^2 := by ring
      rw [e]; exact h1
    exact le_of_mul_le_mul_left this hn0
  -- pointwise bound
  have hpt : ∀ c ∈ X ×ˢ X, (((Y.filter (fun t => (c.1,t) ∈ E ∧ (c.2,t) ∈ E)).card : ℝ))
      ≤ (n:ℝ) * (if (c.1 ≠ c.2 ∧ η^2/4 * (n:ℝ) ≤ (((Y.filter (fun t => (c.1,t) ∈ E ∧ (c.2,t) ∈ E)).card : ℝ))) then (1:ℝ) else 0)
        + (if c.1 = c.2 then (n:ℝ) else 0) + η^2/4 * (n:ℝ) := by
    intro c _
    have hcdn : (((Y.filter (fun t => (c.1,t) ∈ E ∧ (c.2,t) ∈ E)).card : ℝ)) ≤ n := by
      have : (Y.filter (fun t => (c.1,t) ∈ E ∧ (c.2,t) ∈ E)).card ≤ n :=
        le_trans (Finset.card_filter_le _ _) hY
      exact_mod_cast this
    have hκn : 0 ≤ η^2/4 * (n:ℝ) := by positivity
    by_cases h12 : c.1 = c.2
    · have hng : ¬(c.1 ≠ c.2 ∧ η^2/4 * (n:ℝ) ≤ (((Y.filter (fun t => (c.1,t) ∈ E ∧ (c.2,t) ∈ E)).card : ℝ))) :=
        fun h => h.1 h12
      rw [if_neg hng, if_pos h12]; linarith
    · rw [if_neg h12]
      by_cases hg : η^2/4 * (n:ℝ) ≤ (((Y.filter (fun t => (c.1,t) ∈ E ∧ (c.2,t) ∈ E)).card : ℝ))
      · rw [if_pos ⟨h12, hg⟩]; linarith
      · rw [if_neg (fun h => hg h.2)]; push_neg at hg; linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hdiag : ∑ c ∈ X ×ˢ X, (if c.1 = c.2 then (n:ℝ) else 0) ≤ (X.card : ℝ) * n := by
    rw [Finset.sum_product]
    have : ∀ x ∈ X, ∑ y ∈ X, (if (x,y).1 = (x,y).2 then (n:ℝ) else 0) ≤ n := by
      intro x hx
      simp only
      rw [Finset.sum_ite_eq]
      simp [hx]
    calc ∑ x ∈ X, ∑ y ∈ X, (if (x,y).1 = (x,y).2 then (n:ℝ) else 0) ≤ ∑ x ∈ X, (n:ℝ) :=
          Finset.sum_le_sum this
      _ = (X.card : ℝ) * n := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.card_product] at hsum
  push_cast at hsum
  set G : ℝ := (((X ×ˢ X).filter (fun c => c.1 ≠ c.2 ∧ η^2/4 * (n : ℝ) ≤ ((Y.filter (fun t => (c.1,t) ∈ E ∧ (c.2,t) ∈ E)).card : ℝ))).card : ℝ) with hG
  have hx0 : (0:ℝ) ≤ X.card := by positivity
  have hxx : (X.card:ℝ) * X.card ≤ (n:ℝ) * n := mul_le_mul hXn hXn hx0 (by linarith)
  have hκn : 0 ≤ η^2/4 * (n:ℝ) := by positivity
  have hA : (X.card:ℝ) * X.card * (η^2/4 * n) ≤ (n:ℝ) * n * (η^2/4 * n) :=
    mul_le_mul_of_nonneg_right hxx hκn
  have hB : (X.card:ℝ) * n ≤ (n:ℝ) * n := mul_le_mul_of_nonneg_right hXn (by linarith)
  have hC : 2 * ((n:ℝ) * n) ≤ η^2 * (n:ℝ) * (n * n) := by
    have := mul_le_mul_of_nonneg_right hnη (by positivity : (0:ℝ) ≤ (n:ℝ) * n)
    linarith
  have hfin : (n:ℝ) * (η^2/4 * (n:ℝ)^2) ≤ (n:ℝ) * G := by
    nlinarith [hsum, hdiag, h1', hA, hB, hC]
  exact le_of_mul_le_mul_left hfin hn0

end ODStep_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2.H1 := ODStep_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R2_H3_R2_H1.leaf
