import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R6.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R6.H2.R2
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2.H1
  intro S W D hS hW hD
  classical
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ, F = fun d₁ => ∑ d₂ ∈ W, (S.filter (fun x => x + d₁ ∈ S ∧ x + d₂ ∈ S)).card :=
    ⟨_, rfl⟩
  obtain ⟨d₁, hd₁, hmax⟩ := Finset.exists_max_image W F hW
  refine ⟨d₁, hd₁, ?_⟩
  have key1 : ∑ d ∈ W, (S.filter (fun x => x + d ∈ S)).card =
      ∑ x ∈ S, (W.filter (fun d => x + d ∈ S)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have e1 : ∀ x, (W.filter (fun d => x + d ∈ S)).card ^ 2 =
      ∑ d₁ ∈ W, ∑ d₂ ∈ W, if (x + d₁ ∈ S ∧ x + d₂ ∈ S) then 1 else 0 := by
    intro x
    rw [Finset.card_filter, sq, Finset.sum_mul_sum]
    simp only [ite_zero_mul_ite_zero, mul_one]
  have e2 : ∀ d₁, F d₁ = ∑ d₂ ∈ W, ∑ x ∈ S, if (x + d₁ ∈ S ∧ x + d₂ ∈ S) then 1 else 0 := by
    intro d₁
    simp only [hF, Finset.card_filter]
  have key2 : ∑ d₁ ∈ W, F d₁ = ∑ x ∈ S, (W.filter (fun d => x + d ∈ S)).card ^ 2 := by
    simp only [e1, e2]
    calc _ = ∑ d₁ ∈ W, ∑ x ∈ S, ∑ d₂ ∈ W, (if (x + d₁ ∈ S ∧ x + d₂ ∈ S) then 1 else 0) :=
          Finset.sum_congr rfl (fun d₁ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  have hsum1 : W.card * D ≤ ∑ x ∈ S, (W.filter (fun d => x + d ∈ S)).card := by
    rw [← key1]
    have := Finset.card_nsmul_le_sum W (fun d => (S.filter (fun x => x + d ∈ S)).card) D hD
    simpa [smul_eq_mul] using this
  have hcs : (∑ x ∈ S, (W.filter (fun d => x + d ∈ S)).card) ^ 2 ≤
      S.card * ∑ x ∈ S, (W.filter (fun d => x + d ∈ S)).card ^ 2 := by
    first
    | exact sq_sum_le_card_mul_sum_sq
    | exact Finset.sq_sum_le_card_mul_sum_sq
    | exact Finset.sum_sq_le_card_mul_sum_sq
  have hmaxsum : ∑ d ∈ W, F d ≤ W.card * F d₁ := by
    calc ∑ d ∈ W, F d ≤ ∑ d ∈ W, F d₁ := Finset.sum_le_sum hmax
      _ = W.card * F d₁ := by rw [Finset.sum_const, smul_eq_mul]
  have h1 : (W.card * D) ^ 2 ≤ W.card * (S.card * F d₁) := by
    calc (W.card * D) ^ 2 ≤ (∑ x ∈ S, (W.filter (fun d => x + d ∈ S)).card) ^ 2 :=
          Nat.pow_le_pow_left hsum1 2
      _ ≤ S.card * ∑ x ∈ S, (W.filter (fun d => x + d ∈ S)).card ^ 2 := hcs
      _ = S.card * ∑ d ∈ W, F d := by rw [key2]
      _ ≤ S.card * (W.card * F d₁) := Nat.mul_le_mul_left _ hmaxsum
      _ = W.card * (S.card * F d₁) := by ring
  have hWpos : 0 < W.card := Finset.card_pos.mpr hW
  have hgoal : W.card * D ^ 2 ≤ S.card * F d₁ :=
    Nat.le_of_mul_le_mul_left (by calc W.card * (W.card * D ^ 2) = (W.card * D) ^ 2 := by ring
      _ ≤ _ := h1) hWpos
  rw [hF] at hgoal
  exact hgoal

end ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2.H1 := ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R2_H1.leaf
