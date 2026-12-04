import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2
/- References:
Mathlib contributors, Finset.sq_sum_le_card_mul_sum_sq, https://leanprover-community.github.io/mathlib4_docs/
Erdos888.erdos_888.variants.sarkozy.lean, OMA.cs_bound (edge and degree counts).
-/

open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2.H2 := by
  classical
  intro δ hδ
  refine ⟨δ ^ 4, by positivity, ?_⟩
  intro U E hE hd
  by_cases hU : U.card = 0
  · simp [hU]
  let A := Fin 3 → ℝ
  let w : A → A → ℕ := fun x y => if (x, y) ∈ E then 1 else 0
  let deg : A → ℕ := fun y => ∑ x ∈ U, w x y
  let common : A × A → ℕ := fun p => ∑ y ∈ U, w p.1 y * w p.2 y
  let R := ((U ×ˢ U) ×ˢ (U ×ˢ U)).filter (fun q =>
    (q.1.1, q.2.1) ∈ E ∧ (q.1.1, q.2.2) ∈ E ∧
    (q.1.2, q.2.1) ∈ E ∧ (q.1.2, q.2.2) ∈ E)
  have hedges : E.card = ∑ y ∈ U, deg y := by
    have eqf : E = (U ×ˢ U).filter (fun p => p ∈ E) := by
      ext p
      simp only [mem_filter, iff_and_self]
      exact fun hp => hE hp
    conv_lhs => rw [eqf]
    rw [card_filter, sum_product_right]
  have hpairs : ∑ y ∈ U, deg y ^ 2 = ∑ p ∈ U ×ˢ U, common p := by
    simp only [deg, common, sq, sum_mul_sum, sum_product]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hrect : R.card = ∑ p ∈ U ×ˢ U, common p ^ 2 := by
    unfold R
    rw [card_filter, sum_product]
    apply sum_congr rfl
    intro p _
    simp only [common, sq, sum_mul_sum, sum_product]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    dsimp only [w]
    split_ifs <;> simp_all
  have h₁ : E.card ^ 2 ≤ U.card * ∑ p ∈ U ×ˢ U, common p := by
    rw [hedges, ← hpairs]
    exact sq_sum_le_card_mul_sum_sq
  have h₂ : (∑ p ∈ U ×ˢ U, common p) ^ 2 ≤ U.card ^ 2 * R.card := by
    rw [hrect, sq U.card, ← card_product]
    exact sq_sum_le_card_mul_sum_sq
  have h₄ : E.card ^ 4 ≤ U.card ^ 4 * R.card := calc
    E.card ^ 4 = (E.card ^ 2) ^ 2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left h₁ 2
    _ = U.card ^ 2 * (∑ p ∈ U ×ˢ U, common p) ^ 2 := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring
  have bound : (E.card : ℝ) ^ 4 ≤ (U.card : ℝ) ^ 4 * R.card := by exact_mod_cast h₄
  have pos : (0 : ℝ) < U.card := by exact_mod_cast Nat.pos_of_ne_zero hU
  change δ ^ 4 * (U.card : ℝ) ^ 4 ≤ R.card
  apply le_of_mul_le_mul_left (a := (U.card : ℝ) ^ 4) _ (by positivity)
  calc
    _ = (δ * (U.card : ℝ) ^ 2) ^ 4 := by ring
    _ ≤ (E.card : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hd 4
    _ ≤ _ := bound
