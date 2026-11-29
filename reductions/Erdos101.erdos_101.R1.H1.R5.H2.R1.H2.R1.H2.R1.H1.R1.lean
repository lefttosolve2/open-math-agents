import OMAReductions.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R1_H2_R1

/-! Reduce the singular tuple count to incidences among four ordered blocks. -/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R1_H2_R1_H1_R1

open scoped Classical

-- Partition the ordered graph into boundedly many consecutive blocks.
-- Lines with a same-block pair cost at most the sum of the block pair counts.
-- Pigeonhole the surviving block patterns and retain popular centers.
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ X T : Finset ℝ, ∀ f : ℝ → ℝ, ∀ color : ℝ → Fin 3, N ≤ X.card → T ⊆ X →
      δ * (X.card : ℝ) ≤ (T.card : ℝ) →
      (∀ m b : ℝ, (X.filter (fun x => f x = m * x + b)).card ≤ 4) →
      (∀ x ∈ T, ∃ M : Finset (ℝ × ℝ), δ * (X.card : ℝ) ≤ (M.card : ℝ) ∧
        ∀ mb ∈ M, f x = mb.1 * x + mb.2 ∧
          ∀ i : Fin 3, ∃ u ∈ X, u ≠ x ∧ color u = i ∧ f u = mb.1 * u + mb.2) →
      ∃ B : Fin 4 → Finset ℝ,
        (∀ i, B i ⊆ X) ∧ B 0 ⊆ T ∧
        (∀ i j, i ≠ j → (∀ x ∈ B i, ∀ y ∈ B j, x < y) ∨
          (∀ x ∈ B i, ∀ y ∈ B j, y < x)) ∧
        ε * (X.card : ℝ) ≤ ((B 0).card : ℝ) ∧
        ∀ x ∈ B 0, ∃ M : Finset (ℝ × ℝ), ε * (X.card : ℝ) ≤ (M.card : ℝ) ∧
          ∀ mb ∈ M, f x = mb.1 * x + mb.2 ∧
            ∀ i : Fin 3, ∃ u ∈ B i.succ, f u = mb.1 * u + mb.2

-- The separated four-block incidence problem, with no coloring required.
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ,
    ∀ X : Finset ℝ, ∀ f : ℝ → ℝ, ∀ B : Fin 4 → Finset ℝ, N ≤ X.card →
      (∀ m b : ℝ, (X.filter (fun x => f x = m * x + b)).card ≤ 4) →
      (∀ i, B i ⊆ X) →
      (∀ i j, i ≠ j → (∀ x ∈ B i, ∀ y ∈ B j, x < y) ∨
        (∀ x ∈ B i, ∀ y ∈ B j, y < x)) →
      ε * (X.card : ℝ) ≤ ((B 0).card : ℝ) →
      (∀ x ∈ B 0, ∃ M : Finset (ℝ × ℝ), ε * (X.card : ℝ) ≤ (M.card : ℝ) ∧
        ∀ mb ∈ M, f x = mb.1 * x + mb.2 ∧
          ∀ i : Fin 3, ∃ u ∈ B i.succ, f u = mb.1 * u + mb.2) →
      let k := 3 * (d + 1)
      let bad := (Finset.univ : Finset (Fin k → ↥(B 0))).filter (fun u =>
        ¬ LinearIndependent ℝ (fun i : Fin k => fun j : Fin (d + 1) × Fin 3 =>
          (u i : ℝ) ^ j.1.val * f (u i) ^ j.2.val))
      a * (X.card : ℝ) ^ k ≤ (bad.card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro partition separated δ hδ
  obtain ⟨ε, hε, N, hp⟩ := partition δ hδ
  obtain ⟨d, a, ha, L, hs⟩ := separated ε hε
  refine ⟨d, a, ha, max N L, ?_⟩
  intro X T f color hsize hTX hT hlines hstars
  obtain ⟨B, hBX, hBT, horder, hdense, hrich⟩ :=
    hp X T f color (le_trans (le_max_left _ _) hsize) hTX hT hlines hstars
  have hc := hs X f B (le_trans (le_max_right _ _) hsize) hlines hBX horder hdense hrich
  let k := 3 * (d + 1)
  let lift (u : Fin k → ↥(B 0)) (i : Fin k) : ↥T := ⟨u i, hBT (u i).property⟩
  have hcard : (T.card : ℝ) ≤ X.card := by exact_mod_cast Finset.card_le_card hTX
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcard k) ha.le)
  apply le_trans hc
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn lift
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
  · intro u hu v hv huv
    funext i
    exact Subtype.ext (congrArg (fun x : ↥T => (x : ℝ)) (congrFun huv i))

end OMA.R_Erdos101_erdos_101_R1_H1_R5_H2_R1_H2_R1_H2_R1_H1_R1
