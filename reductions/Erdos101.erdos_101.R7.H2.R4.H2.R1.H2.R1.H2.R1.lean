import OMAReductions.R_Erdos101_erdos_101_R7_H2_R4_H2_R1_H2_R1

namespace OMA.R_Erdos101_erdos_101_R7_H2_R4_H2_R1_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical Finset

-- Rectangle supersaturation in the base graphs indexed by ordered apex pairs.
def H1 : Prop :=
  ∀ (U A B D : Finset ℝ²) (T : Finset (ℝ² × (ℝ² × ℝ²))),
    A ⊆ U → B ⊆ U → D ⊆ U → T ⊆ A ×ˢ (B ×ˢ D) →
    ∀ ε : ℝ, 0 < ε →
      ε * (U.card : ℝ) ^ 4 ≤ (((T ×ˢ T).filter (fun z => z.1.2 = z.2.2)).card : ℝ) →
      ε ^ 4 * (U.card : ℝ) ^ 6 ≤ ((((A ×ˢ A) ×ˢ ((B ×ˢ B) ×ˢ (D ×ˢ D))).filter (fun z =>
          ∀ a ∈ [z.1.1, z.1.2], ∀ b ∈ [z.2.1.1, z.2.1.2],
            ∀ d ∈ [z.2.2.1, z.2.2.2], (a, b, d) ∈ T)).card : ℝ)

-- Count supported octahedra, allowing repeated vertices within each colour.
def H2 : Prop :=
  ∀ η ρ ε : ℝ, 0 < η → η ≤ 1 / 3 → 0 < ρ → 0 < ε → ∃ N : ℕ,
    ∀ (U A B D E : Finset ℝ²) (Q : Finset (Finset ℝ²)),
      let W := A ∪ B ∪ D ∪ E
      N ≤ W.card → W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
      Disjoint A B → Disjoint A D → Disjoint A E →
      Disjoint B D → Disjoint B E → Disjoint D E →
      ∀ (m : Fin 4 → ℝ) (C : Fin 4 → Finset ℝ), Function.Injective m →
        (∀ k, η * (U.card : ℝ) ≤ (C k).card ∧
          ∀ c ∈ C k, 3 ≤ (U.filter (fun q => q 1 = m k * q 0 + c)).card) →
        (∀ F ∈ Q, F ⊆ W ∧ F.card = 4 ∧
          (F ∩ A).card = 1 ∧ (F ∩ B).card = 1 ∧ (F ∩ D).card = 1 ∧ (F ∩ E).card = 1 ∧
          ∃ L ∈ linesWithPointsFor 4 (U : Set ℝ²), F = U.filter (fun q => q ∈ L)) →
        (∀ p ∈ W, ρ * (U.card : ℝ) ≤ (Q.filter (fun F => p ∈ F)).card) →
        let T := (A ×ˢ (B ×ˢ D)).filter (fun t =>
          (∃ F ∈ Q, t.1 ∈ F ∧ t.2.1 ∈ F) ∧
          (∃ F ∈ Q, t.2.1 ∈ F ∧ t.2.2 ∈ F) ∧
          (∃ F ∈ Q, t.2.2 ∈ F ∧ t.1 ∈ F))
        ((((A ×ˢ A) ×ˢ ((B ×ˢ B) ×ˢ (D ×ˢ D))).filter (fun z =>
          ∀ a ∈ [z.1.1, z.1.2], ∀ b ∈ [z.2.1.1, z.2.1.2],
            ∀ d ∈ [z.2.2.1, z.2.2.2], (a, b, d) ∈ T)).card : ℝ) < ε * (U.card : ℝ) ^ 6

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R4_H2_R1_H2_R1.H2 := by
  intro rectangles sparse η ρ ε hη hηmax hρ hε
  obtain ⟨N, bound⟩ := sparse η ρ (ε ^ 4) hη hηmax hρ (pow_pos hε _)
  refine ⟨N, ?_⟩
  intro U A B D E Q W hN sub h5 ab ad ae bd be de m C hm hc blocks deg
  have upper := bound U A B D E Q hN sub h5 ab ad ae bd be de m C hm hc blocks deg
  dsimp only at upper ⊢
  by_contra! dense
  exact (not_le_of_gt upper) (rectangles U A B D _
    (fun x hx => sub (by simp [W, hx])) (fun x hx => sub (by simp [W, hx]))
    (fun x hx => sub (by simp [W, hx])) (Finset.filter_subset ..) ε hε dense)

end OMA.R_Erdos101_erdos_101_R7_H2_R4_H2_R1_H2_R1_H2_R1
