import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R1_H2_R1

/-! Extract four separated point sets from a dense family of four-point lines. -/
namespace OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open EuclideanGeometry
open scoped Classical

-- Count point-line incidences with multiplicity at most four, then list each
-- line's four points in increasing order under a generic projection.
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ U T : Finset ℝ²,
    T ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
    δ * (U.card : ℝ) ≤ T.card →
    (∀ v ∈ T, ∃ S : Finset (AffineSubspace ℝ ℝ²), δ * (U.card : ℝ) ≤ S.card ∧
      ∀ L ∈ S, v ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    ∃ (f : ℝ² →ₗ[ℝ] ℝ) (A : Finset (Fin 4 → ℝ²)),
      Set.InjOn f (U : Set ℝ²) ∧
      δ ^ 2 / 4 * (U.card : ℝ) ^ 2 ≤ A.card ∧
      (∀ a ∈ A, (∀ i, a i ∈ U) ∧ StrictMono (fun i => f (a i)) ∧
        ∀ i, a i ∈ line[ℝ, a 0, a 3]) ∧
      ∀ i j : Fin 4, i < j → Set.InjOn (fun a : Fin 4 → ℝ² => (a i, a j)) (A : Set _)

-- For ordered tuples with bounded pair multiplicity, charge repeated blocks
-- separately for each of the six position pairs, then average the survivors.
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ,
    ∀ (α : Type) (U : Finset α) (A : Finset (Fin 4 → α)) (f : α → ℝ),
      N ≤ U.card → Set.InjOn f (U : Set α) → c * (U.card : ℝ) ^ 2 ≤ A.card →
      (∀ a ∈ A, (∀ i, a i ∈ U) ∧ StrictMono (fun i => f (a i))) →
      (∀ i j : Fin 4, i < j → Set.InjOn (fun a : Fin 4 → α => (a i, a j)) (A : Set _)) →
      ∃ (B : Fin 4 → Finset α) (G : Finset (Fin 4 → α)), G ⊆ A ∧
        (∀ i, B i ⊆ U) ∧ (∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, f x < f y) ∧
        ε * (U.card : ℝ) ^ 2 ≤ G.card ∧ ∀ a ∈ G, ∀ i, a i ∈ B i

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro encode blocks δ hδ
  obtain ⟨ε, hε, N, extract⟩ := blocks (δ ^ 2 / 4) (by positivity)
  refine ⟨ε, hε, N, ?_⟩
  intro U T hn hTU h5 hT hdeg
  obtain ⟨f, A, hf, hA, points, pairs⟩ := encode δ hδ U T hTU h5 hT hdeg
  obtain ⟨B, G, hGA, hBU, hord, hG, hits⟩ :=
    extract _ U A f hn hf hA (fun a ha => ⟨(points a ha).1, (points a ha).2.1⟩) pairs
  let ends (a : Fin 4 → ℝ²) := (a 0, a 3)
  have inj : Set.InjOn ends (G : Set _) :=
    (pairs 0 3 (by decide)).mono (by exact_mod_cast hGA)
  refine ⟨f, B, G.image ends, hBU, hord, ?_, ?_⟩
  · rwa [Finset.card_image_of_injOn inj]
  · intro e he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    exact ⟨hits a ha 0, hits a ha 3, ⟨a 1, hits a ha 1, (points a (hGA ha)).2.2 1⟩,
      a 2, hits a ha 2, (points a (hGA ha)).2.2 2⟩

end OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
