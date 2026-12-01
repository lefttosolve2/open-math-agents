import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1_H1_R1_H2_R1

/-! Extracting a packing of ordered rich triangles by their coordinate pairs. -/
namespace OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical

def H1 : Prop :=
  let packed (A : Finset (ℝ² × ℝ² × ℝ²)) := (A : Set (ℝ² × ℝ² × ℝ²)).Pairwise fun x y =>
    (x.1 ≠ y.1 ∨ x.2.1 ≠ y.2.1) ∧ (x.1 ≠ y.1 ∨ x.2.2 ≠ y.2.2) ∧
      (x.2.1 ≠ y.2.1 ∨ x.2.2 ≠ y.2.2)
  ∀ (V : Finset ℝ²) (S : Finset (ℝ² × ℝ² × ℝ²)), S ⊆ V ×ˢ (V ×ˢ V) →
    ∃ A ⊆ S, packed A ∧ S.card ≤ 3 * A.card * V.card

def H2 : Prop :=
  let X := ℝ²
  let g (G : Finset X) (p : X) : Prop :=
    p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
    p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]
  let e (V B : Finset X) (x y : X) := x ≠ y ∧
    line[ℝ,x,y] ∈ linesWithPointsFor 4 (V : Set X) ∧ ∀ b ∈ B, b ∉ line[ℝ,x,y]
  let t (V B : Finset X) := (V ×ˢ (V ×ˢ V)).filter fun q =>
    q.2.2 ∉ line[ℝ,q.1,q.2.1] ∧ e V B q.1 q.2.1 ∧
    e V B q.2.1 q.2.2 ∧ e V B q.2.2 q.1
  let f (A : Finset (X × X × X)) := (A : Set (ℝ² × ℝ² × ℝ²)).Pairwise fun x y =>
    (x.1 ≠ y.1 ∨ x.2.1 ≠ y.2.1) ∧ (x.1 ≠ y.1 ∨ x.2.2 ≠ y.2.2) ∧
    (x.2.1 ≠ y.2.1 ∨ x.2.2 ≠ y.2.2)
  ∀ s C j : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset X, N ≤ T.card →
    NonCollinearFor 5 (T : Set X) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∃ F : Finset X, F ⊆ B ∧ F.card ≤ 12 ∧
    ¬ AlgebraicIndependent ℚ (fun z : {a : X // a ∈ F} × Fin 2 => z.1.val.ofLp z.2)) →
    (∀ p ∈ T, g B p) →
    (∃ M : Finset (Finset X × AffineSubspace ℝ X), B.card < 256*s*(C+1)*M.card ∧
    (M : Set (Finset X × AffineSubspace ℝ X)).PairwiseDisjoint Prod.fst ∧ Set.InjOn Prod.snd (M : Set (Finset X × AffineSubspace ℝ X)) ∧
    ∀ e ∈ M, e.1 ⊆ B ∧ e.1.Nonempty ∧ e.1.card ≤ 16 ∧
    ∃ P ⊆ T, P.card = 4 ∧ (∀ p ∈ P, g e.1 p) ∧
    e.2 ∈ linesWithPointsFor 4 (P : Set X) ∧
    ∀ a ∈ B, ∀ b ∈ B, a ≠ b → e.2 ≠ line[ℝ,a,b]) →
    ∃ D ⊆ B, 16 * s * (C + 1) * D.card ≤ B.card ∧
    ∀ V : Finset X, V.Nonempty → V ⊆ T → (∀ p ∈ V, g (B \ D) p) →
    ∀ A ⊆ t V B, f A → j * A.card < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro extract sparse s C k hs
  obtain ⟨N, cut⟩ := sparse s C (k * 3) hs
  refine ⟨max N 1, ?_⟩
  intro T B hN cap sub cost dep gen cert
  obtain ⟨D, hD, budget, bound⟩ := cut T B ((le_max_left _ _).trans hN) cap sub cost dep gen cert
  refine ⟨D, hD, budget, ?_⟩
  intro V ne vt supp
  let e (V B : Finset ℝ²) (x y : ℝ²) := x ≠ y ∧
    line[ℝ,x,y] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∀ b ∈ B, b ∉ line[ℝ,x,y]
  let t (V B : Finset ℝ²) := (V ×ˢ (V ×ˢ V)).filter fun q =>
    q.2.2 ∉ line[ℝ,q.1,q.2.1] ∧ e V B q.1 q.2.1 ∧
    e V B q.2.1 q.2.2 ∧ e V B q.2.2 q.1
  let S := t V B
  have subS : S ⊆ V ×ˢ (V ×ˢ V) := Finset.filter_subset _ _
  obtain ⟨A, hA, pack, count⟩ := extract V S subS
  have small := bound V ne vt supp A hA pack
  have pos : 0 < T.card := (le_max_right N 1).trans hN
  calc
    _ ≤ k * (3 * A.card * V.card) := Nat.mul_le_mul_left k count
    _ ≤ (k * 3 * A.card) * T.card := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Finset.card_le_card vt)
    _ < T.card ^ 2 * T.card := Nat.mul_lt_mul_of_pos_right small pos
    _ = _ := by ring

end OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
