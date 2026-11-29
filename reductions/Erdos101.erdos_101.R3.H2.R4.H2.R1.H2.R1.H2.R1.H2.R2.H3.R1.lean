import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1_H2_R1_H2_R2

namespace OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R4 (four_lines_finite)

def H1 : Prop :=
  ∀ (V B X Y : Finset ℝ²), Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    X ⊆ B → Y ⊆ B → Disjoint X Y → ∀ (f : ℝ² → ℝ² → AffineSubspace ℝ ℝ²),
    (∀ a ∈ X, ∀ b ∈ Y, f a b ∈ (four_lines_finite V).toFinset ∧
      ∃ p ∈ V, p ∈ line[ℝ, a, b] ∧ p ∈ f a b) →
    (∀ a ∈ X, ∀ l, (Y.filter (fun b => f a b = l)).card ≤ 16) ∧
      (∀ b ∈ Y, ∀ l, (X.filter (fun a => f a b = l)).card ≤ 16)

def H2 : Prop :=
  ∀ s : ℕ, ∃ t : ℕ, ∀ (X Y : Finset ℝ²) (f : ℝ² → ℝ² → AffineSubspace ℝ ℝ²),
    t ≤ X.card → t ≤ Y.card →
    ((∀ a ∈ X, ∀ l, (Y.filter (fun b => f a b = l)).card ≤ 16) ∧
      (∀ b ∈ Y, ∀ l, (X.filter (fun a => f a b = l)).card ≤ 16)) →
    ∃ A ⊆ X, ∃ C ⊆ Y, s ≤ A.card ∧ s ≤ C.card ∧ Set.InjOn (fun z : ℝ² × ℝ² => f z.1 z.2) ((A ×ˢ C : Finset _) : Set _)

def H3 : Prop :=
  ∀ K d : ℕ, ∃ s : ℕ, ∀ V B : Finset ℝ²,
    Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * V.card →
    (∀ p ∈ V, V.card ≤ d * ((four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card) →
    ∀ X ⊆ B, ∀ Y ⊆ B, ∀ D ⊆ B, Disjoint X Y → Disjoint (X ∪ Y) D →
    s ≤ X.card → s ≤ Y.card →
    ∀ q ∈ V, ∀ f : ℝ² → ℝ² → AffineSubspace ℝ ℝ²,
    Set.InjOn (fun z : ℝ² × ℝ² => f z.1 z.2) ((X ×ˢ Y : Finset _) : Set _) →
    ¬ (∀ a ∈ X, ∀ b ∈ Y, ∃ p ∈ V, p ∈ line[ℝ, a, b] ∧
      (f a b ∈ (four_lines_finite V).toFinset ∧ p ∈ f a b ∧ q ∈ f a b ∧ p ≠ q) ∧
      ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ line[ℝ, a, b] ≠ line[ℝ, u, v] ∧ p ∈ line[ℝ, u, v])

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1_H2_R1_H2_R2.H3 := by
  classical
  intro fibers rainbow obstruction K d
  obtain ⟨s, hs⟩ := obstruction K d
  obtain ⟨t, ht⟩ := rainbow s
  refine ⟨t, ?_⟩
  intro V B hVB hnc hsize rich X hX Y hY D hD hXY hsep hx hy q hq grid
  let W := fun (a b : ℝ²) (L : AffineSubspace ℝ ℝ²) =>
    ∃ p ∈ V, p ∈ line[ℝ, a, b] ∧
      (L ∈ (four_lines_finite V).toFinset ∧ p ∈ L ∧ q ∈ L ∧ p ≠ q) ∧
      ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ line[ℝ, a, b] ≠ line[ℝ, u, v] ∧ p ∈ line[ℝ, u, v]
  have witnesses : ∀ a ∈ X, ∀ b ∈ Y, ∃ L, W a b L := by
    intro a ha b hb
    obtain ⟨p, hp, hab, ⟨L, hL, hpl, hql, hpq⟩, sec⟩ := grid a ha b hb
    exact ⟨L, p, hp, hab, ⟨hL, hpl, hql, hpq⟩, sec⟩
  let f := fun a b => if h : ∃ L, W a b L then h.choose else ⊥
  have good : ∀ a ∈ X, ∀ b ∈ Y, W a b (f a b) := by
    intro a ha b hb
    simpa only [f, dif_pos (witnesses a ha b hb)] using (witnesses a ha b hb).choose_spec
  obtain ⟨A, hA, C, hC, ha, hc, hinj⟩ := ht X Y f hx hy
    (fibers V B X Y hVB hnc hX hY hXY f (by
      intro a ham b hbm
      obtain ⟨p, hp, hab, lineData, _⟩ := good a ham b hbm
      exact ⟨lineData.1, p, hp, hab, lineData.2.1⟩))
  apply hs V B hVB hnc hsize rich A (hA.trans hX) C (hC.trans hY) D hD
    (hXY.mono hA hC) (hsep.mono_left (Finset.union_subset_union hA hC)) ha hc q hq f hinj
  exact fun a ham b hbm => good a (hA ham) b (hC hbm)

end OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1
