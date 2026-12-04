import OMAReductions.R_Erdos101_erdos_101_R19_H2_R1_H3_R2_H2_R1

/-! Extracting transversals for the two pencils of apex lines. -/
namespace OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R2_H2_R1_H2_R1

open Finset
open scoped Classical

/-- Dense relations retain positive density on two pencil transversals. -/
def H1 : Prop :=
  let onG (f p : ℝ × ℝ) := p.2 = f.1 * p.1 + f.2
  let hits (P : Finset (ℝ × ℝ)) (f : ℝ × ℝ) := P.filter (onG f)
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ,
    ∀ (P : Finset (ℝ × ℝ)) (u v : ℝ × ℝ) (E : (ℝ × ℝ) × (ℝ × ℝ) → Prop),
    M ≤ P.card → u ∈ P → v ∈ P → u ≠ v → (∀ f, (hits P f).card ≤ 4) →
    δ * (P.card : ℝ) ^ 2 ≤ (((P ×ˢ P).filter E).card : ℝ) →
    let transverse (A : Finset (ℝ × ℝ)) := u ∉ A ∧ v ∉ A ∧
      ∀ f, (onG f u ∨ onG f v) → (hits A f).card ≤ 1
    ∃ A ⊆ P, ∃ B ⊆ P, transverse A ∧ transverse B ∧
      η * (P.card : ℝ) ^ 2 ≤ (((A ×ˢ B).filter E).card : ℝ)

/-- Sparsity between two sets meeting each apex line at most once. -/
def H2 : Prop :=
  let onG (f p : ℝ × ℝ) := p.2 = f.1 * p.1 + f.2
  let hits (P : Finset (ℝ × ℝ)) (f : ℝ × ℝ) := P.filter (onG f)
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ P W : Finset (ℝ × ℝ),
    let col (x : ℝ) := (P.filter fun q => q.1 = x).card
    let row (y : ℝ) := (P.filter fun q => q.2 = y).card
    let seed (p : ℝ × ℝ) := ∃ g h : ℝ × ℝ,
      (hits P g).card = 4 ∧ (hits P h).card = 4 ∧ g ≠ h ∧ onG g p ∧ onG h p ∧
      2 ≤ (hits (W.erase p) g).card ∧ 2 ≤ (hits (W.erase p) h).card
    let side (a b : ℝ × ℝ) := ∃ f : ℝ × ℝ, onG f a ∧ onG f b ∧
      (hits P f).card = 4 ∧ 2 ≤ ((hits P f).filter fun q => col q.1 = 3 ∧ row q.2 = 3).card ∧
      ∀ q ∈ hits P f, seed q
    N ≤ P.card → ((∀ x, col x ≤ 3) ∧ (∀ y, row y ≤ 3) ∧ ∀ f, (hits P f).card ≤ 4) →
    W ⊆ P → W.card ^ 3 ≤ P.card ^ 2 →
    ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
    let transverse (A : Finset (ℝ × ℝ)) := u ∉ A ∧ v ∉ A ∧
      ∀ f, (onG f u ∨ onG f v) → (hits A f).card ≤ 1
    ∀ A ⊆ P, ∀ B ⊆ P, transverse A → transverse B →
    (((A ×ˢ B).filter fun b => side b.1 b.2 ∧
      (side u b.1 ∧ side b.2 u) ∧ (side v b.1 ∧ side b.2 v)).card : ℝ)
      < δ * (P.card : ℝ) ^ 2

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R2_H2_R1.H2 := by
  classical
  intro extract sparse δ hd
  obtain ⟨η, he, M, chooseSets⟩ := extract δ hd
  obtain ⟨N, bound⟩ := sparse η he
  refine ⟨max M N, ?_⟩
  intro P W col row seed side hn cap sub sz u hu v hv huv
  apply lt_of_not_ge
  intro dense
  obtain ⟨A, hA, B, hB, ta, tb, many⟩ := chooseSets P u v
    (fun b => side b.1 b.2 ∧
      (side u b.1 ∧ side b.2 u) ∧ (side v b.1 ∧ side b.2 v)) ((le_max_left ..).trans hn) hu hv huv cap.2.2 (by
        refine dense.trans (Nat.cast_le.mpr (card_le_card ?_))
        intro b hb
        simp only [side, seed, col, row, mem_filter] at hb ⊢
        exact hb)
  apply not_lt_of_ge many
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_))
    (bound P W ((le_max_right ..).trans hn) cap sub sz u hu v hv huv A hA B hB ta tb)
  intro b hb
  simp only [side, seed, col, row, mem_filter] at hb ⊢
  exact hb

end OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R2_H2_R1_H2_R1
