import OMAReductions.R_Erdos101_erdos_101_R19_H2_R1_H3_R2

/-! A double-counting reduction to common bases of two apices. -/

namespace OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R2_H2_R2

open Finset
open scoped Classical

/-- Double counting pairs of distinct apices over ordered bases. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ M : ℕ,
    ∀ (P : Finset (ℝ × ℝ)) (T : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ)) → Prop),
    M ≤ P.card →
    δ * (P.card : ℝ) ^ 3 ≤ (((P ×ˢ (P ×ˢ P)).filter T).card : ℝ) →
    ∃ u ∈ P, ∃ v ∈ P, u ≠ v ∧ η * (P.card : ℝ) ^ 2 ≤
      (((P ×ˢ P).filter fun b => T (u, b) ∧ T (v, b)).card : ℝ)

/-- Sparsity of qualifying base edges between common neighbors of two fixed apices. -/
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
    (((P ×ˢ P).filter fun b => side b.1 b.2 ∧
      (side u b.1 ∧ side b.2 u) ∧ (side v b.1 ∧ side b.2 v)).card : ℝ)
      < δ * (P.card : ℝ) ^ 2

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R2.H2 := by
  classical
  intro count geom δ hd
  obtain ⟨η, he, M, extract⟩ := count δ hd
  obtain ⟨N, bound⟩ := geom η he
  refine ⟨max M N, ?_⟩
  intro P W col row seed side
  let onG (f p : ℝ × ℝ) := p.2 = f.1 * p.1 + f.2
  let T (t : (ℝ × ℝ) × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    side t.1 t.2.1 ∧ side t.2.1 t.2.2 ∧ side t.2.2 t.1 ∧
    ¬ ∃ f, onG f t.1 ∧ onG f t.2.1 ∧ onG f t.2.2
  intro hn cap sub sz
  apply lt_of_not_ge
  intro dense
  obtain ⟨u, hu, v, hv, hne, many⟩ := extract P T ((le_max_left ..).trans hn) (by
    refine dense.trans (Nat.cast_le.mpr (card_le_card ?_))
    intro t ht
    simp only [mem_filter] at ht ⊢
    exact ht)
  have few := bound P W ((le_max_right ..).trans hn) cap sub sz u hu v hv hne
  apply (not_lt_of_ge many)
  refine lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card ?_)) few
  intro b hb
  simp only [mem_filter] at hb
  apply mem_filter.mpr
  obtain ⟨mem, ⟨ub, edge, bu, _⟩, vb, _, bv, _⟩ := hb
  exact ⟨mem, edge, ⟨ub, bu⟩, vb, bv⟩

end OMA.R_Erdos101_erdos_101_R19_H2_R1_H3_R2_H2_R2
