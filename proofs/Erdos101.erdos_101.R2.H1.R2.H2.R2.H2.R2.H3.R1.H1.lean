import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1
import Mathlib

namespace OMAProof57421H1

open EuclideanGeometry
open scoped Classical

lemma same_line {S : Set ℝ²} {L M : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) (hM : M ∈ linesWithPointsFor 4 S) {p q : ℝ²}
    (hpL : p ∈ L) (hqL : q ∈ L) (hpM : p ∈ M) (hqM : q ∈ M) (hne : p ≠ q) : L = M := by
  have h1 : line[ℝ, p, q] = L := by
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hne
  have h2 : line[ℝ, p, q] = M := by
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hM
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpM hqM hne
  exact h1.symm.trans h2

noncomputable def pick (W : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) : ℝ² :=
  if h : (W.filter (fun p => p ∈ L)).Nonempty then h.choose else 0

lemma pick_spec {W : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : (W.filter (fun p => p ∈ L)).card = 1) : pick W L ∈ W ∧ pick W L ∈ L := by
  have hne : (W.filter (fun p => p ∈ L)).Nonempty := Finset.card_pos.mp (by omega)
  unfold pick
  rw [dif_pos hne]
  exact Finset.mem_filter.mp hne.choose_spec

lemma pair_bound {S : Set ℝ²} {U V : Finset ℝ²} (hUV : Disjoint U V)
    (A' : Finset (AffineSubspace ℝ ℝ²))
    (h : ∀ L ∈ A', L ∈ linesWithPointsFor 4 S ∧ (U.filter (fun p => p ∈ L)).card = 1 ∧
      (V.filter (fun p => p ∈ L)).card = 1) :
    A'.card ≤ U.card * V.card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun L => (pick U L, pick V L))
  · intro L hL
    obtain ⟨_, hu, hv⟩ := h L hL
    exact Finset.mem_product.mpr ⟨(pick_spec hu).1, (pick_spec hv).1⟩
  · intro L1 hL1 L2 hL2 heq
    obtain ⟨hl1, hu1, hv1⟩ := h L1 hL1
    obtain ⟨hl2, hu2, hv2⟩ := h L2 hL2
    have e1 : pick U L1 = pick U L2 := congrArg Prod.fst heq
    have e2 : pick V L1 = pick V L2 := congrArg Prod.snd heq
    have hne : pick U L1 ≠ pick V L1 := by
      intro hh
      exact Finset.disjoint_left.mp hUV (pick_spec hu1).1 (hh ▸ (pick_spec hv1).1)
    refine same_line hl1 hl2 (pick_spec hu1).2 (pick_spec hv1).2 ?_ ?_ hne
    · rw [e1]; exact (pick_spec hu2).2
    · rw [e2]; exact (pick_spec hv2).2

theorem main : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1.H1 := by
  intro S W0 W1 W2 W3 h0 h1 h2 h3 d01 d02 d03 d12 d13 d23 A' hA
  have h01 := pair_bound d01 A' (fun L hL => ⟨(hA L hL).1, (hA L hL).2.1, (hA L hL).2.2.1⟩)
  have h23 := pair_bound d23 A' (fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.2.1, (hA L hL).2.2.2.2⟩)
  have hsum : W0.card + W1.card + W2.card + W3.card ≤ S.card := by
    rw [← Finset.card_union_of_disjoint d01,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d02, d12⟩),
      ← Finset.card_union_of_disjoint
        (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d03, d13⟩, d23⟩)]
    exact Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.union_subset h0 h1) h2) h3)
  have key : ∀ m a b n : ℕ, m ≤ a * b → 2 * (a + b) ≤ n → 16 * m ≤ n ^ 2 := by
    intro m a b n hm hn
    have hsq : (4 : ℤ) * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg ((a : ℤ) - b)]
    have hsq' : 4 * (a * b) ≤ (a + b) ^ 2 := by exact_mod_cast hsq
    have hp : (2 * (a + b)) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
    have e : (2 * (a + b)) ^ 2 = 4 * (a + b) ^ 2 := by ring
    omega
  rcases le_total (W0.card + W1.card) (W2.card + W3.card) with hc | hc
  · exact key _ _ _ _ h01 (by omega)
  · exact key _ _ _ _ h23 (by omega)

end OMAProof57421H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2_H3_R1.H1 := OMAProof57421H1.main
