import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1
import Mathlib

-- Credit: @DPS0340

namespace OMA.Proof_Erdos101_Up77754_H1

open EuclideanGeometry Finset
open scoped BigOperators Classical

private lemma points_on_line_le (T : Finset ℝ²) (hT : NonCollinearFor 5 (T : Set ℝ²)) (a b : ℝ²) :
    (T.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨U, hU, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from h)
  apply hT (U : Set ℝ²) (Finset.coe_subset.mpr (hU.trans (Finset.filter_subset _ _)))
    U.finite_toSet (by simpa using hcard)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hU hp)).2
  exact ⟨r, hr.symm⟩

theorem solution_aux :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro W1 W2 W3 d12 d13 d23 hnc b c F hF hFne
  let X : Finset W1 := (Finset.univ : Finset W1).filter (fun x => (x : ℝ²) ∈ line[ℝ, (b : ℝ²), (c : ℝ²)])
  have hX_card : X.card ≤ 2 := by
    let X' : Finset ℝ² := W1.filter (fun p => p ∈ line[ℝ, (b : ℝ²), (c : ℝ²)])
    have hXeq : X.card = X'.card := by
      refine Finset.card_bij (fun x _ => (x : ℝ²)) ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp1, hpl⟩
        exact ⟨⟨p, hp1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpl⟩, rfl⟩
    have hbc_ne : (b : ℝ²) ≠ (c : ℝ²) := fun h => Finset.disjoint_left.mp d23 b.2 (h ▸ c.2)
    have hb_not : (b : ℝ²) ∉ X' := fun h =>
      Finset.disjoint_left.mp d12 (Finset.mem_filter.mp h).1 b.2
    have hc_not : (c : ℝ²) ∉ X' := fun h =>
      Finset.disjoint_left.mp d13 (Finset.mem_filter.mp h).1 c.2
    have hsub : insert (b : ℝ²) (insert (c : ℝ²) X') ⊆
        (W1 ∪ W2 ∪ W3).filter (fun p => p ∈ line[ℝ, (b : ℝ²), (c : ℝ²)]) := by
      intro p hp
      simp only [Finset.mem_insert] at hp
      rcases hp with rfl | rfl | hpX
      · exact Finset.mem_filter.mpr ⟨by simp [b.2], left_mem_affineSpan_pair _ _ _⟩
      · exact Finset.mem_filter.mpr ⟨by simp [c.2], right_mem_affineSpan_pair _ _ _⟩
      · rcases Finset.mem_filter.mp hpX with ⟨hp1, hpl⟩
        exact Finset.mem_filter.mpr ⟨by simp [hp1], hpl⟩
    have hle4 := (Finset.card_le_card hsub).trans (points_on_line_le (W1 ∪ W2 ∪ W3) hnc (b : ℝ²) (c : ℝ²))
    have hcard_ins : (insert (b : ℝ²) (insert (c : ℝ²) X')).card = X'.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hbc_ne, hb_not]),
        Finset.card_insert_of_notMem hc_not]
    omega
  let P : W1 → W1 → Prop := fun x a =>
    ∃ y : W2, ∃ z : W3,
      (y : ℝ²) ∈ line[ℝ, (a : ℝ²), (c : ℝ²)] ∧
      (z : ℝ²) ∈ line[ℝ, (a : ℝ²), (b : ℝ²)] ∧
      (z : ℝ²) ∉ line[ℝ, (x : ℝ²), (y : ℝ²)]
  have hX_ne : X.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hFne
    obtain ⟨x₀, hx₀l, _⟩ := hF a₀ ha₀
    exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀l⟩⟩
  have hcover : F ⊆ X.biUnion (fun x => F.filter (fun a => P x a)) := by
    intro a ha
    obtain ⟨x, hxl, hyz⟩ := hF a ha
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxl⟩,
      Finset.mem_filter.mpr ⟨ha, hyz⟩⟩
  obtain ⟨x₀, hx₀X, hmax⟩ := Finset.exists_max_image X (fun x => (F.filter (fun a => P x a)).card) hX_ne
  refine ⟨x₀, (Finset.mem_filter.mp hx₀X).2, F.filter (fun a => P x₀ a),
    Finset.filter_subset _ _, ?_, fun a ha => (Finset.mem_filter.mp ha).2⟩
  have h1 : F.card ≤ ∑ x ∈ X, (F.filter (fun a => P x a)).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have h2 : ∑ x ∈ X, (F.filter (fun a => P x a)).card ≤ X.card * (F.filter (fun a => P x₀ a)).card := by
    calc ∑ x ∈ X, (F.filter (fun a => P x a)).card
        ≤ ∑ _x ∈ X, (F.filter (fun a => P x₀ a)).card := Finset.sum_le_sum fun x hx => hmax x hx
      _ = X.card * (F.filter (fun a => P x₀ a)).card := by simp
  have h3 : X.card * (F.filter (fun a => P x₀ a)).card ≤ 2 * (F.filter (fun a => P x₀ a)).card :=
    Nat.mul_le_mul_right _ hX_card
  omega

end OMA.Proof_Erdos101_Up77754_H1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.H1 :=
  OMA.Proof_Erdos101_Up77754_H1.solution_aux
