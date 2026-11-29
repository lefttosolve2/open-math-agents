import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R3.H3.R2.H1

Credit: @DPS0340
-/

namespace W18P_Erdos101_R3H2R1H2R3H2R3H3R2H1

open scoped BigOperators Classical

theorem sol : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R2.H1 := by
  intro α ι _ W A E N hE hN hdisj
  let X : Finset α → Finset α := fun Y => Y.filter (fun x => Disjoint (N x) Y)
  have hXsub : ∀ Y ∈ W.powerset, X Y ⊆ W := fun Y hY =>
    (Finset.filter_subset _ Y).trans (Finset.mem_powerset.mp hY)
  have hXind : ∀ Y : Finset α, ∀ x ∈ X Y, Disjoint (N x) (X Y) := fun Y x hx =>
    ((Finset.mem_filter.mp hx).2).mono_right (Finset.filter_subset _ Y)
  have hper_i : ∀ i ∈ A, W.powerset.card ≤
      4096 * (W.powerset.filter (fun Y => E i ⊆ X Y)).card := by
    intro i hi
    let B := (E i).biUnion N
    have hBsub : B ⊆ W := Finset.biUnion_subset.mpr fun x hx => (hN x ((hE i hi).1 hx)).1
    have hUsub : E i ∪ B ⊆ W := Finset.union_subset (hE i hi).1 hBsub
    have hBcard : B.card ≤ 8 := by
      calc B.card ≤ ∑ x ∈ E i, (N x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ E i, 2 := Finset.sum_le_sum fun x hx => (hN x ((hE i hi).1 hx)).2
        _ = 8 := by simp [(hE i hi).2]
    have hUcard : (E i ∪ B).card ≤ 12 := by
      have := Finset.card_union_le (E i) B
      have hE4 := (hE i hi).2
      omega
    let R := W \ (E i ∪ B)
    have hinj : R.powerset.card ≤ (W.powerset.filter (fun Y => E i ⊆ X Y)).card := by
      refine Finset.card_le_card_of_injOn (fun Z => E i ∪ Z) ?_ ?_
      · intro Z hZ
        have hZR : Z ⊆ R := Finset.mem_powerset.mp (Finset.mem_coe.mp hZ)
        have hZW : Z ⊆ W := hZR.trans Finset.sdiff_subset
        have hEZ_W : E i ∪ Z ⊆ W := Finset.union_subset (hE i hi).1 hZW
        have hZdisjB : Disjoint B Z := by
          rw [Finset.disjoint_left]
          intro y hyB hyZ
          exact (Finset.mem_sdiff.mp (hZR hyZ)).2 (Finset.mem_union_right _ hyB)
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hEZ_W, ?_⟩)
        intro x hxE
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_left Z hxE, ?_⟩
        rw [Finset.disjoint_union_right]
        exact ⟨(hdisj i hi x hxE).symm, hZdisjB.mono_left (Finset.subset_biUnion_of_mem N hxE)⟩
      · intro Z₁ hZ₁ Z₂ hZ₂ heq
        dsimp only at heq
        have h1 : Disjoint (E i) Z₁ := by
          rw [Finset.disjoint_left]; intro x hxE hx1
          exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp hZ₁) hx1)).2 (Finset.mem_union_left _ hxE)
        have h2 : Disjoint (E i) Z₂ := by
          rw [Finset.disjoint_left]; intro x hxE hx2
          exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp hZ₂) hx2)).2 (Finset.mem_union_left _ hxE)
        ext x; constructor <;> intro hx
        · have hmem : x ∈ E i ∪ Z₂ := heq ▸ Finset.mem_union_right _ hx
          rcases Finset.mem_union.mp hmem with hE' | hZ'
          · exact absurd hx (Finset.disjoint_left.mp h1 hE')
          · exact hZ'
        · have hmem : x ∈ E i ∪ Z₁ := heq.symm ▸ Finset.mem_union_right _ hx
          rcases Finset.mem_union.mp hmem with hE' | hZ'
          · exact absurd hx (Finset.disjoint_left.mp h2 hE')
          · exact hZ'
    have hpowW : W.powerset.card = 2 ^ W.card := Finset.card_powerset W
    have hpowR : R.powerset.card = 2 ^ R.card := Finset.card_powerset R
    have hRcard : R.card + (E i ∪ B).card = W.card := Finset.card_sdiff_add_card_eq_card hUsub
    have h2le : 2 ^ W.card ≤ 4096 * 2 ^ R.card := by
      rw [show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsum_swap : ∑ Y ∈ W.powerset, (A.filter (fun i => E i ⊆ X Y)).card =
      ∑ i ∈ A, (W.powerset.filter (fun Y => E i ⊆ X Y)).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have htot : A.card * W.powerset.card ≤ 4096 * ∑ Y ∈ W.powerset, (A.filter (fun i => E i ⊆ X Y)).card := by
    rw [hsum_swap, Finset.mul_sum]
    calc A.card * W.powerset.card = ∑ _i ∈ A, W.powerset.card := by simp
      _ ≤ ∑ i ∈ A, 4096 * (W.powerset.filter (fun Y => E i ⊆ X Y)).card := Finset.sum_le_sum hper_i
  have hne : W.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset W⟩
  obtain ⟨Y₀, hY₀, hmax⟩ := Finset.exists_max_image W.powerset (fun Y => (A.filter (fun i => E i ⊆ X Y)).card) hne
  have hsum_le : ∑ Y ∈ W.powerset, (A.filter (fun i => E i ⊆ X Y)).card ≤
      W.powerset.card * (A.filter (fun i => E i ⊆ X Y₀)).card := by
    calc ∑ Y ∈ W.powerset, (A.filter (fun i => E i ⊆ X Y)).card
        ≤ ∑ _Y ∈ W.powerset, (A.filter (fun i => E i ⊆ X Y₀)).card := Finset.sum_le_sum hmax
      _ = W.powerset.card * (A.filter (fun i => E i ⊆ X Y₀)).card := by simp
  have hpos : 0 < W.powerset.card := Finset.card_pos.mpr hne
  refine ⟨X Y₀, hXsub Y₀ hY₀, hXind Y₀, ?_⟩
  have hmul : A.card * W.powerset.card ≤ (4096 * (A.filter (fun i => E i ⊆ X Y₀)).card) * W.powerset.card := by
    calc A.card * W.powerset.card
        ≤ 4096 * ∑ Y ∈ W.powerset, (A.filter (fun i => E i ⊆ X Y)).card := htot
      _ ≤ 4096 * (W.powerset.card * (A.filter (fun i => E i ⊆ X Y₀)).card) := Nat.mul_le_mul_left _ hsum_le
      _ = (4096 * (A.filter (fun i => E i ⊆ X Y₀)).card) * W.powerset.card := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

end W18P_Erdos101_R3H2R1H2R3H2R3H3R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R2.H1 :=
  W18P_Erdos101_R3H2R1H2R3H2R3H3R2H1.sol
