import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H2.R1.H2.R3.H2.R1.H1`

Under `NonCollinearFor 5 (U ∪ V ∪ W)`, every line (and every vertical line) meets `U ∪ V ∪ W`
in at most `4` points. Fixing `(x₁, x₂) ∈ U × U`, requiring `line[ℝ, x₁, y₁]` to be vertical
limits `y₁ ∈ V` to at most `4` choices, then `z ∈ W` on that vertical line to at most `4`
choices, and finally `y₂ ∈ V` on `line[ℝ, x₂, z]` to at most `4` choices, giving `≤ 64 * |U|^2`
quadruples; symmetrically for `x₂ 0 = y₂ 0`, yielding `≤ 128 * n^2`.
-/

namespace Erdos101R1H2R1H2R3H2R1H1

open EuclideanGeometry
open scoped Classical

private lemma card_on_line_le_four {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (a b : ℝ²) : (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra h
  have h5 : 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h5
  apply hcap (T : Set ℝ²) (Finset.coe_subset.mpr (hTsub.trans (Finset.filter_subset _ S)))
    T.finite_toSet (by simpa using hTcard)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hTsub hp)).2
  exact ⟨r, hr.symm⟩

private lemma card_vertical_le_four {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (c : ℝ) : (S.filter (fun p => p 0 = c)).card ≤ 4 := by
  by_contra h
  have h5 : 5 ≤ (S.filter (fun p => p 0 = c)).card := by omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h5
  apply hcap (T : Set ℝ²) (Finset.coe_subset.mpr (hTsub.trans (Finset.filter_subset _ S)))
    T.finite_toSet (by simpa using hTcard)
  let p0 : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then c else 0)
  let v : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then 0 else 1)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨p0, v, ?_⟩
  intro p hp
  have hp0 : p 0 = c := (Finset.mem_filter.mp (hTsub hp)).2
  refine ⟨p 1, ?_⟩
  ext i
  fin_cases i
  · change p 0 = p 1 * v 0 + p0 0; simp [p0, v, hp0]
  · change p 1 = p 1 * v 1 + p0 1; simp [p0, v]

private lemma card_biUnion_le_mul {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (k : ℕ) (hk : ∀ a ∈ s, (f a).card ≤ k) :
    (s.biUnion f).card ≤ s.card * k := by
  calc (s.biUnion f).card ≤ ∑ a ∈ s, (f a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ s, k := Finset.sum_le_sum hk
    _ = s.card * k := by simp

private lemma half_bound {n : ℕ} {U V W : Finset ℝ²} (hU : U.card ≤ n)
    (hcap : NonCollinearFor 5 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²)) :
    (((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
      q.1.1 0 = q.2.1 0 ∧
      ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
        z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])).card ≤ 64 * n ^ 2 := by
  let S := U ∪ V ∪ W
  let y1s (x1 : ℝ²) := S.filter (fun p => p 0 = x1 0)
  let zs (x1 y1 : ℝ²) := S.filter (fun p => p ∈ line[ℝ, x1, y1])
  let y2s (x2 z : ℝ²) := S.filter (fun p => p ∈ line[ℝ, x2, z])
  let F (xx : ℝ² × ℝ²) : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) :=
    (y1s xx.1).biUnion fun y1 =>
      (zs xx.1 y1).biUnion fun z =>
        (y2s xx.2 z).image fun y2 => (xx, (y1, y2))
  have hsub : (((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
      q.1.1 0 = q.2.1 0 ∧
      ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
        z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])) ⊆ (U ×ˢ U).biUnion F := by
    intro q hq
    obtain ⟨hqmem, h0, z, hzW, _, _, hzx2, _, hz1, hz2⟩ := Finset.mem_filter.mp hq
    obtain ⟨h11, h22⟩ := Finset.mem_product.mp hqmem
    obtain ⟨hy1V, hy2V⟩ := Finset.mem_product.mp h22
    refine Finset.mem_biUnion.mpr ⟨q.1, h11, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨q.2.1, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hy1V), h0.symm⟩
    · refine Finset.mem_biUnion.mpr ⟨z, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hzW, hz1⟩
      · refine Finset.mem_image.mpr ⟨q.2.2, ?_, rfl⟩
        have hy2L : q.2.2 ∈ line[ℝ, q.1.2, z] := by
          have heq : line[ℝ, q.1.2, z] = line[ℝ, q.1.2, q.2.2] :=
            affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hz2 hzx2.symm
          rw [heq]; exact right_mem_affineSpan_pair ℝ _ _
        exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hy2V), hy2L⟩
  have hF_le : ∀ xx ∈ U ×ˢ U, (F xx).card ≤ 64 := by
    intro xx _
    calc (F xx).card ≤ (y1s xx.1).card * 16 := by
          refine card_biUnion_le_mul _ _ 16 ?_
          intro y1 _
          calc ((zs xx.1 y1).biUnion fun z => (y2s xx.2 z).image fun y2 => (xx, (y1, y2))).card
              ≤ (zs xx.1 y1).card * 4 := by
                refine card_biUnion_le_mul _ _ 4 ?_
                intro z _
                exact Finset.card_image_le.trans (card_on_line_le_four hcap xx.2 z)
            _ ≤ 4 * 4 := Nat.mul_le_mul_right 4 (card_on_line_le_four hcap xx.1 y1)
            _ = 16 := by norm_num
      _ ≤ 4 * 16 := Nat.mul_le_mul_right 16 (card_vertical_le_four hcap (xx.1 0))
      _ = 64 := by norm_num
  calc _ ≤ ((U ×ˢ U).biUnion F).card := Finset.card_le_card hsub
    _ ≤ (U ×ˢ U).card * 64 := card_biUnion_le_mul _ _ 64 hF_le
    _ = 64 * (U.card * U.card) := by rw [Finset.card_product]; ring
    _ ≤ 64 * (n * n) := Nat.mul_le_mul_left 64 (Nat.mul_le_mul hU hU)
    _ = 64 * n ^ 2 := by rw [sq]

end Erdos101R1H2R1H2R3H2R1H1

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro n U V W hU _ _ _ hcap
  let Q1 := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
    q.1.1 0 = q.2.1 0 ∧
    ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
  let Q2 := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
    q.1.2 0 = q.2.2 0 ∧
    ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
  have hsub : (((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
      (q.1.1 0 = q.2.1 0 ∨ q.1.2 0 = q.2.2 0) ∧
      q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
      line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
      ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
        z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])) ⊆ Q1 ∪ Q2 := by
    intro q hq
    obtain ⟨hqmem, hv, _, _, _, hz⟩ := Finset.mem_filter.mp hq
    rcases hv with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqmem, h1, hz⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqmem, h2, hz⟩)
  have hQ1 : Q1.card ≤ 64 * n ^ 2 := Erdos101R1H2R1H2R3H2R1H1.half_bound hU hcap
  let swap : ((ℝ² × ℝ²) × (ℝ² × ℝ²)) → ((ℝ² × ℝ²) × (ℝ² × ℝ²)) :=
    fun q => ((q.1.2, q.1.1), (q.2.2, q.2.1))
  have hswap_inj : Function.Injective swap :=
    Function.LeftInverse.injective (g := swap) (fun q => by rcases q with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl)
  have hQ2_le : Q2.card ≤ Q1.card := by
    rw [← Finset.card_image_of_injective Q2 hswap_inj]
    apply Finset.card_le_card
    intro r hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hqmem, h2, z, hzW, h1, h2', h3, h4, hz1, hz2⟩ := Finset.mem_filter.mp hq
    obtain ⟨h11, h22⟩ := Finset.mem_product.mp hqmem
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp h11
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp h22
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx2, hx1⟩,
      Finset.mem_product.mpr ⟨hy2, hy1⟩⟩, h2, z, hzW, h3, h4, h1, h2', hz2, hz1⟩
  have htot := (Finset.card_le_card hsub).trans (Finset.card_union_le Q1 Q2)
  omega
