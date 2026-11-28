import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R2
import Mathlib

/-!
# Proofs of `H1` and `H2` for `Erdos101.erdos_101.R1.H2.R1.H1.R2.H2.R2`
Vertical-chord quadruple excision (`≤ 128 * |S|^2`) and heavy-pair degree bucketing.
Credit: @DPS0340
-/

namespace ScratchR1H2R1H1R2H2R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

private def QRel (S : Finset ℝ²) (u v : ℝ² × ℝ²) : Prop :=
  ∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
    line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
    z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]

private def QRelNV (S : Finset ℝ²) (u v : ℝ² × ℝ²) : Prop :=
  QRel S u v ∧ u.1 0 ≠ v.1 0 ∧ u.2 0 ≠ v.2 0

private lemma collinear_finset_of_subset_line {T : Finset ℝ²} {a b : ℝ²}
    (hT : ∀ p ∈ T, p ∈ line[ℝ, a, b]) : Collinear ℝ (T : Set ℝ²) := by
  have hgen : ∀ U : Finset ℝ², (∀ p ∈ U, p ∈ line[ℝ, a, b]) →
      Collinear ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      simpa using collinear_pair ℝ a b
    | @insert p U hp ih =>
      intro hU
      have hU' := ih (fun q hq => hU q (Finset.mem_insert_of_mem hq))
      have hpL : p ∈ line[ℝ, a, b] := hU p (Finset.mem_insert_self p U)
      have hsub : ({a, b} : Set ℝ²) ⊆ (U : Set ℝ²) ∪ ({a, b} : Set ℝ²) := Set.subset_union_right
      have hmem : p ∈ affineSpan ℝ ((U : Set ℝ²) ∪ ({a, b} : Set ℝ²)) :=
        affineSpan_mono ℝ hsub hpL
      rw [Finset.coe_insert, Set.insert_union]
      exact (collinear_insert_iff_of_mem_affineSpan hmem).mpr hU'
  exact (hgen T hT).subset Set.subset_union_left

private lemma line_card_le_four {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hcap (T : Set ℝ²) (Finset.coe_subset.mpr (hTsub.trans (Finset.filter_subset _ _)))
  · exact T.finite_toSet
  · rw [Set.ncard_coe_finset]; exact hTcard
  · exact collinear_finset_of_subset_line (fun p hp => (Finset.mem_filter.mp (hTsub hp)).2)

private lemma vert_card_le_four {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) (x₀ : ℝ) :
    (S.filter (fun p => p 0 = x₀)).card ≤ 4 := by
  let a : ℝ² := !₂[x₀, 0]
  let b : ℝ² := !₂[x₀, 1]
  have hsub : S.filter (fun p => p 0 = x₀) ⊆ S.filter (fun p => p ∈ line[ℝ, a, b]) := by
    intro p hp
    obtain ⟨hpS, hp0⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hpS, ?_⟩
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨p 1, ?_⟩
    rw [AffineMap.lineMap_apply_module]
    ext i
    fin_cases i
    · simp [a, b, hp0]; ring
    · simp [a, b]
  exact le_trans (Finset.card_le_card hsub) (line_card_le_four hcap a b)

private lemma mem_line_zero_eq {a b z : ℝ²} (h0 : a 0 = b 0) (hz : z ∈ line[ℝ, a, b]) :
    z 0 = a 0 := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  rw [← ht, AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0]
  ring

private lemma quad_deg_le_sixteen {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (v : ℝ² × ℝ²) :
    ((S ×ˢ S).filter (fun u => QRel S u v)).card ≤ 16 * S.card := by
  let cover := S.biUnion (fun z =>
    (S.filter (fun p => p ∈ line[ℝ, v.1, z])) ×ˢ (S.filter (fun p => p ∈ line[ℝ, v.2, z])))
  have hsub : (S ×ˢ S).filter (fun u => QRel S u v) ⊆ cover := by
    intro u hu
    obtain ⟨huP, z, hzS, hu1v1, hu2v2, hzu1, hzv1, hzu2, hzv2, _, hzL1, hzL2⟩ :=
      Finset.mem_filter.mp hu
    obtain ⟨hu1S, hu2S⟩ := Finset.mem_product.mp huP
    refine Finset.mem_biUnion.mpr ⟨z, hzS, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · have hline : line[ℝ, v.1, z] = line[ℝ, u.1, v.1] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair _ _ _) hzL1 hzv1.symm
      exact Finset.mem_filter.mpr ⟨hu1S, hline ▸ left_mem_affineSpan_pair _ _ _⟩
    · have hline : line[ℝ, v.2, z] = line[ℝ, u.2, v.2] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair _ _ _) hzL2 hzv2.symm
      exact Finset.mem_filter.mpr ⟨hu2S, hline ▸ left_mem_affineSpan_pair _ _ _⟩
  calc ((S ×ˢ S).filter (fun u => QRel S u v)).card
      ≤ cover.card := Finset.card_le_card hsub
    _ ≤ ∑ z ∈ S, ((S.filter (fun p => p ∈ line[ℝ, v.1, z])) ×ˢ
        (S.filter (fun p => p ∈ line[ℝ, v.2, z]))).card := Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ S, 16 := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [Finset.card_product]
        have h1 := line_card_le_four hcap v.1 z
        have h2 := line_card_le_four hcap v.2 z
        nlinarith
    _ = 16 * S.card := by simp [mul_comm]

private lemma card_vert_slot1 {S : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²)) :
    (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun p => QRel S p.2 p.1 ∧ p.2.1 0 = p.1.1 0)).card ≤
      64 * S.card ^ 2 := by
  let T := ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun p => QRel S p.2 p.1 ∧ p.2.1 0 = p.1.1 0)
  let cover := (S ×ˢ S).biUnion (fun uz =>
    ((S.filter (fun p => p 0 = uz.1 0)) ×ˢ (S.filter (fun p => p 0 = uz.1 0))).biUnion (fun vz =>
      (S.filter (fun p => p ∈ line[ℝ, uz.2, vz.2])).image (fun v2 => ((vz.1, v2), (uz.1, uz.2)))))
  have hsub : T ⊆ cover := by
    intro p hp
    obtain ⟨hpP, ⟨z, hzS, _, _, _, _, hzu2, _, _, hzL1, hzL2⟩, h0eq⟩ := Finset.mem_filter.mp hp
    obtain ⟨hvP, huP⟩ := Finset.mem_product.mp hpP
    obtain ⟨hv1S, hv2S⟩ := Finset.mem_product.mp hvP
    obtain ⟨hu1S, hu2S⟩ := Finset.mem_product.mp huP
    have hz0 : z 0 = p.2.1 0 := mem_line_zero_eq h0eq hzL1
    have hv2L : p.1.2 ∈ line[ℝ, p.2.2, z] := by
      have hline : line[ℝ, p.2.2, z] = line[ℝ, p.2.2, p.1.2] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) hzL2 hzu2.symm
      rw [hline]
      exact right_mem_affineSpan_pair _ _ _
    refine Finset.mem_biUnion.mpr ⟨(p.2.1, p.2.2), Finset.mem_product.mpr ⟨hu1S, hu2S⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨(p.1.1, z), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hv1S, h0eq.symm⟩, Finset.mem_filter.mpr ⟨hzS, hz0⟩⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨p.1.2, Finset.mem_filter.mpr ⟨hv2S, hv2L⟩, ?_⟩
    cases p with
    | mk v u =>
      cases v; cases u; rfl
  calc T.card ≤ cover.card := Finset.card_le_card hsub
    _ ≤ ∑ uz ∈ S ×ˢ S,
          (((S.filter (fun p => p 0 = uz.1 0)) ×ˢ (S.filter (fun p => p 0 = uz.1 0))).biUnion (fun vz =>
            (S.filter (fun p => p ∈ line[ℝ, uz.2, vz.2])).image (fun v2 => ((vz.1, v2), (uz.1, uz.2))))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _uz ∈ S ×ˢ S, 64 := by
        refine Finset.sum_le_sum fun uz _ => ?_
        refine le_trans Finset.card_biUnion_le ?_
        calc ∑ vz ∈ (S.filter (fun p => p 0 = uz.1 0)) ×ˢ (S.filter (fun p => p 0 = uz.1 0)),
              ((S.filter (fun p => p ∈ line[ℝ, uz.2, vz.2])).image
                (fun v2 => ((vz.1, v2), (uz.1, uz.2)))).card
            ≤ ∑ _vz ∈ (S.filter (fun p => p 0 = uz.1 0)) ×ˢ (S.filter (fun p => p 0 = uz.1 0)), 4 := by
              refine Finset.sum_le_sum fun vz _ =>
                le_trans Finset.card_image_le (line_card_le_four hcap uz.2 vz.2)
          _ = ((S.filter (fun p => p 0 = uz.1 0)).card * (S.filter (fun p => p 0 = uz.1 0)).card) * 4 := by
              simp [Finset.card_product]
          _ ≤ (4 * 4) * 4 := by
              have h4 := vert_card_le_four hcap (uz.1 0)
              nlinarith
          _ = 64 := by norm_num
    _ = 64 * S.card ^ 2 := by
        simp [Finset.card_product, sq, mul_comm]

theorem h1 :
    ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
      ∀ Good : Finset (ℝ² × ℝ²), Good ⊆ S ×ˢ S →
        (∑ v ∈ Good, ((S ×ˢ S).filter (fun u => QRel S u v)).card) ≤
          (∑ v ∈ Good, ((S ×ˢ S).filter (fun u => QRelNV S u v)).card) +
          128 * S.card ^ 2 := by
  intro S hcap Good hGood
  let swapP : (ℝ² × ℝ²) × (ℝ² × ℝ²) → (ℝ² × ℝ²) × (ℝ² × ℝ²) :=
    fun p => ((p.1.2, p.1.1), (p.2.2, p.2.1))
  have hQswap : ∀ u v, QRel S (u.2, u.1) (v.2, v.1) → QRel S u v := by
    rintro ⟨u1, u2⟩ ⟨v1, v2⟩ ⟨z, hz, h1, h2, h3, h4, h5, h6, hne, hl1, hl2⟩
    exact ⟨z, hz, h2, h1, h5, h6, h3, h4, hne.symm, hl2, hl1⟩
  let A := (Good ×ˢ (S ×ˢ S)).filter (fun p => QRel S p.2 p.1)
  let B := (Good ×ˢ (S ×ˢ S)).filter (fun p => QRelNV S p.2 p.1)
  let V1 := ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun p => QRel S p.2 p.1 ∧ p.2.1 0 = p.1.1 0)
  let V2 := ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun p => QRel S p.2 p.1 ∧ p.2.2 0 = p.1.2 0)
  have hAcard : A.card = ∑ v ∈ Good, ((S ×ˢ S).filter (fun u => QRel S u v)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_filter]
  have hBcard : B.card = ∑ v ∈ Good, ((S ×ˢ S).filter (fun u => QRelNV S u v)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_filter]
  have hV2le : V2.card ≤ V1.card := by
    have hinj : Function.Injective swapP := by
      rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ h
      simp only [swapP, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := h
      rfl
    have himg : V2.image swapP ⊆ V1 := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hpP, hQp, h02⟩ := Finset.mem_filter.mp hp
      obtain ⟨hvP, huP⟩ := Finset.mem_product.mp hpP
      obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hvP
      obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp huP
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hv2, hv1⟩, Finset.mem_product.mpr ⟨hu2, hu1⟩⟩,
        hQswap (p.2.2, p.2.1) (p.1.2, p.1.1) (by simpa using hQp), h02⟩
    calc V2.card = (V2.image swapP).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ V1.card := Finset.card_le_card himg
  have hcov : A ⊆ B ∪ (V1 ∪ V2) := by
    intro p hp
    obtain ⟨hpP, hQp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hvG, huS⟩ := Finset.mem_product.mp hpP
    by_cases h1 : p.2.1 0 = p.1.1 0
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hGood hvG, huS⟩, hQp, h1⟩))
    · by_cases h2 : p.2.2 0 = p.1.2 0
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hGood hvG, huS⟩, hQp, h2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpP, hQp, h1, h2⟩)
  have hV1 := card_vert_slot1 hcap
  rw [← hAcard, ← hBcard]
  calc A.card ≤ (B ∪ (V1 ∪ V2)).card := Finset.card_le_card hcov
    _ ≤ B.card + (V1 ∪ V2).card := Finset.card_union_le _ _
    _ ≤ B.card + (V1.card + V2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ B.card + 128 * S.card ^ 2 := by linarith

theorem h2 :
    ∀ n : ℕ, ∀ c : ℝ, 0 < c →
      ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
        ∀ Good : Finset (ℝ² × ℝ²), Good ⊆ S ×ˢ S →
          c * (n : ℝ) ^ 3 ≤ ((∑ v ∈ Good, ((S ×ˢ S).filter (fun u => QRelNV S u v)).card : ℕ) : ℝ) →
          ∃ Good' ⊆ Good,
            (c / 32) * (n : ℝ) ^ 2 ≤ (Good'.card : ℝ) ∧
            ∀ v ∈ Good', (c / 2) * (n : ℝ) ≤ (((S ×ˢ S).filter (fun u => QRelNV S u v)).card : ℝ) := by
  intro n c hc S hSn hcap Good hGood hsum
  let deg : (ℝ² × ℝ²) → ℕ := fun v => ((S ×ˢ S).filter (fun u => QRelNV S u v)).card
  let Good' := Good.filter (fun v => (c / 2) * (n : ℝ) ≤ (deg v : ℝ))
  refine ⟨Good', Finset.filter_subset _ _, ?_, ?_⟩
  · by_cases hn0 : n = 0
    · subst hn0; simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      let Low := Good.filter (fun v => ¬ ((c / 2) * (n : ℝ) ≤ (deg v : ℝ)))
      have hsplit : ∑ v ∈ Good, (deg v : ℝ) =
          (∑ v ∈ Good', (deg v : ℝ)) + ∑ v ∈ Low, (deg v : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Good
          (fun v => (c / 2) * (n : ℝ) ≤ (deg v : ℝ)) (fun v => (deg v : ℝ))]
      have hsum' : c * (n : ℝ) ^ 3 ≤ ∑ v ∈ Good, (deg v : ℝ) := by
        simpa [deg] using hsum
      have hGood_le : (Good.card : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h1 : Good.card ≤ S.card * S.card := by
          have := Finset.card_le_card hGood
          rwa [Finset.card_product] at this
        have h2 : Good.card ≤ n * n := le_trans h1 (Nat.mul_le_mul hSn hSn)
        have h3 : (Good.card : ℝ) ≤ ((n * n : ℕ) : ℝ) := Nat.cast_le.mpr h2
        simpa [sq] using h3
      have hLow_le : ∑ v ∈ Low, (deg v : ℝ) ≤ (c / 2) * (n : ℝ) ^ 3 := by
        have h1 : ∑ v ∈ Low, (deg v : ℝ) ≤ ∑ _v ∈ Low, ((c / 2) * (n : ℝ)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hlt := (Finset.mem_filter.mp hv).2
          linarith
        have h2 : ∑ _v ∈ Low, ((c / 2) * (n : ℝ)) = (Low.card : ℝ) * ((c / 2) * (n : ℝ)) := by simp
        have hLow_card : (Low.card : ℝ) ≤ (Good.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
        have h3 : (Low.card : ℝ) ≤ (n : ℝ) ^ 2 := le_trans hLow_card hGood_le
        rw [h2] at h1
        have hcn : (0 : ℝ) ≤ (c / 2) * (n : ℝ) := by positivity
        nlinarith
      have hHi_ge : (c / 2) * (n : ℝ) ^ 3 ≤ ∑ v ∈ Good', (deg v : ℝ) := by linarith
      have hHi_le : ∑ v ∈ Good', (deg v : ℝ) ≤ (Good'.card : ℝ) * (16 * (n : ℝ)) := by
        have hdeg_le : ∀ v ∈ Good', (deg v : ℝ) ≤ 16 * (n : ℝ) := by
          intro v _
          have hsub : (S ×ˢ S).filter (fun u => QRelNV S u v) ⊆
              (S ×ˢ S).filter (fun u => QRel S u v) := by
            intro u hu
            obtain ⟨huP, hq, _, _⟩ := Finset.mem_filter.mp hu
            exact Finset.mem_filter.mpr ⟨huP, hq⟩
          have hnat : deg v ≤ 16 * n :=
            le_trans (le_trans (Finset.card_le_card hsub) (quad_deg_le_sixteen hcap v))
              (Nat.mul_le_mul_left 16 hSn)
          exact_mod_cast hnat
        calc ∑ v ∈ Good', (deg v : ℝ)
            ≤ ∑ _v ∈ Good', (16 * (n : ℝ)) := Finset.sum_le_sum hdeg_le
          _ = (Good'.card : ℝ) * (16 * (n : ℝ)) := by simp
      have hprod : (c / 2) * (n : ℝ) ^ 3 ≤ (Good'.card : ℝ) * (16 * (n : ℝ)) :=
        le_trans hHi_ge hHi_le
      nlinarith
  · intro v hv
    exact (Finset.mem_filter.mp hv).2

end ScratchR1H2R1H1R2H2R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R2.H2 := ScratchR1H2R1H1R2H2R2.h2
