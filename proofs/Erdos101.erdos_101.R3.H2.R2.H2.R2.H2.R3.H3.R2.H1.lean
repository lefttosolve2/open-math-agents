import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R2
import Mathlib

namespace OMA101Thin4096
open EuclideanGeometry
open scoped Classical BigOperators

private lemma line_eq_of_mem_of_mem {a b p q : ℝ²} (_hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) :
    line[ℝ, p, q] = line[ℝ, a, b] := by
  have hle1 : line[ℝ, p, q] ≤ line[ℝ, a, b] := by
    rw [affineSpan_le]
    rintro x (rfl | rfl)
    · exact hp
    · exact hq
  have hp_dir : p -ᵥ a ∈ (line[ℝ, a, b]).direction :=
    AffineSubspace.vsub_mem_direction hp (left_mem_affineSpan_pair ℝ a b)
  have hq_dir : q -ᵥ a ∈ (line[ℝ, a, b]).direction :=
    AffineSubspace.vsub_mem_direction hq (left_mem_affineSpan_pair ℝ a b)
  rw [direction_affineSpan, vectorSpan_pair ℝ a b, Submodule.mem_span_singleton] at hp_dir hq_dir
  rcases hp_dir with ⟨t₁, ht₁⟩
  rcases hq_dir with ⟨t₂, ht₂⟩
  have hne : t₂ - t₁ ≠ 0 := by
    intro h0
    have ht : t₁ = t₂ := by linarith
    apply hpq
    have hsub : p -ᵥ a = q -ᵥ a := by rw [← ht₁, ← ht₂, ht]
    exact vsub_left_cancel hsub
  have hqp : q -ᵥ p = (t₂ - t₁) • (a -ᵥ b) := by
    have : q -ᵥ p = (q -ᵥ a) - (p -ᵥ a) := (vsub_sub_vsub_cancel_right q p a).symm
    rw [this, ← ht₁, ← ht₂, ← sub_smul]
  have hab_dir : a -ᵥ b ∈ (line[ℝ, p, q]).direction := by
    rw [direction_affineSpan, vectorSpan_pair ℝ p q, Submodule.mem_span_singleton]
    refine ⟨-(t₂ - t₁)⁻¹, ?_⟩
    have hpq_eq : p -ᵥ q = -(q -ᵥ p) := (neg_vsub_eq_vsub_rev q p).symm
    rw [hpq_eq, hqp, neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have ha_mem : a ∈ line[ℝ, p, q] := by
    have hpa : a -ᵥ p = (-t₁) • (a -ᵥ b) := by
      rw [← neg_vsub_eq_vsub_rev p a, ← ht₁, neg_smul]
    have hdir : a -ᵥ p ∈ (line[ℝ, p, q]).direction := hpa ▸ Submodule.smul_mem _ _ hab_dir
    simpa using AffineSubspace.vadd_mem_of_mem_direction hdir (left_mem_affineSpan_pair ℝ p q)
  have hb_mem : b ∈ line[ℝ, p, q] := by
    have hpb : b -ᵥ p = (-1 + -t₁) • (a -ᵥ b) := by
      have h1 : b -ᵥ p = (b -ᵥ a) + (a -ᵥ p) := (vsub_add_vsub_cancel b a p).symm
      have h2 : a -ᵥ p = (-t₁) • (a -ᵥ b) := by rw [← neg_vsub_eq_vsub_rev p a, ← ht₁, neg_smul]
      have h3 : b -ᵥ a = (-1 : ℝ) • (a -ᵥ b) := by rw [← neg_vsub_eq_vsub_rev a b, neg_one_smul]
      rw [h1, h2, h3, ← add_smul]
    have hdir : b -ᵥ p ∈ (line[ℝ, p, q]).direction := hpb ▸ Submodule.smul_mem _ _ hab_dir
    simpa using AffineSubspace.vadd_mem_of_mem_direction hdir (left_mem_affineSpan_pair ℝ p q)
  have hle2 : line[ℝ, a, b] ≤ line[ℝ, p, q] := by
    rw [affineSpan_le]
    rintro x (rfl | rfl)
    · exact ha_mem
    · exact hb_mem
  exact le_antisymm hle1 hle2

private lemma linesWithPointsFor_finset_subset_image (U : Finset ℝ²) :
    linesWithPointsFor 4 (U : Set ℝ²) ⊆
      (((U ×ˢ U).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])) : Set (AffineSubspace ℝ ℝ²)) := by
  intro L hL
  rcases hL.1 with ⟨p, hp, q, hq, _, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)

private lemma linesWithPointsFor_finite (U : Finset ℝ²) :
    (linesWithPointsFor 4 (U : Set ℝ²)).Finite :=
  ((U ×ˢ U).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).finite_toSet.subset
    (linesWithPointsFor_finset_subset_image U)

theorem main :
    ∀ U B : Finset ℝ²,
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
      (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
      ∃ V ⊆ U, ∃ W : ℝ² → Finset (AffineSubspace ℝ ℝ²),
        (∀ p ∈ V, (W p).card = 2 ∧
          ∀ L ∈ W p, p ∈ L ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ line[ℝ, a, b] = L) ∧
        (∀ p ∈ V, ∀ q ∈ V, p ≠ q → Disjoint (W p) (W q)) ∧
        (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤
          4096 * (linesWithPointsFor 4 (V : Set ℝ²)).ncard := by
  intro U B hcap2 h4dist
  have hW_exists : ∀ p : ℝ², ∃ S : Finset (AffineSubspace ℝ ℝ²),
      p ∈ U → S.card = 2 ∧ ∀ L ∈ S, p ∈ L ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ line[ℝ, a, b] = L := by
    intro p
    by_cases hp : p ∈ U
    · obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, _, _, _, _, hcd, hneL, hp1, hp2⟩ := h4dist p hp
      refine ⟨{line[ℝ, a, b], line[ℝ, c, d]}, fun _ => ⟨Finset.card_pair hneL, fun L hL => ?_⟩⟩
      rcases Finset.mem_insert.mp hL with rfl | hL'
      · exact ⟨hp1, a, ha, b, hb, hab, rfl⟩
      · rw [Finset.mem_singleton.mp hL']
        exact ⟨hp2, c, hc, d, hd, hcd, rfl⟩
    · exact ⟨∅, fun h => (hp h).elim⟩
  choose W hW using hW_exists
  let nbr : ℝ² → Finset ℝ² := fun p =>
    U.filter (fun q => q ≠ p ∧ ¬ Disjoint (W p) (W q))
  have hnbr_card : ∀ p ∈ U, (nbr p).card ≤ 2 := by
    intro p hpU
    have hsub : nbr p ⊆ (W p).biUnion (fun L => (U.filter (fun q => q ∈ L)).erase p) := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqU, hqp, hndisj⟩
      obtain ⟨L, hLp, hLq⟩ := Finset.not_disjoint_iff.mp hndisj
      refine Finset.mem_biUnion.mpr ⟨L, hLp, Finset.mem_erase.mpr ⟨hqp, Finset.mem_filter.mpr ⟨hqU, ?_⟩⟩⟩
      exact ((hW q hqU).2 L hLq).1
    have hterm : ∀ L ∈ W p, ((U.filter (fun q => q ∈ L)).erase p).card ≤ 1 := by
      intro L hL
      obtain ⟨hpL, a, ha, b, hb, hab, rfl⟩ := (hW p hpU).2 L hL
      have hle2 := hcap2 a ha b hb hab
      have hmem : p ∈ U.filter (fun q => q ∈ line[ℝ, a, b]) := Finset.mem_filter.mpr ⟨hpU, hpL⟩
      have hcard_er := Finset.card_erase_of_mem hmem
      omega
    calc (nbr p).card
        ≤ ((W p).biUnion (fun L => (U.filter (fun q => q ∈ L)).erase p)).card := Finset.card_le_card hsub
      _ ≤ ∑ L ∈ W p, ((U.filter (fun q => q ∈ L)).erase p).card := Finset.card_biUnion_le
      _ ≤ ∑ _L ∈ W p, 1 := Finset.sum_le_sum hterm
      _ = (W p).card := by simp
      _ = 2 := (hW p hpU).1
  let V : Finset ℝ² → Finset ℝ² := fun X => X.filter (fun p => ∀ q ∈ nbr p, q ∉ X)
  have hV_sub : ∀ X ∈ U.powerset, V X ⊆ U := fun X hX =>
    (Finset.filter_subset _ _).trans (Finset.mem_powerset.mp hX)
  have hV_disj : ∀ X ∈ U.powerset, ∀ p ∈ V X, ∀ q ∈ V X, p ≠ q → Disjoint (W p) (W q) := by
    intro X hX p hpV q hqV hpq
    by_contra hnd
    have hqX : q ∈ X := (Finset.mem_filter.mp hqV).1
    have hqU : q ∈ U := Finset.mem_powerset.mp hX hqX
    have hq_nbr : q ∈ nbr p := Finset.mem_filter.mpr ⟨hqU, hpq.symm, hnd⟩
    exact (Finset.mem_filter.mp hpV).2 q hq_nbr hqX
  let allL : Finset (AffineSubspace ℝ ℝ²) :=
    ((U ×ˢ U).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).filter
      (fun L => L ∈ linesWithPointsFor 4 (U : Set ℝ²))
  have hallL_card : allL.card = (linesWithPointsFor 4 (U : Set ℝ²)).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext L
    simp only [Finset.mem_coe, allL, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_coe.mp (linesWithPointsFor_finset_subset_image U h), h⟩⟩
  have hline_hits : ∀ L ∈ allL,
      2 ^ U.card ≤ 4096 * (U.powerset.filter (fun X => L ∈ linesWithPointsFor 4 (V X : Set ℝ²))).card := by
    intro L hL
    have hLU : L ∈ linesWithPointsFor 4 (U : Set ℝ²) := (Finset.mem_filter.mp hL).2
    let F : Finset ℝ² := U.filter (fun p => p ∈ L)
    have hF_card : F.card = 4 := by
      have h1 : ((F : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (U : Set ℝ²) := by
        ext x; simp [F, and_comm]
      rw [← Set.ncard_coe_finset, h1]
      exact hLU.2
    let N : Finset ℝ² := F.biUnion nbr
    have hN_card : N.card ≤ 8 := by
      calc N.card ≤ ∑ p ∈ F, (nbr p).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ F, 2 := Finset.sum_le_sum (fun p hp => hnbr_card p (Finset.mem_filter.mp hp).1)
        _ = 2 * F.card := by simp [mul_comm]
        _ = 8 := by omega
    have hFN_disj : Disjoint F N := by
      rw [Finset.disjoint_left]
      intro q hqF hqN
      rcases Finset.mem_biUnion.mp hqN with ⟨p, hpF, hq_nbr⟩
      rcases Finset.mem_filter.mp hq_nbr with ⟨hqU, hqp, hnd⟩
      obtain ⟨M, hMp, hMq⟩ := Finset.not_disjoint_iff.mp hnd
      have hpU : p ∈ U := (Finset.mem_filter.mp hpF).1
      have hpL : p ∈ L := (Finset.mem_filter.mp hpF).2
      have hqL : q ∈ L := (Finset.mem_filter.mp hqF).2
      obtain ⟨hpM, a, ha, b, hb, hab, rfl⟩ := (hW p hpU).2 M hMp
      have hqM : q ∈ line[ℝ, a, b] := ((hW q hqU).2 _ hMq).1
      rcases hLU.1 with ⟨u, _, v, _, huv, rfl⟩
      have hML : line[ℝ, a, b] = line[ℝ, u, v] := by
        have h1 := line_eq_of_mem_of_mem hab hqp.symm hpM hqM
        have h2 := line_eq_of_mem_of_mem huv hqp.symm hpL hqL
        exact h1.symm.trans h2
      have hle2 := hcap2 a ha b hb hab
      rw [hML] at hle2
      change F.card ≤ 2 at hle2
      omega
    have hFN_sub : F ∪ N ⊆ U := by
      refine Finset.union_subset (Finset.filter_subset _ _) ?_
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨_, _, hxn⟩
      exact (Finset.mem_filter.mp hxn).1
    let R : Finset ℝ² := U \ (F ∪ N)
    let f : Finset ℝ² → Finset ℝ² := fun Y => F ∪ Y
    have hf_inj : Set.InjOn f (R.powerset : Set (Finset ℝ²)) := by
      intro Y₁ hY₁ Y₂ hY₂ heq
      have hd₁ : Disjoint F Y₁ := Finset.disjoint_left.mpr fun x hxF hxY =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp hY₁) hxY)).2
          (Finset.mem_union_left _ hxF)
      have hd₂ : Disjoint F Y₂ := Finset.disjoint_left.mpr fun x hxF hxY =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_coe.mp hY₂) hxY)).2
          (Finset.mem_union_left _ hxF)
      change F ∪ Y₁ = F ∪ Y₂ at heq
      ext x
      constructor
      · intro hx
        have hmem : x ∈ F ∪ Y₂ := heq ▸ Finset.mem_union_right _ hx
        rcases Finset.mem_union.mp hmem with hxF | hx2
        · exact (Finset.disjoint_left.mp hd₁ hxF hx).elim
        · exact hx2
      · intro hx
        have hmem : x ∈ F ∪ Y₁ := heq.symm ▸ Finset.mem_union_right _ hx
        rcases Finset.mem_union.mp hmem with hxF | hx1
        · exact (Finset.disjoint_left.mp hd₂ hxF hx).elim
        · exact hx1
    have hf_maps : Set.MapsTo f (R.powerset : Set (Finset ℝ²))
        ((U.powerset.filter (fun X => L ∈ linesWithPointsFor 4 (V X : Set ℝ²))) : Set (Finset ℝ²)) := by
      intro Y hY
      have hYR : Y ⊆ R := Finset.mem_powerset.mp (Finset.mem_coe.mp hY)
      have hXU : F ∪ Y ⊆ U := Finset.union_subset (Finset.filter_subset _ _)
        (hYR.trans Finset.sdiff_subset)
      have hFV : F ⊆ V (F ∪ Y) := by
        intro p hpF
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hpF, fun q hq_nbr hqX => ?_⟩
        have hqN : q ∈ N := Finset.mem_biUnion.mpr ⟨p, hpF, hq_nbr⟩
        rcases Finset.mem_union.mp hqX with hqF | hqY
        · exact Finset.disjoint_left.mp hFN_disj hqF hqN
        · exact (Finset.mem_sdiff.mp (hYR hqY)).2 (Finset.mem_union_right _ hqN)
      have hLV : L ∈ linesWithPointsFor 4 (V (F ∪ Y) : Set ℝ²) := by
        have hLV_inter : (L : Set ℝ²) ∩ (V (F ∪ Y) : Set ℝ²) = (L : Set ℝ²) ∩ (U : Set ℝ²) := by
          apply Set.Subset.antisymm
          · exact Set.inter_subset_inter_right _ (Finset.coe_subset.mpr (hV_sub _ (Finset.mem_powerset.mpr hXU)))
          · intro x ⟨hxL, hxU⟩
            exact ⟨hxL, Finset.mem_coe.mpr (hFV (Finset.mem_filter.mpr ⟨hxU, hxL⟩))⟩
        rcases hLU.1 with ⟨p, hpU, q, hqU, hpq, hLeq⟩
        have hpV : p ∈ V (F ∪ Y) := hFV (Finset.mem_filter.mpr ⟨hpU, hLeq ▸ left_mem_affineSpan_pair ℝ p q⟩)
        have hqV : q ∈ V (F ∪ Y) := hFV (Finset.mem_filter.mpr ⟨hqU, hLeq ▸ right_mem_affineSpan_pair ℝ p q⟩)
        exact ⟨⟨p, hpV, q, hqV, hpq, hLeq⟩, by rw [hLV_inter]; exact hLU.2⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hXU, hLV⟩)
    have hcard_R : R.powerset.card ≤ (U.powerset.filter (fun X => L ∈ linesWithPointsFor 4 (V X : Set ℝ²))).card :=
      Finset.card_le_card_of_injOn f hf_maps hf_inj
    rw [Finset.card_powerset] at hcard_R
    have hFN_le : (F ∪ N).card ≤ 12 := by
      have := Finset.card_union_le F N
      omega
    have hR_card : R.card + (F ∪ N).card = U.card := by
      rw [Finset.card_sdiff_add_card_eq_card hFN_sub]
    have hpow_le : 2 ^ U.card ≤ 4096 * 2 ^ R.card := by
      have h1 : U.card ≤ 12 + R.card := by omega
      calc 2 ^ U.card ≤ 2 ^ (12 + R.card) := Nat.pow_le_pow_right (by decide) h1
        _ = 4096 * 2 ^ R.card := by rw [pow_add]; norm_num
    exact hpow_le.trans (Nat.mul_le_mul_left 4096 hcard_R)
  have hsum_le :
      U.powerset.card * allL.card ≤
        4096 * ∑ X ∈ U.powerset, (allL.filter (fun L => L ∈ linesWithPointsFor 4 (V X : Set ℝ²))).card := by
    have hcomm : ∑ L ∈ allL, (U.powerset.filter (fun X => L ∈ linesWithPointsFor 4 (V X : Set ℝ²))).card =
        ∑ X ∈ U.powerset, (allL.filter (fun L => L ∈ linesWithPointsFor 4 (V X : Set ℝ²))).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    calc U.powerset.card * allL.card
        = ∑ _L ∈ allL, 2 ^ U.card := by simp [Finset.card_powerset, mul_comm]
      _ ≤ ∑ L ∈ allL, 4096 * (U.powerset.filter (fun X => L ∈ linesWithPointsFor 4 (V X : Set ℝ²))).card :=
          Finset.sum_le_sum hline_hits
      _ = 4096 * ∑ L ∈ allL, (U.powerset.filter (fun X => L ∈ linesWithPointsFor 4 (V X : Set ℝ²))).card := by
          rw [← Finset.mul_sum]
      _ = 4096 * ∑ X ∈ U.powerset, (allL.filter (fun L => L ∈ linesWithPointsFor 4 (V X : Set ℝ²))).card := by
          rw [hcomm]
  have hex : ∃ X ∈ U.powerset,
      allL.card ≤ 4096 * (allL.filter (fun L => L ∈ linesWithPointsFor 4 (V X : Set ℝ²))).card := by
    by_contra hno
    push Not at hno
    have hne : U.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset U⟩
    have hlt : ∑ X ∈ U.powerset, 4096 * (allL.filter (fun L => L ∈ linesWithPointsFor 4 (V X : Set ℝ²))).card <
        ∑ _X ∈ U.powerset, allL.card := Finset.sum_lt_sum_of_nonempty hne hno
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hlt
    omega
  obtain ⟨X, hX, hXcard⟩ := hex
  refine ⟨V X, hV_sub X hX, W, fun p hp => hW p (hV_sub X hX hp), hV_disj X hX, ?_⟩
  rw [← hallL_card]
  have hsub_V : ((allL.filter (fun L => L ∈ linesWithPointsFor 4 (V X : Set ℝ²)) : Finset _) : Set _) ⊆
      linesWithPointsFor 4 (V X : Set ℝ²) := by
    intro L hL
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hL)).2
  have hle_nc : (allL.filter (fun L => L ∈ linesWithPointsFor 4 (V X : Set ℝ²))).card ≤
      (linesWithPointsFor 4 (V X : Set ℝ²)).ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub_V (linesWithPointsFor_finite (V X))
  exact hXcard.trans (Nat.mul_le_mul_left 4096 hle_nc)

end OMA101Thin4096

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R2.H1 :=
  OMA101Thin4096.main
