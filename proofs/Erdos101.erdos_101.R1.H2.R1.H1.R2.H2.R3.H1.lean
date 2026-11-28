import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3
import Mathlib

/-!
# Proofs of `H1` and `H2` for `Erdos101.erdos_101.R1.H2.R1.H1.R2.H2.R3`
Five-coloring rainbow quadruple averaging (`3125×`) and 5-partite linear part-size forcing.
Credit: @DPS0340
-/

namespace ScratchR1H2R1H1R2H2R3

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

private def QRel5 (Z : Finset ℝ²) (u v : ℝ² × ℝ²) : Prop :=
  ∃ z ∈ Z, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
    line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
    z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]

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

private lemma quad_deg_le_sixteen {S Z : Finset ℝ²} (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (hZS : Z ⊆ S) (v : ℝ² × ℝ²) :
    ((S ×ˢ S).filter (fun u => QRel5 Z u v)).card ≤ 16 * S.card := by
  let cover := S.biUnion (fun z =>
    (S.filter (fun p => p ∈ line[ℝ, v.1, z])) ×ˢ (S.filter (fun p => p ∈ line[ℝ, v.2, z])))
  have hsub : (S ×ˢ S).filter (fun u => QRel5 Z u v) ⊆ cover := by
    intro u hu
    obtain ⟨huP, z, hzZ, _, _, _, hzv1, _, hzv2, _, hzL1, hzL2⟩ := Finset.mem_filter.mp hu
    obtain ⟨hu1S, hu2S⟩ := Finset.mem_product.mp huP
    refine Finset.mem_biUnion.mpr ⟨z, hZS hzZ, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · have hline : line[ℝ, v.1, z] = line[ℝ, u.1, v.1] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair _ _ _) hzL1 hzv1.symm
      exact Finset.mem_filter.mpr ⟨hu1S, hline ▸ left_mem_affineSpan_pair _ _ _⟩
    · have hline : line[ℝ, v.2, z] = line[ℝ, u.2, v.2] :=
        affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair _ _ _) hzL2 hzv2.symm
      exact Finset.mem_filter.mpr ⟨hu2S, hline ▸ left_mem_affineSpan_pair _ _ _⟩
  calc ((S ×ˢ S).filter (fun u => QRel5 Z u v)).card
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

private lemma five_distinct_of_QRel5 {u v : ℝ² × ℝ²} {z : ℝ²}
    (hu1v1 : u.1 ≠ v.1) (hu2v2 : u.2 ≠ v.2)
    (hzu1 : z ≠ u.1) (hzv1 : z ≠ v.1) (hzu2 : z ≠ u.2) (hzv2 : z ≠ v.2)
    (hLne : line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2])
    (hzL1 : z ∈ line[ℝ, u.1, v.1]) (hzL2 : z ∈ line[ℝ, u.2, v.2]) :
    Function.Injective ![u.1, v.1, u.2, v.2, z] := by
  have hline_eq : ∀ {a b : ℝ²}, a ∈ line[ℝ, u.1, v.1] → a ∈ line[ℝ, u.2, v.2] → z ≠ a → False := by
    intro a _ ha1 ha2 hza
    have h1 : line[ℝ, a, z] = line[ℝ, u.1, v.1] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne ha1 hzL1 hza.symm
    have h2 : line[ℝ, a, z] = line[ℝ, u.2, v.2] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne ha2 hzL2 hza.symm
    exact hLne (h1.symm.trans h2)
  have hu1u2 : u.1 ≠ u.2 := fun h => hline_eq (b := u.1) (left_mem_affineSpan_pair _ _ _)
    (h ▸ left_mem_affineSpan_pair _ _ _) hzu1
  have hu1v2 : u.1 ≠ v.2 := fun h => hline_eq (b := u.1) (left_mem_affineSpan_pair _ _ _)
    (h ▸ right_mem_affineSpan_pair _ _ _) hzu1
  have hv1u2 : v.1 ≠ u.2 := fun h => hline_eq (b := v.1) (right_mem_affineSpan_pair _ _ _)
    (h ▸ left_mem_affineSpan_pair _ _ _) hzv1
  have hv1v2 : v.1 ≠ v.2 := fun h => hline_eq (b := v.1) (right_mem_affineSpan_pair _ _ _)
    (h ▸ right_mem_affineSpan_pair _ _ _) hzv1
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
  all_goals first
    | rfl
    | exact absurd hij hu1v1
    | exact absurd hij.symm hu1v1
    | exact absurd hij hu2v2
    | exact absurd hij.symm hu2v2
    | exact absurd hij hzu1
    | exact absurd hij.symm hzu1
    | exact absurd hij hzv1
    | exact absurd hij.symm hzv1
    | exact absurd hij hzu2
    | exact absurd hij.symm hzu2
    | exact absurd hij hzv2
    | exact absurd hij.symm hzv2
    | exact absurd hij hu1u2
    | exact absurd hij.symm hu1u2
    | exact absurd hij hu1v2
    | exact absurd hij.symm hu1v2
    | exact absurd hij hv1u2
    | exact absurd hij.symm hv1u2
    | exact absurd hij hv1v2
    | exact absurd hij.symm hv1v2

theorem h1 :
    ∀ S : Finset ℝ², ∀ Good : Finset (ℝ² × ℝ²), Good ⊆ S ×ˢ S →
      ∃ A B C D Z : Finset ℝ²,
        A ⊆ S ∧ B ⊆ S ∧ C ⊆ S ∧ D ⊆ S ∧ Z ⊆ S ∧
        Pairwise (Function.onFun Disjoint ![A, B, C, D, Z]) ∧
        (∑ v ∈ Good, ((S ×ˢ S).filter (fun u => QRel5 S u v)).card) ≤
          3125 * (∑ v ∈ Good.filter (fun v => v.1 ∈ B ∧ v.2 ∈ D),
            ((A ×ˢ C).filter (fun u => QRel5 Z u v)).card) := by
  intro S Good hGood
  let E := (Good ×ˢ (S ×ˢ S)).filter (fun p => QRel5 S p.2 p.1)
  have hEcard : E.card = ∑ v ∈ Good, ((S ×ˢ S).filter (fun u => QRel5 S u v)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
  let Col := S → Fin 5
  have hCol_ne : (Finset.univ : Finset Col).Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  let cls (c : Col) (k : Fin 5) : Finset ℝ² :=
    S.attach.filter (fun x => c x = k) |>.image Subtype.val
  let rbCount (c : Col) : ℕ :=
    (Good.filter (fun v => v.1 ∈ cls c 1 ∧ v.2 ∈ cls c 3) ×ˢ
      (cls c 0 ×ˢ cls c 2)).filter (fun p => QRel5 (cls c 4) p.2 p.1) |>.card
  have hrbEq : ∀ c : Col, rbCount c =
      ∑ v ∈ Good.filter (fun v => v.1 ∈ cls c 1 ∧ v.2 ∈ cls c 3),
        ((cls c 0 ×ˢ cls c 2).filter (fun u => QRel5 (cls c 4) u v)).card := by
    intro c
    simp only [rbCount]
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun v _ => by rw [Finset.card_filter]
  let wit : ∀ p ∈ E, Fin 5 ↪ S := fun p hp => by
    have hmem := Finset.mem_filter.mp hp
    have hP := Finset.mem_product.mp hmem.1
    have hvS := Finset.mem_product.mp (hGood hP.1)
    have huS := Finset.mem_product.mp hP.2
    have hQ := hmem.2
    let z := Classical.choose hQ
    have hz := Classical.choose_spec hQ
    refine ⟨![⟨p.2.1, huS.1⟩, ⟨p.1.1, hvS.1⟩, ⟨p.2.2, huS.2⟩, ⟨p.1.2, hvS.2⟩, ⟨z, hz.1⟩], ?_⟩
    intro i j hij
    have hval := congrArg Subtype.val hij
    have hinj := five_distinct_of_QRel5 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.1
      hz.2.2.2.2.2.1 hz.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2.2.2
    apply hinj
    fin_cases i <;> fin_cases j <;> dsimp only at hval ⊢ <;> exact hval
  let goodPair (c : Col) (p : (ℝ² × ℝ²) × (ℝ² × ℝ²)) : Prop :=
    ∃ hp : p ∈ E, ∀ i : Fin 5, c (wit p hp i) = i
  have hgood_sub : ∀ c : Col, (E.filter (goodPair c)).card ≤ rbCount c := by
    intro c
    refine Finset.card_le_card ?_
    intro p hp
    obtain ⟨hpE, hpE', hc⟩ := Finset.mem_filter.mp hp
    have hmem := Finset.mem_filter.mp hpE
    have hP := Finset.mem_product.mp hmem.1
    have hQ := hmem.2
    let z := Classical.choose hQ
    have hz := Classical.choose_spec hQ
    have hcls : ∀ (x : ℝ²) (hx : x ∈ S) (k : Fin 5), c ⟨x, hx⟩ = k → x ∈ cls c k := by
      intro x hx k hcx
      exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hcx⟩, rfl⟩
    have hc0 : p.2.1 ∈ cls c 0 := hcls p.2.1 _ 0 (hc 0)
    have hc1 : p.1.1 ∈ cls c 1 := hcls p.1.1 _ 1 (hc 1)
    have hc2 : p.2.2 ∈ cls c 2 := hcls p.2.2 _ 2 (hc 2)
    have hc3 : p.1.2 ∈ cls c 3 := hcls p.1.2 _ 3 (hc 3)
    have hc4 : z ∈ cls c 4 := hcls z _ 4 (hc 4)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hP.1, hc1, hc3⟩, Finset.mem_product.mpr ⟨hc0, hc2⟩⟩, ?_⟩
    exact ⟨z, hc4, hz.2⟩
  have hper_p : ∀ p ∈ E, Fintype.card Col ≤ 3125 * (Finset.univ.filter (fun c : Col => goodPair c p)).card := by
    intro p hp
    let w := wit p hp
    let paint : Col → Col := fun c x =>
      if h : ∃ i : Fin 5, w i = x then Classical.choose h else c x
    have hpainted : ∀ c i, paint c (w i) = i := by
      intro c i
      have h : ∃ j : Fin 5, w j = w i := ⟨i, rfl⟩
      change (if h' : ∃ j : Fin 5, w j = w i then Classical.choose h' else c (w i)) = i
      rw [dif_pos h]
      exact w.injective (Classical.choose_spec h)
    let encode : Col → Col × (Fin 5 → Fin 5) := fun c => (paint c, fun i => c (w i))
    have hinj : Function.Injective encode := by
      intro c₁ c₂ heq
      have hp1 : paint c₁ = paint c₂ := congrArg Prod.fst heq
      have hp2 : (fun i => c₁ (w i)) = (fun i => c₂ (w i)) := congrArg Prod.snd heq
      funext x
      by_cases hx : ∃ i : Fin 5, w i = x
      · obtain ⟨i, rfl⟩ := hx
        exact congrFun hp2 i
      · have hfx := congrFun hp1 x
        simp only [paint, dif_neg hx] at hfx
        exact hfx
    have himg : Finset.univ.image encode ⊆
        (Finset.univ.filter (fun c : Col => goodPair c p)) ×ˢ (Finset.univ : Finset (Fin 5 → Fin 5)) := by
      intro q hq
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, ?_⟩, Finset.mem_univ _⟩
      intro i
      exact hpainted c i
    have hle := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Finset.card_product, Finset.card_univ] at hle
    have h55 : Fintype.card (Fin 5 → Fin 5) = 3125 := by
      rw [Fintype.card_fun, Fintype.card_fin]; norm_num
    rw [h55] at hle
    linarith
  have hsum_le : Fintype.card Col * E.card ≤ 3125 * ∑ c : Col, rbCount c := by
    calc Fintype.card Col * E.card
        = ∑ _p ∈ E, Fintype.card Col := by simp [mul_comm]
      _ ≤ ∑ p ∈ E, 3125 * (Finset.univ.filter (fun c : Col => goodPair c p)).card :=
          Finset.sum_le_sum fun p hp => hper_p p hp
      _ = 3125 * ∑ p ∈ E, (Finset.univ.filter (fun c : Col => goodPair c p)).card := by
          rw [Finset.mul_sum]
      _ = 3125 * ∑ c : Col, (E.filter (goodPair c)).card := by
          congr 1
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ => by
            split_ifs <;> rfl
      _ ≤ 3125 * ∑ c : Col, rbCount c :=
          Nat.mul_le_mul_left 3125 (Finset.sum_le_sum fun c _ => hgood_sub c)
  have hex : ∃ c : Col, E.card ≤ 3125 * rbCount c := by
    by_contra hall
    push Not at hall
    have hlt : 3125 * ∑ c : Col, rbCount c < Fintype.card Col * E.card := by
      calc 3125 * ∑ c : Col, rbCount c
          = ∑ c : Col, 3125 * rbCount c := by rw [Finset.mul_sum]
        _ < ∑ _c ∈ (Finset.univ : Finset Col), E.card :=
            Finset.sum_lt_sum_of_nonempty hCol_ne (fun c _ => hall c)
        _ = Fintype.card Col * E.card := by simp
    omega
  obtain ⟨c, hc⟩ := hex
  have hcls_sub : ∀ k, cls c k ⊆ S := by
    intro k x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.2
  have hcls_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (cls c i) (cls c j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨⟨x1, hx1⟩, hf1, rfl⟩ := Finset.mem_image.mp hxi
    obtain ⟨⟨x2, hx2⟩, hf2, hxeq⟩ := Finset.mem_image.mp hxj
    dsimp only at hxeq
    subst hxeq
    have h1 : c ⟨x2, hx1⟩ = i := (Finset.mem_filter.mp hf1).2
    have h2 : c ⟨x2, hx2⟩ = j := (Finset.mem_filter.mp hf2).2
    exact hij (h1.symm.trans h2)
  refine ⟨cls c 0, cls c 1, cls c 2, cls c 3, cls c 4,
    hcls_sub 0, hcls_sub 1, hcls_sub 2, hcls_sub 3, hcls_sub 4, ?_, ?_⟩
  · have hvec : ∀ k : Fin 5, ![cls c 0, cls c 1, cls c 2, cls c 3, cls c 4] k = cls c k := by
      intro k; fin_cases k <;> rfl
    intro i j hij
    change Disjoint (![cls c 0, cls c 1, cls c 2, cls c 3, cls c 4] i)
      (![cls c 0, cls c 1, cls c 2, cls c 3, cls c 4] j)
    rw [hvec i, hvec j]
    exact hcls_disj i j hij
  · have hfinal : E.card ≤ 3125 * rbCount c := hc
    rw [hEcard, hrbEq c] at hfinal
    exact hfinal

theorem h2 :
    ∀ n : ℕ, ∀ c : ℝ, 0 < c →
      ∀ S A B C D Z : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
        A ⊆ S → B ⊆ S → C ⊆ S → D ⊆ S → Z ⊆ S →
        ∀ Good : Finset (ℝ² × ℝ²), Good ⊆ B ×ˢ D →
          c * (n : ℝ) ^ 3 ≤ ((∑ v ∈ Good, ((A ×ˢ C).filter (fun u => QRel5 Z u v)).card : ℕ) : ℝ) →
          (c / 16) * (n : ℝ) ≤ (A.card : ℝ) ∧ (c / 16) * (n : ℝ) ≤ (B.card : ℝ) ∧
          (c / 16) * (n : ℝ) ≤ (C.card : ℝ) ∧ (c / 16) * (n : ℝ) ≤ (D.card : ℝ) ∧
          (c / 16) * (n : ℝ) ≤ (Z.card : ℝ) := by
  intro n c hc S A B C D Z hSn hcap hAS hBS hCS hDS hZS Good hGood hsum
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  let N := ∑ v ∈ Good, ((A ×ˢ C).filter (fun u => QRel5 Z u v)).card
  have hNge : c * (n : ℝ) ^ 3 ≤ (N : ℝ) := hsum
  have hQsym : ∀ u v, QRel5 Z u v → QRel5 Z v u := by
    rintro u v ⟨z, hz, h1, h2, h3, h4, h5, h6, hne, hl1, hl2⟩
    have hL1 : line[ℝ, v.1, u.1] = line[ℝ, u.1, v.1] := by simp [Set.pair_comm]
    have hL2 : line[ℝ, v.2, u.2] = line[ℝ, u.2, v.2] := by simp [Set.pair_comm]
    exact ⟨z, hz, h1.symm, h2.symm, h4, h3, h6, h5, by rw [hL1, hL2]; exact hne,
      by rwa [hL1], by rwa [hL2]⟩
  have hN_BD : N ≤ Good.card * (16 * n) := by
    calc N ≤ ∑ _v ∈ Good, (16 * n) := by
            refine Finset.sum_le_sum fun v _ => ?_
            have hsub : (A ×ˢ C).filter (fun u => QRel5 Z u v) ⊆
                (S ×ˢ S).filter (fun u => QRel5 Z u v) := by
              intro u hu
              obtain ⟨huP, hq⟩ := Finset.mem_filter.mp hu
              obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp huP
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hAS hu1, hCS hu2⟩, hq⟩
            exact le_trans (le_trans (Finset.card_le_card hsub) (quad_deg_le_sixteen hcap hZS v))
              (Nat.mul_le_mul_left 16 hSn)
      _ = Good.card * (16 * n) := by simp
  have hG_le : Good.card ≤ B.card * D.card := by
    simpa [Finset.card_product] using Finset.card_le_card hGood
  have hB_le : B.card ≤ n := le_trans (Finset.card_le_card hBS) hSn
  have hD_le : D.card ≤ n := le_trans (Finset.card_le_card hDS) hSn
  have hA_le : A.card ≤ n := le_trans (Finset.card_le_card hAS) hSn
  have hC_le : C.card ≤ n := le_trans (Finset.card_le_card hCS) hSn
  have hN_AC : N ≤ (A.card * C.card) * (16 * n) := by
    have hswap : N = ∑ u ∈ A ×ˢ C, (Good.filter (fun v => QRel5 Z u v)).card := by
      simp only [N, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc ∑ u ∈ A ×ˢ C, (Good.filter (fun v => QRel5 Z u v)).card
        ≤ ∑ _u ∈ A ×ˢ C, (16 * n) := by
          refine Finset.sum_le_sum fun u _ => ?_
          have hsub : Good.filter (fun v => QRel5 Z u v) ⊆
              (S ×ˢ S).filter (fun v => QRel5 Z v u) := by
            intro v hv
            obtain ⟨hvG, hq⟩ := Finset.mem_filter.mp hv
            obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp (hGood hvG)
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hBS hv1, hDS hv2⟩, hQsym u v hq⟩
          exact le_trans (le_trans (Finset.card_le_card hsub) (quad_deg_le_sixteen hcap hZS u))
            (Nat.mul_le_mul_left 16 hSn)
      _ = (A.card * C.card) * (16 * n) := by simp [Finset.card_product]
  have hN_Z : N ≤ 16 * Z.card * n ^ 2 := by
    let P := (Good ×ˢ (A ×ˢ C)).filter (fun p => QRel5 Z p.2 p.1)
    have hPcard : P.card = N := by
      simp only [P, N, Finset.card_filter, Finset.sum_product]
    let cover := (Z ×ˢ (A ×ˢ C)).biUnion (fun zu =>
      ((S.filter (fun p => p ∈ line[ℝ, zu.2.1, zu.1])) ×ˢ
        (S.filter (fun p => p ∈ line[ℝ, zu.2.2, zu.1]))).image (fun v => (v, zu.2)))
    have hsub : P ⊆ cover := by
      intro p hp
      obtain ⟨hpP, z, hzZ, _, _, hzu1, _, hzu2, _, _, hzL1, hzL2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hvG, huAC⟩ := Finset.mem_product.mp hpP
      obtain ⟨hv1B, hv2D⟩ := Finset.mem_product.mp (hGood hvG)
      have hv1L : p.1.1 ∈ line[ℝ, p.2.1, z] := by
        have hline : line[ℝ, p.2.1, z] = line[ℝ, p.2.1, p.1.1] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) hzL1 hzu1.symm
        rw [hline]; exact right_mem_affineSpan_pair _ _ _
      have hv2L : p.1.2 ∈ line[ℝ, p.2.2, z] := by
        have hline : line[ℝ, p.2.2, z] = line[ℝ, p.2.2, p.1.2] :=
          affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) hzL2 hzu2.symm
        rw [hline]; exact right_mem_affineSpan_pair _ _ _
      refine Finset.mem_biUnion.mpr ⟨(z, p.2), Finset.mem_product.mpr ⟨hzZ, huAC⟩,
        Finset.mem_image.mpr ⟨p.1, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hBS hv1B, hv1L⟩, Finset.mem_filter.mpr ⟨hDS hv2D, hv2L⟩⟩, rfl⟩⟩
    rw [← hPcard]
    calc P.card ≤ cover.card := Finset.card_le_card hsub
      _ ≤ ∑ zu ∈ Z ×ˢ (A ×ˢ C),
            (((S.filter (fun p => p ∈ line[ℝ, zu.2.1, zu.1])) ×ˢ
              (S.filter (fun p => p ∈ line[ℝ, zu.2.2, zu.1]))).image (fun v => (v, zu.2))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _zu ∈ Z ×ˢ (A ×ˢ C), 16 := by
          refine Finset.sum_le_sum fun zu _ => ?_
          refine le_trans Finset.card_image_le ?_
          rw [Finset.card_product]
          have h1 := line_card_le_four hcap zu.2.1 zu.1
          have h2 := line_card_le_four hcap zu.2.2 zu.1
          nlinarith
      _ = Z.card * (A.card * C.card) * 16 := by simp [Finset.card_product]
      _ ≤ Z.card * (n * n) * 16 := by
          have hACn : A.card * C.card ≤ n * n := Nat.mul_le_mul hA_le hC_le
          exact Nat.mul_le_mul_right 16 (Nat.mul_le_mul_left Z.card hACn)
      _ = 16 * Z.card * n ^ 2 := by ring
  have h16A : (N : ℝ) ≤ 16 * (A.card : ℝ) * (n : ℝ) ^ 2 := by
    have hnat : N ≤ 16 * A.card * n ^ 2 := by
      calc N ≤ (A.card * C.card) * (16 * n) := hN_AC
        _ ≤ (A.card * n) * (16 * n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC_le)
        _ = 16 * A.card * n ^ 2 := by ring
    exact_mod_cast hnat
  have h16B : (N : ℝ) ≤ 16 * (B.card : ℝ) * (n : ℝ) ^ 2 := by
    have hnat : N ≤ 16 * B.card * n ^ 2 := by
      calc N ≤ Good.card * (16 * n) := hN_BD
        _ ≤ (B.card * D.card) * (16 * n) := Nat.mul_le_mul_right _ hG_le
        _ ≤ (B.card * n) * (16 * n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hD_le)
        _ = 16 * B.card * n ^ 2 := by ring
    exact_mod_cast hnat
  have h16C : (N : ℝ) ≤ 16 * (C.card : ℝ) * (n : ℝ) ^ 2 := by
    have hnat : N ≤ 16 * C.card * n ^ 2 := by
      calc N ≤ (A.card * C.card) * (16 * n) := hN_AC
        _ ≤ (n * C.card) * (16 * n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA_le)
        _ = 16 * C.card * n ^ 2 := by ring
    exact_mod_cast hnat
  have h16D : (N : ℝ) ≤ 16 * (D.card : ℝ) * (n : ℝ) ^ 2 := by
    have hnat : N ≤ 16 * D.card * n ^ 2 := by
      calc N ≤ Good.card * (16 * n) := hN_BD
        _ ≤ (B.card * D.card) * (16 * n) := Nat.mul_le_mul_right _ hG_le
        _ ≤ (n * D.card) * (16 * n) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hB_le)
        _ = 16 * D.card * n ^ 2 := by ring
    exact_mod_cast hnat
  have h16Z : (N : ℝ) ≤ 16 * (Z.card : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hN_Z
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

end ScratchR1H2R1H1R2H2R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3.H1 := ScratchR1H2R1H1R2H2R3.h1
