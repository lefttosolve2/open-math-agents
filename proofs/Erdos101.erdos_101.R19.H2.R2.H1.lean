import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2

/-!
# Proof of Erdos101.erdos_101.R19.H2.R2.H1

Tripartite rainbow and focal-vertex link extraction for dense 3-uniform hypergraphs via
averaging over all 3-colorings `f : S → Fin 3`.
-/

open Finset EuclideanGeometry
open scoped Classical

namespace OMA.Erdos101R19H2R2H1

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  decide +revert

/-- Count of functions `f : α → Fin 3` taking prescribed values at three distinct points. -/
private lemma card_filter_three {α : Type*} [Fintype α] [DecidableEq α]
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (i j k : Fin 3) :
    (Finset.univ.filter (fun f : α → Fin 3 => f a = i ∧ f b = j ∧ f c = k)).card =
      3 ^ (Fintype.card α - 3) := by
  let rest : Finset α := Finset.univ.filter (fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c)
  have hrest_card : rest.card = Fintype.card α - 3 := by
    have h3 : ({a, b, c} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    have hEq : rest = Finset.univ \ ({a, b, c} : Finset α) := by
      ext x
      simp [rest]
    rw [hEq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h3]
  let e : { f : α → Fin 3 // f a = i ∧ f b = j ∧ f c = k } ≃ (rest → Fin 3) :=
    { toFun := fun f x => f.1 x.1
      invFun := fun g =>
        ⟨fun x =>
          if hxa : x = a then i
          else if hxb : x = b then j
          else if hxc : x = c then k
          else g ⟨x, by simp [rest, hxa, hxb, hxc]⟩,
         by
           refine ⟨by simp, ?_, ?_⟩
           · simp [hab.symm]
           · simp [hac.symm, hbc.symm]⟩
      left_inv := by
        rintro ⟨f, hfa, hfb, hfc⟩
        apply Subtype.ext
        funext x
        by_cases hxa : x = a
        · subst hxa; simp [hfa]
        · by_cases hxb : x = b
          · subst hxb; simp [hxa, hfb]
          · by_cases hxc : x = c
            · subst hxc; simp [hxa, hxb, hfc]
            · simp [hxa, hxb, hxc]
      right_inv := by
        intro g
        funext ⟨x, hx⟩
        have hx' : x ≠ a ∧ x ≠ b ∧ x ≠ c := by simpa [rest] using hx
        simp [hx'.1, hx'.2.1, hx'.2.2] }
  have hcard1 :
      (Finset.univ.filter (fun f : α → Fin 3 => f a = i ∧ f b = j ∧ f c = k)).card =
        Fintype.card { f : α → Fin 3 // f a = i ∧ f b = j ∧ f c = k } := by
    rw [Fintype.card_subtype]
  rw [hcard1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, hrest_card]

/-- Count of functions `f : α → Fin 3` mapping three distinct points to a permutation of `0, 1, 2`. -/
private lemma card_rainbow_colorings {α : Type*} [Fintype α] [DecidableEq α]
    (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Finset.univ.filter (fun f : α → Fin 3 =>
      f a ≠ f b ∧ f a ≠ f c ∧ f b ≠ f c)).card =
      6 * 3 ^ (Fintype.card α - 3) := by
  let P (i j k : Fin 3) : Finset (α → Fin 3) :=
    Finset.univ.filter (fun f : α → Fin 3 => f a = i ∧ f b = j ∧ f c = k)
  let perms : Finset (Fin 3 × Fin 3 × Fin 3) :=
    {(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)}
  have hEq :
      Finset.univ.filter (fun f : α → Fin 3 => f a ≠ f b ∧ f a ≠ f c ∧ f b ≠ f c) =
        perms.biUnion (fun p => P p.1 p.2.1 p.2.2) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, P, perms,
      Finset.mem_insert, Finset.mem_singleton, Prod.exists]
    constructor
    · intro ⟨h1, h2, h3⟩
      refine ⟨f a, f b, f c, ?_, rfl, rfl, rfl⟩
      rcases fin3_cases (f a) with hfa | hfa | hfa <;>
      rcases fin3_cases (f b) with hfb | hfb | hfb <;>
      rcases fin3_cases (f c) with hfc | hfc | hfc <;> simp_all
    · rintro ⟨i, j, k, hp, hfa, hfb, hfc⟩
      rw [hfa, hfb, hfc]
      rcases hp with h | h | h | h | h | h <;> cases h <;> decide
  have hdisj : Set.PairwiseDisjoint (perms : Set (Fin 3 × Fin 3 × Fin 3))
      (fun p => P p.1 p.2.1 p.2.2) := by
    intro p1 _ p2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro f hf1 hf2
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
    apply hne
    ext <;> simp [← hf1.1, ← hf1.2.1, ← hf1.2.2, hf2.1, hf2.2.1, hf2.2.2]
  rw [hEq, Finset.card_biUnion hdisj]
  have hsum : ∀ p ∈ perms, (P p.1 p.2.1 p.2.2).card = 3 ^ (Fintype.card α - 3) := by
    intro p _
    exact card_filter_three a b c hab hac hbc p.1 p.2.1 p.2.2
  rw [Finset.sum_congr rfl hsum, Finset.sum_const]
  have hperms_card : perms.card = 6 := by decide
  rw [hperms_card, smul_eq_mul]

/-- Color class `i` of a 3-coloring `f : S → Fin 3`. -/
private def colClass {α : Type*} [DecidableEq α] (S : Finset α)
    (f : S → Fin 3) (i : Fin 3) : Finset α :=
  S.filter (fun x => ∃ hx : x ∈ S, f ⟨x, hx⟩ = i)

private lemma colClass_subset {α : Type*} [DecidableEq α] (S : Finset α)
    (f : S → Fin 3) (i : Fin 3) : colClass S f i ⊆ S :=
  Finset.filter_subset _ _

private lemma colClass_disjoint {α : Type*} [DecidableEq α] (S : Finset α)
    (f : S → Fin 3) {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (colClass S f i) (colClass S f j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  obtain ⟨_, hx, hfi⟩ := Finset.mem_filter.mp hxi
  obtain ⟨_, _, hfj⟩ := Finset.mem_filter.mp hxj
  exact hij (hfi.symm.trans hfj)

/-- For a fixed 3-element subset `t ⊆ S`, counting ordered rainbow triples `(x, y, z)` forming `t`
equals 1 if `f` is rainbow on `t`, and 0 otherwise. -/
private lemma card_ordered_for_triple {α : Type*} [DecidableEq α] (S : Finset α)
    (f : S → Fin 3) {t : Finset α} (ht : t ∈ S.powersetCard 3) :
    (((colClass S f 0 ×ˢ (colClass S f 1 ×ˢ colClass S f 2)).filter
      (fun p => ({p.1, p.2.1, p.2.2} : Finset α) = t)).card) =
    if (∃ x ∈ t, x ∈ colClass S f 0) ∧ (∃ y ∈ t, y ∈ colClass S f 1) ∧
       (∃ z ∈ t, z ∈ colClass S f 2) then 1 else 0 := by
  obtain ⟨htS, ht3⟩ := Finset.mem_powersetCard.mp ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht3
  split_ifs with h
  · obtain ⟨⟨x0, hx0t, hx0c⟩, ⟨y0, hy0t, hy0c⟩, ⟨z0, hz0t, hz0c⟩⟩ := h
    have hxy : x0 ≠ y0 := fun heq =>
      Finset.disjoint_left.mp (colClass_disjoint S f (by decide : (0 : Fin 3) ≠ 1)) hx0c (heq ▸ hy0c)
    have hxz : x0 ≠ z0 := fun heq =>
      Finset.disjoint_left.mp (colClass_disjoint S f (by decide : (0 : Fin 3) ≠ 2)) hx0c (heq ▸ hz0c)
    have hyz : y0 ≠ z0 := fun heq =>
      Finset.disjoint_left.mp (colClass_disjoint S f (by decide : (1 : Fin 3) ≠ 2)) hy0c (heq ▸ hz0c)
    have hset_eq : ({x0, y0, z0} : Finset α) = {a, b, c} := by
      apply Finset.eq_of_subset_of_card_le
      · intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
            Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton,
            Finset.card_insert_of_notMem (by simp [hxy, hxz]),
            Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    have hsing :
        (colClass S f 0 ×ˢ (colClass S f 1 ×ˢ colClass S f 2)).filter
          (fun p => ({p.1, p.2.1, p.2.2} : Finset α) = {a, b, c}) = {(x0, y0, z0)} := by
      ext ⟨x, y, z⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy, hz⟩, hxyz⟩
        have hsub : {x, y, z} = {x0, y0, z0} := hxyz.trans hset_eq.symm
        have hx_in : x ∈ ({x0, y0, z0} : Finset α) := hsub ▸ (by simp)
        have hy_in : y ∈ ({x0, y0, z0} : Finset α) := hsub ▸ (by simp)
        have hz_in : z ∈ ({x0, y0, z0} : Finset α) := hsub ▸ (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in hy_in hz_in
        refine ⟨?_, ?_, ?_⟩
        · rcases hx_in with rfl | rfl | rfl
          · rfl
          · exact False.elim (Finset.disjoint_left.mp (colClass_disjoint S f (by decide : (0 : Fin 3) ≠ 1)) hx hy0c)
          · exact False.elim (Finset.disjoint_left.mp (colClass_disjoint S f (by decide : (0 : Fin 3) ≠ 2)) hx hz0c)
        · rcases hy_in with rfl | rfl | rfl
          · exact False.elim (Finset.disjoint_left.mp (colClass_disjoint S f (by decide : (0 : Fin 3) ≠ 1)) hx0c hy)
          · rfl
          · exact False.elim (Finset.disjoint_left.mp (colClass_disjoint S f (by decide : (1 : Fin 3) ≠ 2)) hy hz0c)
        · rcases hz_in with rfl | rfl | rfl
          · exact False.elim (Finset.disjoint_left.mp (colClass_disjoint S f (by decide : (0 : Fin 3) ≠ 2)) hx0c hz)
          · exact False.elim (Finset.disjoint_left.mp (colClass_disjoint S f (by decide : (1 : Fin 3) ≠ 2)) hy0c hz)
          · rfl
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨⟨hx0c, hy0c, hz0c⟩, hset_eq⟩
    rw [hsing, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨x, y, z⟩ hmem hxyz
    simp only [Finset.mem_product] at hmem
    apply h
    refine ⟨⟨x, hxyz ▸ (by simp), hmem.1⟩, ⟨y, hxyz ▸ (by simp), hmem.2.1⟩,
      ⟨z, hxyz ▸ (by simp), hmem.2.2⟩⟩

end OMA.Erdos101R19H2R2H1

open OMA.Erdos101R19H2R2H1 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2.H1 := by
  intro c hc S hSpos T hTsub hTcard
  have hTpos_real : (0 : ℝ) < (T.card : ℝ) := lt_of_lt_of_le (by positivity) hTcard
  have hTpos : 0 < T.card := by exact_mod_cast hTpos_real
  obtain ⟨t0, ht0⟩ := Finset.card_pos.mp hTpos
  have hS3 : 3 ≤ S.card := by
    obtain ⟨ht0S, ht03⟩ := Finset.mem_powersetCard.mp (hTsub ht0)
    rw [← ht03]
    exact Finset.card_le_card ht0S
  let rainbow (f : S → Fin 3) : Finset (ℝ² × ℝ² × ℝ²) :=
    (colClass S f 0 ×ˢ (colClass S f 1 ×ˢ colClass S f 2)).filter
      (fun p => ({p.1, p.2.1, p.2.2} : Finset ℝ²) ∈ T)
  have h_rainbow_eq_sum_T : ∀ f : S → Fin 3,
      (rainbow f).card = ∑ t ∈ T,
        ((colClass S f 0 ×ˢ (colClass S f 1 ×ˢ colClass S f 2)).filter
          (fun p => ({p.1, p.2.1, p.2.2} : Finset ℝ²) = t)).card := by
    intro f
    have hbi :
        rainbow f = T.biUnion (fun t =>
          (colClass S f 0 ×ˢ (colClass S f 1 ×ˢ colClass S f 2)).filter
            (fun p => ({p.1, p.2.1, p.2.2} : Finset ℝ²) = t)) := by
      ext p
      simp only [rainbow, Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hp, hmem⟩
        exact ⟨_, hmem, hp, rfl⟩
      · rintro ⟨t, ht, hp, rfl⟩
        exact ⟨hp, ht⟩
    have hdisj : Set.PairwiseDisjoint (T : Set (Finset ℝ²)) (fun t =>
        (colClass S f 0 ×ˢ (colClass S f 1 ×ˢ colClass S f 2)).filter
          (fun p => ({p.1, p.2.1, p.2.2} : Finset ℝ²) = t)) := by
      intro t1 _ t2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [hbi, Finset.card_biUnion hdisj]
  have h_sum_per_triple : ∀ t ∈ T,
      ∑ f : S → Fin 3,
        ((colClass S f 0 ×ˢ (colClass S f 1 ×ˢ colClass S f 2)).filter
          (fun p => ({p.1, p.2.1, p.2.2} : Finset ℝ²) = t)).card =
      6 * 3 ^ (S.card - 3) := by
    intro t ht
    have htP := hTsub ht
    obtain ⟨htS, ht3⟩ := Finset.mem_powersetCard.mp htP
    obtain ⟨a, b, c', hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp ht3
    have haS : a ∈ S := htS (by simp)
    have hbS : b ∈ S := htS (by simp)
    have hcS : c' ∈ S := htS (by simp)
    have hcongr : ∀ f : S → Fin 3,
        ((colClass S f 0 ×ˢ (colClass S f 1 ×ˢ colClass S f 2)).filter
          (fun p => ({p.1, p.2.1, p.2.2} : Finset ℝ²) = {a, b, c'})).card =
        if f ⟨a, haS⟩ ≠ f ⟨b, hbS⟩ ∧ f ⟨a, haS⟩ ≠ f ⟨c', hcS⟩ ∧ f ⟨b, hbS⟩ ≠ f ⟨c', hcS⟩
        then 1 else 0 := by
      intro f
      rw [card_ordered_for_triple S f htP]
      congr 1
      apply propext
      constructor
      · rintro ⟨⟨x0, hx0t, hx0c⟩, ⟨y0, hy0t, hy0c⟩, ⟨z0, hz0t, hz0c⟩⟩
        obtain ⟨_, hx0S, hfx0⟩ := Finset.mem_filter.mp hx0c
        obtain ⟨_, hy0S, hfy0⟩ := Finset.mem_filter.mp hy0c
        obtain ⟨_, hz0S, hfz0⟩ := Finset.mem_filter.mp hz0c
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx0t hy0t hz0t
        rcases hx0t with rfl | rfl | rfl <;> rcases hy0t with rfl | rfl | rfl <;>
          rcases hz0t with rfl | rfl | rfl <;>
          simp_all
      · intro ⟨h1, h2, h3⟩
        rcases fin3_cases (f ⟨a, haS⟩) with hfa | hfa | hfa <;>
        rcases fin3_cases (f ⟨b, hbS⟩) with hfb | hfb | hfb <;>
        rcases fin3_cases (f ⟨c', hcS⟩) with hfc | hfc | hfc
        all_goals
          first
          | (simp_all; done)
          | (refine ⟨?_, ?_, ?_⟩
             · first
               | exact ⟨a, by simp, Finset.mem_filter.mpr ⟨haS, haS, hfa⟩⟩
               | exact ⟨b, by simp, Finset.mem_filter.mpr ⟨hbS, hbS, hfb⟩⟩
               | exact ⟨c', by simp, Finset.mem_filter.mpr ⟨hcS, hcS, hfc⟩⟩
             · first
               | exact ⟨a, by simp, Finset.mem_filter.mpr ⟨haS, haS, hfa⟩⟩
               | exact ⟨b, by simp, Finset.mem_filter.mpr ⟨hbS, hbS, hfb⟩⟩
               | exact ⟨c', by simp, Finset.mem_filter.mpr ⟨hcS, hcS, hfc⟩⟩
             · first
               | exact ⟨a, by simp, Finset.mem_filter.mpr ⟨haS, haS, hfa⟩⟩
               | exact ⟨b, by simp, Finset.mem_filter.mpr ⟨hbS, hbS, hfb⟩⟩
               | exact ⟨c', by simp, Finset.mem_filter.mpr ⟨hcS, hcS, hfc⟩⟩)
    rw [Finset.sum_congr rfl (fun f _ => hcongr f), Finset.sum_boole, Nat.cast_id]
    have hne1 : (⟨a, haS⟩ : S) ≠ ⟨b, hbS⟩ := fun h => hab (congrArg Subtype.val h)
    have hne2 : (⟨a, haS⟩ : S) ≠ ⟨c', hcS⟩ := fun h => hac (congrArg Subtype.val h)
    have hne3 : (⟨b, hbS⟩ : S) ≠ ⟨c', hcS⟩ := fun h => hbc (congrArg Subtype.val h)
    have hres := card_rainbow_colorings (⟨a, haS⟩ : S) ⟨b, hbS⟩ ⟨c', hcS⟩ hne1 hne2 hne3
    simpa [Fintype.card_coe] using hres
  have h_total_sum :
      ∑ f : S → Fin 3, (rainbow f).card = T.card * (6 * 3 ^ (S.card - 3)) := by
    calc ∑ f : S → Fin 3, (rainbow f).card
        = ∑ f : S → Fin 3, ∑ t ∈ T,
            ((colClass S f 0 ×ˢ (colClass S f 1 ×ˢ colClass S f 2)).filter
              (fun p => ({p.1, p.2.1, p.2.2} : Finset ℝ²) = t)).card :=
          Finset.sum_congr rfl (fun f _ => h_rainbow_eq_sum_T f)
      _ = ∑ t ∈ T, ∑ f : S → Fin 3,
            ((colClass S f 0 ×ˢ (colClass S f 1 ×ˢ colClass S f 2)).filter
              (fun p => ({p.1, p.2.1, p.2.2} : Finset ℝ²) = t)).card :=
          Finset.sum_comm
      _ = ∑ _t ∈ T, (6 * 3 ^ (S.card - 3)) :=
          Finset.sum_congr rfl h_sum_per_triple
      _ = T.card * (6 * 3 ^ (S.card - 3)) := by
          rw [Finset.sum_const, smul_eq_mul]
  have h_scaled :
      ∑ _f : S → Fin 3, (2 * T.card) ≤ ∑ f : S → Fin 3, (9 * (rainbow f).card) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum, h_total_sum]
    have hpow : 3 ^ S.card = 27 * 3 ^ (S.card - 3) := by
      have : S.card = 3 + (S.card - 3) := by omega
      conv_lhs => rw [this]
      rw [pow_add]
      norm_num
    rw [hpow]
    have : 27 * 3 ^ (S.card - 3) * (2 * T.card) = 9 * (T.card * (6 * 3 ^ (S.card - 3))) := by ring
    exact le_of_eq this
  obtain ⟨f, _, hf⟩ := Finset.exists_le_of_sum_le
    (Finset.univ_nonempty : (Finset.univ : Finset (S → Fin 3)).Nonempty) h_scaled
  have hrf_pos : 0 < (rainbow f).card := by omega
  have h_fiber :
      (rainbow f).card = ∑ x ∈ colClass S f 0,
        ((colClass S f 1 ×ˢ colClass S f 2).filter
          (fun yz => ({x, yz.1, yz.2} : Finset ℝ²) ∈ T)).card := by
    simp only [rainbow, Finset.card_filter, Finset.sum_product]
  have hV1_nonempty : (colClass S f 0).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at h_fiber
    omega
  obtain ⟨p₀, hp₀, hmax⟩ := Finset.exists_max_image (colClass S f 0)
    (fun x => ((colClass S f 1 ×ˢ colClass S f 2).filter
      (fun yz => ({x, yz.1, yz.2} : Finset ℝ²) ∈ T)).card) hV1_nonempty
  have h_avg : (rainbow f).card ≤
      S.card * ((colClass S f 1 ×ˢ colClass S f 2).filter
        (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)).card := by
    calc (rainbow f).card
        = ∑ x ∈ colClass S f 0,
            ((colClass S f 1 ×ˢ colClass S f 2).filter
              (fun yz => ({x, yz.1, yz.2} : Finset ℝ²) ∈ T)).card := h_fiber
      _ ≤ ∑ _x ∈ colClass S f 0,
            ((colClass S f 1 ×ˢ colClass S f 2).filter
              (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)).card :=
          Finset.sum_le_sum (fun x hx => hmax x hx)
      _ = (colClass S f 0).card * ((colClass S f 1 ×ˢ colClass S f 2).filter
            (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)).card := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ S.card * ((colClass S f 1 ×ˢ colClass S f 2).filter
            (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)).card :=
          Nat.mul_le_mul_right _ (Finset.card_le_card (colClass_subset S f 0))
  have h_nat : 2 * T.card ≤
      9 * S.card * ((colClass S f 1 ×ˢ colClass S f 2).filter
        (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)).card := by
    calc 2 * T.card ≤ 9 * (rainbow f).card := hf
      _ ≤ 9 * (S.card * ((colClass S f 1 ×ˢ colClass S f 2).filter
            (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)).card) :=
          Nat.mul_le_mul_left 9 h_avg
      _ = 9 * S.card * ((colClass S f 1 ×ˢ colClass S f 2).filter
            (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)).card := by ring
  refine ⟨colClass S f 0, colClass S f 1, colClass S f 2,
    colClass_subset S f 0, colClass_subset S f 1, colClass_subset S f 2,
    colClass_disjoint S f (by decide), colClass_disjoint S f (by decide),
    colClass_disjoint S f (by decide), p₀, hp₀, ?_⟩
  have h_real : (2 : ℝ) * (T.card : ℝ) ≤
      9 * (S.card : ℝ) * (((colClass S f 1 ×ˢ colClass S f 2).filter
        (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)).card : ℝ) := by
    exact_mod_cast h_nat
  have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have h1 : (2 * c) * (S.card : ℝ) ^ 3 ≤
      9 * (S.card : ℝ) * (((colClass S f 1 ×ˢ colClass S f 2).filter
        (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)).card : ℝ) := by
    nlinarith
  have h2 : (S.card : ℝ) * ((2 * c / 9) * (S.card : ℝ) ^ 2) ≤
      (S.card : ℝ) * (((colClass S f 1 ×ˢ colClass S f 2).filter
        (fun yz => ({p₀, yz.1, yz.2} : Finset ℝ²) ∈ T)).card : ℝ) := by
    linarith
  exact le_of_mul_le_mul_left h2 hSposR
