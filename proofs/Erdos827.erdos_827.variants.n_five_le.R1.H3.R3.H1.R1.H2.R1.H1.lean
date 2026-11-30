import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1
import Mathlib

/-!
The exact open weighted-link leaf of the Erdős 827 reduction.
The proof combines the registered shadow budget with a direct count of
ordered equal-color triangle pairs, weighted by their intersection size.
Uncompiled candidate until the repository checker accepts these exact bytes.
The imported shadow budget and radius coloring are credited in their source
to @bnb9001 and the predecessors listed by the registered reduction.
-/

namespace OMA.WeightedLink37
open Finset OMA.DenseMany
open scoped Classical
variable {α : Type*} [DecidableEq α]

theorem energy_identity (X : Finset α) (c : Finset α → ℝ) :
    (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1)) =
    ∑ p ∈ ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun p => p.2 ≠ p.1 ∧ c p.2 = c p.1)), (p.1 ∩ p.2).card := by
  classical
  let S := X.powersetCard 3
  let C := (S ×ˢ S).filter (fun p => p.2 ≠ p.1 ∧ c p.2 = c p.1)
  have per (a : α) :
      (∑ T ∈ S.filter (a ∈ ·),
        (((S.filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1)) =
      (C.filter (fun p => a ∈ p.1 ∩ p.2)).card := by
    have one (T : Finset α) (hT : T ∈ S.filter (a ∈ ·)) :
        ((S.filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1 =
        ((S.filter (a ∈ ·)).filter (fun U => U ≠ T ∧ c U = c T)).card := by
      have ht : T ∈ (S.filter (a ∈ ·)).filter (fun U => c U = c T) :=
        mem_filter.mpr ⟨hT, rfl⟩
      rw [← card_erase_of_mem ht]
      congr 1
      ext U
      simp only [mem_erase, mem_filter]
      tauto
    rw [sum_congr rfl one,
      ← card_filter_prod (S.filter (a ∈ ·)) (S.filter (a ∈ ·))
        (fun T U => U ≠ T ∧ c U = c T)]
    congr 1
    ext p
    simp only [C, mem_filter, mem_product, mem_inter]
    tauto
  change (∑ a ∈ X, ∑ T ∈ S.filter (a ∈ ·),
    (((S.filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1)) = _
  rw [sum_congr rfl (fun a _ => per a),
    exchange X C (fun a p => a ∈ p.1 ∩ p.2)]
  apply sum_congr rfl
  intro p hp
  have px : p.1 ⊆ X :=
    (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hp).1).1).1
  congr 1
  ext a
  simp only [mem_filter]
  exact ⟨And.right, fun h => ⟨px (mem_inter.mp h).1, h⟩⟩

theorem weighted_coloring (X : Finset α) (c : Finset α → ℝ)
    (hX : X.card = 37)
    (no : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))) :
    778554 ≤ 46 * ((X.powersetCard 4).filter
      (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))).card +
      (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1)) := by
  classical
  let D := (X.powersetCard 4).filter
    (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))
  let E := (X.powersetCard 5).filter (fun Y => ¬ ∃ d ∈ D, d ⊆ Y)
  let C := (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
    (fun p => p.2 ≠ p.1 ∧ c p.2 = c p.1)
  let C1 := C.filter (fun p => (p.1 ∩ p.2).card = 1)
  let C2 := C.filter (fun p => (p.1 ∩ p.2).card = 2)
  have pick (Y : Finset α) (hY : Y ∈ E) :
      ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
        c p = c q ∧ (p ∩ q).card = 1 ∧ p ∪ q = Y := by
    obtain ⟨hY5, nod⟩ := mem_filter.mp hY
    obtain ⟨yx, sy⟩ := mem_powersetCard.mp hY5
    have hb := no Y yx sy
    simp only [Set.InjOn, not_forall] at hb
    obtain ⟨p, hp, q, hq, col, ne⟩ := hb
    obtain ⟨py, sp⟩ := mem_powersetCard.mp (mem_coe.mp hp)
    obtain ⟨qy, sq⟩ := mem_powersetCard.mp (mem_coe.mp hq)
    have un : p ∪ q ⊆ Y := union_subset py qy
    have u := card_union_add_card_inter p q
    have le3 : (p ∩ q).card ≤ 2 := by
      by_contra h
      have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := p) (s₂ := q)) (by omega)
      have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := p) (s₂ := q)) (by omega)
      exact ne (e1.symm.trans e2)
    have not2 : (p ∩ q).card ≠ 2 := by
      intro h2
      apply nod
      refine ⟨p ∪ q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨un.trans yx, by omega⟩, ?_⟩, un⟩
      intro inj
      exact ne (inj (mem_powersetCard.mpr ⟨subset_union_left, sp⟩)
        (mem_powersetCard.mpr ⟨subset_union_right, sq⟩) col)
    have le5 := card_le_card un
    exact ⟨p, q, mem_powersetCard.mpr ⟨py.trans yx, sp⟩,
      mem_powersetCard.mpr ⟨qy.trans yx, sq⟩, col,
      by omega, eq_of_subset_of_card_le un (by omega)⟩
  have maps : ∀ p ∈ C1, p.1 ∪ p.2 ∈ X.powersetCard 5 := by
    intro p hp
    obtain ⟨hpC, hi⟩ := mem_filter.mp hp
    obtain ⟨hpS, -, -⟩ := mem_filter.mp hpC
    obtain ⟨hp, hq⟩ := mem_product.mp hpS
    obtain ⟨px, p3⟩ := mem_powersetCard.mp hp
    obtain ⟨qx, q3⟩ := mem_powersetCard.mp hq
    have hu := card_union_add_card_inter p.1 p.2
    exact mem_powersetCard.mpr ⟨union_subset px qx, by omega⟩
  have each (Y : Finset α) (hY : Y ∈ E) :
      2 ≤ (C1.filter (fun p => p.1 ∪ p.2 = Y)).card := by
    obtain ⟨p, q, hp, hq, col, hi, hu⟩ := pick Y hY
    have ne : p ≠ q := by
      intro h
      rw [h, inter_self, (mem_powersetCard.mp hq).2] at hi
      omega
    have sub : ({(p,q),(q,p)} : Finset (Finset α × Finset α)) ⊆
        C1.filter (fun z => z.1 ∪ z.2 = Y) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_product.mpr ⟨hp, hq⟩, ne.symm, col.symm⟩, hi⟩, hu⟩
      · rw [mem_singleton.mp hz]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_product.mpr ⟨hq, hp⟩, ne, col⟩,
          by rw [inter_comm]; exact hi⟩, by rw [union_comm]; exact hu⟩
    have card : ({(p,q),(q,p)} : Finset (Finset α × Finset α)).card = 2 :=
      card_pair (fun h => ne (Prod.mk.inj h).1)
    have bound := card_le_card sub
    omega
  have clean_count : 2 * E.card ≤ C1.card := by
    rw [card_eq_sum_card_fiberwise maps]
    calc
      2 * E.card = ∑ Y ∈ E, 2 := by simp [mul_comm]
      _ ≤ ∑ Y ∈ E, (C1.filter (fun p => p.1 ∪ p.2 = Y)).card := sum_le_sum each
      _ ≤ ∑ Y ∈ X.powersetCard 5, (C1.filter (fun p => p.1 ∪ p.2 = Y)).card :=
        sum_le_sum_of_subset (filter_subset _ _)
  have pair_count : 2 * D.card ≤ C2.card := by
    have low := adj_lower X c
    have e : C2 = (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun p => p.2 ≠ p.1 ∧ c p.2 = c p.1 ∧ (p.1 ∩ p.2).card = 2) := by
      ext p
      simp only [C2, C, mem_filter]
      tauto
    rw [e]
    change 2 * ((X.powersetCard 4).filter
      (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset α)))).card ≤ _
    omega
  have energy : C1.card + 2 * C2.card ≤ ∑ p ∈ C, (p.1 ∩ p.2).card := by
    have per (p : Finset α × Finset α) :
        (if (p.1 ∩ p.2).card = 1 then 1 else 0) +
          2 * (if (p.1 ∩ p.2).card = 2 then 1 else 0) ≤ (p.1 ∩ p.2).card := by
      split_ifs <;> omega
    have total := sum_le_sum (s := C) (fun p _ => per p)
    simpa only [sum_add_distrib, ← mul_sum, ← card_filter] using total
  have shadow := shadow_budget X D hX (filter_subset _ _)
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5)
    (fun Y => ∃ d ∈ D, d ⊆ Y)
  rw [card_powersetCard, hX, show Nat.choose 37 5 = 435897 by decide] at parts
  have identity := energy_identity X c
  change (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1)) =
    ∑ p ∈ C, (p.1 ∩ p.2).card at identity
  change 778554 ≤ 46 * D.card + _
  change _ + E.card = 435897 at parts
  omega

end OMA.WeightedLink37

open Finset EuclideanGeometry Erdos827
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1.H1 := by
  classical
  intro X size gp
  by_cases found : ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y
  · exact Or.inl found
  right
  obtain ⟨c, track, -⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨r, hrT, hrU⟩
      exact ((track U ux u3 r).mpr hrU).trans ((track T tx t3 r).mpr hrT).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  have rainbow (Y : Finset ℝ²) (yx : Y ⊆ X) :
      HasDistinctCircumradii Y ↔ Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²)) := by
    constructor
    · intro h T hT U hU eq
      obtain ⟨ty, t3⟩ := mem_powersetCard.mp (mem_coe.mp hT)
      obtain ⟨uy, u3⟩ := mem_powersetCard.mp (mem_coe.mp hU)
      by_contra ne
      obtain ⟨r, hrT, hrU⟩ := (same T (mem_powersetCard.mpr ⟨ty.trans yx, t3⟩)
        U (mem_powersetCard.mpr ⟨uy.trans yx, u3⟩)).mpr eq.symm
      exact h T ty U uy t3 u3 ne r hrT hrU
    · intro h T ty U uy t3 u3 ne r hrT hrU
      apply ne
      exact h (mem_powersetCard.mpr ⟨ty, t3⟩) (mem_powersetCard.mpr ⟨uy, u3⟩)
        (((track T (ty.trans yx) t3 r).mpr hrT).trans
          ((track U (uy.trans yx) u3 r).mpr hrU).symm)
  have no : ∀ Y ⊆ X, Y.card = 5 →
      ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²)) := by
    intro Y yx y5 hi
    exact found ⟨Y, yx, y5, (rainbow Y yx).mpr hi⟩
  have bad : (X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q) =
      (X.powersetCard 4).filter
        (fun Q => ¬ Set.InjOn c (Q.powersetCard 3 : Set (Finset ℝ²))) := by
    apply filter_congr
    intro Q hQ
    exact not_congr (rainbow Q (mem_powersetCard.mp hQ).1)
  have energy : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)) =
      ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1) := by
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro T hT
    congr 2
    ext U
    simp only [mem_filter]
    constructor
    · rintro ⟨hU, aU, h⟩
      exact ⟨⟨hU, aU⟩, (same T (mem_filter.mp hT).1 U hU).mp h⟩
    · rintro ⟨⟨hU, aU⟩, h⟩
      exact ⟨hU, aU, (same T (mem_filter.mp hT).1 U hU).mpr h⟩
  rw [bad, energy]
  exact OMA.WeightedLink37.weighted_coloring X c size no
