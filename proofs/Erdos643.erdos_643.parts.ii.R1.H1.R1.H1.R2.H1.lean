import OMAReductions.R_Erdos643_erdos_643_parts_ii_R1_H1_R1_H1_R2
import Mathlib

/-!
# Pre-verified proof of PR #42863 H1 (`Erdos643.erdos_643.parts.ii.R1.H1.R1.H1.R2.H1`)
Every 3-uniform intersecting family `F` on `Fin n` satisfies `|F| ≤ |∂F|`.
Credit: @DPS0340
-/

namespace Scratch42863H1

open Finset

private lemma intersecting_two_graph_card_le_vertices {n : ℕ}
    (H : Finset (Finset (Fin n)))
    (hcard : ∀ q ∈ H, q.card = 2)
    (hint : ∀ q₁ ∈ H, ∀ q₂ ∈ H, ¬ Disjoint q₁ q₂) :
    H.card ≤ (H.biUnion id).card := by
  by_cases hH : H = ∅
  · subst hH; simp
  obtain ⟨q₀, hq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hH
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hcard q₀ hq₀)
  have hstar : ∀ v : Fin n, (∀ q ∈ H, v ∈ q) → H.card ≤ (H.biUnion id).card := by
    intro v hv
    let f : Finset (Fin n) → Finset (Fin n) := fun q => q.erase v
    have hinj : Set.InjOn f (H : Set (Finset (Fin n))) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 : insert v (q₁.erase v) = q₁ := Finset.insert_erase (hv q₁ hq₁)
      have h2 : insert v (q₂.erase v) = q₂ := Finset.insert_erase (hv q₂ hq₂)
      rw [← h1, ← h2]
      exact congrArg (insert v) heq
    have himg : H.image f ⊆ (H.biUnion id).image (fun x => ({x} : Finset (Fin n))) := by
      intro s hs
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
      have h1 : (q.erase v).card = 1 := by
        rw [Finset.card_erase_of_mem (hv q hq), hcard q hq]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
      have hxq : x ∈ q := Finset.mem_of_mem_erase (hx ▸ Finset.mem_singleton_self x)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_biUnion.mpr ⟨q, hq, hxq⟩, hx.symm⟩
    calc H.card = (H.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((H.biUnion id).image (fun x => ({x} : Finset (Fin n)))).card := Finset.card_le_card himg
      _ ≤ (H.biUnion id).card := Finset.card_image_le
  by_cases ha : ∀ q ∈ H, a ∈ q
  · exact hstar a ha
  push Not at ha
  obtain ⟨q₁, hq₁, ha_not⟩ := ha
  have hb₁ : b ∈ q₁ := by
    have hnd := hint {a, b} hq₀ q₁ hq₁
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨x, hx0, hx1⟩ := hnd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
    rcases hx0 with rfl | rfl
    · exact absurd hx1 ha_not
    · exact hx1
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (show (q₁.erase b).card = 1 by
    rw [Finset.card_erase_of_mem hb₁, hcard q₁ hq₁])
  have hq₁_eq : q₁ = {b, c} := by
    rw [← Finset.insert_erase hb₁, hc_eq]
  have hcb : c ≠ b := by
    have : c ∈ q₁.erase b := hc_eq ▸ Finset.mem_singleton_self c
    exact (Finset.mem_erase.mp this).1
  have hca : c ≠ a := by
    intro h
    subst h
    exact ha_not (hq₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  by_cases hb : ∀ q ∈ H, b ∈ q
  · exact hstar b hb
  push Not at hb
  obtain ⟨q₂, hq₂, hb_not⟩ := hb
  have ha₂ : a ∈ q₂ := by
    have hnd := hint {a, b} hq₀ q₂ hq₂
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨x, hx0, hx2⟩ := hnd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
    rcases hx0 with rfl | rfl
    · exact hx2
    · exact absurd hx2 hb_not
  have hc₂ : c ∈ q₂ := by
    have hnd := hint q₁ hq₁ q₂ hq₂
    rw [hq₁_eq, Finset.not_disjoint_iff] at hnd
    obtain ⟨x, hx1, hx2⟩ := hnd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with rfl | rfl
    · exact absurd hx2 hb_not
    · exact hx2
  have hq₂_eq : q₂ = {a, c} := by
    apply (Finset.eq_of_subset_of_card_le _ (by rw [hcard q₂ hq₂, Finset.card_pair hca.symm])).symm
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha₂
    · exact hc₂
  have hH_sub : H ⊆ ({({a, b} : Finset (Fin n)), {b, c}, {a, c}} : Finset (Finset (Fin n))) := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hqa : a ∈ q
    · by_cases hqb : b ∈ q
      · left
        apply (Finset.eq_of_subset_of_card_le _ (by rw [hcard q hq, Finset.card_pair hab])).symm
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · right; right
        have hqc : c ∈ q := by
          have hnd := hint q₁ hq₁ q hq
          rw [hq₁_eq, Finset.not_disjoint_iff] at hnd
          obtain ⟨x, hx1, hxq⟩ := hnd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
          rcases hx1 with rfl | rfl
          · exact absurd hxq hqb
          · exact hxq
        apply (Finset.eq_of_subset_of_card_le _ (by rw [hcard q hq, Finset.card_pair hca.symm])).symm
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
    · right; left
      have hqb : b ∈ q := by
        have hnd := hint {a, b} hq₀ q hq
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨x, hx0, hxq⟩ := hnd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
        rcases hx0 with rfl | rfl
        · exact absurd hxq hqa
        · exact hxq
      have hqc : c ∈ q := by
        have hnd := hint q₂ hq₂ q hq
        rw [hq₂_eq, Finset.not_disjoint_iff] at hnd
        obtain ⟨x, hx2, hxq⟩ := hnd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
        rcases hx2 with rfl | rfl
        · exact absurd hxq hqa
        · exact hxq
      apply (Finset.eq_of_subset_of_card_le _ (by rw [hcard q hq, Finset.card_pair hcb.symm])).symm
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  have habc_sub : ({a, b, c} : Finset (Fin n)) ⊆ H.biUnion id := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h
    · rw [h]; exact Finset.mem_biUnion.mpr ⟨{a, b}, hq₀, Finset.mem_insert_self a {b}⟩
    · rw [h]; exact Finset.mem_biUnion.mpr ⟨{a, b}, hq₀, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
    · rw [h]; exact Finset.mem_biUnion.mpr ⟨q₁, hq₁, hq₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)⟩
  have habc_card : ({a, b, c} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hcb.symm]
    simp [hab, hca.symm]
  have h3_card : ({({a, b} : Finset (Fin n)), {b, c}, {a, c}} : Finset (Finset (Fin n))).card ≤ 3 := by
    have h1 := Finset.card_insert_le ({a, b} : Finset (Fin n)) ({({b, c} : Finset (Fin n)), {a, c}})
    have h2 := Finset.card_insert_le ({b, c} : Finset (Fin n)) ({({a, c} : Finset (Fin n))})
    simp at h2
    omega
  calc H.card ≤ ({({a, b} : Finset (Fin n)), {b, c}, {a, c}} : Finset (Finset (Fin n))).card :=
        Finset.card_le_card hH_sub
    _ ≤ 3 := h3_card
    _ = ({a, b, c} : Finset (Fin n)).card := habc_card.symm
    _ ≤ (H.biUnion id).card := Finset.card_le_card habc_sub

theorem h1 :
    ∀ n : ℕ, ∀ F : Finset (Finset (Fin n)),
      (∀ e ∈ F, e.card = 3) →
      (∀ e ∈ F, ∀ p ∈ e.powersetCard 2, ∃ e' ∈ F, e' ≠ e ∧ p ⊆ e') →
      (∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ Disjoint A B) →
      F.card ≤
        (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
          fun p => ∃ e ∈ F, p ⊆ e).card := by
  intro n F hcard _ hint_ne
  have hint : ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B := by
    intro A hA B hB
    by_cases hAB : A = B
    · subst hAB
      rw [Finset.not_disjoint_iff]
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < A.card by rw [hcard A hA]; omega)
      exact ⟨x, hx, hx⟩
    · exact hint_ne A hA B hB hAB
  let shadow := ((Finset.univ : Finset (Fin n)).powersetCard 2).filter fun p => ∃ e ∈ F, p ⊆ e
  change F.card ≤ shadow.card
  by_cases hdeg : ∀ p ∈ shadow, (F.filter (fun e => p ⊆ e)).card ≤ 3
  · have hdouble : ∑ e ∈ F, (shadow.filter (fun p => p ⊆ e)).card =
        ∑ p ∈ shadow, (F.filter (fun e => p ⊆ e)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hlhs : ∑ e ∈ F, (shadow.filter (fun p => p ⊆ e)).card = 3 * F.card := by
      have heq : ∀ e ∈ F, (shadow.filter (fun p => p ⊆ e)).card = 3 := by
        intro e he
        have hfeq : shadow.filter (fun p => p ⊆ e) = e.powersetCard 2 := by
          ext p
          simp only [shadow, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          constructor
          · rintro ⟨⟨hp2, _⟩, hpe⟩
            exact ⟨hpe, hp2⟩
          · rintro ⟨hpe, hp2⟩
            exact ⟨⟨hp2, ⟨e, he, hpe⟩⟩, hpe⟩
        rw [hfeq, Finset.card_powersetCard, hcard e he]
        decide
      rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul, mul_comm]
    have hrhs : ∑ p ∈ shadow, (F.filter (fun e => p ⊆ e)).card ≤ 3 * shadow.card := by
      calc ∑ p ∈ shadow, (F.filter (fun e => p ⊆ e)).card
          ≤ ∑ _p ∈ shadow, 3 := Finset.sum_le_sum hdeg
        _ = 3 * shadow.card := by simp [mul_comm]
    omega
  · push Not at hdeg
    obtain ⟨p₀, hp₀_mem, hdeg4⟩ := hdeg
    have hp₀_card : p₀.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp₀_mem).1).2
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hp₀_card
    let Fp := F.filter (fun e => ({u, v} : Finset (Fin n)) ⊆ e)
    have hcover : ∀ e ∈ F, u ∈ e ∨ v ∈ e := by
      intro e he
      by_contra hnot
      push Not at hnot
      obtain ⟨hu_not, hv_not⟩ := hnot
      let f : Finset (Fin n) → Finset (Fin n) := fun e' => e' \ {u, v}
      have hinj : Set.InjOn f (Fp : Set (Finset (Fin n))) := by
        intro e₁ he₁ e₂ he₂ heq
        have h1 : ({u, v} : Finset (Fin n)) ⊆ e₁ := (Finset.mem_filter.mp he₁).2
        have h2 : ({u, v} : Finset (Fin n)) ⊆ e₂ := (Finset.mem_filter.mp he₂).2
        calc e₁ = (e₁ \ {u, v}) ∪ {u, v} := (Finset.sdiff_union_of_subset h1).symm
          _ = (e₂ \ {u, v}) ∪ {u, v} := congrArg (· ∪ {u, v}) heq
          _ = e₂ := Finset.sdiff_union_of_subset h2
      have himg : Fp.image f ⊆ e.image (fun x => ({x} : Finset (Fin n))) := by
        intro s hs
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hs
        have he'F : e' ∈ F := (Finset.mem_filter.mp he').1
        have hsub' : ({u, v} : Finset (Fin n)) ⊆ e' := (Finset.mem_filter.mp he').2
        have hcard1 : (e' \ {u, v}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub', hcard e' he'F, Finset.card_pair huv]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
        have hnd := hint e he e' he'F
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨x, hxe, hxe'⟩ := hnd
        have hx_not_uv : x ∉ ({u, v} : Finset (Fin n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · exact hu_not hxe
          · exact hv_not hxe
        have hxs : x ∈ e' \ {u, v} := Finset.mem_sdiff.mpr ⟨hxe', hx_not_uv⟩
        have hxw : x = w := Finset.mem_singleton.mp (hw ▸ hxs)
        exact Finset.mem_image.mpr ⟨w, hxw ▸ hxe, hw.symm⟩
      have hle3 : Fp.card ≤ 3 := by
        calc Fp.card = (Fp.image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (e.image (fun x => ({x} : Finset (Fin n)))).card := Finset.card_le_card himg
          _ ≤ e.card := Finset.card_image_le
          _ = 3 := hcard e he
      dsimp only [Fp] at hle3
      omega
    let Fuv := F.filter (fun e => u ∈ e ∧ v ∈ e)
    let Fu := F.filter (fun e => u ∈ e ∧ v ∉ e)
    let Fv := F.filter (fun e => v ∈ e ∧ u ∉ e)
    have hF_part : F.card = Fuv.card + Fu.card + Fv.card := by
      have hdisj1 : Disjoint Fuv Fu := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
      have hdisj2 : Disjoint (Fuv ∪ Fu) Fv := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        have hu2 : u ∉ e := (Finset.mem_filter.mp h2).2.2
        rcases Finset.mem_union.mp h1 with h1' | h1'
        · exact hu2 (Finset.mem_filter.mp h1').2.1
        · exact hu2 (Finset.mem_filter.mp h1').2.1
      have hunion : F = (Fuv ∪ Fu) ∪ Fv := by
        ext e
        simp only [Fuv, Fu, Fv, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro he
          rcases hcover e he with hu | hv
          · by_cases hv' : v ∈ e
            · exact Or.inl (Or.inl ⟨he, hu, hv'⟩)
            · exact Or.inl (Or.inr ⟨he, hu, hv'⟩)
          · by_cases hu' : u ∈ e
            · exact Or.inl (Or.inl ⟨he, hu', hv⟩)
            · exact Or.inr ⟨he, hv, hu'⟩
        · rintro ((⟨he, _⟩ | ⟨he, _⟩) | ⟨he, _⟩) <;> exact he
      rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
    let Gu := Fu.image (fun e => e.erase u)
    let Gv := Fv.image (fun e => e.erase v)
    have hGu_card : Gu.card = Fu.card := by
      apply Finset.card_image_of_injOn
      intro e₁ h₁ e₂ h₂ heq
      dsimp only at heq
      have hu₁ : u ∈ e₁ := (Finset.mem_filter.mp h₁).2.1
      have hu₂ : u ∈ e₂ := (Finset.mem_filter.mp h₂).2.1
      rw [← Finset.insert_erase hu₁, ← Finset.insert_erase hu₂, heq]
    have hGv_card : Gv.card = Fv.card := by
      apply Finset.card_image_of_injOn
      intro e₁ h₁ e₂ h₂ heq
      dsimp only at heq
      have hv₁ : v ∈ e₁ := (Finset.mem_filter.mp h₁).2.1
      have hv₂ : v ∈ e₂ := (Finset.mem_filter.mp h₂).2.1
      rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, heq]
    let H := Gu ∩ Gv
    have hH_card_prop : ∀ q ∈ H, q.card = 2 := by
      intro q hq
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hq).1
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2.1, hcard e (Finset.mem_filter.mp he).1]
    have hH_int : ∀ q₁ ∈ H, ∀ q₂ ∈ H, ¬ Disjoint q₁ q₂ := by
      intro q₁ hq₁ q₂ hq₂
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hq₁).1
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hq₂).2
      have hnd := hint e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1
      rw [Finset.not_disjoint_iff] at hnd ⊢
      obtain ⟨x, hx₁, hx₂⟩ := hnd
      have hxu : x ≠ u := fun h => (Finset.mem_filter.mp he₂).2.2 (h ▸ hx₂)
      have hxv : x ≠ v := fun h => (Finset.mem_filter.mp he₁).2.2 (h ▸ hx₁)
      exact ⟨x, Finset.mem_erase.mpr ⟨hxu, hx₁⟩, Finset.mem_erase.mpr ⟨hxv, hx₂⟩⟩
    have hH_le : H.card ≤ (H.biUnion id).card :=
      intersecting_two_graph_card_le_vertices H hH_card_prop hH_int
    let Pnone := Gu ∪ Gv
    let Pu := Fuv.image (fun e => e.erase v)
    let Pv := (H.biUnion id).image (fun x => ({v, x} : Finset (Fin n)))
    have hPnone_sub : Pnone ⊆ shadow := by
      intro p hp
      rcases Finset.mem_union.mp hp with hpu | hpv
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hpu
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          ⟨e, (Finset.mem_filter.mp he).1, Finset.erase_subset u e⟩⟩
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2.1, hcard e (Finset.mem_filter.mp he).1]
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hpv
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          ⟨e, (Finset.mem_filter.mp he).1, Finset.erase_subset v e⟩⟩
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2.1, hcard e (Finset.mem_filter.mp he).1]
    have hPu_sub : Pu ⊆ shadow := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        ⟨e, (Finset.mem_filter.mp he).1, Finset.erase_subset v e⟩⟩
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2.2, hcard e (Finset.mem_filter.mp he).1]
    have hPv_sub : Pv ⊆ shadow := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q, hqH, hxq⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hqH).2
      have hxv : x ≠ v := (Finset.mem_erase.mp hxq).1
      have hxe : x ∈ e := Finset.mem_of_mem_erase hxq
      have hve : v ∈ e := (Finset.mem_filter.mp he).2.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        Finset.card_pair hxv.symm⟩, ⟨e, (Finset.mem_filter.mp he).1, ?_⟩⟩
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hve
      · exact hxe
    have hPu_card : Pu.card = Fuv.card := by
      apply Finset.card_image_of_injOn
      intro e₁ h₁ e₂ h₂ heq
      dsimp only at heq
      have hv₁ : v ∈ e₁ := (Finset.mem_filter.mp h₁).2.2
      have hv₂ : v ∈ e₂ := (Finset.mem_filter.mp h₂).2.2
      rw [← Finset.insert_erase hv₁, ← Finset.insert_erase hv₂, heq]
    have hPv_card : Pv.card = (H.biUnion id).card := by
      apply Finset.card_image_of_injOn
      intro x₁ hx₁ x₂ hx₂ heq
      dsimp only at heq
      obtain ⟨q₁, hq₁, hxq₁⟩ := Finset.mem_biUnion.mp hx₁
      obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hq₁).2
      have hx₁v : x₁ ≠ v := (Finset.mem_erase.mp hxq₁).1
      have hmem : x₁ ∈ ({v, x₂} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_left hx₁v
    have hPnone_u_not : ∀ p ∈ Pnone, u ∉ p ∧ v ∉ p := by
      intro p hp
      rcases Finset.mem_union.mp hp with hpu | hpv
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hpu
        exact ⟨Finset.notMem_erase u e, fun hv => (Finset.mem_filter.mp he).2.2 (Finset.mem_of_mem_erase hv)⟩
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hpv
        exact ⟨fun hu => (Finset.mem_filter.mp he).2.2 (Finset.mem_of_mem_erase hu), Finset.notMem_erase v e⟩
    have hPu_uv : ∀ p ∈ Pu, u ∈ p ∧ v ∉ p := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨Finset.mem_erase.mpr ⟨huv, (Finset.mem_filter.mp he).2.1⟩, Finset.notMem_erase v e⟩
    have hPv_uv : ∀ p ∈ Pv, v ∈ p ∧ u ∉ p := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨q, hqH, hxq⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hqH).1
      have hxu : x ≠ u := (Finset.mem_erase.mp hxq).1
      refine ⟨Finset.mem_insert_self v {x}, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · exact huv h
      · exact hxu h.symm
    have hdisj_nu : Disjoint Pnone Pu := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (hPnone_u_not p h1).1 (hPu_uv p h2).1
    have hdisj_nu_v : Disjoint (Pnone ∪ Pu) Pv := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have hv2 : v ∈ p := (hPv_uv p h2).1
      rcases Finset.mem_union.mp h1 with h1' | h1'
      · exact (hPnone_u_not p h1').2 hv2
      · exact (hPu_uv p h1').2 hv2
    have htot_sub : (Pnone ∪ Pu) ∪ Pv ⊆ shadow :=
      Finset.union_subset (Finset.union_subset hPnone_sub hPu_sub) hPv_sub
    have htot_card : Pnone.card + Pu.card + Pv.card ≤ shadow.card := by
      rw [← Finset.card_union_of_disjoint hdisj_nu, ← Finset.card_union_of_disjoint hdisj_nu_v]
      exact Finset.card_le_card htot_sub
    have hPnone_eq : Pnone.card + H.card = Gu.card + Gv.card :=
      Finset.card_union_add_card_inter Gu Gv
    omega

end Scratch42863H1

theorem OMA.solution : OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1_H1_R2.H1 := Scratch42863H1.h1
