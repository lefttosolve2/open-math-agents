import OMAReductions.R_Erdos101_erdos_101_R18_H2_R1

namespace OMA.P_Erdos101_erdos_101_R18_H2_R1_H1

open Finset EuclideanGeometry
open scoped BigOperators Classical

-- Count of functions f : α → Fin 4 that restrict to a bijection on a 4-element subset A ⊆ univ
private lemma card_rainbow_colorings {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (hA : A.card = 4) :
    32 * (univ.filter (fun f : α → Fin 4 => ∀ c : Fin 4, (A.filter (fun x => f x = c)).card = 1)).card =
      3 * Fintype.card (α → Fin 4) := by
  -- Split α into A and Aᶜ via Equiv (α → Fin 4) ≃ (A → Fin 4) × ((Aᶜ : Finset α) → Fin 4)
  let eSplit : (α → Fin 4) ≃ (A → Fin 4) × ({x : α // x ∉ A} → Fin 4) :=
    { toFun := fun f => (fun x => f x.1, fun x => f x.1)
      invFun := fun g x => if h : x ∈ A then g.1 ⟨x, h⟩ else g.2 ⟨x, h⟩
      left_inv := fun f => by ext x; by_cases h : x ∈ A <;> simp [h]
      right_inv := fun ⟨g1, g2⟩ => by
        ext ⟨x, hx⟩ <;> simp [hx] }
  let goodA : Finset (A → Fin 4) := univ.filter (fun g => ∀ c : Fin 4, (A.filter (fun x => if h : x ∈ A then g ⟨x, h⟩ = c else False)).card = 1)
  have hbij : (univ.filter (fun f : α → Fin 4 => ∀ c : Fin 4, (A.filter (fun x => f x = c)).card = 1)).card =
      (goodA ×ˢ (univ : Finset ({x : α // x ∉ A} → Fin 4))).card := by
    refine card_bij (fun f _ => eSplit f) ?_ ?_ ?_
    · intro f hf
      refine mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, fun c => ?_⟩, mem_univ _⟩
      have h1 := (mem_filter.1 hf).2 c
      have heq : A.filter (fun x => if h : x ∈ A then f x = c else False) = A.filter (fun x => f x = c) := by
        ext x; simp only [mem_filter]; constructor <;> rintro ⟨hx, h⟩ <;> simp [hx] at h ⊢ <;> exact h
      dsimp only [eSplit, Equiv.coe_fn_mk]
      rw [heq]; exact h1
    · intro f1 _ f2 _ h; exact eSplit.injective h
    · intro g hg
      refine ⟨eSplit.symm g, mem_filter.2 ⟨mem_univ _, fun c => ?_⟩, eSplit.apply_symm_apply g⟩
      have h1 := (mem_filter.1 (mem_product.1 hg).1).2 c
      have heq : A.filter (fun x => eSplit.symm g x = c) =
          A.filter (fun x => if h : x ∈ A then g.1 ⟨x, h⟩ = c else False) := by
        ext x; simp only [mem_filter, eSplit, Equiv.coe_fn_symm_mk]
        constructor <;> rintro ⟨hx, h⟩ <;> simp [hx] at h ⊢ <;> exact h
      rw [heq]; exact h1
  -- goodA.card = 24 (bijections from A (card 4) to Fin 4!)
  have hgoodA_card : goodA.card = 24 := by
    let eA : A ≃ Fin 4 := A.equivFinOfCardEq hA
    let bij4 : Finset (Fin 4 → Fin 4) := univ.filter (fun g => Function.Bijective g)
    have hbij4_card : bij4.card = 24 := by decide
    have heq : goodA.card = bij4.card := by
      refine card_bij (fun g _ => g ∘ eA.symm) ?_ ?_ ?_
      · intro g hg
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have hsurj : Function.Surjective (g ∘ eA.symm) := by
          intro c
          have h1 := (mem_filter.1 hg).2 c
          obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (A.filter (fun x => if h : x ∈ A then g ⟨x, h⟩ = c else False)).card)
          obtain ⟨hxA, hgx⟩ := mem_filter.1 hx
          rw [dif_pos hxA] at hgx
          refine ⟨eA ⟨x, hxA⟩, ?_⟩
          simp [hgx]
        exact ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
      · intro g1 _ g2 _ h
        funext x
        have := congrFun h (eA x)
        simpa using this
      · intro h hh
        have hbij_h : Function.Bijective h := (mem_filter.1 hh).2
        refine ⟨h ∘ eA, mem_filter.2 ⟨mem_univ _, fun c => ?_⟩, by ext i; simp⟩
        obtain ⟨i0, hi0⟩ := hbij_h.2 c
        have hsing : A.filter (fun x => if hx : x ∈ A then h (eA ⟨x, hx⟩) = c else False) = {(eA.symm i0).1} := by
          ext x
          simp only [mem_filter, mem_singleton]
          constructor
          · rintro ⟨hxA, hfx⟩
            rw [dif_pos hxA] at hfx
            have heqi : eA ⟨x, hxA⟩ = i0 := hbij_h.1 (hfx.trans hi0.symm)
            have : (⟨x, hxA⟩ : A) = eA.symm i0 := by rw [← heqi]; simp
            exact congrArg Subtype.val this
          · rintro rfl
            refine ⟨(eA.symm i0).2, ?_⟩
            rw [dif_pos (eA.symm i0).2]
            simpa using hi0
        dsimp only [Function.comp_apply]
        rw [hsing, card_singleton]
    omega
  rw [hbij, card_product, hgoodA_card, card_univ]
  have hcard_split : Fintype.card (α → Fin 4) =
      Fintype.card (A → Fin 4) * Fintype.card ({x : α // x ∉ A} → Fin 4) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr eSplit
  have hcard_A4 : Fintype.card (A → Fin 4) = 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hA]; norm_num
  rw [hcard_split, hcard_A4]
  ring

private theorem h1_82660 :
    ∀ (S : Finset ℝ²) (L₀ : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ L₀, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ S0 S1 S2 S3 : Finset ℝ², ∃ L' : Finset (AffineSubspace ℝ ℝ²),
        S0 ⊆ S ∧ S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧ L' ⊆ L₀ ∧
        S0 ∪ S1 ∪ S2 ∪ S3 = S ∧
        Disjoint S0 S1 ∧ Disjoint S0 S2 ∧ Disjoint S0 S3 ∧
        Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 ∧
        3 * L₀.card ≤ 32 * L'.card ∧
        ∀ L ∈ L',
          (S0.filter (fun p => p ∈ L)).card = 1 ∧
          (S1.filter (fun p => p ∈ L)).card = 1 ∧
          (S2.filter (fun p => p ∈ L)).card = 1 ∧
          (S3.filter (fun p => p ∈ L)).card = 1 := by
  intro S L₀ hL₀
  let rainbow : (S → Fin 4) → AffineSubspace ℝ ℝ² → Prop := fun f L =>
    ∀ c : Fin 4, ((univ.filter (fun p : S => p.1 ∈ L)).filter (fun p => f p = c)).card = 1
  let goodLines : (S → Fin 4) → Finset (AffineSubspace ℝ ℝ²) := fun f =>
    L₀.filter (fun L => rainbow f L)
  have hsum : ∑ f : S → Fin 4, 32 * (goodLines f).card =
      Fintype.card (S → Fin 4) * (3 * L₀.card) := by
    rw [← mul_sum]
    have h1 : ∑ f : S → Fin 4, (goodLines f).card =
        ∑ L ∈ L₀, (univ.filter (fun f : S → Fin 4 => rainbow f L)).card := by
      simp only [goodLines, card_filter]
      exact sum_comm
    rw [h1, mul_sum]
    have h2 : ∀ L ∈ L₀, 32 * (univ.filter (fun f : S → Fin 4 => rainbow f L)).card =
        3 * Fintype.card (S → Fin 4) := by
      intro L hL
      let AL : Finset S := univ.filter (fun p : S => p.1 ∈ L)
      have hAL_card : AL.card = 4 := by
        have hcoe : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
          ext p; simp [and_comm]
        have hS4 : (S.filter (fun p => p ∈ L)).card = 4 := by
          rw [← Set.ncard_coe_finset, hcoe, (hL₀ L hL).2]
        have hbij : AL.card = (S.filter (fun p => p ∈ L)).card := by
          refine card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp; exact mem_filter.2 ⟨p.2, (mem_filter.1 hp).2⟩
          · intro p1 _ p2 _ h; exact Subtype.ext h
          · intro p hp; exact ⟨⟨p, (mem_filter.1 hp).1⟩,
              mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩, rfl⟩
        omega
      exact card_rainbow_colorings AL hAL_card
    rw [sum_congr rfl h2, sum_const, smul_eq_mul]
    ring
  have hne : (univ : Finset (S → Fin 4)).Nonempty := ⟨fun _ => 0, mem_univ _⟩
  obtain ⟨f0, _, hf0_max⟩ := exists_max_image (univ : Finset (S → Fin 4))
    (fun f => (goodLines f).card) hne
  have hge : 3 * L₀.card ≤ 32 * (goodLines f0).card := by
    have hle : ∑ f : S → Fin 4, 32 * (goodLines f).card ≤
        Fintype.card (S → Fin 4) * (32 * (goodLines f0).card) := by
      calc ∑ f : S → Fin 4, 32 * (goodLines f).card
          ≤ ∑ _f : S → Fin 4, 32 * (goodLines f0).card :=
            sum_le_sum (fun f _ => Nat.mul_le_mul_left 32 (hf0_max f (mem_univ _)))
        _ = Fintype.card (S → Fin 4) * (32 * (goodLines f0).card) := by
            rw [sum_const, card_univ, smul_eq_mul]
    rw [hsum] at hle
    exact Nat.le_of_mul_le_mul_left hle Fintype.card_pos
  let part : Fin 4 → Finset ℝ² := fun c => S.filter (fun p => ∃ hp : p ∈ S, f0 ⟨p, hp⟩ = c)
  have hdisj : ∀ a b : Fin 4, a ≠ b → Disjoint (part a) (part b) := by
    intro a b hab
    rw [disjoint_left]
    intro p ha hb
    obtain ⟨_, hp1, h1⟩ := mem_filter.1 ha
    obtain ⟨_, hp2, h2⟩ := mem_filter.1 hb
    exact hab (h1.symm.trans h2)
  have hunion : part 0 ∪ part 1 ∪ part 2 ∪ part 3 = S := by
    ext p
    simp only [part, mem_union, mem_filter]
    constructor
    · rintro (((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    · intro hp
      match hc : f0 ⟨p, hp⟩ with
      | 0 => exact Or.inl (Or.inl (Or.inl ⟨hp, hp, hc⟩))
      | 1 => exact Or.inl (Or.inl (Or.inr ⟨hp, hp, hc⟩))
      | 2 => exact Or.inl (Or.inr ⟨hp, hp, hc⟩)
      | 3 => exact Or.inr ⟨hp, hp, hc⟩
  have hpart_card : ∀ L ∈ goodLines f0, ∀ c : Fin 4,
      ((part c).filter (fun p => p ∈ L)).card = 1 := by
    intro L hL c
    have h1 := (mem_filter.1 hL).2 c
    have hbij : ((part c).filter (fun p => p ∈ L)).card =
        ((univ.filter (fun p : S => p.1 ∈ L)).filter (fun p => f0 p = c)).card := by
      refine card_bij (fun p hp => ⟨p, (mem_filter.1 (mem_filter.1 hp).1).1⟩) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpP, hpL⟩ := mem_filter.1 hp
        obtain ⟨hpS, _, hf0p⟩ := mem_filter.1 hpP
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hpL⟩, hf0p⟩
      · intro p1 _ p2 _ h; exact congrArg Subtype.val h
      · intro p hp
        obtain ⟨hp1, hf0p⟩ := mem_filter.1 hp
        have hpL := (mem_filter.1 hp1).2
        exact ⟨p.1, mem_filter.2 ⟨mem_filter.2 ⟨p.2, p.2, hf0p⟩, hpL⟩, Subtype.ext rfl⟩
    omega
  refine ⟨part 0, part 1, part 2, part 3, goodLines f0,
    filter_subset _ _, filter_subset _ _, filter_subset _ _, filter_subset _ _,
    filter_subset _ _, hunion,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 0 3 (by decide),
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide), hge,
    fun L hL => ⟨hpart_card L hL 0, hpart_card L hL 1, hpart_card L hL 2, hpart_card L hL 3⟩⟩

end OMA.P_Erdos101_erdos_101_R18_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R18_H2_R1.H1 :=
  OMA.P_Erdos101_erdos_101_R18_H2_R1_H1.h1_82660
