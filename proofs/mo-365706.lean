import OMAStatements.S_mo_365706
import Mathlib

open Finset

theorem OMA.mo365706_sumX {n m : ℕ} (E : Finset (Fin n × Fin n × Fin m)) :
    E.card = ∑ x : Fin n, OMA.S_mo_365706.degX E x := by
  unfold OMA.S_mo_365706.degX
  exact card_eq_sum_card_fiberwise (f := fun e : Fin n × Fin n × Fin m => e.1) (t := univ) (by intro e _; simp)

theorem OMA.mo365706_sumY {n m : ℕ} (E : Finset (Fin n × Fin n × Fin m)) :
    E.card = ∑ y : Fin n, OMA.S_mo_365706.degY E y := by
  unfold OMA.S_mo_365706.degY
  exact card_eq_sum_card_fiberwise (f := fun e : Fin n × Fin n × Fin m => e.2.1) (t := univ) (by intro e _; simp)

theorem OMA.mo365706_sumZ {n m : ℕ} (E : Finset (Fin n × Fin n × Fin m)) :
    E.card = ∑ z : Fin m, OMA.S_mo_365706.degZ E z := by
  unfold OMA.S_mo_365706.degZ
  exact card_eq_sum_card_fiberwise (f := fun e : Fin n × Fin n × Fin m => e.2.2) (t := univ) (by intro e _; simp)

theorem OMA.mo365706_row {n m : ℕ} (E : Finset (Fin n × Fin n × Fin m)) (x : Fin n) :
    OMA.S_mo_365706.degX E x = ∑ y : Fin n, (E.filter fun e => e.1 = x ∧ e.2.1 = y).card := by
  unfold OMA.S_mo_365706.degX
  rw [card_eq_sum_card_fiberwise (f := fun e : Fin n × Fin n × Fin m => e.2.1) (t := univ) (by intro e _; simp)]
  refine sum_congr rfl fun y _ => ?_
  rw [filter_filter]

theorem OMA.mo365706_col {n m : ℕ} (E : Finset (Fin n × Fin n × Fin m)) (y : Fin n) :
    OMA.S_mo_365706.degY E y = ∑ x : Fin n, (E.filter fun e => e.1 = x ∧ e.2.1 = y).card := by
  unfold OMA.S_mo_365706.degY
  rw [card_eq_sum_card_fiberwise (f := fun e : Fin n × Fin n × Fin m => e.1) (t := univ) (by intro e _; simp)]
  refine sum_congr rfl fun x _ => ?_
  rw [filter_filter]
  congr 1
  ext e
  simp only [mem_filter]
  tauto

theorem OMA.solution : type_of% @OMA.S_mo_365706.main := by
  refine ⟨fun n => n ^ 4 + n, ?_⟩
  intro n E hne hreg
  obtain ⟨hX, hY, hZ⟩ := hreg
  obtain ⟨e0, he0⟩ := hne
  have hn : 0 < n := by
    have := e0.1.isLt; omega
  obtain ⟨D, hD⟩ : ∃ D, D = OMA.S_mo_365706.degX E e0.1 := ⟨_, rfl⟩
  have hdegX : ∀ x, OMA.S_mo_365706.degX E x = D := fun x => by rw [hD]; exact hX x e0.1
  have hcardX : E.card = n * D := by
    rw [OMA.mo365706_sumX E, sum_congr rfl fun x _ => hdegX x, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hdegY : ∀ y, OMA.S_mo_365706.degY E y = D := by
    intro y
    have h1 : E.card = n * OMA.S_mo_365706.degY E y := by
      rw [OMA.mo365706_sumY E, sum_congr rfl fun y' _ => hY y' y, sum_const, card_univ,
        Fintype.card_fin, smul_eq_mul]
    have : n * OMA.S_mo_365706.degY E y = n * D := by rw [← h1, hcardX]
    exact Nat.eq_of_mul_eq_mul_left hn this
  have hcardZ : n ^ 4 + n ≤ E.card := by
    have hz : 1 ≤ OMA.S_mo_365706.degZ E e0.2.2 := by
      unfold OMA.S_mo_365706.degZ
      exact card_pos.2 ⟨e0, mem_filter.2 ⟨he0, rfl⟩⟩
    rw [OMA.mo365706_sumZ E, sum_congr rfl fun z _ => hZ z e0.2.2, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul]
    have := Nat.mul_le_mul_left (n ^ 4 + n) hz
    rw [mul_one] at this
    exact this
  have hDbig : n ^ 3 + 1 ≤ D := by
    have : n * (n ^ 3 + 1) ≤ n * D := by rw [← hcardX]; nlinarith [hcardZ]
    exact Nat.le_of_mul_le_mul_left this hn
  have hrow : ∀ x, ∑ y, (E.filter fun e => e.1 = x ∧ e.2.1 = y).card = D := by
    intro x; rw [← hdegX x]; exact (OMA.mo365706_row E x).symm
  have hcol : ∀ y, ∑ x, (E.filter fun e => e.1 = x ∧ e.2.1 = y).card = D := by
    intro y; rw [← hdegY y]; exact (OMA.mo365706_col E y).symm
  have hcardS : ∀ S : Finset (Fin n), S.card ≤ n := fun S => (card_le_univ S).trans (by simp)
  let t1 : Fin n → Finset (Fin n) := fun x =>
    univ.filter fun y => n ≤ (E.filter fun e => e.1 = x ∧ e.2.1 = y).card
  have hall1 : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion t1).card := by
    intro S
    by_contra hlt
    push Not at hlt
    have hsmall : ∀ x ∈ S, ∀ y ∉ S.biUnion t1,
        (E.filter fun e => e.1 = x ∧ e.2.1 = y).card ≤ n := by
      intro x hx y hy
      by_contra h
      push Not at h
      exact hy (mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨mem_univ _, h.le⟩⟩)
    have hsplit : ∑ x ∈ S, D = ∑ x ∈ S, ∑ y ∈ S.biUnion t1,
          (E.filter fun e => e.1 = x ∧ e.2.1 = y).card
        + ∑ x ∈ S, ∑ y ∈ univ \ S.biUnion t1, (E.filter fun e => e.1 = x ∧ e.2.1 = y).card := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← hrow x, ← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _)]
    have hA : ∑ x ∈ S, ∑ y ∈ S.biUnion t1, (E.filter fun e => e.1 = x ∧ e.2.1 = y).card
        ≤ (S.biUnion t1).card * D := by
      rw [sum_comm]
      calc ∑ y ∈ S.biUnion t1, ∑ x ∈ S, (E.filter fun e => e.1 = x ∧ e.2.1 = y).card
          ≤ ∑ y ∈ S.biUnion t1, ∑ x, (E.filter fun e => e.1 = x ∧ e.2.1 = y).card :=
            sum_le_sum fun y _ => sum_le_sum_of_subset (subset_univ S)
        _ = ∑ y ∈ S.biUnion t1, D := sum_congr rfl fun y _ => hcol y
        _ = (S.biUnion t1).card * D := by rw [sum_const, smul_eq_mul]
    have hB : ∑ x ∈ S, ∑ y ∈ univ \ S.biUnion t1, (E.filter fun e => e.1 = x ∧ e.2.1 = y).card
        ≤ S.card * (n * n) := by
      calc ∑ x ∈ S, ∑ y ∈ univ \ S.biUnion t1, (E.filter fun e => e.1 = x ∧ e.2.1 = y).card
          ≤ ∑ x ∈ S, ∑ y ∈ univ \ S.biUnion t1, n :=
            sum_le_sum fun x hx => sum_le_sum fun y hy => hsmall x hx y (mem_sdiff.1 hy).2
        _ ≤ ∑ x ∈ S, n * n := by
            refine sum_le_sum fun x _ => ?_
            rw [sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right n (hcardS _)
        _ = S.card * (n * n) := by rw [sum_const, smul_eq_mul]
    rw [sum_const, smul_eq_mul] at hsplit
    have h3 : S.card * (n * n) ≤ n ^ 3 := by
      calc S.card * (n * n) ≤ n * (n * n) := Nat.mul_le_mul_right _ (hcardS S)
        _ = n ^ 3 := by ring
    have h4 : (S.biUnion t1).card * D + D ≤ S.card * D := by
      have := Nat.mul_le_mul_right D hlt
      rw [Nat.succ_mul] at this
      exact this
    linarith
  obtain ⟨σ, hσinj, hσ⟩ := (all_card_le_biUnion_card_iff_exists_injective t1).1 hall1
  have hσw : ∀ x, n ≤ (E.filter fun e => e.1 = x ∧ e.2.1 = σ x).card :=
    fun x => (mem_filter.1 (hσ x)).2
  let t2 : Fin n → Finset (Fin (n ^ 4 + n)) := fun x =>
    (E.filter fun e => e.1 = x ∧ e.2.1 = σ x).image fun e => e.2.2
  have ht2card : ∀ x, n ≤ (t2 x).card := by
    intro x
    have : (t2 x).card = (E.filter fun e => e.1 = x ∧ e.2.1 = σ x).card := by
      apply card_image_of_injOn
      intro a ha b hb hab
      simp only [coe_filter, Set.mem_setOf_eq] at ha hb
      exact Prod.ext (ha.2.1.trans hb.2.1.symm) (Prod.ext (ha.2.2.trans hb.2.2.symm) hab)
    rw [this]; exact hσw x
  have hall2 : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion t2).card := by
    intro S
    rcases S.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    · calc S.card ≤ n := hcardS S
        _ ≤ (t2 x).card := ht2card x
        _ ≤ (S.biUnion t2).card := card_le_card (subset_biUnion_of_mem t2 hx)
  obtain ⟨τ, hτinj, hτ⟩ := (all_card_le_biUnion_card_iff_exists_injective t2).1 hall2
  have hmem : ∀ x, (x, σ x, τ x) ∈ E := by
    intro x
    obtain ⟨e, he, hez⟩ := mem_image.1 (hτ x)
    obtain ⟨heE, he1, he2⟩ := mem_filter.1 he
    have : e = (x, σ x, τ x) := Prod.ext he1 (Prod.ext he2 hez)
    rw [← this]; exact heE
  refine ⟨univ.image fun x => (x, σ x, τ x), ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := mem_image.1 he
    exact hmem x
  · rw [card_image_of_injective _ (fun a b h => congrArg Prod.fst h), card_univ, Fintype.card_fin]
  · intro e he e' he' hne'
    obtain ⟨x, _, rfl⟩ := mem_image.1 he
    obtain ⟨x', _, rfl⟩ := mem_image.1 he'
    have hxx : x ≠ x' := fun h => hne' (by rw [h])
    exact ⟨hxx, fun h => hxx (hσinj h), fun h => hxx (hτinj h)⟩
