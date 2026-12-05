import OMAStatements.S_mo_428995
import Mathlib

theorem OMA.aux_count {G : Type} [Fintype G] [AddCommGroup G] (H : AddSubgroup G)
    {instQ : Fintype (G ⧸ H)} (S : Finset (G ⧸ H)) (p : G → Prop) {instP : DecidablePred p}
    (hp : ∀ t, p t ↔ (QuotientAddGroup.mk t : G ⧸ H) ∉ S) :
    ((Finset.univ.filter p).card : ℚ) / Fintype.card G =
      1 - (S.card : ℚ) / Fintype.card (G ⧸ H) := by
  classical
  have h2 : (Finset.univ.filter (fun t : G => (QuotientAddGroup.mk t : G ⧸ H) ∈ S)).card
      = Nat.card H * S.card := by
    have e := Nat.card_congr
      (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet H (↑S : Set (G ⧸ H)))
    rw [Nat.card_prod] at e
    have e2 : Nat.card (↑S : Set (G ⧸ H)) = S.card := by simp
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← e2, ← e]
    rfl
  have h1 : (Finset.univ.filter p).card +
      (Finset.univ.filter (fun t : G => (QuotientAddGroup.mk t : G ⧸ H) ∈ S)).card
      = Fintype.card G := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
      (fun t : G => (QuotientAddGroup.mk t : G ⧸ H) ∈ S)
    rw [Finset.card_univ] at this
    rw [← this, add_comm]
    congr 2
    ext t
    simp [hp]
  have h3 : Fintype.card G = Fintype.card (G ⧸ H) * Nat.card H := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
  have hH : (Nat.card H : ℚ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  have hQ : (Fintype.card (G ⧸ H) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h1' : ((Finset.univ.filter p).card : ℚ) + (Nat.card H : ℚ) * S.card
      = (Fintype.card (G ⧸ H) : ℚ) * Nat.card H := by
    have := h1
    rw [h2, h3] at this
    exact_mod_cast this
  have hc : ((Finset.univ.filter p).card : ℚ)
      = (Fintype.card (G ⧸ H) : ℚ) * Nat.card H - (Nat.card H : ℚ) * S.card := by
    linarith
  rw [hc, h3]
  push_cast
  field_simp

open OMA.S_mo_428995

theorem OMA.aux_main {P G : Type} [Fintype P] [Fintype G] [AddCommGroup G] (i : P → G) :
    classFraction i = 1 - misses i := by
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq']
  unfold misses classFraction
  refine OMA.aux_count (doubles G) _ _ ?_
  intro t
  rw [not_iff_not]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, d, h⟩
    refine ⟨p, ?_⟩
    rw [h, map_add]
    have h0 : QuotientAddGroup.mk' (doubles G) (2 • d) = 0 := by
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      exact ⟨d, rfl⟩
    rw [h0, zero_add]
    rfl
  · rintro ⟨p, h⟩
    have h' : (QuotientAddGroup.mk (i p) : G ⧸ doubles G) = QuotientAddGroup.mk t := h
    rw [eq_comm, QuotientAddGroup.eq] at h'
    obtain ⟨d, hd⟩ := h'
    refine ⟨p, d, ?_⟩
    have hd' : 2 • d = -t + i p := hd
    rw [hd']
    abel

theorem OMA.solution : type_of% @OMA.S_mo_428995.main := by
  intro F _ _ n _ _ _ J _ _ i _
  have hN : ((Fintype.card (Family F n) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [OMA.aux_main, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  rw [sub_div, div_self hN]
  ring
