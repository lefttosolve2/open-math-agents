import OMAStatements.S_arxiv_2202_08169
import Mathlib

open OMA.S_arxiv_2202_08169

private lemma zpow_card_eq_one {G : Type*} [Group G] [Finite G] (x : G) :
    x ^ (Nat.card G : ℤ) = 1 := by
  have : Fintype G := Fintype.ofFinite G
  rw [zpow_natCast, Nat.card_eq_fintype_card, pow_card_eq_one]

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08169.main := by
  intro G _ g
  constructor
  · intro hfin
    refine ⟨(Nat.card G : ℤ), Nat.cast_pos.mpr Nat.card_pos, fun n => ?_⟩
    have hpw : powerWord g (n + (Nat.card G : ℤ)) = powerWord g n := by
      unfold powerWord
      congr 1
      refine List.map_congr_left fun x _ => ?_
      rw [zpow_add, zpow_card_eq_one, mul_one]
    rw [hpw]
  · intro hrf n hne
    obtain ⟨H, hnotmem⟩ :=
      Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup.mp hrf (powerWord g n) hne
    have : H.toSubgroup.Normal := H.isNormal'
    have : H.toSubgroup.FiniteIndex := H.isFiniteIndex'
    have : Finite (G ⧸ H.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
    let q : G →* G ⧸ H.toSubgroup := QuotientGroup.mk' H.toSubgroup
    let m : ℤ := (Nat.card (G ⧸ H.toSubgroup) : ℤ)
    refine ⟨m, Nat.cast_pos.mpr Nat.card_pos, fun j h1 => ?_⟩
    have hq_map : ∀ k : ℤ, q (powerWord g k) = powerWord (g.map q) k := fun k => by
      simp [powerWord, map_list_prod, List.map_map, Function.comp_def, map_zpow]
    have hq_eq : q (powerWord g (n + m * j)) = q (powerWord g n) := by
      rw [hq_map, hq_map]
      unfold powerWord
      congr 1
      refine List.map_congr_left fun x _ => ?_
      rw [zpow_add, zpow_mul, zpow_card_eq_one, one_zpow, mul_one]
    rw [h1, map_one] at hq_eq
    have hmem : powerWord g n ∈ H.toSubgroup :=
      (QuotientGroup.eq_one_iff (powerWord g n)).mp hq_eq.symm
    exact hnotmem hmem
