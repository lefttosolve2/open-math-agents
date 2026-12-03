import OMAStatements.S_arxiv_2202_08169
import Mathlib

/-!
(a) For finite G take m = Nat.card G: every x satisfies x ^ m = 1, so x ^ (n + m) = x ^ n
and the two power words coincide.
(b) For a residually finite G pick a finite index normal subgroup H avoiding the power word,
and m = index of H. In the quotient by H, x ^ (n + m * j) maps to the image of x ^ n since
x ^ m lies in H, so the power word for n + m * j maps to a nontrivial element.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08169.main := by
  intro G _ g
  refine ⟨fun hfin => ?_, fun hrf n hn => ?_⟩
  · refine ⟨(Nat.card G : ℤ), by exact_mod_cast Nat.card_pos, fun n => ?_⟩
    have hx : ∀ x : G, x ^ (n + (Nat.card G : ℤ)) = x ^ n := by
      intro x
      rw [zpow_add, zpow_natCast, pow_card_eq_one', mul_one]
    have heq : OMA.S_arxiv_2202_08169.powerWord g (n + (Nat.card G : ℤ)) =
        OMA.S_arxiv_2202_08169.powerWord g n := by
      unfold OMA.S_arxiv_2202_08169.powerWord
      congr 1
      exact List.map_congr_left (fun x _ => hx x)
    rw [heq]
  · obtain ⟨H, hH⟩ :=
      (Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup.mp hrf) _ hn
    set K : Subgroup G := H.toSubgroup with hK
    have hpos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
    refine ⟨(K.index : ℤ), by exact_mod_cast hpos, fun j hj => ?_⟩
    have hx : ∀ x : G, (QuotientGroup.mk' K) (x ^ (n + (K.index : ℤ) * j)) =
        (QuotientGroup.mk' K) (x ^ n) := by
      intro x
      have h1 : (QuotientGroup.mk' K) (x ^ K.index) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (K.pow_index_mem x)
      rw [zpow_add, zpow_mul, zpow_natCast, map_mul, map_zpow, map_zpow, h1, one_zpow, mul_one]
    have himg : ∀ k : ℤ, (QuotientGroup.mk' K) (OMA.S_arxiv_2202_08169.powerWord g k) =
        (g.map (fun x => (QuotientGroup.mk' K) (x ^ k))).prod := by
      intro k
      unfold OMA.S_arxiv_2202_08169.powerWord
      rw [map_list_prod, List.map_map]
      rfl
    have hne : (QuotientGroup.mk' K) (OMA.S_arxiv_2202_08169.powerWord g n) ≠ 1 := by
      intro h
      exact hH ((QuotientGroup.eq_one_iff _).mp h)
    have hsame : (QuotientGroup.mk' K)
        (OMA.S_arxiv_2202_08169.powerWord g (n + (K.index : ℤ) * j)) =
        (QuotientGroup.mk' K) (OMA.S_arxiv_2202_08169.powerWord g n) := by
      rw [himg, himg]
      congr 1
      exact List.map_congr_left (fun x _ => hx x)
    apply hne
    rw [← hsame, hj, map_one]
