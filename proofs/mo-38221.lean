import OMAStatements.S_mo_38221
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_38221.main := by
  intro n p r
  have key : OMA.S_mo_38221.boundary n (OMA.S_mo_38221.ball n p) r =
      OMA.S_mo_38221.ball n (p + r) \ OMA.S_mo_38221.ball n p := by
    ext x
    simp only [OMA.S_mo_38221.boundary, OMA.S_mo_38221.ball, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_sdiff, not_le, OMA.S_mo_38221.dist]
    constructor
    · rintro ⟨h1, y, hy, hd⟩
      have hxp : p < x.card := by
        by_contra hc
        rw [not_lt] at hc
        have := h1 x hc
        simp at this
      refine ⟨?_, hxp⟩
      have h0 := Finset.le_card_sdiff y x
      have h2 : (x \ y).card ≤ (symmDiff x y).card := Finset.card_le_card (by
        intro a ha
        rw [Finset.mem_symmDiff]
        exact Or.inl (Finset.mem_sdiff.mp ha))
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨fun y hy => ?_, ?_⟩
      · by_contra hc
        have h0 : symmDiff x y = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [← Finset.bot_eq_empty, symmDiff_eq_bot] at h0
        subst h0
        omega
      · obtain ⟨y, hyx, hyc⟩ := Finset.exists_subset_card_eq (show p ≤ x.card by omega)
        refine ⟨y, by omega, ?_⟩
        rw [symmDiff_of_ge hyx, Finset.card_sdiff_of_subset hyx]
        omega
  refine ⟨key, ?_⟩
  rw [key]
  have hset : OMA.S_mo_38221.ball n (p + r) \ OMA.S_mo_38221.ball n p =
      Finset.univ.filter (fun x : Finset (Fin n) => p < x.card ∧ x.card ≤ p + r) := by
    ext x
    simp only [OMA.S_mo_38221.ball, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    omega
  rw [hset, Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.Ioc p (p + r))
    (by intro S hS; simp only [Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at hS; simp only [Finset.coe_Ioc, Set.mem_Ioc]; omega)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.filter_filter]
  have hi' := Finset.mem_Ioc.mp hi
  have : (Finset.univ.filter fun S : Finset (Fin n) => (p < S.card ∧ S.card ≤ p + r) ∧
      S.card = i) = Finset.powersetCard i Finset.univ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    omega
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
