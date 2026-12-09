import OMAStatements.S_mo_429002
import Mathlib

lemma two_choose (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith [ih]

open OMA.S_mo_429002 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_429002.main := by
  intro n k E hE hk hkE
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨X, hXk, hXE⟩
    refine ⟨X, subset_univ _, E.filter (fun e => ¬ e ⊆ X), filter_subset _ _, fun x _ e he hxe => ?_, by simp [hXk], ?_⟩
    · by_cases hs : e ⊆ X
      exacts [.inl (hs hxe), .inr (mem_filter.2 ⟨he, hs⟩)]
    · have hc := card_le_card (show X.powersetCard 2 ⊆ E.filter (· ⊆ X) from
        fun s hs => mem_filter.2 ⟨hXE hs, (mem_powersetCard.1 hs).1⟩)
      rw [card_powersetCard, hXk] at hc
      have := card_filter_add_card_filter_not (s := E) (· ⊆ X)
      omega
  · rintro ⟨X, _, Y, hYE, hcov, hbud, hcard⟩
    simp at hbud
    set A := E.filter (fun e => e ⊆ X)
    have hA2 : A ⊆ X.powersetCard 2 := fun e he =>
      mem_powersetCard.2 ⟨(mem_filter.1 he).2, hE e (mem_filter.1 he).1⟩
    have hAc := (card_le_card hA2).trans_eq (card_powersetCard _ _)
    have hEAY : E.card ≤ A.card + Y.card := by
      refine (card_le_card (fun e he => mem_union.2 ?_ : E ⊆ A ∪ Y)).trans (card_union_le _ _)
      by_cases hs : e ⊆ X
      · exact .inl (mem_filter.2 ⟨he, hs⟩)
      · obtain ⟨x, hxe, hxX⟩ := not_subset.1 hs
        exact .inr ((hcov x (mem_univ x) e he hxe).resolve_left hxX)
    have hXk : X.card = k := by
      by_contra hne
      have h1 := two_choose X.card
      have h2 := two_choose k
      have h3 : X.card + k.choose 2 ≤ k + X.card.choose 2 := by omega
      nlinarith [lt_of_le_of_ne hbud hne]
    refine ⟨X, hXk, ?_⟩
    rw [← eq_of_subset_of_card_le hA2 (by rw [card_powersetCard, hXk]; omega)]
    exact filter_subset _ _
  · rw [sum_congr rfl hE, sum_const, smul_eq_mul, mul_comm]
