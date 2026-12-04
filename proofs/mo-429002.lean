import OMAStatements.S_mo_429002
import Mathlib

theorem OMA.key_ineq (k : ℕ) (hk : 4 ≤ k) : ∀ x, x < k → x.choose 2 + k < k.choose 2 + x := by
  induction k, hk using Nat.le_induction with
  | base => intro x hx; interval_cases x <;> decide
  | succ k hk ih =>
    intro x hx
    have hc : (k+1).choose 2 = k.choose 2 + k := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    rw [hc]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
    · have := ih x h; omega
    · subst h; omega

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_429002.main := by
  intro n k E hE hk hkE
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨X, hXc, hXE⟩
      refine ⟨X, subset_univ _, E.filter (fun e => ¬ e ⊆ X), filter_subset _ _, ?_, ?_, ?_⟩
      · intro x _ e he hxe
        by_cases h : e ⊆ X
        · left; exact h hxe
        · right; exact mem_filter.2 ⟨he, h⟩
      · simp [hXc]
      · have hF : E.filter (fun e => e ⊆ X) = X.powersetCard 2 := by
          ext e
          simp only [mem_filter, mem_powersetCard]
          constructor
          · rintro ⟨he, hs⟩; exact ⟨hs, hE e he⟩
          · rintro ⟨hs, hc⟩; exact ⟨hXE (mem_powersetCard.2 ⟨hs, hc⟩), hs⟩
        have h1 := card_filter_add_card_filter_not (s := E) (fun e => e ⊆ X)
        rw [hF, card_powersetCard, hXc] at h1
        omega
    · rintro ⟨X, -, Y, hY, hcov, hcost, hcard⟩
      simp at hcost
      have hFsub : E.filter (fun e => e ⊆ X) ⊆ X.powersetCard 2 := by
        intro e he
        rw [mem_filter] at he
        exact mem_powersetCard.2 ⟨he.2, hE e he.1⟩
      have hEF : E.filter (fun e => ¬ e ⊆ X) ⊆ Y := by
        intro e he
        rw [mem_filter] at he
        by_contra hy
        apply he.2
        intro x hx
        rcases hcov x (mem_univ x) e he.1 hx with h | h
        · exact h
        · exact absurd h hy
      have h1 := card_le_card hEF
      have h2 := card_le_card hFsub
      rw [card_powersetCard] at h2
      have h3 := card_filter_add_card_filter_not (s := E) (fun e => e ⊆ X)
      have key : X.card = k := by
        by_contra hne
        have := OMA.key_ineq k hk X.card (by omega)
        omega
      refine ⟨X, key, ?_⟩
      have : E.filter (fun e => e ⊆ X) = X.powersetCard 2 :=
        eq_of_subset_of_card_le hFsub (by rw [card_powersetCard, key]; omega)
      rw [← this]; exact filter_subset _ _
  · rw [Finset.sum_congr rfl hE, Finset.sum_const, smul_eq_mul, mul_comm]
