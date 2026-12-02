import OMAStatements.S_mo_511202
import Mathlib
open OMA.S_mo_511202
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511202.main) := by
  intro H
  obtain ⟨C,hneg,_,⟨s,t,hst,hne⟩,h⟩ := (H (-1) 1 1 (by norm_num)).2 (Or.inr (by norm_num))
  dsimp at h
  simp only [neg_add_cancel, zero_mul, one_mul, sub_self, add_zero] at h
  have base (n : ℕ) (hn : 0 < n) : C n 0 = 0 := by
    have e := h (n+1) 0
    push_cast at e
    have z₁ (k : ℤ) : C k (-1) = 0 := hneg _ _ (Or.inr (by decide))
    have z₂ (k : ℤ) : C k (-2) = 0 := hneg _ _ (Or.inr (by decide))
    simpa [z₁,z₂, Nat.ne_of_gt hn] using e
  have allz (j : ℕ) : ∀ i : ℕ, 0 < i+j → C i j = 0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro i hij
      by_cases hj : j = 0
      · subst j; exact base i (by omega)
      have low (k l : ℤ) (hl : l < j) (hk : 0 ≤ k) (hp : 0 < k+l) : C k l = 0 := by
        by_cases hn : l < 0
        · exact hneg _ _ (Or.inr hn)
        · have q := ih l.toNat (by omega) k.toNat (by omega)
          simpa [Int.toNat_of_nonneg hk, Int.toNat_of_nonneg (le_of_not_gt hn)] using q
      induction i with
      | zero =>
        have e := h 0 j
        push_cast at e
        have z := hneg (-1) (j:ℤ) (Or.inl (by decide))
        by_cases h1 : j = 1
        · subst j; norm_num [hneg 1 (-1) (Or.inr (by decide)),hneg (-1) 1 (Or.inl (by decide))] at e; exact e
        · have q := low 1 (j-2) (by omega) (by decide) (by omega)
          simp [q,z] at e
          exact e.resolve_left hj
      | succ n ih' =>
        have e := h (n+1) j
        push_cast at e
        have q : C ((n:ℤ)+1+1) (j-2) = 0 := low _ _ (by omega) (by omega) (by omega)
        have w : C ((n:ℤ)+1) (j-1) = 0 := low _ _ (by omega) (by omega) (by omega)
        simp [q,w,ih' (by omega)] at e
        exact e.resolve_left hj
  exact hne (allz t s hst)
