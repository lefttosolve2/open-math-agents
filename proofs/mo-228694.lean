import OMAStatements.S_mo_228694

import Mathlib
 
theorem OMA.solution : type_of% @OMA.S_mo_228694.main := by
  intro n hn
  let tr : (Fin n → Fin n → Bool) ≃ (Fin n → Fin n → Bool) :=
    ⟨fun M i j => M j i, fun M i j => M j i, fun _ => rfl, fun _ => rfl⟩
  let d (M : Fin n → Fin n → Bool) (i j : Fin n) : ℤ :=
    (∑ k : Fin n, if M i k then (1 : ℤ) else 0) -
      ∑ k : Fin n, if M k j then (1 : ℤ) else 0
  let w (M : Fin n → Fin n → Bool) : ℤ := ∏ i, ∏ j, d M i j
  have hneg (M : Fin n → Fin n → Bool) : w (tr M) = -w M := by
    have hd (i j : Fin n) : d (tr M) i j = -d M j i := by
      change (_ - _ : ℤ) = -(_ - _)
      exact (neg_sub _ _).symm
    have hs : (∏ i : Fin n, ∏ j : Fin n, d M j i) = w M :=
      Finset.prod_comm
    change (∏ i : Fin n, ∏ j : Fin n, d (tr M) i j) = -w M
    simp only [hd, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, hn.neg_one_pow,
      neg_one_mul]
    rw [hs]
  have hsum := Equiv.sum_comp tr w
  simp only [hneg, Finset.sum_neg_distrib] at hsum
  change (∑ M, w M) = 0
  omega