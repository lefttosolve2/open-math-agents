import FormalConjectures.ErdosProblems.«954»

/-! The zero-row injection of the previous proof, using stability proved by
descending through the stages only while the index is already defined. -/
open Erdos954 Finset in
theorem OMA.solution : type_of% @Erdos954.erdos_954.variants.lower := by
  intro x
  by_contra! h
  have e (k i) (hi : i ≤ k + 1) : rosenAux k i = rosen i := by
    induction k with
    | zero => interval_cases i <;> rfl
    | succ k ih =>
      by_cases t : i = k + 2
      · subst i; simp [rosen,rosenAux]
      simp [rosenAux,t,ih (by omega)]
  apply h.not_ge
  refine le_trans (by simp) (card_le_card_of_injOn (s := Icc 1 x)
    (fun i => (0,i)) ?_ (by simp [Set.InjOn]))
  rintro (_|_|k) hi <;> simp [rosen_zero,rosen_one] at hi ⊢
  · omega
  refine ⟨by omega, ?_⟩
  simp only [← e (k+1) _ le_rfl, rosenAux, if_pos]
  apply Nat.sInf_le
  refine lt_of_le_of_lt (card_le_card fun p hp => ?_) h
  simp at hp ⊢
  grind
