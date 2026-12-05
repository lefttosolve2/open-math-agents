import OMAStatements.S_mo_480102

open OMA.S_mo_480102
open scoped BigOperators

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_480102.main := by
  intro k N M c X label upper w _ hu x approx
  classical
  let U (b : Fin k → Fin M) := ∏ i, upper (b i)
  let W (a : Fin k → Fin N) := ∏ i, w i (a i)
  let l (a : Fin k → Fin N) := label ∘ a
  have happrox : approx = ∑ a : Fin k → Fin N, if U (l a) ≤ X then W a else 0 := by
    dsimp [approx]
    simp_rw [Fintype.prod_sum]
    have hprod (b : Fin k → Fin M) (a : Fin k → Fin N) :
        (∏ i, if label (a i) = b i then w i (a i) else 0) =
          if l a = b then W a else 0 := by
      split_ifs with h
      · simp [← h, l, W]
      · have hne : ∃ i, label (a i) ≠ b i := by
          by_contra! hEq
          exact h (funext hEq)
        obtain ⟨i, hi⟩ := hne
        exact prod_eq_zero (mem_univ i) (if_neg hi)
    simp_rw [hprod]
    rw [show (∑ b : Fin k → Fin M, if U b ≤ X then
        ∑ a : Fin k → Fin N, if l a = b then W a else 0 else 0) =
        ∑ b : Fin k → Fin M, ∑ a : Fin k → Fin N,
        if U b ≤ X then (if l a = b then W a else 0) else 0 from by
      apply sum_congr rfl
      intro b _
      split_ifs <;> simp]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    by_cases h : U (l a) ≤ X
    · rw [if_pos h, sum_eq_single (l a)]
      · simp [h]
      · intro b _ hb
        by_cases hu : U b ≤ X <;> simp [hu, Ne.symm hb]
      · simp
    · rw [if_neg h]
      apply sum_eq_zero
      intro b _
      by_cases hb : l a = b
      · subst b
        simp [h]
      · by_cases hu : U b ≤ X <;> simp [hu, hb]
  rw [happrox, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  have hlow : x a ≤ U (l a) := by
    apply prod_le_prod
    · intro i _
      positivity
    · exact fun i _ => (hu (a i)).1
  have hhigh : U (l a) ≤ c ^ k * x a := by
    rw [← show (∏ _ : Fin k, c) = c ^ k by simp, ← prod_mul_distrib]
    apply prod_le_prod
    · exact fun i _ => (by positivity : 0 ≤ ((a i).val + 1 : ℝ)).trans (hu (a i)).1
    · exact fun i _ => (hu (a i)).2
  by_cases hx : x a ≤ X
  · by_cases hb : U (l a) ≤ X
    · simp only [hx, hb, if_true, W, sub_self, abs_zero, and_true]
      split_ifs <;> positivity
    · simp [hx, hb, (lt_of_not_ge hb).trans_le hhigh, W]
  · have hb : ¬ U (l a) ≤ X := fun h => hx (hlow.trans h)
    simp [hx, hb]
