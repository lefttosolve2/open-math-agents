import OMAStatements.S_mo_143083

open Finset OMA.S_mo_143083

private theorem even_period_of_even_mixed {n : ℕ} (A : Fin n → Fin n → ℤ)
    (hMixed : ∀ i j, i ≠ j → 2 ∣ A i j + A j i)
    (P : Fin n → Fin n → ℤ) (hSymm : ∀ i j, P i j = P j i)
    (hDiag : ∀ i, 2 ∣ P i i) :
    2 ∣ period A P := by
  induction n with
  | zero => simp [period]
  | succ n ih =>
    have diagonal : 2 ∣ A 0 0 * P 0 0 := (hDiag 0).mul_left _
    have mixed : 2 ∣ ∑ i : Fin n, (A 0 i.succ + A i.succ 0) * P 0 i.succ := by
      apply Finset.dvd_sum
      intro i _
      exact (hMixed 0 i.succ (Fin.succ_ne_zero i).symm).mul_right _
    have tail : 2 ∣ period (fun i j => A i.succ j.succ) (fun i j => P i.succ j.succ) :=
      ih _ (fun i j hij => hMixed _ _ ((Fin.succ_injective n).ne hij)) _
        (fun i j => hSymm _ _) (fun i => hDiag _)
    have split : period A P =
        A 0 0 * P 0 0 + (∑ i : Fin n, (A 0 i.succ + A i.succ 0) * P 0 i.succ) +
          period (fun i j => A i.succ j.succ) (fun i j => P i.succ j.succ) := by
      simp only [period, Fin.sum_univ_succ, add_mul, Finset.sum_add_distrib, hSymm _ 0]
      ac_rfl
    rw [split]
    exact (dvd_add diagonal mixed).add tail

theorem OMA.solution : type_of% @OMA.S_mo_143083.main := by
  intro n A
  have pairings_to_hyperbolic
      (h : ∀ P : Fin n → Fin n → ℤ, (∀ i j, P i j = P j i) →
        (∀ i, 2 ∣ P i i) → 2 ∣ period A P)
      (u v : Fin n → ℤ) :
      2 ∣ period A (fun i j => u i * v j + v i * u j) := by
    apply h
    · intro i j
      ring
    · intro i
      exact ⟨u i * v i, by ring⟩
  have hyperbolic_to_mixed
      (h : ∀ u v : Fin n → ℤ, 2 ∣ period A (fun i j => u i * v j + v i * u j)) :
      ∀ i j, i ≠ j → 2 ∣ A i j + A j i := by
    intro i j _
    simpa [period, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite] using
      h (fun k => if k = i then 1 else 0) (fun k => if k = j then 1 else 0)
  exact ⟨⟨fun h => hyperbolic_to_mixed (pairings_to_hyperbolic h),
      even_period_of_even_mixed A⟩,
    ⟨hyperbolic_to_mixed, fun h => pairings_to_hyperbolic (even_period_of_even_mixed A h)⟩⟩
