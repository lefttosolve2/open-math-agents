import OMAStatements.S_mo_491013

-- Problem: injectivity of K[S_n] -> End(V^{tensor r}) (MathOverflow 491013, second answer)
-- Credit: @yhay81
-- Counterexample: n = 3, r = 2. For g = (0, 1), sigma o g determines sigma (a permutation of
-- Fin 3 fixing 0 and 1 is the identity), so the entry at (sigma o g, g) of sum c_tau P tau is
-- c_sigma: the six matrices are linearly independent although r = 2 < 3 = n.

open OMA.S_mo_491013

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491013.main) := by
  intro h
  have key : ∀ σ τ : Equiv.Perm (Fin 3), (⇑σ ∘ ![(0 : Fin 3), 1] = ⇑τ ∘ ![(0 : Fin 3), 1]) → σ = τ := by
    decide
  have hli : LinearIndependent ℚ (P 3 2) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc σ
    have e := congrFun (congrFun hc (⇑σ ∘ ![(0 : Fin 3), 1])) ![(0 : Fin 3), 1]
    simp only [Matrix.sum_apply, Matrix.smul_apply, P, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Matrix.zero_apply] at e
    rw [Finset.sum_eq_single σ (fun τ _ hτ => if_neg (fun h' => hτ (key σ τ h').symm))
      (fun h' => absurd (Finset.mem_univ σ) h'), if_pos rfl] at e
    exact e
  have := (h 3 2 (by norm_num)).1 hli
  omega
