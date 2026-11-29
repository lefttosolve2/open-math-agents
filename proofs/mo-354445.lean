import OMAStatements.S_mo_354445

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_mo_354445

private lemma main_aux : ∀ n : ℕ,
    ∑ A ∈ (Finset.Icc 1 n).powerset,
      (-1 : ℤ) ^ A.card * ((∏ x ∈ A, x).primeFactors.card : ℤ) = 0 := by
  intro n
  cases n with
  | zero =>
    simp
  | succ m =>
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 (m + 1) := by simp
    set S := (Finset.Icc 1 (m + 1)).erase 1 with hS_def
    have hIcc : Finset.Icc 1 (m + 1) = insert 1 S := (Finset.insert_erase h1).symm
    have h1S : (1 : ℕ) ∉ S := Finset.notMem_erase 1 _
    rw [hIcc, Finset.powerset_insert]
    have hdisj : Disjoint S.powerset (S.powerset.image (insert 1)) := by
      rw [Finset.disjoint_left]
      intro A hA1 hA2
      rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
      have hsub : insert 1 B ⊆ S := Finset.mem_powerset.mp hA1
      exact h1S (hsub (Finset.mem_insert_self 1 B))
    rw [Finset.sum_union hdisj]
    have hinj : Set.InjOn (insert (1 : ℕ)) (S.powerset : Set (Finset ℕ)) := by
      intro A hA B hB hab
      have hA1 : (1 : ℕ) ∉ A := fun h => h1S (Finset.mem_powerset.mp hA h)
      have hB1 : (1 : ℕ) ∉ B := fun h => h1S (Finset.mem_powerset.mp hB h)
      have := congrArg (fun T => T.erase 1) hab
      simpa [Finset.erase_insert hA1, Finset.erase_insert hB1] using this
    rw [Finset.sum_image hinj, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro A hA
    have hA1 : (1 : ℕ) ∉ A := fun h => h1S (Finset.mem_powerset.mp hA h)
    rw [Finset.card_insert_of_notMem hA1, Finset.prod_insert hA1, one_mul, pow_succ]
    ring

end OMA.S_mo_354445

theorem OMA.solution : type_of% @OMA.S_mo_354445.main := OMA.S_mo_354445.main_aux
