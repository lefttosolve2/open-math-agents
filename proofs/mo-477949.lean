import OMAStatements.S_mo_477949

open OMA.S_mo_477949

theorem OMA.solution : type_of% @OMA.S_mo_477949.main := by
  intro g B p hB x w e
  have hB' : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  unfold cost
  calc
    _ = ∑ s : Fin g, ∑ k : Fin B, ∑ j : Fin p, w j * x (e (s,k)) j := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (Fin B)))]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum]
      field_simp
    _ = ∑ i : Fin (g * B), ∑ j : Fin p, w j * x i j := by
      rw [← Fintype.sum_prod_type (f := fun q : Fin g × Fin B => ∑ j : Fin p, w j * x (e q) j)]
      exact Fintype.sum_equiv e _ _ fun _ => rfl
