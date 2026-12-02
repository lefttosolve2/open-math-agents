import OMAStatements.S_mo_304189

theorem OMA.solution : type_of% @OMA.S_mo_304189.main := by
  intro k _
  constructor
  · set F := IntermediateField.adjoin k
      {(RatFunc.X ^ 6 + RatFunc.X ^ 2 : RatFunc k), (RatFunc.X ^ 3 : RatFunc k)}
    have hu : (RatFunc.X ^ 6 + RatFunc.X ^ 2 : RatFunc k) ∈ F :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hv : (RatFunc.X ^ 3 : RatFunc k) ∈ F :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have hX : (RatFunc.X : RatFunc k) ∈ F := by
      have e : (RatFunc.X : RatFunc k) =
          RatFunc.X ^ 3 / ((RatFunc.X ^ 6 + RatFunc.X ^ 2) - (RatFunc.X ^ 3) ^ 2) := by
        have h0 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
        rw [show ((RatFunc.X : RatFunc k) ^ 6 + RatFunc.X ^ 2) - (RatFunc.X ^ 3) ^ 2 =
          RatFunc.X ^ 2 by ring]
        field_simp
      rw [e]
      exact F.div_mem hv (F.sub_mem hu (F.pow_mem hv 2))
    apply eq_top_iff.mpr
    rw [← RatFunc.adjoin_X]
    exact IntermediateField.adjoin_simple_le_iff.mpr hX
  · intro htop
    let S : Subalgebra k (Polynomial k) :=
      { carrier := {f | f.coeff 1 = 0}
        mul_mem' := fun {f g} hf hg => by
          simp only [Set.mem_ofPred_eq] at *
          simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, hf, hg]
        one_mem' := by simp [Polynomial.coeff_one]
        add_mem' := fun {f g} hf hg => by
          simp only [Set.mem_ofPred_eq] at *
          simp [hf, hg]
        zero_mem' := by simp
        algebraMap_mem' := fun c => by simp }
    have hle : Algebra.adjoin k
        {(Polynomial.X ^ 6 + Polynomial.X ^ 2 : Polynomial k), (Polynomial.X ^ 3 : Polynomial k)} ≤ S := by
      rw [Algebra.adjoin_le_iff]
      intro f hf
      rcases hf with rfl | rfl
      · show (Polynomial.X ^ 6 + Polynomial.X ^ 2 : Polynomial k).coeff 1 = 0
        simp [Polynomial.coeff_X_pow]
      · show (Polynomial.X ^ 3 : Polynomial k).coeff 1 = 0
        simp [Polynomial.coeff_X_pow]
    have hX : (Polynomial.X : Polynomial k) ∈ S := hle (htop ▸ Algebra.mem_top)
    have : (Polynomial.X : Polynomial k).coeff 1 = 0 := hX
    simp at this
