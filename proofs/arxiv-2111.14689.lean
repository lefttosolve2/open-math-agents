import OMAStatements.S_arxiv_2111_14689

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_14689.main := by
  intro G _ _ σ n
  intro e
  have hsum : ∑ g : G, MonoidAlgebra.of ℚ G (σ * g) = ∑ g : G, MonoidAlgebra.of ℚ G g :=
    Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)
  have h : (1 - MonoidAlgebra.of ℚ G σ) * e = 0 := by
    simp only [e, mul_smul_comm, sub_mul, one_mul, Finset.mul_sum, ← map_mul]
    rw [Finset.sum_sub_distrib, hsum, sub_self, smul_zero]
  have h2 : (1 - MonoidAlgebra.of ℚ G σ) * (1 - e) = 1 - MonoidAlgebra.of ℚ G σ := by
    rw [mul_sub, h, mul_one, sub_zero]
  induction n with
  | zero => rw [pow_zero, mul_one]
  | succ k ih => rw [pow_succ', ← mul_assoc, h2, ih]
