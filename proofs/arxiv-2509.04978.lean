import OMAStatements.S_arxiv_2509_04978

-- Problem: arxiv-2509.04978 (statement written in this run, statements/arxiv-2509.04978.lean)
-- Credit: @julianibarz

open scoped BigOperators TensorProduct
open OMA.S_arxiv_2509_04978

private theorem trace_as_sum {G B K : Type*} [Group G] [Fintype G] [CommRing B]
    [Field K] [Algebra K B] [Module.Finite K B] [MulSemiringAction G B]
    (split : B ⊗[K] B ≃ₐ[B] (G → B))
    (hsplit : ∀ (z : B) (g : G), split (1 ⊗ₜ[K] z) g = g • z) (z : B) :
    algebraMap K B (Algebra.trace K B z) = ∑ g : G, g • z := by
  classical
  have hmul :
      (Algebra.lmul K B z).baseChange B =
        Algebra.lmul B (B ⊗[K] B) (1 ⊗ₜ[K] z) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a b
    simp
  have hpi (f : G → B) : Algebra.trace B (G → B) f = ∑ g, f g := by
    rw [Algebra.trace_eq_matrix_trace (Pi.basisFun B G), Matrix.trace]
    apply Finset.sum_congr rfl
    intro g _
    simp [Algebra.leftMulMatrix_apply, Pi.mul_apply]
  rw [Algebra.trace_apply, ← LinearMap.trace_baseChange, hmul, ← Algebra.trace_apply,
    ← Algebra.trace_eq_of_algEquiv split, hpi]
  exact Finset.sum_congr rfl fun g _ => hsplit z g

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_04978.main := by
  classical
  intro G B _ _ _ K _ _ _ _ _ split hsplit x
  have coeff_element (a : G → B) (g : G) : (groupAlgebraElement a).coeff g = a g := by
    rfl
  constructor
  · intro h
    ext g
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, one_mul]
    simp [S_arxiv_2509_04978.resolvent, coeff_element, mul_smul]
  · ext g
    rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    simp only [reverseIndices, S_arxiv_2509_04978.resolvent, coeff_element, inv_inv,
      trace_as_sum split hsplit, smul_mul', mul_smul]
    exact Equiv.sum_comp (Equiv.inv G) (fun h : G => h • x * h • (g • x))
