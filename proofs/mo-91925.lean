import OMAStatements.S_mo_91925

-- Problem: Constructing Markov traces simply
-- Upstream: statements/mo-91925.lean (declaration OMA.S_mo_91925.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)

open Matrix Kronecker in
theorem OMA.solution : type_of% @OMA.S_mo_91925.main := by
  intro K P I _ _ _ _ _ h R τ hR H A B hB
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hB, Matrix.mul_assoc]
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      OMA.S_mo_91925.last, Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.mem_univ, if_true]
    have key : ∀ (x : P) (x5 : I) (y : P × I) (x1 x2 : I),
        (∑ x6 : P, ∑ x7 : I, ∑ x8 : I, if x6 = x then (if x5 = x8 then A y (x6, x7) * R (x7, x8) (x1, x2) else 0) else 0)
          = ∑ x7, A y (x, x7) * R (x7, x5) (x1, x2) := by
      intro x x5 y x1 x2
      rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
      simp
    simp only [key, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x1 _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x3 _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x4 _ => ?_
    conv_lhs => enter [2, x2]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    have e : ∀ x7, (∑ x2, ∑ x5, H (x, x1) (x3, x4) * h x2 x5 * (A (x3, x4) (x, x7) * R (x7, x5) (x1, x2)))
        = H (x, x1) (x3, x4) * A (x3, x4) (x, x7) * (∑ x2, ∑ x5, h x2 x5 * R (x7, x5) (x1, x2)) := by
      intro x7
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      ring
    simp only [e, hR, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
