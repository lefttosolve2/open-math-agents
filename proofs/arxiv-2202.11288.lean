import OMAStatements.S_arxiv_2202_11288

open Matrix OMA.S_arxiv_2202_11288

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_11288.main := by
  classical
  intro n N a M hM i j hi hj
  let p (i : Fin n) (k : Fin 3) : Fin (2*n+1) :=
    ⟨2*i.val + k.val, by have := i.isLt; have := k.isLt; omega⟩
  have hrest (i : Fin n) (r : Fin (2*n+1)) :
      restriction n i r =
        (if r = p i 0 then 1/4 else 0) + (if r = p i 1 then 1/2 else 0) +
          (if r = p i 2 then 1/4 else 0) := by
    simp only [restriction, Fin.ext_iff, p, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.add_zero]
    split_ifs <;> first | omega | ring
  have hrow (i : Fin n) (g : Fin (2*n+1) → ℝ) :
      (∑ r, restriction n i r * g r) =
        1/4 * g (p i 0) + 1/2 * g (p i 1) + 1/4 * g (p i 2) := by
    simp only [hrest, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  let F (q : Fin (2*n+1)) := ∑ r : Fin (2*n+1), restriction n i r * M r q
  have hcalc : 8 * galerkin n M i j = 16 * ∑ q, restriction n j q * F q := by
    simp only [galerkin, Matrix.mul_apply, prolongation, Matrix.smul_apply,
      transpose_apply, smul_eq_mul, F, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hv (k l : Fin 3) : M (p i k) (p j l) =
      a (2*((j.val:ℤ) - (i.val:ℤ)) + (l.val:ℤ) - (k.val:ℤ)) := by
    rw [hM _ _ (by dsimp [p]; have := k.isLt; omega)
      (by dsimp [p]; have := l.isLt; omega)]
    congr 1
    simp only [p, Nat.cast_add, Nat.cast_mul]
    push_cast
    ring
  rw [hcalc, hrow j]
  dsimp only [F]
  simp_rw [hrow i, hv, Fin.val_zero, Fin.val_one, Fin.val_two]
  push_cast
  ring_nf
