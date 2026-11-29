import OMAStatements.S_mo_268216

open OMA.S_mo_268216

theorem OMA.solution : type_of% @OMA.S_mo_268216.main := by
  intro r s hr hs
  let G : SimpleGraph (Fin s × Fin r) :=
    { Adj := fun u v => u.1 ≠ v.1
      symm := ⟨fun _ _ h => Ne.symm h⟩
      loopless := ⟨fun _ => not_ne_iff.mpr rfl⟩ }
  let label := (Equiv.prodComm (Fin s) (Fin r)).trans finProdFinEquiv
  refine ⟨G, label, ?_, ?_, ?_⟩
  · intro u v
    change u.1 ≠ v.1 ↔ _ 
    have hlabel (w : Fin s × Fin r) : (label w).val % s = w.1.val := by
      change (w.1.val + s * w.2.val) % s = _
      simp [Nat.mod_eq_of_lt w.1.isLt]
    rw [hlabel, hlabel]
    exact not_congr Fin.ext_iff
  · let M (u v : Fin s × Fin r) : ℝ := if u.1 = v.1 then 1 else 0
    refine ⟨M, fun u v => by simp [M, eq_comm], ?_, ?_⟩
    · intro u v h
      change ¬ u.1 ≠ v.1 at h
      simp [M, not_not.mp h]
    · intro x
      have hcs (i : Fin s) : (∑ j : Fin r, x (i, j)) ^ 2 ≤
          (r : ℝ) * ∑ j : Fin r, (x (i, j)) ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : Fin r => (1 : ℝ)) (fun j => x (i, j))
      simp only [Fintype.sum_prod_type, M]
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      simpa [← Finset.sum_mul, pow_two] using hcs i
  · intro t ht
    obtain ⟨M, _, hon, hb⟩ := ht
    let a : Fin s := ⟨0, hs⟩
    let x (w : Fin s × Fin r) : ℝ := if w.1 = a then 1 else 0
    have hOne (i j : Fin r) : M (a, i) (a, j) = 1 := hon _ _ (by change ¬ a ≠ a; simp)
    have innerS (u : Fin s × Fin r) :
        (∑ v, M u v * x v) = ∑ j : Fin r, M u (a,j) := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · simp [x]
      · intro b _ hba
        simp [x, hba]
      · simp
    have numer : (∑ u, x u * ∑ v, M u v * x v) = (r : ℝ) * r := by
      simp_rw [innerS]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp [x, hOne]
      · intro b _ hba
        simp [x, hba]
      · simp
    have denom : (∑ u, (x u)^2) = (r : ℝ) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · simp [x]
      · intro b _ hba
        simp [x, hba]
      · simp
    have h := hb x
    rw [numer, denom] at h
    exact le_of_mul_le_mul_right h (by exact_mod_cast hr : (0 : ℝ) < r)
