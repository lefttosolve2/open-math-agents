import OMAStatements.S_mo_268216

open scoped BigOperators
open OMA.S_mo_268216

theorem OMA.solution : type_of% @OMA.S_mo_268216.main := by
  intro r s hr hs
  let lab : Fin s × Fin r ≃ Fin (r*s) :=
    (Equiv.prodComm (Fin s) (Fin r)).trans (finProdFinEquiv (m := r) (n := s))
  let G : SimpleGraph (Fin s × Fin r) := {
    Adj := fun u v => u.1 ≠ v.1
    symm := ⟨fun _ _ h => Ne.symm h⟩
    loopless := ⟨fun _ h => h rfl⟩ }
  have hl (u : Fin s × Fin r) : (lab u).val % s = u.1.val := by
    change (u.1.val + s * u.2.val) % s = u.1.val
    rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.1.isLt]
  refine ⟨G, lab, ?_, ?_⟩
  · intro u v
    change u.1 ≠ v.1 ↔ (lab u).val % s ≠ (lab v).val % s
    rw [hl, hl]
    exact not_congr Fin.ext_iff
  · refine ⟨?_, ?_⟩
    · let M : (Fin s × Fin r) → (Fin s × Fin r) → ℝ :=
        fun u v => if u.1 = v.1 then 1 else 0
      refine ⟨M, ?_, ?_, ?_⟩
      · intro u v; simp [M, eq_comm]
      · intro u v huv
        have h : u.1 = v.1 := not_not.mp huv
        simp [M, h]
      · intro x
        have hinner (a : Fin s) (b : Fin r) :
            (∑ v, M (a,b) v * x v) = ∑ c : Fin r, x (a,c) := by
          rw [Fintype.sum_prod_type]
          simp [M, Finset.sum_ite_irrel]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [hinner, ← Finset.sum_mul, ← pow_two, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro a ha
        rw [← Finset.mul_sum, mul_comm]
        simpa using (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
          (fun b => x (a,b)) (fun _ => (1:ℝ)))
    · intro t ht
      rcases ht with ⟨M, hsym, hnon, hquad⟩
      let a : Fin s := ⟨0, hs⟩
      let x : Fin s × Fin r → ℝ := fun u => if u.1 = a then 1 else 0
      have hn (b c : Fin r) : M (a,b) (a,c) = 1 := hnon _ _ (by simp [G])
      have hi (b : Fin r) : (∑ v : Fin s × Fin r, if v.1 = a then M (a,b) v else 0) = (r : ℝ) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp [hn]
      have H := hquad x
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at H
      simp [x, ite_mul, apply_ite, Finset.sum_ite_irrel, hi] at H
      have hr' : (0:ℝ) < r := by exact_mod_cast hr
      nlinarith
