import OMAStatements.S_mo_445547

-- Problem: local sections in general position
-- Credit: @thejaytang

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_445547.main := by
  classical
  intro n t ht
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let p := Lagrange.basis Finset.univ t i
  have ht' : Set.InjOn t (↑(Finset.univ : Finset (Fin (n + 1))) : Set _) := ht.injOn
  have hdeg : p.natDegree < n + 1 := by
    change (Lagrange.basis Finset.univ t i).natDegree < n + 1
    rw [Lagrange.natDegree_basis ht' (Finset.mem_univ i)]
    simp
  have heval (k : Fin (n + 1)) :
      p.eval (t k) = ∑ j : Fin (n + 1), p.coeff j.val * t k ^ j.val := by
    rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
  have hcoordinate (j : Fin (n + 1)) : ∑ k, c k * t k ^ j.val = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      using congrFun hc j
  calc
    c i = ∑ k, c k * p.eval (t k) := by
      symm
      rw [Finset.sum_eq_single i]
      · simp only [p, Lagrange.eval_basis_self ht' (Finset.mem_univ i), mul_one]
      · intro k hk hki
        simp only [p, Lagrange.eval_basis_of_ne (v := t) hki.symm hk, mul_zero]
      · simp
    _ = ∑ j : Fin (n + 1), p.coeff j.val * ∑ k, c k * t k ^ j.val := by
      simp_rw [heval, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
    _ = 0 := by simp [hcoordinate]
