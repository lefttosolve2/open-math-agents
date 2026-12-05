import OMAStatements.S_mo_334431
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_334431.main := by
  refine ⟨?_, ?_⟩
  · intro R _ a d n
    unfold OMA.S_mo_334431.consecutive
    rw [two_mul, Finset.prod_range_add]
    congr 1
    have := map_prod (Polynomial.compRingHom (X - C ((n : R) * d) : R[X]))
      (fun i : ℕ => (X - C (a + (i : R) * d) : R[X])) (Finset.range n)
    simp only [Polynomial.coe_compRingHom_apply] at this
    rw [this]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [sub_comp, X_comp, C_comp]
    push_cast
    simp only [C_add, C_mul, map_natCast]
    ring
  · intro R _ p c n hp hf k hk
    rw [← taylor_apply, taylor_coeff, eval_eq_sum_range' (n := n - k + 1)]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [hasseDeriv_coeff]
      have hl' : l ≤ n := by have := Finset.mem_range.1 hl; omega
      have hkl : k + l ≤ n := by have := Finset.mem_range.1 hl; omega
      have h1 : ((l.factorial : ℕ) : R) ≠ 0 := hf l hl'
      have h2 := Nat.add_choose_mul_factorial_mul_factorial l k
      have h3 : (((l + k).choose k : ℕ) : R) * (l.factorial : R) * (k.factorial : R) = ((l + k).factorial : R) := by
        have h4 := congrArg (Nat.cast : ℕ → R) h2
        rw [Nat.cast_mul, Nat.cast_mul] at h4
        exact h4
      rw [add_comm l k] at h3 ⊢
      field_simp
      rw [← h3]
      ring
    · calc (hasseDeriv k p).natDegree ≤ p.natDegree - k := natDegree_hasseDeriv_le _ _
        _ < n - k + 1 := by omega
