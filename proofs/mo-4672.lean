import OMAStatements.S_mo_4672

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_4672.main := by
  intro p a hp
  let q := p^2 - C (a^2)
  have d : q.natDegree = 2*p.natDegree := by simp only [q,natDegree_sub_C,natDegree_pow,Nat.mul_comm]
  have hq : q ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [d]; omega)
  rw [← d]
  refine (Set.ncard_le_ncard ?_ (q.rootSet_finite ℝ)).trans (q.ncard_rootSet_le ℝ)
  intro x hx
  change |p.eval x| = a at hx
  rw [mem_rootSet_of_ne hq]
  change q.eval x = 0
  simp [q, ← hx, sq_abs]
