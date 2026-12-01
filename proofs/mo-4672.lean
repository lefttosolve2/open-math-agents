import OMAStatements.S_mo_4672

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_4672.main := by
  intro p a hp
  let q := p^2 - C (a^2)
  have hpow : (p^2).natDegree = 2*p.natDegree := by rw [natDegree_pow, mul_comm]
  have hlt : (C (a^2) : Polynomial ℝ).natDegree < (p^2).natDegree := by
    rw [natDegree_C,hpow]
    omega
  have hdeg : q.natDegree = 2*p.natDegree := by
    rw [show q = p^2 - C (a^2) from rfl, natDegree_sub_eq_left_of_natDegree_lt hlt, hpow]
  have hq : q ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hdeg
    omega
  have hs : {x : ℝ | |p.eval x| = a} ⊆ q.rootSet ℝ := by
    intro x hx
    change |p.eval x| = a at hx
    rw [mem_rootSet_of_ne hq]
    change q.eval x = 0
    simp only [q, eval_pow, eval_sub, eval_C]
    rw [← hx, sq_abs, sub_self]
  exact (Set.ncard_le_ncard hs (q.rootSet_finite ℝ)).trans (hdeg ▸ q.ncard_rootSet_le ℝ)