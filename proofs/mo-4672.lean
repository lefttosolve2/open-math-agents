import OMAStatements.S_mo_4672
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_4672.main := by
  classical
  intro p a hp
  let q : Polynomial ℝ := p ^ 2 - Polynomial.C (a ^ 2)
  have hdeg : q.natDegree = 2 * p.natDegree := by
    dsimp [q]
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_pow]
  have hq : q ≠ 0 := by
    intro hz
    have hz0 : q.natDegree = 0 := by simp [hz]
    omega
  have hsub : {x : ℝ | |p.eval x| = a} ⊆ (q.roots.toFinset : Set ℝ) := by
    intro x hx
    have heq : (p.eval x) ^ 2 = a ^ 2 := by
      have he := congrArg (fun t : ℝ => t ^ 2) hx
      simpa [sq_abs] using he
    have hroot : q.IsRoot x := by
      rw [Polynomial.IsRoot.def]
      dsimp [q]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C]
      linarith
    simp only [Finset.mem_coe]
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hroot)
  have hcard : Set.ncard {x : ℝ | |p.eval x| = a} ≤ q.roots.toFinset.card := by
    have h := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    simpa using h
  have hcard2 : q.roots.toFinset.card ≤ q.roots.card := Multiset.toFinset_card_le _
  have hcard3 : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
  omega
