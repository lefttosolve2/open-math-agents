import OMAStatements.S_mo_335193
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_335193.main := by
  intro V _ _ G _
  classical
  ext v w
  simp only [Matrix.mul_apply, Matrix.transpose_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
    OMA.S_mo_335193.orientedIncidence]
  by_cases hvw : v = w
  · subst hvw
    have h1 : ∀ e : Sym2 V, ((if e ∈ G.incidenceSet v then (if v = e.out.1 then (1:ℤ) else -1) else 0) *
        (if e ∈ G.incidenceSet v then (if v = e.out.1 then (1:ℤ) else -1) else 0)) =
        if e ∈ G.incidenceSet v then 1 else 0 := by
      intro e
      split_ifs <;> norm_num
    simp only [h1, Finset.sum_boole, if_true, SimpleGraph.irrefl,
      if_false, sub_zero]
    rw [← G.card_incidenceFinset_eq_degree]
    norm_cast
    congr 1
    ext e
    simp [SimpleGraph.mem_incidenceFinset]
  · simp only [hvw, if_false]
    rw [Finset.sum_eq_single s(v, w)]
    · by_cases ha : G.Adj v w
      · have hm1 : s(v, w) ∈ G.incidenceSet v := (G.mem_incidenceSet v w).2 ha
        have hm2 : s(v, w) ∈ G.incidenceSet w := by
          rw [Sym2.eq_swap]; exact (G.mem_incidenceSet w v).2 ha.symm
        rw [if_pos hm1, if_pos hm2, if_pos ha]
        have hq : s((s(v, w)).out.1, (s(v, w)).out.2) = s(v, w) := Quot.out_eq _
        rcases Sym2.eq_iff.1 hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [if_pos h1.symm, if_neg (fun h => hvw (h.trans h1).symm)]
          norm_num
        · rw [if_neg (fun h => hvw (h.trans h1)), if_pos h1.symm]
          norm_num
      · have : s(v, w) ∉ G.incidenceSet v := fun h => ha ((G.mem_incidenceSet v w).1 h)
        rw [if_neg this, if_neg ha]; simp
    · intro e _ he
      have hn : ¬ (e ∈ G.incidenceSet v ∧ e ∈ G.incidenceSet w) := fun h =>
        he ((Sym2.mem_and_mem_iff hvw).1 ⟨h.1.2, h.2.2⟩)
      by_cases h1 : e ∈ G.incidenceSet v
      · have h2 : e ∉ G.incidenceSet w := fun h2 => hn ⟨h1, h2⟩
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · simp
