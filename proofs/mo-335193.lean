import OMAStatements.S_mo_335193
import Mathlib

open Matrix

namespace OMA335193

open OMA.S_mo_335193

theorem solution_aux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    orientedIncidence G * (orientedIncidence G)ᵀ = G.lapMatrix ℤ := by
  ext v w
  simp only [Matrix.mul_apply, Matrix.transpose_apply, SimpleGraph.lapMatrix,
    SimpleGraph.degMatrix, Matrix.sub_apply, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
  by_cases hvw : v = w
  · subst hvw
    simp only [if_true, G.irrefl, if_false, sub_zero]
    have : ∀ e : Sym2 V, orientedIncidence G v e * orientedIncidence G v e =
        if e ∈ G.incidenceFinset v then 1 else 0 := by
      intro e
      simp only [orientedIncidence, SimpleGraph.mem_incidenceFinset]
      split_ifs <;> simp
    simp_rw [this]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter,
      SimpleGraph.card_incidenceFinset_eq_degree]
  · simp only [hvw, if_false, zero_sub]
    rw [Finset.sum_eq_single s(v, w)]
    · by_cases hadj : G.Adj v w
      · have h1 : s(v, w) ∈ G.incidenceSet v := (G.mem_incidenceSet v w).2 hadj
        have h2 : s(v, w) ∈ G.incidenceSet w := by
          rw [Sym2.eq_swap]; exact (G.mem_incidenceSet w v).2 hadj.symm
        simp only [orientedIncidence, h1, h2, if_true, hadj]
        have hmem : (s(v, w)).out.1 ∈ s(v, w) := Sym2.out_fst_mem _
        rw [Sym2.mem_iff] at hmem
        rcases hmem with h | h
        · rw [h]; simp [hvw, Ne.symm hvw]
        · rw [h]; simp [hvw, Ne.symm hvw]
      · have h1 : s(v, w) ∉ G.incidenceSet v := fun h => hadj ((G.mem_incidenceSet v w).1 h)
        simp [orientedIncidence, h1, hadj]
    · intro e _ hne
      by_cases h1 : e ∈ G.incidenceSet v
      · by_cases h2 : e ∈ G.incidenceSet w
        · exfalso
          exact hne ((Sym2.mem_and_mem_iff hvw).1 ⟨h1.2, h2.2⟩)
        · simp [orientedIncidence, h2]
      · simp [orientedIncidence, h1]
    · intro h; exact absurd (Finset.mem_univ _) h

end OMA335193

theorem OMA.solution : type_of% @OMA.S_mo_335193.main := fun G _ => OMA335193.solution_aux G
