import OMAStatements.S_mo_498843
import Mathlib
open Finset Polynomial SimpleGraph

namespace OMA.P_mo_498843
open OMA.S_mo_498843

lemma eval_overlap (n : ℕ) : (overlapPolynomial n).eval 1 = 0 := by
  classical
  unfold overlapPolynomial
  rw [eval_finsetSum]
  apply sum_eq_zero
  intro F hF
  have hne : F ≠ ∅ := (mem_erase.mp hF).1
  have hpos : F.card ≠ 0 := by
    intro h0
    exact hne (card_eq_zero.mp h0)
  simp [eval_mul, eval_pow, zero_pow hpos]

lemma two_le_card : 1 < (connectedGraphs 2).card := by
  classical
  rw [one_lt_card]
  refine ⟨⊤, ?_, pathGraph 3, ?_, ?_⟩
  · unfold connectedGraphs
    convert (mem_filter.mpr ⟨mem_univ _, connected_top (V := Fin (2 + 1))⟩)
  · unfold connectedGraphs
    convert (mem_filter.mpr ⟨mem_univ _, pathGraph_connected 2⟩)
  · intro h
    have h1 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by simp
    rw [h, pathGraph_adj] at h1
    simp at h1

end OMA.P_mo_498843

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498843.main) := by
  intro h
  have h2 := congrArg (eval 1) (h 2).2
  rw [OMA.P_mo_498843.eval_overlap] at h2
  unfold OMA.S_mo_498843.distributionPolynomial at h2
  simp only [eval_sub, eval_finsetSum, eval_pow,
    eval_X, one_pow, eval_one, sum_const, nsmul_eq_mul,
    mul_one] at h2
  have := OMA.P_mo_498843.two_le_card
  have h3 : ((OMA.S_mo_498843.connectedGraphs 2).card : ℤ) = 1 := by
    convert (sub_eq_zero.mp h2) using 2
  omega
