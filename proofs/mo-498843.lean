import OMAStatements.S_mo_498843
import Mathlib

/-- The star on three vertices with centre `0`. -/
def Mo498843.starG : SimpleGraph (Fin 3) := SimpleGraph.fromRel (fun a _ => a = 0)

theorem Mo498843.starG_connected : Mo498843.starG.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w => ?_⟩
  by_cases hw : w = 0
  · subst hw; exact SimpleGraph.Reachable.refl _
  · apply SimpleGraph.Adj.reachable
    simp [Mo498843.starG, SimpleGraph.fromRel_adj, Ne.symm hw]

theorem Mo498843.starG_ne_top : (⊤ : SimpleGraph (Fin 3)) ≠ Mo498843.starG := by
  intro h
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by
    rw [SimpleGraph.top_adj]; decide
  rw [h] at h12
  simp [Mo498843.starG, SimpleGraph.fromRel_adj] at h12

open OMA.S_mo_498843 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498843.main) := by
  classical
  intro h
  have h2 := (h 2).2
  have e := congrArg (Polynomial.eval 1) h2
  have ho : Polynomial.eval 1 (overlapPolynomial 2) = 0 := by
    unfold overlapPolynomial
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_eq_zero
    intro F hF
    have hne : F ≠ ∅ := (Finset.mem_erase.mp hF).1
    have hc : F.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    simp [hc]
  have hd : Polynomial.eval 1 (distributionPolynomial 2) =
      ((connectedGraphs 2).card : ℤ) - 1 := by
    unfold distributionPolynomial
    simp [Polynomial.eval_finsetSum]
  have hcard : 1 < (connectedGraphs 2).card := by
    rw [Finset.one_lt_card]
    refine ⟨⊤, ?_, Mo498843.starG, ?_, Mo498843.starG_ne_top⟩
    · unfold connectedGraphs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.connected_top⟩
    · unfold connectedGraphs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Mo498843.starG_connected⟩
  rw [hd, ho] at e
  have : ((connectedGraphs 2).card : ℤ) = 1 := by linarith
  have : (connectedGraphs 2).card = 1 := by exact_mod_cast this
  omega
