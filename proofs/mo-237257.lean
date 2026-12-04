import OMAStatements.S_mo_237257
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_237257.main := by
  intro Ω _ μ n X c v hL hI hv
  have h1 : (fun ω => c * ∑ i, X i ω) = fun ω => c * (∑ i, X i) ω := by
    funext ω
    simp [Finset.sum_apply]
  rw [h1, ProbabilityTheory.variance_const_mul,
    ProbabilityTheory.IndepFun.variance_sum (fun i _ => hL i) (fun i _ j _ hij => hI i j hij)]
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring
