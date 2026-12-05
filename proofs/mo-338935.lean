import OMAStatements.S_mo_338935
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open MvPolynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_338935.main := by
  intro p hp f
  have hp2 := hp.out.two_le
  let d := Nat.sqrt (2 * p - 1)
  have hl : d * d ≤ 2 * p - 1 := Nat.sqrt_le _
  have hu : 2 * p - 1 < (d + 1) * (d + 1) := Nat.lt_succ_sqrt _
  refine ⟨d, (Real.lt_sqrt (by positivity)).2 ?_, ?_⟩
  · have : d * d < 2 * p := by omega
    exact_mod_cast (show d ^ 2 < 2 * p by simpa [pow_two])
  let S : Finset (ℕ × ℕ) := (range (d + 1)).biUnion antidiagonal
  have hcard : S.card * 2 = (d + 2) * (d + 1) := by
    have hdj : ∀ a ∈ range (d + 1), ∀ b ∈ range (d + 1),
        a ≠ b → Disjoint (antidiagonal a) (antidiagonal b) := by
      intro a _ b _ hab
      exact disjoint_left.2 fun x ha hb => hab
        ((HasAntidiagonal.mem_antidiagonal.1 ha).symm.trans
          (HasAntidiagonal.mem_antidiagonal.1 hb))
    change ((range (d + 1)).biUnion antidiagonal).card * 2 = _
    rw [card_biUnion hdj]
    simp only [Nat.card_antidiagonal]
    simpa [sum_range_succ'] using sum_range_id_mul_two (d + 2)
  have hlow : 2 * p ≤ (d + 1) * (d + 1) := by omega
  have hs : p < S.card := by nlinarith
  let mon : S → (Fin 2 →₀ ℕ) := fun m => Finsupp.equivFunOnFinite.symm ![m.1.1, m.1.2]
  have hm : Function.Injective mon := by
    intro a b h
    exact Subtype.ext (Prod.ext (congrArg (fun v : Fin 2 →₀ ℕ => v 0) h)
      (congrArg (fun v : Fin 2 →₀ ℕ => v 1) h))
  let v (m : S) (x : ZMod p) := eval ![x, f x] (monomial (mon m) 1)
  have hv : ¬ LinearIndependent (ZMod p) v := by
    intro h
    have := h.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card, ZMod.card, Fintype.card_coe] at this
    omega
  obtain ⟨c, hc, m₀, hm₀⟩ := Fintype.not_linearIndependent_iff.1 hv
  refine ⟨∑ m : S, monomial (mon m) (c m), ?_, ?_, ?_⟩
  · intro h
    apply hm₀
    simpa [coeff_sum, coeff_monomial, hm.eq_iff] using congrArg (coeff (mon m₀)) h
  · apply (totalDegree_finsetSum _ _).trans
    refine Finset.sup_le fun m _ => (totalDegree_monomial_le _ _).trans ?_
    have h := m.2
    simp only [S, mem_biUnion, mem_range, HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨k, hk, he⟩ := h
    simpa [mon, Finsupp.sum_fintype, Fin.sum_univ_two] using (show m.1.1 + m.1.2 ≤ d by omega)
  · intro x
    simpa [v, map_sum, eval_monomial, smul_eq_mul, Finset.sum_apply, Pi.smul_apply] using
      congrFun hc x
