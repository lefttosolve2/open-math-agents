import OMAStatements.S_mo_207060
import Mathlib

/-!
# Proof of `OMA.S_mo_207060.main`

From `v + crossProduct ω p = 0` and `v + crossProduct ω q = 0`, linearity of `crossProduct`
gives `crossProduct ω (p - q) = 0`. Since `p ≠ q`, some coordinate `(p - q) i` is nonzero,
so the coefficients `![(p - q) i, -ω i]` give a nontrivial linear relation between `ω` and
`p - q`.
-/

namespace OMA.P_mo_207060

private lemma solution_aux : type_of% @OMA.S_mo_207060.main := by
  intro v ω p q hpq hp hq
  have hcross : crossProduct ω (p - q) = 0 := by
    ext i
    have hpi := congrFun hp i
    have hqi := congrFun hq i
    fin_cases i <;> simp [crossProduct] at hpi hqi ⊢ <;> linarith
  refine ⟨hcross, ?_⟩
  intro hli
  have hne : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have hex : ∃ i : Fin 3, (p - q) i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  have hcomb : (p - q) i • ω + (-ω i) • (p - q) = 0 := by
    ext j
    have h0 := congrFun hcross 0
    have h1 := congrFun hcross 1
    have h2 := congrFun hcross 2
    simp only [crossProduct, LinearMap.mk₂_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.zero_apply, Pi.sub_apply] at h0 h1 h2
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  let c : Fin 2 → ℝ := ![(p - q) i, -ω i]
  have hsum : ∑ k : Fin 2, c k • ![ω, p - q] k = 0 := by
    rw [Fin.sum_univ_two]
    exact hcomb
  have hc0 : c 0 = 0 := (Fintype.linearIndependent_iff.mp hli) c hsum 0
  exact hi hc0

end OMA.P_mo_207060

theorem OMA.solution : type_of% @OMA.S_mo_207060.main := OMA.P_mo_207060.solution_aux
