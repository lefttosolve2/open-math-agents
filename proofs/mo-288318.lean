import OMAStatements.S_mo_288318
import Mathlib
open OMA.S_mo_288318 Polynomial
private theorem diagEval (P : Polynomial (Polynomial ℂ)) (s : ℂ) : (P.eval X).eval s = (P.eval (C s)).eval s := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial n c => simp [eval_monomial]
theorem OMA.solution : type_of% @OMA.S_mo_288318.main := by
  intro h
  have hd := h.mp ⟨1, 1, X, by intro s hs; simp, by intro a t; simp, by simp⟩ 1 one_ne_zero
  refine Set.disjoint_left.mp hd (show chart₁ 0 0 ∈ orbitClosure (chart₀ 1 1) from ?_) (by change (chart₁ 0 0).2 = 0; simp [chart₁])
  intro S hc ho
  obtain ⟨E,hE⟩ := hc.2
  apply (hE 0 0).2
  intro P hP
  have hz : ∀ s : ℂ, s ≠ 0 → (P.eval X).eval s = 0 := by
    intro s hs
    rw [diagEval]
    apply (hE s s).1 _ P hP
    simpa [act,chart₀,chart₁,hs] using ho (Units.mk0 s hs)⁻¹
  have he : P.eval X = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hi : ({0} : Set ℂ)ᶜ.Infinite := (Set.finite_singleton (0 : ℂ)).infinite_compl
    apply hi.mono
    intro s hs
    exact hz s (by simpa using hs)
  rw [← diagEval, he, eval_zero]
