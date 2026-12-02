import OMAStatements.S_mo_82448
import Mathlib

theorem mo82448_negEval (x : Fin 2 → ℂ) (h : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval x (MvPolynomial.bind₁ (fun i => -MvPolynomial.X i) h) =
      MvPolynomial.eval (fun i => -x i) h := by
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.bind₁_X_right, MvPolynomial.eval_X, map_neg]

theorem OMA.solution : type_of% @OMA.S_mo_82448.main := by
  refine ⟨?_, ?_⟩
  · intro s t hs ht
    simp only [OMA.S_mo_82448.f, OMA.S_mo_82448.φ]
    field_simp
    ring
  · intro h hh ⟨g, hg⟩
    set h' : MvPolynomial (Fin 2) ℂ := MvPolynomial.bind₁ (fun i => -MvPolynomial.X i) h with hh'
    have ev' : ∀ x : Fin 2 → ℂ, MvPolynomial.eval x h' = MvPolynomial.eval (fun i => -x i) h := by
      intro x
      rw [hh']
      exact mo82448_negEval x h
    have h'ne : h' ≠ 0 := by
      intro h0
      apply hh
      apply MvPolynomial.funext
      intro x
      have := ev' (fun i => -x i)
      rw [h0] at this
      simp at this
      simp [← this]
    have hP : MvPolynomial.X 0 * MvPolynomial.X 1 * h * h' ≠ (0 : MvPolynomial (Fin 2) ℂ) := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) hh) h'ne <;> exact MvPolynomial.X_ne_zero _
    obtain ⟨x, hx⟩ : ∃ x : Fin 2 → ℂ,
        MvPolynomial.eval x (MvPolynomial.X 0 * MvPolynomial.X 1 * h * h') ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hP (MvPolynomial.funext (fun x => by simp only [hc x, map_zero]))
    have hxx : x = ![x 0, x 1] := by
      funext i; fin_cases i <;> rfl
    simp only [map_mul, MvPolynomial.eval_X, ev', mul_ne_zero_iff] at hx
    obtain ⟨⟨⟨hs, ht⟩, h1⟩, h2⟩ := hx
    have e1 := hg (x 0) (x 1) hs ht (by rw [← hxx]; exact h1)
    have e2 := hg (-x 0) (-x 1) (neg_ne_zero.mpr hs) (neg_ne_zero.mpr ht) (by
      have : (fun i => -x i) = ![-x 0, -x 1] := by funext i; fin_cases i <;> rfl
      rw [← this]; exact h2)
    have hφ : OMA.S_mo_82448.φ (-x 0) (-x 1) = OMA.S_mo_82448.φ (x 0) (x 1) := by
      simp only [OMA.S_mo_82448.φ, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> field_simp
    rw [hφ, e1] at e2
    have := congrArg Prod.fst e2
    simp at this
    exact hs (by linear_combination this / 2)

