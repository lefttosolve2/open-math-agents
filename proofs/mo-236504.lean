import OMAStatements.S_mo_236504
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

-- Problem: the graph of cos is not algebraic (MathOverflow 236504)
-- Credit: @yhay81
-- For c ∈ [-1,1], x ↦ P(x, c) vanishes at arccos c + 2πk for all k, so it is the zero
-- polynomial; then for each x, y ↦ P(x, y) vanishes on [-1,1], so it is zero; so P = 0.

namespace OMA.P236504

theorem eval_aeval (P : MvPolynomial (Fin 2) ℝ) (f : Fin 2 → Polynomial ℝ) (t : ℝ) :
    Polynomial.eval t (MvPolynomial.aeval f P) = MvPolynomial.eval (fun i => (f i).eval t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem zero_of_infinite (g : Polynomial ℝ) (S : Set ℝ) (hS : S.Infinite)
    (h : ∀ t ∈ S, g.eval t = 0) : g = 0 :=
  Polynomial.eq_zero_of_infinite_isRoot g (hS.mono fun t ht => h t ht)

theorem vanish (P : MvPolynomial (Fin 2) ℝ) (hP : ∀ x : ℝ, MvPolynomial.eval ![x, Real.cos x] P = 0) :
    P = 0 := by
  -- step A: P(x, c) = 0 for c ∈ [-1,1]
  have hA : ∀ c ∈ Set.Icc (-1 : ℝ) 1, ∀ x, MvPolynomial.eval ![x, c] P = 0 := by
    intro c hc x
    set g := MvPolynomial.aeval ![Polynomial.X, Polynomial.C c] P
    have hg : ∀ t, g.eval t = MvPolynomial.eval ![t, c] P := by
      intro t
      rw [eval_aeval]
      have e : (fun i => Polynomial.eval t (![Polynomial.X, Polynomial.C c] i)) = ![t, c] := by
        funext i; fin_cases i <;> simp
      rw [e]
    have hinf : (Set.range fun k : ℕ => Real.arccos c + 2 * Real.pi * k).Infinite := by
      apply Set.infinite_range_of_injective
      intro k l hkl
      have := Real.pi_pos
      have : (k : ℝ) = l := by
        have h' : 2 * Real.pi * (k : ℝ) = 2 * Real.pi * l := by simpa using hkl
        exact mul_left_cancel₀ (by positivity) h'
      exact_mod_cast this
    have hz : g = 0 := by
      apply zero_of_infinite g _ hinf
      rintro t ⟨k, rfl⟩
      rw [hg]
      have hcos : Real.cos (Real.arccos c + 2 * Real.pi * k) = c := by
        rw [show 2 * Real.pi * (k : ℝ) = (k : ℕ) * (2 * Real.pi) by ring,
          Real.cos_add_nat_mul_two_pi, Real.cos_arccos hc.1 hc.2]
      have := hP (Real.arccos c + 2 * Real.pi * k)
      rwa [hcos] at this
    rw [← hg, hz, Polynomial.eval_zero]
  -- step B: P(x, y) = 0 everywhere
  apply MvPolynomial.funext
  intro v
  simp only [map_zero]
  set h := MvPolynomial.aeval ![Polynomial.C (v 0), Polynomial.X] P
  have hh : ∀ t, h.eval t = MvPolynomial.eval ![v 0, t] P := by
    intro t
    rw [eval_aeval]
    have e : (fun i => Polynomial.eval t (![Polynomial.C (v 0), Polynomial.X] i)) = ![v 0, t] := by
      funext i; fin_cases i <;> simp
    rw [e]
  have hz : h = 0 := by
    apply zero_of_infinite h _ (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1))
    intro t ht
    rw [hh]
    exact hA t ht (v 0)
  have hv : v = ![v 0, v 1] := by
    funext i; fin_cases i <;> rfl
  rw [hv, ← hh, hz, Polynomial.eval_zero]

end OMA.P236504

open OMA.P236504 in
theorem OMA.solution : type_of% @OMA.S_mo_236504.main := by
  refine ⟨vanish, ?_⟩
  rintro ⟨P, hP⟩
  have h0 : P = 0 := vanish P fun x => (hP x _).2 rfl
  have := (hP 0 2).1 (by rw [h0]; simp)
  rw [Real.cos_zero] at this
  norm_num at this
