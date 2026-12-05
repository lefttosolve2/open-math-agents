import OMAStatements.S_mo_236504
import Mathlib
open OMA.S_mo_236504
namespace OMAAux_S_mo_236504

theorem main_aux :
    (∀ P : MvPolynomial (Fin 2) ℝ, (∀ x : ℝ, MvPolynomial.eval ![x, Real.cos x] P = 0) →
        P = 0) ∧
      ¬ ∃ P : MvPolynomial (Fin 2) ℝ,
        ∀ x y : ℝ, MvPolynomial.eval ![x, y] P = 0 ↔ y = Real.cos x  := by
  have part1 : ∀ P : MvPolynomial (Fin 2) ℝ,
      (∀ x : ℝ, MvPolynomial.eval ![x, Real.cos x] P = 0) → P = 0 := by
    intro P h
    have slice : ∀ (u v : ℝ), MvPolynomial.eval ![u, v] P
        = (MvPolynomial.aeval ![Polynomial.X, Polynomial.C v] P).eval u := by
      intro u v
      have : (Polynomial.evalRingHom u).comp
          (MvPolynomial.aeval ![Polynomial.X, Polynomial.C v] :
            MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ).toRingHom
          = MvPolynomial.eval ![u, v] := by
        refine MvPolynomial.ringHom_ext (fun r => by simp) (fun i => ?_)
        fin_cases i <;> simp
      exact (RingHom.congr_fun this P).symm
    have slice2 : ∀ (u v : ℝ), MvPolynomial.eval ![u, v] P
        = (MvPolynomial.aeval ![Polynomial.C u, Polynomial.X] P).eval v := by
      intro u v
      have : (Polynomial.evalRingHom v).comp
          (MvPolynomial.aeval ![Polynomial.C u, Polynomial.X] :
            MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ).toRingHom
          = MvPolynomial.eval ![u, v] := by
        refine MvPolynomial.ringHom_ext (fun r => by simp) (fun i => ?_)
        fin_cases i <;> simp
      exact (RingHom.congr_fun this P).symm
    have h1 : ∀ (x v : ℝ), v ∈ Set.Icc (-1 : ℝ) 1 → MvPolynomial.eval ![x, v] P = 0 := by
      intro x v hv
      have hz : MvPolynomial.aeval ![Polynomial.X, Polynomial.C v] P = (0 : Polynomial ℝ) := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
        refine Set.Infinite.mono (s := Set.range fun n : ℕ => Real.arccos v + n * (2 * Real.pi)) ?_ ?_
        · rintro _ ⟨n, rfl⟩
          show (MvPolynomial.aeval ![Polynomial.X, Polynomial.C v] P).eval _ = 0
          rw [← slice]
          have hc : Real.cos (Real.arccos v + n * (2 * Real.pi)) = v := by
            rw [Real.cos_add_nat_mul_two_pi, Real.cos_arccos hv.1 hv.2]
          have := h (Real.arccos v + n * (2 * Real.pi))
          rwa [hc] at this
        · refine Set.infinite_range_of_injective fun a b hab => ?_
          have h2 : (a : ℝ) * (2 * Real.pi) = b * (2 * Real.pi) := add_left_cancel hab
          exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h2
      rw [slice, hz, Polynomial.eval_zero]
    have h2 : ∀ x v : ℝ, MvPolynomial.eval ![x, v] P = 0 := by
      intro x v
      have hz : MvPolynomial.aeval ![Polynomial.C x, Polynomial.X] P = (0 : Polynomial ℝ) := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
        refine Set.Infinite.mono (s := Set.Icc (-1 : ℝ) 1) (fun t ht => ?_)
          (Set.Icc_infinite (by norm_num))
        show (MvPolynomial.aeval ![Polynomial.C x, Polynomial.X] P).eval t = 0
        rw [← slice2]
        exact h1 x t ht
      rw [slice2, hz, Polynomial.eval_zero]
    refine MvPolynomial.funext fun w => ?_
    have hw : w = ![w 0, w 1] := by
      funext i
      fin_cases i <;> rfl
    rw [map_zero, hw]
    exact h2 _ _
  refine ⟨part1, fun ⟨P, hP⟩ => ?_⟩
  have h0 : P = 0 := part1 P fun x => (hP x _).2 rfl
  have := (hP 0 0).1 (by rw [h0, map_zero])
  rw [Real.cos_zero] at this
  exact zero_ne_one this
end OMAAux_S_mo_236504

theorem OMA.solution : type_of% @OMA.S_mo_236504.main := by exact @OMAAux_S_mo_236504.main_aux
