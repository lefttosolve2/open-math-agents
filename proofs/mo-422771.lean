import OMAStatements.S_mo_422771
import Mathlib

open MeasureTheory ProbabilityTheory

noncomputable section

theorem OMA.solution : type_of% @OMA.S_mo_422771.main := by
  constructor
  · intro Ω m μ p N hN W hi hg hv s
    have eqn (g : ℝ) : Var[(fun ω => ∑ j, (g * W j ω) * s j); μ] =
          g ^ 2 * ((∑ j, s j ^ 2) / (N : ℝ)) := by
      classical
      let X : Fin N → Ω → ℝ := fun j ω => (g * s j) * W j ω
      have hx (j) : MemLp (X j) 2 μ := (hg j).memLp (by norm_num) |>.const_mul _
      have hind : iIndepFun X μ := hi.comp (fun j x => (g * s j) * x) (by fun_prop)
      have he : (fun ω => ∑ j, (g * W j ω) * s j) = ∑ j, X j := by
        ext ω; simp only [Finset.sum_apply, X]; congr 1; ext j; ring
      rw [he, variance_sum hx]
      have hd (i) : (∑ j, cov[X i, X j; μ]) = (g * s i)^2 * (1 / (N : ℝ)) := by
        rw [Finset.sum_eq_single i]
        · dsimp only [X]; rw [covariance_self (hx i).aemeasurable, variance_const_mul, hv]
        · intro j hj hji; exact (hind.indepFun hji.symm).covariance_eq_zero (hx i) (hx j)
        · simp
      simp_rw [hd, mul_pow, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    refine ⟨eqn, ?_⟩
    rintro a b ha hab ⟨j, hj⟩
    have hp : 0 < (∑ j, s j ^ 2) / (N : ℝ) :=
      div_pos (Finset.sum_pos' (fun k _ => sq_nonneg (s k)) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩) (by exact_mod_cast hN)
    rw [eqn, eqn]
    gcongr <;> nlinarith
  · intro Ω m μ p N J g φ hφ
    refine ⟨fun _ _ _ => 0, by simp, by simp [hφ], fun t i => variance_zero μ⟩
