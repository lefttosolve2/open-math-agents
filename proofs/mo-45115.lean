import OMAStatements.S_mo_45115
import Mathlib

open OMA.S_mo_45115 in
theorem OMA.solution : type_of% @OMA.S_mo_45115.main := by
  intro k hk d hd
  refine ⟨fun q _ ε _ μ => MeasureTheory.measure_mono Set.inter_subset_right, ?_⟩
  set i0 : Fin k × Fin 2 := (⟨0, hk⟩, 0)
  set i1 : Fin k × Fin 2 := (⟨0, hk⟩, 1)
  let p : MvPolynomial (Fin k × Fin 2) ℝ := MvPolynomial.X i0 ^ 2 + MvPolynomial.X i1 ^ 2 - 1
  have hT : ∀ ε : ℝ, 0 < ε → Metric.thickening ε {x : Ambient k | MvPolynomial.eval (fun j => x j) p = 0}
        ∩ torus k = torus k := by
    intro ε hε
    apply Set.inter_eq_right.mpr
    intro x hx
    apply Metric.self_subset_thickening hε
    have := hx ⟨0, hk⟩
    simp only [Set.mem_setOf_eq, p, map_sub, map_add, map_pow, MvPolynomial.eval_X, map_one]
    simp only [i0, i1]
    linarith
  refine ⟨p, ?_, ?_, fun ε hε => ⟨hT ε hε, fun μ => by rw [hT ε hε]⟩⟩
  · intro h
    have := congrArg (MvPolynomial.eval (0 : Fin k × Fin 2 → ℝ)) h
    simp [p] at this
  · calc p.totalDegree ≤ max (MvPolynomial.X i0 ^ 2 + MvPolynomial.X i1 ^ 2 : MvPolynomial (Fin k × Fin 2) ℝ).totalDegree (1 : MvPolynomial (Fin k × Fin 2) ℝ).totalDegree := MvPolynomial.totalDegree_sub _ _
      _ ≤ 2 := by
        rw [MvPolynomial.totalDegree_one]
        refine max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)) (by norm_num)
        · rw [MvPolynomial.totalDegree_X_pow]
        · rw [MvPolynomial.totalDegree_X_pow]
      _ ≤ d := hd
