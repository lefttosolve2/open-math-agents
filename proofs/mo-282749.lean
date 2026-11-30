import OMAStatements.S_mo_282749
import Mathlib

/-!
The statement is false: the objective below has no stationary point on the diagonal at all.
Take `n = 1` and `F x y = 2 + sin (x 0 - y 0)`.
* `F ≥ 1 ≥ 0`, and `F` is differentiable in `x`.
* `x ↦ F x 0 = 2 + sin (x 0)` is not convex: at `0`, `π` and their midpoint `π/2` the values are
  `2`, `2`, `3`.
* `y ↦ F π y = 2 + sin (y 0)` is not convex, for the same reason.
* For every `θ`, `t ↦ F (θ + t e₀) θ = 2 + sin t`, so the only coordinate of `grad₁ F θ θ`
  is `cos 0 = 1 ≠ 0`.
The step sizes `α t = 1`, `β t = 1 / (t + 1)` satisfy the hypotheses.
-/

open Filter Topology

namespace OMA.P282749

open OMA.S_mo_282749

/-- The counterexample objective. -/
noncomputable def F (x y : Space 1) : ℝ := 2 + Real.sin (x 0 - y 0)

lemma not_convex_sin : ¬ ConvexOn ℝ Set.univ (fun x : Space 1 => 2 + Real.sin (x 0)) := by
  intro hc
  have h := hc.2 (Set.mem_univ (fun _ => (0 : ℝ))) (Set.mem_univ (fun _ => Real.pi))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e : ((1 / 2 : ℝ) • (fun _ => (0 : ℝ)) + (1 / 2 : ℝ) • (fun _ => Real.pi) : Space 1) 0 =
      Real.pi / 2 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [e, Real.sin_pi_div_two, Real.sin_zero, Real.sin_pi, smul_eq_mul] at h
  linarith

lemma grad_ne (θ : Space 1) : grad₁ F θ θ ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  unfold grad₁ at h0
  have hf : (fun t : ℝ => F (θ + Pi.single 0 t) θ) = fun t => 2 + Real.sin t := by
    funext t
    simp [F]
  rw [hf] at h0
  simp at h0

end OMA.P282749

open OMA.P282749 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282749.main) := by
  intro h
  obtain ⟨θ, hθ, -⟩ := h 1 one_pos F
    (fun x y => by unfold F; linarith [Real.neg_one_le_sin (x 0 - y 0)])
    (fun hc => not_convex_sin (by simpa [F] using hc (fun _ => 0)))
    (fun hc => not_convex_sin (by
      have e : (F fun _ => Real.pi) = fun y : Fin 1 → ℝ => 2 + Real.sin (y 0) := by
        funext y
        simp [F, Real.sin_pi_sub]
      have := hc (fun _ => Real.pi)
      rwa [e] at this))
    (fun y => by unfold F; fun_prop)
    (fun _ => 1) (fun t => 1 / ((t : ℝ) + 1)) (fun _ => one_pos) (fun t => by positivity)
    (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (0, 0)
  exact grad_ne θ hθ
