import OMAStatements.S_mo_243869
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexample to strict positivity of the second derivative of log f(e^x)

We exhibit the explicit monic integer sextic
`f(t) = t^6 + t^5 - 13 t^4 + 90 t^3 - 13 t^2 + t + 1`.
It satisfies `f(t) > 0` for all `t ≥ 0` via a direct sum-of-squares decomposition.
For `g(x) = log (f (exp x))`, direct differentiation gives
`g''(x) = e^x (e^x - 1)^2 Q(e^x) / f(e^x)^2`
where `Q(t) = (1 - 25 t)^2 + 71 t^2 + 1594 t^3 + 1230 t^4 + 1594 t^5 + 71 t^6 + t^6 (t - 25)^2 > 0`
for all `t > 0`. Thus `g''(0) = 0`, while `g''(x) > 0` for all `x ≠ 0`.
Hence `g'` is strictly increasing on `ℝ`, so `g` is strictly convex on `ℝ`,
refuting the claim that `g''(x) > 0` everywhere.
-/

namespace OMA.S_mo_243869

private noncomputable def witness : Polynomial ℝ :=
  Polynomial.X ^ 6 +
    (Polynomial.X ^ 5 - Polynomial.C 13 * Polynomial.X ^ 4 +
      Polynomial.C 90 * Polynomial.X ^ 3 - Polynomial.C 13 * Polynomial.X ^ 2 +
      Polynomial.X + 1)

private def p (t : ℝ) : ℝ :=
  t ^ 6 + t ^ 5 - 13 * t ^ 4 + 90 * t ^ 3 - 13 * t ^ 2 + t + 1

private def p' (t : ℝ) : ℝ :=
  6 * t ^ 5 + 5 * t ^ 4 - 52 * t ^ 3 + 270 * t ^ 2 - 26 * t + 1

private def p'' (t : ℝ) : ℝ :=
  30 * t ^ 4 + 20 * t ^ 3 - 156 * t ^ 2 + 540 * t - 26

private def Q (t : ℝ) : ℝ :=
  (1 - 25 * t) ^ 2 + 71 * t ^ 2 + 1594 * t ^ 3 + 1230 * t ^ 4 +
    1594 * t ^ 5 + 71 * t ^ 6 + t ^ 6 * (t - 25) ^ 2

private lemma witness_eval (t : ℝ) : witness.eval t = p t := by
  simp only [witness, p, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
  ring

private lemma witness_monic : witness.Monic := by
  unfold witness
  exact (Polynomial.monic_X_pow 6).add_of_left (by compute_degree!)

private lemma p_pos {t : ℝ} (ht : 0 ≤ t) : 0 < p t := by
  have h : p t = t ^ 6 + 1 + t ^ 3 * ((t - 13 / 2) ^ 2 + 11 / 4) +
      t * (45 * (t - 13 / 90) ^ 2 + 11 / 180) := by
    unfold p
    ring
  rw [h]
  positivity

private lemma Q_pos {t : ℝ} (ht : 0 < t) : 0 < Q t := by
  unfold Q
  positivity

private lemma hasDerivAt_p (t : ℝ) : HasDerivAt p (p' t) t := by
  have h := ((((((hasDerivAt_pow 6 t).add (hasDerivAt_pow 5 t)).sub
    ((hasDerivAt_pow 4 t).const_mul 13)).add
    ((hasDerivAt_pow 3 t).const_mul 90)).sub
    ((hasDerivAt_pow 2 t).const_mul 13)).add (hasDerivAt_id t)).add (hasDerivAt_const t (1 : ℝ))
  exact h.congr_deriv (by unfold p'; norm_num; ring)

private lemma hasDerivAt_p' (t : ℝ) : HasDerivAt p' (p'' t) t := by
  have h := (((((hasDerivAt_pow 5 t).const_mul 6).add
    ((hasDerivAt_pow 4 t).const_mul 5)).sub
    ((hasDerivAt_pow 3 t).const_mul 52)).add
    ((hasDerivAt_pow 2 t).const_mul 270)).sub
    ((hasDerivAt_id t).const_mul 26) |>.add (hasDerivAt_const t (1 : ℝ))
  exact h.congr_deriv (by unfold p''; norm_num; ring)

private lemma hasDerivAt_profile (x : ℝ) :
    HasDerivAt (profile witness) (p' (Real.exp x) * Real.exp x / p (Real.exp x)) x := by
  have hcomp : HasDerivAt (fun y => p (Real.exp y)) (p' (Real.exp x) * Real.exp x) x :=
    (hasDerivAt_p (Real.exp x)).comp x (Real.hasDerivAt_exp x)
  have hne : p (Real.exp x) ≠ 0 := ne_of_gt (p_pos (le_of_lt (Real.exp_pos x)))
  have hlog : HasDerivAt (fun y => Real.log (p (Real.exp y)))
      (p' (Real.exp x) * Real.exp x / p (Real.exp x)) x :=
    hcomp.log hne
  have heq : profile witness = fun y => Real.log (p (Real.exp y)) := by
    ext y
    simp [profile, witness_eval]
  rwa [heq]

private lemma deriv_profile :
    deriv (profile witness) = fun x => p' (Real.exp x) * Real.exp x / p (Real.exp x) := by
  ext x
  exact (hasDerivAt_profile x).deriv

private lemma hasDerivAt_deriv_profile (x : ℝ) :
    HasDerivAt (deriv (profile witness))
      (Real.exp x * (Real.exp x - 1) ^ 2 * Q (Real.exp x) / (p (Real.exp x)) ^ 2) x := by
  rw [deriv_profile]
  have hexp : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
  have hp : HasDerivAt (fun y => p (Real.exp y)) (p' (Real.exp x) * Real.exp x) x :=
    (hasDerivAt_p (Real.exp x)).comp x hexp
  have hp' : HasDerivAt (fun y => p' (Real.exp y)) (p'' (Real.exp x) * Real.exp x) x :=
    (hasDerivAt_p' (Real.exp x)).comp x hexp
  have hnum : HasDerivAt (fun y => p' (Real.exp y) * Real.exp y)
      ((p'' (Real.exp x) * Real.exp x) * Real.exp x + p' (Real.exp x) * Real.exp x) x :=
    hp'.mul hexp
  have hne : p (Real.exp x) ≠ 0 := ne_of_gt (p_pos (le_of_lt (Real.exp_pos x)))
  exact (hnum.div hp hne).congr_deriv (by unfold p p' p'' Q; ring)

private lemma deriv2_profile (x : ℝ) :
    deriv (deriv (profile witness)) x =
      Real.exp x * (Real.exp x - 1) ^ 2 * Q (Real.exp x) / (p (Real.exp x)) ^ 2 :=
  (hasDerivAt_deriv_profile x).deriv

private lemma deriv2_profile_pos {x : ℝ} (hx : x ≠ 0) :
    0 < deriv (deriv (profile witness)) x := by
  rw [deriv2_profile]
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hne : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hx)
  have hsq : 0 < (Real.exp x - 1) ^ 2 := sq_pos_of_ne_zero hne
  have hQ : 0 < Q (Real.exp x) := Q_pos hexp
  have hp : 0 < p (Real.exp x) := p_pos (le_of_lt hexp)
  positivity

private lemma deriv_profile_strictMono : StrictMono (deriv (profile witness)) := by
  have hdiff : Differentiable ℝ (deriv (profile witness)) := fun x =>
    (hasDerivAt_deriv_profile x).differentiableAt
  have hcont : Continuous (deriv (profile witness)) := hdiff.continuous
  have hneg : StrictMonoOn (deriv (profile witness)) (Set.Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic 0) hcont.continuousOn fun x hx => by
      rw [interior_Iic] at hx
      exact deriv2_profile_pos (ne_of_lt hx)
  have hpos : StrictMonoOn (deriv (profile witness)) (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun x hx => by
      rw [interior_Ici] at hx
      exact deriv2_profile_pos (ne_of_gt hx)
  intro a b hab
  rcases le_or_gt b 0 with hb | hb
  · exact hneg (le_trans (le_of_lt hab) hb) hb hab
  · rcases le_or_gt 0 a with ha | ha
    · exact hpos ha (le_of_lt (lt_of_le_of_lt ha hab)) hab
    · exact lt_trans (hneg (le_of_lt ha) Set.self_mem_Iic ha)
        (hpos Set.self_mem_Ici (le_of_lt hb) hb)

private lemma profile_strictConvex : StrictConvexOn ℝ Set.univ (profile witness) :=
  deriv_profile_strictMono.strictConvexOn_univ_of_deriv
    (Differentiable.continuous fun x => (hasDerivAt_profile x).differentiableAt)

end OMA.S_mo_243869

theorem OMA.solution : type_of% @OMA.S_mo_243869.main := by
  intro h
  have h0 := h OMA.S_mo_243869.witness OMA.S_mo_243869.witness_monic
    (fun t ht => by rw [OMA.S_mo_243869.witness_eval]; exact OMA.S_mo_243869.p_pos ht)
    OMA.S_mo_243869.profile_strictConvex 0
  rw [OMA.S_mo_243869.deriv2_profile] at h0
  simp at h0
