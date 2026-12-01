import OMAStatements.S_arxiv_2007_14653

/-!
At the origin, use the equality y² = x², inequality y ≥ |z|, and switch z = x.
The two feasible rays generate the original linearized cone. On both rays every
slack is zero, whereas the slack linearization admits (x,y,z,w) = (0,1,0,1).
-/

open Filter Set ContinuousLinearMap
open scoped Topology
open OMA.S_arxiv_2007_14653

namespace OMA.S_arxiv_2007_14653

private abbrev ExInput := Vec 2 × Vec 1
private abbrev ExLift := ExInput × (Vec 1 × Vec 1)

private def x : ExInput →L[ℝ] ℝ := (proj 0).comp (fst ℝ (Vec 2) (Vec 1))
private def y : ExInput →L[ℝ] ℝ := (proj 1).comp (fst ℝ (Vec 2) (Vec 1))
private def z : ExInput →L[ℝ] ℝ := (proj 0).comp (snd ℝ (Vec 2) (Vec 1))

private def eqsEx (a : ExInput) : Vec 1 := fun _ => y a * y a - x a * x a
private def ineqCLM : ExInput →L[ℝ] Vec 1 := pi (fun _ => y - z)
private def switchCLM : ExInput →L[ℝ] Vec 1 := pi (fun _ => x)

private theorem eqsEx_deriv : fderiv ℝ eqsEx 0 = 0 := by
  apply HasFDerivAt.fderiv
  apply hasFDerivAt_pi''
  intro i
  simpa [eqsEx, Pi.mul_def, Pi.sub_def] using
    ((y.hasFDerivAt (x := (0 : ExInput))).mul y.hasFDerivAt).sub
      ((x.hasFDerivAt (x := (0 : ExInput))).mul x.hasFDerivAt)

private def exampleProblem : Problem 2 1 1 1 where
  decisionDomain := univ
  switchDomain := univ
  decisionOpen := isOpen_univ
  switchOpen := isOpen_univ
  switchSymmetric := by simp
  eqs := eqsEx
  ineqs := ineqCLM
  switches := switchCLM
  eqsSmooth := by unfold eqsEx; fun_prop
  ineqsSmooth := ineqCLM.contDiff.contDiffOn
  switchesSmooth := switchCLM.contDiff.contDiffOn
  triangular := by
    intro a ha i j hij
    rw [switchCLM.fderiv]
    simp [switchCLM, x]

private theorem linearized_iff (v : ExInput) :
    v ∈ exampleProblem.linearized 0 ↔ |v.2 0| ≤ v.1 1 ∧ v.2 0 = v.1 0 := by
  change (fderiv ℝ eqsEx (0, absVec 0) (v.1, absDir 0 v.2) = 0 ∧
    (∀ i, ineqCLM (0, absVec 0) i = 0 →
      0 ≤ fderiv ℝ (⇑ineqCLM) (0, absVec 0) (v.1, absDir 0 v.2) i) ∧
    fderiv ℝ (⇑switchCLM) (0, absVec 0) (v.1, absDir 0 v.2) = v.2) ↔ _
  have ha : ((0 : Vec 2), absVec (0 : Vec 1)) = (0 : ExInput) := by
    ext i <;> simp [absVec]
  rw [ha, eqsEx_deriv, ineqCLM.fderiv, switchCLM.fderiv]
  simp only [zero_apply, true_and, map_zero]
  constructor
  · rintro ⟨hi, hz⟩
    refine ⟨?_, ?_⟩
    · simpa [ineqCLM, y, z, absDir, sub_nonneg] using hi (0 : Fin 1)
    · simpa [switchCLM, x] using (congrFun hz 0).symm
  · rintro ⟨hi, hz⟩
    constructor
    · intro i
      simpa [ineqCLM, y, z, absDir, sub_nonneg] using hi
    · ext i
      have hi : i = 0 := Subsingleton.elim _ _
      simp [hi, switchCLM, x, hz]

private theorem feasible_iff (v : ExInput) :
    v ∈ exampleProblem.feasible ↔ v.1 1 = |v.2 0| ∧ v.2 0 = v.1 0 := by
  change (_ ∧ _ ∧ eqsEx (v.1, absVec v.2) = 0 ∧
    (∀ i, 0 ≤ ineqCLM (v.1, absVec v.2) i) ∧
    switchCLM (v.1, absVec v.2) = v.2) ↔ _
  simp only [exampleProblem, mem_univ, true_and]
  constructor
  · rintro ⟨he, hi, hz'⟩
    have hz : v.2 0 = v.1 0 := by
      simpa [switchCLM, x] using (congrFun hz' 0).symm
    have he' : v.1 1 * v.1 1 - v.2 0 * v.2 0 = 0 := by
      simpa [eqsEx, x, y, hz] using congrFun he 0
    have hi' : |v.2 0| ≤ v.1 1 := by
      simpa [ineqCLM, y, z, absVec, sub_nonneg] using hi (0 : Fin 1)
    refine ⟨?_, hz⟩
    nlinarith [abs_nonneg (v.2 0), sq_abs (v.2 0)]
  · rintro ⟨hy, hz⟩
    refine ⟨?_, ?_, ?_⟩
    · ext i
      change v.1 1 * v.1 1 - v.1 0 * v.1 0 = 0
      rw [hy, ← hz]
      nlinarith [sq_abs (v.2 0)]
    · intro i
      simp [ineqCLM, y, z, absVec, hy]
    · ext i
      have hi : i = 0 := Subsingleton.elim _ _
      simp [hi, switchCLM, x, hz]

private theorem tangent_iff (v : ExInput) :
    v ∈ tangent exampleProblem.feasible 0 ↔ v ∈ exampleProblem.feasible := by
  constructor
  · rintro ⟨τ, q, hτ, _, _, hq, _, hv⟩
    simp only [sub_zero] at hv
    have hcoord (g : ExInput →L[ℝ] ℝ) : Tendsto (fun k => g ((τ k)⁻¹ • q k)) atTop (𝓝 (g v)) :=
      (g.continuous.tendsto v).comp hv
    have hy : y v = |z v| := by
      apply tendsto_nhds_unique (hcoord y)
      convert (hcoord z).abs using 1
      funext k
      have hk := (feasible_iff _).1 (hq k)
      simp [y, z, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hτ k).le), hk.1]
    have hz : z v = x v := by
      apply tendsto_nhds_unique (hcoord z)
      convert hcoord x using 1
      funext k
      have hk := (feasible_iff _).1 (hq k)
      simp [x, z, hk.2]
    exact (feasible_iff v).2 ⟨hy, hz⟩
  · intro hv
    let τ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
    have hp (k : ℕ) : 0 < τ k := by dsimp [τ]; positivity
    have hτ : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨τ, fun k => τ k • v, hp, ?_, hτ, ?_, ?_, ?_⟩
    · intro i j hij
      apply one_div_lt_one_div_of_lt (by positivity)
      have hcast : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
      linarith
    · intro k
      obtain ⟨hy, hz⟩ := (feasible_iff v).1 hv
      refine (feasible_iff _).2 ⟨?_, ?_⟩
      · simpa [Prod.smul_mk, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (hp k)] using
          congrArg (τ k * ·) hy
      · simpa [Prod.smul_mk, Pi.smul_apply, smul_eq_mul] using congrArg (τ k * ·) hz
    · simpa using hτ.smul (tendsto_const_nhds (x := v))
    · simp [smul_smul, inv_mul_cancel₀ (hp _).ne']

private def ray (a b : ℝ) : ExInput := (![a, b], ![a])

private theorem original_gkq :
    positiveDual (tangent exampleProblem.feasible 0) = positiveDual (exampleProblem.linearized 0) := by
  ext f
  constructor
  · intro hf v hv
    obtain ⟨hy, hz⟩ := (linearized_iff v).1 hv
    have hpos : 0 ≤ f (ray 1 1) := by
      apply hf _ ((tangent_iff _).2 ((feasible_iff _).2 _))
      norm_num [ray]
    have hneg : 0 ≤ f (ray (-1) 1) := by
      apply hf _ ((tangent_iff _).2 ((feasible_iff _).2 _))
      norm_num [ray]
    have ha : 0 ≤ (v.1 1 + v.1 0) / 2 := by
      obtain ⟨hl, hr⟩ := abs_le.mp hy
      linarith
    have hb : 0 ≤ (v.1 1 - v.1 0) / 2 := by
      obtain ⟨hl, hr⟩ := abs_le.mp hy
      linarith
    have he : v = ((v.1 1 + v.1 0) / 2) • ray 1 1 + ((v.1 1 - v.1 0) / 2) • ray (-1) 1 := by
      ext i
      · fin_cases i <;> simp [ray, Fin.isValue] <;> ring
      · fin_cases i
        simp [ray, Fin.isValue, hz]
        ring
    rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hpos) (mul_nonneg hb hneg)
  · intro hf v hv
    obtain ⟨hy, hz⟩ := (feasible_iff v).1 ((tangent_iff v).1 hv)
    exact hf v ((linearized_iff v).2 ⟨hy.ge, hz⟩)

private theorem slack_zero (q : ExLift) (hq : q ∈ exampleProblem.slackFeasible) : q.2.2 0 = 0 := by
  obtain ⟨hb, he, _⟩ := hq
  obtain ⟨hy, _⟩ := (feasible_iff q.1).1 hb
  have he' : q.1.1 1 - |q.1.2 0| = |q.2.2 0| := congrFun he 0
  rw [hy, sub_self, eq_comm, abs_eq_zero] at he'
  exact he'

private def slackCoord : ExLift →L[ℝ] ℝ :=
  (proj 0).comp ((snd ℝ (Vec 1) (Vec 1)).comp (snd ℝ ExInput (Vec 1 × Vec 1)))

private theorem slack_counterexample :
    positiveDual (tangent exampleProblem.slackFeasible (0 : ExLift)) ≠
      positiveDual (exampleProblem.slackLinearized (0 : ExLift)) := by
  intro h
  have hdual : -slackCoord.toLinearMap ∈ positiveDual (tangent exampleProblem.slackFeasible (0 : ExLift)) := by
    rintro v ⟨τ, q, _, _, _, hq, _, hv⟩
    have hv' := (slackCoord.continuous.tendsto v).comp hv
    have hc : (fun k => slackCoord ((τ k)⁻¹ • (q k - 0))) = fun _ => 0 := by
      funext k
      simp [slackCoord, slack_zero (q k) (hq k)]
    change Tendsto (fun k => slackCoord ((τ k)⁻¹ • (q k - 0))) atTop (𝓝 (slackCoord v)) at hv'
    rw [hc] at hv'
    have hz := tendsto_nhds_unique hv' tendsto_const_nhds
    change 0 ≤ -slackCoord v
    rw [hz, neg_zero]
  rw [h] at hdual
  let v : ExLift := (ray 0 1, (![1], ![1]))
  have hv : v ∈ exampleProblem.slackLinearized (0 : ExLift) := by
    refine ⟨(linearized_iff _).2 (by norm_num [v, ray]), rfl, ?_⟩
    change fderiv ℝ (⇑ineqCLM) _ _ = _
    rw [ineqCLM.fderiv]
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    norm_num [hi, ineqCLM, x, y, z, v, ray, absDir]
  have hv' := hdual v hv
  change 0 ≤ -slackCoord v at hv'
  norm_num [slackCoord, v] at hv'

end OMA.S_arxiv_2007_14653

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2007_14653.main) := by
  intro h
  exact slack_counterexample (h 2 1 1 1 exampleProblem 0
    ⟨(feasible_iff _).2 (by simp), by ext i; simp [exampleProblem, ineqCLM, absVec, y, z], rfl⟩
    original_gkq)
