import OMAStatements.S_mo_503383

/-!
# Second derivative of the exponential commutator curve (MathOverflow 503383)

We prove `OMA.S_mo_503383.main` for any complete normed real algebra `A` (without assuming
commutativity). Because `t • Z` and `s • Z` commute for `t, s : ℝ`, `NormedSpace.exp_add_of_commute`
and `hasStrictFDerivAt_exp_zero` give `HasDerivAt (fun t => NormedSpace.exp (t • Z))
(NormedSpace.exp (t • Z) * Z) t`. Grouping the commutator loop into `A0 * B0` with
`A0 t = exp (t • X) * exp (t • Y)` and `B0 t = exp ((-t) • X) * exp ((-t) • Y)`,
two applications of the product rule yield `iteratedDeriv 2 (A0 * B0) 0 = (2 : ℝ) • (X * Y - Y * X)`.
-/

namespace OMA.P_mo_503383

private lemma hasDerivAt_exp_smul {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (Z : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • Z)) (NormedSpace.exp (t • Z) * Z) t := by
  have h0 : HasFDerivAt (NormedSpace.exp : A → A) (1 : A →L[ℝ] A) 0 := by
    have hrad : 0 < (NormedSpace.expSeries ℝ A).radius := by
      rw [NormedSpace.expSeries_radius_eq_top]
      exact ENNReal.zero_lt_top
    exact (hasStrictFDerivAt_exp_zero_of_radius_pos hrad).hasFDerivAt
  have hexp0 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Z)) Z 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hZ0 : (0 : ℝ) < ‖Z‖ + 1 := by positivity
    have hlim := Asymptotics.isLittleO_iff.mp h0.isLittleO (div_pos hc hZ0)
    have htend : Filter.Tendsto (fun h : ℝ => h • Z) (nhds 0) (nhds 0) := by
      have hc0 : Filter.Tendsto (fun h : ℝ => h • Z) (nhds 0) (nhds ((0 : ℝ) • Z)) :=
        (continuous_id.tendsto (0 : ℝ)).smul_const Z
      rwa [zero_smul] at hc0
    filter_upwards [htend.eventually hlim] with h hh
    simp only [zero_add, NormedSpace.exp_zero, sub_zero, zero_smul] at hh ⊢
    calc ‖NormedSpace.exp (h • Z) - 1 - h • Z‖
        ≤ c / (‖Z‖ + 1) * ‖h • Z‖ := hh
      _ = c / (‖Z‖ + 1) * (‖h‖ * ‖Z‖) := by rw [norm_smul]
      _ ≤ c / (‖Z‖ + 1) * (‖h‖ * (‖Z‖ + 1)) := by
          gcongr
          linarith
      _ = c * ‖h‖ := by field_simp
  have hmul : HasDerivAt (fun u : ℝ => NormedSpace.exp (t • Z) * NormedSpace.exp (u • Z))
      (NormedSpace.exp (t • Z) * Z) ((fun s : ℝ => s - t) t) := by
    have h0' := hexp0.const_mul (NormedSpace.exp (t • Z))
    rwa [← sub_self t] at h0'
  have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := by
    simpa using (hasDerivAt_id t).sub_const t
  have hcomp : HasDerivAt
      (fun s : ℝ => NormedSpace.exp (t • Z) * NormedSpace.exp ((s - t) • Z))
      (NormedSpace.exp (t • Z) * Z) t :=
    ((HasDerivAt.scomp (h := fun s : ℝ => s - t) t hmul hshift).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (one_smul ℝ _)
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  have hcomm : Commute (t • Z) ((s - t) • Z) :=
    ((Commute.refl Z).smul_left t).smul_right (s - t)
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  dsimp only
  rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, add_sub_cancel]

private lemma hasDerivAt_exp_neg_smul {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (Z : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((-s) • Z))
      (-(NormedSpace.exp ((-t) • Z) * Z)) t := by
  have h := (hasDerivAt_exp_smul Z (-t)).scomp t (hasDerivAt_neg t)
  exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
    (by simp)

end OMA.P_mo_503383

theorem OMA.solution : type_of% @OMA.S_mo_503383.main := by
  intro A _ _ _ X Y
  let eX : ℝ → A := fun t => NormedSpace.exp (t • X)
  let eY : ℝ → A := fun t => NormedSpace.exp (t • Y)
  let enX : ℝ → A := fun t => NormedSpace.exp ((-t) • X)
  let enY : ℝ → A := fun t => NormedSpace.exp ((-t) • Y)
  have heX : ∀ t, HasDerivAt eX (eX t * X) t := OMA.P_mo_503383.hasDerivAt_exp_smul X
  have heY : ∀ t, HasDerivAt eY (eY t * Y) t := OMA.P_mo_503383.hasDerivAt_exp_smul Y
  have henX : ∀ t, HasDerivAt enX (-(enX t * X)) t := OMA.P_mo_503383.hasDerivAt_exp_neg_smul X
  have henY : ∀ t, HasDerivAt enY (-(enY t * Y)) t := OMA.P_mo_503383.hasDerivAt_exp_neg_smul Y
  let A0 : ℝ → A := fun t => eX t * eY t
  let A1 : ℝ → A := fun t => eX t * X * eY t + eX t * (eY t * Y)
  let A2 : ℝ → A := fun t =>
    eX t * X * X * eY t + eX t * X * (eY t * Y) +
      (eX t * X * (eY t * Y) + eX t * (eY t * Y * Y))
  let B0 : ℝ → A := fun t => enX t * enY t
  let B1 : ℝ → A := fun t => -(enX t * X) * enY t - enX t * (enY t * Y)
  let B2 : ℝ → A := fun t =>
    enX t * X * X * enY t + enX t * X * (enY t * Y) +
      (enX t * X * (enY t * Y) + enX t * (enY t * Y * Y))
  have hA0 : ∀ t, HasDerivAt A0 (A1 t) t := fun t =>
    ((heX t).mul (heY t)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hA1 : ∀ t, HasDerivAt A1 (A2 t) t := by
    intro t
    have h1 : HasDerivAt (fun s => eX s * X * eY s)
        (eX t * X * X * eY t + eX t * X * (eY t * Y)) t :=
      (((heX t).mul_const X).mul (heY t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    have h2 : HasDerivAt (fun s => eX s * (eY s * Y))
        (eX t * X * (eY t * Y) + eX t * (eY t * Y * Y)) t :=
      ((heX t).mul ((heY t).mul_const Y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hB0 : ∀ t, HasDerivAt B0 (B1 t) t := fun t =>
    (((henX t).mul (henY t)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
      (by dsimp only [B1]; noncomm_ring)
  have hB1 : ∀ t, HasDerivAt B1 (B2 t) t := by
    intro t
    have h1 : HasDerivAt (fun s => -(enX s * X) * enY s)
        (enX t * X * X * enY t + enX t * X * (enY t * Y)) t := by
      have h1a : HasDerivAt (fun s => -(enX s * X)) (enX t * X * X) t :=
        (((henX t).mul_const X).neg).congr_deriv (by noncomm_ring)
      exact ((h1a.mul (henY t)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by noncomm_ring)
    have h2 : HasDerivAt (fun s => enX s * (enY s * Y))
        (-(enX t * X * (enY t * Y)) - enX t * (enY t * Y * Y)) t :=
      (((henX t).mul ((henY t).mul_const Y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by noncomm_ring)
    exact ((h1.sub h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by dsimp only [B2]; noncomm_ring)
  let F0 : ℝ → A := fun t => A0 t * B0 t
  let F1 : ℝ → A := fun t => A1 t * B0 t + A0 t * B1 t
  let F2 : ℝ → A := fun t => A2 t * B0 t + A1 t * B1 t + (A1 t * B1 t + A0 t * B2 t)
  have hF0 : ∀ t, HasDerivAt F0 (F1 t) t := fun t =>
    ((hA0 t).mul (hB0 t)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have hF1 : ∀ t, HasDerivAt F1 (F2 t) t := fun t =>
    (((hA1 t).mul (hB0 t)).add ((hA0 t).mul (hB1 t))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl)
  have hcurve : (fun t : ℝ => eX t * eY t * enX t * enY t) = F0 := by
    ext t
    simp only [F0, A0, B0, mul_assoc]
  rw [hcurve, iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv : deriv F0 = F1 := funext fun t => (hF0 t).deriv
  rw [hderiv, (hF1 0).deriv]
  have heX0 : eX 0 = 1 := by simp [eX, NormedSpace.exp_zero]
  have heY0 : eY 0 = 1 := by simp [eY, NormedSpace.exp_zero]
  have henX0 : enX 0 = 1 := by simp [enX, NormedSpace.exp_zero]
  have henY0 : enY 0 = 1 := by simp [enY, NormedSpace.exp_zero]
  simp only [F2, A2, B0, A1, B1, A0, B2, heX0, heY0, henX0, henY0, one_mul, mul_one]
  rw [two_smul]
  noncomm_ring
