import OMAStatements.S_mo_472424

-- Reduction mo-472424.R1 of Convergence of conformal metrics with prescribed curvature
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_472424_R1

open Set Filter InnerProductSpace
open OMA.S_mo_472424
open scoped ContDiff

private theorem disk_open : IsOpen disk := Metric.isOpen_ball

private theorem smooth_log {q : Plane → ℝ} (hq : smoothMetric q) :
    ContDiffOn ℝ ∞ (fun x => Real.log (q x)) disk :=
  hq.1.log (fun x hx => (hq.2.1 x hx).ne')

private theorem smooth_laplacian {u : Plane → ℝ} (hu : ContDiffOn ℝ ∞ u disk) :
    ContDiffOn ℝ ∞ (laplacianWithin u disk) disk := by
  have hessian : ContDiffOn ℝ ∞ (fderivWithin ℝ (fderivWithin ℝ u disk) disk) disk :=
    (contDiffOn_infty_iff_fderivWithin disk_open.uniqueDiffOn).mp
      ((contDiffOn_infty_iff_fderivWithin disk_open.uniqueDiffOn).mp hu).2 |>.2
  let e := stdOrthonormalBasis ℝ Plane
  have hs : ContDiffOn ℝ ∞
      (fun x => ∑ i : Fin (Module.finrank ℝ Plane),
        fderivWithin ℝ (fderivWithin ℝ u disk) disk x (e i) (e i)) disk := by
    exact ContDiffOn.sum (s := Finset.univ) (fun i _ =>
      (hessian.clm_apply (g := fun _ => e i) contDiffOn_const).clm_apply contDiffOn_const)
  refine hs.congr ?_
  intro x hx
  rw [laplacianWithin_eq_iteratedFDerivWithin_stdOrthonormalBasis u disk_open.uniqueDiffOn hx]
  exact Finset.sum_congr rfl (fun i _ =>
    iteratedFDerivWithin_two_apply' u disk_open.uniqueDiffOn hx (e i) (e i))

private theorem smooth_curvature {q : Plane → ℝ} (hq : smoothMetric q) :
    ContDiffOn ℝ ∞ (curvature q) disk := by
  exact (smooth_laplacian (smooth_log hq)).neg.div (contDiffOn_const.mul hq.1)
    (fun x hx => mul_ne_zero (by norm_num) (hq.2.1 x hx).ne')

private theorem curvature_equation {q : Plane → ℝ} (hq : smoothMetric q) :
    EqOn (laplacianWithin (fun x => Real.log (q x)) disk)
      (fun x => (-2 : ℝ) * (curvature q x * Real.exp (Real.log (q x)))) disk := by
  intro x hx
  change (laplacianWithin (fun y => Real.log (q y)) disk) x =
    (-2 : ℝ) * (curvature q x * Real.exp (Real.log (q x)))
  rw [Real.exp_log (hq.2.1 x hx)]
  unfold curvature
  field_simp [(hq.2.1 x hx).ne']

/-- Compact-local uniform stability of the logarithmic coefficient of a complete metric. -/
def H1 : Prop :=
  ∀ (a b : ℝ), 0 < b → b ≤ a →
    ∀ (q : ℕ → Plane → ℝ) (q₀ : Plane → ℝ),
      (∀ n, smoothMetric (q n)) → smoothMetric q₀ →
      (∀ n, ∀ x ∈ disk, -a ≤ curvature (q n) x ∧ curvature (q n) x ≤ -b) →
      (∀ x ∈ disk, -a ≤ curvature q₀ x ∧ curvature q₀ x ≤ -b) →
      smoothLocalLimit (fun n => curvature (q n)) (curvature q₀) →
      ∀ K : Set Plane, IsCompact K → K ⊆ disk →
        TendstoUniformlyOn (fun n x => Real.log (q n x)) (fun x => Real.log (q₀ x)) atTop K

/-- Interior Poisson regularity. Convergence through order `m` of the forcing gains one
derivative for solutions that already converge locally uniformly. -/
def H2 : Prop :=
  ∀ (m : ℕ) (c : ℝ) (u f : ℕ → Plane → ℝ) (u₀ f₀ : Plane → ℝ),
    (∀ n, ContDiffOn ℝ ∞ (u n) disk) → ContDiffOn ℝ ∞ u₀ disk →
    (∀ n, EqOn (laplacianWithin (u n) disk) (fun x => c * f n x) disk) →
    EqOn (laplacianWithin u₀ disk) (fun x => c * f₀ x) disk →
    (∀ K : Set Plane, IsCompact K → K ⊆ disk → TendstoUniformlyOn u u₀ atTop K) →
    (∀ k ≤ m, ∀ K : Set Plane, IsCompact K → K ⊆ disk →
      TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (f n) disk)
        (iteratedFDerivWithin ℝ k f₀ disk) atTop K) →
    ∀ K : Set Plane, IsCompact K → K ⊆ disk →
      TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ (m + 1) (u n) disk)
        (iteratedFDerivWithin ℝ (m + 1) u₀ disk) atTop K

/-- Finite-order compact-local convergence is preserved by taking a weighted exponential. -/
def H3 : Prop :=
  ∀ (m : ℕ) (u w : ℕ → Plane → ℝ) (u₀ w₀ : Plane → ℝ),
    (∀ n, ContDiffOn ℝ ∞ (u n) disk) → ContDiffOn ℝ ∞ u₀ disk →
    (∀ n, ContDiffOn ℝ ∞ (w n) disk) → ContDiffOn ℝ ∞ w₀ disk →
    (∀ k ≤ m, ∀ K : Set Plane, IsCompact K → K ⊆ disk →
      TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (u n) disk)
        (iteratedFDerivWithin ℝ k u₀ disk) atTop K) →
    (∀ k ≤ m, ∀ K : Set Plane, IsCompact K → K ⊆ disk →
      TendstoUniformlyOn (fun n => iteratedFDerivWithin ℝ k (w n) disk)
        (iteratedFDerivWithin ℝ k w₀ disk) atTop K) →
    ∀ K : Set Plane, IsCompact K → K ⊆ disk →
      TendstoUniformlyOn
        (fun n => iteratedFDerivWithin ℝ m (fun x => w n x * Real.exp (u n x)) disk)
        (iteratedFDerivWithin ℝ m (fun x => w₀ x * Real.exp (u₀ x)) disk) atTop K

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_472424.main := by
  intro hstable hpoisson hexp a b hb hba q q₀ hq hq₀ hpinch hpinch₀ hcurv
  let u : ℕ → Plane → ℝ := fun n x => Real.log (q n x)
  let u₀ : Plane → ℝ := fun x => Real.log (q₀ x)
  let w : ℕ → Plane → ℝ := fun n => curvature (q n)
  let w₀ : Plane → ℝ := curvature q₀
  have hu : ∀ n, ContDiffOn ℝ ∞ (u n) disk := fun n => smooth_log (hq n)
  have hu₀ : ContDiffOn ℝ ∞ u₀ disk := smooth_log hq₀
  have hw : ∀ n, ContDiffOn ℝ ∞ (w n) disk := fun n => smooth_curvature (hq n)
  have hw₀ : ContDiffOn ℝ ∞ w₀ disk := smooth_curvature hq₀
  have hzero : ∀ K : Set Plane, IsCompact K → K ⊆ disk →
      TendstoUniformlyOn u u₀ atTop K := hstable a b hb hba q q₀ hq hq₀ hpinch hpinch₀ hcurv
  have jets : smoothLocalLimit u u₀ := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      cases m with
      | zero =>
        intro K hK hsub
        rw [Metric.tendstoUniformlyOn_iff]
        simpa only [dist_iteratedFDerivWithin_zero] using
          Metric.tendstoUniformlyOn_iff.mp (hzero K hK hsub)
      | succ m =>
        exact hpoisson m (-2) u (fun n x => w n x * Real.exp (u n x))
          u₀ (fun x => w₀ x * Real.exp (u₀ x)) hu hu₀
          (fun n => curvature_equation (hq n)) (curvature_equation hq₀) hzero
          (fun k hk => hexp k u w u₀ w₀ hu hu₀ hw hw₀
            (fun j hj => ih j (Nat.lt_succ_of_le (hj.trans hk))) (fun j _ => hcurv j))
  intro m K hK hsub
  have oneJets : ∀ k ≤ m, ∀ K : Set Plane, IsCompact K → K ⊆ disk →
      TendstoUniformlyOn (fun _ : ℕ => iteratedFDerivWithin ℝ k (fun _ : Plane => (1 : ℝ)) disk)
        (iteratedFDerivWithin ℝ k (fun _ : Plane => (1 : ℝ)) disk) atTop K := by
    intro k _ K _ _
    exact Metric.tendstoUniformlyOn_iff.mpr (fun ε hε =>
      Eventually.of_forall (fun _ _ _ => by simpa only [dist_self] using hε))
  have he := hexp m u (fun _ _ => 1) u₀ (fun _ => 1) hu hu₀
    (fun _ => contDiffOn_const) contDiffOn_const (fun k _ => jets k) oneJets K hK hsub
  refine (he.congr (Eventually.of_forall (fun n x hx => ?_))).congr_right (fun x hx => ?_)
  · exact iteratedFDerivWithin_congr
      (fun y hy => by dsimp [u]; rw [one_mul, Real.exp_log (hq n |>.2.1 y hy)]) (hsub hx) m
  · exact iteratedFDerivWithin_congr
      (fun y hy => by dsimp [u₀]; rw [one_mul, Real.exp_log (hq₀.2.1 y hy)]) (hsub hx) m

end OMA.R_mo_472424_R1
