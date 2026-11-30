import OMAStatements.S_mo_321989
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Order.DenselyOrdered

-- Problem: no C^2 solution of 4 f_t f_xx = 1 with f(T, ·) = 0 (MathOverflow 321989)
-- Upstream: formal-conjectures statements/mo-321989.lean (declaration OMA.S_mo_321989.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- The slice derivatives are D1 = Df (1,0) and D22 = D(Df (0,1)) (0,1), continuous for C^2 f.
-- f(T, ·) = 0 near x gives D22 (T, x) = 0, but 4 D1 D22 = 1 on [0, T) × {x}, and T lies in
-- the closure of [0, T).

namespace OMA.P321989

noncomputable def D2 (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1)

theorem slice_t {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (t x : ℝ) :
    deriv (fun s => f (s, x)) t = fderiv ℝ f (t, x) (1, 0) := by
  have h : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hf (t, x)).hasFDerivAt.comp_hasDerivAt t h).deriv

theorem slice_x {g : ℝ × ℝ → ℝ} (hg : Differentiable ℝ g) (t y : ℝ) :
    deriv (fun z => g (t, z)) y = fderiv ℝ g (t, y) (0, 1) := by
  have h : HasDerivAt (fun z : ℝ => (t, z)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
  exact ((hg (t, y)).hasFDerivAt.comp_hasDerivAt y h).deriv

end OMA.P321989

theorem OMA.solution : type_of% @OMA.S_mo_321989.main := by
  rintro T hT ⟨f, hf, h0, -, heq⟩
  have hd1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD2 : ContDiff ℝ 1 (OMA.P321989.D2 f) := by
    unfold OMA.P321989.D2
    exact hfd.clm_apply contDiff_const
  have hD2d : Differentiable ℝ (OMA.P321989.D2 f) := hD2.differentiable (by norm_num)
  have x0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  -- rewrite the equation with the continuous partials
  let g : ℝ → ℝ := fun t =>
    4 * fderiv ℝ f (t, 0) (1, 0) * fderiv ℝ (OMA.P321989.D2 f) (t, 0) (0, 1)
  have hg_eq : ∀ t ∈ Set.Ico (0 : ℝ) T, g t = 1 := by
    intro t ht
    have e := heq t ht 0 x0
    have e2 : (fun y => deriv (fun z => f (t, z)) y) = fun y => OMA.P321989.D2 f (t, y) := by
      funext y; exact OMA.P321989.slice_x hd1 t y
    rw [OMA.P321989.slice_t hd1, e2, OMA.P321989.slice_x hD2d] at e
    exact e
  have hgc : Continuous g := by
    have c1 : Continuous fun t : ℝ => fderiv ℝ f (t, 0) (1, 0) :=
      ((hfd.continuous.clm_apply continuous_const).comp
        (continuous_id.prodMk continuous_const))
    have c2 : Continuous fun t : ℝ => fderiv ℝ (OMA.P321989.D2 f) (t, 0) (0, 1) :=
      (((hD2.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
        (continuous_id.prodMk continuous_const))
    exact (continuous_const.mul c1).mul c2
  -- at t = T the second x-derivative vanishes
  have hD2T : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, OMA.P321989.D2 f (T, y) = 0 := by
    intro y hy
    show fderiv ℝ f (T, y) (0, 1) = 0
    rw [← OMA.P321989.slice_x hd1 T y]
    have hev : (fun z => f (T, z)) =ᶠ[nhds y] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun z hz => h0 z hz
    rw [hev.deriv_eq, deriv_const]
  have hgT : g T = 0 := by
    have hev : (fun y => OMA.P321989.D2 f (T, y)) =ᶠ[nhds (0 : ℝ)] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds x0) fun z hz => hD2T z hz
    have : fderiv ℝ (OMA.P321989.D2 f) (T, 0) (0, 1) = 0 := by
      rw [← OMA.P321989.slice_x hD2d T 0, hev.deriv_eq, deriv_const]
    simp only [g, this, mul_zero]
  have hcl : T ∈ closure (Set.Ico (0 : ℝ) T) := by
    rw [closure_Ico hT.ne]
    exact ⟨hT.le, le_rfl⟩
  have hsub : closure (Set.Ico (0 : ℝ) T) ⊆ {t | g t = 1} :=
    closure_minimal (fun t ht => hg_eq t ht) (isClosed_eq hgc continuous_const)
  have := hsub hcl
  simp only [Set.mem_setOf_eq, hgT] at this
  norm_num at this
