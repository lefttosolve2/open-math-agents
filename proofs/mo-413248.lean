import OMAStatements.S_mo_413248
import Mathlib

-- Credit: @treybeathard-jpg
/-!
## Construction of the cut data

Use the complete finite-area hyperbolic surface convention (no boundary)
and the nonnegative flat connection Laplacian with its L² realization.
Take any m orthonormal eigensections of eigenvalues strictly below 1/4,
including zero if present, and write u for a linear combination with
coefficients v. By the quadratic form identity,
4∫|∇u|² − ∫|u|² = ∑ᵢ (4λᵢ−1)|vᵢ|².
The sections are smooth by interior regularity and have finite energy.
We describe the inputs to the checked estimate. This part uses standard
facts on hyperbolic surfaces and is not formalized below.

Each end has coordinates x mod w, y ≥ Y in the usual half-plane metric.
Increase Y to at least w, leaving a compact core with smooth boundary.
Partition that core into finitely many small cells with contractible
interiors, recording the n complex component means in a parallel frame
on each. To see how small suffices, start with a finite smooth triangulation
of the compact surface with boundary and subdivide each reference triangle
by repeated midpoint subdivisions. The pullback metrics are uniformly
comparable to the Euclidean metric, with volume densities uniformly bounded
above and below. The reference triangle Poincaré inequality rescales by
the square of the diameter. Use the Euclidean component means, then compare
mass and energy with the pullback metric. Thus on a fine enough fixed
subdivision, a zero mean gives mass ≤ 4 energy on each cell. These constants
are unchanged on summing over the fiber coordinates. Core contributions
in Cut are four times the energy minus the mass on each cell.

Cut a cusp along a vertical seam. Work in a parallel unitary frame on the
resulting strip. No boundary condition across the seam is used in the
estimates. The Euclidean x-average h(y) of one component and the fluctuation
u−h split both the mass ∫|u|² dx dy/y² and the energy
∫(|∂x u|²+|∂y u|²) dx dy orthogonally. For a zero-mean fluctuation f on
[0,w], |f(x)| ≤ ∫|f'| by averaging differences. Thus
∫|f|² ≤ w² ∫|f'|². Since y≥w, the fluctuation gives a nonnegative shifted
form on every truncation Y ≤ y ≤ Y exp T. Sum these terms per cusp.

Record h(Y) for each complex component. For each of its real and imaginary
parts separately let t = log(y/Y) and g(t) = sqrt(w/y) h(y), now using
h for that real part. Then the mass of the mean is ∫g² dt and its energy
is ∫(g'+g/2)² dt. Extend g to negative t by its affine first jet at zero.
This is C¹. The data map concatenates the core averages and cusp traces.
As T tends to infinity the truncated mass and energy both converge to their
full values, giving the decomposition in Cut.

Lean proves the sharp one-dimensional estimate including its endpoint
term, adds all contributions, passes to the limit and bounds the dimension
by injectivity. As k and c depend only on the surface and m was arbitrary,
this gives at most (k+c)n small eigenvalues with multiplicity, uniformly
over all unitary representations. A compact surface just has c = 0.
-/
open OMA.S_mo_413248 Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_413248.main := by
  have hardy (g : ℝ → ℝ) (h : ContDiff ℝ 1 g) (hz : g 0 = 0)
      (T : ℝ) (hT : 0 ≤ T) : 2 * g T ^ 2 ≤ channel g T := by
    have hg := h.continuous
    have hd := h.continuous_deriv_one
    have df (t : ℝ) :
        HasDerivAt (fun t => 2 * g t ^ 2) (4 * g t * deriv g t) t := by
      have d := (h.differentiable one_ne_zero t).hasDerivAt
      rw [show 4 * g t * deriv g t = 2 * (deriv g t * g t + g t * deriv g t) by ring]
      simpa only [pow_two] using (d.fun_mul d).const_mul (2 : ℝ)
    have hi : Continuous (fun t => 4 * g t * deriv g t) := by fun_prop
    have hj : Continuous (fun t => 4 * (deriv g t + g t / 2)^2 - g t ^ 2) := by fun_prop
    have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => df t) (hi.intervalIntegrable 0 T)
    norm_num [hz] at eq
    rw [← eq]
    apply intervalIntegral.integral_mono_on hT (hi.intervalIntegrable _ _) (hj.intervalIntegrable _ _)
    intro x _
    nlinarith [sq_nonneg (deriv g x)]
  refine ⟨hardy, ?_⟩
  intro n k c m ev small D
  have inj : Function.Injective D.data := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hn : 0 ≤ ∑ i, (4 * ev i - 1) * ‖v i‖ ^ 2 := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds (D.decomposition v)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      refine add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => D.cellPoincare v hv i)
        (Finset.sum_nonneg fun i _ => D.horizontal v i T hT)) ?_
      exact Finset.sum_nonneg fun j _ =>
        (mul_nonneg (by norm_num) (sq_nonneg _)).trans
          (hardy _ (D.smooth v j) (D.traceZero v hv j) T hT)
    funext i
    change v i = 0
    by_contra hne
    have neg (j : Fin m) : 4 * ev j - 1 < 0 := by linarith [small j]
    apply hn.not_gt
    exact Finset.sum_neg' (fun j _ => mul_nonpos_of_nonpos_of_nonneg
      (neg j).le (sq_nonneg _)) ⟨i, Finset.mem_univ _, mul_neg_of_neg_of_pos
        (neg i) (sq_pos_of_pos (norm_pos_iff.mpr hne))⟩
  refine ⟨inj, ?_⟩
  simpa only [Coeff, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective inj
