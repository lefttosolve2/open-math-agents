import OMAStatements.S_mo_268118

/-!
# Proof of OMA.S_mo_268118.main

Derives the equivalence between the generalized Bessel-type second-order ODE for
`y(x) = x^α exp(-b x^p / p) f(x^q)` and the rescaled Bessel ODE for `f(z)` at `z = x^q`
on `Complex.slitPlane`:
1. Establish `HasDerivAt` for complex powers `t ↦ t ^ s` on `Complex.slitPlane` via
   `Complex.cpow_def_of_ne_zero` and `Complex.hasDerivAt_log`.
2. From `ContDiffAt ℂ 2 f (x ^ q)`, obtain `HasDerivAt f (deriv f w) w` on a neighborhood of
   `x ^ q` and `HasDerivAt (deriv f) (deriv (deriv f) (x ^ q)) (x ^ q)`.
3. Compute `deriv y` on a neighborhood of `x` and differentiate `deriv y` once more at `x`
   via `HasDerivAt.congr_of_eventuallyEq`, reducing the equivalence to the nonzero factor
   `x ^ α * exp (-(b * x ^ p / p)) * q ^ 2`.
-/

namespace OMA.P_mo_268118

open Filter
open scoped Topology

private lemma hasDerivAt_cpow_slit {s t : ℂ} (ht : t ∈ Complex.slitPlane) :
    HasDerivAt (fun u : ℂ => u ^ s) (t ^ s * (s * t⁻¹)) t := by
  have ht0 : t ≠ 0 := Complex.slitPlane_ne_zero ht
  have hlog : HasDerivAt Complex.log t⁻¹ t := Complex.hasDerivAt_log ht
  have hexp : HasDerivAt (fun u : ℂ => Complex.exp (Complex.log u * s))
      (Complex.exp (Complex.log t * s) * (t⁻¹ * s)) t :=
    (hlog.mul_const s).cexp
  have heq : (fun u : ℂ => u ^ s) =ᶠ[𝓝 t] fun u : ℂ => Complex.exp (Complex.log u * s) := by
    filter_upwards [Complex.isOpen_slitPlane.eventually_mem ht] with u hu
    exact Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hu) s
  refine (hexp.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← Complex.cpow_def_of_ne_zero ht0 s]
  ring

private lemma cpow_two_mul {x r : ℂ} (hx0 : x ≠ 0) :
    x ^ (2 * r) = (x ^ r) ^ 2 := by
  rw [Complex.cpow_def_of_ne_zero hx0 (2 * r), Complex.cpow_def_of_ne_zero hx0 r]
  have hmul : Complex.log x * (2 * r) = Complex.log x * r + Complex.log x * r := by ring
  rw [hmul, Complex.exp_add, sq]

theorem main : ∀ (a b c d p q x : ℂ) (f : ℂ → ℂ),
    p ≠ 0 → q ≠ 0 → x ∈ Complex.slitPlane → ContDiffAt ℂ 2 f (x ^ q) →
    let α := (1 - a) / 2
    let y : ℂ → ℂ := fun t => t ^ α * Complex.exp (-(b * t ^ p / p)) * f (t ^ q)
    let z := x ^ q
    x ^ 2 * deriv (deriv y) x + x * (a + 2 * b * x ^ p) * deriv y x +
        (c + d * x ^ (2 * q) + b * (a + p - 1) * x ^ p + b ^ 2 * x ^ (2 * p)) * y x = 0 ↔
      z ^ 2 * deriv (deriv f) z + z * deriv f z + ((d * z ^ 2 + c - α ^ 2) / q ^ 2) * f z = 0 := by
  intro a b c d p q x f hp hq hx hf α y z
  have hx0 : x ≠ 0 := Complex.slitPlane_ne_zero hx
  let A : ℂ → ℂ := fun t => t ^ α * Complex.exp (-(b * t ^ p / p))
  have hA_deriv : ∀ {t : ℂ}, t ∈ Complex.slitPlane →
      HasDerivAt A (A t * ((α - b * t ^ p) * t⁻¹)) t := by
    intro t ht
    have hα : HasDerivAt (fun u : ℂ => u ^ α) (t ^ α * (α * t⁻¹)) t := hasDerivAt_cpow_slit ht
    have hp_pow : HasDerivAt (fun u : ℂ => u ^ p) (t ^ p * (p * t⁻¹)) t := hasDerivAt_cpow_slit ht
    have hexp : HasDerivAt (fun u : ℂ => Complex.exp (-(b * u ^ p / p)))
        (Complex.exp (-(b * t ^ p / p)) * (-(b * (t ^ p * (p * t⁻¹)) / p))) t :=
      (((hp_pow.const_mul b).div_const p).neg).cexp
    refine (hα.mul hexp).congr_deriv ?_
    dsimp [A]
    field_simp [hp]
    ring
  have hf1_ev : ∀ᶠ w in 𝓝 z, HasDerivAt f (deriv f w) w := by
    have hf_diffOn : ∃ u ∈ 𝓝 z, DifferentiableOn ℂ f u := by
      rcases hf 1 (by norm_num) with ⟨u, hu, P, hP⟩
      rw [Set.insert_eq_of_mem (Set.mem_univ z), nhdsWithin_univ] at hu
      exact ⟨u, hu, hP.differentiableOn (by norm_num)⟩
    rcases hf_diffOn with ⟨u, hu, hdiff⟩
    rcases mem_nhds_iff.mp hu with ⟨v, hvu, hvopen, hvz⟩
    filter_upwards [hvopen.eventually_mem hvz] with w hw
    exact (hdiff.differentiableAt (Filter.mem_of_superset (hvopen.mem_nhds hw) hvu)).hasDerivAt
  have hdf_z : HasDerivAt (deriv f) (deriv (deriv f) z) z := by
    have hfderiv : ContDiffAt ℂ 1 (fderiv ℂ f) z := hf.fderiv_right (by norm_num)
    have hdf_diff : DifferentiableAt ℂ (fderiv ℂ f) z := hfderiv.differentiableAt (by norm_num)
    have hdf1 : DifferentiableAt ℂ (deriv f) z := by
      change DifferentiableAt ℂ (fun w => fderiv ℂ f w 1) z
      exact hdf_diff.clm_apply (differentiableAt_const 1)
    exact hdf1.hasDerivAt
  let g : ℂ → ℂ := fun t =>
    A t * ((α - b * t ^ p) * f (t ^ q) + q * t ^ q * deriv f (t ^ q)) * t⁻¹
  have hy_deriv_ev : ∀ᶠ t in 𝓝 x, HasDerivAt y (g t) t := by
    have hq_cont : ContinuousAt (fun t : ℂ => t ^ q) x :=
      (hasDerivAt_cpow_slit hx).continuousAt
    have hf_ev_x : ∀ᶠ t in 𝓝 x, HasDerivAt f (deriv f (t ^ q)) (t ^ q) :=
      hq_cont.eventually hf1_ev
    filter_upwards [Complex.isOpen_slitPlane.eventually_mem hx, hf_ev_x] with t ht hft
    have hfq : HasDerivAt (fun u : ℂ => f (u ^ q))
        (deriv f (t ^ q) * (t ^ q * (q * t⁻¹))) t :=
      hft.comp t (hasDerivAt_cpow_slit ht)
    have hprod : HasDerivAt y
        (A t * ((α - b * t ^ p) * t⁻¹) * f (t ^ q) +
          A t * (deriv f (t ^ q) * (t ^ q * (q * t⁻¹)))) t :=
      (hA_deriv ht).mul hfq
    refine hprod.congr_deriv ?_
    dsimp [g]
    ring
  have hy'_x : deriv y x = g x := (hy_deriv_ev.self_of_nhds).deriv
  have hderiv_eq : deriv y =ᶠ[𝓝 x] g := by
    filter_upwards [hy_deriv_ev] with t ht
    exact ht.deriv
  have hAx : HasDerivAt A (A x * ((α - b * x ^ p) * x⁻¹)) x := hA_deriv hx
  have hpx : HasDerivAt (fun u : ℂ => u ^ p) (x ^ p * (p * x⁻¹)) x := hasDerivAt_cpow_slit hx
  have hqx : HasDerivAt (fun u : ℂ => u ^ q) (z * (q * x⁻¹)) x := hasDerivAt_cpow_slit hx
  have hfx : HasDerivAt (fun u : ℂ => f (u ^ q)) (deriv f z * (z * (q * x⁻¹))) x :=
    (hf1_ev.self_of_nhds).comp x hqx
  have hdfx : HasDerivAt (fun u : ℂ => deriv f (u ^ q)) (deriv (deriv f) z * (z * (q * x⁻¹))) x := by
    change HasDerivAt (deriv f ∘ fun u : ℂ => u ^ q) (deriv (deriv f) z * (z * (q * x⁻¹))) x
    exact hdf_z.comp x hqx
  have hinner : HasDerivAt
      (fun u : ℂ => (α - b * u ^ p) * f (u ^ q) + q * u ^ q * deriv f (u ^ q))
      ((-(b * (x ^ p * (p * x⁻¹)))) * f z +
          (α - b * x ^ p) * (deriv f z * (z * (q * x⁻¹))) +
        (q * (z * (q * x⁻¹))) * deriv f z +
          q * z * (deriv (deriv f) z * (z * (q * x⁻¹)))) x := by
    have h1 := ((hpx.const_mul b).const_sub α).mul hfx
    have h2 := (hqx.const_mul q).mul hdfx
    exact (h1.add h2).congr_deriv (by dsimp [z]; ring)
  have hg_x : HasDerivAt g
      ((A x * ((α - b * x ^ p) * x⁻¹) * ((α - b * x ^ p) * f z + q * z * deriv f z) +
          A x * ((-(b * (x ^ p * (p * x⁻¹)))) * f z +
            (α - b * x ^ p) * (deriv f z * (z * (q * x⁻¹))) +
            (q * (z * (q * x⁻¹))) * deriv f z +
            q * z * (deriv (deriv f) z * (z * (q * x⁻¹))))) * x⁻¹ +
        A x * ((α - b * x ^ p) * f z + q * z * deriv f z) * (-(x ^ 2)⁻¹)) x := by
    exact ((hAx.mul hinner).mul (hasDerivAt_inv hx0)).congr_deriv (by dsimp [z])
  have hy''_x : deriv (deriv y) x =
      ((A x * ((α - b * x ^ p) * x⁻¹) * ((α - b * x ^ p) * f z + q * z * deriv f z) +
          A x * ((-(b * (x ^ p * (p * x⁻¹)))) * f z +
            (α - b * x ^ p) * (deriv f z * (z * (q * x⁻¹))) +
            (q * (z * (q * x⁻¹))) * deriv f z +
            q * z * (deriv (deriv f) z * (z * (q * x⁻¹))))) * x⁻¹ +
        A x * ((α - b * x ^ p) * f z + q * z * deriv f z) * (-(x ^ 2)⁻¹)) :=
    (hg_x.congr_of_eventuallyEq hderiv_eq).deriv
  have h2q : x ^ (2 * q) = z ^ 2 := cpow_two_mul hx0
  have h2p : x ^ (2 * p) = (x ^ p) ^ 2 := cpow_two_mul hx0
  have hid :
      x ^ 2 * deriv (deriv y) x + x * (a + 2 * b * x ^ p) * deriv y x +
          (c + d * x ^ (2 * q) + b * (a + p - 1) * x ^ p + b ^ 2 * x ^ (2 * p)) * y x =
        A x * q ^ 2 *
          (z ^ 2 * deriv (deriv f) z + z * deriv f z + ((d * z ^ 2 + c - α ^ 2) / q ^ 2) * f z) := by
    rw [hy''_x, hy'_x, h2q, h2p]
    have hyx : y x = A x * f z := rfl
    have ha : a = 1 - 2 * α := by dsimp [α]; ring
    rw [hyx, ha]
    dsimp [g]
    field_simp [hx0, hq]
    ring
  rw [hid]
  have hAx0 : A x ≠ 0 := by
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    exact Complex.cpow_ne_zero_iff.mpr (.inl hx0)
  have hfac : A x * q ^ 2 ≠ 0 := mul_ne_zero hAx0 (pow_ne_zero 2 hq)
  simp [hfac]

end OMA.P_mo_268118

theorem OMA.solution : type_of% @OMA.S_mo_268118.main :=
  OMA.P_mo_268118.main
