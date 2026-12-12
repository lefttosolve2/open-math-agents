import OMAStatements.S_mo_357696

/-!
# Residue area diverges along every smoothing of a singular plane curve

Take the real positive normalization
\[
 \mathcal A(\lambda)=\frac{i}{2}\int_{f_\lambda=0}
     \omega_\lambda\wedge\overline{\omega_\lambda}.
\]
On a sheet projected biholomorphically to the \(x\)-plane the local area density with respect to the ordinary Lebesgue area \(dA(x)\) is \(|(f_\lambda)_y|^{-2}\). Complex conjugation and the order of the wedge are important here. The original integral is \(-2i\mathcal A(\lambda)\).

Fix any singular point on the limiting fiber at \(\lambda_0\). The assertion is local near this point, so translate it to \((0,0)\), and write \(f_0=f_{\lambda_0}\). Let \(m\ge2\) be its finite Taylor order at this point, and \(P_m\) its first nonzero homogeneous term. Use unitary linear coordinates with the vertical line avoiding the finitely many directions of the tangent cone \(P_m=0\), so \(P_m(0,y)=c y^m\) where \(c\ne0\). The unitary change multiplies the ambient holomorphic volume form by a complex scalar of absolute value one, so it does not affect the real positive area.

## Multiple sheets and the shrinking annulus

Choose \(K\ge1\) so large that, on \(|y|=K|x|\), the terms in \(P_m(x,y)-c y^m\) have absolute sum at most \(|c|\,|y|^m/4\). Each such term contains a positive power of \(x\), and the estimate follows by dividing by \(|y|^m\). The Taylor remainder is \(O((|x|+|y|)^{m+1})\). Hence for all sufficiently small \(0<|x|<r\) on this circle,
\[
 |f_0(x,y)-c y^m|\le \tfrac12|c|\,|y|^m.
\]
Fix a bidisc containing all these circles and their interiors and contained in the domain of the holomorphic family. Take \(\epsilon\) to be the maximum of the sup norms of \(f_\lambda-f_0\) and \((f_\lambda)_y-(f_0)_y\) on its closure. Choose a smaller fixed \(r>0\) if necessary. As \(\lambda\to\lambda_0\), \(\epsilon\to0\) by joint holomorphy. Set
\[
 s_\epsilon=\left(\frac{4\epsilon}{|c|K^m}\right)^{1/m}.
\]
On \(s_\epsilon<|x|<r\), the difference between \(f_\lambda(x,y)\) and \(c y^m\) on the circle is at most three quarters of \(|c|\,|y|^m\). Rouché’s theorem therefore gives exactly \(m\) roots in \(|y|<K|x|\), counted with multiplicity. A smooth nearby fiber has a holomorphic projection on its smooth one-dimensional charts. A connected component of the part over the annulus cannot project to a point: a vertical open piece would make the one-variable holomorphic function \(f_\lambda(x,\cdot)\) identically zero in the disc, contradicting the strict estimate on its circle. The critical points of a nonconstant holomorphic projection are discrete on each component. Since the fiber is second countable, the critical values form a countable, hence area-null, set. For each remaining \(x\), the \(m\) roots are distinct and simple. There is neither a need for a global sheet labelling nor a requirement that the critical values be the same for different parameters. Away from those critical values the projection is locally covered by inverse charts, and the area density is the sum of the densities of all the sheets. One may restrict to the \(m\) roots in the moving vertical disc for a lower bound, or include all simple roots in the fixed bidisc. This is ordinary change of variables in each local biholomorphic chart, with countably many such charts for the pushforward measure.

## The quantitative local lower bound

The derivative of \(f_0\) vanishes to order at least \(m-1\) at the point. On the moving discs \(|y|<K|x|\), this gives \(|(f_0)_y(x,y)|\le C_0|x|^{m-1}\). Moreover \(\epsilon<(|c|K^m/4)|x|^m\) on the annular window. Consequently
\[
 |(f_\lambda)_y(x,y)|\le C|x|^{m-1}
\]
with \(C\) fixed, independently of the parameter and all the roots in those discs. Combining the \(m\) sheets with nonnegativity gives
\[
 \mathcal A(\lambda)\;\ge\; \frac{2\pi m}{C^2}
       \int_{s_\epsilon}^{r} t^{3-2m}\,dt.
\]
For \(m=2\) this is \(4\pi C^{-2}\log(r/s_\epsilon)\). For \(m>2\) it is \(2\pi m C^{-2}(s_\epsilon^{4-2m}-r^{4-2m})/(2m-4)\). In particular it tends to infinity as \(\epsilon\downarrow0\). Only convergence to the limiting parameter is used. The global area need not be assumed finite for the local lower bound. The case \(\epsilon=0\) cannot be a smooth nearby fiber because the limiting germ is singular.

This argument establishes divergence along the actual smoothing family. The square-integrability criterion for the residue on a fixed singular hypersurface gives a related statement about the central fiber, but no such criterion is needed here. In any chart with \(r≤1\), one can replace the derivative bound by \(C|x|\), which yields a logarithmic lower bound for every multiplicity. The Lean model verifies the full annular integral lower bound with the multiplicity-dependent exponent, the sheet count estimate, and the arbitrary-approach limit via its logarithmic consequence. The holomorphic Taylor, Rouché, and area-projection steps supply its hypotheses for the source problem.

Source: https://mathoverflow.net/questions/357696/asymptotics-of-a-certain-integral-in-singularity-theory

Related central-fiber statement: Andrzej Weber, *Residue forms on singular hypersurfaces*, Theorem 6.1. https://www.mimuw.edu.pl/~aweber/ps/rl5.pdf#page=8
-/

open MeasureTheory Set Filter OMA.S_mo_357696
open scoped ENNReal Topology

namespace Residue357696

private theorem annulus_measurable (a b : ℝ) : MeasurableSet (annulus a b) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

noncomputable def inversePower (n : ℕ) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖z‖ ^ n)⁻¹

theorem annular_power_integral (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫⁻ z in annulus a b, inversePower (n+1) z) =
      ENNReal.ofReal (2 * Real.pi * ∫ t in a..b, (t ^ n)⁻¹) := by
  let I : Set ℝ := Ioo a b
  let J : Set ℝ := Ioi 0
  let Θ : Set ℝ := Ioo (-Real.pi) Real.pi
  let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t^n)⁻¹
  have hI : MeasurableSet I := measurableSet_Ioo
  have hJ : MeasurableSet J := measurableSet_Ioi
  have hΘ : MeasurableSet Θ := measurableSet_Ioo
  have hsub : I ⊆ J := fun _ h => ha.trans h.1
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hvol : volume Θ = ENNReal.ofReal (2 * Real.pi) := by
    rw [show Θ = Ioo (-Real.pi) Real.pi from rfl, Real.volume_Ioo]
    ring_nf
  have hlinv : (∫⁻ t in I, g t) = ENNReal.ofReal (∫ t in a..b, (t^n)⁻¹) := by
    have hc : ContinuousOn (fun x : ℝ => (x^n)⁻¹) (Icc a b) :=
      (continuous_id.pow n).continuousOn.inv₀ (fun _ hx => (pow_pos (ha.trans_le hx.1) _).ne')
    have hInt : IntegrableOn (fun x : ℝ => (x^n)⁻¹) I := by
      apply (hc.integrableOn_compact isCompact_Icc).mono_set
      exact Ioo_subset_Icc_self
    have hnn : ∀ᵐ t ∂(volume.restrict I), 0 ≤ (t^n)⁻¹ :=
      (ae_restrict_mem hI).mono (fun _ hz => inv_nonneg.mpr (pow_nonneg (ha.trans hz.1).le _))
    change (∫⁻ t in I, ENNReal.ofReal (t^n)⁻¹) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have hpoint (p : ℝ×ℝ) (hp : p ∈ J ×ˢ Θ) :
      ENNReal.ofReal p.1 • (annulus a b).indicator (inversePower (n+1)) (Complex.polarCoord.symm p) =
        I.indicator g p.1 := by
    have ht : 0 < p.1 := hp.1
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 :=
      (Complex.norm_polarCoord_symm p).trans (abs_of_pos ht)
    have hmem : Complex.polarCoord.symm p ∈ annulus a b ↔ p.1 ∈ I := by
      change (a < ‖Complex.polarCoord.symm p‖ ∧ ‖Complex.polarCoord.symm p‖ < b) ↔
        a < p.1 ∧ p.1 < b
      rw [hnorm]
    by_cases h : p.1 ∈ I
    · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h, inversePower, hnorm, smul_eq_mul,
        ← ENNReal.ofReal_mul ht.le]
      dsimp [g]
      congr 1
      rw [pow_succ]
      field_simp [(pow_pos ht n).ne', ht.ne']
    · rw [indicator_of_notMem (fun hx => h (hmem.mp hx)), indicator_of_notMem h, smul_zero]
  rw [← lintegral_indicator (annulus_measurable a b), ← Complex.lintegral_comp_polarCoord_symm]
  change (∫⁻ p : ℝ×ℝ in J ×ˢ Θ, _) = _
  rw [setLIntegral_congr_fun (hJ.prod hΘ) hpoint, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [lintegral_prod (fun p : ℝ×ℝ => I.indicator g p.1)
    (((hg.indicator hI).comp measurable_fst).aemeasurable)]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  rw [lintegral_mul_const (volume Θ) (hg.indicator hI), lintegral_indicator hI,
    Measure.restrict_restrict hI, inter_eq_left.mpr hsub, hlinv, hvol]
  rw [mul_comm, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]


theorem annular_integral {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫⁻ z in annulus a b, inverseSquare z) =
      ENNReal.ofReal (2 * Real.pi * Real.log (b/a)) := by
  have h := annular_power_integral 1 ha hab
  simpa [inversePower, inverseSquare, integral_inv_of_pos ha (ha.trans hab)] using h

private theorem inverseSquare_measurable : Measurable inverseSquare := by
  unfold inverseSquare
  fun_prop

theorem sheet_power_lower {d p : ℕ} {s C : ℝ} {x : ℂ} {f : ℂ → ℂ}
    (hC : 0 < C) (hx : 0 < ‖x‖) (h : ControlledPowerSheets d p s C x f) :
    ENNReal.ofReal ((d : ℝ) / C ^ 2) * inversePower (2*p) x ≤ sheetDensity s f := by
  obtain ⟨e, he⟩ := h
  have hmul (j : Fin d) : ENNReal.ofReal ((C * ‖x‖ ^ p) ^ 2)⁻¹ ≤
      inverseSquare (deriv f (e j).1) := by
    apply ENNReal.ofReal_le_ofReal
    exact inv_anti₀
      (pow_pos (norm_pos_iff.mpr (e j).2.2.2) _) (pow_le_pow_left₀ (norm_nonneg _) (he j) 2)
  have hc : ENNReal.ofReal (↑d / C ^ 2) * inversePower (2*p) x =
      (d : ℝ≥0∞) * ENNReal.ofReal ((C * ‖x‖ ^ p) ^ 2)⁻¹ := by
    unfold inversePower
    rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (d : ℝ) / C^2),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    congr 1
    have hp : (‖x‖ ^ p)^2 = ‖x‖ ^ (2*p) := by rw [← pow_mul, mul_comm p 2]
    rw [mul_pow, hp]
    field_simp [hC.ne', hx.ne']
  unfold sheetDensity
  rw [hc]
  calc
    _ = ∑' j : Fin d, ENNReal.ofReal ((C * ‖x‖ ^ p) ^ 2)⁻¹ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑' j : Fin d, inverseSquare (deriv f (e j).1) := ENNReal.tsum_le_tsum hmul
    _ ≤ ∑' y : Sheet s f, inverseSquare (deriv f y.1) :=
      ENNReal.tsum_comp_le_tsum_of_injective e.injective _

theorem sheet_lower {d : ℕ} {s C : ℝ} {x : ℂ} {f : ℂ → ℂ}
    (hC : 0 < C) (hx : 0 < ‖x‖) (h : ControlledSheets d s C x f) :
    ENNReal.ofReal ((d : ℝ) / C ^ 2) * inverseSquare x ≤ sheetDensity s f := by
  simpa [inverseSquare, inversePower] using sheet_power_lower hC hx h

theorem annular_lower {d : ℕ} {a r s C : ℝ} {F : ℂ → ℂ → ℂ}
    (ha : 0 < a) (har : a < r) (hC : 0 < C)
    (h : ∀ᵐ x ∂(volume.restrict (annulus a r)), ControlledSheets d s C x (F x)) :
    ENNReal.ofReal (2 * Real.pi * (d : ℝ) / C^2 * Real.log (r/a)) ≤ projectedArea r s F := by
  have hμ := ae_restrict_mem (μ := volume) (annulus_measurable a r)
  have hpt : ∀ᵐ x ∂(volume.restrict (annulus a r)),
      ENNReal.ofReal ((d : ℝ) / C^2) * inverseSquare x ≤ sheetDensity s (F x) := by
    filter_upwards [hμ,h] with x hx hh
    exact sheet_lower hC (ha.trans hx.1) hh
  have hball : annulus a r ⊆ Metric.ball (0 : ℂ) r := by
    intro x hx
    simpa [Metric.mem_ball, dist_zero_right] using hx.2
  unfold projectedArea
  calc
    _ = (∫⁻ x in annulus a r, ENNReal.ofReal ((d : ℝ) / C^2) * inverseSquare x) := by
      rw [lintegral_const_mul _ inverseSquare_measurable, annular_integral ha har,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (d : ℝ) / C^2)]
      congr 1
      ring
    _ ≤ ∫⁻ x in annulus a r, sheetDensity s (F x) := lintegral_mono_ae hpt
    _ ≤ _ := lintegral_mono_set hball

theorem annular_power_lower {d : ℕ} {a r s C : ℝ} {F : ℂ → ℂ → ℂ}
    (hd : 2 ≤ d) (ha : 0 < a) (har : a < r) (hC : 0 < C)
    (h : ∀ᵐ x ∂(volume.restrict (annulus a r)), ControlledPowerSheets d (d-1) s C x (F x)) :
    ENNReal.ofReal (2 * Real.pi * (d : ℝ) / C^2 *
        ∫ t in a..r, (t^(2*(d-1)-1))⁻¹) ≤ projectedArea r s F := by
  have hμ := ae_restrict_mem (μ := volume) (annulus_measurable a r)
  have hpt : ∀ᵐ x ∂(volume.restrict (annulus a r)),
      ENNReal.ofReal ((d : ℝ) / C^2) * inversePower (2*(d-1)) x ≤ sheetDensity s (F x) := by
    filter_upwards [hμ, h] with x hx hh
    exact sheet_power_lower hC (ha.trans hx.1) hh
  have hball : annulus a r ⊆ Metric.ball (0 : ℂ) r := by
    intro x hx
    simpa [Metric.mem_ball, dist_zero_right] using hx.2
  have he : 2 * (d - 1) = (2 * (d - 1) - 1) + 1 := by omega
  have hmeas : Measurable (inversePower (2*(d-1))) := by
    unfold inversePower
    fun_prop
  unfold projectedArea
  calc
    _ = (∫⁻ x in annulus a r, ENNReal.ofReal ((d : ℝ) / C^2) * inversePower (2*(d-1)) x) := by
      have hAnn := annular_power_integral (2*(d-1)-1) ha har
      rw [← he] at hAnn
      rw [lintegral_const_mul _ hmeas, hAnn,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (d : ℝ) / C^2)]
      congr 1
      ring
    _ ≤ ∫⁻ x in annulus a r, sheetDensity s (F x) := lintegral_mono_ae hpt
    _ ≤ _ := lintegral_mono_set hball

theorem diverges {ι : Type*} (L : Filter ι) (cut : ι → ℝ) (F : ι → ℂ → ℂ → ℂ)
    {d : ℕ} {r s C : ℝ} (hd : 0 < d) (hr : 0 < r) (hC : 0 < C)
    (hcut : Tendsto cut L (𝓝 0))
    (hsheets : ∀ᶠ i in L, 0 < cut i ∧
      ∀ᵐ x ∂(volume.restrict (annulus (cut i) r)), ControlledSheets d s C x (F i x)) :
    Tendsto (fun i => projectedArea r s (F i)) L (𝓝 ⊤) := by
  apply ENNReal.tendsto_nhds_top
  intro n
  let K : ℝ := 2 * Real.pi * (d : ℝ) / C^2
  have hK : 0 < K := by dsimp [K]; positivity
  let M : ℝ := ((n : ℝ) + 1) / K
  have hM : 0 < M := by dsimp [M]; positivity
  let b := r * Real.exp (-M)
  have hb : 0 < b := mul_pos hr (Real.exp_pos _)
  have hbr : b < r := by
    have hexp : Real.exp (-M) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hM)
    exact mul_lt_of_lt_one_right hr hexp
  have hsmall : ∀ᶠ i in L, cut i < b := (tendsto_order.1 hcut).2 _ hb
  filter_upwards [hsheets, hsmall] with i hi hib
  have hpositive := hi.1
  have hlog : M < Real.log (r / cut i) := by
    have hm : Real.exp M < r / cut i := by
      apply (lt_div_iff₀ hpositive).2
      dsimp [b] at hib
      rw [Real.exp_neg, ← div_eq_mul_inv] at hib
      simpa [mul_comm] using (lt_div_iff₀ (Real.exp_pos M)).mp hib
    exact (Real.lt_log_iff_exp_lt (div_pos hr hpositive)).2 hm
  have hMcalc : K * M = (n : ℝ) + 1 := by dsimp [M]; field_simp [hK.ne']
  have hlt : (n : ℝ) < K * Real.log (r / cut i) := by
    have hh := mul_lt_mul_of_pos_left hlog hK
    rw [hMcalc] at hh
    linarith
  have harea := annular_lower hpositive (hib.trans hbr) hC hi.2
  have hlt' : (n : ℝ≥0∞) < ENNReal.ofReal (K * Real.log (r / cut i)) := by
    rw [← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg n)).2 hlt
  exact hlt'.trans_le harea

theorem diverges_power {ι : Type*} (L : Filter ι) (cut : ι → ℝ)
    (F : ι → ℂ → ℂ → ℂ) {d : ℕ} {r s C : ℝ} (hd : 2 ≤ d)
    (hr : 0 < r) (hrone : r ≤ 1) (hC : 0 < C) (hcut : Tendsto cut L (𝓝 0))
    (hsheets : ∀ᶠ i in L, 0 < cut i ∧ ∀ᵐ x ∂(volume.restrict (annulus (cut i) r)),
      ControlledPowerSheets d (d-1) s C x (F i x)) :
    Tendsto (fun i => projectedArea r s (F i)) L (𝓝 ⊤) := by
  apply diverges L cut F (by omega : 0 < d) hr hC hcut
  filter_upwards [hsheets] with i hi
  refine ⟨hi.1, ?_⟩
  filter_upwards [hi.2, ae_restrict_mem (μ := volume) (annulus_measurable (cut i) r)] with x hx hxr
  obtain ⟨e, he⟩ := hx
  refine ⟨e, fun j => (he j).trans ?_⟩
  rw [pow_one]
  apply mul_le_mul_of_nonneg_left _ hC.le
  have hu : ‖x‖ ≤ 1 := hxr.2.le.trans hrone
  simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg x) hu (by omega : 1 ≤ d-1)

theorem total_area_diverges {ι : Type*} (L : Filter ι) (cut : ι → ℝ)
    (F : ι → ℂ → ℂ → ℂ) (A : ι → ℝ≥0∞) {d : ℕ} {r s C : ℝ} (hd : 2 ≤ d)
    (hr : 0 < r) (hrone : r ≤ 1) (hC : 0 < C) (hcut : Tendsto cut L (𝓝 0))
    (hsheets : ∀ᶠ i in L, 0 < cut i ∧ ∀ᵐ x ∂(volume.restrict (annulus (cut i) r)),
      ControlledPowerSheets d (d-1) s C x (F i x))
    (hA : ∀ᶠ i in L, projectedArea r s (F i) ≤ A i) :
    Tendsto A L (𝓝 ⊤) := by
  have h := diverges_power L cut F hd hr hrone hC hcut hsheets
  apply ENNReal.tendsto_nhds_top
  intro n
  filter_upwards [ENNReal.tendsto_nhds_top_iff_nat.mp h n, hA] with i hn hi
  exact hn.trans_le hi

end Residue357696

theorem OMA.solution : type_of% @OMA.S_mo_357696.main := by
  constructor
  · intro d a r s C F hd ha har hC h
    exact Residue357696.annular_power_lower hd ha har hC h
  · intro ι L cut F A d r s C hd hr hrone hC hc hs hA
    exact Residue357696.total_area_diverges L cut F A hd hr hrone hC hc hs hA
