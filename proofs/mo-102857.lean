import OMAStatements.S_mo_102857
import Mathlib


namespace SphereQuadratic

open Set MeasureTheory ENNReal
open scoped Topology

private theorem plateIntegral (q t : ℝ) (hq : 0 ≤ q) (ht : 0 < t) :
    ∫⁻ s in Ioc 0 q, ENNReal.ofReal (Real.exp (-s * t ^ 2)) =
      ENNReal.ofReal ((1 - Real.exp (-q * t ^ 2)) / t ^ 2) := by
  let F (s : ℝ) := -Real.exp (-s * t ^ 2) / t ^ 2
  have hF (s : ℝ) : HasDerivAt F (Real.exp (-s * t ^ 2)) s := by
    have he := (((hasDerivAt_id s).neg.mul_const (t ^ 2)).exp.neg.div_const (t ^ 2))
    change HasDerivAt F (-(Real.exp (-s * t ^ 2) * (-1 * t ^ 2)) / t ^ 2) s at he
    have hd : -(Real.exp (-s * t ^ 2) * (-1 * t ^ 2)) / t ^ 2 =
        Real.exp (-s * t ^ 2) := by field_simp [ht.ne']
    rwa [hd] at he
  have hi : Continuous (fun s : ℝ => Real.exp (-s * t ^ 2)) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_of_all _ (fun s => (Real.exp_pos (-s * t ^ 2)).le))]
  rw [← intervalIntegral.integral_of_le hq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s) (hi.intervalIntegrable 0 q)]
  simp [F]
  congr 1
  ring

theorem sqrtLaplace {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal ((1 - Real.exp (-q * t ^ 2)) / t ^ 2) =
      ENNReal.ofReal (Real.sqrt Real.pi * Real.sqrt q) := by
  have hm : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (Real.exp (-z.2 * z.1 ^ 2))) := by
    fun_prop
  calc
    _ = ∫⁻ t in Ioi 0, ∫⁻ s in Ioc 0 q, ENNReal.ofReal (Real.exp (-s * t ^ 2)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume) (s := Ioi (0 : ℝ))]
        with t ht using (plateIntegral q t hq ht).symm
    _ = ∫⁻ s in Ioc 0 q, ∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (-s * t ^ 2)) :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ s in Ioc 0 q, ENNReal.ofReal (Real.sqrt (Real.pi / s) / 2) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume) (s := Ioc (0 : ℝ) q)]
        with s hs
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_exp_neg_mul_sq hs.1).integrableOn (ae_of_all _ (fun t => (Real.exp_pos _).le))]
      rw [integral_gaussian_Ioi]
    _ = ∫⁻ s in Ioc 0 q, ENNReal.ofReal ((Real.sqrt Real.pi / 2) * s ^ (-1 / 2 : ℝ)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume) (s := Ioc (0 : ℝ) q)]
        with s hs
      rw [Real.sqrt_div Real.pi_nonneg, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hs.1.le, ← Real.sqrt_eq_rpow]
      congr 1
      ring
    _ = _ := by
      have hint : IntervalIntegrable (fun s : ℝ => s ^ (-1 / 2 : ℝ)) volume 0 q :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hint.1.const_mul _) ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
          mul_nonneg (by positivity) (Real.rpow_nonneg hs.1.le _))]
      rw [← intervalIntegral.integral_of_le hq, intervalIntegral.integral_const_mul]
      rw [integral_rpow (Or.inl (by norm_num))]
      norm_num
      rw [← Real.sqrt_eq_rpow]
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg Real.pi)]
      congr 1
      ring

end SphereQuadratic

namespace SphereQuadratic

open Set MeasureTheory
open scoped ENNReal NNReal Topology

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev S (n : ℕ) := Metric.sphere (0 : V n) 1

noncomputable def quad {n : ℕ} (lam : Fin n → ℝ) (x : V n) : ℝ :=
  ∑ i, lam i * (WithLp.ofLp x i) ^ 2

theorem quad_nonneg {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) (x : V n) :
    0 ≤ quad lam x := Finset.sum_nonneg fun i _ => mul_nonneg (hlam i) (sq_nonneg _)

theorem quad_continuous {n : ℕ} (lam : Fin n → ℝ) : Continuous (quad lam) := by
  unfold quad
  fun_prop

private theorem quad_smul {n : ℕ} (lam : Fin n → ℝ) (r : ℝ) (x : V n) :
    quad lam (r • x) = r ^ 2 * quad lam x := by
  simp only [quad, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem radialFactor (n : ℕ) (hn : 0 < n) :
    (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (r.1 * Real.exp (-r.1 ^ 2))
      ∂Measure.volumeIoiPow (n - 1)) =
      ENNReal.ofReal (Real.Gamma (((n : ℝ) + 1) / 2) / 2) := by
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have heq (r : Ioi (0 : ℝ)) :
      ENNReal.ofReal (r.1 ^ (n - 1)) * ENNReal.ofReal (r.1 * Real.exp (-r.1 ^ 2)) =
        ENNReal.ofReal (r.1 ^ n * Real.exp (-r.1 ^ 2)) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg r.2.le _), ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (show 1 ≤ n from hn)]
  simp_rw [Pi.mul_apply, heq]
  rw [lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ => ENNReal.ofReal (r ^ n * Real.exp (-r ^ 2)))]
  have hp (r : ℝ) : r ^ n * Real.exp (-r ^ 2) = r ^ (n : ℝ) * Real.exp (-r ^ (2 : ℝ)) := by
    rw [Real.rpow_natCast, Real.rpow_two]
  simp_rw [hp]
  have hpow : (-1 : ℝ) < n := (by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg n)
  have hint : IntegrableOn (fun r : ℝ => r ^ (n : ℝ) * Real.exp (-r ^ (2 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_rpow hpow (by norm_num)
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioi).mono
       fun r hr => mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le),
      integral_rpow_mul_exp_neg_rpow (by norm_num : (0 : ℝ) < 2)
        hpow]
  congr 1
  ring

theorem diagonal_polar {n : ℕ} [NeZero n] (lam : Fin n → ℝ) (_hlam : ∀ i, 0 ≤ lam i) :
    (∫⁻ x : V n, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2) * Real.sqrt (quad lam x))) =
      (∫⁻ u : S n, ENNReal.ofReal (Real.sqrt (quad lam u.1))
        ∂(volume : Measure (V n)).toSphere) *
      ENNReal.ofReal (Real.Gamma (((n : ℝ) + 1) / 2) / 2) := by
  let f (x : V n) := ENNReal.ofReal (Real.exp (-‖x‖ ^ 2) * Real.sqrt (quad lam x))
  let p := homeomorphUnitSphereProd (V n)
  have hv : Measurable f := by unfold f quad; fun_prop
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (V n))
  rw [finrank_euclideanSpace, Fintype.card_fin] at hmp
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h0 : ({(0 : V n)}ᶜ : Set (V n)) =ᵐ[volume] Set.univ := by
    rw [ae_eq_univ, compl_compl, measure_singleton]
  change (∫⁻ x, f x) = _
  rw [← setLIntegral_univ, ← Measure.restrict_congr_set h0, ← lintegral_subtype_comap (measurableSet_singleton _).compl f]
  calc
    _ = ∫⁻ z, f (p.symm z).1 ∂((volume : Measure (V n)).toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
      rw [← hmp.lintegral_comp (show Measurable (fun z => f (p.symm z).1) by exact hv.comp (measurable_subtype_coe.comp p.symm.measurable))]
      change (∫⁻ x : ({(0 : V n)}ᶜ : Set (V n)), f x.1 ∂(volume : Measure (V n)).comap (↑)) =
        ∫⁻ x : ({(0 : V n)}ᶜ : Set (V n)), f (p.symm (p x)).1 ∂(volume : Measure (V n)).comap (↑)
      simp only [Homeomorph.symm_apply_apply]
    _ = (∫⁻ u : S n, ENNReal.ofReal (Real.sqrt (quad lam u.1))
            ∂(volume : Measure (V n)).toSphere) *
        ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (r.1 * Real.exp (-r.1 ^ 2))
            ∂Measure.volumeIoiPow (n - 1) := by
      rw [← lintegral_prod_mul (by unfold quad; fun_prop) (by fun_prop)]
      apply lintegral_congr
      intro z
      rcases z with ⟨u, r⟩
      have hur : ‖(u : V n)‖ = 1 := by
        have hu := u.2
        rwa [Metric.mem_sphere, dist_zero_right] at hu
      have hr : 0 ≤ (r : ℝ) := r.2.le
      change f (p.symm (u,r)).1 =
        ENNReal.ofReal (Real.sqrt (quad lam u.1)) *
          ENNReal.ofReal (r.1 * Real.exp (-r.1 ^ 2))
      rw [show (p.symm (u,r)).1 = (r : ℝ) • (u : V n) from by
        simp [p, homeomorphUnitSphereProd_symm_apply_coe]]
      dsimp only [f]
      rw [norm_smul, Real.norm_of_nonneg hr, hur, mul_one, quad_smul,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      ring
    _ = _ := by rw [radialFactor n hn]

end SphereQuadratic

namespace SphereQuadratic

open Set MeasureTheory
open scoped ENNReal

private theorem gaussianFiniteProduct {n : ℕ} (b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    (∫⁻ x : V n, ENNReal.ofReal (Real.exp (-∑ i, b i * (WithLp.ofLp x i)^2))) =
      ENNReal.ofReal ((Real.sqrt Real.pi)^n / ∏ i, Real.sqrt (b i)) := by
  let f (x : Fin n → ℝ) := ENNReal.ofReal (Real.exp (-∑ i, b i * x i ^ 2))
  change (∫⁻ x : V n, f (WithLp.ofLp x)) = _
  rw [(PiLp.volume_preserving_ofLp (Fin n)).lintegral_comp (show Measurable f by dsimp [f]; fun_prop)]
  have hprod (x : Fin n → ℝ) :
      Real.exp (-∑ i, b i * x i ^ 2) = ∏ i, Real.exp (-b i * x i ^ 2) := by
    rw [← Real.exp_sum]
    congr 1
    simp only [neg_mul, Finset.sum_neg_distrib]
  have hInt : Integrable (fun x : Fin n → ℝ => ∏ i, Real.exp (-b i * x i ^ 2)) :=
    Integrable.fintype_prod_dep (fun i => integrable_exp_neg_mul_sq (hb i))
  simp only [f, hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (ae_of_all _ (fun x => Finset.prod_nonneg (fun i _ => (Real.exp_pos _).le))),
    integral_fintype_prod_volume_eq_prod (fun i (x : ℝ) => Real.exp (-b i * x ^ 2))]
  simp_rw [integral_gaussian, Real.sqrt_div Real.pi_nonneg]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem norm_sq_coords {n : ℕ} (x : V n) :
    ‖x‖^2 = ∑ i, (WithLp.ofLp x i)^2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

noncomputable def kernel {n : ℕ} (lam : Fin n → ℝ) (t : ℝ) : ℝ :=
  (1 - (∏ i, Real.sqrt (1 + t ^ 2 * lam i))⁻¹) / t ^ 2

theorem kernel_measurable {n : ℕ} (lam : Fin n → ℝ) : Measurable (kernel lam) := by
  unfold kernel
  fun_prop

theorem kernel_nonneg {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 ≤ lam i) (t : ℝ) :
    0 ≤ kernel lam t := by
  have hprod : 1 ≤ ∏ i, Real.sqrt (1 + t ^ 2 * lam i) := by
    calc
      1 = ∏ _ : Fin n, (1 : ℝ) := by simp
      _ ≤ ∏ i, Real.sqrt (1 + t ^ 2 * lam i) := by
        apply Finset.prod_le_prod (fun _ _ => zero_le_one)
        intro i _
        calc
          1 = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hlam i)))
  exact div_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hprod)) (sq_nonneg t)

theorem diagonal_gaussianKernel {n : ℕ} (lam : Fin n → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    {t : ℝ} (ht : 0 < t) :
    (∫⁻ x : V n, ENNReal.ofReal
      (Real.exp (-‖x‖ ^ 2) * ((1 - Real.exp (-quad lam x * t ^ 2)) / t ^ 2))) =
      ENNReal.ofReal ((Real.sqrt Real.pi)^n) * ENNReal.ofReal (kernel lam t) := by
  let g (x : V n) := Real.exp (-‖x‖ ^ 2)
  let h (x : V n) := Real.exp (-‖x‖ ^ 2) * Real.exp (-quad lam x * t ^ 2)
  have hng (x : V n) : 0 ≤ g x := (Real.exp_pos _).le
  have hnh (x : V n) : 0 ≤ h x := mul_nonneg (hng x) (Real.exp_pos _).le
  have hle (x : V n) : h x ≤ g x := by
    have he : Real.exp (-quad lam x * t ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (quad_nonneg hlam x)) (sq_nonneg _))
    exact mul_le_of_le_one_right (hng x) he
  have hg : (∫⁻ x, ENNReal.ofReal (g x)) = ENNReal.ofReal ((Real.sqrt Real.pi)^n) := by
    simpa [g, norm_sq_coords] using
      gaussianFiniteProduct (fun _ : Fin n => 1) (fun _ => zero_lt_one)
  have hk : (∫⁻ x, ENNReal.ofReal (h x)) =
      ENNReal.ofReal ((Real.sqrt Real.pi)^n / ∏ i, Real.sqrt (1 + t ^ 2 * lam i)) := by
    have he (x : V n) : h x = Real.exp (-∑ i, (1 + t ^ 2 * lam i) * (WithLp.ofLp x i)^2) := by
      change Real.exp (-‖x‖ ^ 2) * Real.exp (-quad lam x * t ^ 2) = _
      rw [← Real.exp_add, norm_sq_coords, quad]
      congr 1
      rw [neg_mul, Finset.sum_mul, ← neg_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp_rw [he]
    exact gaussianFiniteProduct _ (fun i => add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg _) (hlam i)))
  have hgi : Measurable fun x => ENNReal.ofReal (g x) := by unfold g; fun_prop
  have hhi : Measurable fun x => ENNReal.ofReal (h x) := by unfold h quad; fun_prop
  have heq (x : V n) :
      ENNReal.ofReal
        (Real.exp (-‖x‖ ^ 2) * ((1 - Real.exp (-quad lam x * t ^ 2)) / t ^ 2)) =
          ENNReal.ofReal ((t ^ 2)⁻¹) *
            (ENNReal.ofReal (g x) - ENNReal.ofReal (h x)) := by
    rw [← ENNReal.ofReal_sub _ (hnh x),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg t))]
    congr 1
    unfold g h
    ring
  simp_rw [heq]
  have hsub : Measurable (fun x => ENNReal.ofReal (g x) - ENNReal.ofReal (h x)) :=
    hgi.sub hhi
  have hfin : (∫⁻ x, ENNReal.ofReal (h x)) ≠ ⊤ := by rw [hk]; exact ENNReal.ofReal_ne_top
  rw [lintegral_const_mul _ hsub, lintegral_sub hhi hfin
    (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hle x)), hg, hk]
  rw [← ENNReal.ofReal_sub _ (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold kernel
  ring

end SphereQuadratic

open MeasureTheory Metric
open scoped Pointwise Matrix RealInnerProductSpace

namespace SphereQuadratic

private theorem apply_sphere_isometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (e : E ≃ₗᵢ[ℝ] E) (F : E → ℝ) :
    (∫ u : sphere (0 : E) 1, F (e u.1) ∂(volume : Measure E).toSphere) =
      ∫ u : sphere (0 : E) 1, F u.1 ∂(volume : Measure E).toSphere := by
  let ρ : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
    { toFun := fun u => ⟨e u.1, by simp⟩
      invFun := fun u => ⟨e.symm u.1, by simp⟩
      left_inv := fun u => Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun u => Subtype.ext (e.apply_symm_apply u.1)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have pres : MeasurePreserving ρ (volume : Measure E).toSphere (volume : Measure E).toSphere := by
    refine ⟨ρ.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply ρ.measurable hs, Measure.toSphere_apply' _ (ρ.measurable hs),
      Measure.toSphere_apply' _ hs]
    have cone : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (ρ ⁻¹' s)) =
        e ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩ := Set.mem_smul.mp hx
        exact Set.mem_smul.mpr ⟨r, hr, e u.1, ⟨ρ u, hu, rfl⟩, (map_smul e r u.1).symm⟩
      · intro hx
        obtain ⟨r, hr, _, ⟨u, hu, rfl⟩, eq⟩ := Set.mem_smul.mp (Set.mem_preimage.mp hx)
        exact Set.mem_smul.mpr ⟨r, hr, e.symm u.1,
          ⟨ρ.symm u, Set.mem_preimage.mpr (by rwa [ρ.apply_symm_apply]), rfl⟩,
          by rw [← map_smul, eq, e.symm_apply_apply]⟩
    rw [cone, e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding]
  exact pres.integral_comp ρ.measurableEmbedding (fun u => F u.1)

private theorem diagonal_quadratic {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hm : M.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    dotProduct x.ofLp (M *ᵥ x.ofLp) =
      ∑ i, hm.eigenvalues i * (hm.eigenvectorBasis.repr x).ofLp i ^ 2 := by
  let T := M.toEuclideanLin
  let b := hm.eigenvectorBasis
  have symm : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hm
  have eig (i : Fin n) : T (b i) = hm.eigenvalues i • b i := by
    apply WithLp.ofLp_injective
    exact hm.mulVec_eigenvectorBasis i
  have dot : dotProduct x.ofLp (M *ᵥ x.ofLp) = ⟪T x, x⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change _ = x.ofLp ⬝ᵥ star (M *ᵥ x.ofLp)
    simp
  rw [dot, ← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [symm x (b i), eig, real_inner_smul_right, ← real_inner_comm x (b i)]
  rw [OrthonormalBasis.repr_apply_apply]
  dsimp [b]
  ring

theorem spectral_sphere {n : ℕ} [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosSemidef) :
    (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Real.sqrt (dotProduct (WithLp.ofLp u.1) (M *ᵥ WithLp.ofLp u.1))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Real.sqrt (∑ i, hM.1.eigenvalues i * (WithLp.ofLp u.1 i)^2)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  simp_rw [diagonal_quadratic M hM.1]
  exact apply_sphere_isometry hM.1.eigenvectorBasis.repr
    (fun x => Real.sqrt (∑ i, hM.1.eigenvalues i * (WithLp.ofLp x i)^2))

end SphereQuadratic
namespace SphereQuadratic
open MeasureTheory Set
open scoped ENNReal NNReal Topology

theorem diagonal_integral {n : ℕ} [NeZero n] (lam : Fin n → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (K : ℝ → ℝ) (km : Measurable K) (kn : ∀ t, 0 ≤ K t)
    (gauss : ∀ t : ℝ, 0 < t →
      (∫⁻ x : V n, ENNReal.ofReal (Real.exp (-‖x‖ ^ 2) *
        ((1 - Real.exp (-quad lam x * t ^ 2)) / t ^ 2))) =
      ENNReal.ofReal ((Real.sqrt Real.pi)^n) * ENNReal.ofReal (K t)) :
    IntegrableOn K (Ioi 0) ∧
    (∫ u : S n, Real.sqrt (quad lam u.1) ∂(volume : Measure (V n)).toSphere) =
      (2 * (Real.sqrt Real.pi)^(n-1) / Real.Gamma (((n : ℝ)+1)/2)) * ∫ t in Ioi 0, K t := by
  let F (x : V n) (t : ℝ) := ENNReal.ofReal
    (Real.exp (-‖x‖ ^ 2) * ((1 - Real.exp (-quad lam x * t ^ 2)) / t ^ 2))
  let Z := Real.sqrt Real.pi
  let G := Real.Gamma (((n : ℝ)+1)/2)
  let U (u : S n) := Real.sqrt (quad lam u.1)
  let μ := (volume : Measure (V n)).toSphere
  have hp : 0 < Z := by unfold Z; positivity
  have hg : 0 < G := Real.Gamma_pos_of_pos (by positivity)
  have cm : Continuous U :=
    Real.continuous_sqrt.comp ((quad_continuous lam).comp continuous_subtype_val)
  have ci : Integrable U μ := cm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have nn : 0 ≤ᵐ[μ] U := Filter.Eventually.of_forall fun u => Real.sqrt_nonneg _
  have fm : Measurable (Function.uncurry F) := by unfold F Function.uncurry quad; fun_prop
  have xstep (x : V n) :
      (∫⁻ t in Ioi 0, F x t) = ENNReal.ofReal Z *
        ENNReal.ofReal (Real.exp (-‖x‖ ^ 2) * Real.sqrt (quad lam x)) := by
    simp only [F, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, sqrtLaplace (quad_nonneg hlam x),
      ENNReal.ofReal_mul hp.le, mul_left_comm]
  have eq : ENNReal.ofReal Z * (ENNReal.ofReal (∫ u, U u ∂μ) * ENNReal.ofReal (G/2)) =
      ENNReal.ofReal (Z^n) * (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (K t)) := by
    calc
      _ = ENNReal.ofReal Z * (∫⁻ x : V n,
            ENNReal.ofReal (Real.exp (-‖x‖^2) * Real.sqrt (quad lam x))) := by
        rw [diagonal_polar lam hlam, ofReal_integral_eq_lintegral_ofReal ci nn]
      _ = ∫⁻ x : V n, ∫⁻ t in Ioi 0, F x t := by
        simp_rw [xstep]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ∫⁻ t in Ioi 0, ∫⁻ x : V n, F x t := lintegral_lintegral_swap fm.aemeasurable
      _ = ∫⁻ t in Ioi 0, ENNReal.ofReal (Z^n) * ENNReal.ofReal (K t) := by
        apply lintegral_congr_ae
        exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => gauss t ht
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have knn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] K := Filter.Eventually.of_forall kn
  have hf : IntegrableOn K (Ioi 0) := by
    refine ⟨km.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal knn).mpr (lt_top_iff_ne_top.mpr ?_)⟩
    intro top
    have he : ENNReal.ofReal (Z^n) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hp n)).ne'
    have hh := ENNReal.mul_ne_top (a:=ENNReal.ofReal Z) ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (a:=ENNReal.ofReal (∫ u, U u ∂μ)) (b:=ENNReal.ofReal (G/2))
        ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    exact hh (eq.trans (ENNReal.mul_eq_top.mpr (Or.inl ⟨he,top⟩)))
  refine ⟨hf, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf knn] at eq
  have e := congrArg ENNReal.toReal eq
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae nn),
    ENNReal.toReal_ofReal (show 0 ≤ G/2 by positivity),
    ENNReal.toReal_ofReal (pow_nonneg hp.le n),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae knn)] at e
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have pn : Z^n = Z^(n-1)*Z := by rw [←pow_succ, Nat.sub_add_cancel hn]
  rw [pn] at e
  change (∫ u, U u ∂μ) = (2 * Z^(n-1) / G) * ∫ t in Ioi 0, K t
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff hg.ne').mpr
  apply mul_left_cancel₀ hp.ne'
  linarith only [e]

end SphereQuadratic

open SphereQuadratic MeasureTheory Set
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_102857.main := by
  intro n M hM
  change IntegrableOn (kernel hM.1.eigenvalues) (Ioi 0) ∧ _
  by_cases hn : n = 0
  · subst n
    let : IsEmpty (S 0) := ⟨fun u => by
      have hu : ‖(u : V 0)‖ = 1 := by
        have hs := u.2
        rwa [Metric.mem_sphere, dist_zero_right] at hs
      have hu0 : (u : V 0) = 0 := Subsingleton.elim _ _
      simp [hu0] at hu⟩
    have hk : kernel hM.1.eigenvalues = fun _ => 0 := by
      funext t
      simp [kernel]
    simp [hk]
  · let : NeZero n := ⟨hn⟩
    let lam := hM.1.eigenvalues
    have hnonneg : ∀ i, 0 ≤ lam i := hM.eigenvalues_nonneg
    obtain ⟨hInt, he⟩ := diagonal_integral lam hnonneg (kernel lam)
      (kernel_measurable lam) (kernel_nonneg hnonneg)
      (fun _ ht => diagonal_gaussianKernel lam hnonneg ht)
    exact ⟨hInt, (spectral_sphere M hM).trans he⟩
