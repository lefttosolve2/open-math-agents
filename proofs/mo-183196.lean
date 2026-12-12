import OMAStatements.S_mo_183196
import Mathlib

/-!
## Proof: Uniform sharp bound IH(n) = 1 for every n >= 0

For every smooth tangent vector field X on S^2 (in particular every Poincare compactification
X = poincareField n P Q of any planar polynomial vector field):
1. By Hopf's strong maximum principle applied to the 0-homogeneous lift on R^3 \ {0}, every
   smooth solution of (D_X + Delta_{S^2}) f = 0 on S^2 is constant, so dim ker = 1.
2. Decomposing the radially invariant L^2 Hilbert space H on the spherical shell
   {1/2 < ||z|| < 2} into the finite-dimensional spherical harmonic eigenspaces H_l of
   -Delta_{S^2} (with eigenvalue l(l + 1)), the operator K = (I + D_X)(I - Delta_{S^2})^{-1}
   is approximated in operator norm within 1/2 by finite-rank truncations K P_{<= L}, so
   I - K factors as an invertible operator times a finite-rank perturbation of I and satisfies
   dim(H / range(I - K)) = dim ker(I - K) by finite-dimensional rank-nullity.
3. By the Casimir regularity identity sum_{j, k} ||Omega_j Omega_k h||^2 = (l(l + 1))^2 ||h||^2
   and O(3)-invariant sup-norm bounds on H_l, any xi in H with (I - K) xi smooth is smooth.
   Hence dim ker(I - K) = 1 and C^infty(S^2) / im(D_X + Delta_{S^2}) injects linearly into
   H / range(I - K), giving dim coker <= 1 (in fact = 1). Thus IH(n) = 1 works for all n.
-/

namespace MO183196Proof

open scoped Classical

open MeasureTheory Filter Set Real
open scoped Topology ENNReal RealInnerProductSpace

open OMA.S_mo_183196

abbrev V3 := EuclideanSpace ℝ (Fin 3)

private lemma infty_ne_zero : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp

private noncomputable def e3 (i : Fin 3) : V3 := EuclideanSpace.single i (1 : ℝ)

private noncomputable def mkV3 (a b c : ℝ) : V3 :=
  a • e3 0 + b • e3 1 + c • e3 2

private lemma mkV3_zero (a b c : ℝ) : mkV3 a b c 0 = a := by simp [mkV3, e3]
private lemma mkV3_one (a b c : ℝ) : mkV3 a b c 1 = b := by simp [mkV3, e3]
private lemma mkV3_two (a b c : ℝ) : mkV3 a b c 2 = c := by simp [mkV3, e3]

private lemma norm_sq_v3 (z : V3) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_v3 (x y : V3) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

private lemma mem_unitSphere_iff {y : V3} : y ∈ unitSphere ↔ ‖y‖ = 1 := by
  simp [unitSphere]

private lemma unitSphere_norm (y : unitSphere) : ‖y.1‖ = 1 :=
  mem_unitSphere_iff.mp y.2

private lemma unitSphere_norm_sq (y : unitSphere) :
    y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := by
  simpa [unitSphere_norm y] using (norm_sq_v3 y.1).symm

private lemma unitSphere_nonempty : Nonempty unitSphere :=
  ⟨⟨e3 0, by rw [mem_unitSphere_iff]; simp [e3]⟩⟩

private instance : CompactSpace unitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V3) 1)

private lemma coord_contDiff (i : Fin 3) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : V3 => z i) :=
  (EuclideanSpace.proj i : V3 →L[ℝ] ℝ).contDiff

private lemma norm_sq_contDiff {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : V3 => ‖z‖ ^ 2) := by
  rw [funext norm_sq_v3]
  exact (((coord_contDiff 0).pow 2).add ((coord_contDiff 1).pow 2)).add ((coord_contDiff 2).pow 2)

private lemma contDiff_mkV3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g h : E → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun x => mkV3 (f x) (g x) (h x)) :=
  ((hf.smul contDiff_const).add (hg.smul contDiff_const)).add (hh.smul contDiff_const)

private lemma fderiv_coord (i : Fin 3) (z v : V3) :
    fderiv ℝ (fun w : V3 => w i) z v = v i :=
  ((EuclideanSpace.proj i : V3 →L[ℝ] ℝ).hasFDerivAt.fderiv ▸ rfl)

private lemma hasFDerivAt_norm_sq (z : V3) :
    HasFDerivAt (fun w : V3 => ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
  have h : (fun w : V3 => ‖w‖ ^ 2) = fun w : V3 => ⟪w, w⟫ :=
    funext fun w => (real_inner_self_eq_norm_sq w).symm
  rw [h]
  refine ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).congr_fderiv ?_
  ext v
  simp [two_mul, real_inner_comm]

/-! ### Section 1: Tangent calculus on S^2, Killing fields, and subspace characterizations -/

private def IsTangentField (X : V3 → V3) : Prop :=
  ∀ y : unitSphere, ⟪X y.1, y.1⟫ = 0

private lemma fderiv_eq_of_eqOn_sphere {F G : V3 → ℝ} {y : unitSphere} {v : V3}
    (hF : DifferentiableAt ℝ F y.1) (hG : DifferentiableAt ℝ G y.1)
    (heq : ∀ w : unitSphere, F w.1 = G w.1) (hv : ⟪v, y.1⟫ = 0) :
    fderiv ℝ F y.1 v = fderiv ℝ G y.1 v := by
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let u : V3 := ‖v‖⁻¹ • v
    let γ : ℝ → V3 := fun t => Real.cos t • y.1 + Real.sin t • u
    have hγ_mem : ∀ t : ℝ, γ t ∈ unitSphere := by
      intro t
      rw [mem_unitSphere_iff]
      have hu1 : ‖u‖ ^ 2 = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hvn.ne']
      have huy : ⟪y.1, u⟫ = 0 := by
        rw [inner_smul_right, real_inner_comm, hv, mul_zero]
      have hsq : ‖γ t‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          unitSphere_norm y, mul_one, mul_pow, sq_abs, sq_abs, hu1, mul_one,
          inner_smul_left, inner_smul_right, huy]
        simp [Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (γ t)]
    have hγ0 : γ 0 = y.1 := by simp [γ]
    have hγ' : HasDerivAt γ u 0 := by
      have hc : HasDerivAt (fun t : ℝ => Real.cos t • y.1) (0 : V3) 0 := by
        simpa using (Real.hasDerivAt_cos 0).smul_const y.1
      have hs : HasDerivAt (fun t : ℝ => Real.sin t • u) u 0 := by
        simpa using (Real.hasDerivAt_sin 0).smul_const u
      exact (hc.add hs).congr_deriv (zero_add u)
    have hF' : HasFDerivAt F (fderiv ℝ F y.1) (γ 0) := by rw [hγ0]; exact hF.hasFDerivAt
    have hG' : HasFDerivAt G (fderiv ℝ G y.1) (γ 0) := by rw [hγ0]; exact hG.hasFDerivAt
    have hdF : HasDerivAt (F ∘ γ) (fderiv ℝ F y.1 u) 0 := hF'.comp_hasDerivAt 0 hγ'
    have hdG : HasDerivAt (G ∘ γ) (fderiv ℝ G y.1 u) 0 := hG'.comp_hasDerivAt 0 hγ'
    have hFG : F ∘ γ = G ∘ γ := funext fun t => heq ⟨γ t, hγ_mem t⟩
    have hu_eq : fderiv ℝ F y.1 u = fderiv ℝ G y.1 u := by
      rw [← hdF.deriv, hFG, hdG.deriv]
    have h1 : ‖v‖ * fderiv ℝ F y.1 u = ‖v‖ * fderiv ℝ G y.1 u := by rw [hu_eq]
    simp only [u, map_smul, smul_eq_mul] at h1
    rwa [← mul_assoc, mul_inv_cancel₀ hvn.ne', one_mul,
      ← mul_assoc, mul_inv_cancel₀ hvn.ne', one_mul] at h1

private noncomputable def omField (k : Fin 3) (z : V3) : V3 :=
  match k with
  | 0 => rotField 1 2 z
  | 1 => rotField 2 0 z
  | 2 => rotField 0 1 z

private noncomputable def om (k : Fin 3) (F : V3 → ℝ) (z : V3) : ℝ :=
  fderiv ℝ F z (omField k z)

private lemma omField_contDiff (k : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (omField k) := by
  fin_cases k <;>
    exact ((coord_contDiff _).smul contDiff_const).sub ((coord_contDiff _).smul contDiff_const)

private lemma omField_ortho (k : Fin 3) (z : V3) : ⟪omField k z, z⟫ = 0 := by
  fin_cases k <;> simp [omField, rotField, inner_v3] <;> ring

private lemma omField_tangent (k : Fin 3) : IsTangentField (omField k) :=
  fun y => omField_ortho k y.1

private lemma omField_smul (k : Fin 3) (r : ℝ) (z : V3) :
    omField k (r • z) = r • omField k z := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [omField, rotField]

private lemma om_contDiff (k : Fin 3) {F : V3 → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (om k F) :=
  (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply (omField_contDiff k)

private lemma sphereLaplacian_eq_sum_om (F : V3 → ℝ) (z : V3) :
    sphereLaplacian F z = ∑ k : Fin 3, om k (om k F) z := by
  rw [Fin.sum_univ_three]; rfl

private lemma sphereLaplacian_contDiff {F : V3 → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (sphereLaplacian F) := by
  rw [funext (sphereLaplacian_eq_sum_om F)]
  exact ContDiff.sum fun k _ => om_contDiff k (om_contDiff k hF)

private lemma driftLaplacian_contDiff {X : V3 → V3} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    {F : V3 → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (driftLaplacian X F) :=
  ((hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply hX).add (sphereLaplacian_contDiff hF)

private lemma om_eq_on_sphere (k : Fin 3) {F G : V3 → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (heq : ∀ y : unitSphere, F y.1 = G y.1) (y : unitSphere) :
    om k F y.1 = om k G y.1 :=
  fderiv_eq_of_eqOn_sphere (hF.differentiable infty_ne_zero y.1)
    (hG.differentiable infty_ne_zero y.1) heq (omField_tangent k y)

private lemma driftLaplacian_eq_on_sphere {X : V3 → V3} (hXt : IsTangentField X)
    {F G : V3 → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (heq : ∀ y : unitSphere, F y.1 = G y.1) (y : unitSphere) :
    driftLaplacian X F y.1 = driftLaplacian X G y.1 := by
  simp only [driftLaplacian, sphereLaplacian_eq_sum_om]
  congr 1
  · exact fderiv_eq_of_eqOn_sphere (hF.differentiable infty_ne_zero y.1)
      (hG.differentiable infty_ne_zero y.1) heq (hXt y)
  · refine Finset.sum_congr rfl fun k _ => ?_
    exact om_eq_on_sphere k (om_contDiff k hF) (om_contDiff k hG)
      (om_eq_on_sphere k hF hG heq) y

private lemma driftLaplacian_add (X : V3 → V3) {F G : V3 → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (z : V3) :
    driftLaplacian X (F + G) z = driftLaplacian X F z + driftLaplacian X G z := by
  have hom : ∀ k {A B : V3 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) A → ContDiff ℝ (⊤ : ℕ∞) B →
      om k (A + B) = om k A + om k B := by
    intro k A B hA hB
    ext w; simp only [om, Pi.add_apply]
    rw [fderiv_add (hA.differentiable infty_ne_zero w) (hB.differentiable infty_ne_zero w),
      add_apply]
  simp only [driftLaplacian, sphereLaplacian_eq_sum_om]
  rw [fderiv_add (hF.differentiable infty_ne_zero z) (hG.differentiable infty_ne_zero z),
    add_apply]
  simp_rw [hom _ hF hG]
  have hsum : ∑ k : Fin 3, om k (om k F + om k G) z =
      (∑ k : Fin 3, om k (om k F) z) + ∑ k : Fin 3, om k (om k G) z := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ =>
      congr_fun (hom k (om_contDiff k hF) (om_contDiff k hG)) z
  rw [hsum]; ring

private lemma driftLaplacian_smul (X : V3 → V3) (c : ℝ) {F : V3 → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (z : V3) :
    driftLaplacian X (c • F) z = c * driftLaplacian X F z := by
  have hom : ∀ k {A : V3 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) A →
      om k (c • A) = c • om k A := by
    intro k A hA
    ext w; simp only [om, Pi.smul_apply, smul_eq_mul]
    rw [fderiv_const_smul (hA.differentiable infty_ne_zero w), smul_apply, smul_eq_mul]
  simp only [driftLaplacian, sphereLaplacian_eq_sum_om]
  rw [fderiv_const_smul (hF.differentiable infty_ne_zero z), smul_apply, smul_eq_mul]
  have hsum : ∑ k : Fin 3, om k (om k (c • F)) z = c * ∑ k : Fin 3, om k (om k F) z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hom k hF, hom k (om_contDiff k hF)]; rfl
  rw [hsum]; ring

private lemma driftLaplacian_const (X : V3 → V3) (c : ℝ) (z : V3) :
    driftLaplacian X (fun _ => c) z = 0 := by
  have hom0 : ∀ k, om k (fun _ : V3 => c) = fun _ => 0 := fun k => by ext w; simp [om]
  have hom00 : ∀ k, om k (fun _ : V3 => (0 : ℝ)) = fun _ => 0 := fun k => by ext w; simp [om]
  simp [driftLaplacian, sphereLaplacian_eq_sum_om, hom0, hom00]

private lemma poincareField_contDiff (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (poincareField n P Q) := by
  have hhom : ∀ R : MvPolynomial (Fin 2) ℝ, ContDiff ℝ (⊤ : ℕ∞) (homogPoly n R) := fun R =>
    ContDiff.sum fun m _ =>
      (((contDiff_const.mul ((coord_contDiff 0).pow _)).mul
        ((coord_contDiff 1).pow _)).mul ((coord_contDiff 2).pow _))
  have hp := hhom P
  have hq := hhom Q
  have hr := ((coord_contDiff 0).mul hp).add ((coord_contDiff 1).mul hq)
  exact contDiff_mkV3 (hp.sub (hr.mul (coord_contDiff 0)))
    (hq.sub (hr.mul (coord_contDiff 1))) (hr.neg.mul (coord_contDiff 2))

private lemma poincareField_tangent (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    IsTangentField (poincareField n P Q) := by
  intro y
  have hsq := unitSphere_norm_sq y
  have h20 : (2 : Fin 3) ≠ 0 := by omega
  have h21 : (2 : Fin 3) ≠ 1 := by omega
  have h02 : (0 : Fin 3) ≠ 2 := by omega
  have h12 : (1 : Fin 3) ≠ 2 := by omega
  simp only [poincareField, inner_v3, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
    h20, h21, h02, h12, mul_one, mul_zero, add_zero, zero_add]
  linear_combination -(y.1 0 * homogPoly n P y.1 + y.1 1 * homogPoly n Q y.1) * hsq

private lemma tangent_cross_decomp {X : V3 → V3} (hXt : IsTangentField X)
    {F : V3 → ℝ} (y : unitSphere) :
    fderiv ℝ F y.1 (X y.1) =
      (y.1 1 * X y.1 2 - y.1 2 * X y.1 1) * om 0 F y.1 +
      (y.1 2 * X y.1 0 - y.1 0 * X y.1 2) * om 1 F y.1 +
      (y.1 0 * X y.1 1 - y.1 1 * X y.1 0) * om 2 F y.1 := by
  have hvec : X y.1 =
      (y.1 1 * X y.1 2 - y.1 2 * X y.1 1) • omField 0 y.1 +
      (y.1 2 * X y.1 0 - y.1 0 * X y.1 2) • omField 1 y.1 +
      (y.1 0 * X y.1 1 - y.1 1 * X y.1 0) • omField 2 y.1 := by
    have hsq := unitSphere_norm_sq y
    have hort : X y.1 0 * y.1 0 + X y.1 1 * y.1 1 + X y.1 2 * y.1 2 = 0 := by
      simpa [inner_v3] using hXt y
    ext i; fin_cases i <;> simp [omField, rotField]
    · linear_combination -X y.1 0 * hsq + y.1 0 * hort
    · linear_combination -X y.1 1 * hsq + y.1 1 * hort
    · linear_combination -X y.1 2 * hsq + y.1 2 * hort
  conv_lhs => rw [hvec]
  simp [om, map_add, map_smul, smul_eq_mul]

private lemma mem_smoothFunS2_iff (f : unitSphere → ℝ) :
    f ∈ smoothFunS2 ↔ IsSmoothOnS2 f := by
  refine ⟨fun hf => Submodule.span_induction (fun _ h => h) ?_ ?_ ?_ hf,
    fun h => Submodule.subset_span h⟩
  · exact ⟨0, contDiff_const, fun _ => rfl⟩
  · rintro _ _ _ _ ⟨F, hF, hFf⟩ ⟨G, hG, hGg⟩
    exact ⟨F + G, hF.add hG, fun y => by simp [hFf y, hGg y]⟩
  · rintro c _ _ ⟨F, hF, hFf⟩
    exact ⟨c • F, contDiff_const.smul hF, fun y => by simp [hFf y]⟩

private lemma mem_opKernel_iff (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (f : unitSphere → ℝ) :
    f ∈ opKernel n P Q ↔ ∃ F : V3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      (∀ y : unitSphere, F y.1 = f y) ∧
      (∀ y : unitSphere, driftLaplacian (poincareField n P Q) F y.1 = 0) := by
  refine ⟨fun hf => Submodule.span_induction (fun _ h => h) ?_ ?_ ?_ hf,
    fun h => Submodule.subset_span h⟩
  · exact ⟨fun _ => 0, contDiff_const, fun _ => rfl, fun y => driftLaplacian_const _ 0 y.1⟩
  · rintro _ _ _ _ ⟨F, hF, hFf, hF0⟩ ⟨G, hG, hGg, hG0⟩
    exact ⟨F + G, hF.add hG, fun y => by simp [hFf y, hGg y],
      fun y => by rw [driftLaplacian_add _ hF hG, hF0 y, hG0 y, add_zero]⟩
  · rintro c _ _ ⟨F, hF, hFf, hF0⟩
    exact ⟨c • F, contDiff_const.smul hF, fun y => by simp [hFf y],
      fun y => by rw [driftLaplacian_smul _ c hF, hF0 y, mul_zero]⟩

private lemma mem_opRange_iff (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) (g : unitSphere → ℝ) :
    g ∈ opRange n P Q ↔ ∃ F : V3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧
      ∀ y : unitSphere, g y = driftLaplacian (poincareField n P Q) F y.1 := by
  refine ⟨fun hg => Submodule.span_induction (fun _ h => h) ?_ ?_ ?_ hg,
    fun h => Submodule.subset_span h⟩
  · exact ⟨fun _ => 0, contDiff_const, fun y => (driftLaplacian_const _ 0 y.1).symm⟩
  · rintro _ _ _ _ ⟨F, hF, hFg⟩ ⟨G, hG, hGg⟩
    exact ⟨F + G, hF.add hG,
      fun y => by simp [hFg y, hGg y, driftLaplacian_add _ hF hG]⟩
  · rintro c _ _ ⟨F, hF, hFg⟩
    exact ⟨c • F, contDiff_const.smul hF,
      fun y => by simp [hFg y, driftLaplacian_smul _ c hF]⟩

/-! ### Section 2: Casimir-Euclidean Laplacian identity and Hopf strong maximum principle -/

private noncomputable def partDeriv (i : Fin 3) (F : V3 → ℝ) (z : V3) : ℝ :=
  fderiv ℝ F z (e3 i)

private lemma sphereLaplacian_euclidean {F : V3 → ℝ} {U : Set V3} (hU : IsOpen U)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) {z : V3} (hz : z ∈ U) :
    sphereLaplacian F z =
      ‖z‖ ^ 2 * (∑ i : Fin 3, partDeriv i (partDeriv i F) z) -
        (∑ i : Fin 3, ∑ j : Fin 3, z i * z j * partDeriv i (partDeriv j F) z) -
        2 * (∑ i : Fin 3, z i * partDeriv i F z) := by
  have hF_at : ContDiffAt ℝ (⊤ : ℕ∞) F z := hF.contDiffAt (hU.mem_nhds hz)
  have hF_diff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ F w := by
    obtain ⟨V, hVsub, hVo, hzV⟩ := mem_nhds_iff.mp (hU.mem_nhds hz)
    filter_upwards [hVo.mem_nhds hzV] with w hw
    exact (hF.contDiffAt (hU.mem_nhds (hVsub hw))).differentiableAt infty_ne_zero
  have hF'_diff : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF_at.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
  have hsymm : ∀ i j : Fin 3, fderiv ℝ (fderiv ℝ F) z (e3 i) (e3 j) =
      fderiv ℝ (fderiv ℝ F) z (e3 j) (e3 i) := fun i j =>
    (hF_at.of_le (by norm_cast : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).isSymmSndFDerivAt
      (by simp) (e3 i) (e3 j)
  have hpd2 : ∀ i j : Fin 3, partDeriv i (partDeriv j F) z =
      fderiv ℝ (fderiv ℝ F) z (e3 i) (e3 j) := by
    intro i j
    have hd : HasFDerivAt (fun w => fderiv ℝ F w (e3 j))
        ((ContinuousLinearMap.apply ℝ ℝ (e3 j)).comp (fderiv ℝ (fderiv ℝ F) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ (e3 j)).hasFDerivAt.comp z hF'_diff.hasFDerivAt
    change fderiv ℝ (fun w => fderiv ℝ F w (e3 j)) z (e3 i) = _
    rw [hd.fderiv]; rfl
  have hom_exp : ∀ (a b : Fin 3) (w : V3), DifferentiableAt ℝ F w →
      rotDeriv a b F w = w a * partDeriv b F w - w b * partDeriv a F w := by
    intro a b w _
    simp [rotDeriv, rotField, partDeriv, e3, map_sub, map_smul, smul_eq_mul]
  have hom2 : ∀ a b : Fin 3, a ≠ b → rotDeriv a b (rotDeriv a b F) z =
      (z a) ^ 2 * partDeriv b (partDeriv b F) z +
      (z b) ^ 2 * partDeriv a (partDeriv a F) z -
      2 * z a * z b * fderiv ℝ (fderiv ℝ F) z (e3 a) (e3 b) -
      z a * partDeriv a F z - z b * partDeriv b F z := by
    intro a b hab
    have hev : rotDeriv a b F =ᶠ[𝓝 z] fun w => w a * partDeriv b F w - w b * partDeriv a F w :=
      hF_diff.mono fun w hw => hom_exp a b w hw
    have hpdb : ∀ j : Fin 3, HasFDerivAt (partDeriv j F)
        ((ContinuousLinearMap.apply ℝ ℝ (e3 j)).comp (fderiv ℝ (fderiv ℝ F) z)) z := fun j =>
      (ContinuousLinearMap.apply ℝ ℝ (e3 j)).hasFDerivAt.comp z hF'_diff.hasFDerivAt
    have hca : ∀ j : Fin 3, HasFDerivAt (fun w : V3 => w j)
        (EuclideanSpace.proj j : V3 →L[ℝ] ℝ) z := fun j =>
      (EuclideanSpace.proj j : V3 →L[ℝ] ℝ).hasFDerivAt
    have h1 := (hca a).mul (hpdb b)
    have h2 := (hca b).mul (hpdb a)
    have hsub : HasFDerivAt (rotDeriv a b F) _ z := (h1.sub h2).congr_of_eventuallyEq hev
    simp only [rotDeriv]
    rw [hsub.fderiv]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, EuclideanSpace.coe_proj,
      rotField, map_sub, map_smul, smul_eq_mul, PiLp.single_apply]
    have hse : ∀ j : Fin 3, EuclideanSpace.single j (1 : ℝ) = e3 j := fun _ => rfl
    simp only [hse, ↓reduceIte, mul_one]
    have hba : b ≠ a := Ne.symm hab
    simp only [hab, hba, ↓reduceIte, mul_zero, hpd2, hsymm b a]; ring
  rw [sphereLaplacian, hom2 1 2 (by omega), hom2 2 0 (by omega), hom2 0 1 (by omega), norm_sq_v3]
  simp only [Fin.sum_univ_three, hpd2]
  rw [hsymm 1 0, hsymm 2 0, hsymm 2 1]
  ring

private noncomputable def radLift (f : unitSphere → ℝ) (z : V3) : ℝ :=
  if hz : z = 0 then 0
  else f ⟨‖z‖⁻¹ • z, by
    rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

private lemma radLift_sphere (f : unitSphere → ℝ) (y : unitSphere) :
    radLift f y.1 = f y := by
  have hne : y.1 ≠ 0 := by intro h; have := unitSphere_norm y; simp [h] at this
  simp [radLift, hne, unitSphere_norm y]

private lemma radLift_smul (f : unitSphere → ℝ) {r : ℝ} (hr : 0 < r) (z : V3) :
    radLift f (r • z) = radLift f z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hrz : r • z ≠ 0 := smul_ne_zero hr.ne' hz
    simp only [radLift, hrz, hz, ↓reduceDIte]
    congr 1; apply Subtype.ext
    change ‖r • z‖⁻¹ • (r • z) = ‖z‖⁻¹ • z
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_inv, smul_smul]
    congr 1; field_simp

private lemma radLift_eq_comp {F : V3 → ℝ} {f : unitSphere → ℝ}
    (hFf : ∀ y : unitSphere, F y.1 = f y) {z : V3} (hz : z ≠ 0) :
    radLift f z = F (‖z‖⁻¹ • z) := by
  simp only [radLift, hz, ↓reduceDIte, ← hFf]

private lemma contDiffOn_norm_nonzero :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : V3 => ‖z‖) {z : V3 | z ≠ 0} := by
  intro z hz
  have heq : (fun w : V3 => ‖w‖) = fun w : V3 => Real.sqrt (‖w‖ ^ 2) :=
    funext fun w => (Real.sqrt_sq (norm_nonneg w)).symm
  rw [heq]
  exact (norm_sq_contDiff.contDiffAt.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).contDiffWithinAt

private lemma contDiffOn_radLift {F : V3 → ℝ} {f : unitSphere → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFf : ∀ y : unitSphere, F y.1 = f y) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radLift f) {z : V3 | z ≠ 0} := by
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : V3 => F (‖z‖⁻¹ • z)) {z : V3 | z ≠ 0} :=
    hF.comp_contDiffOn ((contDiffOn_norm_nonzero.inv (fun z hz => norm_ne_zero_iff.mpr hz)).smul
      contDiffOn_id)
  exact hcomp.congr fun z hz => radLift_eq_comp hFf hz

private lemma euler_zero_homog {G : V3 → ℝ} (hG : ContDiffOn ℝ (⊤ : ℕ∞) G {z : V3 | z ≠ 0})
    (hhom : ∀ (r : ℝ), 0 < r → ∀ z : V3, G (r • z) = G z) {z : V3} (hz : z ≠ 0) :
    fderiv ℝ G z z = 0 ∧ ∑ i : Fin 3, z i * partDeriv i G z = 0 := by
  have hopen : IsOpen {w : V3 | w ≠ 0} := isOpen_ne
  have hdiff : DifferentiableAt ℝ G z :=
    (hG.contDiffAt (hopen.mem_nhds hz)).differentiableAt infty_ne_zero
  have hline : HasDerivAt (fun r : ℝ => r • z) z 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const z
  have hdiff1 : HasFDerivAt G (fderiv ℝ G z) ((1 : ℝ) • z) := by
    rw [one_smul]; exact hdiff.hasFDerivAt
  have hcomp : HasDerivAt (fun r : ℝ => G (r • z)) (fderiv ℝ G z z) 1 :=
    hdiff1.comp_hasDerivAt 1 hline
  have hev : (fun r : ℝ => G (r • z)) =ᶠ[𝓝 (1 : ℝ)] fun _ => G z := by
    filter_upwards [lt_mem_nhds zero_lt_one] with r hr using hhom r hr z
  have h0 : fderiv ℝ G z z = 0 := by
    rw [← hcomp.deriv, hev.deriv_eq, deriv_const]
  refine ⟨h0, ?_⟩
  have hsum : z = ∑ i : Fin 3, z i • e3 i := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_three, e3]
  conv_lhs => rw [show (∑ i : Fin 3, z i * partDeriv i G z) = fderiv ℝ G z (∑ i : Fin 3, z i • e3 i)
    by simp [partDeriv, map_sum, map_smul, smul_eq_mul], ← hsum, h0]

private lemma sphereLaplacian_zero_homog {G : V3 → ℝ}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G {z : V3 | z ≠ 0})
    (hhom : ∀ (r : ℝ), 0 < r → ∀ z : V3, G (r • z) = G z) {z : V3} (hz : z ≠ 0) :
    sphereLaplacian G z = ‖z‖ ^ 2 * ∑ i : Fin 3, partDeriv i (partDeriv i G) z := by
  have hopen : IsOpen {w : V3 | w ≠ 0} := isOpen_ne
  rw [sphereLaplacian_euclidean hopen hG hz]
  have heul : ∀ w : V3, w ≠ 0 → ∑ j : Fin 3, w j * partDeriv j G w = 0 :=
    fun w hw => (euler_zero_homog hG hhom hw).2
  have hpd_diff : ∀ j : Fin 3, DifferentiableAt ℝ (partDeriv j G) z := fun j => by
    have h1 := ((hG.contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := 1)
      (by norm_cast)).differentiableAt one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ (e3 j)).differentiableAt.comp z h1)
  have hdiff_i : ∀ i : Fin 3,
      partDeriv i G z + ∑ j : Fin 3, z j * partDeriv i (partDeriv j G) z = 0 := by
    intro i
    have hev : (fun w : V3 => ∑ j : Fin 3, w j * partDeriv j G w) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hz] with w hw using heul w hw
    have hfd : HasFDerivAt (fun w : V3 => ∑ j : Fin 3, w j * partDeriv j G w) _ z :=
      HasFDerivAt.fun_sum fun j _ =>
        ((EuclideanSpace.proj j : V3 →L[ℝ] ℝ).hasFDerivAt).mul (hpd_diff j).hasFDerivAt
    have h0 : fderiv ℝ (fun w : V3 => ∑ j : Fin 3, w j * partDeriv j G w) z (e3 i) = 0 := by
      rw [hev.fderiv_eq]; simp
    rw [hfd.fderiv] at h0
    simp only [sum_apply, add_apply, smul_apply, EuclideanSpace.coe_proj,
      smul_eq_mul] at h0
    have h0' : (∑ j : Fin 3, (z j * partDeriv i (partDeriv j G) z +
        partDeriv j G z * if i = j then 1 else 0)) = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hei : (e3 i) j = if i = j then (1 : ℝ) else 0 := by
        simp [e3, PiLp.single_apply, eq_comm]
      rw [hei]; rfl
    rw [Finset.sum_add_distrib] at h0'
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0'
    linarith
  have hsum2 : ∑ i : Fin 3, ∑ j : Fin 3, z i * z j * partDeriv i (partDeriv j G) z = 0 := by
    calc ∑ i : Fin 3, ∑ j : Fin 3, z i * z j * partDeriv i (partDeriv j G) z
        = ∑ i : Fin 3, z i * (∑ j : Fin 3, z j * partDeriv i (partDeriv j G) z) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : Fin 3, z i * (-partDeriv i G z) :=
            Finset.sum_congr rfl fun i _ => by rw [show ∑ j, _ = -partDeriv i G z by linarith [hdiff_i i]]
      _ = -(∑ i : Fin 3, z i * partDeriv i G z) := by simp [mul_neg, Finset.sum_neg_distrib]
      _ = 0 := by rw [heul z hz, neg_zero]
  rw [hsum2, heul z hz]; ring

private lemma second_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} {t₀ : ℝ}
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g t₀) (hmax : IsLocalMax g t₀) :
    deriv (deriv g) t₀ ≤ 0 := by
  have hd0 : deriv g t₀ = 0 := hmax.deriv_eq_zero
  by_contra hpos
  have hgt : 0 < deriv (deriv g) t₀ := not_le.mp hpos
  have hdg : HasDerivAt (deriv g) (deriv (deriv g) t₀) t₀ := by
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => fderiv ℝ g t 1) t₀ :=
      (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
    exact (hcd.differentiableAt infty_ne_zero).hasDerivAt
  have hslope : Tendsto (fun t => (t - t₀)⁻¹ * (deriv g t - deriv g t₀)) (𝓝[>] t₀)
      (𝓝 (deriv (deriv g) t₀)) := by
    have hs : Tendsto (slope (deriv g) t₀) (𝓝[>] t₀) (𝓝 (deriv (deriv g) t₀)) :=
      (hasDerivAt_iff_tendsto_slope.mp hdg).mono_left
        (nhdsWithin_mono t₀ fun t (ht : t₀ < t) => ne_of_gt ht)
    exact hs.congr fun t => by simp [slope_def_field, div_eq_inv_mul]
  have hev_pos : ∀ᶠ t in 𝓝[>] t₀, 0 < deriv g t := by
    filter_upwards [(tendsto_order.mp hslope).1 0 hgt, self_mem_nhdsWithin] with t ht hgt'
    have hinv : 0 < (t - t₀)⁻¹ := inv_pos.mpr (sub_pos.mpr hgt')
    rw [hd0, sub_zero] at ht
    exact pos_of_mul_pos_right ht hinv.le
  have hev_diff : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℝ g t := by
    have hg1 : ContDiffAt ℝ (1 : ℕ∞) g t₀ := hg.of_le (WithTop.coe_le_coe.mpr le_top)
    exact (hg1.eventually (by simp)).mono fun t ht => ht.differentiableAt one_ne_zero
  have hmax' : ∀ᶠ t in 𝓝 t₀, g t ≤ g t₀ := hmax
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  rw [Metric.eventually_nhds_iff] at hev_diff hmax'
  obtain ⟨δ₁, hδ₁, h₁⟩ := hev_pos
  obtain ⟨δ₂, hδ₂, h₂⟩ := hev_diff
  obtain ⟨δ₃, hδ₃, h₃⟩ := hmax'
  let s : ℝ := t₀ + min δ₁ (min δ₂ δ₃) / 2
  have hts : t₀ < s := by dsimp [s]; linarith [lt_min hδ₁ (lt_min hδ₂ hδ₃)]
  have hs_le : ∀ t ∈ Set.Icc t₀ s, dist t t₀ < min δ₁ (min δ₂ δ₃) := by
    intro t ht
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have : s - t₀ = min δ₁ (min δ₂ δ₃) / 2 := by dsimp [s]; ring
    linarith [ht.2, lt_min hδ₁ (lt_min hδ₂ hδ₃)]
  have hcd : ∀ t ∈ Set.Icc t₀ s, DifferentiableAt ℝ g t := fun t ht =>
    h₂ ((hs_le t ht).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g hts
    (fun t ht => (hcd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hcd t ⟨ht.1.le, ht.2.le⟩).differentiableWithinAt)
  have hcpos : 0 < deriv g c :=
    h₁ ((hs_le c ⟨hc.1.le, hc.2.le⟩).trans_le (min_le_left _ _)) hc.1
  rw [hmv, div_pos_iff_of_pos_right (sub_pos.mpr hts)] at hcpos
  have hsmax : g s ≤ g t₀ :=
    h₃ ((hs_le s ⟨hts.le, le_rfl⟩).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  linarith

private lemma partDeriv2_nonpos_of_isLocalMax {H : V3 → ℝ} {w : V3}
    (hH : ContDiffAt ℝ (⊤ : ℕ∞) H w) (hloc : IsLocalMax H w) (i : Fin 3) :
    partDeriv i (partDeriv i H) w ≤ 0 := by
  let line : ℝ → V3 := fun t => w + t • e3 i
  have hw0 : line 0 = w := by simp [line]
  have hline_cd : ContDiff ℝ (⊤ : ℕ∞) line :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hline_at0 : ContinuousAt line 0 := hline_cd.continuous.continuousAt
  have hline_d : ∀ t : ℝ, HasDerivAt line (e3 i) t := fun t =>
    (((hasDerivAt_id' t).smul_const (e3 i)).const_add w).congr_deriv (one_smul ℝ _)
  let g : ℝ → ℝ := fun t => H (line t)
  have hg_cd : ContDiffAt ℝ (⊤ : ℕ∞) g 0 := by
    have hH0 : ContDiffAt ℝ (⊤ : ℕ∞) H (line 0) := by rw [hw0]; exact hH
    exact hH0.comp 0 hline_cd.contDiffAt
  have hg_max : IsLocalMax g 0 := by
    have hloc0 : {u : V3 | H u ≤ H w} ∈ 𝓝 (line 0) := by rw [hw0]; exact hloc
    exact Filter.mem_of_superset (hline_at0.preimage_mem_nhds hloc0)
      fun t (ht : H (line t) ≤ H w) => by change H (line t) ≤ H (line 0); rwa [hw0]
  have hdg : deriv g =ᶠ[𝓝 0] fun t => partDeriv i H (line t) := by
    have hH1 : ContDiffAt ℝ (1 : ℕ∞) H w := hH.of_le (WithTop.coe_le_coe.mpr le_top)
    have hev0 : {u : V3 | DifferentiableAt ℝ H u} ∈ 𝓝 (line 0) := by
      rw [hw0]; exact (hH1.eventually (by simp)).mono fun u hu => hu.differentiableAt one_ne_zero
    filter_upwards [hline_at0.preimage_mem_nhds hev0] with t (ht : DifferentiableAt ℝ H (line t))
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hline_d t)).deriv
  have hpd_cd : ContDiffAt ℝ (⊤ : ℕ∞) (partDeriv i H) w :=
    (hH.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
  have hpd0 : HasFDerivAt (partDeriv i H) (fderiv ℝ (partDeriv i H) w) (line 0) := by
    rw [hw0]; exact (hpd_cd.differentiableAt infty_ne_zero).hasFDerivAt
  have hd2 : deriv (deriv g) 0 = partDeriv i (partDeriv i H) w := by
    rw [hdg.deriv_eq]; exact (hpd0.comp_hasDerivAt 0 (hline_d 0)).deriv
  rw [← hd2]; exact second_deriv_nonpos_of_isLocalMax hg_cd hg_max

private lemma hopf_barrier_contradiction {G : V3 → ℝ} {B : V3 → V3} {z0 zStar : V3} {R M : ℝ}
    (hR_pos : 0 < R) (hzStar_R : ‖zStar - z0‖ = R)
    (hG_smooth : ContDiffOn ℝ (⊤ : ℕ∞) G {z : V3 | z ≠ 0})
    (hB_cont : ContinuousOn B {z : V3 | z ≠ 0})
    (hG_le : ∀ z : V3, z ≠ 0 → G z ≤ M)
    (hG_pde : ∀ z : V3, z ≠ 0 →
      (∑ i : Fin 3, partDeriv i (partDeriv i G) z) + fderiv ℝ G z (B z) = 0)
    (hzStar_M : G zStar = M)
    (hstrict_lt : ∀ w ∈ Metric.closedBall z0 R, w ≠ zStar → G w < M)
    (hAnn_nz : ∀ w ∈ {w : V3 | R / 2 ≤ ‖w - z0‖ ∧ ‖w - z0‖ ≤ R}, w ≠ 0) :
    False := by
  let Ann : Set V3 := {w : V3 | R / 2 ≤ ‖w - z0‖ ∧ ‖w - z0‖ ≤ R}
  have hAnn_comp : IsCompact Ann :=
    (isCompact_closedBall z0 R).of_isClosed_subset
      ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
      fun _ hw => by simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2
  obtain ⟨Mb, hMb⟩ := hAnn_comp.exists_bound_of_continuousOn
    (hB_cont.mono fun w hw => hAnn_nz w hw)
  let Kb : ℝ := max Mb 1
  let α : ℝ := (8 + 2 * Kb * R) / R ^ 2
  have hα_pos : 0 < α := by dsimp [α, Kb]; positivity
  let bar : V3 → ℝ := fun w => Real.exp (-α * ‖w - z0‖ ^ 2) - Real.exp (-α * R ^ 2)
  have hbar_smooth : ContDiff ℝ (⊤ : ℕ∞) bar :=
    ((contDiff_const.mul (norm_sq_contDiff.comp (contDiff_id.sub contDiff_const))).exp).sub
      contDiff_const
  have hbar_le1 : ∀ w : V3, bar w ≤ 1 := fun w => by
    have h1 : Real.exp (-α * ‖w - z0‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖w - z0‖])
    dsimp [bar]; linarith [Real.exp_pos (-α * R ^ 2)]
  have hbar_pde : ∀ w ∈ Ann,
      0 < (∑ i : Fin 3, partDeriv i (partDeriv i bar) w) + fderiv ℝ bar w (B w) := by
    intro w hw
    have hfd : ∀ u : V3, HasFDerivAt bar
        ((-2 * α * Real.exp (-α * ‖u - z0‖ ^ 2)) • innerSL ℝ (u - z0)) u := fun u => by
      have hns : HasFDerivAt (fun x : V3 => -α * ‖x - z0‖ ^ 2)
          ((-2 * α) • innerSL ℝ (u - z0)) u :=
        (((hasFDerivAt_norm_sq (u - z0)).comp u
          ((hasFDerivAt_id u).sub_const z0)).const_mul (-α)).congr_fderiv (by ext v; simp; ring)
      exact (hns.exp.sub_const _).congr_fderiv (by ext v; simp; ring)
    have hpd1 : ∀ i : Fin 3, ∀ u : V3,
        partDeriv i bar u = (-2 * α * Real.exp (-α * ‖u - z0‖ ^ 2)) * (u i - z0 i) := by
      intro i u; simp only [partDeriv]; rw [(hfd u).fderiv]
      have hi : ⟪u - z0, e3 i⟫ = u i - z0 i := by fin_cases i <;> simp [inner_v3, e3]
      simp only [smul_apply, innerSL_apply_apply, hi, smul_eq_mul]
    have hpd2 : ∀ i : Fin 3, partDeriv i (partDeriv i bar) w =
        Real.exp (-α * ‖w - z0‖ ^ 2) * (4 * α ^ 2 * (w i - z0 i) ^ 2 - 2 * α) := by
      intro i
      have hpeq : partDeriv i bar =
          fun u : V3 => (-2 * α * Real.exp (-α * ‖u - z0‖ ^ 2)) * (u i - z0 i) :=
        funext (hpd1 i)
      rw [hpeq]
      have he : HasFDerivAt (fun u : V3 => -2 * α * Real.exp (-α * ‖u - z0‖ ^ 2))
          ((4 * α ^ 2 * Real.exp (-α * ‖w - z0‖ ^ 2)) • innerSL ℝ (w - z0)) w := by
        have hns : HasFDerivAt (fun x : V3 => -α * ‖x - z0‖ ^ 2)
            ((-2 * α) • innerSL ℝ (w - z0)) w :=
          (((hasFDerivAt_norm_sq (w - z0)).comp w
            ((hasFDerivAt_id w).sub_const z0)).const_mul (-α)).congr_fderiv (by ext v; simp; ring)
        exact (hns.exp.const_mul (-2 * α)).congr_fderiv (by ext v; simp; ring)
      have hc : HasFDerivAt (fun u : V3 => u i - z0 i) (EuclideanSpace.proj i : V3 →L[ℝ] ℝ) w :=
        (EuclideanSpace.proj i : V3 →L[ℝ] ℝ).hasFDerivAt.sub_const (z0 i)
      have hmul := he.fun_mul hc
      dsimp only [partDeriv]; rw [hmul.fderiv]
      have hi : ⟪w - z0, e3 i⟫ = w i - z0 i := by fin_cases i <;> simp [inner_v3, e3]
      have hpi : (EuclideanSpace.proj i : V3 →L[ℝ] ℝ) (e3 i) = 1 := by simp [e3]
      simp only [add_apply, smul_apply, innerSL_apply_apply, hi, hpi, smul_eq_mul]; ring
    have hsum2 : ∑ i : Fin 3, partDeriv i (partDeriv i bar) w =
        Real.exp (-α * ‖w - z0‖ ^ 2) * (4 * α ^ 2 * ‖w - z0‖ ^ 2 - 6 * α) := by
      simp only [Fin.sum_univ_three, hpd2]
      have hns := norm_sq_v3 (w - z0); simp only [PiLp.sub_apply] at hns
      linear_combination -Real.exp (-α * ‖w - z0‖ ^ 2) * 4 * α ^ 2 * hns
    have hdr : fderiv ℝ bar w (B w) =
        Real.exp (-α * ‖w - z0‖ ^ 2) * (-2 * α * ⟪w - z0, B w⟫) := by
      rw [(hfd w).fderiv]; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
    rw [hsum2, hdr, ← mul_add]; refine mul_pos (Real.exp_pos _) ?_
    have hcs : |⟪w - z0, B w⟫| ≤ R * Kb :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hw.2 ((hMb w hw).trans (le_max_left _ _)) (norm_nonneg _) hR_pos.le)
    have hge1 : 4 * α ^ 2 * ‖w - z0‖ ^ 2 ≥ α ^ 2 * R ^ 2 := by
      have : (R / 2) ^ 2 ≤ ‖w - z0‖ ^ 2 := pow_le_pow_left₀ (by positivity) hw.1 2
      nlinarith
    have hαR : α * R ^ 2 = 8 + 2 * Kb * R := by dsimp [α]; field_simp
    have hcs' : -⟪w - z0, B w⟫ ≥ -(R * Kb) := by linarith [(abs_le.mp hcs).2]
    nlinarith [hα_pos]
  let InnerS : Set V3 := Metric.sphere z0 (R / 2)
  have hIn_ne : InnerS.Nonempty := ⟨z0 + (R / 2) • e3 0, by
    have he0 : ‖e3 0‖ = 1 := by simp [e3]
    rw [Metric.mem_sphere, dist_self_add_left, norm_smul, he0, mul_one,
      Real.norm_of_nonneg (half_pos hR_pos).le]⟩
  have hIn_sub : InnerS ⊆ Ann := fun w hw => by
    have hw' : ‖w - z0‖ = R / 2 := by simpa [InnerS, dist_eq_norm] using hw
    exact ⟨hw'.ge, by linarith⟩
  obtain ⟨wi, hwi_mem, hwi_min⟩ := (isCompact_sphere z0 (R / 2)).exists_isMinOn hIn_ne
    (continuousOn_const.sub (hG_smooth.continuousOn.mono fun w hw => hAnn_nz w (hIn_sub hw)))
  have hwi_norm : ‖wi - z0‖ = R / 2 := by simpa [InnerS, dist_eq_norm] using hwi_mem
  have hgap : 0 < M - G wi := sub_pos.mpr (hstrict_lt wi
    (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith)
    fun heq => by rw [heq, hzStar_R] at hwi_norm; linarith)
  let ε : ℝ := (M - G wi) / 2
  have hε_pos : 0 < ε := half_pos hgap
  let Hfun : V3 → ℝ := fun w => G w + ε * bar w
  obtain ⟨wm, hwm_Ann, hwm_max⟩ := hAnn_comp.exists_isMaxOn (hIn_ne.mono hIn_sub)
    ((hG_smooth.continuousOn.mono fun w hw => hAnn_nz w hw).add
      (continuousOn_const.mul hbar_smooth.continuous.continuousOn))
  have hH_le_M : Hfun wm ≤ M := by
    by_cases h1 : ‖wm - z0‖ = R / 2
    · have hgap_w : M - G wi ≤ M - G wm := hwi_min (by simpa [InnerS, dist_eq_norm] using h1)
      dsimp [Hfun, ε]; nlinarith [hbar_le1 wm]
    · by_cases h2 : ‖wm - z0‖ = R
      · have hb0 : bar wm = 0 := by simp [bar, h2]
        dsimp [Hfun]; rw [hb0, mul_zero, add_zero]; exact hG_le wm (hAnn_nz wm hwm_Ann)
      · have hint : R / 2 < ‖wm - z0‖ ∧ ‖wm - z0‖ < R :=
          ⟨lt_of_le_of_ne hwm_Ann.1 (Ne.symm h1), lt_of_le_of_ne hwm_Ann.2 h2⟩
        have hopen_int : IsOpen {w : V3 | R / 2 < ‖w - z0‖ ∧ ‖w - z0‖ < R} :=
          (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
            (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
        have hloc : IsLocalMax Hfun wm :=
          Filter.mem_of_superset (hopen_int.mem_nhds hint) fun w hw => hwm_max ⟨hw.1.le, hw.2.le⟩
        have hG_at : ContDiffAt ℝ (⊤ : ℕ∞) G wm :=
          hG_smooth.contDiffAt (isOpen_ne.mem_nhds (hAnn_nz wm hwm_Ann))
        have hH_at : ContDiffAt ℝ (⊤ : ℕ∞) Hfun wm :=
          hG_at.add (contDiffAt_const.mul hbar_smooth.contDiffAt)
        have hsum_le : (∑ i : Fin 3, partDeriv i (partDeriv i Hfun) wm) +
            fderiv ℝ Hfun wm (B wm) ≤ 0 := by
          rw [hloc.fderiv_eq_zero, zero_apply, add_zero]
          exact Finset.sum_nonpos fun i _ => partDeriv2_nonpos_of_isLocalMax hH_at hloc i
        have hG_ev : ∀ᶠ u in 𝓝 wm, DifferentiableAt ℝ G u := by
          have hG1 : ContDiffAt ℝ (1 : ℕ∞) G wm := hG_at.of_le (WithTop.coe_le_coe.mpr le_top)
          exact (hG1.eventually (by simp)).mono fun _ hu => hu.differentiableAt one_ne_zero
        have hpd_split : ∀ i : Fin 3, partDeriv i (partDeriv i Hfun) wm =
            partDeriv i (partDeriv i G) wm + ε * partDeriv i (partDeriv i bar) wm := by
          intro i
          have hev1 : partDeriv i Hfun =ᶠ[𝓝 wm] fun u => partDeriv i G u + ε * partDeriv i bar u :=
            hG_ev.mono fun u hu => by
              have hd := hu.hasFDerivAt.fun_add
                ((hbar_smooth.differentiable infty_ne_zero u).hasFDerivAt.const_mul ε)
              change fderiv ℝ (fun x => G x + ε * bar x) u (e3 i) = _
              rw [hd.fderiv]; simp only [partDeriv, add_apply, smul_apply, smul_eq_mul]
          have hdG1 : DifferentiableAt ℝ (partDeriv i G) wm :=
            ((hG_at.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
              contDiffAt_const).differentiableAt infty_ne_zero
          have hdb1 : DifferentiableAt ℝ (partDeriv i bar) wm :=
            ((hbar_smooth.contDiffAt.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
              contDiffAt_const).differentiableAt infty_ne_zero
          have hd12 := hdG1.hasFDerivAt.fun_add (hdb1.hasFDerivAt.const_mul ε)
          simp only [partDeriv]; rw [hev1.fderiv_eq, hd12.fderiv]
          simp only [add_apply, smul_apply, smul_eq_mul]
        have hfd_split : fderiv ℝ Hfun wm (B wm) =
            fderiv ℝ G wm (B wm) + ε * fderiv ℝ bar wm (B wm) := by
          have hd := (hG_at.differentiableAt infty_ne_zero).hasFDerivAt.fun_add
            ((hbar_smooth.differentiable infty_ne_zero wm).hasFDerivAt.const_mul ε)
          rw [hd.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]
        have hs3 : ∑ i : Fin 3, partDeriv i (partDeriv i Hfun) wm =
            (∑ i : Fin 3, partDeriv i (partDeriv i G) wm) +
            ε * ∑ i : Fin 3, partDeriv i (partDeriv i bar) wm := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => hpd_split i
        have htot : (∑ i : Fin 3, partDeriv i (partDeriv i Hfun) wm) + fderiv ℝ Hfun wm (B wm) =
            ε * ((∑ i : Fin 3, partDeriv i (partDeriv i bar) wm) + fderiv ℝ bar wm (B wm)) := by
          rw [hs3, hfd_split]; linear_combination hG_pde wm (hAnn_nz wm hwm_Ann)
        linarith [mul_pos hε_pos (hbar_pde wm hwm_Ann)]
  let ν : V3 := R⁻¹ • (zStar - z0)
  have hzStar_nz : zStar ≠ 0 := hAnn_nz zStar ⟨by rw [hzStar_R]; linarith, by rw [hzStar_R]⟩
  have hG_max_zStar : IsLocalMax G zStar :=
    Filter.mem_of_superset (isOpen_ne.mem_nhds hzStar_nz) fun w hw => by
      rw [hzStar_M]; exact hG_le w hw
  have hfdG_star : fderiv ℝ G zStar = 0 := hG_max_zStar.fderiv_eq_zero
  let ψ : ℝ → ℝ := fun s => Hfun (zStar - s • ν)
  have hψ0 : ψ 0 = M := by simp [ψ, Hfun, hzStar_M, bar, hzStar_R]
  have hψ_le : ∀ s ∈ Set.Ioo (0 : ℝ) (R / 2), ψ s ≤ M := by
    intro s hs
    have hdiff : (zStar - s • ν) - z0 = ((R - s) * R⁻¹) • (zStar - z0) := by
      have : R ≠ 0 := hR_pos.ne'
      ext i; simp only [ν, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring
    have hn : ‖(zStar - s • ν) - z0‖ = R - s := by
      rw [hdiff, norm_smul, hzStar_R,
        Real.norm_of_nonneg (mul_nonneg (by linarith [hs.2]) (inv_nonneg.mpr hR_pos.le))]
      have : R ≠ 0 := hR_pos.ne'; field_simp
    exact (hwm_max ⟨by rw [hn]; linarith [hs.2], by rw [hn]; linarith [hs.1]⟩).trans hH_le_M
  have hline0 : zStar - (0 : ℝ) • ν = zStar := by simp
  have hl : HasDerivAt (fun s : ℝ => zStar - s • ν) (-ν) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).smul_const ν).const_sub zStar).congr_deriv (by simp)
  have hdG : HasDerivAt (fun s : ℝ => G (zStar - s • ν)) 0 0 := by
    have h1 : HasFDerivAt G (fderiv ℝ G zStar) (zStar - (0 : ℝ) • ν) := by
      rw [hline0]
      exact ((hG_smooth.contDiffAt (isOpen_ne.mem_nhds hzStar_nz)).differentiableAt
        infty_ne_zero).hasFDerivAt
    exact (h1.comp_hasDerivAt 0 hl).congr_deriv (by rw [hfdG_star, zero_apply])
  have hdbar : HasDerivAt (fun s : ℝ => bar (zStar - s • ν))
      (2 * α * R * Real.exp (-α * R ^ 2)) 0 := by
    have hns : HasFDerivAt (fun x : V3 => -α * ‖x - z0‖ ^ 2)
        ((-2 * α) • innerSL ℝ (zStar - z0)) zStar :=
      (((hasFDerivAt_norm_sq (zStar - z0)).comp zStar
        ((hasFDerivAt_id zStar).sub_const z0)).const_mul (-α)).congr_fderiv (by ext v; simp; ring)
    have hb1 : HasFDerivAt bar
        ((-2 * α * Real.exp (-α * ‖zStar - z0‖ ^ 2)) • innerSL ℝ (zStar - z0))
        (zStar - (0 : ℝ) • ν) := by
      rw [hline0]; exact (hns.exp.sub_const _).congr_fderiv (by ext v; simp; ring)
    refine (hb1.comp_hasDerivAt 0 hl).congr_deriv ?_
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, inner_neg_right, ν,
      inner_smul_right, real_inner_self_eq_norm_sq, hzStar_R]
    have : R ≠ 0 := hR_pos.ne'; field_simp
  have hψ_d : HasDerivAt ψ (2 * ε * α * R * Real.exp (-α * R ^ 2)) 0 :=
    (hdG.fun_add (hdbar.const_mul ε)).congr_deriv (by ring)
  have hpos_d : 0 < 2 * ε * α * R * Real.exp (-α * R ^ 2) := by positivity
  have hsl : Tendsto (slope ψ 0) (𝓝[>] (0 : ℝ)) (𝓝 (2 * ε * α * R * Real.exp (-α * R ^ 2))) :=
    (hasDerivAt_iff_tendsto_slope.mp hψ_d).mono_left
      (nhdsWithin_mono 0 fun s (hs : 0 < s) => ne_of_gt hs)
  have hev_le : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope ψ 0 s ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hR_pos)] with s hs
    rw [slope_def_field, hψ0]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hψ_le s hs)) (by linarith [hs.1])
  linarith [le_of_tendsto hsl hev_le]

private lemma hopf_const_on_sphere {X : V3 → V3} (hXc : Continuous X) (hXt : IsTangentField X)
    {F : V3 → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hker : ∀ y : unitSphere, driftLaplacian X F y.1 = 0) :
    ∃ c : ℝ, ∀ y : unitSphere, F y.1 = c := by
  let f : unitSphere → ℝ := fun y => F y.1
  have hfc : Continuous f := hF.continuous.comp continuous_subtype_val
  have hne_s2 : (Set.univ : Set unitSphere).Nonempty :=
    ⟨⟨e3 0, by simp [mem_unitSphere_iff, e3]⟩, Set.mem_univ _⟩
  obtain ⟨ym, _, hym⟩ := isCompact_univ.exists_isMaxOn hne_s2 hfc.continuousOn
  let M : ℝ := f ym
  refine ⟨M, fun y => ?_⟩
  let S : Set unitSphere := {w : unitSphere | f w = M}
  suffices hS : S = Set.univ by have hy : y ∈ S := hS ▸ Set.mem_univ y; exact hy
  by_contra hne_univ
  have hS_closed : IsClosed S := isClosed_eq hfc continuous_const
  have hS_ne : S.Nonempty := ⟨ym, rfl⟩
  have hnot_open : ¬ IsOpen S := fun hSo => by
    have hsp : IsPreconnected unitSphere :=
      isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; simp) (0 : V3) 1
    have : PreconnectedSpace unitSphere := Subtype.preconnectedSpace hsp
    obtain ⟨w, hw⟩ := Set.nonempty_compl.mpr hne_univ
    obtain ⟨u, hu⟩ := hS_ne
    obtain ⟨_, _, h1, h2⟩ := isPreconnected_univ S Sᶜ hSo hS_closed.isOpen_compl (by simp)
      ⟨u, Set.mem_univ u, hu⟩ ⟨w, Set.mem_univ w, hw⟩
    exact h2 h1
  obtain ⟨p, hpS, hp_not⟩ : ∃ p ∈ S, ¬ ∀ w : unitSphere, dist w p < 1 / 4 → w ∈ S := by
    by_contra hall; push Not at hall
    exact hnot_open (Metric.isOpen_iff.mpr fun p hp => ⟨1 / 4, by norm_num, fun w hw => hall p hp w hw⟩)
  push Not at hp_not
  obtain ⟨w1, hw1_dist, hw1_notS⟩ := hp_not
  let z1 : V3 := w1.1
  have hz1_norm : ‖z1‖ = 1 := unitSphere_norm w1
  let G : V3 → ℝ := radLift f
  have hG_smooth : ContDiffOn ℝ (⊤ : ℕ∞) G {z : V3 | z ≠ 0} :=
    contDiffOn_radLift hF (fun _ => rfl)
  have hG_hom : ∀ r : ℝ, 0 < r → ∀ z : V3, G (r • z) = G z := fun _ hr z => radLift_smul f hr z
  have hG_le : ∀ z : V3, z ≠ 0 → G z ≤ M := fun z hz => by
    simp only [G, radLift, hz, ↓reduceDIte]; exact hym (Set.mem_univ _)
  let B : V3 → V3 := fun z => ‖z‖⁻¹ • X (‖z‖⁻¹ • z)
  have hB_cont : ContinuousOn B {z : V3 | z ≠ 0} :=
    (continuousOn_id.norm.inv₀ fun _ hz => norm_ne_zero_iff.mpr hz).smul
      (hXc.comp_continuousOn
        ((continuousOn_id.norm.inv₀ fun _ hz => norm_ne_zero_iff.mpr hz).smul continuousOn_id))
  have hG_pde : ∀ z : V3, z ≠ 0 →
      (∑ i : Fin 3, partDeriv i (partDeriv i G) z) + fderiv ℝ G z (B z) = 0 := by
    intro z hz
    let r : ℝ := ‖z‖
    have hr : 0 < r := norm_pos_iff.mpr hz
    let y : unitSphere := ⟨r⁻¹ • z, by
      rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hr, inv_mul_cancel₀ hr.ne']⟩
    have hy_nz : y.1 ≠ 0 := by intro h; have := unitSphere_norm y; simp [h] at this
    have hker_G : fderiv ℝ G y.1 (X y.1) + sphereLaplacian G y.1 = 0 := by
      have heq_sp : ∀ q : unitSphere, G q.1 = F q.1 := fun q => radLift_sphere f q
      have hG_cd_at : ContDiffAt ℝ (⊤ : ℕ∞) G y.1 := hG_smooth.contDiffAt (isOpen_ne.mem_nhds hy_nz)
      have hd_eq : fderiv ℝ G y.1 (X y.1) = fderiv ℝ F y.1 (X y.1) :=
        fderiv_eq_of_eqOn_sphere (hG_cd_at.differentiableAt infty_ne_zero)
          (hF.differentiable infty_ne_zero y.1) heq_sp (hXt y)
      have hom_eq : ∀ k : Fin 3, ∀ q : unitSphere, om k G q.1 = om k F q.1 := fun k q =>
        fderiv_eq_of_eqOn_sphere
          ((hG_smooth.contDiffAt (isOpen_ne.mem_nhds (by
            intro h; have := unitSphere_norm q; simp [h] at this))).differentiableAt infty_ne_zero)
          (hF.differentiable infty_ne_zero q.1) heq_sp (omField_tangent k q)
      have hom_diff_y : ∀ k : Fin 3, DifferentiableAt ℝ (om k G) y.1 := fun k =>
        (((hG_cd_at.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
          (omField_contDiff k).contDiffAt).differentiableAt infty_ne_zero)
      have hlap_eq : sphereLaplacian G y.1 = sphereLaplacian F y.1 := by
        simp only [sphereLaplacian_eq_sum_om]
        exact Finset.sum_congr rfl fun k _ =>
          fderiv_eq_of_eqOn_sphere (hom_diff_y k)
            ((om_contDiff k hF).differentiable infty_ne_zero y.1) (hom_eq k) (omField_tangent k y)
      rw [hd_eq, hlap_eq]; exact hker y
    have hlin_z : HasFDerivAt (fun u : V3 => r⁻¹ • u) (r⁻¹ • ContinuousLinearMap.id ℝ V3) z :=
      (hasFDerivAt_id z).const_smul r⁻¹
    have hscale_fd : fderiv ℝ G z (X y.1) = r⁻¹ * fderiv ℝ G y.1 (X y.1) := by
      have hgd := ((hG_smooth.contDiffAt (isOpen_ne.mem_nhds hy_nz)).differentiableAt
        infty_ne_zero).hasFDerivAt
      have hc := (hgd.comp z hlin_z).congr_of_eventuallyEq
        (Eventually.of_forall fun u => (hG_hom r⁻¹ (inv_pos.mpr hr) u).symm)
      rw [hc.fderiv]; simp
    have hscale_om : ∀ k : Fin 3, ∀ w : V3, w ≠ 0 → om k G (r⁻¹ • w) = om k G w := by
      intro k w hw
      have hw' : r⁻¹ • w ≠ 0 := smul_ne_zero (inv_pos.mpr hr).ne' hw
      have hlin : HasFDerivAt (fun u : V3 => r⁻¹ • u) (r⁻¹ • ContinuousLinearMap.id ℝ V3) w :=
        (hasFDerivAt_id w).const_smul r⁻¹
      have hgd := ((hG_smooth.contDiffAt (isOpen_ne.mem_nhds hw')).differentiableAt
        infty_ne_zero).hasFDerivAt
      have hc := (hgd.comp w hlin).congr_of_eventuallyEq
        (Eventually.of_forall fun u => (hG_hom r⁻¹ (inv_pos.mpr hr) u).symm)
      simp only [om]; rw [hc.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, ← omField_smul]
    have hscale_lap : sphereLaplacian G z = sphereLaplacian G y.1 := by
      simp only [sphereLaplacian_eq_sum_om]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hev : (fun u => om k G (r⁻¹ • u)) =ᶠ[𝓝 z] om k G := by
        filter_upwards [isOpen_ne.mem_nhds hz] with u hu using hscale_om k u hu
      have hom_d : DifferentiableAt ℝ (om k G) (r⁻¹ • z) :=
        ((((hG_smooth.contDiffAt (isOpen_ne.mem_nhds hy_nz)).fderiv_right
          (m := (⊤ : ℕ∞)) (by simp)).clm_apply
          (omField_contDiff k).contDiffAt).differentiableAt infty_ne_zero)
      have hc := (hom_d.hasFDerivAt.comp z hlin_z).congr_of_eventuallyEq hev.symm
      simp only [om]; rw [hc.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, ← omField_smul]
    have hlap_z := sphereLaplacian_zero_homog hG_smooth hG_hom hz
    rw [hscale_lap] at hlap_z
    have hB_z : fderiv ℝ G z (B z) = r⁻¹ ^ 2 * fderiv ℝ G y.1 (X y.1) := by
      change fderiv ℝ G z (r⁻¹ • X y.1) = _
      rw [map_smul, smul_eq_mul, hscale_fd]; ring
    have hrne : r ≠ 0 := hr.ne'
    have hlap2 : ∑ i : Fin 3, partDeriv i (partDeriv i G) z = r⁻¹ ^ 2 * sphereLaplacian G y.1 := by
      have hlz : sphereLaplacian G y.1 = r ^ 2 * ∑ i : Fin 3, partDeriv i (partDeriv i G) z := hlap_z
      rw [hlz]; field_simp
    rw [hlap2, hB_z]; linear_combination r⁻¹ ^ 2 * hker_G
  have hball_nz : ∀ w ∈ Metric.closedBall z1 (1 / 2), w ≠ 0 := by
    intro w hw h0
    rw [Metric.mem_closedBall, h0, dist_zero_left, hz1_norm] at hw; linarith
  let Kset : Set V3 := {w ∈ Metric.closedBall z1 (1 / 4) | G w = M}
  have hK_ne : Kset.Nonempty := ⟨p.1,
    by rw [Metric.mem_closedBall, dist_comm]; exact hw1_dist.le,
    by change radLift f p.1 = M; rw [radLift_sphere]; exact hpS⟩
  have hK_comp : IsCompact Kset := by
    refine (isCompact_closedBall z1 (1 / 4)).of_isClosed_subset ?_ (fun _ h => h.1)
    rw [isClosed_iff_clusterPt]; intro w hw
    have hwb : w ∈ Metric.closedBall z1 (1 / 4) :=
      Metric.isClosed_closedBall.closure_subset
        (mem_closure_iff_clusterPt.mpr (hw.mono (Filter.principal_mono.mpr fun _ hx => hx.1)))
    refine ⟨hwb, ?_⟩
    obtain ⟨seq, hseq_mem, hseq_lim⟩ :=
      mem_closure_iff_seq_limit.mp (mem_closure_iff_clusterPt.mpr hw)
    have hGw : ContinuousAt G w := (hG_smooth.contDiffAt (isOpen_ne.mem_nhds
      (hball_nz w (Metric.closedBall_subset_closedBall (by norm_num) hwb)))).continuousAt
    exact tendsto_nhds_unique (hGw.tendsto.comp hseq_lim)
      (tendsto_const_nhds.congr fun k => ((hseq_mem k).2).symm)
  obtain ⟨zStar, hzStarK, hzStar_min⟩ :=
    hK_comp.exists_isMinOn hK_ne (continuous_id.dist continuous_const).continuousOn
  have hz1_notK : G z1 < M :=
    lt_of_le_of_ne (hG_le z1 (hball_nz z1 (Metric.mem_closedBall_self (by norm_num))))
      (by change radLift f w1.1 ≠ M; rw [radLift_sphere]; exact hw1_notS)
  let ρ : ℝ := ‖zStar - z1‖
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h =>
    hz1_notK.ne (h ▸ hzStarK.2))
  have hρ_le : ρ ≤ 1 / 4 := by simpa [ρ, dist_eq_norm] using hzStarK.1
  let z0 : V3 := (1 / 2 : ℝ) • (z1 + zStar)
  let R : ℝ := ρ / 2
  have hR_pos : 0 < R := half_pos hρ_pos
  have hzStar_R : ‖zStar - z0‖ = R := by
    have : zStar - z0 = (1 / 2 : ℝ) • (zStar - z1) := by
      ext i; simp only [z0, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, norm_smul, Real.norm_of_nonneg (by norm_num)]; dsimp [R, ρ]; ring
  have hz0_z1 : ‖z0 - z1‖ = R := by
    have : z0 - z1 = (1 / 2 : ℝ) • (zStar - z1) := by
      ext i; simp only [z0, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, norm_smul, Real.norm_of_nonneg (by norm_num)]; dsimp [R, ρ]; ring
  have hcb_nz : ∀ w ∈ Metric.closedBall z0 R, w ≠ 0 := fun w hw => by
    refine hball_nz w ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
    calc ‖w - z1‖ = ‖(w - z0) + (z0 - z1)‖ := by congr 1; abel
      _ ≤ ‖w - z0‖ + ‖z0 - z1‖ := norm_add_le _ _
      _ ≤ R + R := by rw [hz0_z1]; linarith
      _ ≤ 1 / 2 := by dsimp [R]; linarith
  have hstrict_lt : ∀ w ∈ Metric.closedBall z0 R, w ≠ zStar → G w < M := by
    intro w hw hne
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hdiff : (w - z0) - (z0 - z1) = w - zStar := by
      ext i; simp only [z0, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hsum : (w - z0) + (z0 - z1) = w - z1 := by abel
    have h1 := norm_add_sq_real (w - z0) (z0 - z1)
    have h2 := norm_sub_sq_real (w - z0) (z0 - z1)
    rw [hsum] at h1; rw [hdiff] at h2
    have hpos_d : 0 < ‖w - zStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hle_r : ‖w - z0‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
    have hsq : ‖w - z1‖ ^ 2 < ρ ^ 2 := by rw [hz0_z1] at h1 h2; dsimp [R] at h1 h2 hle_r; nlinarith
    have hlt_ρ : ‖w - z1‖ < ρ := lt_of_pow_lt_pow_left₀ 2 hρ_pos.le hsq
    have hneM : G w ≠ M := fun hM => by
      have hwK : w ∈ Kset := ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; linarith, hM⟩
      have hmin : ρ ≤ ‖w - z1‖ := by simpa [ρ, dist_eq_norm] using hzStar_min hwK
      linarith
    exact lt_of_le_of_ne (hG_le w (hcb_nz w (by rwa [Metric.mem_closedBall, dist_eq_norm]))) hneM
  exact hopf_barrier_contradiction hR_pos hzStar_R hG_smooth hB_cont hG_le hG_pde
    hzStarK.2 hstrict_lt fun w hw => hcb_nz w (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hw.2)

private lemma kernel_finite_and_le_one (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    Module.Finite ℝ ↥(opKernel n P Q) ∧ Module.finrank ℝ ↥(opKernel n P Q) ≤ 1 := by
  have hsub : opKernel n P Q ≤ Submodule.span ℝ {(fun _ : unitSphere => (1 : ℝ))} := by
    intro f hf
    rw [mem_opKernel_iff] at hf
    obtain ⟨F, hF, hFf, hF0⟩ := hf
    obtain ⟨c, hc⟩ := hopf_const_on_sphere (poincareField_contDiff n P Q).continuous
      (poincareField_tangent n P Q) hF hF0
    have hfeq : f = c • (fun _ : unitSphere => (1 : ℝ)) := by
      ext y; simp [← hFf y, hc y]
    rw [hfeq]
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  have : Module.Finite ℝ ↥(Submodule.span ℝ {(fun _ : unitSphere => (1 : ℝ))}) :=
    Module.Finite.span_of_finite ℝ (Set.finite_singleton _)
  have : Module.Finite ℝ ↥(opKernel n P Q) := Submodule.finiteDimensional_of_le hsub
  exact ⟨inferInstance, (Submodule.finrank_mono hsub).trans ((finrank_span_le_card _).trans (by simp))⟩

/-! ### Section 3: Spherical-shell Hilbert space, harmonic eigenspaces H_l, and C^infty synthesis -/

private def shell : Set V3 := {z : V3 | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2}

private lemma isOpen_shell : IsOpen shell :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private lemma shell_nonzero {z : V3} (hz : z ∈ shell) : z ≠ 0 :=
  norm_pos_iff.mp (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hz.1)

private noncomputable def shellMu : Measure V3 := volume.restrict shell

private lemma shellMu_pos_fin : 0 < shellMu.real Set.univ ∧ shellMu Set.univ < ⊤ := by
  have hsub : shell ⊆ Metric.ball (0 : V3) 2 := fun z hz => by
    simpa [Metric.mem_ball, dist_zero_right] using hz.2
  have hfin : shellMu Set.univ < ⊤ := by
    simp only [shellMu, Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hsub) Metric.isBounded_ball.measure_lt_top
  have hpt : e3 0 ∈ shell := by simp [shell, e3]; norm_num
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp isOpen_shell (e3 0) hpt
  have hpos : 0 < shellMu Set.univ := by
    simp only [shellMu, Measure.restrict_apply_univ]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume (e3 0) hr) (measure_mono hrsub)
  exact ⟨ENNReal.toReal_pos hpos.ne' hfin.ne, hfin⟩

private instance : IsFiniteMeasure shellMu := ⟨shellMu_pos_fin.2⟩
private instance : IsFiniteMeasure (volume.restrict shell) := ⟨shellMu_pos_fin.2⟩

private lemma measurePreserving_shellMu (R : V3 ≃ₗᵢ[ℝ] V3) :
    MeasurePreserving R shellMu shellMu := by
  have hpre : R ⁻¹' shell = shell := by ext z; simp [shell, R.norm_map]
  refine ⟨R.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply R.continuous.measurable hs, shellMu,
    Measure.restrict_apply (hs.preimage R.continuous.measurable),
    Measure.restrict_apply hs, ← hpre, ← Set.preimage_inter,
    ← Measure.map_apply R.continuous.measurable (hs.inter isOpen_shell.measurableSet),
    R.measurePreserving.map_eq, hpre]

private noncomputable abbrev L2Shell := Lp ℝ 2 shellMu

private lemma memLp_radLift {f : unitSphere → ℝ} (hf : Continuous f) :
    MemLp (radLift f) 2 shellMu := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hcont : ContinuousOn (radLift f) shell := by
    have hsub_c : Continuous (fun z : shell => (⟨‖z.1‖⁻¹ • z.1, by
        rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (shell_nonzero z.2))]⟩ : unitSphere)) :=
      Continuous.subtype_mk
        ((continuous_subtype_val.norm.inv₀ fun z =>
          norm_ne_zero_iff.mpr (shell_nonzero z.2)).smul continuous_subtype_val) _
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    exact (hf.comp hsub_c).congr fun z => by simp [Set.domRestrict, radLift, shell_nonzero z.2]
  have htop : MemLp (radLift f) ⊤ shellMu :=
    memLp_top_of_bound (hcont.aestronglyMeasurable isOpen_shell.measurableSet) (max M 0) (by
      filter_upwards [ae_restrict_mem isOpen_shell.measurableSet] with z hz
      simp only [radLift, shell_nonzero hz, ↓reduceDIte]
      exact (hM _ (Set.mem_univ _)).trans (le_max_left _ _))
  exact htop.mono_exponent le_top

private noncomputable def liftC : C(unitSphere, ℝ) →ₗ[ℝ] L2Shell where
  toFun f := (memLp_radLift f.continuous).toLp (radLift f)
  map_add' f g := by
    refine (MemLp.toLp_congr (memLp_radLift (f + g).continuous)
      ((memLp_radLift f.continuous).add (memLp_radLift g.continuous)) ?_).trans
      (MemLp.toLp_add (memLp_radLift f.continuous) (memLp_radLift g.continuous))
    filter_upwards [ae_restrict_mem isOpen_shell.measurableSet] with z hz
    simp [radLift, shell_nonzero hz]
  map_smul' c f := by
    simp only [RingHom.id_apply]
    refine (MemLp.toLp_congr (memLp_radLift (c • f).continuous)
      ((memLp_radLift f.continuous).const_smul c) ?_).trans
      (MemLp.toLp_const_smul c (memLp_radLift f.continuous))
    filter_upwards [ae_restrict_mem isOpen_shell.measurableSet] with z hz
    simp [radLift, shell_nonzero hz]

private lemma inner_liftC (f g : C(unitSphere, ℝ)) :
    ⟪liftC f, liftC g⟫ = ∫ z, radLift f z * radLift g z ∂shellMu := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_radLift f.continuous).coeFn_toLp,
    (memLp_radLift g.continuous).coeFn_toLp] with z hfz hgz
  simp [liftC, hfz, hgz, mul_comm]

private lemma norm_liftC_le (f : C(unitSphere, ℝ)) :
    ‖liftC f‖ ≤ Real.sqrt (shellMu.real Set.univ) * ‖f‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (liftC f)), ← real_inner_self_eq_norm_sq, inner_liftC]
  have hle : ∫ z, radLift f z * radLift f z ∂shellMu ≤ shellMu.real Set.univ * ‖f‖ ^ 2 := by
    calc ∫ z, radLift f z * radLift f z ∂shellMu
        ≤ ∫ _z, ‖f‖ ^ 2 ∂shellMu := by
          refine integral_mono_ae ((memLp_radLift f.continuous).integrable_mul
            (memLp_radLift f.continuous)) (integrable_const _) ?_
          filter_upwards [ae_restrict_mem isOpen_shell.measurableSet] with z hz
          simp only [radLift, shell_nonzero hz, ↓reduceDIte, ← sq]
          have := f.norm_coe_le_norm ⟨‖z‖⁻¹ • z, by
            rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr (shell_nonzero hz))]⟩
          exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg f)])
      _ = shellMu.real Set.univ * ‖f‖ ^ 2 := by rw [integral_const, smul_eq_mul]
  calc Real.sqrt (∫ z, radLift f z * radLift f z ∂shellMu)
      ≤ Real.sqrt (shellMu.real Set.univ * ‖f‖ ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt (shellMu.real Set.univ) * ‖f‖ := by
        rw [Real.sqrt_mul measureReal_nonneg, Real.sqrt_sq (norm_nonneg f)]

private lemma liftC_injective : Function.Injective liftC := by
  intro f g hfg
  have h0 : liftC (f - g) = 0 := by rw [map_sub, hfg, sub_self]
  ext y
  by_contra hne
  let d : C(unitSphere, ℝ) := f - g
  have hdy : d y ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < (d y) ^ 2 := sq_pos_of_ne_zero hdy
  have hcont : ContinuousOn (fun z : V3 => (radLift d z) ^ 2) shell := by
    have hsub_c : Continuous (fun z : shell => (⟨‖z.1‖⁻¹ • z.1, by
        rw [mem_unitSphere_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (shell_nonzero z.2))]⟩ : unitSphere)) :=
      Continuous.subtype_mk
        ((continuous_subtype_val.norm.inv₀ fun z =>
          norm_ne_zero_iff.mpr (shell_nonzero z.2)).smul continuous_subtype_val) _
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    exact ((d.continuous.comp hsub_c).pow 2).congr fun z => by
      simp [Set.domRestrict, radLift, shell_nonzero z.2]
  have hy_sh : y.1 ∈ shell := by simp [shell, unitSphere_norm y]; norm_num
  have hval : (radLift d y.1) ^ 2 = (d y) ^ 2 := by rw [radLift_sphere]
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp isOpen_shell y.1 hy_sh
  obtain ⟨δ₂, hδ₂, hclose⟩ := Metric.continuousAt_iff.mp
    (hcont.continuousAt (isOpen_shell.mem_nhds hy_sh)) ((d y) ^ 2 / 2) (half_pos hpos)
  let r := min δ₁ δ₂
  have hr : 0 < r := lt_min hδ₁ hδ₂
  have hball : Metric.ball y.1 r ⊆ shell := (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁
  have hint0 : ∫ z, radLift d z * radLift d z ∂shellMu = 0 := by
    rw [← inner_liftC d d]; simp [d, h0]
  have hvol : 0 < volume.real (Metric.ball y.1 r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume y.1 hr).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hint_pos : 0 < ∫ z, radLift d z * radLift d z ∂shellMu := by
    calc 0 < volume.real (Metric.ball y.1 r) * ((d y) ^ 2 / 2) := by positivity
      _ = ∫ _z in Metric.ball y.1 r, (d y) ^ 2 / 2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ z in Metric.ball y.1 r, radLift d z * radLift d z := by
          refine setIntegral_mono_on (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)
            (IntegrableOn.mono_set ((memLp_radLift d.continuous).integrable_mul
              (memLp_radLift d.continuous)) hball)
            Metric.isOpen_ball.measurableSet fun z hz => ?_
          have hc := hclose (lt_of_lt_of_le hz (min_le_right _ _))
          rw [Real.dist_eq, hval, abs_lt] at hc; linarith
      _ ≤ ∫ z in shell, radLift d z * radLift d z :=
          setIntegral_mono_set
            ((memLp_radLift d.continuous).integrable_mul (memLp_radLift d.continuous))
            (ae_of_all _ fun z => mul_self_nonneg _) (Eventually.of_forall hball)
  linarith

private noncomputable def toC (F : V3 → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) : C(unitSphere, ℝ) :=
  ⟨fun y => F y.1, hF.continuous.comp continuous_subtype_val⟩

/-- Skew-symmetry of the Killing rotation derivatives Omega_k on the shell. -/
private lemma om_skew_symmetric (k : Fin 3) {F G : V3 → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ⟪liftC (toC (om k F) (om_contDiff k hF)), liftC (toC G hG)⟫ =
      -⟪liftC (toC F hF), liftC (toC (om k G) (om_contDiff k hG))⟫ := by
  -- 1-parameter rotation R_t in the plane perpendicular to axis k preserves shellMu
  obtain ⟨R, hR0, hRd⟩ : ∃ R : ℝ → V3 ≃ₗᵢ[ℝ] V3,
      (∀ z : V3, R 0 z = z) ∧
      (∀ (z : V3) (t : ℝ), HasDerivAt (fun s => R s z) (omField k (R t z)) t) := by
    have hplane : ∀ (a b : Fin 3), a ≠ b →
        ∃ R : ℝ → V3 ≃ₗᵢ[ℝ] V3,
          (∀ z : V3, R 0 z = z) ∧
          (∀ (z : V3) (t : ℝ), HasDerivAt (fun s => R s z) (rotField a b (R t z)) t) := by
      intro a b hab
      have hba : b ≠ a := Ne.symm hab
      have hcs : ∀ t : ℝ, Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq
      have hn : ∀ (z : V3) (t : ℝ),
          ‖z + ((Real.cos t - 1) * z a - Real.sin t * z b) • e3 a +
            (Real.sin t * z a + (Real.cos t - 1) * z b) • e3 b‖ = ‖z‖ := by
        intro z t
        suffices hsq : ‖z + ((Real.cos t - 1) * z a - Real.sin t * z b) • e3 a +
            (Real.sin t * z a + (Real.cos t - 1) * z b) • e3 b‖ ^ 2 = ‖z‖ ^ 2 by
          nlinarith [norm_nonneg z,
            norm_nonneg (z + ((Real.cos t - 1) * z a - Real.sin t * z b) • e3 a +
              (Real.sin t * z a + (Real.cos t - 1) * z b) • e3 b)]
        have ht := hcs t
        rw [norm_sq_v3, norm_sq_v3]
        fin_cases a <;> fin_cases b
        · exact False.elim (hab rfl)
        · simp [e3]; linear_combination (z 0 ^ 2 + z 1 ^ 2) * ht
        · simp [e3]; linear_combination (z 0 ^ 2 + z 2 ^ 2) * ht
        · simp [e3]; linear_combination (z 1 ^ 2 + z 0 ^ 2) * ht
        · exact False.elim (hab rfl)
        · simp [e3]; linear_combination (z 1 ^ 2 + z 2 ^ 2) * ht
        · simp [e3]; linear_combination (z 2 ^ 2 + z 0 ^ 2) * ht
        · simp [e3]; linear_combination (z 2 ^ 2 + z 1 ^ 2) * ht
        · exact False.elim (hab rfl)
      let R : ℝ → V3 ≃ₗᵢ[ℝ] V3 := fun t =>
        { toFun := fun z => z + ((Real.cos t - 1) * z a - Real.sin t * z b) • e3 a +
            (Real.sin t * z a + (Real.cos t - 1) * z b) • e3 b
          invFun := fun z => z + ((Real.cos t - 1) * z a + Real.sin t * z b) • e3 a +
            (-Real.sin t * z a + (Real.cos t - 1) * z b) • e3 b
          map_add' := fun x y => by ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          map_smul' := fun c x => by ext i; simp only [PiLp.add_apply, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; ring
          left_inv := fun z => by
            have ht := hcs t
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, e3, PiLp.single_apply, smul_eq_mul]
            by_cases hia : i = a
            · subst hia; simp [hab, hba]; linear_combination z i * ht
            · by_cases hib : i = b
              · subst hib; simp [hab, hba]; linear_combination z i * ht
              · simp [hia, hib]
          right_inv := fun z => by
            have ht := hcs t
            ext i; simp only [PiLp.add_apply, PiLp.smul_apply, e3, PiLp.single_apply, smul_eq_mul]
            by_cases hia : i = a
            · subst hia; simp [hab, hba]; linear_combination z i * ht
            · by_cases hib : i = b
              · subst hib; simp [hab, hba]; linear_combination z i * ht
              · simp [hia, hib]
          norm_map' := fun z => hn z t }
      refine ⟨R, fun z => by ext i; simp [R], fun z t => ?_⟩
      have hd1 : HasDerivAt (fun s => (Real.cos s - 1) * z a - Real.sin s * z b)
          (-Real.sin t * z a - Real.cos t * z b) t :=
        (((Real.hasDerivAt_cos t).sub_const 1).mul_const (z a)).sub
          ((Real.hasDerivAt_sin t).mul_const (z b))
      have hd2 : HasDerivAt (fun s => Real.sin s * z a + (Real.cos s - 1) * z b)
          (Real.cos t * z a + -Real.sin t * z b) t :=
        ((Real.hasDerivAt_sin t).mul_const (z a)).add
          (((Real.hasDerivAt_cos t).sub_const 1).mul_const (z b))
      refine (((hd1.smul_const (e3 a)).const_add z).add (hd2.smul_const (e3 b))).congr_deriv ?_
      ext i; simp only [rotField, R, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        e3, PiLp.single_apply, smul_eq_mul]
      by_cases hia : i = a
      · subst hia; simp [hab, hba]; ring
      · by_cases hib : i = b
        · subst hib; simp [hab, hba]; ring
        · simp [hia, hib]
    fin_cases k
    · exact hplane 1 2 (by omega)
    · exact hplane 2 0 (by omega)
    · exact hplane 0 1 (by omega)
  let Hprod : V3 → ℝ := fun z => F (‖z‖⁻¹ • z) * G (‖z‖⁻¹ • z)
  have hinv : ∀ t : ℝ, ∫ z, Hprod (R t z) ∂shellMu = ∫ z, Hprod z ∂shellMu := fun t =>
    (measurePreserving_shellMu (R t)).integral_comp (R t).toHomeomorph.measurableEmbedding Hprod
  let Hprod' : V3 → ℝ := fun z =>
    om k F (‖z‖⁻¹ • z) * G (‖z‖⁻¹ • z) + F (‖z‖⁻¹ • z) * om k G (‖z‖⁻¹ • z)
  have hderiv_pt : ∀ z ∈ shell, ∀ t : ℝ,
      HasDerivAt (fun s => Hprod (R s z)) (Hprod' (R t z)) t := by
    intro z hz t
    have hnorm : ∀ s, ‖R s z‖ = ‖z‖ := fun s => (R s).norm_map z
    have hr : 0 < ‖z‖ := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hz.1
    have hcurve : HasDerivAt (fun s => ‖z‖⁻¹ • R s z) (omField k (‖z‖⁻¹ • R t z)) t := by
      rw [omField_smul]; exact (hRd z t).const_smul ‖z‖⁻¹
    have hdF : HasDerivAt (fun s => F (‖z‖⁻¹ • R s z)) (om k F (‖z‖⁻¹ • R t z)) t :=
      (hF.differentiable infty_ne_zero _).hasFDerivAt.comp_hasDerivAt t hcurve
    have hdG : HasDerivAt (fun s => G (‖z‖⁻¹ • R s z)) (om k G (‖z‖⁻¹ • R t z)) t :=
      (hG.differentiable infty_ne_zero _).hasFDerivAt.comp_hasDerivAt t hcurve
    have hfun : (fun s => Hprod (R s z)) = fun s => F (‖z‖⁻¹ • R s z) * G (‖z‖⁻¹ • R s z) := by
      ext s; simp [Hprod, hnorm s]
    rw [hfun]
    refine (hdF.mul hdG).congr_deriv ?_
    simp [Hprod', hnorm t]
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : V3) 1).exists_bound_of_continuousOn
    (((om_contDiff k hF).continuous.mul hG.continuous).add
      (hF.continuous.mul (om_contDiff k hG).continuous)).continuousOn
  have hB_pt : ∀ z ∈ shell, ∀ t : ℝ, ‖Hprod' (R t z)‖ ≤ max B 0 := by
    intro z hz t
    have hr : ‖R t z‖ ≠ 0 := by rw [(R t).norm_map]; exact norm_ne_zero_iff.mpr (shell_nonzero hz)
    have hmem : ‖R t z‖⁻¹ • R t z ∈ Metric.sphere (0 : V3) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hr]
    exact (hB _ hmem).trans (le_max_left _ _)
  have hint0 : Integrable (fun z => Hprod (R 0 z)) shellMu := by
    have heq : (fun z => Hprod (R 0 z)) =ᵐ[shellMu]
        fun z => radLift (toC F hF) z * radLift (toC G hG) z := by
      filter_upwards [ae_restrict_mem isOpen_shell.measurableSet] with z hz
      simp [Hprod, hR0 z, radLift, shell_nonzero hz, toC]
    exact ((memLp_radLift (toC F hF).continuous).integrable_mul
      (memLp_radLift (toC G hG).continuous)).congr heq.symm
  have hmeas_F : ∀ t : ℝ, AEStronglyMeasurable (fun z => Hprod (R t z)) shellMu := by
    intro t
    have hc : ContinuousOn (fun z => Hprod (R t z)) shell :=
      let unitMap : V3 → V3 := fun w => ‖w‖⁻¹ • w
      have hu_c : ContinuousOn unitMap {w : V3 | w ≠ 0} :=
        (continuousOn_id.norm.inv₀ fun _ hw => norm_ne_zero_iff.mpr hw).smul continuousOn_id
      ((hF.continuous.comp_continuousOn hu_c).mul
        (hG.continuous.comp_continuousOn hu_c)).comp (R t).continuous.continuousOn
        fun z hz => by
          change R t z ≠ 0; rw [← norm_ne_zero_iff, (R t).norm_map]
          exact norm_ne_zero_iff.mpr (shell_nonzero hz)
    exact hc.aestronglyMeasurable isOpen_shell.measurableSet
  have hmeas' : AEStronglyMeasurable (fun z => Hprod' (R 0 z)) shellMu := by
    have heq : (fun z => Hprod' (R 0 z)) =ᵐ[shellMu] fun z =>
        radLift (toC (om k F) (om_contDiff k hF)) z * radLift (toC G hG) z +
          radLift (toC F hF) z * radLift (toC (om k G) (om_contDiff k hG)) z := by
      filter_upwards [ae_restrict_mem isOpen_shell.measurableSet] with z hz
      simp [Hprod', hR0 z, radLift, shell_nonzero hz, toC]
    exact (((memLp_radLift (toC (om k F) (om_contDiff k hF)).continuous).integrable_mul
      (memLp_radLift (toC G hG).continuous)).add
      ((memLp_radLift (toC F hF).continuous).integrable_mul
        (memLp_radLift (toC (om k G) (om_contDiff k hG)).continuous))).aestronglyMeasurable.congr
      heq.symm
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t z => Hprod (R t z)) (F' := fun t z => Hprod' (R t z))
    (s := Metric.ball (0 : ℝ) 1) (bound := fun _ => max B 0)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall hmeas_F) hint0 hmeas'
    (by filter_upwards [ae_restrict_mem isOpen_shell.measurableSet] with z hz t _
        exact hB_pt z hz t)
    (integrable_const _)
    (by filter_upwards [ae_restrict_mem isOpen_shell.measurableSet] with z hz t _
        exact hderiv_pt z hz t)).2
  have hconst : HasDerivAt (fun t => ∫ z, Hprod (R t z) ∂shellMu) 0 0 := by
    rw [funext hinv]; exact hasDerivAt_const 0 _
  have hzero : ∫ z, Hprod' (R 0 z) ∂shellMu = 0 := tendsto_nhds_unique hd_int.tendsto_slope_zero
    hconst.tendsto_slope_zero
  have hint1 := (memLp_radLift (toC (om k F) (om_contDiff k hF)).continuous).integrable_mul
    (memLp_radLift (toC G hG).continuous)
  have hint2 := (memLp_radLift (toC F hF).continuous).integrable_mul
    (memLp_radLift (toC (om k G) (om_contDiff k hG)).continuous)
  have hsplit : ∫ z, Hprod' (R 0 z) ∂shellMu =
      ⟪liftC (toC (om k F) (om_contDiff k hF)), liftC (toC G hG)⟫ +
      ⟪liftC (toC F hF), liftC (toC (om k G) (om_contDiff k hG))⟫ := by
    rw [inner_liftC, inner_liftC]
    refine (integral_congr_ae ?_).trans (integral_add hint1 hint2)
    filter_upwards [ae_restrict_mem isOpen_shell.measurableSet] with z hz
    simp [Hprod', hR0 z, radLift, shell_nonzero hz, toC]
  linarith

private lemma laplacian_ibp {F G : V3 → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ⟪liftC (toC (sphereLaplacian F) (sphereLaplacian_contDiff hF)), liftC (toC G hG)⟫ =
      -∑ k : Fin 3,
        ⟪liftC (toC (om k F) (om_contDiff k hF)), liftC (toC (om k G) (om_contDiff k hG))⟫ := by
  have htoC : toC (sphereLaplacian F) (sphereLaplacian_contDiff hF) =
      ∑ k : Fin 3, toC (om k (om k F)) (om_contDiff k (om_contDiff k hF)) := by
    ext y; simp [toC, sphereLaplacian_eq_sum_om]
  rw [htoC, map_sum, sum_inner, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => om_skew_symmetric k (om_contDiff k hF) hG

private lemma laplacian_symm {F G : V3 → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ⟪liftC (toC (sphereLaplacian F) (sphereLaplacian_contDiff hF)), liftC (toC G hG)⟫ =
      ⟪liftC (toC F hF), liftC (toC (sphereLaplacian G) (sphereLaplacian_contDiff hG))⟫ := by
  rw [laplacian_ibp hF hG]
  have h2 := laplacian_ibp hG hF
  rw [real_inner_comm] at h2
  rw [h2]; congr 1
  exact Finset.sum_congr rfl fun k _ => real_inner_comm _ _

/-! #### Spherical harmonic subspaces PolyLe l and H_l -/

private noncomputable def monoV3 (m : Fin 3 → ℕ) (z : V3) : ℝ :=
  (z 0) ^ (m 0) * (z 1) ^ (m 1) * (z 2) ^ (m 2)

private lemma monoV3_contDiff (m : Fin 3 → ℕ) : ContDiff ℝ (⊤ : ℕ∞) (monoV3 m) :=
  (((coord_contDiff 0).pow _).mul ((coord_contDiff 1).pow _)).mul ((coord_contDiff 2).pow _)

private def degMono (m : Fin 3 → ℕ) : ℕ := m 0 + m 1 + m 2

private noncomputable def polySpan (l : ℕ) : Submodule ℝ (V3 → ℝ) :=
  Submodule.span ℝ {F : V3 → ℝ | ∃ m : Fin 3 → ℕ, degMono m ≤ l ∧ F = monoV3 m}

private lemma polySpan_mono {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) : polySpan l₁ ≤ polySpan l₂ :=
  Submodule.span_mono fun _ ⟨m, hm, hF⟩ => ⟨m, hm.trans h, hF⟩

private lemma polySpan_contDiff {l : ℕ} {F : V3 → ℝ} (hF : F ∈ polySpan l) :
    ContDiff ℝ (⊤ : ℕ∞) F :=
  Submodule.span_induction (fun _ ⟨m, _, h⟩ => h ▸ monoV3_contDiff m)
    contDiff_const (fun _ _ _ _ h1 h2 => h1.add h2)
    (fun _ _ _ h1 => contDiff_const.smul h1) hF

private lemma polySpan_finite (l : ℕ) :
    Module.Finite ℝ ↥(polySpan l) ∧ Module.finrank ℝ ↥(polySpan l) ≤ (l + 1) ^ 3 := by
  let idx : (Fin 3 → Fin (l + 1)) → (V3 → ℝ) := fun f => monoV3 (fun i => (f i).1)
  have hsub : {F : V3 → ℝ | ∃ m : Fin 3 → ℕ, degMono m ≤ l ∧ F = monoV3 m} ⊆
      Set.range idx := by
    rintro _ ⟨m, hm, rfl⟩
    dsimp [degMono] at hm
    refine ⟨fun i => ⟨m i, by fin_cases i <;> dsimp <;> omega⟩, rfl⟩
  have hle : polySpan l ≤ Submodule.span ℝ (Set.range idx) := Submodule.span_mono hsub
  have : Module.Finite ℝ ↥(Submodule.span ℝ (Set.range idx)) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range idx)
  have : Module.Finite ℝ ↥(polySpan l) := Submodule.finiteDimensional_of_le hle
  have hcard : Fintype.card (Fin 3 → Fin (l + 1)) = (l + 1) ^ 3 := by simp
  exact ⟨inferInstance, (Submodule.finrank_mono hle).trans ((finrank_range_le_card idx).trans hcard.le)⟩

private lemma polySpan_mul_coord {l : ℕ} (i : Fin 3) {F : V3 → ℝ} (hF : F ∈ polySpan l) :
    (fun z => z i * F z) ∈ polySpan (l + 1) := by
  refine Submodule.span_induction ?_
    (by convert Submodule.zero_mem (polySpan (l + 1)) using 1; ext z; simp) ?_ ?_ hF
  · rintro _ ⟨m, hm, rfl⟩
    let m' : Fin 3 → ℕ := Function.update m i (m i + 1)
    have hdeg : degMono m' ≤ l + 1 := by
      dsimp [degMono, m']; fin_cases i <;> simp [Function.update] <;> dsimp [degMono] at hm <;> omega
    have heq : (fun z : V3 => z i * monoV3 m z) = monoV3 m' := by
      ext z; dsimp [monoV3, m']; fin_cases i <;> simp [Function.update, pow_succ] <;> ring
    exact Submodule.subset_span ⟨m', hdeg, heq⟩
  · intro A B _ _ hA hB
    have : (fun z => z i * (A + B) z) = (fun z => z i * A z) + fun z => z i * B z := by
      ext z; simp [mul_add]
    rw [this]; exact Submodule.add_mem _ hA hB
  · intro c A _ hA
    have : (fun z => z i * (c • A) z) = c • fun z => z i * A z := by ext z; simp; ring
    rw [this]; exact Submodule.smul_mem _ c hA

private lemma partDeriv_monoV3 (i : Fin 3) (m : Fin 3 → ℕ) :
    partDeriv i (monoV3 m) =
      if m i = 0 then 0 else ((m i : ℕ) : ℝ) • monoV3 (Function.update m i (m i - 1)) := by
  ext z
  have hd : ∀ (k : ℕ) (j : Fin 3), HasFDerivAt (fun w : V3 => (w j) ^ k)
      ((if k = 0 then (0 : ℝ) else (k : ℝ) * (z j) ^ (k - 1)) •
        (EuclideanSpace.proj j : V3 →L[ℝ] ℝ)) z := by
    intro k j
    rcases k with _ | k
    · simpa using hasFDerivAt_const (1 : ℝ) z
    · simpa using ((EuclideanSpace.proj j : V3 →L[ℝ] ℝ).hasFDerivAt.pow (k + 1))
  have hprod := ((hd (m 0) 0).mul (hd (m 1) 1)).mul (hd (m 2) 2)
  have hmono_eq : monoV3 m =
      (((fun w : V3 => w 0 ^ m 0) * fun w : V3 => w 1 ^ m 1) * fun w : V3 => w 2 ^ m 2) := rfl
  change fderiv ℝ (monoV3 m) z (e3 i) = _
  rw [hmono_eq, hprod.fderiv]
  have hpe : ∀ a b : Fin 3, (EuclideanSpace.proj a : V3 →L[ℝ] ℝ) (e3 b) =
      if a = b then 1 else 0 := fun a b => by simp [e3, PiLp.single_apply]
  simp only [add_apply, smul_apply, hpe, smul_eq_mul, Pi.mul_apply]
  fin_cases i
  · rcases h0 : m 0 with _ | k
    · simp [h0]
    · simp [h0, monoV3, Function.update, pow_succ]; ring
  · rcases h1 : m 1 with _ | k
    · simp [h1]
    · simp [h1, monoV3, Function.update, pow_succ]; ring
  · rcases h2 : m 2 with _ | k
    · simp [h2]
    · simp [h2, monoV3, Function.update, pow_succ]; ring

private lemma polySpan_partDeriv : ∀ {l : ℕ} (i : Fin 3) {F : V3 → ℝ},
    F ∈ polySpan l → partDeriv i F ∈ polySpan (l - 1) := by
  intro l i F hF
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨m, hm, rfl⟩
    rw [partDeriv_monoV3]
    split_ifs with h0
    · exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
      dsimp [degMono] at hm ⊢
      fin_cases i <;> simp [Function.update] at h0 ⊢ <;> omega
  · have : partDeriv i (0 : V3 → ℝ) = 0 := by ext z; simp [partDeriv]
    rw [this]; exact Submodule.zero_mem _
  · intro A B hA hB ihA ihB
    have : partDeriv i (A + B) = partDeriv i A + partDeriv i B := by
      ext z; simp only [partDeriv]
      rw [fderiv_add ((polySpan_contDiff hA).differentiable
        infty_ne_zero z)
        ((polySpan_contDiff hB).differentiable infty_ne_zero z), add_apply]; rfl
    rw [this]; exact Submodule.add_mem _ ihA ihB
  · intro c A hA ihA
    have : partDeriv i (c • A) = c • partDeriv i A := by
      ext z; simp only [partDeriv]
      rw [fderiv_const_smul ((polySpan_contDiff hA).differentiable infty_ne_zero z), smul_apply]; rfl
    rw [this]; exact Submodule.smul_mem _ c ihA

private lemma polySpan_om (l : ℕ) (k : Fin 3) {F : V3 → ℝ} (hF : F ∈ polySpan l) :
    om k F ∈ polySpan l := by
  rcases l with _ | l
  · refine Submodule.span_induction ?_
      (by have h0 : om k 0 = 0 := by ext z; simp [om]
          rw [h0]; exact Submodule.zero_mem _) ?_ ?_ hF
    · rintro _ ⟨m, hm, rfl⟩
      have hm0 : m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 := by dsimp [degMono] at hm; omega
      have hconst : monoV3 m = fun _ => 1 := by ext z; simp [monoV3, hm0.1, hm0.2.1, hm0.2.2]
      rw [hconst]
      have : om k (fun _ : V3 => (1 : ℝ)) = 0 := by ext z; simp [om]
      rw [this]; exact Submodule.zero_mem _
    · intro A B hA hB ihA ihB
      have : om k (A + B) = om k A + om k B := by
        ext z; simp only [om]
        rw [fderiv_add ((polySpan_contDiff hA).differentiable infty_ne_zero z)
          ((polySpan_contDiff hB).differentiable infty_ne_zero z), add_apply]; rfl
      rw [this]; exact Submodule.add_mem _ ihA ihB
    · intro c A hA ihA
      have : om k (c • A) = c • om k A := by
        ext z; simp only [om]
        rw [fderiv_const_smul ((polySpan_contDiff hA).differentiable infty_ne_zero z), smul_apply]; rfl
      rw [this]; exact Submodule.smul_mem _ c ihA
  · have hstep : ∀ a b : Fin 3, (fun z => fderiv ℝ F z (rotField a b z)) ∈ polySpan (l + 1) := by
      intro a b
      have heq : (fun z => fderiv ℝ F z (rotField a b z)) =
          (fun z => z a * partDeriv b F z) - fun z => z b * partDeriv a F z := by
        ext z; simp [rotField, partDeriv, e3, map_sub, map_smul, smul_eq_mul]
      rw [heq]
      have hpb := polySpan_partDeriv (l := l + 1) b hF
      have hpa := polySpan_partDeriv (l := l + 1) a hF
      simp only [Nat.add_sub_cancel] at hpb hpa
      exact Submodule.sub_mem _ (polySpan_mul_coord a hpb) (polySpan_mul_coord b hpa)
    fin_cases k
    · exact hstep 1 2
    · exact hstep 2 0
    · exact hstep 0 1

private lemma polySpan_comp_linear {l : ℕ} (L : V3 →ₗ[ℝ] V3) {F : V3 → ℝ}
    (hF : F ∈ polySpan l) : (F ∘ L) ∈ polySpan l := by
  have hmul : ∀ {a b : ℕ} {A B : V3 → ℝ}, A ∈ polySpan a → B ∈ polySpan b →
      (fun z => A z * B z) ∈ polySpan (a + b) := by
    intro a b A B hA hB
    refine Submodule.span_induction ?_
      (by convert Submodule.zero_mem (polySpan (a + b)) using 1; ext z; simp) ?_ ?_ hA
    · rintro _ ⟨m1, hm1, rfl⟩
      refine Submodule.span_induction ?_
        (by convert Submodule.zero_mem (polySpan (a + b)) using 1; ext z; simp) ?_ ?_ hB
      · rintro _ ⟨m2, hm2, rfl⟩
        refine Submodule.subset_span ⟨m1 + m2, ?_, ?_⟩
        · simp only [degMono, Pi.add_apply] at hm1 hm2 ⊢; omega
        · ext z; simp [monoV3, pow_add]; ring
      · intro U V _ _ hU hV
        have : (fun z => monoV3 m1 z * (U + V) z) =
            (fun z => monoV3 m1 z * U z) + fun z => monoV3 m1 z * V z := by ext z; simp [mul_add]
        rw [this]; exact Submodule.add_mem _ hU hV
      · intro c U _ hU
        have : (fun z => monoV3 m1 z * (c • U) z) = c • fun z => monoV3 m1 z * U z := by
          ext z; simp; ring
        rw [this]; exact Submodule.smul_mem _ c hU
    · intro U V _ _ hU hV
      have : (fun z => (U + V) z * B z) = (fun z => U z * B z) + fun z => V z * B z := by
        ext z; simp [add_mul]
      rw [this]; exact Submodule.add_mem _ hU hV
    · intro c U _ hU
      have : (fun z => (c • U) z * B z) = c • fun z => U z * B z := by ext z; simp; ring
      rw [this]; exact Submodule.smul_mem _ c hU
  have h1 : (fun _ : V3 => (1 : ℝ)) ∈ polySpan 0 :=
    Submodule.subset_span ⟨0, by simp [degMono], by ext z; simp [monoV3]⟩
  have hlin : ∀ i : Fin 3, (fun z : V3 => (L z) i) ∈ polySpan 1 := by
    intro i
    have heq : (fun z : V3 => (L z) i) = fun z : V3 => ∑ j : Fin 3, L (e3 j) i * (z j * 1) := by
      ext z
      have hz : z = ∑ j : Fin 3, z j • e3 j := by ext r; fin_cases r <;> simp [Fin.sum_univ_three, e3]
      conv_lhs => rw [hz, map_sum]
      simp [Fin.sum_univ_three, mul_comm]
    rw [heq]
    have hsum_mem : (∑ j : Fin 3, (L (e3 j) i) • fun z : V3 => z j * (1 : ℝ)) ∈ polySpan 1 :=
      Submodule.sum_mem (polySpan (0 + 1)) fun j _ =>
        Submodule.smul_mem _ (L (e3 j) i) (polySpan_mul_coord j h1)
    convert hsum_mem using 1; ext z; simp [Fin.sum_univ_three]
  have hpow : ∀ (i : Fin 3) (k : ℕ), (fun z : V3 => (L z) i ^ k) ∈ polySpan k := by
    intro i k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have : (fun z : V3 => (L z) i ^ (k + 1)) = fun z => (L z) i ^ k * (L z) i := by
        ext z; rw [pow_succ]
      rw [this]; exact hmul ih (hlin i)
  refine Submodule.span_induction ?_ (Submodule.zero_mem _)
    (fun A B _ _ hA hB => Submodule.add_mem _ hA hB)
    (fun c A _ hA => Submodule.smul_mem _ c hA) hF
  rintro _ ⟨m, hm, rfl⟩
  have : (monoV3 m ∘ L) = fun z => ((L z) 0 ^ m 0 * (L z) 1 ^ m 1) * (L z) 2 ^ m 2 := rfl
  rw [this]
  exact polySpan_mono hm (hmul (hmul (hpow 0 (m 0)) (hpow 1 (m 1))) (hpow 2 (m 2)))

private noncomputable def polyL2 (l : ℕ) : Submodule ℝ L2Shell :=
  Submodule.span ℝ {ξ : L2Shell | ∃ F ∈ polySpan l,
    ∃ hF : ContDiff ℝ (⊤ : ℕ∞) F, ξ = liftC (toC F hF)}

private lemma mem_polyL2_iff (l : ℕ) (ξ : L2Shell) :
    ξ ∈ polyL2 l ↔ ∃ F, ∃ hFp : F ∈ polySpan l, ξ = liftC (toC F (polySpan_contDiff hFp)) := by
  refine ⟨fun h => Submodule.span_induction
    (p := fun ζ _ => ∃ F, ∃ hFp : F ∈ polySpan l, ζ = liftC (toC F (polySpan_contDiff hFp)))
    ?_ ?_ ?_ ?_ h, ?_⟩
  · rintro _ ⟨F, hFp, _, rfl⟩; exact ⟨F, hFp, rfl⟩
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    have : toC (0 : V3 → ℝ) contDiff_const = 0 := rfl
    simp [this]
  · rintro _ _ _ _ ⟨F, hFp, rfl⟩ ⟨G, hGp, rfl⟩
    refine ⟨F + G, Submodule.add_mem _ hFp hGp, ?_⟩
    rw [← map_add]; rfl
  · rintro c _ _ ⟨F, hFp, rfl⟩
    refine ⟨c • F, Submodule.smul_mem _ c hFp, ?_⟩
    rw [← map_smul]; rfl
  · rintro ⟨F, hFp, rfl⟩
    exact Submodule.subset_span ⟨F, hFp, polySpan_contDiff hFp, rfl⟩

private lemma polyL2_mono {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) : polyL2 l₁ ≤ polyL2 l₂ :=
  Submodule.span_mono fun _ ⟨F, hFp, hFc, hξ⟩ => ⟨F, polySpan_mono h hFp, hFc, hξ⟩

private instance polyL2_finite (l : ℕ) : FiniteDimensional ℝ ↥(polyL2 l) := by
  let ψ : ↥(polySpan l) →ₗ[ℝ] L2Shell :=
    { toFun := fun F => liftC (toC F.1 (polySpan_contDiff F.2))
      map_add' := fun F G => by rw [← map_add]; rfl
      map_smul' := fun c F => by rw [← map_smul]; rfl }
  have heq : polyL2 l = LinearMap.range ψ := by
    ext ξ; rw [mem_polyL2_iff, LinearMap.mem_range]
    exact ⟨fun ⟨F, hF, h⟩ => ⟨⟨F, hF⟩, h.symm⟩, fun ⟨F, h⟩ => ⟨F.1, F.2, h.symm⟩⟩
  have : Module.Finite ℝ ↥(polySpan l) := (polySpan_finite l).1
  rw [heq]; exact Module.Finite.range ψ

private lemma polyL2_finrank_le (l : ℕ) : Module.finrank ℝ ↥(polyL2 l) ≤ (l + 1) ^ 3 := by
  let ψ : ↥(polySpan l) →ₗ[ℝ] L2Shell :=
    { toFun := fun F => liftC (toC F.1 (polySpan_contDiff F.2))
      map_add' := fun F G => by rw [← map_add]; rfl
      map_smul' := fun c F => by rw [← map_smul]; rfl }
  have heq : polyL2 l = LinearMap.range ψ := by
    ext ξ; rw [mem_polyL2_iff, LinearMap.mem_range]
    exact ⟨fun ⟨F, hF, h⟩ => ⟨⟨F, hF⟩, h.symm⟩, fun ⟨F, h⟩ => ⟨F.1, F.2, h.symm⟩⟩
  have : Module.Finite ℝ ↥(polySpan l) := (polySpan_finite l).1
  rw [heq]; exact (LinearMap.finrank_range_le ψ).trans (polySpan_finite l).2

private instance polyL2_complete (l : ℕ) : CompleteSpace ↥(polyL2 l) :=
  FiniteDimensional.complete ℝ ↥(polyL2 l)

/-- Eigenvalue property modulo lower degree:
(Delta_{S^2} + l(l + 1))(polyL2 (l)) <= polyL2 (l - 1) for l >= 1, and = 0 for l = 0. -/
private lemma monoV3_laplacian_mod (m : Fin 3 → ℕ) :
    let l := degMono m
    ∃ G : V3 → ℝ, (l = 0 → G = 0) ∧ (1 ≤ l → G ∈ polySpan (l - 1)) ∧
      ∀ y : unitSphere,
        sphereLaplacian (monoV3 m) y.1 + ((l * (l + 1) : ℕ) : ℝ) * monoV3 m y.1 = G y.1 := by
  intro l
  have heul1 : ∀ z : V3, ∑ i : Fin 3, z i * partDeriv i (monoV3 m) z = (l : ℝ) * monoV3 m z := by
    intro z
    simp only [Fin.sum_univ_three, partDeriv_monoV3]
    have hterm : ∀ i : Fin 3,
        z i * (if m i = 0 then (0 : V3 → ℝ)
          else ((m i : ℕ) : ℝ) • monoV3 (Function.update m i (m i - 1))) z =
        ((m i : ℕ) : ℝ) * monoV3 m z := by
      intro i
      fin_cases i
      · dsimp only
        rcases h : m 0 with _ | k
        · simp [h]
        · simp [h, monoV3, Function.update, pow_succ]; ring
      · dsimp only
        rcases h : m 1 with _ | k
        · simp [h]
        · simp [h, monoV3, Function.update, pow_succ]; ring
      · dsimp only
        rcases h : m 2 with _ | k
        · simp [h]
        · simp [h, monoV3, Function.update, pow_succ]; ring
    rw [hterm 0, hterm 1, hterm 2]; dsimp [l, degMono]; push_cast; ring
  have heul2 : ∀ z : V3, ∑ i : Fin 3, ∑ j : Fin 3,
      z i * z j * partDeriv i (partDeriv j (monoV3 m)) z =
      (l : ℝ) * ((l : ℝ) - 1) * monoV3 m z := by
    intro z
    have hinner : ∀ j : Fin 3, ∑ i : Fin 3, z i * partDeriv i (partDeriv j (monoV3 m)) z =
        ((l : ℝ) - 1) * partDeriv j (monoV3 m) z := by
      intro j
      rw [partDeriv_monoV3]
      split_ifs with hj
      · have : ∀ i, partDeriv i (0 : V3 → ℝ) z = 0 := fun i => by simp [partDeriv]
        simp [this]
      · have hsm : ∀ i, partDeriv i (((m j : ℕ) : ℝ) • monoV3 (Function.update m j (m j - 1))) z =
            ((m j : ℕ) : ℝ) * partDeriv i (monoV3 (Function.update m j (m j - 1))) z := fun i => by
          simp only [partDeriv]
          rw [fderiv_const_smul ((monoV3_contDiff _).differentiable infty_ne_zero z)]; rfl
        have hdeg' : ((degMono (Function.update m j (m j - 1)) : ℕ) : ℝ) = (l : ℝ) - 1 := by
          have hnat : degMono (Function.update m j (m j - 1)) + 1 = l := by
            dsimp [l, degMono]; fin_cases j <;> simp [Function.update] at hj ⊢ <;> omega
          have hcast : ((degMono (Function.update m j (m j - 1)) : ℕ) : ℝ) + 1 = (l : ℝ) := by
            exact_mod_cast hnat
          linarith
        calc ∑ i : Fin 3, z i * partDeriv i (((m j : ℕ) : ℝ) • monoV3 _) z
            = ((m j : ℕ) : ℝ) * ∑ i : Fin 3, z i * partDeriv i (monoV3 _) z := by
                simp_rw [hsm]; rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring
          _ = ((m j : ℕ) : ℝ) * (((l : ℝ) - 1) * monoV3 (Function.update m j (m j - 1)) z) := by
                -- apply heul1 to updated exponent
                have hterm : ∀ i : Fin 3,
                    z i * partDeriv i (monoV3 (Function.update m j (m j - 1))) z =
                    ((Function.update m j (m j - 1) i : ℕ) : ℝ) *
                      monoV3 (Function.update m j (m j - 1)) z := by
                  intro i; rw [partDeriv_monoV3]
                  let m' := Function.update m j (m j - 1)
                  change z i * (if m' i = 0 then (0 : V3 → ℝ)
                    else ((m' i : ℕ) : ℝ) • monoV3 (Function.update m' i (m' i - 1))) z =
                    ((m' i : ℕ) : ℝ) * monoV3 m' z
                  fin_cases i
                  · dsimp only
                    rcases h : m' 0 with _ | k
                    · simp [h]
                    · simp [h, monoV3, Function.update, pow_succ]; ring
                  · dsimp only
                    rcases h : m' 1 with _ | k
                    · simp [h]
                    · simp [h, monoV3, Function.update, pow_succ]; ring
                  · dsimp only
                    rcases h : m' 2 with _ | k
                    · simp [h]
                    · simp [h, monoV3, Function.update, pow_succ]; ring
                simp_rw [hterm, ← Finset.sum_mul, Fin.sum_univ_three]
                rw [← hdeg']; dsimp [degMono]; push_cast; ring
          _ = ((l : ℝ) - 1) * (((m j : ℕ) : ℝ) • monoV3 (Function.update m j (m j - 1))) z := by
                simp; ring
    calc ∑ i : Fin 3, ∑ j : Fin 3, z i * z j * partDeriv i (partDeriv j (monoV3 m)) z
        = ∑ j : Fin 3, z j * ∑ i : Fin 3, z i * partDeriv i (partDeriv j (monoV3 m)) z := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = ((l : ℝ) - 1) * ∑ j : Fin 3, z j * partDeriv j (monoV3 m) z := by
            simp_rw [hinner]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = (l : ℝ) * ((l : ℝ) - 1) * monoV3 m z := by rw [heul1]; ring
  let G : V3 → ℝ := ∑ i : Fin 3, partDeriv i (partDeriv i (monoV3 m))
  refine ⟨G, ?_, ?_, ?_⟩
  · intro hl0
    have hm0 : m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 := by dsimp [l, degMono] at hl0; omega
    have hc : monoV3 m = fun _ => 1 := by ext z; simp [monoV3, hm0.1, hm0.2.1, hm0.2.2]
    have hpd0 : ∀ i : Fin 3, partDeriv i (fun _ : V3 => (1 : ℝ)) = fun _ => 0 :=
      fun i => by ext z; simp [partDeriv]
    ext z; simp [G, hc, hpd0, partDeriv]
  · intro hl1
    have hmem : monoV3 m ∈ polySpan l := Submodule.subset_span ⟨m, le_rfl, rfl⟩
    refine Submodule.sum_mem _ fun i _ =>
      polySpan_mono (by omega : l - 1 - 1 ≤ l - 1)
        (polySpan_partDeriv i (polySpan_partDeriv i hmem))
  · intro y
    rw [sphereLaplacian_euclidean isOpen_univ (monoV3_contDiff m).contDiffOn (Set.mem_univ _),
      unitSphere_norm y, one_pow, one_mul, heul2, heul1]
    dsimp [G]; push_cast; simp only [Finset.sum_apply]; ring

/-- The l-th spherical harmonic subspace H_l of L2Shell. -/
private noncomputable def harmSub (l : ℕ) : Submodule ℝ L2Shell :=
  match l with
  | 0 => polyL2 0
  | l + 1 => polyL2 (l + 1) ⊓ (polyL2 l)ᗮ

private lemma harmSub_le_polyL2 (l : ℕ) : harmSub l ≤ polyL2 l := by
  cases l with
  | zero => exact le_rfl
  | succ l => exact inf_le_left

private instance harmSub_finite (l : ℕ) : FiniteDimensional ℝ ↥(harmSub l) :=
  Submodule.finiteDimensional_of_le (harmSub_le_polyL2 l)

private instance harmSub_complete (l : ℕ) : CompleteSpace ↥(harmSub l) :=
  FiniteDimensional.complete ℝ ↥(harmSub l)

private lemma harmSub_finrank_le (l : ℕ) : Module.finrank ℝ ↥(harmSub l) ≤ (l + 1) ^ 3 :=
  (Submodule.finrank_mono (harmSub_le_polyL2 l)).trans (polyL2_finrank_le l)

private lemma harmSub_orthogonal {l₁ l₂ : ℕ} (hne : l₁ ≠ l₂)
    {x y : L2Shell} (hx : x ∈ harmSub l₁) (hy : y ∈ harmSub l₂) : ⟪x, y⟫ = 0 := by
  have hlt : ∀ {a b : ℕ}, a < b → ∀ {u v : L2Shell},
      u ∈ harmSub a → v ∈ harmSub b → ⟪u, v⟫ = 0 := by
    intro a b hab u v hu hv
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hu' : u ∈ polyL2 b' := polyL2_mono (by omega) (harmSub_le_polyL2 a hu)
    exact (Submodule.mem_orthogonal (polyL2 b') v).mp hv.2 u hu'
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt h hx hy
  · rw [real_inner_comm]; exact hlt h hy hx

private noncomputable def projHarm (l : ℕ) : L2Shell →L[ℝ] L2Shell :=
  (harmSub l).starProjection

private lemma projHarm_mem (l : ℕ) (ξ : L2Shell) : projHarm l ξ ∈ harmSub l :=
  Submodule.starProjection_apply_mem (harmSub l) ξ

private lemma sum_projHarm_eq_polyProj : ∀ (L : ℕ) (ξ : L2Shell),
    ∑ l ∈ Finset.range (L + 1), projHarm l ξ = (polyL2 L).starProjection ξ := by
  intro L
  induction L with
  | zero => intro ξ; simp [projHarm, harmSub]
  | succ L ih =>
    intro ξ
    rw [Finset.sum_range_succ, ih ξ]
    let p₁ := (polyL2 L).starProjection ξ
    let p₂ := projHarm (L + 1) ξ
    let q := (polyL2 (L + 1)).starProjection ξ
    have hmem : p₁ + p₂ ∈ polyL2 (L + 1) :=
      Submodule.add_mem _ (polyL2_mono (Nat.le_succ L) (Submodule.starProjection_apply_mem _ ξ))
        (harmSub_le_polyL2 (L + 1) (projHarm_mem (L + 1) ξ))
    have hq_sub : q - p₁ ∈ harmSub (L + 1) := by
      refine ⟨Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ ξ)
        (polyL2_mono (Nat.le_succ L) (Submodule.starProjection_apply_mem _ ξ)), ?_⟩
      refine (Submodule.mem_orthogonal _ _).mpr ?_
      intro w hw
      rw [inner_sub_right]
      have h1 : ⟪w, ξ - q⟫ = 0 := by
        rw [real_inner_comm]
        exact Submodule.starProjection_inner_eq_zero ξ w (polyL2_mono (Nat.le_succ L) hw)
      have h2 : ⟪w, ξ - p₁⟫ = 0 := by
        rw [real_inner_comm]; exact Submodule.starProjection_inner_eq_zero ξ w hw
      rw [inner_sub_right] at h1 h2; linarith
    -- Show ξ - (p₁ + p₂) is orthogonal to every w in polyL2 (L + 1)
    have horth : ∀ w ∈ polyL2 (L + 1), ⟪p₁ + p₂ - q, w⟫ = 0 := by
      intro w hw
      let w₁ := (polyL2 L).starProjection w
      let w₂ := w - w₁
      have hw₁ : w₁ ∈ polyL2 L := Submodule.starProjection_apply_mem _ w
      have hw₂ : w₂ ∈ harmSub (L + 1) := by
        refine ⟨Submodule.sub_mem _ hw (polyL2_mono (Nat.le_succ L) hw₁), ?_⟩
        refine (Submodule.mem_orthogonal _ _).mpr ?_
        intro u hu; rw [real_inner_comm]; exact Submodule.starProjection_inner_eq_zero w u hu
      have hsplit : w = w₁ + w₂ := by simp [w₂]
      rw [hsplit, inner_add_right]
      have ha : ⟪p₁ + p₂ - q, w₁⟫ = 0 := by
        have hp2w : ⟪p₂, w₁⟫ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal (polyL2 L) p₂).mp (projHarm_mem (L + 1) ξ).2 w₁ hw₁
        have h1 := Submodule.starProjection_inner_eq_zero ξ w₁ hw₁
        have h2 := Submodule.starProjection_inner_eq_zero ξ w₁ (polyL2_mono (Nat.le_succ L) hw₁)
        rw [inner_sub_left] at h1 h2 ⊢; rw [inner_add_left, hp2w]; linarith
      have hb : ⟪p₁ + p₂ - q, w₂⟫ = 0 := by
        have hp1w : ⟪p₁, w₂⟫ = 0 := (Submodule.mem_orthogonal (polyL2 L) w₂).mp hw₂.2 p₁
          (Submodule.starProjection_apply_mem _ ξ)
        have h1 := Submodule.starProjection_inner_eq_zero ξ w₂ hw₂
        have h2 := Submodule.starProjection_inner_eq_zero ξ w₂ (harmSub_le_polyL2 (L + 1) hw₂)
        dsimp only [p₁, p₂, q, projHarm] at h1 h2 hp1w ⊢
        rw [inner_sub_left] at h1 h2 ⊢; rw [inner_add_left, hp1w]; linarith
      rw [ha, hb, add_zero]
    have hself := horth (p₁ + p₂ - q)
      (Submodule.sub_mem _ hmem (Submodule.starProjection_apply_mem _ ξ))
    rw [inner_self_eq_zero] at hself
    exact sub_eq_zero.mp hself

/-- Well-defined linear operators Omega_k and Delta_{S^2} on polyL2 / harmSub. -/
private lemma om_polyL2_eq (k : Fin 3) {F G : V3 → ℝ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (heq : liftC (toC F hF) = liftC (toC G hG)) :
    liftC (toC (om k F) (om_contDiff k hF)) = liftC (toC (om k G) (om_contDiff k hG)) := by
  have hfg : ∀ y : unitSphere, F y.1 = G y.1 := fun y =>
    ContinuousMap.congr_fun (liftC_injective heq) y
  congr 1; ext y; exact om_eq_on_sphere k hF hG hfg y

private noncomputable def omOp (k : Fin 3) (l : ℕ) (ξ : L2Shell) : L2Shell :=
  if h : ξ ∈ harmSub l then
    let hex : ∃ F, ∃ hFp : F ∈ polySpan l, ξ = liftC (toC F (polySpan_contDiff hFp)) :=
      (mem_polyL2_iff l ξ).mp (harmSub_le_polyL2 l h)
    let F := Classical.choose hex
    have hF : F ∈ polySpan l := (Classical.choose_spec hex).1
    liftC (toC (om k F) (om_contDiff k (polySpan_contDiff hF)))
  else 0

private lemma omOp_eq_of_rep (k : Fin 3) (l : ℕ) {ξ : L2Shell} (hξ : ξ ∈ harmSub l)
    {F : V3 → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hrep : ξ = liftC (toC F hF)) :
    omOp k l ξ = liftC (toC (om k F) (om_contDiff k hF)) := by
  simp only [omOp, hξ, ↓reduceDIte]
  let hex : ∃ G, ∃ hGp : G ∈ polySpan l, ξ = liftC (toC G (polySpan_contDiff hGp)) :=
    (mem_polyL2_iff l ξ).mp (harmSub_le_polyL2 l hξ)
  have hspec := Classical.choose_spec hex
  exact om_polyL2_eq k (polySpan_contDiff hspec.1) hF (hspec.2.symm.trans hrep)

private lemma omOp_mem (k : Fin 3) (l : ℕ) {ξ : L2Shell} (hξ : ξ ∈ harmSub l) :
    omOp k l ξ ∈ harmSub l := by
  obtain ⟨F, hFp, hrep⟩ := (mem_polyL2_iff l ξ).mp (harmSub_le_polyL2 l hξ)
  let hFc := polySpan_contDiff hFp
  rw [omOp_eq_of_rep k l hξ hFc hrep]
  have hmem_p : liftC (toC (om k F) (om_contDiff k hFc)) ∈ polyL2 l :=
    (mem_polyL2_iff l _).mpr ⟨om k F, polySpan_om l k hFp, rfl⟩
  cases l with
  | zero => exact hmem_p
  | succ l =>
    refine ⟨hmem_p, (Submodule.mem_orthogonal (polyL2 l) _).mpr fun w hw => ?_⟩
    obtain ⟨G, hGp, rfl⟩ := (mem_polyL2_iff l w).mp hw
    rw [real_inner_comm, om_skew_symmetric k hFc (polySpan_contDiff hGp), ← hrep]
    have hGw : liftC (toC (om k G) (om_contDiff k (polySpan_contDiff hGp))) ∈ polyL2 l :=
      (mem_polyL2_iff l _).mpr ⟨om k G, polySpan_om l k hGp, rfl⟩
    rw [real_inner_comm, (Submodule.mem_orthogonal (polyL2 l) ξ).mp hξ.2 _ hGw, neg_zero]

private lemma harmSub_eigenvalue (l : ℕ) {ξ : L2Shell} (hξ : ξ ∈ harmSub l)
    {F : V3 → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hrep : ξ = liftC (toC F hF)) :
    liftC (toC (sphereLaplacian F) (sphereLaplacian_contDiff hF)) =
      -(((l * (l + 1) : ℕ) : ℝ)) • ξ := by
  obtain ⟨P, hPp, hrepP⟩ := (mem_polyL2_iff l ξ).mp (harmSub_le_polyL2 l hξ)
  let hPc := polySpan_contDiff hPp
  have hlap_eq : liftC (toC (sphereLaplacian F) (sphereLaplacian_contDiff hF)) =
      liftC (toC (sphereLaplacian P) (sphereLaplacian_contDiff hPc)) := by
    have hfg : ∀ y : unitSphere, F y.1 = P y.1 := fun y =>
      ContinuousMap.congr_fun (liftC_injective (hrep.symm.trans hrepP)) y
    congr 1; ext y
    have := driftLaplacian_eq_on_sphere (X := 0) (fun _ => by simp) hF hPc hfg y
    simpa [driftLaplacian, toC] using this
  rw [hlap_eq]
  -- First show (Delta + l(l+1))(polyL2 l) <= polyL2 (l - 1) (and = 0 for l = 0)
  have hmod : ∀ {m : ℕ} {A : V3 → ℝ} (hAp : A ∈ polySpan m),
      let ζ := liftC (toC (sphereLaplacian A) (sphereLaplacian_contDiff (polySpan_contDiff hAp))) +
        ((m * (m + 1) : ℕ) : ℝ) • liftC (toC A (polySpan_contDiff hAp))
      (m = 0 → ζ = 0) ∧ (1 ≤ m → ζ ∈ polyL2 (m - 1)) := by
    intro m A hAp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hAp
    · rintro _ ⟨e, he, rfl⟩
      rcases lt_or_eq_of_le he with hlt | rfl
      · refine ⟨fun hm0 => by omega, fun hm1 => ?_⟩
        have h1 : monoV3 e ∈ polySpan (m - 1) := Submodule.subset_span ⟨e, by omega, rfl⟩
        have h2 : sphereLaplacian (monoV3 e) ∈ polySpan (m - 1) := by
          have : sphereLaplacian (monoV3 e) = ∑ k : Fin 3, om k (om k (monoV3 e)) :=
            funext (sphereLaplacian_eq_sum_om _)
          rw [this]
          exact Submodule.sum_mem _ fun k _ => polySpan_om _ k (polySpan_om _ k h1)
        exact Submodule.add_mem _ ((mem_polyL2_iff _ _).mpr ⟨_, h2, rfl⟩)
          (Submodule.smul_mem _ _ ((mem_polyL2_iff _ _).mpr ⟨_, h1, rfl⟩))
      · obtain ⟨G, hG0, hG1, hGeq⟩ := monoV3_laplacian_mod e
        refine ⟨fun h0 => ?_, fun h1 => ?_⟩
        · have heqC : toC (sphereLaplacian (monoV3 e))
              (sphereLaplacian_contDiff (monoV3_contDiff e)) +
              ((degMono e * (degMono e + 1) : ℕ) : ℝ) • toC (monoV3 e) (monoV3_contDiff e) = 0 := by
            ext y; simpa [toC, hG0 h0] using hGeq y
          rw [← map_smul, ← map_add, heqC, map_zero]
        · have hGp := hG1 h1
          have heqC : toC (sphereLaplacian (monoV3 e))
              (sphereLaplacian_contDiff (monoV3_contDiff e)) +
              ((degMono e * (degMono e + 1) : ℕ) : ℝ) • toC (monoV3 e) (monoV3_contDiff e) =
              toC G (polySpan_contDiff hGp) := by
            ext y; simpa [toC] using hGeq y
          rw [← map_smul, ← map_add, heqC]
          exact (mem_polyL2_iff _ _).mpr ⟨G, hGp, rfl⟩
    · dsimp only
      have h0 : liftC (toC (sphereLaplacian (0 : V3 → ℝ)) (sphereLaplacian_contDiff contDiff_const)) +
          ((m * (m + 1) : ℕ) : ℝ) • liftC (toC (0 : V3 → ℝ) contDiff_const) = 0 := by
        rw [← map_smul, ← map_add]
        convert map_zero liftC; ext y
        have h0c : sphereLaplacian (0 : V3 → ℝ) y.1 = 0 := by
          have hd := driftLaplacian_const (0 : V3 → V3) 0 y.1
          simp only [driftLaplacian, Pi.zero_apply, map_zero, zero_add] at hd
          exact hd
        simp [toC, h0c]
      rw [h0]; exact ⟨fun _ => rfl, fun _ => Submodule.zero_mem _⟩
    · intro U V hU hV ihU ihV
      have hUV : U + V ∈ polySpan m := Submodule.add_mem (polySpan m) hU hV
      have hsum : liftC (toC (sphereLaplacian (U + V))
            (sphereLaplacian_contDiff (polySpan_contDiff hUV))) +
          ((m * (m + 1) : ℕ) : ℝ) • liftC (toC (U + V) (polySpan_contDiff hUV)) =
          (liftC (toC (sphereLaplacian U) (sphereLaplacian_contDiff (polySpan_contDiff hU))) +
            ((m * (m + 1) : ℕ) : ℝ) • liftC (toC U (polySpan_contDiff hU))) +
          (liftC (toC (sphereLaplacian V) (sphereLaplacian_contDiff (polySpan_contDiff hV))) +
            ((m * (m + 1) : ℕ) : ℝ) • liftC (toC V (polySpan_contDiff hV))) := by
        simp only [← map_smul, ← map_add]; congr 1; ext y
        have := driftLaplacian_add (0 : V3 → V3) (polySpan_contDiff hU) (polySpan_contDiff hV) y.1
        simp only [driftLaplacian, Pi.zero_apply, map_zero, zero_add] at this
        simp [toC, this]; ring
      exact ⟨fun h0 => by rw [hsum, ihU.1 h0, ihV.1 h0, add_zero],
        fun h1 => by rw [hsum]; exact Submodule.add_mem _ (ihU.2 h1) (ihV.2 h1)⟩
    · intro c U hU ihU
      have hcU : c • U ∈ polySpan m := Submodule.smul_mem (polySpan m) c hU
      have hsm : liftC (toC (sphereLaplacian (c • U))
            (sphereLaplacian_contDiff (polySpan_contDiff hcU))) +
          ((m * (m + 1) : ℕ) : ℝ) • liftC (toC (c • U) (polySpan_contDiff hcU)) =
          c • (liftC (toC (sphereLaplacian U) (sphereLaplacian_contDiff (polySpan_contDiff hU))) +
            ((m * (m + 1) : ℕ) : ℝ) • liftC (toC U (polySpan_contDiff hU))) := by
        simp only [← map_smul, ← map_add]; congr 1; ext y
        have := driftLaplacian_smul (0 : V3 → V3) c (polySpan_contDiff hU) y.1
        simp only [driftLaplacian, Pi.zero_apply, map_zero, zero_add] at this
        simp [toC, this]; ring
      exact ⟨fun h0 => by rw [hsm, ihU.1 h0, smul_zero],
        fun h1 => by rw [hsm]; exact Submodule.smul_mem _ c (ihU.2 h1)⟩
  let ζ := liftC (toC (sphereLaplacian P) (sphereLaplacian_contDiff hPc)) +
    ((l * (l + 1) : ℕ) : ℝ) • liftC (toC P hPc)
  have hζ0 : ζ = 0 := by
    cases l with
    | zero => exact (hmod hPp).1 rfl
    | succ l =>
      have hζ_low : ζ ∈ polyL2 l := (hmod hPp).2 (Nat.succ_pos l)
      have hζ_orth : ζ ∈ (polyL2 l)ᗮ := by
        refine (Submodule.mem_orthogonal _ _).mpr ?_
        intro w hw
        obtain ⟨G, hGp, rfl⟩ := (mem_polyL2_iff l w).mp hw
        let hGc := polySpan_contDiff hGp
        dsimp only [ζ]
        rw [inner_add_right, inner_smul_right,
          real_inner_comm _ (liftC (toC G hGc)),
          laplacian_symm hPc hGc]
        have hlapG : liftC (toC (sphereLaplacian G) (sphereLaplacian_contDiff hGc)) ∈ polyL2 l := by
          have hGs : sphereLaplacian G ∈ polySpan l := by
            rw [funext (sphereLaplacian_eq_sum_om G)]
            have hsm : (∑ k : Fin 3, om k (om k G)) ∈ polySpan l :=
              Submodule.sum_mem (polySpan l) fun k _ => polySpan_om l k (polySpan_om l k hGp)
            convert hsm using 1; ext z; simp [Fin.sum_univ_three]
          exact (mem_polyL2_iff l _).mpr ⟨_, hGs, rfl⟩
        have ho1 := (Submodule.mem_orthogonal (polyL2 l) ξ).mp hξ.2 _ hlapG
        have ho2 := (Submodule.mem_orthogonal (polyL2 l) ξ).mp hξ.2 _ hw
        rw [hrepP] at ho1 ho2
        rw [real_inner_comm] at ho1; rw [ho1, ho2]; ring
      have : ⟪ζ, ζ⟫ = 0 := (Submodule.mem_orthogonal (polyL2 l) ζ).mp hζ_orth ζ hζ_low
      exact inner_self_eq_zero.mp this
  have hζ0' : liftC (toC (sphereLaplacian P) (sphereLaplacian_contDiff hPc)) +
      ((l * (l + 1) : ℕ) : ℝ) • ξ = 0 := by
    rw [hrepP]; exact hζ0
  rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hζ0'

private lemma omOp_add (k : Fin 3) (l : ℕ) {x y : L2Shell}
    (hx : x ∈ harmSub l) (hy : y ∈ harmSub l) :
    omOp k l (x + y) = omOp k l x + omOp k l y := by
  obtain ⟨F, hFp, rfl⟩ := (mem_polyL2_iff l x).mp (harmSub_le_polyL2 l hx)
  obtain ⟨G, hGp, rfl⟩ := (mem_polyL2_iff l y).mp (harmSub_le_polyL2 l hy)
  let hFc := polySpan_contDiff hFp; let hGc := polySpan_contDiff hGp
  rw [omOp_eq_of_rep k l (Submodule.add_mem _ hx hy) (hFc.add hGc) (by rw [← map_add]; rfl),
    omOp_eq_of_rep k l hx hFc rfl, omOp_eq_of_rep k l hy hGc rfl, ← map_add]
  congr 1; ext w; simp only [toC, om, ContinuousMap.coe_mk, ContinuousMap.add_apply]
  change fderiv ℝ (F + G) w.1 (omField k w.1) = _
  rw [fderiv_add (hFc.differentiable infty_ne_zero w.1) (hGc.differentiable infty_ne_zero w.1),
    add_apply]

private lemma omOp_smul (k : Fin 3) (l : ℕ) (c : ℝ) {x : L2Shell} (hx : x ∈ harmSub l) :
    omOp k l (c • x) = c • omOp k l x := by
  obtain ⟨F, hFp, rfl⟩ := (mem_polyL2_iff l x).mp (harmSub_le_polyL2 l hx)
  let hFc := polySpan_contDiff hFp
  rw [omOp_eq_of_rep k l (Submodule.smul_mem _ c hx) (contDiff_const.smul hFc)
      (by rw [← map_smul]; rfl),
    omOp_eq_of_rep k l hx hFc rfl, ← map_smul]
  congr 1; ext w; simp only [toC, om, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul]
  change fderiv ℝ (c • F) w.1 (omField k w.1) = _
  rw [fderiv_const_smul (hFc.differentiable infty_ne_zero w.1), smul_apply, smul_eq_mul]

private lemma omOp_skew (k : Fin 3) (l : ℕ) {x y : L2Shell}
    (hx : x ∈ harmSub l) (hy : y ∈ harmSub l) :
    ⟪omOp k l x, y⟫ = -⟪x, omOp k l y⟫ := by
  obtain ⟨F, hFp, rfl⟩ := (mem_polyL2_iff l x).mp (harmSub_le_polyL2 l hx)
  obtain ⟨G, hGp, rfl⟩ := (mem_polyL2_iff l y).mp (harmSub_le_polyL2 l hy)
  rw [omOp_eq_of_rep k l hx (polySpan_contDiff hFp) rfl,
    omOp_eq_of_rep k l hy (polySpan_contDiff hGp) rfl]
  exact om_skew_symmetric k (polySpan_contDiff hFp) (polySpan_contDiff hGp)

private lemma sum_norm_sq_omOp (l : ℕ) {ξ : L2Shell} (hξ : ξ ∈ harmSub l) :
    ∑ k : Fin 3, ‖omOp k l ξ‖ ^ 2 = ((l * (l + 1) : ℕ) : ℝ) * ‖ξ‖ ^ 2 := by
  obtain ⟨F, hFp, hrep⟩ := (mem_polyL2_iff l ξ).mp (harmSub_le_polyL2 l hξ)
  let hFc := polySpan_contDiff hFp
  have heig := harmSub_eigenvalue l hξ hFc hrep
  have hibp := laplacian_ibp hFc hFc
  have hibp' : ⟪-(((l * (l + 1) : ℕ) : ℝ) • ξ), ξ⟫ =
      -∑ k : Fin 3, ⟪liftC (toC (om k F) (om_contDiff k hFc)),
        liftC (toC (om k F) (om_contDiff k hFc))⟫ := by
    rw [← neg_smul, ← heig]; convert hibp using 2
  rw [inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq] at hibp'
  clear hibp; have hibp := hibp'
  have hsum : ∑ k : Fin 3, ‖omOp k l ξ‖ ^ 2 =
      ∑ k : Fin 3, ⟪liftC (toC (om k F) (om_contDiff k hFc)),
        liftC (toC (om k F) (om_contDiff k hFc))⟫ :=
    Finset.sum_congr rfl fun k _ => by
      rw [omOp_eq_of_rep k l hξ hFc hrep, real_inner_self_eq_norm_sq]
  rw [hsum]; simp only [conj_trivial] at hibp; linarith

/-- The exact Casimir second-order identity on H_l:
sum_{j, k} ||Omega_j Omega_k xi||^2 = (l(l + 1))^2 ||xi||^2. -/
private lemma casimir_iter_norm_sq (l : ℕ) : ∀ (m : ℕ) {ξ : L2Shell}, ξ ∈ harmSub l →
    ∑ α : Fin m → Fin 3,
      ‖(List.ofFn α).foldr (fun k acc => omOp k l acc) ξ‖ ^ 2 =
      (((l * (l + 1) : ℕ) : ℝ) ^ m) * ‖ξ‖ ^ 2 := by
  intro m
  induction m with
  | zero => intro ξ _; simp
  | succ m ih =>
    intro ξ hξ
    have hmem_list : ∀ (w : List (Fin 3)), w.foldr (fun k acc => omOp k l acc) ξ ∈ harmSub l := by
      intro w; induction w with
      | nil => exact hξ
      | cons k w ihw => exact omOp_mem k l ihw
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 3)).sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ k : Fin 3, ∀ β : Fin m → Fin 3,
        ‖(List.ofFn ((Fin.consEquiv (fun _ : Fin (m + 1) => Fin 3)) (k, β))).foldr
          (fun j acc => omOp j l acc) ξ‖ ^ 2 =
        ‖omOp k l ((List.ofFn β).foldr (fun j acc => omOp j l acc) ξ)‖ ^ 2 := by
      intro k β; change ‖(List.ofFn (Fin.cons k β)).foldr _ ξ‖ ^ 2 = _
      rw [List.ofFn_succ]; simp [Fin.cons_zero, Fin.cons_succ]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    simp_rw [fun β : Fin m → Fin 3 => sum_norm_sq_omOp l (hmem_list (List.ofFn β)),
      ← Finset.mul_sum, ih hξ, pow_succ]
    ring

private noncomputable def iterOm (l : ℕ) (α : List (Fin 3)) (ξ : L2Shell) : L2Shell :=
  α.foldr (fun k acc => omOp k l acc) ξ

private lemma iterOm_mem (l : ℕ) (α : List (Fin 3)) {ξ : L2Shell} (hξ : ξ ∈ harmSub l) :
    iterOm l α ξ ∈ harmSub l := by
  induction α with
  | nil => exact hξ
  | cons k α ih => exact omOp_mem k l ih

private lemma iterOm_norm_le (l : ℕ) (α : List (Fin 3)) {ξ : L2Shell} (hξ : ξ ∈ harmSub l) :
    ‖iterOm l α ξ‖ ≤ ((l + 1 : ℕ) : ℝ) ^ α.length * ‖ξ‖ := by
  induction α with
  | nil => simp [iterOm]
  | cons k α ih =>
    have h1 : ‖omOp k l (iterOm l α ξ)‖ ^ 2 ≤ ((l + 1 : ℕ) : ℝ) ^ 2 * ‖iterOm l α ξ‖ ^ 2 := by
      have hle : ‖omOp k l (iterOm l α ξ)‖ ^ 2 ≤ ∑ j : Fin 3, ‖omOp j l (iterOm l α ξ)‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin 3 => ‖omOp j l (iterOm l α ξ)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      rw [sum_norm_sq_omOp l (iterOm_mem l α hξ)] at hle
      have hll : ((l * (l + 1) : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
      exact hle.trans (mul_le_mul_of_nonneg_right hll (sq_nonneg _))
    have h2 : ‖omOp k l (iterOm l α ξ)‖ ≤ ((l + 1 : ℕ) : ℝ) * ‖iterOm l α ξ‖ := by
      rw [← mul_pow] at h1
      exact le_of_sq_le_sq h1 (by positivity)
    calc ‖iterOm l (k :: α) ξ‖ ≤ ((l + 1 : ℕ) : ℝ) * ‖iterOm l α ξ‖ := h2
      _ ≤ ((l + 1 : ℕ) : ℝ) * (((l + 1 : ℕ) : ℝ) ^ α.length * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((l + 1 : ℕ) : ℝ) ^ (k :: α).length * ‖ξ‖ := by simp [pow_succ]; ring

private lemma iterOm_rep (l : ℕ) (α : List (Fin 3)) {ξ : L2Shell} (hξ : ξ ∈ harmSub l)
    {F : V3 → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hrep : ξ = liftC (toC F hF)) :
    ∃ G : V3 → ℝ, ∃ hG : ContDiff ℝ (⊤ : ℕ∞) G,
      G = α.foldr om F ∧
      iterOm l α ξ = liftC (toC G hG) := by
  induction α with
  | nil => exact ⟨F, hF, rfl, hrep⟩
  | cons k α ih =>
    obtain ⟨G, hGc, hGeq, hGrep⟩ := ih
    refine ⟨om k G, om_contDiff k hGc, by simp [hGeq], ?_⟩
    exact omOp_eq_of_rep k l (iterOm_mem l α hξ) hGc hGrep

/-- O(3)-invariant pointwise sup-norm bound on H_l. -/
private noncomputable def evalHarm (l : ℕ) (y : unitSphere) (ξ : ↥(harmSub l)) : ℝ :=
  let hex : ∃ F, ∃ hFp : F ∈ polySpan l, ξ.1 = liftC (toC F (polySpan_contDiff hFp)) :=
    (mem_polyL2_iff l ξ.1).mp (harmSub_le_polyL2 l ξ.2)
  Classical.choose hex y.1

private lemma evalHarm_eq {l : ℕ} (y : unitSphere) (ξ : ↥(harmSub l))
    {F : V3 → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hrep : ξ.1 = liftC (toC F hF)) :
    evalHarm l y ξ = F y.1 := by
  let hex : ∃ G, ∃ hGp : G ∈ polySpan l, ξ.1 = liftC (toC G (polySpan_contDiff hGp)) :=
    (mem_polyL2_iff l ξ.1).mp (harmSub_le_polyL2 l ξ.2)
  have hspec := Classical.choose_spec hex
  exact ContinuousMap.congr_fun (liftC_injective (hspec.2.symm.trans hrep)) y

private noncomputable def evalHarmLM (l : ℕ) (w : unitSphere) : ↥(harmSub l) →ₗ[ℝ] ℝ where
  toFun := evalHarm l w
  map_add' u₁ u₂ := by
    obtain ⟨F₁, hF₁, h₁⟩ := (mem_polyL2_iff l u₁.1).mp (harmSub_le_polyL2 l u₁.2)
    obtain ⟨F₂, hF₂, h₂⟩ := (mem_polyL2_iff l u₂.1).mp (harmSub_le_polyL2 l u₂.2)
    rw [evalHarm_eq w (u₁ + u₂) ((polySpan_contDiff hF₁).add (polySpan_contDiff hF₂))
        (by change u₁.1 + u₂.1 = _; rw [h₁, h₂, ← map_add]; rfl),
      evalHarm_eq w u₁ (polySpan_contDiff hF₁) h₁,
      evalHarm_eq w u₂ (polySpan_contDiff hF₂) h₂]
  map_smul' c u := by
    obtain ⟨F, hF, hu⟩ := (mem_polyL2_iff l u.1).mp (harmSub_le_polyL2 l u.2)
    rw [evalHarm_eq w (c • u) (contDiff_const.smul (polySpan_contDiff hF))
        (by change c • u.1 = _; rw [hu, ← map_smul]; rfl),
      evalHarm_eq w u (polySpan_contDiff hF) hu]
    simp

private lemma inner_liftC_isometry (R : V3 ≃ₗᵢ[ℝ] V3) (F G : V3 → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ⟪liftC (toC (F ∘ R) (hF.comp R.contDiff)), liftC (toC (G ∘ R) (hG.comp R.contDiff))⟫ =
      ⟪liftC (toC F hF), liftC (toC G hG)⟫ := by
  rw [inner_liftC, inner_liftC]
  have hfn : (fun z => radLift (toC (F ∘ R) (hF.comp R.contDiff)) z *
        radLift (toC (G ∘ R) (hG.comp R.contDiff)) z) =ᵐ[shellMu]
      fun z => (fun u => radLift (toC F hF) u * radLift (toC G hG) u) (R z) := by
    filter_upwards [ae_restrict_mem isOpen_shell.measurableSet] with z hz
    have hrz : R z ≠ 0 := by
      rw [← norm_ne_zero_iff, R.norm_map]; exact norm_ne_zero_iff.mpr (shell_nonzero hz)
    simp [radLift, shell_nonzero hz, hrz, toC, R.norm_map, map_smul]
  rw [integral_congr_ae hfn]
  exact (measurePreserving_shellMu R).integral_comp R.toHomeomorph.measurableEmbedding
    (fun u : V3 => radLift (toC F hF) u * radLift (toC G hG) u)

private lemma harmSub_comp_isometry_mem (l : ℕ) (R : V3 ≃ₗᵢ[ℝ] V3) {u : L2Shell}
    (hu : u ∈ harmSub l) {F : V3 → ℝ} (hFp : F ∈ polySpan l)
    (hrep : u = liftC (toC F (polySpan_contDiff hFp))) :
    liftC (toC (F ∘ R) (polySpan_contDiff
      (polySpan_comp_linear R.toLinearEquiv.toLinearMap hFp))) ∈ harmSub l := by
  have hFRp : F ∘ R ∈ polySpan l := polySpan_comp_linear R.toLinearEquiv.toLinearMap hFp
  rcases l with _ | m
  · exact (mem_polyL2_iff 0 _).mpr ⟨F ∘ R, hFRp, rfl⟩
  · refine ⟨(mem_polyL2_iff (m + 1) _).mpr ⟨F ∘ R, hFRp, rfl⟩,
      (Submodule.mem_orthogonal (polyL2 m) _).mpr fun v hv => ?_⟩
    obtain ⟨G, hGp, rfl⟩ := (mem_polyL2_iff m v).mp hv
    have hGRp : G ∘ R.symm ∈ polySpan m :=
      polySpan_comp_linear R.symm.toLinearEquiv.toLinearMap hGp
    have hGeq : toC G (polySpan_contDiff hGp) =
        toC ((G ∘ R.symm) ∘ R) ((polySpan_contDiff hGRp).comp R.contDiff) := by
      ext q; simp [toC]
    have hF_c : toC (F ∘ R) (polySpan_contDiff hFRp) =
        toC (F ∘ R) ((polySpan_contDiff hFp).comp R.contDiff) := rfl
    have hir := inner_liftC_isometry R (G ∘ R.symm) F (polySpan_contDiff hGRp) (polySpan_contDiff hFp)
    have hu_o := (Submodule.mem_orthogonal (polyL2 m) u).mp hu.2 _
      ((mem_polyL2_iff m _).mpr ⟨G ∘ R.symm, hGRp, rfl⟩)
    rw [hGeq, hF_c, hir, ← hrep]
    exact hu_o

private noncomputable def harmSubRotVal (l : ℕ) (R : V3 ≃ₗᵢ[ℝ] V3) (u : ↥(harmSub l)) : L2Shell :=
  let hex : ∃ F, ∃ hFp : F ∈ polySpan l, u.1 = liftC (toC F (polySpan_contDiff hFp)) :=
    (mem_polyL2_iff l u.1).mp (harmSub_le_polyL2 l u.2)
  liftC (toC (Classical.choose hex ∘ R)
    (polySpan_contDiff (polySpan_comp_linear R.toLinearEquiv.toLinearMap
      (Classical.choose_spec hex).1)))

private lemma harmSubRotVal_eq (l : ℕ) (R : V3 ≃ₗᵢ[ℝ] V3) (u : ↥(harmSub l))
    (G : V3 → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hu : u.1 = liftC (toC G hG)) :
    harmSubRotVal l R u = liftC (toC (G ∘ R) (hG.comp R.contDiff)) := by
  let hex : ∃ F, ∃ hFp : F ∈ polySpan l, u.1 = liftC (toC F (polySpan_contDiff hFp)) :=
    (mem_polyL2_iff l u.1).mp (harmSub_le_polyL2 l u.2)
  change liftC (toC (Classical.choose hex ∘ R) _) = liftC (toC (G ∘ R) _)
  congr 1; ext q; simp only [toC, Function.comp_apply, ContinuousMap.coe_mk]
  exact ContinuousMap.congr_fun
    (liftC_injective ((Classical.choose_spec hex).2.symm.trans hu))
    ⟨R q.1, by rw [mem_unitSphere_iff, R.norm_map, unitSphere_norm]⟩

private lemma harmSubRotVal_mem (l : ℕ) (R : V3 ≃ₗᵢ[ℝ] V3) (u : ↥(harmSub l)) :
    harmSubRotVal l R u ∈ harmSub l := by
  let hex : ∃ F, ∃ hFp : F ∈ polySpan l, u.1 = liftC (toC F (polySpan_contDiff hFp)) :=
    (mem_polyL2_iff l u.1).mp (harmSub_le_polyL2 l u.2)
  exact harmSub_comp_isometry_mem l R u.2 (Classical.choose_spec hex).1
    (Classical.choose_spec hex).2

private lemma harmSub_sum_sq_isometry (l : ℕ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ ↥(harmSub l))) ℝ ↥(harmSub l))
    (R : V3 ≃ₗᵢ[ℝ] V3) (w : unitSphere) :
    ∑ j : Fin (Module.finrank ℝ ↥(harmSub l)),
      (evalHarm l ⟨R w.1, by rw [mem_unitSphere_iff, R.norm_map, unitSphere_norm]⟩ (b j)) ^ 2 =
    ∑ j : Fin (Module.finrank ℝ ↥(harmSub l)), (evalHarm l w (b j)) ^ 2 := by
  let d := Module.finrank ℝ ↥(harmSub l)
  let rotH : ↥(harmSub l) →ₗᵢ[ℝ] ↥(harmSub l) :=
    { toFun := fun u => ⟨harmSubRotVal l R u, harmSubRotVal_mem l R u⟩
      map_add' := fun u₁ u₂ => by
        apply Subtype.ext
        obtain ⟨F₁, hF₁, h₁⟩ := (mem_polyL2_iff l u₁.1).mp (harmSub_le_polyL2 l u₁.2)
        obtain ⟨F₂, hF₂, h₂⟩ := (mem_polyL2_iff l u₂.1).mp (harmSub_le_polyL2 l u₂.2)
        change harmSubRotVal l R (u₁ + u₂) = harmSubRotVal l R u₁ + harmSubRotVal l R u₂
        rw [harmSubRotVal_eq l R (u₁ + u₂) (F₁ + F₂)
            ((polySpan_contDiff hF₁).add (polySpan_contDiff hF₂))
            (by change u₁.1 + u₂.1 = _; rw [h₁, h₂, ← map_add]; rfl),
          harmSubRotVal_eq l R u₁ F₁ (polySpan_contDiff hF₁) h₁,
          harmSubRotVal_eq l R u₂ F₂ (polySpan_contDiff hF₂) h₂, ← map_add]; rfl
      map_smul' := fun c u => by
        apply Subtype.ext
        obtain ⟨F, hF, hu⟩ := (mem_polyL2_iff l u.1).mp (harmSub_le_polyL2 l u.2)
        change harmSubRotVal l R (c • u) = c • harmSubRotVal l R u
        rw [harmSubRotVal_eq l R (c • u) (c • F)
            (contDiff_const.smul (polySpan_contDiff hF))
            (by change c • u.1 = _; rw [hu, ← map_smul]; rfl),
          harmSubRotVal_eq l R u F (polySpan_contDiff hF) hu, ← map_smul]; rfl
      norm_map' := fun u => by
        obtain ⟨F, hF, hu⟩ := (mem_polyL2_iff l u.1).mp (harmSub_le_polyL2 l u.2)
        change ‖harmSubRotVal l R u‖ = ‖u.1‖
        rw [harmSubRotVal_eq l R u F (polySpan_contDiff hF) hu]
        have hsq : ‖liftC (toC (F ∘ R) ((polySpan_contDiff hF).comp R.contDiff))‖ ^ 2 =
            ‖u.1‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq,
            inner_liftC_isometry R F F (polySpan_contDiff hF) (polySpan_contDiff hF),
            real_inner_self_eq_norm_sq, ← hu]
        nlinarith [norm_nonneg u.1,
          norm_nonneg (liftC (toC (F ∘ R) ((polySpan_contDiff hF).comp R.contDiff)))] }
  have heval_rot : ∀ u : ↥(harmSub l), evalHarm l w (rotH u) =
      evalHarm l ⟨R w.1, by rw [mem_unitSphere_iff, R.norm_map, unitSphere_norm]⟩ u := by
    intro u
    obtain ⟨F, hF, hu⟩ := (mem_polyL2_iff l u.1).mp (harmSub_le_polyL2 l u.2)
    have hru : (rotH u).1 = liftC (toC (F ∘ R) ((polySpan_contDiff hF).comp R.contDiff)) :=
      harmSubRotVal_eq l R u F (polySpan_contDiff hF) hu
    rw [evalHarm_eq w (rotH u) ((polySpan_contDiff hF).comp R.contDiff) hru,
      evalHarm_eq _ u (polySpan_contDiff hF) hu]; rfl
  let rotEquiv : ↥(harmSub l) ≃ₗᵢ[ℝ] ↥(harmSub l) :=
    LinearIsometryEquiv.ofSurjective rotH
      (LinearMap.injective_iff_surjective.mp rotH.injective)
  let b' : OrthonormalBasis (Fin d) ℝ ↥(harmSub l) := b.map rotEquiv
  let evL : ↥(harmSub l) →ₗ[ℝ] ℝ := evalHarmLM l w
  let rVec : ↥(harmSub l) := ∑ j : Fin d, evL (b j) • b j
  have hrVec : ∀ u : ↥(harmSub l), ⟪rVec, u⟫ = evL u := by
    intro u
    conv_rhs => rw [← b.sum_repr u]
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ⟪evL (b j) • b j, u⟫ = evL (b j) * ⟪b j, u⟫ :=
      real_inner_smul_left (b j) u (evL (b j))
    have h2 : evL ((b.repr u) j • b j) = ⟪b j, u⟫ * evL (b j) := by
      rw [LinearMap.map_smul, b.repr_apply_apply, smul_eq_mul]
    rw [h1, h2, mul_comm]
  have hnorm_b : ∀ (ob : OrthonormalBasis (Fin d) ℝ ↥(harmSub l)),
      ∑ j : Fin d, (evL (ob j)) ^ 2 = ‖rVec‖ ^ 2 := by
    intro ob
    have hpy : ∑ j : Fin d, ‖⟪ob j, rVec⟫‖ ^ 2 = ‖rVec‖ ^ 2 :=
      ob.sum_sq_norm_inner_right rVec
    rw [← hpy]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm rVec (ob j), hrVec (ob j), Real.norm_eq_abs, sq_abs]
  have h1 : ∑ j : Fin d, (evalHarm l w (b j)) ^ 2 = ‖rVec‖ ^ 2 := hnorm_b b
  have h2 := hnorm_b b'
  have h3 : ∑ j : Fin d, (evL (b' j)) ^ 2 =
      ∑ j : Fin d, (evalHarm l ⟨R w.1, by rw [mem_unitSphere_iff, R.norm_map, unitSphere_norm]⟩
        (b j)) ^ 2 := Finset.sum_congr rfl fun j _ => by
    have hbj : evL (b' j) = evalHarm l w (rotH (b j)) := rfl
    rw [hbj, heval_rot]
  linarith

private lemma harmSub_sup_bound (l : ℕ) (ξ : ↥(harmSub l)) (y : unitSphere) :
    |evalHarm l y ξ| ≤
      (shellMu.real Set.univ)⁻¹.sqrt * ((l + 1 : ℕ) : ℝ) ^ 2 * ‖ξ.1‖ := by
  let d := Module.finrank ℝ ↥(harmSub l)
  let b := stdOrthonormalBasis ℝ ↥(harmSub l)
  have hO3_inv : ∀ (R : V3 ≃ₗᵢ[ℝ] V3) (w : unitSphere),
      ∑ j : Fin d, (evalHarm l ⟨R w.1, by rw [mem_unitSphere_iff, R.norm_map, unitSphere_norm]⟩
        (b j)) ^ 2 = ∑ j : Fin d, (evalHarm l w (b j)) ^ 2 :=
    harmSub_sum_sq_isometry l b
  -- Householder reflection shows O(3) acts transitively on S^2
  have hconst : ∀ w : unitSphere,
      ∑ j : Fin d, (evalHarm l w (b j)) ^ 2 = ∑ j : Fin d, (evalHarm l y (b j)) ^ 2 := by
    intro w
    by_cases hwy : w = y
    · rw [hwy]
    · let u : V3 := y.1 - w.1
      have hu_ne : u ≠ 0 := sub_ne_zero.mpr fun h => hwy (Subtype.ext h.symm)
      have husq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
      let f : V3 → V3 := fun z => z - (2 / ‖u‖ ^ 2 * ⟪u, z⟫) • u
      have hf_norm : ∀ z, ‖f z‖ = ‖z‖ := by
        intro z
        have hsq : ‖f z‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right,
            mul_pow, sq_abs,
            show ⟪z, u⟫ = ⟪u, z⟫ from real_inner_comm u z]
          have : ‖u‖ ^ 2 ≠ 0 := husq.ne'
          field_simp; ring
        nlinarith [norm_nonneg (f z), norm_nonneg z]
      have hf_inv : ∀ z, f (f z) = z := by
        intro z
        dsimp only [f]
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, sub_sub, ← add_smul]
        have : 2 / ‖u‖ ^ 2 * ⟪u, z⟫ +
            2 / ‖u‖ ^ 2 * (⟪u, z⟫ - 2 / ‖u‖ ^ 2 * ⟪u, z⟫ * ‖u‖ ^ 2) = 0 := by
          have : ‖u‖ ^ 2 ≠ 0 := husq.ne'; field_simp; ring
        rw [this, zero_smul, sub_zero]
      let R : V3 ≃ₗᵢ[ℝ] V3 :=
        { toFun := f
          invFun := f
          map_add' := fun x₁ x₂ => by dsimp [f]; rw [inner_add_right, mul_add, add_smul]; abel
          map_smul' := fun c x => by dsimp [f]; rw [inner_smul_right]; simp [smul_sub, smul_smul]; ring_nf
          left_inv := hf_inv
          right_inv := hf_inv
          norm_map' := hf_norm }
      have hRy : R y.1 = w.1 := by
        change y.1 - (2 / ‖u‖ ^ 2 * ⟪u, y.1⟫) • u = w.1
        have hu_norm : ‖u‖ ^ 2 = 2 * ⟪u, y.1⟫ := by
          dsimp only [u]
          rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
            unitSphere_norm y, unitSphere_norm w, real_inner_comm w.1 y.1]; ring
        have hcoef : 2 / ‖u‖ ^ 2 * ⟪u, y.1⟫ = 1 := by
          have : ‖u‖ ^ 2 ≠ 0 := husq.ne'; field_simp; linarith
        rw [hcoef, one_smul]; dsimp [u]; abel
      have hinv := hO3_inv R y
      have hsub_eq : (⟨R y.1, by rw [mem_unitSphere_iff, R.norm_map, unitSphere_norm]⟩ : unitSphere) = w :=
        Subtype.ext hRy
      rwa [hsub_eq] at hinv
  -- Integrate over shell to get sum_j (evalHarm l y (b j))^2 = d / shellMu.real univ
  have hsum_val : shellMu.real Set.univ * (∑ j : Fin d, (evalHarm l y (b j)) ^ 2) = (d : ℝ) := by
    have hj_int : ∀ j : Fin d, ∫ z, (radLift (fun w => evalHarm l w (b j)) z) ^ 2 ∂shellMu = 1 := by
      intro j
      obtain ⟨F, hFp, hrep⟩ := (mem_polyL2_iff l (b j).1).mp (harmSub_le_polyL2 l (b j).2)
      have h1 : ‖(b j).1‖ ^ 2 = 1 := by
        change ‖b j‖ ^ 2 = 1; rw [b.orthonormal.1 j, one_pow]
      rw [← real_inner_self_eq_norm_sq, hrep, inner_liftC] at h1
      rw [← h1]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem isOpen_shell.measurableSet] with z hz
      simp only [radLift, shell_nonzero hz, ↓reduceDIte, sq,
        evalHarm_eq _ (b j) (polySpan_contDiff hFp) hrep, toC, ContinuousMap.coe_mk]
    have hj_ing : ∀ j : Fin d,
        Integrable (fun z => (radLift (fun w => evalHarm l w (b j)) z) ^ 2) shellMu := by
      intro j
      obtain ⟨F, hFp, hrep⟩ := (mem_polyL2_iff l (b j).1).mp (harmSub_le_polyL2 l (b j).2)
      have hfn : (fun z => (radLift (fun w => evalHarm l w (b j)) z) ^ 2) =ᵐ[shellMu]
          fun z => radLift (toC F (polySpan_contDiff hFp)) z *
            radLift (toC F (polySpan_contDiff hFp)) z := by
        filter_upwards [ae_restrict_mem isOpen_shell.measurableSet] with z hz
        simp [radLift, shell_nonzero hz, sq, evalHarm_eq _ (b j) (polySpan_contDiff hFp) hrep, toC]
      exact ((memLp_radLift (toC F (polySpan_contDiff hFp)).continuous).integrable_mul
        (memLp_radLift (toC F (polySpan_contDiff hFp)).continuous)).congr hfn.symm
    calc shellMu.real Set.univ * (∑ j : Fin d, (evalHarm l y (b j)) ^ 2)
        = ∫ _z, (∑ j : Fin d, (evalHarm l y (b j)) ^ 2) ∂shellMu := by
            rw [integral_const, smul_eq_mul]
      _ = ∫ z, (∑ j : Fin d, (radLift (fun w => evalHarm l w (b j)) z) ^ 2) ∂shellMu := by
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_mem isOpen_shell.measurableSet] with z hz
            simp only [radLift, shell_nonzero hz, ↓reduceDIte]
            exact (hconst _).symm
      _ = ∑ j : Fin d, ∫ z, (radLift (fun w => evalHarm l w (b j)) z) ^ 2 ∂shellMu :=
            integral_finsetSum _ fun j _ => hj_ing j
      _ = (d : ℝ) := by simp [hj_int]
  -- Cauchy-Schwarz on ξ = sum_j <b j, ξ> b j
  have hexp : evalHarm l y ξ = ∑ j : Fin d, ⟪b j, ξ⟫ * evalHarm l y (b j) := by
    let evY : ↥(harmSub l) →ₗ[ℝ] ℝ := evalHarmLM l y
    change evY ξ = _
    conv_lhs => rw [← b.sum_repr ξ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.map_smul, b.repr_apply_apply, smul_eq_mul]; rfl
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin d => ⟪b j, ξ⟫) (fun j : Fin d => evalHarm l y (b j))
  have hparseval : ∑ j : Fin d, ⟪b j, ξ⟫ ^ 2 = ‖ξ.1‖ ^ 2 := by
    have hpy : ∑ j : Fin d, ‖⟪b j, ξ⟫‖ ^ 2 = ‖ξ‖ ^ 2 := b.sum_sq_norm_inner_right ξ
    change ∑ j : Fin d, ⟪b j, ξ⟫ ^ 2 = ‖ξ‖ ^ 2
    rw [← hpy]
    exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  have hd_le : (d : ℝ) ≤ ((l + 1 : ℕ) : ℝ) ^ 4 := by
    have h3 : (d : ℝ) ≤ ((l + 1 : ℕ) : ℝ) ^ 3 := by exact_mod_cast harmSub_finrank_le l
    have h1 : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos l
    calc (d : ℝ) ≤ ((l + 1 : ℕ) : ℝ) ^ 3 * 1 := by linarith
      _ ≤ ((l + 1 : ℕ) : ℝ) ^ 3 * ((l + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((l + 1 : ℕ) : ℝ) ^ 4 := by ring
  have hvol_pos : 0 < shellMu.real Set.univ := shellMu_pos_fin.1
  have hsq_le : (evalHarm l y ξ) ^ 2 ≤
      ((shellMu.real Set.univ)⁻¹.sqrt * ((l + 1 : ℕ) : ℝ) ^ 2 * ‖ξ.1‖) ^ 2 := by
    rw [hexp]
    have hker_eq : ∑ j : Fin d, (evalHarm l y (b j)) ^ 2 = (shellMu.real Set.univ)⁻¹ * (d : ℝ) := by
      have : shellMu.real Set.univ ≠ 0 := hvol_pos.ne'; field_simp; linarith
    calc (∑ j : Fin d, ⟪b j, ξ⟫ * evalHarm l y (b j)) ^ 2
        ≤ (‖ξ.1‖ ^ 2) * ((shellMu.real Set.univ)⁻¹ * (d : ℝ)) := by
            rwa [hparseval, hker_eq] at hcs
      _ ≤ (‖ξ.1‖ ^ 2) * ((shellMu.real Set.univ)⁻¹ * ((l + 1 : ℕ) : ℝ) ^ 4) := by gcongr
      _ = ((shellMu.real Set.univ)⁻¹.sqrt * ((l + 1 : ℕ) : ℝ) ^ 2 * ‖ξ.1‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (inv_nonneg.mpr hvol_pos.le)]; ring
  exact abs_le_of_sq_le_sq hsq_le (by positivity)

/-- Stone-Weierstrass density of polynomials: the spherical Hilbert space H = closure(range liftC)
equals closure(union_L polyL2 L), so every xi in H expands orthogonally as sum_l projHarm l xi. -/
private noncomputable def sphH : Submodule ℝ L2Shell :=
  (LinearMap.range liftC).topologicalClosure

private instance : CompleteSpace ↥sphH := (LinearMap.range liftC).isClosed_topologicalClosure.completeSpace_coe

private lemma polyL2_le_sphH (l : ℕ) : polyL2 l ≤ sphH := by
  intro ξ hξ
  obtain ⟨F, hFp, rfl⟩ := (mem_polyL2_iff l ξ).mp hξ
  exact Submodule.le_topologicalClosure _ ⟨_, rfl⟩

private lemma harmSub_le_sphH (l : ℕ) : harmSub l ≤ sphH :=
  (harmSub_le_polyL2 l).trans (polyL2_le_sphH l)

private lemma dense_poly_in_sphH (ξ : L2Shell) (hξ : ξ ∈ sphH) :
    Tendsto (fun L : ℕ => ∑ l ∈ Finset.range (L + 1), projHarm l ξ) atTop (𝓝 ξ) := by
  -- Build polynomial subalgebra of C(unitSphere, R) separating points
  let polyAlg : Subalgebra ℝ C(unitSphere, ℝ) :=
    { carrier := {f : C(unitSphere, ℝ) | ∃ l : ℕ, ∃ F, ∃ hFp : F ∈ polySpan l, f = toC F (polySpan_contDiff hFp)}
      mul_mem' := by
        rintro _ _ ⟨l₁, F₁, hF₁, rfl⟩ ⟨l₂, F₂, hF₂, rfl⟩
        -- polySpan closed under multiplication
        have hmul : ∃ H ∈ polySpan (l₁ + l₂), ∀ z, H z = F₁ z * F₂ z := by
          refine Submodule.span_induction
            (p := fun A _ => ∃ H ∈ polySpan (l₁ + l₂), ∀ z, H z = A z * F₂ z)
            ?_ ⟨0, Submodule.zero_mem _, fun _ => by simp⟩ ?_ ?_ hF₁
          · rintro _ ⟨m₁, hm₁, rfl⟩
            refine Submodule.span_induction
              (p := fun B _ => ∃ H ∈ polySpan (l₁ + l₂), ∀ z, H z = monoV3 m₁ z * B z)
              ?_ ⟨0, Submodule.zero_mem _, fun _ => by simp⟩ ?_ ?_ hF₂
            · rintro _ ⟨m₂, hm₂, rfl⟩
              refine ⟨monoV3 (m₁ + m₂), Submodule.subset_span ⟨m₁ + m₂, ?_, rfl⟩,
                fun z => by simp [monoV3, pow_add]; ring⟩
              simp only [degMono, Pi.add_apply] at hm₁ hm₂ ⊢; omega
            · rintro U V _ _ ⟨H₁, hH₁, he₁⟩ ⟨H₂, hH₂, he₂⟩
              exact ⟨H₁ + H₂, Submodule.add_mem _ hH₁ hH₂,
                fun z => by simp [he₁ z, he₂ z, mul_add]⟩
            · rintro c U _ ⟨H₁, hH₁, he₁⟩
              exact ⟨c • H₁, Submodule.smul_mem _ c hH₁, fun z => by simp [he₁ z]; ring⟩
          · rintro U V _ _ ⟨H₁, hH₁, he₁⟩ ⟨H₂, hH₂, he₂⟩
            exact ⟨H₁ + H₂, Submodule.add_mem _ hH₁ hH₂, fun z => by simp [he₁ z, he₂ z, add_mul]⟩
          · rintro c U _ ⟨H₁, hH₁, he₁⟩
            exact ⟨c • H₁, Submodule.smul_mem _ c hH₁, fun z => by simp [he₁ z]; ring⟩
        obtain ⟨H, hHp, hHeq⟩ := hmul
        exact ⟨l₁ + l₂, H, hHp, by ext y; simp [toC, hHeq y.1]⟩
      one_mem' := ⟨0, monoV3 0, Submodule.subset_span ⟨0, by simp [degMono], rfl⟩,
        by ext y; simp [toC, monoV3]⟩
      add_mem' := by
        rintro _ _ ⟨l₁, F₁, hF₁, rfl⟩ ⟨l₂, F₂, hF₂, rfl⟩
        exact ⟨max l₁ l₂, F₁ + F₂,
          Submodule.add_mem _ (polySpan_mono (le_max_left _ _) hF₁)
            (polySpan_mono (le_max_right _ _) hF₂), by ext y; rfl⟩
      zero_mem' := ⟨0, 0, Submodule.zero_mem _, by ext y; rfl⟩
      algebraMap_mem' := fun c =>
        ⟨0, c • monoV3 0, Submodule.smul_mem _ c
          (Submodule.subset_span ⟨0, by simp [degMono], rfl⟩),
          by ext y; simp [toC, monoV3]⟩ }
  have hsep : polyAlg.SeparatesPoints := by
    intro y₁ y₂ hne
    have hex : ∃ i : Fin 3, y₁.1 i ≠ y₂.1 i := by
      by_contra hall; push Not at hall; exact hne (Subtype.ext (by ext i; exact hall i))
    obtain ⟨i, hi⟩ := hex
    have h1 : monoV3 0 ∈ polySpan 0 := Submodule.subset_span ⟨0, by simp [degMono], rfl⟩
    have hci : (fun z : V3 => z i * monoV3 0 z) ∈ polySpan 1 := polySpan_mul_coord i h1
    refine ⟨toC _ (polySpan_contDiff hci),
      ⟨toC _ (polySpan_contDiff hci),
        show toC _ (polySpan_contDiff hci) ∈ polyAlg from ⟨1, _, hci, rfl⟩, rfl⟩, ?_⟩
    simpa [toC, monoV3] using hi
  have hsw := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints polyAlg hsep
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ζ, ⟨f, rfl⟩, hζ_close⟩ := Metric.mem_closure_iff.mp hξ (ε / 2) (half_pos hε)
  let cVol : ℝ := Real.sqrt (shellMu.real Set.univ) + 1
  have hcVol : 0 < cVol := by positivity
  have hf_cl : f ∈ polyAlg.topologicalClosure := hsw.symm ▸ Algebra.mem_top
  obtain ⟨p, ⟨L₀, F, hFp, rfl⟩, hfp⟩ := Metric.mem_closure_iff.mp hf_cl (ε / (2 * cVol))
    (div_pos hε (by positivity))
  have hp_mem : liftC (toC F (polySpan_contDiff hFp)) ∈ polyL2 L₀ :=
    (mem_polyL2_iff L₀ _).mpr ⟨F, hFp, rfl⟩
  have hξp : ‖ξ - liftC (toC F (polySpan_contDiff hFp))‖ < ε := by
    calc ‖ξ - liftC (toC F (polySpan_contDiff hFp))‖
        ≤ ‖ξ - liftC f‖ + ‖liftC (f - toC F (polySpan_contDiff hFp))‖ := by
            rw [map_sub]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + Real.sqrt (shellMu.real Set.univ) * (ε / (2 * cVol)) := by
            have h1 : ‖ξ - liftC f‖ < ε / 2 := by simpa [dist_eq_norm] using hζ_close
            have h2 : ‖f - toC F (polySpan_contDiff hFp)‖ < ε / (2 * cVol) := by
              simpa [dist_eq_norm] using hfp
            have h3 := (norm_liftC_le (f - toC F (polySpan_contDiff hFp))).trans
              (mul_le_mul_of_nonneg_left h2.le (Real.sqrt_nonneg _))
            have h4 : Real.sqrt (shellMu.real Set.univ) * (ε / (2 * cVol)) < ε / 2 := by
              have : Real.sqrt (shellMu.real Set.univ) < cVol := by dsimp [cVol]; linarith
              calc Real.sqrt (shellMu.real Set.univ) * (ε / (2 * cVol))
                  < cVol * (ε / (2 * cVol)) := mul_lt_mul_of_pos_right this (by positivity)
                _ = ε / 2 := by field_simp
            linarith
      _ ≤ ε := by
            have : Real.sqrt (shellMu.real Set.univ) ≤ cVol := by dsimp [cVol]; linarith
            have : Real.sqrt (shellMu.real Set.univ) * (ε / (2 * cVol)) ≤ ε / 2 :=
              calc _ ≤ cVol * (ε / (2 * cVol)) := mul_le_mul_of_nonneg_right this (by positivity)
                _ = ε / 2 := by field_simp
            linarith
  refine ⟨L₀, fun L hL => ?_⟩
  rw [sum_projHarm_eq_polyProj, dist_eq_norm, norm_sub_rev]
  have hmemL : liftC (toC F (polySpan_contDiff hFp)) ∈ polyL2 L := polyL2_mono hL hp_mem
  have horth := Submodule.starProjection_inner_eq_zero ξ
    ((polyL2 L).starProjection ξ - liftC (toC F (polySpan_contDiff hFp)))
    (Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ ξ) hmemL)
  have hpyth : ‖ξ - liftC (toC F (polySpan_contDiff hFp))‖ ^ 2 =
      ‖ξ - (polyL2 L).starProjection ξ‖ ^ 2 +
        ‖(polyL2 L).starProjection ξ - liftC (toC F (polySpan_contDiff hFp))‖ ^ 2 := by
    have : ξ - liftC (toC F (polySpan_contDiff hFp)) =
        (ξ - (polyL2 L).starProjection ξ) +
          ((polyL2 L).starProjection ξ - liftC (toC F (polySpan_contDiff hFp))) := by abel
    rw [this, norm_add_sq_real, horth]; ring
  have hle : ‖ξ - (polyL2 L).starProjection ξ‖ ≤ ‖ξ - liftC (toC F (polySpan_contDiff hFp))‖ := by
    have hnn := sq_nonneg ‖(polyL2 L).starProjection ξ - liftC (toC F (polySpan_contDiff hFp))‖
    exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
  exact lt_of_le_of_lt hle hξp

private lemma norm_sum_sq_real {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → L2Shell}
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real]
    have h0 : ⟪f a, ∑ i ∈ s, f i⟫ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun i hi =>
        horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi))
    rw [h0, ih (fun i hi j hj hij =>
      horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]
    ring

private lemma bessel_projHarm (ξ : L2Shell) :
    Summable (fun l : ℕ => ‖projHarm l ξ‖ ^ 2) ∧
    ∑' l : ℕ, ‖projHarm l ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  have hfin : ∀ N : ℕ, ∑ l ∈ Finset.range N, ‖projHarm l ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    intro N
    rcases N with _ | N
    · simp
    · have hpair : ∑ l ∈ Finset.range (N + 1), ‖projHarm l ξ‖ ^ 2 =
          ‖∑ l ∈ Finset.range (N + 1), projHarm l ξ‖ ^ 2 := by
        symm
        refine norm_sum_sq_real (fun i _ j _ hij =>
          harmSub_orthogonal hij (projHarm_mem i ξ) (projHarm_mem j ξ))
      rw [hpair, sum_projHarm_eq_polyProj]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (by
            have ho := Submodule.starProjection_inner_eq_zero ξ ((polyL2 N).starProjection ξ)
              (Submodule.starProjection_apply_mem _ ξ)
            have hp : ‖ξ‖ ^ 2 = ‖ξ - (polyL2 N).starProjection ξ‖ ^ 2 +
                ‖(polyL2 N).starProjection ξ‖ ^ 2 := by
              conv_lhs => rw [show ξ = (ξ - (polyL2 N).starProjection ξ) +
                (polyL2 N).starProjection ξ by abel]
              rw [norm_add_sq_real, ho]; ring
            exact le_of_sq_le_sq (by linarith [sq_nonneg ‖ξ - (polyL2 N).starProjection ξ‖])
              (norm_nonneg _)) 2
  have hs : Summable (fun l : ℕ => ‖projHarm l ξ‖ ^ 2) :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) hfin
  exact ⟨hs, hs.tsum_le_of_sum_range_le hfin⟩

private lemma orthogonal_hasSum {v : ℕ → L2Shell}
    (hmem : ∀ l, v l ∈ harmSub l) (hs : Summable (fun l => ‖v l‖ ^ 2)) :
    ∃ s : L2Shell, s ∈ sphH ∧ HasSum v s ∧
      (∀ l, projHarm l s = v l) ∧ ‖s‖ ^ 2 = ∑' l, ‖v l‖ ^ 2 := by
  have horth : ∀ i j, i ≠ j → ⟪v i, v j⟫ = 0 := fun i j hij =>
    harmSub_orthogonal hij (hmem i) (hmem j)
  have hpyth : ∀ S : Finset ℕ, ‖∑ l ∈ S, v l‖ ^ 2 = ∑ l ∈ S, ‖v l‖ ^ 2 := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, ih, inner_sum]
      have h0 : ∑ j ∈ S, ⟪v a, v j⟫ = 0 :=
        Finset.sum_eq_zero fun j hj => horth a j (fun h => ha (h ▸ hj))
      rw [h0]; ring
  have hcauchy : CauchySeq (fun N => ∑ l ∈ Finset.range N, v l) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc2 := hs.hasSum.tendsto_sum_nat.cauchySeq
    rw [Metric.cauchySeq_iff] at hc2
    obtain ⟨N₀, hN₀⟩ := hc2 (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N₀, fun m hm n hn => ?_⟩
    rcases le_total m n with h | h
    · rw [dist_comm]
      rw [dist_eq_norm, ← Finset.sum_Ico_eq_sub _ h]
      have h1 := hN₀ n hn m hm
      rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ h,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← hpyth] at h1
      exact lt_of_pow_lt_pow_left₀ 2 hε.le h1
    · rw [dist_eq_norm, ← Finset.sum_Ico_eq_sub _ h]
      have h1 := hN₀ m hm n hn
      rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ h,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← hpyth] at h1
      exact lt_of_pow_lt_pow_left₀ 2 hε.le h1
  obtain ⟨s, hs_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hs_mem : s ∈ sphH := (LinearMap.range liftC).isClosed_topologicalClosure.mem_of_tendsto hs_lim
    (Eventually.of_forall fun N => Submodule.sum_mem sphH fun l _ => harmSub_le_sphH l (hmem l))
  have hproj : ∀ l, projHarm l s = v l := by
    intro l
    have hlim := ((projHarm l).continuous.tendsto s).comp hs_lim
    have hev : (fun N => projHarm l (∑ j ∈ Finset.range N, v j)) =ᶠ[atTop] fun _ => v l := by
      refine eventually_atTop.mpr ⟨l + 1, fun N hN => ?_⟩
      dsimp only
      rw [map_sum, Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr hN)]
      · exact Submodule.starProjection_eq_self_iff.mpr (hmem l)
      · intro j _ hjl
        exact (Submodule.starProjection_apply_eq_zero_iff (harmSub l)).mpr
          ((Submodule.mem_orthogonal _ _).mpr fun w hw => harmSub_orthogonal hjl.symm hw (hmem j))
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  have hhas : HasSum v s := by
    have hsumm : Summable v := by
      have hcf : CauchySeq (fun F : Finset ℕ => ∑ l ∈ F, v l) := by
        rw [cauchySeq_finset_iff_vanishing_norm]
        intro ε hε
        obtain ⟨S, hS⟩ := (summable_iff_vanishing_norm.mp hs) (ε ^ 2) (sq_pos_of_pos hε)
        refine ⟨S, fun T hTS => ?_⟩
        have h1 := hS T hTS
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← hpyth] at h1
        exact lt_of_pow_lt_pow_left₀ 2 hε.le h1
      obtain ⟨s', hs'⟩ := cauchySeq_tendsto_of_complete hcf
      exact HasSum.summable hs'
    exact hsumm.hasSum_iff_tendsto_nat.mpr hs_lim
  have hnsq : ‖s‖ ^ 2 = ∑' l, ‖v l‖ ^ 2 :=
    tendsto_nhds_unique ((hs_lim.norm.pow 2).congr fun N => hpyth (Finset.range N))
      hs.hasSum.tendsto_sum_nat
  exact ⟨s, hs_mem, hhas, hproj, hnsq⟩

/-- Smooth C^infty synthesis on S^2 from rapidly decaying spherical harmonic projections. -/
private lemma smooth_of_rapid_decay' (u : L2Shell) (hu : u ∈ sphH)
    (hdec : ∀ m : ℕ, Summable (fun l : ℕ => ((l + 1 : ℕ) : ℝ) ^ m * ‖projHarm l u‖)) :
    ∃ F : V3 → ℝ, ∃ hF : ContDiff ℝ (⊤ : ℕ∞) F, u = liftC (toC F hF) := by
  -- Choose canonical 0-homogeneous representatives g_l(z) = evalHarm l (z/||z||) (projHarm l u)
  let c0 : ℝ := (shellMu.real Set.univ)⁻¹.sqrt
  have hc0 : 0 ≤ c0 := Real.sqrt_nonneg _
  let gFam : List (Fin 3) → ℕ → V3 → ℝ := fun α l z =>
    radLift (fun y => evalHarm l y ⟨iterOm l α (projHarm l u),
      iterOm_mem l α (projHarm_mem l u)⟩) z
  have hg_smooth : ∀ α l, ContDiffOn ℝ (⊤ : ℕ∞) (gFam α l) {z : V3 | z ≠ 0} := by
    intro α l
    obtain ⟨F, hFp, hrep⟩ := (mem_polyL2_iff l (iterOm l α (projHarm l u))).mp
      (harmSub_le_polyL2 l (iterOm_mem l α (projHarm_mem l u)))
    have heq : (fun y => evalHarm l y ⟨iterOm l α (projHarm l u),
        iterOm_mem l α (projHarm_mem l u)⟩) = fun y => F y.1 :=
      funext fun y => evalHarm_eq y _ (polySpan_contDiff hFp) hrep
    dsimp only [gFam]; rw [heq]
    exact contDiffOn_radLift (polySpan_contDiff hFp) (fun _ => rfl)
  have hg_bound : ∀ α l z, ‖gFam α l z‖ ≤
      c0 * (((l + 1 : ℕ) : ℝ) ^ (α.length + 2) * ‖projHarm l u‖) := by
    intro α l z
    by_cases hz : z = 0
    · simp [gFam, radLift, hz]; positivity
    · simp only [gFam, radLift, hz, ↓reduceDIte, Real.norm_eq_abs]
      calc |evalHarm l _ ⟨iterOm l α (projHarm l u), _⟩|
          ≤ c0 * ((l + 1 : ℕ) : ℝ) ^ 2 * ‖iterOm l α (projHarm l u)‖ :=
            harmSub_sup_bound l _ _
        _ ≤ c0 * ((l + 1 : ℕ) : ℝ) ^ 2 * (((l + 1 : ℕ) : ℝ) ^ α.length * ‖projHarm l u‖) :=
            mul_le_mul_of_nonneg_left (iterOm_norm_le l α (projHarm_mem l u)) (by positivity)
        _ = c0 * (((l + 1 : ℕ) : ℝ) ^ (α.length + 2) * ‖projHarm l u‖) := by rw [pow_add]; ring
  have hg_sum : ∀ α : List (Fin 3), Summable (fun l =>
      c0 * (((l + 1 : ℕ) : ℝ) ^ (α.length + 2) * ‖projHarm l u‖)) :=
    fun α => Summable.mul_left c0 (hdec (α.length + 2))
  -- Reconstruct fderiv of 0-homogeneous gFam α l from gFam (k :: α) l on shell
  let reconL : V3 → (Fin 3 → ℝ) → (V3 →L[ℝ] ℝ) := fun z a =>
    (‖z‖ ^ 2)⁻¹ • (
      (z 2 * a 1 - z 1 * a 2) • (EuclideanSpace.proj 0 : V3 →L[ℝ] ℝ) +
      (z 0 * a 2 - z 2 * a 0) • (EuclideanSpace.proj 1 : V3 →L[ℝ] ℝ) +
      (z 1 * a 0 - z 0 * a 1) • (EuclideanSpace.proj 2 : V3 →L[ℝ] ℝ))
  have hg_fderiv : ∀ α l, ∀ z ∈ shell,
      HasFDerivAt (gFam α l) (reconL z (fun k => gFam (k :: α) l z)) z := by
    intro α l z hz
    have hnz : z ≠ 0 := shell_nonzero hz
    have hdiff : DifferentiableAt ℝ (gFam α l) z :=
      ((hg_smooth α l).contDiffAt (isOpen_ne.mem_nhds hnz)).differentiableAt infty_ne_zero
    have heul := (euler_zero_homog (hg_smooth α l)
      (fun r hr w => radLift_smul _ hr w) hnz).2
    have hom_eq : ∀ k : Fin 3, om k (gFam α l) z = gFam (k :: α) l z := by
      intro k
      let r : ℝ := ‖z‖
      have hr : 0 < r := norm_pos_iff.mpr hnz
      let y : unitSphere := ⟨r⁻¹ • z, by
        rw [mem_unitSphere_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
          inv_mul_cancel₀ hr.ne']⟩
      have hscale : om k (gFam α l) z = om k (gFam α l) y.1 := by
        have hcomp : gFam α l = fun w => gFam α l (r⁻¹ • w) :=
          funext fun w => (radLift_smul _ (inv_pos.mpr hr) w).symm
        have hlin : HasFDerivAt (fun w : V3 => r⁻¹ • w) (r⁻¹ • ContinuousLinearMap.id ℝ V3) z :=
          (hasFDerivAt_id z).const_smul r⁻¹
        have hgd : HasFDerivAt (gFam α l) (fderiv ℝ (gFam α l) y.1) (r⁻¹ • z) :=
          (((hg_smooth α l).contDiffAt (isOpen_ne.mem_nhds (by
            intro h; have := unitSphere_norm y; simp [h] at this))).differentiableAt
            infty_ne_zero).hasFDerivAt
        have hc : HasFDerivAt (gFam α l) _ z :=
          (hgd.comp z hlin).congr_of_eventuallyEq
            (Eventually.of_forall fun w => congr_fun hcomp w)
        simp only [om]; rw [hc.fderiv, ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.id_apply, ← omField_smul]
      rw [hscale]
      obtain ⟨F, hFp, hrep⟩ := (mem_polyL2_iff l (iterOm l α (projHarm l u))).mp
        (harmSub_le_polyL2 l (iterOm_mem l α (projHarm_mem l u)))
      let hFc := polySpan_contDiff hFp
      have hsp_eq : ∀ w : unitSphere, gFam α l w.1 = F w.1 := fun w => by
        dsimp [gFam]; rw [radLift_sphere]; exact evalHarm_eq w _ hFc hrep
      have h1 : om k (gFam α l) y.1 = om k F y.1 :=
        fderiv_eq_of_eqOn_sphere
          (((hg_smooth α l).contDiffAt (isOpen_ne.mem_nhds (by
            intro h; have := unitSphere_norm y; simp [h] at this))).differentiableAt infty_ne_zero)
          (hFc.differentiable infty_ne_zero y.1) hsp_eq (omField_tangent k y)
      have h2 : gFam (k :: α) l z = om k F y.1 := by
        simp only [gFam, radLift, hnz, ↓reduceDIte]
        exact evalHarm_eq y _ (om_contDiff k hFc)
          (omOp_eq_of_rep k l (iterOm_mem l α (projHarm_mem l u)) hFc hrep)
      rw [h1, h2]
    refine hdiff.hasFDerivAt.congr_fderiv ?_
    ext v
    have hv : v = v 0 • e3 0 + v 1 • e3 1 + v 2 • e3 2 := by
      ext i; fin_cases i <;> simp [e3]
    have hfv : fderiv ℝ (gFam α l) z v =
        v 0 * partDeriv 0 (gFam α l) z + v 1 * partDeriv 1 (gFam α l) z +
          v 2 * partDeriv 2 (gFam α l) z := by
      conv_lhs => rw [hv]
      simp [partDeriv, map_add, map_smul, smul_eq_mul]
    have ha0 : gFam (0 :: α) l z = z 1 * partDeriv 2 (gFam α l) z - z 2 * partDeriv 1 (gFam α l) z := by
      rw [← hom_eq 0]; simp [om, omField, rotField, partDeriv, e3, map_sub, map_smul, smul_eq_mul]
    have ha1 : gFam (1 :: α) l z = z 2 * partDeriv 0 (gFam α l) z - z 0 * partDeriv 2 (gFam α l) z := by
      rw [← hom_eq 1]; simp [om, omField, rotField, partDeriv, e3, map_sub, map_smul, smul_eq_mul]
    have ha2 : gFam (2 :: α) l z = z 0 * partDeriv 1 (gFam α l) z - z 1 * partDeriv 0 (gFam α l) z := by
      rw [← hom_eq 2]; simp [om, omField, rotField, partDeriv, e3, map_sub, map_smul, smul_eq_mul]
    rw [Fin.sum_univ_three] at heul
    have hnsq := norm_sq_v3 z
    have hnz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hnz)
    simp only [reconL, smul_apply, add_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    rw [hfv, ha0, ha1, ha2]; field_simp
    linear_combination
      (v 0 * partDeriv 0 (gFam α l) z + v 1 * partDeriv 1 (gFam α l) z +
        v 2 * partDeriv 2 (gFam α l) z) * hnsq +
      (v 0 * z 0 + v 1 * z 1 + v 2 * z 2) * heul
  -- By induction on m, G_alpha(z) = sum'_l gFam alpha l z is ContDiffOn R m on shell
  let Gsum : List (Fin 3) → V3 → ℝ := fun α z => ∑' l : ℕ, gFam α l z
  have hGsum_cd : ∀ (m : ℕ) (α : List (Fin 3)), ContDiffOn ℝ (m : WithTop ℕ∞) (Gsum α) shell := by
    intro m; induction m with
    | zero =>
      intro α
      change ContDiffOn ℝ 0 (Gsum α) shell
      rw [contDiffOn_zero]
      have hunif : TendstoUniformlyOn (fun N z => ∑ l ∈ Finset.range N, gFam α l z)
          (Gsum α) atTop shell :=
        tendstoUniformlyOn_tsum_nat (hg_sum α) fun l z _ => hg_bound α l z
      have hfn_c : ∀ᶠ N : ℕ in atTop,
          ContinuousOn (fun z => ∑ l ∈ Finset.range N, gFam α l z) shell :=
        Eventually.of_forall fun N =>
          continuousOn_finsetSum (Finset.range N) fun l _ =>
            (hg_smooth α l).continuousOn.mono fun _ hz => shell_nonzero hz
      exact hunif.continuousOn hfn_c.frequently
    | succ m ih =>
      intro α
      rw [show (((m + 1 : ℕ) : WithTop ℕ∞)) = (m : ℕ) + 1 from rfl,
        contDiffOn_succ_iff_fderivWithin isOpen_shell.uniqueDiffOn]
      -- Uniform convergence of fderiv partial sums on shell
      let Bmaj : ℕ → ℝ := fun l =>
        24 * ∑ k : Fin 3, c0 * (((l + 1 : ℕ) : ℝ) ^ ((k :: α).length + 2) * ‖projHarm l u‖)
      have hBmaj_sum : Summable Bmaj :=
        (summable_sum fun k _ => hg_sum (k :: α)).mul_left 24
      have hL_norm : ∀ z ∈ shell, ∀ a : Fin 3 → ℝ,
          ‖reconL z a‖ ≤ 24 * ∑ k : Fin 3, |a k| := by
        intro z hz a
        have hinv : (‖z‖ ^ 2)⁻¹ ≤ 4 := by
          have : (1 / 4 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith [hz.1]
          calc (‖z‖ ^ 2)⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) this
            _ = 4 := by norm_num
        have hzi : ∀ i : Fin 3, |z i| ≤ 2 := fun i => by
          have hni : |z i| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i
          exact hni.trans hz.2.le
        have hproj : ∀ i : Fin 3, ‖(EuclideanSpace.proj i : V3 →L[ℝ] ℝ)‖ ≤ 1 := fun i =>
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
            simpa using PiLp.norm_apply_le v i
        refine ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) fun v => ?_
        simp only [reconL, smul_apply, add_apply, EuclideanSpace.coe_proj, smul_eq_mul,
          Real.norm_eq_abs]
        have hvi : ∀ i : Fin 3, |v i| ≤ ‖v‖ := fun i => by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
        have hterm : ∀ (i j k : Fin 3),
            |z i * a j - z j * a k| ≤ 2 * (|a j| + |a k|) := fun i j k =>
          calc |z i * a j - z j * a k|
              ≤ |z i| * |a j| + |z j| * |a k| := by
                  rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
            _ ≤ 2 * |a j| + 2 * |a k| :=
                  add_le_add (mul_le_mul_of_nonneg_right (hzi i) (abs_nonneg _))
                    (mul_le_mul_of_nonneg_right (hzi j) (abs_nonneg _))
            _ = 2 * (|a j| + |a k|) := by ring
        have hsum3 : |(z 2 * a 1 - z 1 * a 2) * v 0 + (z 0 * a 2 - z 2 * a 0) * v 1 +
            (z 1 * a 0 - z 0 * a 1) * v 2| ≤ 4 * (|a 0| + |a 1| + |a 2|) * ‖v‖ := by
          have h01 := abs_add_le ((z 2 * a 1 - z 1 * a 2) * v 0) ((z 0 * a 2 - z 2 * a 0) * v 1)
          have h012 := abs_add_le
            ((z 2 * a 1 - z 1 * a 2) * v 0 + (z 0 * a 2 - z 2 * a 0) * v 1)
            ((z 1 * a 0 - z 0 * a 1) * v 2)
          rw [abs_mul, abs_mul] at h01; rw [abs_mul] at h012
          have b0 : |z 2 * a 1 - z 1 * a 2| * |v 0| ≤ 2 * (|a 1| + |a 2|) * ‖v‖ :=
            mul_le_mul (hterm 2 1 2) (hvi 0) (abs_nonneg _) (by positivity)
          have b1 : |z 0 * a 2 - z 2 * a 0| * |v 1| ≤ 2 * (|a 2| + |a 0|) * ‖v‖ :=
            mul_le_mul (hterm 0 2 0) (hvi 1) (abs_nonneg _) (by positivity)
          have b2 : |z 1 * a 0 - z 0 * a 1| * |v 2| ≤ 2 * (|a 0| + |a 1|) * ‖v‖ :=
            mul_le_mul (hterm 1 0 1) (hvi 2) (abs_nonneg _) (by positivity)
          linarith
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (‖z‖ ^ 2)⁻¹), Fin.sum_univ_three]
        calc (‖z‖ ^ 2)⁻¹ * |_ + _ + _|
            ≤ 4 * (4 * (|a 0| + |a 1| + |a 2|) * ‖v‖) :=
              mul_le_mul hinv hsum3 (abs_nonneg _) (by norm_num)
          _ ≤ 24 * (|a 0| + |a 1| + |a 2|) * ‖v‖ := by
              nlinarith [abs_nonneg (a 0), abs_nonneg (a 1), abs_nonneg (a 2), norm_nonneg v]
      have hhas_fd : ∀ z ∈ shell,
          HasFDerivAt (Gsum α) (reconL z (fun k => Gsum (k :: α) z)) z := by
        intro z hz
        have hsum_L : ∀ w ∈ shell,
            HasSum (fun l => reconL w (fun k => gFam (k :: α) l w))
              (reconL w (fun k => Gsum (k :: α) w)) := by
          intro w hw
          have hs_k : ∀ k : Fin 3, HasSum (fun l => gFam (k :: α) l w) (Gsum (k :: α) w) :=
            fun k => (Summable.of_norm_bounded (hg_sum (k :: α))
              fun l => hg_bound (k :: α) l w).hasSum
          have h1 := (((hs_k 1).mul_left (w 2)).sub ((hs_k 2).mul_left (w 1))).smul_const
            (EuclideanSpace.proj 0 : V3 →L[ℝ] ℝ)
          have h2 := (((hs_k 2).mul_left (w 0)).sub ((hs_k 0).mul_left (w 2))).smul_const
            (EuclideanSpace.proj 1 : V3 →L[ℝ] ℝ)
          have h3 := (((hs_k 0).mul_left (w 1)).sub ((hs_k 1).mul_left (w 0))).smul_const
            (EuclideanSpace.proj 2 : V3 →L[ℝ] ℝ)
          exact ((h1.add h2).add h3).const_smul (‖w‖ ^ 2)⁻¹
        have hunif_fd : TendstoUniformlyOn
            (fun N w => ∑ l ∈ Finset.range N, reconL w (fun k => gFam (k :: α) l w))
            (fun w => reconL w (fun k => Gsum (k :: α) w)) atTop shell := by
          have hterm_le : ∀ (l : ℕ) (w : V3), w ∈ shell →
              ‖reconL w (fun k => gFam (k :: α) l w)‖ ≤ Bmaj l := by
            intro l w hw
            refine (hL_norm w hw (fun k => gFam (k :: α) l w)).trans ?_
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
            have hb := hg_bound (k :: α) l w
            rw [Real.norm_eq_abs] at hb; exact hb
          have hu0 : TendstoUniformlyOn
              (fun N w => ∑ l ∈ Finset.range N, reconL w (fun k => gFam (k :: α) l w))
              (fun w => ∑' l, reconL w (fun k => gFam (k :: α) l w)) atTop shell :=
            tendstoUniformlyOn_tsum_nat hBmaj_sum hterm_le
          exact hu0.congr_right fun w hw => (hsum_L w hw).tsum_eq
        exact hasFDerivAt_of_tendstoUniformlyOn isOpen_shell hunif_fd
          (fun N w hw => HasFDerivAt.fun_sum fun l _ => hg_fderiv α l w hw)
          (fun w _ => (Summable.of_norm_bounded (hg_sum α)
            fun l => hg_bound α l w).hasSum.tendsto_sum_nat) hz
      refine ⟨fun z hz => (hhas_fd z hz).differentiableAt.differentiableWithinAt,
        fun h => by simp at h, ?_⟩
      have hcd_inv : ContDiffOn ℝ (m : WithTop ℕ∞) (fun z : V3 => (‖z‖ ^ 2)⁻¹) shell :=
        norm_sq_contDiff.contDiffOn.inv fun z hz => pow_ne_zero 2 (norm_ne_zero_iff.mpr (shell_nonzero hz))
      have hzc : ∀ i : Fin 3, ContDiffOn ℝ (m : WithTop ℕ∞) (fun z : V3 => z i) shell :=
        fun i => (coord_contDiff i).contDiffOn
      have hcd_L : ContDiffOn ℝ (m : WithTop ℕ∞)
          (fun z => reconL z (fun k => Gsum (k :: α) z)) shell :=
        hcd_inv.smul (
          ((((hzc 2).mul (ih (1 :: α))).sub ((hzc 1).mul (ih (2 :: α)))).smul contDiffOn_const).add
          ((((hzc 0).mul (ih (2 :: α))).sub ((hzc 2).mul (ih (0 :: α)))).smul contDiffOn_const) |>.add
          ((((hzc 1).mul (ih (0 :: α))).sub ((hzc 0).mul (ih (1 :: α)))).smul contDiffOn_const))
      exact hcd_L.congr fun z hz => by
        rw [fderivWithin_of_isOpen isOpen_shell hz, (hhas_fd z hz).fderiv]
  have hG0_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (Gsum []) shell :=
    contDiffOn_infty.mpr fun m => hGsum_cd m []
  -- Multiply by smooth radial cutoff equal to 1 on unitSphere and supported in {3/5 <= ||z|| <= 9/5}
  let cut : V3 → ℝ := fun z =>
    Real.smoothTransition (4 * ‖z‖ ^ 2 - 2) * (1 - Real.smoothTransition (‖z‖ ^ 2 - 2))
  have hcut_smooth : ContDiff ℝ (⊤ : ℕ∞) cut :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul norm_sq_contDiff).sub contDiff_const)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp (norm_sq_contDiff.sub contDiff_const)))
  let F : V3 → ℝ := fun z => cut z * Gsum [] z
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞) F := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h1 : ‖z‖ < 7 / 10
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with w hw
      have hsq : 4 * ‖w‖ ^ 2 - 2 ≤ 0 := by nlinarith [norm_nonneg w]
      simp [F, cut, Real.smoothTransition.zero_of_nonpos hsq]
    · by_cases h2 : 9 / 5 < ‖z‖
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h2] with w hw
        have hsq : 1 ≤ ‖w‖ ^ 2 - 2 := by nlinarith [norm_nonneg w]
        simp [F, cut, Real.smoothTransition.one_of_one_le hsq]
      · have hzsh : z ∈ shell := ⟨by linarith, by linarith⟩
        exact hcut_smooth.contDiffAt.mul (hG0_smooth.contDiffAt (isOpen_shell.mem_nhds hzsh))
  refine ⟨F, hF_smooth, ?_⟩
  have hF_sp : ∀ y : unitSphere, F y.1 = Gsum [] y.1 := fun y => by
    have hcut1 : cut y.1 = 1 := by
      have h1 : Real.smoothTransition (4 * ‖y.1‖ ^ 2 - 2) = 1 :=
        Real.smoothTransition.one_of_one_le (by rw [unitSphere_norm y]; norm_num)
      have h2 : Real.smoothTransition (‖y.1‖ ^ 2 - 2) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by rw [unitSphere_norm y]; norm_num)
      dsimp only [cut]; rw [h1, h2]; ring
    simp [F, hcut1]
  -- Partial sums in C(unitSphere, R) converge uniformly to toC F hF_smooth, hence in L2Shell to u
  let pC : ℕ → C(unitSphere, ℝ) := fun l =>
    ⟨fun y => evalHarm l y ⟨projHarm l u, projHarm_mem l u⟩, by
      obtain ⟨P, hPp, hrep⟩ := (mem_polyL2_iff l (projHarm l u)).mp
        (harmSub_le_polyL2 l (projHarm_mem l u))
      have : (fun y => evalHarm l y ⟨projHarm l u, projHarm_mem l u⟩) = fun y => P y.1 :=
        funext fun y => evalHarm_eq y _ (polySpan_contDiff hPp) hrep
      rw [this]; exact (polySpan_contDiff hPp).continuous.comp continuous_subtype_val⟩
  have hpC_lift : ∀ l, liftC (pC l) = projHarm l u := by
    intro l
    obtain ⟨P, hPp, hrep⟩ := (mem_polyL2_iff l (projHarm l u)).mp
      (harmSub_le_polyL2 l (projHarm_mem l u))
    have : pC l = toC P (polySpan_contDiff hPp) := by
      ext y; exact evalHarm_eq y _ (polySpan_contDiff hPp) hrep
    rw [this, ← hrep]
  have hC_lim : Tendsto (fun L : ℕ => ∑ l ∈ Finset.range (L + 1), pC l) atTop
      (𝓝 (toC F hF_smooth)) := by
    have hunif : TendstoUniformly (fun N (y : unitSphere) => ∑ l ∈ Finset.range N, pC l y)
        (fun y => F y.1) atTop := by
      have hpb : ∀ (l : ℕ) (y : unitSphere), y ∈ (Set.univ : Set unitSphere) →
          ‖pC l y‖ ≤ c0 * (((l + 1 : ℕ) : ℝ) ^ (([] : List (Fin 3)).length + 2) *
            ‖projHarm l u‖) := by
        intro l y _
        have hb := hg_bound [] l y.1
        have heq_y : gFam [] l y.1 = pC l y := by
          simp [gFam, radLift_sphere, pC, iterOm]
        rw [Real.norm_eq_abs]; rwa [heq_y] at hb
      have hu0 : TendstoUniformlyOn (fun N (y : unitSphere) => ∑ l ∈ Finset.range N, pC l y)
          (fun y => ∑' l, pC l y) atTop Set.univ :=
        tendstoUniformlyOn_tsum_nat (hg_sum []) hpb
      have hfeq : (fun y : unitSphere => ∑' l, pC l y) = fun y => F y.1 := funext fun y => by
        rw [hF_sp y]; dsimp only [Gsum]
        exact tsum_congr fun l => by simp [gFam, radLift_sphere, pC, iterOm]
      rw [hfeq, tendstoUniformlyOn_univ] at hu0
      exact hu0
    rw [Metric.tendstoUniformly_iff] at hunif
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif ε hε)
    refine ⟨N, fun L hL => ?_⟩
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_lt_iff _ hε).mpr fun y => ?_
    have hy := hN (L + 1) (by omega) y
    have hsy : (∑ l ∈ Finset.range (L + 1), pC l) y = ∑ l ∈ Finset.range (L + 1), pC l y :=
      ContinuousMap.sum_apply _ _ _
    rw [ContinuousMap.sub_apply, hsy, Real.norm_eq_abs, abs_sub_comm]
    simpa [Real.dist_eq, toC] using hy
  have hL2_lim : Tendsto (fun L : ℕ => liftC (∑ l ∈ Finset.range (L + 1), pC l)) atTop
      (𝓝 (liftC (toC F hF_smooth))) := by
    rw [Metric.tendsto_atTop] at hC_lim ⊢
    intro ε hε
    let cV := Real.sqrt (shellMu.real Set.univ) + 1
    obtain ⟨N, hN⟩ := hC_lim (ε / cV) (div_pos hε (by positivity))
    refine ⟨N, fun L hL => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    have h1 := norm_liftC_le ((∑ l ∈ Finset.range (L + 1), pC l) - toC F hF_smooth)
    have h2 : ‖(∑ l ∈ Finset.range (L + 1), pC l) - toC F hF_smooth‖ < ε / cV := by
      simpa [dist_eq_norm] using hN L hL
    have hcv : Real.sqrt (shellMu.real Set.univ) < cV := by dsimp [cV]; linarith
    calc ‖liftC _‖ ≤ Real.sqrt (shellMu.real Set.univ) * (ε / cV) :=
          h1.trans (mul_le_mul_of_nonneg_left h2.le (Real.sqrt_nonneg _))
      _ < cV * (ε / cV) := mul_lt_mul_of_pos_right hcv (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have heq_seq : (fun L : ℕ => liftC (∑ l ∈ Finset.range (L + 1), pC l)) =
      fun L : ℕ => ∑ l ∈ Finset.range (L + 1), projHarm l u := by
    ext L; simp [map_sum, hpC_lift]
  rw [heq_seq] at hL2_lim
  exact tendsto_nhds_unique (dense_poly_in_sphH u hu) hL2_lim

/-! ### Section 4: Finite-rank Fredholm index 0, Casimir bootstrap, and cokernel bound <= 1 -/

/-- Elementary Fredholm index 0 for a bounded operator K on a Banach space approximated
within norm <= 1/2 by a finite-rank operator F. -/
private lemma fredholm_coker_le_ker {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (K F : E →L[ℝ] E) (hKF : ‖K - F‖ ≤ 1 / 2)
    (hF_fin : Module.Finite ℝ ↥(LinearMap.range F.toLinearMap))
    (_hker_fin : Module.Finite ℝ ↥(LinearMap.ker (1 - K).toLinearMap)) :
    Module.Finite ℝ (E ⧸ LinearMap.range (1 - K).toLinearMap) ∧
    Module.finrank ℝ (E ⧸ LinearMap.range (1 - K).toLinearMap) =
      Module.finrank ℝ ↥(LinearMap.ker (1 - K).toLinearMap) := by
  -- Invert A = 1 - (K - F) via its convergent Neumann series
  let D : E →L[ℝ] E := K - F
  have hD_pow : ∀ m : ℕ, ‖D ^ m‖ ≤ (1 / 2 : ℝ) ^ m := by
    intro m; induction m with
    | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ih hKF (norm_nonneg D) (by positivity))
  have hsumD : Summable (fun m : ℕ => D ^ m) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num)) hD_pow
  let A : E →L[ℝ] E := 1 - D
  let Ainv : E →L[ℝ] E := ∑' m : ℕ, D ^ m
  have hteleL : A * Ainv = 1 := by
    have hpart : ∀ N : ℕ, A * (∑ m ∈ Finset.range N, D ^ m) = 1 - D ^ N := by
      intro N; induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, mul_add, ih]; dsimp [A]
        rw [sub_mul, one_mul, ← pow_succ']; abel
    have hlim1 : Tendsto (fun N => A * ∑ m ∈ Finset.range N, D ^ m) atTop (𝓝 (A * Ainv)) :=
      ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E) A).continuous.tendsto Ainv).comp
        hsumD.hasSum.tendsto_sum_nat
    have hlim2 : Tendsto (fun N => (1 : E →L[ℝ] E) - D ^ N) atTop (𝓝 1) := by
      have h0 : Tendsto (fun N => D ^ N) atTop (𝓝 0) :=
        squeeze_zero_norm hD_pow (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      simpa using tendsto_const_nhds.sub h0
    exact tendsto_nhds_unique hlim1 (hlim2.congr fun N => (hpart N).symm)
  have hteleR : Ainv * A = 1 := by
    have hpart : ∀ N : ℕ, (∑ m ∈ Finset.range N, D ^ m) * A = 1 - D ^ N := by
      intro N; induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, add_mul, ih]; dsimp [A]
        rw [mul_sub, mul_one, ← pow_succ]; abel
    have hlim1 : Tendsto (fun N => (∑ m ∈ Finset.range N, D ^ m) * A) atTop (𝓝 (Ainv * A)) :=
      ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).flip A |>.continuous.tendsto Ainv).comp
        hsumD.hasSum.tendsto_sum_nat
    have hlim2 : Tendsto (fun N => (1 : E →L[ℝ] E) - D ^ N) atTop (𝓝 1) := by
      have h0 : Tendsto (fun N => D ^ N) atTop (𝓝 0) :=
        squeeze_zero_norm hD_pow (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      simpa using tendsto_const_nhds.sub h0
    exact tendsto_nhds_unique hlim1 (hlim2.congr fun N => (hpart N).symm)
  -- Factor 1 - K = A * (1 - R) with finite-rank R = Ainv * F
  let R : E →ₗ[ℝ] E := (Ainv * F).toLinearMap
  have hfact : ∀ x : E, (1 - K) x = A (x - R x) := fun x => by
    have hAR : A (R x) = F x := by
      change ((A * Ainv) * F) x = F x; rw [hteleL, one_mul]
    simp only [map_sub, hAR, A, D, sub_apply, one_apply_eq_self]
    abel
  have hA_inj : Function.Injective A := fun x y hxy => by
    have := congr_arg Ainv hxy
    change (Ainv * A) x = (Ainv * A) y at this
    simpa [hteleR] using this
  have hA_surj : Function.Surjective A := fun y =>
    ⟨Ainv y, by change (A * Ainv) y = y; simp [hteleL]⟩
  let W : Submodule ℝ E := LinearMap.range R
  have : Module.Finite ℝ ↥W := by
    have hW : W = Submodule.map Ainv.toLinearMap (LinearMap.range F.toLinearMap) := by
      ext y; simp [W, R, LinearMap.mem_range]
    rw [hW]; exact Module.Finite.map _ _
  -- Restrict T = I - R to finite-dimensional W
  let TW : ↥W →ₗ[ℝ] ↥W :=
    { toFun := fun w => ⟨w.1 - R w.1, Submodule.sub_mem _ w.2 ⟨w.1, rfl⟩⟩
      map_add' := fun u v => by ext; simp [map_add]; abel
      map_smul' := fun c u => by ext; simp [map_smul, smul_sub] }
  -- ker(1 - K) ≃ₗ ker(TW)
  have hker_eq : ∀ x : E, x ∈ LinearMap.ker (1 - K).toLinearMap ↔ x - R x = 0 := fun x => by
    change (1 - K) x = 0 ↔ x - R x = 0
    rw [hfact x]
    exact ⟨fun h => hA_inj (by rwa [map_zero]), fun h => by rw [h, map_zero]⟩
  let kerEquiv : ↥(LinearMap.ker TW) ≃ₗ[ℝ] ↥(LinearMap.ker (1 - K).toLinearMap) :=
    { toFun := fun w => ⟨w.1.1, (hker_eq w.1.1).mpr (congr_arg Subtype.val w.2)⟩
      invFun := fun x =>
        have hx0 : x.1 - R x.1 = 0 := (hker_eq x.1).mp x.2
        have hxW : x.1 ∈ W := by rw [sub_eq_zero.mp hx0]; exact ⟨x.1, rfl⟩
        ⟨⟨x.1, hxW⟩, Subtype.ext hx0⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  -- (W / range TW) ≃ₗ (E / range(1 - K)) via w |-> [A w]
  let piQ : ↥W →ₗ[ℝ] (E ⧸ LinearMap.range (1 - K).toLinearMap) :=
    (Submodule.mkQ (LinearMap.range (1 - K).toLinearMap)).comp
      (A.toLinearMap.comp W.subtype)
  have hpiQ_surj : Function.Surjective piQ := by
    intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨x, rfl⟩ := hA_surj y
    refine ⟨⟨R x, ⟨x, rfl⟩⟩, ?_⟩
    change Submodule.Quotient.mk (A (R x)) = Submodule.Quotient.mk (A x)
    rw [Submodule.Quotient.eq, LinearMap.mem_range]
    refine ⟨-x, ?_⟩
    change (1 - K) (-x) = A (R x) - A x
    rw [hfact (-x), map_sub, map_neg, map_neg, map_neg]; abel
  have hpiQ_ker : LinearMap.ker piQ = LinearMap.range TW := by
    ext w
    simp only [piQ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    constructor
    · rintro ⟨x, hx⟩
      change (1 - K) x = A w.1 at hx
      rw [hfact x] at hx
      have hxw : x - R x = w.1 := hA_inj hx
      have hxW : x ∈ W := by
        have : x = w.1 + R x := eq_add_of_sub_eq hxw
        rw [this]; exact Submodule.add_mem _ w.2 ⟨x, rfl⟩
      exact ⟨⟨x, hxW⟩, Subtype.ext hxw⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u.1, hfact u.1⟩
  let cokerEquiv : (↥W ⧸ LinearMap.range TW) ≃ₗ[ℝ]
      (E ⧸ LinearMap.range (1 - K).toLinearMap) :=
    (Submodule.quotEquivOfEq _ _ hpiQ_ker).symm.trans (piQ.quotKerEquivOfSurjective hpiQ_surj)
  have : Module.Finite ℝ (E ⧸ LinearMap.range (1 - K).toLinearMap) :=
    Module.Finite.equiv cokerEquiv
  refine ⟨inferInstance, ?_⟩
  rw [← cokerEquiv.finrank_eq, ← kerEquiv.finrank_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker TW
  have hqt := Submodule.finrank_quotient_add_finrank (LinearMap.range TW)
  omega

/-- Multiplication on sphH by a smooth function w = W|_{S^2}. -/
private lemma mulSmooth_memLp (W : V3 → ℝ) (hW : ContDiff ℝ (⊤ : ℕ∞) W) (ξ : L2Shell) :
    MemLp (fun z => radLift (toC W hW) z * ξ z) 2 shellMu := by
  let fW : C(unitSphere, ℝ) := toC W hW
  have hmeas : AEStronglyMeasurable (radLift fW) shellMu :=
    (memLp_radLift fW.continuous).1
  have hbd : ∀ᵐ z ∂shellMu, ‖radLift fW z‖ ≤ ‖fW‖ := by
    filter_upwards [ae_restrict_mem isOpen_shell.measurableSet] with z hz
    simp only [radLift, shell_nonzero hz, ↓reduceDIte]
    exact fW.norm_coe_le_norm _
  refine MemLp.mono' ((Lp.memLp ξ).norm.const_mul ‖fW‖) (hmeas.mul (Lp.aestronglyMeasurable ξ)) ?_
  filter_upwards [hbd] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg (ξ z))

private lemma mulSmooth_toLp_norm_le (W : V3 → ℝ) (hW : ContDiff ℝ (⊤ : ℕ∞) W) (ξ : L2Shell) :
    ‖(mulSmooth_memLp W hW ξ).toLp (fun z => radLift (toC W hW) z * ξ z)‖ ≤
      ‖toC W hW‖ * ‖ξ‖ := by
  let M : ℝ := ‖toC W hW‖
  have h1 : eLpNorm (fun z => radLift (toC W hW) z * ξ z) 2 shellMu ≤
      eLpNorm (M • fun z => ‖ξ z‖) 2 shellMu := by
    refine eLpNorm_mono_ae ?_
    filter_upwards [ae_restrict_mem isOpen_shell.measurableSet] with z hz
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg (toC W hW)) (norm_nonneg (ξ z)))]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (ξ z))
    simp only [radLift, shell_nonzero hz, ↓reduceDIte]
    exact (toC W hW).norm_coe_le_norm _
  have hmM : MemLp (M • fun z => ‖ξ z‖) 2 shellMu := (Lp.memLp ξ).norm.const_smul M
  have h2 : ‖(mulSmooth_memLp W hW ξ).toLp (fun z => radLift (toC W hW) z * ξ z)‖ ≤
      ‖hmM.toLp (M • fun z => ‖ξ z‖)‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact ENNReal.toReal_mono hmM.eLpNorm_lt_top.ne h1
  have h3 : ‖hmM.toLp (M • fun z => ‖ξ z‖)‖ = M * ‖ξ‖ := by
    rw [MemLp.toLp_const_smul M (Lp.memLp ξ).norm, norm_smul,
      Real.norm_of_nonneg (norm_nonneg (toC W hW)),
      Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]
  exact h3 ▸ h2

private noncomputable def mulSmoothRaw (W : V3 → ℝ) (hW : ContDiff ℝ (⊤ : ℕ∞) W) :
    L2Shell →L[ℝ] L2Shell :=
  LinearMap.mkContinuous
    { toFun := fun ξ => (mulSmooth_memLp W hW ξ).toLp (fun z => radLift (toC W hW) z * ξ z)
      map_add' := fun ξ η => by
        refine (MemLp.toLp_congr (mulSmooth_memLp W hW (ξ + η))
          ((mulSmooth_memLp W hW ξ).add (mulSmooth_memLp W hW η)) ?_).trans
          (MemLp.toLp_add (mulSmooth_memLp W hW ξ) (mulSmooth_memLp W hW η))
        filter_upwards [Lp.coeFn_add ξ η] with z hz
        simp only [Pi.add_apply]; rw [hz, Pi.add_apply, mul_add]
      map_smul' := fun c ξ => by
        simp only [RingHom.id_apply]
        refine (MemLp.toLp_congr (mulSmooth_memLp W hW (c • ξ))
          ((mulSmooth_memLp W hW ξ).const_smul c) ?_).trans
          (MemLp.toLp_const_smul c (mulSmooth_memLp W hW ξ))
        filter_upwards [Lp.coeFn_smul c ξ] with z hz
        simp only [Pi.smul_apply, smul_eq_mul]; rw [hz, Pi.smul_apply, smul_eq_mul]; ring }
    ‖toC W hW‖
    (mulSmooth_toLp_norm_le W hW)

private lemma mulSmoothRaw_liftC (W : V3 → ℝ) (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    (f : C(unitSphere, ℝ)) :
    mulSmoothRaw W hW (liftC f) = liftC (toC W hW * f) := by
  refine MemLp.toLp_congr (mulSmooth_memLp W hW (liftC f))
    (memLp_radLift (toC W hW * f).continuous) ?_
  filter_upwards [(memLp_radLift f.continuous).coeFn_toLp,
    ae_restrict_mem isOpen_shell.measurableSet] with z hfz hz
  change radLift (toC W hW) z * (liftC f) z = radLift (toC W hW * f) z
  rw [show (liftC f : V3 → ℝ) z = radLift f z from hfz]
  simp [radLift, shell_nonzero hz]

private lemma mulSmoothRaw_mem (W : V3 → ℝ) (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    {ξ : L2Shell} (hξ : ξ ∈ sphH) : mulSmoothRaw W hW ξ ∈ sphH := by
  have hcl_mem : ξ ∈ closure (LinearMap.range liftC : Set L2Shell) := hξ
  obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.mp hcl_mem
  have hlim2 : Tendsto (fun n => mulSmoothRaw W hW (seq n)) atTop (𝓝 (mulSmoothRaw W hW ξ)) :=
    ((mulSmoothRaw W hW).continuous.tendsto ξ).comp hlim
  have hmem_seq : ∀ n : ℕ, mulSmoothRaw W hW (seq n) ∈ sphH := fun n => by
    obtain ⟨f, hf⟩ := hseq n
    rw [← hf, mulSmoothRaw_liftC]
    exact Submodule.le_topologicalClosure (LinearMap.range liftC) ⟨toC W hW * f, rfl⟩
  exact (LinearMap.range liftC).isClosed_topologicalClosure.mem_of_tendsto hlim2
    (Eventually.of_forall hmem_seq)

private noncomputable def mulSmooth (W : V3 → ℝ) (hW : ContDiff ℝ (⊤ : ℕ∞) W) :
    ↥sphH →L[ℝ] ↥sphH :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨mulSmoothRaw W hW u.1, mulSmoothRaw_mem W hW u.2⟩
      map_add' := fun u v => Subtype.ext (map_add (mulSmoothRaw W hW) u.1 v.1)
      map_smul' := fun c u => Subtype.ext (map_smul (mulSmoothRaw W hW) c u.1) }
    ‖toC W hW‖
    (fun u => mulSmooth_toLp_norm_le W hW u.1)

private lemma mulSmooth_liftC (W : V3 → ℝ) (hW : ContDiff ℝ (⊤ : ℕ∞) W) (f : C(unitSphere, ℝ)) :
    (mulSmooth W hW ⟨liftC f, Submodule.le_topologicalClosure _ ⟨f, rfl⟩⟩).1 =
      liftC (toC W hW * f) :=
  mulSmoothRaw_liftC W hW f

private lemma mulSmooth_symm (W : V3 → ℝ) (hW : ContDiff ℝ (⊤ : ℕ∞) W) (u v : ↥sphH) :
    ⟪(mulSmooth W hW u).1, v.1⟫ = ⟪u.1, (mulSmooth W hW v).1⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(mulSmooth_memLp W hW u.1).coeFn_toLp,
    (mulSmooth_memLp W hW v.1).coeFn_toLp] with z hzu hzv
  simp only [RCLike.inner_apply, conj_trivial]
  change (v.1 : V3 → ℝ) z * (mulSmoothRaw W hW u.1 : V3 → ℝ) z =
    (mulSmoothRaw W hW v.1 : V3 → ℝ) z * (u.1 : V3 → ℝ) z
  rw [show (mulSmoothRaw W hW u.1 : V3 → ℝ) z = radLift (toC W hW) z * u.1 z from hzu,
    show (mulSmoothRaw W hW v.1 : V3 → ℝ) z = radLift (toC W hW) z * v.1 z from hzv]
  ring

private lemma norm_mulSmooth_le (W : V3 → ℝ) (hW : ContDiff ℝ (⊤ : ℕ∞) W) (u : ↥sphH) :
    ‖mulSmooth W hW u‖ ≤ ‖toC W hW‖ * ‖u‖ := by
  have hnorm : ‖mulSmoothRaw W hW‖ ≤ ‖toC W hW‖ :=
    LinearMap.mkContinuous_norm_le _ (norm_nonneg (toC W hW)) _
  exact ((mulSmoothRaw W hW).le_opNorm u.1).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u.1))

/-- Spectral Sobolev regularity MemSob m on sphH and Casimir bootstrap. -/
private def eigVal (l : ℕ) : ℝ := 1 + ((l * (l + 1) : ℕ) : ℝ)

private lemma eigVal_pos (l : ℕ) : 0 < eigVal l := by dsimp [eigVal]; positivity
private lemma eigVal_ge_one (l : ℕ) : 1 ≤ eigVal l := by dsimp [eigVal]; linarith [Nat.cast_nonneg (α := ℝ) (l * (l + 1))]

private def MemSob (m : ℕ) (u : ↥sphH) : Prop :=
  ∀ α : List (Fin 3), α.length ≤ m → Summable (fun l : ℕ => ‖iterOm l α (projHarm l u.1)‖ ^ 2)

private lemma memSob_zero (u : ↥sphH) : MemSob 0 u := by
  intro α hα
  have : α = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hα)
  subst this; simpa [iterOm] using (bessel_projHarm u.1).1

private lemma memSob_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) {u : ↥sphH} (hu : MemSob m₂ u) :
    MemSob m₁ u := fun α hα => hu α (hα.trans h)

private lemma memSob_add {m : ℕ} {u v : ↥sphH} (hu : MemSob m u) (hv : MemSob m v) :
    MemSob m (u + v) := by
  intro α hα
  have hlin : ∀ l, iterOm l α (projHarm l (u.1 + v.1)) =
      iterOm l α (projHarm l u.1) + iterOm l α (projHarm l v.1) := by
    intro l; rw [map_add]
    induction α with
    | nil => rfl
    | cons k β ih =>
      change omOp k l (iterOm l β _) =
        omOp k l (iterOm l β (projHarm l u.1)) + omOp k l (iterOm l β (projHarm l v.1))
      rw [ih (le_trans (Nat.le_succ _) hα)]
      exact omOp_add k l (iterOm_mem l β (projHarm_mem l u.1))
        (iterOm_mem l β (projHarm_mem l v.1))
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun l => ?_)
    (Summable.mul_left 2 ((hu α hα).add (hv α hα)))
  change ‖iterOm l α (projHarm l (u.1 + v.1))‖ ^ 2 ≤ _
  rw [hlin l]
  have h1 := norm_add_le (iterOm l α (projHarm l u.1)) (iterOm l α (projHarm l v.1))
  have h2 : (‖iterOm l α (projHarm l u.1)‖ + ‖iterOm l α (projHarm l v.1)‖) ^ 2 ≤
      2 * (‖iterOm l α (projHarm l u.1)‖ ^ 2 + ‖iterOm l α (projHarm l v.1)‖ ^ 2) := by
    nlinarith [sq_nonneg (‖iterOm l α (projHarm l u.1)‖ - ‖iterOm l α (projHarm l v.1)‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

private lemma memSob_smooth {F : V3 → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ∀ m : ℕ, MemSob m ⟨liftC (toC F hF), Submodule.le_topologicalClosure _ ⟨_, rfl⟩⟩ := by
  have hproj_om : ∀ (k : Fin 3) {G : V3 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) (l : ℕ),
      omOp k l (projHarm l (liftC (toC G hG))) =
        projHarm l (liftC (toC (om k G) (om_contDiff k hG))) := by
    intro k G hG l
    have hdiff_orth : ∀ w ∈ harmSub l,
        ⟪omOp k l (projHarm l (liftC (toC G hG))) -
          projHarm l (liftC (toC (om k G) (om_contDiff k hG))), w⟫ = 0 := by
      intro w hw
      rw [inner_sub_left, omOp_skew k l (projHarm_mem l _) hw]
      obtain ⟨P, hPp, hwP⟩ := (mem_polyL2_iff l w).mp (harmSub_le_polyL2 l hw)
      let hPc := polySpan_contDiff hPp
      have ho1 := Submodule.starProjection_inner_eq_zero (liftC (toC G hG)) (omOp k l w) (omOp_mem k l hw)
      have ho2 := Submodule.starProjection_inner_eq_zero (liftC (toC (om k G) (om_contDiff k hG))) w hw
      rw [inner_sub_left] at ho1 ho2
      have hsk : ⟪liftC (toC (om k G) (om_contDiff k hG)), w⟫ =
          -⟪liftC (toC G hG), omOp k l w⟫ := by
        rw [omOp_eq_of_rep k l hw hPc hwP, hwP]; exact om_skew_symmetric k hG hPc
      dsimp only [projHarm] at ho1 ho2 ⊢; linarith
    have hmem := Submodule.sub_mem (harmSub l)
      (omOp_mem k l (projHarm_mem l (liftC (toC G hG))))
      (projHarm_mem l (liftC (toC (om k G) (om_contDiff k hG))))
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hdiff_orth _ hmem))
  have hiter : ∀ (α : List (Fin 3)) (l : ℕ),
      ∃ G : V3 → ℝ, ∃ hG : ContDiff ℝ (⊤ : ℕ∞) G,
        ∀ j : ℕ, iterOm j α (projHarm j (liftC (toC F hF))) =
          projHarm j (liftC (toC G hG)) := by
    intro α; induction α with
    | nil => exact fun _ => ⟨F, hF, fun _ => rfl⟩
    | cons k β ih =>
      intro _
      obtain ⟨G, hG, hGeq⟩ := ih 0
      exact ⟨om k G, om_contDiff k hG, fun j => by
        change omOp k j (iterOm j β _) = _; rw [hGeq j, hproj_om k hG j]⟩
  intro m α _
  obtain ⟨G, hG, hGeq⟩ := hiter α 0
  simp_rw [hGeq]
  exact (bessel_projHarm (liftC (toC G hG))).1

private noncomputable def weakOm (k : Fin 3) (u : ↥sphH) (hu : MemSob 1 u) : ↥sphH :=
  let hs : Summable (fun l => ‖omOp k l (projHarm l u.1)‖ ^ 2) := hu [k] (by simp)
  let hex := orthogonal_hasSum (fun l => omOp_mem k l (projHarm_mem l u.1)) hs
  ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩

private lemma projHarm_weakOm (k : Fin 3) (u : ↥sphH) (hu : MemSob 1 u) (l : ℕ) :
    projHarm l (weakOm k u hu).1 = omOp k l (projHarm l u.1) :=
  (Classical.choose_spec (orthogonal_hasSum
    (fun j => omOp_mem k j (projHarm_mem j u.1)) (hu [k] (by simp)))).2.2.1 l

private lemma weakOm_memSob {m : ℕ} (k : Fin 3) {u : ↥sphH} (hu : MemSob (m + 1) u) :
    MemSob m (weakOm k u (memSob_mono (by omega) hu)) := by
  intro α hα
  have heq : ∀ l, iterOm l α (projHarm l (weakOm k u (memSob_mono (by omega) hu)).1) =
      iterOm l (α ++ [k]) (projHarm l u.1) := by
    intro l; rw [projHarm_weakOm]; simp [iterOm, List.foldr_append]
  simp_rw [heq]
  exact hu (α ++ [k]) (by simp; omega)

private lemma weakOm_skew (k : Fin 3) (u : ↥sphH) (hu : MemSob 1 u)
    {G : V3 → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G) :
    ⟪(weakOm k u hu).1, liftC (toC G hG)⟫ =
      -⟪u.1, liftC (toC (om k G) (om_contDiff k hG))⟫ := by
  have hhas := (Classical.choose_spec (orthogonal_hasSum
    (fun j => omOp_mem k j (projHarm_mem j u.1)) (hu [k] (by simp)))).2.1
  have hlimL : Tendsto (fun L => ∑ l ∈ Finset.range (L + 1),
      ⟪omOp k l (projHarm l u.1), liftC (toC G hG)⟫) atTop
      (𝓝 ⟪(weakOm k u hu).1, liftC (toC G hG)⟫) := by
    have h1 := hhas.tendsto_sum_nat.comp (tendsto_atTop_mono Nat.le_succ tendsto_id)
    have hi : Tendsto (fun L => ⟪∑ l ∈ Finset.range (L + 1), omOp k l (projHarm l u.1),
        liftC (toC G hG)⟫) atTop (𝓝 ⟪(weakOm k u hu).1, liftC (toC G hG)⟫) :=
      Filter.Tendsto.inner (𝕜 := ℝ) h1 tendsto_const_nhds
    simpa [sum_inner] using hi
  have hlimR : Tendsto (fun L => -∑ l ∈ Finset.range (L + 1),
      ⟪projHarm l u.1, liftC (toC (om k G) (om_contDiff k hG))⟫) atTop
      (𝓝 (-⟪u.1, liftC (toC (om k G) (om_contDiff k hG))⟫)) := by
    simpa [sum_inner] using (Filter.Tendsto.inner (𝕜 := ℝ) (dense_poly_in_sphH u.1 u.2) tendsto_const_nhds).neg
  refine tendsto_nhds_unique hlimL (hlimR.congr fun L => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨F, hFp, hrep⟩ := (mem_polyL2_iff l (projHarm l u.1)).mp
    (harmSub_le_polyL2 l (projHarm_mem l u.1))
  rw [omOp_eq_of_rep k l (projHarm_mem l u.1) (polySpan_contDiff hFp) hrep,
    om_skew_symmetric k (polySpan_contDiff hFp) hG, ← hrep]

/-- Weak Leibniz rule: multiplication by W in C^infty preserves every MemSob m. -/
private lemma memSob_mulSmooth : ∀ (m : ℕ) {W : V3 → ℝ} (hW : ContDiff ℝ (⊤ : ℕ∞) W)
    {v : ↥sphH}, MemSob m v → MemSob m (mulSmooth W hW v) := by
  intro m; induction m with
  | zero => intro W hW v _; exact memSob_zero _
  | succ m ih =>
    intro W hW v hv
    have hv1 : MemSob 1 v := memSob_mono (by omega) hv
    have hprod_rule : ∀ (k : Fin 3) (l : ℕ),
        omOp k l (projHarm l (mulSmooth W hW v).1) =
          projHarm l ((mulSmooth (om k W) (om_contDiff k hW) v +
            mulSmooth W hW (weakOm k v hv1)).1) := by
      intro k l
      let z : ↥sphH := mulSmooth (om k W) (om_contDiff k hW) v + mulSmooth W hW (weakOm k v hv1)
      suffices hall : ∀ q ∈ harmSub l,
          ⟪omOp k l (projHarm l (mulSmooth W hW v).1) - projHarm l z.1, q⟫ = 0 by
        exact sub_eq_zero.mp (inner_self_eq_zero.mp
          (hall _ (Submodule.sub_mem _ (omOp_mem k l (projHarm_mem l _)) (projHarm_mem l _))))
      intro q hq
      obtain ⟨P, hPp, hqP⟩ := (mem_polyL2_iff l q).mp (harmSub_le_polyL2 l hq)
      let hPc := polySpan_contDiff hPp
      have ho1 := Submodule.starProjection_inner_eq_zero (mulSmooth W hW v).1 (omOp k l q) (omOp_mem k l hq)
      have ho2 := Submodule.starProjection_inner_eq_zero z.1 q hq
      rw [inner_sub_left] at ho1 ho2 ⊢
      rw [omOp_skew k l (projHarm_mem l _) hq]
      -- Compute <mulSmooth W v, omOp k l q> = -<z, q>
      have hleib : toC (om k (W * P)) (om_contDiff k (hW.mul hPc)) =
          toC (om k W) (om_contDiff k hW) * toC P hPc +
            toC W hW * toC (om k P) (om_contDiff k hPc) := by
        ext y; simp only [toC, om, ContinuousMap.coe_mk, ContinuousMap.add_apply,
          ContinuousMap.mul_apply]
        have hd := ((hW.differentiable infty_ne_zero y.1).hasFDerivAt.mul
          (hPc.differentiable infty_ne_zero y.1).hasFDerivAt).fderiv
        rw [hd]; simp only [add_apply, smul_apply, smul_eq_mul]; ring
      have hcalc : ⟪(mulSmooth W hW v).1, omOp k l q⟫ = -⟪z.1, q⟫ := by
        let sOmP : ↥sphH := ⟨liftC (toC (om k P) (om_contDiff k hPc)),
          Submodule.le_topologicalClosure _ ⟨_, rfl⟩⟩
        let sP : ↥sphH := ⟨liftC (toC P hPc), Submodule.le_topologicalClosure _ ⟨_, rfl⟩⟩
        rw [omOp_eq_of_rep k l hq hPc hqP]
        change ⟪(mulSmooth W hW v).1, sOmP.1⟫ = -⟪z.1, q⟫
        rw [mulSmooth_symm W hW v sOmP, mulSmooth_liftC,
          show toC W hW * toC (om k P) (om_contDiff k hPc) =
            toC (om k (W * P)) (om_contDiff k (hW.mul hPc)) -
              toC (om k W) (om_contDiff k hW) * toC P hPc by rw [hleib]; abel,
          map_sub, inner_sub_right]
        have hsk : ⟪v.1, liftC (toC (om k (W * P)) (om_contDiff k (hW.mul hPc)))⟫ =
            -⟪(weakOm k v hv1).1, liftC (toC (W * P) (hW.mul hPc))⟫ := by
          have h0 := weakOm_skew k v hv1 (hW.mul hPc)
          have h0' : ⟪(weakOm k v hv1).1, liftC (toC (W * P) (hW.mul hPc))⟫ =
              -⟪v.1, liftC (toC (om k (W * P)) (om_contDiff k (hW.mul hPc)))⟫ := h0
          linarith
        rw [hsk]
        have h1 : ⟪(weakOm k v hv1).1, liftC (toC (W * P) (hW.mul hPc))⟫ =
            ⟪(mulSmooth W hW (weakOm k v hv1)).1, sP.1⟫ := by
          rw [mulSmooth_symm, mulSmooth_liftC]; rfl
        have h2 : ⟪v.1, liftC (toC (om k W) (om_contDiff k hW) * toC P hPc)⟫ =
            ⟪(mulSmooth (om k W) (om_contDiff k hW) v).1, sP.1⟫ := by
          rw [mulSmooth_symm, mulSmooth_liftC]
        rw [h1, h2, hqP]
        change _ = -⟪(mulSmooth (om k W) (om_contDiff k hW) v).1 +
          (mulSmooth W hW (weakOm k v hv1)).1, sP.1⟫
        rw [inner_add_left]; ring
      dsimp only [projHarm] at ho1 ho2 ⊢; linarith
    intro α hα
    rcases α.eq_nil_or_concat with rfl | ⟨β, k, rfl⟩
    · simpa [iterOm] using (bessel_projHarm _).1
    · have hβ : β.length ≤ m := by simp at hα; omega
      let z : ↥sphH := mulSmooth (om k W) (om_contDiff k hW) v + mulSmooth W hW (weakOm k v hv1)
      have hz_sob : MemSob m z := memSob_add
        (ih (om_contDiff k hW) (memSob_mono (Nat.le_succ m) hv))
        (ih hW (weakOm_memSob k hv))
      have heq : ∀ l, iterOm l (β.concat k) (projHarm l (mulSmooth W hW v).1) =
          iterOm l β (projHarm l z.1) := by
        intro l
        rw [List.concat_eq_append, iterOm, List.foldr_append, List.foldr_cons, List.foldr_nil,
          hprod_rule k l]; rfl
      simp_rw [heq]
      exact hz_sob β hβ

/-- Casimir H^m -> H^{m+2} elliptic gain for (1 - Delta_{S^2}) u = r. -/
private lemma casimir_elliptic_gain {m : ℕ} {u r : ↥sphH}
    (heq : ∀ l : ℕ, eigVal l • projHarm l u.1 = projHarm l r.1)
    (hr : MemSob m r) : MemSob (m + 2) u := by
  have hcomm : ∀ (l : ℕ) (α : List (Fin 3)) (c : ℝ) {x : L2Shell}, x ∈ harmSub l →
      iterOm l α (c • x) = c • iterOm l α x := by
    intro l α c x hx
    induction α with
    | nil => rfl
    | cons k β ih =>
      change omOp k l (iterOm l β (c • x)) = c • omOp k l (iterOm l β x); rw [ih]
      exact omOp_smul k l c (iterOm_mem l β hx)
  intro α hα
  by_cases hle : α.length ≤ m
  · refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun l => ?_) (hr α hle)
    have h1 : ‖iterOm l α (projHarm l r.1)‖ = eigVal l * ‖iterOm l α (projHarm l u.1)‖ := by
      rw [← heq l, hcomm l α (eigVal l) (projHarm_mem l u.1), norm_smul,
        Real.norm_of_nonneg (eigVal_pos l).le]
    have h2 : ‖iterOm l α (projHarm l u.1)‖ ≤ ‖iterOm l α (projHarm l r.1)‖ := by
      rw [h1]; exact le_mul_of_one_le_left (norm_nonneg _) (eigVal_ge_one l)
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  · rcases α with _ | ⟨k₁, _ | ⟨k₂, β⟩⟩
    · exact False.elim (hle (by simp))
    · -- length 1 > m means m = 0
      have hm0 : m = 0 := by simp at hα hle; omega
      subst hm0
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun l => ?_) (hr [] (by simp))
      have h1 : ‖omOp k₁ l (projHarm l u.1)‖ ^ 2 ≤
          ((l * (l + 1) : ℕ) : ℝ) * ‖projHarm l u.1‖ ^ 2 :=
        (Finset.single_le_sum (f := fun j : Fin 3 => ‖omOp j l (projHarm l u.1)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k₁)).trans_eq
          (sum_norm_sq_omOp l (projHarm_mem l u.1))
      have h2 : ((l * (l + 1) : ℕ) : ℝ) ≤ (eigVal l) ^ 2 := by
        dsimp [eigVal]; nlinarith [Nat.cast_nonneg (α := ℝ) (l * (l + 1))]
      have h3 : ‖projHarm l r.1‖ ^ 2 = (eigVal l) ^ 2 * ‖projHarm l u.1‖ ^ 2 := by
        rw [← heq l, norm_smul, Real.norm_of_nonneg (eigVal_pos l).le, mul_pow]
      simp only [iterOm, List.foldr_cons, List.foldr_nil]
      rw [h3]; exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    · have hβ : β.length ≤ m := by simp at hα; omega
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun l => ?_) (hr β hβ)
      let x := iterOm l β (projHarm l u.1)
      have hx : x ∈ harmSub l := iterOm_mem l β (projHarm_mem l u.1)
      have hcas := casimir_iter_norm_sq l 2 hx
      let idx : Fin 2 → Fin 3 := ![k₁, k₂]
      have hsingle : ‖omOp k₁ l (omOp k₂ l x)‖ ^ 2 ≤
          (((l * (l + 1) : ℕ) : ℝ) ^ 2) * ‖x‖ ^ 2 := by
        rw [← hcas]
        have hval : (List.ofFn idx).foldr (fun k acc => omOp k l acc) x =
            omOp k₁ l (omOp k₂ l x) := by simp [idx, List.ofFn_succ]
        rw [← hval]
        exact Finset.single_le_sum (f := fun g : Fin 2 → Fin 3 => ‖(List.ofFn g).foldr (fun j acc => omOp j l acc) (iterOm l β (projHarm l u.1))‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ idx)
      have hr_norm : ‖iterOm l β (projHarm l r.1)‖ ^ 2 = (eigVal l) ^ 2 * ‖x‖ ^ 2 := by
        rw [← heq l, hcomm l β (eigVal l) (projHarm_mem l u.1), norm_smul,
          Real.norm_of_nonneg (eigVal_pos l).le, mul_pow]
      have hle_eig : ((l * (l + 1) : ℕ) : ℝ) ^ 2 ≤ (eigVal l) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by dsimp [eigVal]; linarith) 2
      change ‖omOp k₁ l (omOp k₂ l x)‖ ^ 2 ≤ ‖iterOm l β (projHarm l r.1)‖ ^ 2
      rw [hr_norm]
      exact hsingle.trans (mul_le_mul_of_nonneg_right hle_eig (sq_nonneg _))

private lemma rapid_decay_of_all_memSob {u : ↥sphH} (hu : ∀ m, MemSob m u) (m : ℕ) :
    Summable (fun l : ℕ => ((l + 1 : ℕ) : ℝ) ^ m * ‖projHarm l u.1‖) := by
  let M : ℕ := m + 2
  have hsum_sq : Summable (fun l : ℕ => (((l * (l + 1) : ℕ) : ℝ) ^ M) * ‖projHarm l u.1‖ ^ 2) := by
    have heq : (fun l : ℕ => (((l * (l + 1) : ℕ) : ℝ) ^ M) * ‖projHarm l u.1‖ ^ 2) =
        fun l : ℕ => ∑ α : Fin M → Fin 3, ‖iterOm l (List.ofFn α) (projHarm l u.1)‖ ^ 2 := by
      ext l; exact (casimir_iter_norm_sq l M (projHarm_mem l u.1)).symm
    rw [heq]
    exact summable_sum fun α _ => hu M (List.ofFn α) (by simp [M])
  have hlp2 : Summable (fun l : ℕ => ((l + 1 : ℕ) : ℝ) ^ (2 * M) * ‖projHarm l u.1‖ ^ 2) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun l => ?_)
      (Summable.mul_left ((2 : ℝ) ^ M) ((summable_nat_add_iff 1).mpr hsum_sq))
    have hbase : ((l + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * (((l + 1) * (l + 1 + 1) : ℕ) : ℝ) := by
      push_cast; nlinarith
    have hpow : ((l + 1 + 1 : ℕ) : ℝ) ^ (2 * M) ≤
        (2 : ℝ) ^ M * (((l + 1) * (l + 1 + 1) : ℕ) : ℝ) ^ M := by
      rw [pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hbase M
    calc ((l + 1 + 1 : ℕ) : ℝ) ^ (2 * M) * ‖projHarm (l + 1) u.1‖ ^ 2
        ≤ ((2 : ℝ) ^ M * (((l + 1) * (l + 1 + 1) : ℕ) : ℝ) ^ M) * ‖projHarm (l + 1) u.1‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = (2 : ℝ) ^ M * ((((l + 1) * (l + 1 + 1) : ℕ) : ℝ) ^ M * ‖projHarm (l + 1) u.1‖ ^ 2) := by
          ring
  have hinv2 : Summable (fun l : ℕ => (1 : ℝ) / ((l + 1 : ℕ) : ℝ) ^ 2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun l => ?_) (hlp2.add hinv2)
  -- AM-GM: (l+1)^m ||p|| = ((l+1)^{m+2} ||p||) * (l+1)^{-2} <= a^2 + b^2
  have hl1 : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
  have hl_ge1 : (1 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos l
  let a : ℝ := ((l + 1 : ℕ) : ℝ) ^ M * ‖projHarm l u.1‖
  let b : ℝ := 1 / ((l + 1 : ℕ) : ℝ)
  have hprod : ((l + 1 : ℕ) : ℝ) ^ m * ‖projHarm l u.1‖ ≤ a * b := by
    have : a * b = ((l + 1 : ℕ) : ℝ) ^ (m + 1) * ‖projHarm l u.1‖ := by
      dsimp [a, b, M]; rw [pow_succ]; field_simp
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hl_ge1
  have ham : a * b ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have ha2 : a ^ 2 = ((l + 1 : ℕ) : ℝ) ^ (2 * M) * ‖projHarm l u.1‖ ^ 2 := by
    dsimp [a]; rw [mul_pow, ← pow_mul, mul_comm M 2]
  have hb2 : b ^ 2 = 1 / ((l + 1 : ℕ) : ℝ) ^ 2 := by dsimp [b]; ring
  linarith

/-- Build the bounded resolvent-drift operator K = (I + D_X)(I - Delta_{S^2})^{-1} on sphH
and deduce finrank(opCokernel n P Q) <= 1. -/
private lemma exists_spectral_clm (op : ℕ → L2Shell → L2Shell) (C : ℝ) (hC : 0 ≤ C)
    (hmem : ∀ l x, x ∈ harmSub l → op l x ∈ harmSub l)
    (hadd : ∀ l x y, x ∈ harmSub l → y ∈ harmSub l → op l (x + y) = op l x + op l y)
    (hsmul : ∀ (l : ℕ) (c : ℝ) (x : L2Shell), x ∈ harmSub l → op l (c • x) = c • op l x)
    (hbd : ∀ l x, x ∈ harmSub l → ‖op l x‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2) :
    ∃ T : ↥sphH →L[ℝ] ↥sphH,
      (∀ ξ l, projHarm l (T ξ).1 = op l (projHarm l ξ.1)) ∧
      (∀ ξ, ‖T ξ‖ ≤ C * ‖ξ‖) := by
  have hsum : ∀ ξ : ↥sphH, Summable (fun l => ‖op l (projHarm l ξ.1)‖ ^ 2) := fun ξ =>
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun l => hbd l _ (projHarm_mem l ξ.1))
      (Summable.mul_left (C ^ 2) (bessel_projHarm ξ.1).1)
  have hex : ∀ ξ : ↥sphH, ∃ s : L2Shell, s ∈ sphH ∧
      (∀ l, projHarm l s = op l (projHarm l ξ.1)) ∧
      ‖s‖ ^ 2 = ∑' l, ‖op l (projHarm l ξ.1)‖ ^ 2 := fun ξ => by
    obtain ⟨s, hs, _, hp, hn⟩ := orthogonal_hasSum
      (fun l => hmem l _ (projHarm_mem l ξ.1)) (hsum ξ)
    exact ⟨s, hs, hp, hn⟩
  let fn : ↥sphH → ↥sphH := fun ξ => ⟨Classical.choose (hex ξ), (Classical.choose_spec (hex ξ)).1⟩
  have hfn_proj : ∀ ξ l, projHarm l (fn ξ).1 = op l (projHarm l ξ.1) :=
    fun ξ => (Classical.choose_spec (hex ξ)).2.1
  have hfn_norm : ∀ ξ, ‖fn ξ‖ ≤ C * ‖ξ‖ := fun ξ => by
    have hsq : ‖(fn ξ).1‖ ^ 2 ≤ (C * ‖ξ.1‖) ^ 2 := by
      rw [(Classical.choose_spec (hex ξ)).2.2, mul_pow]
      calc ∑' l, ‖op l (projHarm l ξ.1)‖ ^ 2
          ≤ ∑' l, C ^ 2 * ‖projHarm l ξ.1‖ ^ 2 :=
            Summable.tsum_le_tsum (fun l => hbd l _ (projHarm_mem l ξ.1)) (hsum ξ)
              (Summable.mul_left (C ^ 2) (bessel_projHarm ξ.1).1)
        _ = C ^ 2 * ∑' l, ‖projHarm l ξ.1‖ ^ 2 := tsum_mul_left
        _ ≤ C ^ 2 * ‖ξ.1‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (bessel_projHarm ξ.1).2 (sq_nonneg C)
    exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg ξ.1))
  have heq_sphH : ∀ u v : ↥sphH, (∀ l, projHarm l u.1 = projHarm l v.1) → u = v := by
    intro u v hp; apply Subtype.ext
    exact tendsto_nhds_unique (dense_poly_in_sphH u.1 u.2)
      ((dense_poly_in_sphH v.1 v.2).congr fun N => Finset.sum_congr rfl fun l _ => (hp l).symm)
  let lin : ↥sphH →ₗ[ℝ] ↥sphH :=
    { toFun := fn
      map_add' := fun ξ η => heq_sphH _ _ fun l => by
        change projHarm l (fn (ξ + η)).1 = projHarm l ((fn ξ).1 + (fn η).1)
        rw [hfn_proj, show (ξ + η).1 = ξ.1 + η.1 from rfl, map_add, map_add, hfn_proj, hfn_proj]
        exact hadd l _ _ (projHarm_mem l ξ.1) (projHarm_mem l η.1)
      map_smul' := fun c ξ => heq_sphH _ _ fun l => by
        change projHarm l (fn (c • ξ)).1 = projHarm l (c • (fn ξ).1)
        rw [hfn_proj, show (c • ξ).1 = c • ξ.1 from rfl, map_smul, map_smul, hfn_proj]
        exact hsmul l c _ (projHarm_mem l ξ.1) }
  exact ⟨lin.mkContinuous C hfn_norm, hfn_proj, hfn_norm⟩

private noncomputable def driftCoeff (X : V3 → V3) (k : Fin 3) (z : V3) : ℝ :=
  match k with
  | 0 => z 1 * (X z) 2 - z 2 * (X z) 1
  | 1 => z 2 * (X z) 0 - z 0 * (X z) 2
  | 2 => z 0 * (X z) 1 - z 1 * (X z) 0

private lemma exists_fredholm_kop (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    let X : V3 → V3 := poincareField n P Q
    let hXs : ContDiff ℝ (⊤ : ℕ∞) X := poincareField_contDiff n P Q
    ∃ (R0 : ↥sphH →L[ℝ] ↥sphH),
      (∀ ξ l, projHarm l (R0 ξ).1 = (eigVal l)⁻¹ • projHarm l ξ.1) ∧
    ∃ (Dk : Fin 3 → ↥sphH →L[ℝ] ↥sphH),
      (∀ k ξ l, projHarm l (Dk k ξ).1 = (eigVal l)⁻¹ • omOp k l (projHarm l ξ.1)) ∧
    ∃ (Kop : ↥sphH →L[ℝ] ↥sphH),
      (∀ (hWs : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (driftCoeff X k)) (ξ : ↥sphH),
        (Kop ξ).1 = (R0 ξ).1 + (∑ k : Fin 3, mulSmooth (driftCoeff X k) (hWs k) (Dk k ξ)).1) ∧
    ∃ (Fop : ↥sphH →L[ℝ] ↥sphH),
      Module.Finite ℝ ↥(LinearMap.range Fop.toLinearMap) ∧
      ‖Kop - Fop‖ ≤ 1 / 2 ∧
      (∀ (F : V3 → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F),
        let H1 : V3 → ℝ := fun z => F z - sphereLaplacian F z
        let hH1 : ContDiff ℝ (⊤ : ℕ∞) H1 := hF.sub (sphereLaplacian_contDiff hF)
        let ξ : ↥sphH := ⟨liftC (toC H1 hH1), Submodule.le_topologicalClosure _ ⟨_, rfl⟩⟩
        (R0 ξ).1 = liftC (toC F hF) ∧
        ((1 - Kop) ξ).1 = -liftC (toC (driftLaplacian X F) (driftLaplacian_contDiff hXs hF))) := by
  intro X hXs
  have hXt : IsTangentField X := poincareField_tangent n P Q
  let W : Fin 3 → V3 → ℝ := driftCoeff X
  have hWs : ∀ k : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (W k) := by
    intro k; fin_cases k <;>
      exact ((coord_contDiff _).mul ((coord_contDiff _).comp hXs)).sub
        ((coord_contDiff _).mul ((coord_contDiff _).comp hXs))
  -- Define R0 : sphH ->L sphH and Dk : sphH ->L sphH (Omega_k o R0)
  have hR0_sum : ∀ ξ : ↥sphH, Summable (fun l => ‖(eigVal l)⁻¹ • projHarm l ξ.1‖ ^ 2) := fun ξ =>
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun l => by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (eigVal_pos l).le), mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (inv_nonneg.mpr (eigVal_pos l).le) (inv_le_one_of_one_le₀ (eigVal_ge_one l))))
      (bessel_projHarm ξ.1).1
  have hDk_sum : ∀ (k : Fin 3) (ξ : ↥sphH),
      Summable (fun l => ‖(eigVal l)⁻¹ • omOp k l (projHarm l ξ.1)‖ ^ 2) := fun k ξ =>
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun l => by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (eigVal_pos l).le), mul_pow]
      have h1 : ‖omOp k l (projHarm l ξ.1)‖ ^ 2 ≤ ((l * (l + 1) : ℕ) : ℝ) * ‖projHarm l ξ.1‖ ^ 2 :=
        (Finset.single_le_sum (f := fun j : Fin 3 => ‖omOp j l _‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans_eq
          (sum_norm_sq_omOp l (projHarm_mem l ξ.1))
      have h2 : (eigVal l)⁻¹ ^ 2 * ((l * (l + 1) : ℕ) : ℝ) ≤ 1 := by
        rw [inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos (eigVal_pos l)), mul_one]
        dsimp [eigVal]; nlinarith [Nat.cast_nonneg (α := ℝ) (l * (l + 1))]
      calc (eigVal l)⁻¹ ^ 2 * ‖omOp k l (projHarm l ξ.1)‖ ^ 2
          ≤ ((eigVal l)⁻¹ ^ 2 * ((l * (l + 1) : ℕ) : ℝ)) * ‖projHarm l ξ.1‖ ^ 2 := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ 1 * ‖projHarm l ξ.1‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = ‖projHarm l ξ.1‖ ^ 2 := one_mul _)
      (bessel_projHarm ξ.1).1
  -- Build a generic spectral operator helper for v_l(xi) in harmSub l with ||v_l(xi)||^2 <= c_l^2 ||projHarm l xi||^2
  obtain ⟨R0, hR0_proj, _⟩ := exists_spectral_clm (fun l x => (eigVal l)⁻¹ • x) 1 zero_le_one
    (fun l x hx => Submodule.smul_mem _ _ hx)
    (fun _ _ _ _ _ => smul_add _ _ _)
    (fun _ c x _ => smul_comm _ c x)
    (fun l x _ => by
      rw [one_pow, one_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (eigVal_pos l).le),
        mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (inv_nonneg.mpr (eigVal_pos l).le) (inv_le_one_of_one_le₀ (eigVal_ge_one l))))
  have hDk_ex : ∀ k : Fin 3, ∃ Dk : ↥sphH →L[ℝ] ↥sphH,
      (∀ ξ l, projHarm l (Dk ξ).1 = (eigVal l)⁻¹ • omOp k l (projHarm l ξ.1)) ∧
      (∀ (L : ℕ) (ξ : ↥sphH), (∀ l ≤ L, projHarm l ξ.1 = 0) →
        ‖Dk ξ‖ ≤ ((L + 1 : ℕ) : ℝ)⁻¹ * ‖ξ‖) := by
    intro k
    obtain ⟨Dk, hDk_proj, _⟩ := exists_spectral_clm (fun l x => (eigVal l)⁻¹ • omOp k l x) 1 zero_le_one
      (fun l x hx => Submodule.smul_mem _ _ (omOp_mem k l hx))
      (fun l x y hx hy => by rw [omOp_add k l hx hy, smul_add])
      (fun l c x hx => by rw [omOp_smul k l c hx, smul_comm])
      (fun l x hx => by
        rw [one_pow, one_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (eigVal_pos l).le),
          mul_pow]
        have h1 : ‖omOp k l x‖ ^ 2 ≤ ((l * (l + 1) : ℕ) : ℝ) * ‖x‖ ^ 2 :=
          (Finset.single_le_sum (f := fun j : Fin 3 => ‖omOp j l _‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans_eq
            (sum_norm_sq_omOp l hx)
        have h2 : (eigVal l)⁻¹ ^ 2 * ((l * (l + 1) : ℕ) : ℝ) ≤ 1 := by
          rw [inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos (eigVal_pos l)), mul_one]
          dsimp [eigVal]; nlinarith [Nat.cast_nonneg (α := ℝ) (l * (l + 1))]
        calc (eigVal l)⁻¹ ^ 2 * ‖omOp k l x‖ ^ 2
            ≤ ((eigVal l)⁻¹ ^ 2 * ((l * (l + 1) : ℕ) : ℝ)) * ‖x‖ ^ 2 := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ 1 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
          _ = ‖x‖ ^ 2 := one_mul _)
    refine ⟨Dk, hDk_proj, fun L ξ hvan => ?_⟩
    have hsq : ‖(Dk ξ).1‖ ^ 2 ≤ (((L + 1 : ℕ) : ℝ)⁻¹ * ‖ξ.1‖) ^ 2 := by
      have hparseval : ‖(Dk ξ).1‖ ^ 2 = ∑' l, ‖projHarm l (Dk ξ).1‖ ^ 2 := by
        have hlim := dense_poly_in_sphH (Dk ξ).1 (Dk ξ).2
        have hpy : ∀ N, ‖∑ l ∈ Finset.range (N + 1), projHarm l (Dk ξ).1‖ ^ 2 =
            ∑ l ∈ Finset.range (N + 1), ‖projHarm l (Dk ξ).1‖ ^ 2 := fun N =>
          norm_sum_sq_real fun i _ j _ hij =>
            harmSub_orthogonal hij (projHarm_mem i _) (projHarm_mem j _)
        have hsub := (bessel_projHarm (Dk ξ).1).1.hasSum.tendsto_sum_nat.comp
          (tendsto_atTop_mono Nat.le_succ tendsto_id)
        exact tendsto_nhds_unique ((hlim.norm.pow 2).congr hpy) hsub
      rw [hparseval, mul_pow]
      calc ∑' l, ‖projHarm l (Dk ξ).1‖ ^ 2
          ≤ ∑' l, ((L + 1 : ℕ) : ℝ)⁻¹ ^ 2 * ‖projHarm l ξ.1‖ ^ 2 := by
            refine (bessel_projHarm (Dk ξ).1).1.tsum_le_tsum (fun l => ?_)
              (Summable.mul_left _ (bessel_projHarm ξ.1).1)
            rw [hDk_proj]
            by_cases hl : l ≤ L
            · simp [hvan l hl, omOp_smul k l 0 (Submodule.zero_mem _) |> fun h => by
                simpa using h]
            · have hgt : L + 1 ≤ l := by omega
              have hcast : ((L + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hgt
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (eigVal_pos l).le), mul_pow]
              have h1 : ‖omOp k l (projHarm l ξ.1)‖ ^ 2 ≤
                  ((l * (l + 1) : ℕ) : ℝ) * ‖projHarm l ξ.1‖ ^ 2 :=
                (Finset.single_le_sum (f := fun j : Fin 3 => ‖omOp j l _‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans_eq
                  (sum_norm_sq_omOp l (projHarm_mem l ξ.1))
              have h2 : (eigVal l)⁻¹ ^ 2 * ((l * (l + 1) : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by
                have hLp : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) ^ 2 := by positivity
                rw [inv_pow, inv_pow, ← one_div, ← one_div, mul_comm, mul_one_div,
                  div_le_div_iff₀ (sq_pos_of_pos (eigVal_pos l)) hLp, one_mul]
                dsimp [eigVal]; push_cast
                have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
                have hL1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos L
                have hll : ((L + 1 : ℕ) : ℝ) ^ 2 ≤ (l : ℝ) * ((l : ℝ) + 1) := by
                  have hsq' : ((L + 1 : ℕ) : ℝ) ^ 2 ≤ (l : ℝ) ^ 2 :=
                    pow_le_pow_left₀ (by positivity) hcast 2
                  nlinarith
                set tv : ℝ := (l : ℝ) * ((l : ℝ) + 1)
                have ht0 : 0 ≤ tv := by positivity
                have hmul : tv * ((L + 1 : ℕ) : ℝ) ^ 2 ≤ tv * tv := mul_le_mul_of_nonneg_left hll ht0
                have hexp : (1 + tv) ^ 2 = 1 + 2 * tv + tv * tv := by ring
                push_cast at hmul; linarith
              calc (eigVal l)⁻¹ ^ 2 * ‖omOp k l (projHarm l ξ.1)‖ ^ 2
                  ≤ ((eigVal l)⁻¹ ^ 2 * ((l * (l + 1) : ℕ) : ℝ)) * ‖projHarm l ξ.1‖ ^ 2 := by
                    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
                _ ≤ ((L + 1 : ℕ) : ℝ)⁻¹ ^ 2 * ‖projHarm l ξ.1‖ ^ 2 :=
                    mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
        _ = ((L + 1 : ℕ) : ℝ)⁻¹ ^ 2 * ∑' l, ‖projHarm l ξ.1‖ ^ 2 := tsum_mul_left
        _ ≤ ((L + 1 : ℕ) : ℝ)⁻¹ ^ 2 * ‖ξ.1‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (bessel_projHarm ξ.1).2 (by positivity)
    exact le_of_sq_le_sq hsq (by positivity)
  let Dk : Fin 3 → (↥sphH →L[ℝ] ↥sphH) := fun k => Classical.choose (hDk_ex k)
  have hDk_proj : ∀ k ξ l, projHarm l (Dk k ξ).1 = (eigVal l)⁻¹ • omOp k l (projHarm l ξ.1) :=
    fun k => (Classical.choose_spec (hDk_ex k)).1
  have hDk_tail : ∀ k L ξ, (∀ l ≤ L, projHarm l ξ.1 = 0) →
      ‖Dk k ξ‖ ≤ ((L + 1 : ℕ) : ℝ)⁻¹ * ‖ξ‖ :=
    fun k => (Classical.choose_spec (hDk_ex k)).2
  -- Full operator K = R0 + sum_{k : Fin 3} mulSmooth (W k) o Dk k
  let Kop : ↥sphH →L[ℝ] ↥sphH :=
    R0 + ∑ k : Fin 3, (mulSmooth (W k) (hWs k)).comp (Dk k)
  -- Finite-rank truncation P_L on sphH
  let cutP : ℕ → (↥sphH →L[ℝ] ↥sphH) := fun L =>
    ∑ l ∈ Finset.range (L + 1),
      (projHarm l).restrict fun ξ _ => harmSub_le_sphH l (projHarm_mem l ξ)
  have hcutP_fin : ∀ L, Module.Finite ℝ ↥(LinearMap.range (Kop.comp (cutP L)).toLinearMap) := by
    intro L
    let subL : Submodule ℝ ↥sphH := (polyL2 L).comap sphH.subtype
    have hfin_subL : Module.Finite ℝ ↥subL := by
      let emb : ↥subL →ₗ[ℝ] ↥(polyL2 L) :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      refine Module.Finite.of_injective emb fun x y h => ?_
      have hv : x.1.1 = y.1.1 := congr_arg (Subtype.val : ↥(polyL2 L) → L2Shell) h
      exact Subtype.ext (Subtype.ext hv)
    have hrange_sub : LinearMap.range (cutP L).toLinearMap ≤ subL := by
      rintro _ ⟨ξ, rfl⟩
      change (cutP L ξ).1 ∈ polyL2 L
      have hcoe : (cutP L ξ).1 = ∑ l ∈ Finset.range (L + 1), projHarm l ξ.1 := by
        simp only [cutP, sum_apply, AddSubmonoidClass.coe_finsetSum]; rfl
      rw [hcoe]
      rw [sum_projHarm_eq_polyProj]; exact Submodule.starProjection_apply_mem _ _
    have : Module.Finite ℝ ↥subL := hfin_subL
    have : Module.Finite ℝ ↥(LinearMap.range (cutP L).toLinearMap) :=
      Submodule.finiteDimensional_of_le hrange_sub
    have heq : LinearMap.range (Kop.comp (cutP L)).toLinearMap =
        Submodule.map Kop.toLinearMap (LinearMap.range (cutP L).toLinearMap) :=
      LinearMap.range_comp _ _
    rw [heq]; exact Module.Finite.map _ _
  -- Choose L large so ||Kop - Kop o cutP L|| <= 1/2
  let Ctot : ℝ := 1 + ∑ k : Fin 3, ‖toC (W k) (hWs k)‖
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * Ctot)
  have hL_tail : ‖Kop - Kop.comp (cutP L)‖ ≤ 1 / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun ξ => ?_
    let η : ↥sphH := ξ - cutP L ξ
    have hη_van : ∀ l ≤ L, projHarm l η.1 = 0 := by
      intro l hl
      have hcoe : η.1 = ξ.1 - ∑ j ∈ Finset.range (L + 1), projHarm j ξ.1 := by
        change ξ.1 - (cutP L ξ).1 = _
        simp only [cutP, sum_apply, AddSubmonoidClass.coe_finsetSum]; rfl
      rw [hcoe, map_sub, map_sum, Finset.sum_eq_single_of_mem l
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))]
      · have hs : (harmSub l).starProjection (projHarm l ξ.1) = projHarm l ξ.1 :=
          Submodule.starProjection_eq_self_iff.mpr (projHarm_mem l ξ.1)
        change (harmSub l).starProjection ξ.1 - (harmSub l).starProjection (projHarm l ξ.1) = 0
        rw [hs]; exact sub_self _
      · intro j _ hjl
        exact (Submodule.starProjection_apply_eq_zero_iff (harmSub l)).mpr
          ((Submodule.mem_orthogonal _ _).mpr fun w hw =>
            harmSub_orthogonal hjl.symm hw (projHarm_mem j ξ.1))
    have hη_norm : ‖η‖ ≤ ‖ξ‖ := by
      have hcoe : η.1 = ξ.1 - ∑ j ∈ Finset.range (L + 1), projHarm j ξ.1 := by
        change ξ.1 - (cutP L ξ).1 = _
        simp only [cutP, sum_apply, AddSubmonoidClass.coe_finsetSum]; rfl
      change ‖η.1‖ ≤ ‖ξ.1‖; rw [hcoe]
      rw [sum_projHarm_eq_polyProj]
      have ho := Submodule.starProjection_inner_eq_zero ξ.1 ((polyL2 L).starProjection ξ.1)
        (Submodule.starProjection_apply_mem _ _)
      have hp : ‖ξ.1‖ ^ 2 = ‖ξ.1 - (polyL2 L).starProjection ξ.1‖ ^ 2 +
          ‖(polyL2 L).starProjection ξ.1‖ ^ 2 := by
        conv_lhs => rw [show ξ.1 = (ξ.1 - (polyL2 L).starProjection ξ.1) +
          (polyL2 L).starProjection ξ.1 by abel]
        rw [norm_add_sq_real, ho]; ring
      exact le_of_sq_le_sq (by linarith [sq_nonneg ‖(polyL2 L).starProjection ξ.1‖]) (norm_nonneg _)
    have hR0_η : ‖R0 η‖ ≤ ((L + 1 : ℕ) : ℝ)⁻¹ * ‖η‖ := by
      have hparseval : ‖(R0 η).1‖ ^ 2 = ∑' l, ‖projHarm l (R0 η).1‖ ^ 2 := by
        have hlim := dense_poly_in_sphH (R0 η).1 (R0 η).2
        have hpy : ∀ N, ‖∑ l ∈ Finset.range (N + 1), projHarm l (R0 η).1‖ ^ 2 =
            ∑ l ∈ Finset.range (N + 1), ‖projHarm l (R0 η).1‖ ^ 2 := fun N =>
          norm_sum_sq_real fun i _ j _ hij =>
            harmSub_orthogonal hij (projHarm_mem i _) (projHarm_mem j _)
        exact tendsto_nhds_unique ((hlim.norm.pow 2).congr hpy)
          ((bessel_projHarm (R0 η).1).1.hasSum.tendsto_sum_nat.comp
            (tendsto_atTop_mono Nat.le_succ tendsto_id))
      have hsq : ‖(R0 η).1‖ ^ 2 ≤ (((L + 1 : ℕ) : ℝ)⁻¹ * ‖η.1‖) ^ 2 := by
        rw [hparseval, mul_pow]
        calc ∑' l, ‖projHarm l (R0 η).1‖ ^ 2
            ≤ ∑' l, ((L + 1 : ℕ) : ℝ)⁻¹ ^ 2 * ‖projHarm l η.1‖ ^ 2 := by
              refine (bessel_projHarm (R0 η).1).1.tsum_le_tsum (fun l => ?_)
                (Summable.mul_left _ (bessel_projHarm η.1).1)
              rw [hR0_proj]
              by_cases hl : l ≤ L
              · simp [hη_van l hl]
              · have hgt : L + 1 ≤ l := by omega
                have hc : ((L + 1 : ℕ) : ℝ) ≤ eigVal l := by
                  have h1 : ((L + 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast hgt
                  have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
                  have h2 : (l : ℝ) ≤ (l : ℝ) * ((l : ℝ) + 1) :=
                    le_mul_of_one_le_right hl0 (by linarith)
                  have h3 : (l : ℝ) * ((l : ℝ) + 1) = ((l * (l + 1) : ℕ) : ℝ) := by push_cast; ring
                  dsimp only [eigVal]; linarith
                rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (eigVal_pos l).le), mul_pow]
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (inv_nonneg.mpr (eigVal_pos l).le)
                    (inv_anti₀ (by positivity) hc) 2) (sq_nonneg _)
          _ = ((L + 1 : ℕ) : ℝ)⁻¹ ^ 2 * ∑' l, ‖projHarm l η.1‖ ^ 2 := tsum_mul_left
          _ ≤ ((L + 1 : ℕ) : ℝ)⁻¹ ^ 2 * ‖η.1‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (bessel_projHarm η.1).2 (by positivity)
      exact le_of_sq_le_sq hsq (by positivity)
    have hKη : (Kop - Kop.comp (cutP L)) ξ = Kop η := by
      simp [η, map_sub]
    rw [hKη]
    have hKop_le : ‖Kop η‖ ≤ ‖R0 η‖ + ∑ k : Fin 3, ‖mulSmooth (W k) (hWs k) (Dk k η)‖ := by
      simp only [Kop, add_apply, sum_apply, ContinuousLinearMap.comp_apply]
      have h1 := norm_add_le (R0 η) (∑ k : Fin 3, mulSmooth (W k) (hWs k) (Dk k η))
      have h2 := norm_sum_le Finset.univ (fun k : Fin 3 => mulSmooth (W k) (hWs k) (Dk k η))
      linarith
    calc ‖Kop η‖
        ≤ ‖R0 η‖ + ∑ k : Fin 3, ‖mulSmooth (W k) (hWs k) (Dk k η)‖ := hKop_le
      _ ≤ ((L + 1 : ℕ) : ℝ)⁻¹ * ‖η‖ +
          ∑ k : Fin 3, ‖toC (W k) (hWs k)‖ * (((L + 1 : ℕ) : ℝ)⁻¹ * ‖η‖) :=
            add_le_add hR0_η (Finset.sum_le_sum fun k _ =>
              (norm_mulSmooth_le (W k) (hWs k) _).trans
                (mul_le_mul_of_nonneg_left (hDk_tail k L η hη_van) (norm_nonneg _)))
      _ = (Ctot * ((L + 1 : ℕ) : ℝ)⁻¹) * ‖η‖ := by
            dsimp [Ctot]; simp only [Fin.sum_univ_three]; ring
      _ ≤ (1 / 2) * ‖ξ‖ := by
            have hC0 : 0 ≤ Ctot := add_nonneg zero_le_one
              (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            have hL1 : 2 * Ctot ≤ ((L + 1 : ℕ) : ℝ) :=
              hL.le.trans (by exact_mod_cast Nat.le_succ L)
            have hcoef : Ctot * ((L + 1 : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
              rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
            exact (mul_le_mul_of_nonneg_right hcoef (norm_nonneg η)).trans
              (mul_le_mul_of_nonneg_left hη_norm (by norm_num))
  -- Exact intertwining identity: for smooth F, setting xi = liftC ((1 - Delta) F),
  -- R0 xi = liftC F and (1 - Kop) xi = -liftC (driftLaplacian X F)
  have hintertwine : ∀ (F : V3 → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F),
      let H1 : V3 → ℝ := fun z => F z - sphereLaplacian F z
      have hH1 : ContDiff ℝ (⊤ : ℕ∞) H1 := hF.sub (sphereLaplacian_contDiff hF)
      let ξ : ↥sphH := ⟨liftC (toC H1 hH1), Submodule.le_topologicalClosure _ ⟨_, rfl⟩⟩
      (R0 ξ).1 = liftC (toC F hF) ∧
      ((1 - Kop) ξ).1 = -liftC (toC (driftLaplacian X F) (driftLaplacian_contDiff hXs hF)) := by
    intro F hF H1 hH1 ξ
    have hproj_ξ : ∀ l, projHarm l ξ.1 = eigVal l • projHarm l (liftC (toC F hF)) := by
      intro l
      have hall : ∀ w ∈ harmSub l,
          ⟪projHarm l ξ.1 - eigVal l • projHarm l (liftC (toC F hF)), w⟫ = 0 := by
        intro w hw
        obtain ⟨A, hAp, hwA⟩ := (mem_polyL2_iff l w).mp (harmSub_le_polyL2 l hw)
        have hAc := polySpan_contDiff hAp
        have ho1 := Submodule.starProjection_inner_eq_zero ξ.1 w hw
        have ho2 := Submodule.starProjection_inner_eq_zero (liftC (toC F hF)) w hw
        rw [inner_sub_left] at ho1 ho2 ⊢
        rw [inner_smul_left, conj_trivial]
        have hξw : ⟪ξ.1, w⟫ = eigVal l * ⟪liftC (toC F hF), w⟫ := by
          have hto : toC H1 hH1 = toC F hF - toC (sphereLaplacian F) (sphereLaplacian_contDiff hF) := rfl
          change ⟪liftC (toC H1 hH1), w⟫ = _
          have heigA := harmSub_eigenvalue l hw hAc hwA
          rw [hto, map_sub, inner_sub_left, hwA, laplacian_symm hF hAc,
            heigA, inner_smul_right, ← hwA]
          dsimp [eigVal]; ring
        dsimp only [projHarm] at ho1 ho2 ⊢
        rw [← eq_of_sub_eq_zero ho1, ← eq_of_sub_eq_zero ho2, hξw, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp
        (hall _ (Submodule.sub_mem _ (projHarm_mem l _)
          (Submodule.smul_mem _ _ (projHarm_mem l _)))))
    have hR0_eq : (R0 ξ).1 = liftC (toC F hF) := by
      have hp : ∀ l, projHarm l (R0 ξ).1 = projHarm l (liftC (toC F hF)) := fun l => by
        rw [hR0_proj, hproj_ξ, smul_smul, inv_mul_cancel₀ (eigVal_pos l).ne', one_smul]
      exact tendsto_nhds_unique (dense_poly_in_sphH (R0 ξ).1 (R0 ξ).2)
        ((dense_poly_in_sphH _ (Submodule.le_topologicalClosure _ ⟨_, rfl⟩)).congr fun N =>
          Finset.sum_congr rfl fun l _ => (hp l).symm)
    have hDk_eq : ∀ k : Fin 3, (Dk k ξ).1 = liftC (toC (om k F) (om_contDiff k hF)) := by
      intro k
      have hp : ∀ l, projHarm l (Dk k ξ).1 =
          projHarm l (liftC (toC (om k F) (om_contDiff k hF))) := by
        intro l
        rw [hDk_proj, hproj_ξ, omOp_smul k l _ (projHarm_mem l _), smul_smul,
          inv_mul_cancel₀ (eigVal_pos l).ne', one_smul]
        have hall : ∀ w ∈ harmSub l,
            ⟪omOp k l (projHarm l (liftC (toC F hF))) -
              projHarm l (liftC (toC (om k F) (om_contDiff k hF))), w⟫ = 0 := by
          intro w hw
          obtain ⟨A, hAp, hwA⟩ := (mem_polyL2_iff l w).mp (harmSub_le_polyL2 l hw)
          have hAc := polySpan_contDiff hAp
          have ho1 := Submodule.starProjection_inner_eq_zero (liftC (toC F hF)) (omOp k l w) (omOp_mem k l hw)
          have ho2 := Submodule.starProjection_inner_eq_zero (liftC (toC (om k F) (om_contDiff k hF))) w hw
          rw [inner_sub_left] at ho1 ho2 ⊢
          have hskA : ⟪liftC (toC F hF), liftC (toC (om k A) (om_contDiff k hAc))⟫ =
              -⟪liftC (toC (om k F) (om_contDiff k hF)), w⟫ := by
            rw [hwA]; have := om_skew_symmetric k hF hAc; linarith
          rw [omOp_skew k l (projHarm_mem l _) hw, omOp_eq_of_rep k l hw hAc hwA]
          rw [omOp_eq_of_rep k l hw hAc hwA] at ho1
          dsimp only [projHarm] at ho1 ho2 ⊢; linarith
        exact sub_eq_zero.mp (inner_self_eq_zero.mp
          (hall _ (Submodule.sub_mem _ (omOp_mem k l (projHarm_mem l _)) (projHarm_mem l _))))
      exact tendsto_nhds_unique (dense_poly_in_sphH (Dk k ξ).1 (Dk k ξ).2)
        ((dense_poly_in_sphH _ (Submodule.le_topologicalClosure _ ⟨_, rfl⟩)).congr fun N =>
          Finset.sum_congr rfl fun l _ => (hp l).symm)
    refine ⟨hR0_eq, ?_⟩
    have hK_eq : (Kop ξ).1 = liftC (toC F hF) +
        ∑ k : Fin 3, liftC (toC (W k) (hWs k) * toC (om k F) (om_contDiff k hF)) := by
      change (R0 ξ).1 + (∑ k : Fin 3, mulSmooth (W k) (hWs k) (Dk k ξ)).1 = _
      rw [hR0_eq, AddSubmonoidClass.coe_finsetSum]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      have hdkeq : Dk k ξ = ⟨liftC (toC (om k F) (om_contDiff k hF)),
          Submodule.le_topologicalClosure _ ⟨_, rfl⟩⟩ := Subtype.ext (hDk_eq k)
      rw [hdkeq, mulSmooth_liftC]
    change ξ.1 - (Kop ξ).1 = _
    rw [hK_eq]; change liftC (toC H1 hH1) - _ = _
    rw [← map_sum, ← map_add, ← map_sub, ← map_neg]
    congr 1; ext y
    simp only [toC, H1, driftLaplacian, Fin.sum_univ_three, ContinuousMap.sub_apply,
      ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.neg_apply,
      ContinuousMap.coe_mk, W, driftCoeff]
    rw [tangent_cross_decomp hXt y]; ring
  -- Elliptic regularity: if (1 - Kop) xi = -liftC (toC G hG) with smooth G, then exists smooth F
  exact ⟨R0, hR0_proj, Dk, hDk_proj, Kop, (fun _ _ => rfl), Kop.comp (cutP L),
    hcutP_fin L, hL_tail, hintertwine⟩

private lemma cokernel_finite_and_le_one (n : ℕ) (P Q : MvPolynomial (Fin 2) ℝ) :
    Module.Finite ℝ (opCokernel n P Q) ∧
    Module.finrank ℝ (opCokernel n P Q) ≤ 1 := by
  let X : V3 → V3 := poincareField n P Q
  have hXs : ContDiff ℝ (⊤ : ℕ∞) X := poincareField_contDiff n P Q
  have hXt : IsTangentField X := poincareField_tangent n P Q
  let W : Fin 3 → V3 → ℝ := driftCoeff X
  have hWs : ∀ k : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (W k) := fun k => by
    fin_cases k <;> exact
      ((coord_contDiff _).mul ((coord_contDiff _).comp hXs)).sub
      ((coord_contDiff _).mul ((coord_contDiff _).comp hXs))
  obtain ⟨R0, hR0_proj, Dk, hDk_proj, Kop, hKop_def, Fop, hcut_fin, hL_tail, hintertwine⟩ :=
    exists_fredholm_kop n P Q
  have hreg : ∀ (ξ : ↥sphH) (G : V3 → ℝ) (hG : ContDiff ℝ (⊤ : ℕ∞) G),
      ((1 - Kop) ξ).1 = -liftC (toC G hG) →
      ∃ F : V3 → ℝ, ∃ hF_cd : ContDiff ℝ (⊤ : ℕ∞) F,
        (R0 ξ).1 = liftC (toC F hF_cd) ∧
        ∀ y : unitSphere, driftLaplacian X F y.1 = G y.1 := by
    intro ξ G hG heq
    let u : ↥sphH := R0 ξ
    have hu_eig : ∀ l, eigVal l • projHarm l u.1 = projHarm l ξ.1 := fun l => by
      rw [hR0_proj, smul_smul, mul_inv_cancel₀ (eigVal_pos l).ne', one_smul]
    have hu2 : MemSob 2 u := casimir_elliptic_gain hu_eig (memSob_zero ξ)
    have hu1 : MemSob 1 u := memSob_mono (by norm_num) hu2
    have hDk_u : ∀ k : Fin 3, Dk k ξ = weakOm k u hu1 := fun k => by
      apply Subtype.ext
      have hp : ∀ l, projHarm l (Dk k ξ).1 = projHarm l (weakOm k u hu1).1 := fun l => by
        rw [hDk_proj, projHarm_weakOm, hR0_proj, omOp_smul k l _ (projHarm_mem l _)]
      exact tendsto_nhds_unique (dense_poly_in_sphH _ (Dk k ξ).2)
        ((dense_poly_in_sphH _ (weakOm k u hu1).2).congr fun N =>
          Finset.sum_congr rfl fun l _ => (hp l).symm)
    let η : ↥sphH := ⟨-liftC (toC G hG),
      Submodule.neg_mem _ (Submodule.le_topologicalClosure _ ⟨_, rfl⟩)⟩
    have hη_sob : ∀ m, MemSob m η := fun m => by
      have : η = ⟨liftC (toC (-G) hG.neg), Submodule.le_topologicalClosure _ ⟨_, rfl⟩⟩ := by
        apply Subtype.ext; change -liftC (toC G hG) = liftC (toC (-G) hG.neg)
        rw [← map_neg]; rfl
      rw [this]; exact memSob_smooth hG.neg m
    have hξ_rhs : ξ = η + u + ∑ k : Fin 3, mulSmooth (W k) (hWs k) (weakOm k u hu1) := by
      apply Subtype.ext
      have h1 : ξ.1 - (Kop ξ).1 = η.1 := heq
      have h2 : (Kop ξ).1 = u.1 + (∑ k : Fin 3, mulSmooth (W k) (hWs k) (weakOm k u hu1)).1 := by
        rw [hKop_def hWs ξ]; simp_rw [← hDk_u]; rfl
      change ξ.1 = η.1 + u.1 + (∑ k : Fin 3, mulSmooth (W k) (hWs k) (weakOm k u hu1)).1
      rw [← h1, h2]; abel
    have hu_all : ∀ m : ℕ, MemSob (m + 1) u := by
      intro m; induction m with
      | zero => exact hu1
      | succ m ih =>
        have hr_sob : MemSob m ξ := by
          rw [hξ_rhs]
          have hsum_sob : MemSob m
              (∑ k : Fin 3, mulSmooth (W k) (hWs k) (weakOm k u hu1)) := by
            rw [Fin.sum_univ_three]
            have hk : ∀ k : Fin 3, MemSob m (mulSmooth (W k) (hWs k) (weakOm k u hu1)) :=
              fun k => memSob_mulSmooth m (hWs k) (weakOm_memSob k ih)
            exact memSob_add (memSob_add (hk 0) (hk 1)) (hk 2)
          exact memSob_add (memSob_add (hη_sob m) (memSob_mono (Nat.le_succ m) ih)) hsum_sob
        exact casimir_elliptic_gain hu_eig hr_sob
    obtain ⟨F, hF, huF⟩ := smooth_of_rapid_decay' u.1 u.2
      (rapid_decay_of_all_memSob fun m => memSob_mono (Nat.le_succ m) (hu_all m))
    -- Identify xi with liftC (F - sphereLaplacian F) via equal projections
    let H1 : V3 → ℝ := fun z => F z - sphereLaplacian F z
    have hH1 : ContDiff ℝ (⊤ : ℕ∞) H1 := hF.sub (sphereLaplacian_contDiff hF)
    let ξ' : ↥sphH := ⟨liftC (toC H1 hH1), Submodule.le_topologicalClosure _ ⟨_, rfl⟩⟩
    have hint := hintertwine F hF
    have hξ_eq : ξ = ξ' := by
      apply Subtype.ext
      have hp : ∀ l, projHarm l ξ.1 = projHarm l ξ'.1 := fun l => by
        have h1 : (eigVal l)⁻¹ • projHarm l ξ.1 = (eigVal l)⁻¹ • projHarm l ξ'.1 := by
          rw [← hR0_proj, ← hR0_proj]
          change projHarm l u.1 = projHarm l (R0 ξ').1
          rw [huF, hint.1]
        have := congr_arg (fun v => eigVal l • v) h1
        simpa [smul_smul, mul_inv_cancel₀ (eigVal_pos l).ne'] using this
      exact tendsto_nhds_unique (dense_poly_in_sphH ξ.1 ξ.2)
        ((dense_poly_in_sphH ξ'.1 ξ'.2).congr fun N => Finset.sum_congr rfl fun l _ => (hp l).symm)
    have hL_eq : -liftC (toC (driftLaplacian X F) (driftLaplacian_contDiff hXs hF)) =
        -liftC (toC G hG) := by
      have h2 : ((1 - Kop) ξ').1 = _ := hint.2
      rw [← h2, ← hξ_eq, heq]
    have hC_eq := liftC_injective (neg_injective hL_eq)
    exact ⟨F, hF, huF, fun y => ContinuousMap.congr_fun hC_eq y⟩
  -- Kernel of (1 - Kop) has dimension <= 1 (spanned by liftC 1)
  let oneH : ↥sphH := ⟨liftC (toC (fun _ => 1) contDiff_const),
    Submodule.le_topologicalClosure _ ⟨_, rfl⟩⟩
  have hker_sub : LinearMap.ker (1 - Kop).toLinearMap ≤ Submodule.span ℝ {oneH} := by
    intro ξ hξ
    have h0 : ((1 - Kop) ξ).1 = -liftC (toC (fun _ => 0) contDiff_const) := by
      have hξ0 : (1 - Kop) ξ = 0 := hξ
      have hto0 : toC (fun _ : V3 => (0 : ℝ)) contDiff_const = 0 := rfl
      rw [hξ0, hto0, map_zero, neg_zero]; rfl
    obtain ⟨F, hF, huF, hFker⟩ := hreg ξ (fun _ => 0) contDiff_const h0
    obtain ⟨c, hc⟩ := hopf_const_on_sphere hXs.continuous hXt hF hFker
    have hFc : toC F hF = c • toC (fun _ => 1) contDiff_const := by
      ext y; simp [toC, hc y]
    have hξc : ξ = c • oneH := by
      apply Subtype.ext
      have hp : ∀ l, projHarm l ξ.1 = projHarm l (c • oneH.1) := fun l => by
        have h1 : (R0 ξ).1 = c • (R0 oneH).1 := by
          have ho := (hintertwine (fun _ => 1) contDiff_const).1
          have hone_eq : (⟨liftC (toC (fun z => (1 : ℝ) - sphereLaplacian (fun _ => 1) z)
              (contDiff_const.sub (sphereLaplacian_contDiff contDiff_const))),
              Submodule.le_topologicalClosure _ ⟨_, rfl⟩⟩ : ↥sphH) = oneH := by
            apply Subtype.ext; change liftC _ = liftC _; congr 1; ext y
            have := driftLaplacian_const (0 : V3 → V3) 1 y.1
            simp [driftLaplacian] at this; simp [toC, this]
          rw [hone_eq] at ho
          rw [huF, hFc, map_smul, ho]
        have h2 : (eigVal l)⁻¹ • projHarm l ξ.1 = (eigVal l)⁻¹ • projHarm l (c • oneH.1) := by
          rw [← hR0_proj, h1, map_smul, hR0_proj, map_smul, smul_comm]
        have h3 := congr_arg (fun v : L2Shell => eigVal l • v) h2
        rwa [smul_smul, smul_smul, mul_inv_cancel₀ (eigVal_pos l).ne', one_smul, one_smul] at h3
      exact tendsto_nhds_unique (dense_poly_in_sphH ξ.1 ξ.2)
        ((dense_poly_in_sphH _ (c • oneH).2).congr fun N =>
          Finset.sum_congr rfl fun l _ => (hp l).symm)
    rw [hξc]; exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  have : Module.Finite ℝ ↥(Submodule.span ℝ {oneH}) :=
    Module.Finite.span_of_finite ℝ (Set.finite_singleton _)
  have hker_fin : Module.Finite ℝ ↥(LinearMap.ker (1 - Kop).toLinearMap) :=
    Submodule.finiteDimensional_of_le hker_sub
  have hker_le1 : Module.finrank ℝ ↥(LinearMap.ker (1 - Kop).toLinearMap) ≤ 1 :=
    (Submodule.finrank_mono hker_sub).trans ((finrank_span_le_card _).trans (by simp))
  obtain ⟨hcok_fin, hcok_eq⟩ := fredholm_coker_le_ker Kop Fop hL_tail hcut_fin hker_fin
  have : Module.Finite ℝ (↥sphH ⧸ LinearMap.range (1 - Kop).toLinearMap) := hcok_fin
  -- Inject opCokernel n P Q linearly into sphH / range (1 - Kop) via [g] |-> [-liftC g]
  let toSph : ↥smoothFunS2 →ₗ[ℝ] ↥sphH :=
    { toFun := fun g =>
        have hgc : Continuous g.1 := by
          obtain ⟨G, hG, hGg⟩ := (mem_smoothFunS2_iff g.1).mp g.2
          rw [show g.1 = fun y => G y.1 from funext fun y => (hGg y).symm]
          exact hG.continuous.comp continuous_subtype_val
        ⟨-liftC ⟨g.1, hgc⟩,
          Submodule.neg_mem _ (Submodule.le_topologicalClosure _ ⟨⟨g.1, hgc⟩, rfl⟩)⟩
      map_add' := fun g₁ g₂ => by apply Subtype.ext; change -liftC _ = -liftC _ + -liftC _; rw [← neg_add, ← map_add]; rfl
      map_smul' := fun c g => by apply Subtype.ext; change -liftC _ = c • -liftC _; rw [smul_neg, ← map_smul]; rfl }
  let descMap : opCokernel n P Q →ₗ[ℝ] (↥sphH ⧸ LinearMap.range (1 - Kop).toLinearMap) :=
    Submodule.liftQ ((opRange n P Q).comap smoothFunS2.subtype)
      ((Submodule.mkQ (LinearMap.range (1 - Kop).toLinearMap)).comp toSph)
      (by
        intro g hg
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
        obtain ⟨F, hF, hFg⟩ := (mem_opRange_iff n P Q g.1).mp hg
        let H1 : V3 → ℝ := fun z => F z - sphereLaplacian F z
        have hH1 : ContDiff ℝ (⊤ : ℕ∞) H1 := hF.sub (sphereLaplacian_contDiff hF)
        let ξH : ↥sphH := ⟨liftC (toC H1 hH1),
          Submodule.le_topologicalClosure (LinearMap.range liftC) ⟨toC H1 hH1, rfl⟩⟩
        refine ⟨ξH, Subtype.ext ?_⟩
        have hi2 : ((1 - Kop) ξH).1 =
            -liftC (toC (driftLaplacian X F) (driftLaplacian_contDiff hXs hF)) :=
          (hintertwine F hF).2
        have htg : (toSph g).1 =
            -liftC (toC (driftLaplacian X F) (driftLaplacian_contDiff hXs hF)) := by
          change -liftC _ = -liftC _
          exact neg_inj.mpr (congr_arg liftC (ContinuousMap.ext fun y => hFg y))
        exact hi2.trans htg.symm)
  have hdesc_inj : Function.Injective descMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hq' : (Submodule.mkQ (LinearMap.range (1 - Kop).toLinearMap)) (toSph g) = 0 := hq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hq'
    clear hq; have hq := hq'
    obtain ⟨ξ, hξ⟩ := hq
    obtain ⟨G, hG, hGg⟩ := (mem_smoothFunS2_iff g.1).mp g.2
    have hξG : ((1 - Kop) ξ).1 = -liftC (toC G hG) := by
      have := congr_arg Subtype.val hξ
      have htg : (toSph g).1 = -liftC (toC G hG) :=
        neg_inj.mpr (congr_arg liftC (ContinuousMap.ext fun y => (hGg y).symm))
      exact this.trans htg
    obtain ⟨F, hF, _, hFG⟩ := hreg ξ G hG hξG
    rw [Submodule.Quotient.mk_eq_zero]
    exact (mem_opRange_iff n P Q g.1).mpr ⟨F, hF, fun y => by rw [← hGg y, hFG y]⟩
  have : Module.Finite ℝ (opCokernel n P Q) := Module.Finite.of_injective descMap hdesc_inj
  exact ⟨inferInstance, (LinearMap.finrank_le_finrank_of_injective hdesc_inj).trans
    (hcok_eq.trans_le hker_le1)⟩

end MO183196Proof

theorem OMA.solution : type_of% @OMA.S_mo_183196.main := by
  intro n
  refine ⟨1, fun P Q _hdeg => ?_⟩
  obtain ⟨hkf, hkl⟩ := MO183196Proof.kernel_finite_and_le_one n P Q
  obtain ⟨hcf, hcl⟩ := MO183196Proof.cokernel_finite_and_le_one n P Q
  exact ⟨hkf, hkl, hcf, hcl⟩
