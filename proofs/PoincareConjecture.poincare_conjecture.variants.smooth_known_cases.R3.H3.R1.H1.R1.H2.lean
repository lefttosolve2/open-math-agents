import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R1_H1_R1

/-! Realize a sphere germ tangent to the identity by a smooth angular
isotopy. Extend its displacement with Lipschitz constant at most 1/8.
Radial extension increases that bound by at most a factor of four. Smooth
scalar interpolation therefore gives global equivalences; radial projection
makes them norm preserving. The parameter-dependent inverse function theorem
gives joint smoothness of the inverse away from the origin. The ambient
radial model follows the companion sphere-extension argument of @titxue. -/

namespace OMA.SphereGermIsotopy

namespace GermExtension
open Filter Set Metric
open scoped ContDiff Topology NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A fixed smooth bounded function, equal to the identity near the origin.
Its Lipschitz bound is independent of the scale at which it is later used. -/
theorem bounded_identity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (q : E → E) (C : ℝ≥0), ContDiff ℝ ∞ q ∧ LipschitzWith C q ∧
      (∀ x, ‖q x‖ ≤ 2) ∧ (q =ᶠ[𝓝 0] id) := by
  let b : ContDiffBump (0 : E) := ⟨1,2,by norm_num,by norm_num⟩
  let q (x : E) := b x • x
  have smooth : ContDiff ℝ ∞ q := b.contDiff.smul contDiff_id
  have compact : HasCompactSupport q := b.hasCompactSupport.smul_right (f' := (id : E → E))
  have der := smooth.continuous_fderiv (by simp)
  obtain ⟨c,hc⟩ := (compact.fderiv ℝ).exists_bound_of_continuous der
  let C : ℝ≥0 := ⟨max 0 c,le_max_left _ _⟩
  have lip : LipschitzWith C q := by
    apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (smooth.differentiable (by simp))
    intro x
    exact_mod_cast (hc x).trans (le_max_right 0 c)
  refine ⟨q,C,smooth,lip,?_,?_⟩
  · intro x
    by_cases h : ‖x‖ ≤ 2
    · change ‖b x • x‖ ≤ 2
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg x) b.le_one).trans h
    · have bz : b x=0 := b.zero_of_le_dist (by change 2 ≤ dist x 0;simpa using le_of_not_ge h)
      simp [q,bz]
  · filter_upwards [b.eventuallyEq_one] with x hx
    change b x • x=x
    change b x=1 at hx
    simp [hx]

/-- A germ with zero derivative has a globally smooth representative with any
prescribed positive Lipschitz constant. Composition with a rescaled bounded
identity keeps the derivative bound independent of the cutoff radius. -/
theorem small_extension {p : E} {u : E → E}
    (localSmooth : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ u x) (hz : HasFDerivAt u (0 : E →L[ℝ] E) p)
    (K : ℝ≥0) (kp : 0 < K) :
    ∃ d : E → E, ContDiff ℝ ∞ d ∧ LipschitzWith K d ∧ d =ᶠ[𝓝 p] u := by
  obtain ⟨q,C,qs,ql,qb,qid⟩ := bounded_identity E
  let ε := K / (C+1)
  have ep : 0 < ε := div_pos kp (by positivity)
  have uC : ContDiffAt ℝ 1 u p := localSmooth.self_of_nhds.of_le (by simp)
  obtain ⟨V,Vn,ul⟩ := uC.exists_lipschitzOnWith_of_nnnorm_lt ε (by simpa [hz.fderiv] using ep)
  obtain ⟨R,Rp,Rsub⟩ := Metric.mem_nhds_iff.mp (inter_mem Vn localSmooth)
  let t : ℝ := R/3
  have tp : 0 < t := by dsimp [t];linarith
  let z (x : E) := t⁻¹ • (x-p)
  let w (x : E) := p+t • q (z x)
  have rangeW (x : E) : w x ∈ V ∩ {y | ContDiffAt ℝ ∞ u y} := by
    apply Rsub
    rw [mem_ball_iff_norm]
    simp only [w,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos tp]
    have h := mul_le_mul_of_nonneg_left (qb (z x)) tp.le
    dsimp [t] at *;linarith
  have wS : ContDiff ℝ ∞ w :=
    contDiff_const.add (contDiff_const.smul (qs.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))))
  have wlip : LipschitzWith C w := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := ql.dist_le_mul (z x) (z y)
    rw [dist_eq_norm,dist_eq_norm] at h ⊢
    simp only [w,add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos tp]
    simp only [z,←smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos tp] at h
    calc
      _ ≤ t*((C : ℝ)*(t⁻¹*‖x-y‖)) := mul_le_mul_of_nonneg_left h tp.le
      _ = _ := by field_simp
  have fixW : w =ᶠ[𝓝 p] id := by
    have zC : Continuous z := continuous_const.smul (continuous_id.sub continuous_const)
    have tend : Tendsto z (𝓝 p) (𝓝 0) := by
      have tc : Tendsto z (𝓝 p) (𝓝 (z p)) := zC.continuousAt
      simpa [z] using tc
    filter_upwards [tend.eventually qid] with x he
    change p+t • q (z x)=x
    change q (z x)=z x at he
    rw [he]
    simp [z,smul_smul,tp.ne',add_comm p]
  refine ⟨u ∘ w,contDiff_iff_contDiffAt.mpr (fun x => (show ContDiffAt ℝ ∞ u (w x) from (rangeW x).2).comp (f := w) x wS.contDiffAt),?_,
    fixW.mono (fun x e => congrArg u e)⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := ul.dist_le_mul (w x) (rangeW x).1 (w y) (rangeW y).1
  have h2 := wlip.dist_le_mul x y
  have factor : ε*C ≤ K := by
    dsimp [ε]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  have fr : (ε:ℝ)*(C:ℝ) ≤ (K:ℝ) := by exact_mod_cast factor
  calc
    _ ≤ (ε:ℝ)*dist (w x) (w y) := h
    _ ≤ (ε:ℝ)*((C:ℝ)*dist x y) := mul_le_mul_of_nonneg_left h2 ε.coe_nonneg
    _ ≤ _ := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right fr dist_nonneg

end GermExtension

namespace RadialExtension
open Set Filter
open scoped ContDiff Topology NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive-homogeneous extension from unit directions. The algebraic and
smooth extension argument is also used in the companion radial extension step. -/
noncomputable def rad (f : E → E) (x : E) : E := ‖x‖ • f (NormedSpace.normalize x)

theorem rad_hom (f : E → E) (r : ℝ) (hr : 0 ≤ r) (x : E) : rad f (r • x)=r • rad f x := by
  rcases hr.eq_or_lt with rfl|hp
  · simp [rad]
  · simp [rad,NormedSpace.normalize_smul_of_pos hp,norm_smul,Real.norm_eq_abs,abs_of_pos hp,smul_smul]

theorem rad_smooth (f : E → E) (sf : ∀ u, ‖u‖=1 → ContDiffAt ℝ ∞ f u)
    (x : E) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (rad f) x := by
  have normS : ContDiffAt ℝ ∞ (fun z : E => ‖z‖) x := contDiffAt_norm ℝ hx
  have unitS : ContDiffAt ℝ ∞ (NormedSpace.normalize : E → E) x :=
    (normS.inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  exact normS.smul ((sf _ (NormedSpace.norm_normalize hx)).comp (f := NormedSpace.normalize) x unitS)

/-- A K-Lipschitz displacement vanishing at a unit vector has a 4K-Lipschitz
homogeneous extension. No derivative at the cone vertex is needed. -/
theorem rad_lipschitz {d : E → E} {p : E} {K : ℝ≥0} (lip : LipschitzWith K d)
    (hp : ‖p‖=1) (dp : d p=0) : LipschitzWith (4*K) (rad d) := by
  let N := (NormedSpace.normalize : E → E)
  have one (x : E) : ‖N x‖ ≤ 1 := by
    by_cases z : x=0
    · simp [z,N]
    · exact (NormedSpace.norm_normalize z).le
  have bound (x : E) : ‖d (N x)‖ ≤ 2*(K:ℝ) := by
    have h := lip.dist_le_mul (N x) p
    rw [dp,dist_zero_right,dist_eq_norm] at h
    have b := (norm_sub_le (N x) p).trans (show ‖N x‖+‖p‖ ≤ 2 by have := one x;linarith)
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left b K.coe_nonneg])
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have gap := abs_norm_sub_norm_le x y
  have unitScale : ∀ z : E, ‖z‖ • N z=z := NormedSpace.norm_smul_normalize
  have normdiff : ‖x‖*‖N x-N y‖ ≤ 2*‖x-y‖ := by
    have e : ‖x‖ • (N x-N y)=(x-y)-(‖x‖-‖y‖) • N y := by
      rw [smul_sub,sub_smul,unitScale,unitScale];abel
    have t := norm_sub_le (x-y) ((‖x‖-‖y‖) • N y)
    rw [←e,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x),Real.norm_eq_abs] at t
    have scale := mul_le_of_le_one_right (abs_nonneg (‖x‖-‖y‖)) (one y)
    linarith
  have ds := lip.dist_le_mul (N x) (N y)
  rw [dist_eq_norm,dist_eq_norm] at ds
  have a : ‖x‖*‖d (N x)-d (N y)‖ ≤ (K:ℝ)*(2*‖x-y‖) := by
    calc
      _ ≤ ‖x‖*((K:ℝ)*‖N x-N y‖) := mul_le_mul_of_nonneg_left ds (norm_nonneg x)
      _ = (K:ℝ)*(‖x‖*‖N x-N y‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left normdiff K.coe_nonneg
  have b := mul_le_mul gap (bound y) (norm_nonneg _) (norm_nonneg _)
  have e : rad d x-rad d y = ‖x‖ • (d (N x)-d (N y)) + (‖x‖-‖y‖) • d (N y) := by
    simp only [rad,N,smul_sub,sub_smul];abel
  rw [dist_eq_norm,dist_eq_norm,e]
  apply (norm_add_le ..).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x),NNReal.coe_mul,NNReal.coe_ofNat]
  nlinarith

end RadialExtension

namespace RadialProjection
open Set Filter
open scoped ContDiff Topology
open OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def proj (e : E ≃ E) (x : E) := (‖x‖/‖e x‖) • e x

theorem hom_zero (e : E ≃ E) (hom : ∀ (r : ℝ), 0 ≤ r → ∀ x, e (r • x)=r • e x) : e 0=0 := by
  simpa using hom 0 le_rfl 0

omit [InnerProductSpace ℝ E] in
theorem nonzero (e : E ≃ E) (fix : e 0=0) {x : E} (hx : x ≠ 0) : e x ≠ 0 :=
  fun h => hx (e.injective (h.trans fix.symm))

theorem proj_norm (e : E ≃ E) (z : e 0=0) (x : E) : ‖proj e x‖=‖x‖ := by
  by_cases hx : x=0
  · simp [hx,proj]
  · simp [proj,norm_smul,norm_ne_zero_iff.mpr (nonzero e z hx)]

theorem proj_hom (e : E ≃ E) (hom : ∀ (r : ℝ), 0 ≤ r → ∀ x, e (r • x)=r • e x)
    (r : ℝ) (hr : 0 ≤ r) (x : E) : proj e (r • x)=r • proj e x := by
  rcases hr.eq_or_lt with rfl|hp
  · simp [proj]
  · simp only [proj,hom r hp.le,norm_smul,Real.norm_eq_abs,abs_of_pos hp,smul_smul]
    rw [mul_div_mul_left _ _ hp.ne']
    congr 1
    ring

theorem proj_inverse (e : E ≃ E) (hom : ∀ (r : ℝ), 0 ≤ r → ∀ x, e (r • x)=r • e x)
    (x : E) : proj e.symm (proj e x)=x := by
  by_cases hx : x=0
  · simp [hx,proj]
  have ex := nonzero e (hom_zero e hom) hx
  change proj e.symm ((‖x‖/‖e x‖) • e x)=x
  rw [proj_hom e.symm (inverse_positive_homogeneous e hom) _ (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  simp only [proj,e.symm_apply_apply,smul_smul]
  convert! one_smul ℝ x using 2
  field_simp [norm_ne_zero_iff.mpr ex,norm_ne_zero_iff.mpr hx]

noncomputable def angle (e : E ≃ E) (hom : ∀ (r : ℝ), 0 ≤ r → ∀ x, e (r • x)=r • e x) : E ≃ E :=
  ⟨proj e,proj e.symm,proj_inverse e hom,proj_inverse e.symm (inverse_positive_homogeneous e hom)⟩

theorem proj_family_smooth (A : ℝ → E ≃ E) (fix : ∀ s, A s 0=0) {s : ℝ} {x : E} (hx : x ≠ 0)
    (smooth : ContDiffAt ℝ ∞ (fun z : ℝ × E => A z.1 z.2) (s,x)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E => proj (A z.1) z.2) (s,x) := by
  have e := nonzero (A s) (fix s) hx
  exact ((contDiffAt_snd.norm ℝ hx).div (smooth.norm ℝ e) (norm_ne_zero_iff.mpr e)).smul smooth

end RadialProjection

namespace SmoothInverse
open Set Filter
open scoped ContDiff Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem perturb_bijective [CompleteSpace E] {v : E → E} {K : ℝ≥0} (lip : LipschitzWith K v)
    (small : K < 1) : Function.Bijective (fun x => x+v x) := by
  let I := ContinuousLinearEquiv.refl ℝ E
  have near : ApproximatesLinearOn (fun x => x+v x) I.toContinuousLinearMap univ K := by
    intro x _ y _
    change ‖x+v x-(y+v y)-(x-y)‖ ≤ (K:ℝ)*‖x-y‖
    rw [show x+v x-(y+v y)-(x-y)=v x-v y by abel]
    simpa only [dist_eq_norm] using lip.dist_le_mul x y
  have bound : Subsingleton E ∨ K < ‖I.symm.toContinuousLinearMap‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with sub|non
    · exact Or.inl sub
    · right;simpa [I] using small
  exact ⟨(Set.injOn_univ.mp (near.injOn bound)),near.surjective bound⟩

theorem perturb_derivative_injective {v : E → E} {K : ℝ≥0} (lip : LipschitzWith K v)
    (small : K < 1) (p : E) :
    Function.Injective (ContinuousLinearMap.id ℝ E + fderiv ℝ v p) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x eq
  change x+fderiv ℝ v p x=0 at eq
  have e : fderiv ℝ v p x = -x := by rw [←add_right_inj x];simpa [add_comm] using eq
  have val := (fderiv ℝ v p).le_opNorm x
  rw [e,norm_neg] at val
  have b := norm_fderiv_le_of_lipschitz ℝ (x₀ := p) lip
  by_contra ne
  have xp := norm_pos_iff.mpr ne
  have lt : (K:ℝ) < 1 := by exact_mod_cast small
  nlinarith [mul_le_mul_of_nonneg_right b xp.le,mul_lt_mul_of_pos_right lt xp]

theorem inverse_smooth_at [CompleteSpace E] (e : E ≃ E) (x : E) (smooth : ContDiffAt ℝ ∞ e x)
    (L : E ≃L[ℝ] E) (d : HasFDerivAt e L.toContinuousLinearMap x) :
    ContDiffAt ℝ ∞ e.symm (e x) := by
  let P := smooth.toOpenPartialHomeomorph e d (by simp)
  have coe : (P : E → E)=e := smooth.toOpenPartialHomeomorph_coe d (by simp)
  have source : x ∈ P.source := smooth.mem_toOpenPartialHomeomorph_source d (by simp)
  have target : e x ∈ P.target := by simpa only [←coe] using P.map_source source
  have sm : ContDiffAt ℝ ∞ P.symm (e x) := smooth.to_localInverse d (by simp)
  apply sm.congr_of_eventuallyEq
  filter_upwards [P.open_target.mem_nhds target] with y hy
  apply e.injective
  rw [e.apply_symm_apply]
  have h : e (P.symm y)=y := by simpa only [coe] using P.right_inv hy
  exact h.symm

/-- The derivative of a fiber-preserving map has triangular blocks. In finite
dimension invertibility in the space variable already gives joint smoothness
of the inverses, including the parameter variable. -/
theorem smooth_inverse_family [FiniteDimensional ℝ E] (F : ℝ → E ≃ E) (s : ℝ) (x : E)
    (smooth : ContDiffAt ℝ ∞ (fun z : ℝ × E => F z.1 z.2) (s,x))
    (D : E →L[ℝ] E) (fiber : HasFDerivAt (F s) D x) (inj : Function.Injective D) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E => (F z.1).symm z.2) (s,F s x) := by
  let J : (ℝ × E) ≃ (ℝ × E) :=
    ⟨fun z => (z.1,F z.1 z.2),fun z => (z.1,(F z.1).symm z.2),
      fun z => by simp,fun z => by simp⟩
  let G (z : ℝ × E) := F z.1 z.2
  let A := fderiv ℝ G (s,x)
  have dA : HasFDerivAt G A (s,x) := (smooth.differentiableAt (by simp)).hasFDerivAt
  let L := (ContinuousLinearMap.fst ℝ ℝ E).prod A
  have dJ : HasFDerivAt J L (s,x) := hasFDerivAt_fst.prodMk dA
  have part : A.comp (ContinuousLinearMap.inr ℝ ℝ E)=D := by
    have h : HasFDerivAt (F s) (A.comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
      dA.comp (f := fun y => (s,y)) x (hasFDerivAt_prodMk_right s x)
    exact h.unique fiber
  have ker : L.toLinearMap.ker=⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨b,w⟩ e
    change (b,A (b,w))=0 at e
    obtain rfl : b=0 := congrArg Prod.fst e
    have z : D w=0 := by
      rw [←part];exact congrArg Prod.snd e
    have : w=0 := inj (z.trans D.map_zero.symm)
    simp [this]
  have onto := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp (LinearMap.ker_eq_bot.mp ker)
  let B := ContinuousLinearEquiv.ofBijective L ker (LinearMap.range_eq_top.mpr onto)
  have jt : ContDiffAt ℝ ∞ J (s,x) := contDiffAt_fst.prodMk smooth
  have inv := inverse_smooth_at J (s,x) jt B dJ
  exact contDiffAt_snd.comp (f := (J.symm : ℝ × E → ℝ × E)) (s,F s x) inv

end SmoothInverse

namespace AngularAdjustment
open Filter Set
open scoped ContDiff Topology NNReal
open OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3
open RadialExtension RadialProjection SmoothInverse GermExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth angular diffeomorphism tangent to the identity at a marked point
agrees near that point with an angular change smoothly isotopic to the identity.
The intermediate maps are radial projections of globally invertible small
Lipschitz perturbations. -/
theorem local_adjustment (h : E ≃ E) (p : E) (hp : ‖p‖=1)
    (hom : ∀ (r : ℝ), 0 ≤ r → ∀ x, h (r • x)=r • h x)
    (norm : ∀ x, ‖h x‖=‖x‖) (sm : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ h x)
    (fix : h p=p) (jet : HasFDerivAt h (ContinuousLinearMap.id ℝ E) p) :
    ∃ C : ℝ → E ≃ E,
      (∀ s (r : ℝ), 0 ≤ r → ∀ x, C s (r • x)=r • C s x) ∧
      (∀ s x, ‖C s x‖=‖x‖) ∧ (∀ x, C 0 x=x) ∧
      ((C 1 : E → E) =ᶠ[𝓝 p] h) ∧
      ∀ s (x : E), x ≠ 0 →
        ContDiffAt ℝ ∞ (fun z : ℝ × E => C z.1 z.2) (s,x) ∧
        ContDiffAt ℝ ∞ (fun z : ℝ × E => (C z.1).symm z.2) (s,x) := by
  classical
  have pn : p ≠ 0 := by intro e;simp [e] at hp
  let u (x : E) := h x-x
  have nearby : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ u x := by
    filter_upwards [eventually_ne_nhds pn] with x hx
    exact (sm x hx).sub contDiffAt_id
  have du : HasFDerivAt u (0 : E →L[ℝ] E) p := by
    simpa [u,Pi.sub_def] using jet.sub (hasFDerivAt_id p)
  obtain ⟨d,dS,dLip,agreement⟩ := small_extension nearby du (1/8) (by norm_num)
  have dp : d p=0 := by have eq := agreement.self_of_nhds;simpa [u,fix] using eq
  let V := rad d
  have VL : LipschitzWith (1/2) V := by
    have bound : (4*(1/8) : ℝ≥0) = 1/2 := by norm_num
    rw [←bound]
    exact rad_lipschitz dLip hp dp
  have VS (x : E) (hx : x ≠ 0) : ContDiffAt ℝ ∞ V x := rad_smooth d (fun _ _ => dS.contDiffAt) x hx
  let v (s : ℝ) (x : E) := Real.smoothTransition s • V x
  have vL (s : ℝ) : LipschitzWith (1/2) (v s) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have b := VL.dist_le_mul x y
    rw [dist_eq_norm] at b ⊢
    change ‖Real.smoothTransition s • V x-Real.smoothTransition s • V y‖ ≤ _
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one s)).trans b
  let A (s : ℝ) : E ≃ E := Equiv.ofBijective (fun x => x+v s x) (perturb_bijective (vL s) (by norm_num))
  have raw (s : ℝ) (x : E) : A s x=x+v s x := rfl
  have homA (s : ℝ) (r : ℝ) (hr : 0 ≤ r) (x : E) : A s (r • x)=r • A s x := by
    simp only [raw,v,V,rad_hom d r hr,smul_add]
    rw [smul_comm]
  have Az (s : ℝ) : A s 0=0 := hom_zero _ (homA s)
  have sAz (s : ℝ) : (A s).symm 0=0 := by
    apply (A s).injective;rw [(A s).apply_symm_apply,Az]
  have forward (s : ℝ) (x : E) (hx : x ≠ 0) :
      ContDiffAt ℝ ∞ (fun z : ℝ × E => A z.1 z.2) (s,x) :=
    contDiffAt_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt.smul
      ((VS x hx).comp (s,x) contDiffAt_snd))
  have backward (s : ℝ) (x : E) (hx : x ≠ 0) :
      ContDiffAt ℝ ∞ (fun z : ℝ × E => (A z.1).symm z.2) (s,x) := by
    let y := (A s).symm x
    have yn : y ≠ 0 := nonzero (A s).symm (sAz s) hx
    have sv : ContDiffAt ℝ ∞ (v s) y := contDiffAt_const.smul (VS y yn)
    let D := ContinuousLinearMap.id ℝ E+fderiv ℝ (v s) y
    have partialD : HasFDerivAt (A s) D y := by
      exact (hasFDerivAt_id y).add (sv.differentiableAt (by simp)).hasFDerivAt
    have q := smooth_inverse_family A s y (forward s y yn) D partialD
      (perturb_derivative_injective (vL s) (by norm_num) y)
    simpa only [y,Equiv.apply_symm_apply] using q
  have closeA : (A 1 : E → E) =ᶠ[𝓝 p] h := by
    have ns : ContDiffAt ℝ ∞ (NormedSpace.normalize : E → E) p :=
      ((contDiffAt_norm ℝ pn).inv (norm_ne_zero_iff.mpr pn)).smul contDiffAt_id
    have tend : Tendsto (NormedSpace.normalize : E → E) (𝓝 p) (𝓝 p) := by
      simpa only [NormedSpace.normalize_eq_self_of_norm_eq_one hp] using ns.continuousAt.tendsto
    filter_upwards [tend.eventually agreement] with x eq
    change d (NormedSpace.normalize x)=h (NormedSpace.normalize x)-NormedSpace.normalize x at eq
    have rh : h x=‖x‖ • h (NormedSpace.normalize x) := positive_homogeneous_reconstruct h hom x
    simp only [raw,v,Real.smoothTransition.one,V,rad,one_smul,eq,smul_sub,←rh,NormedSpace.norm_smul_normalize]
    abel
  let C (s : ℝ) := angle (A s) (homA s)
  refine ⟨C,fun s => proj_hom (A s) (homA s),fun s => proj_norm (A s) (Az s),?_,?_,?_⟩
  · intro x
    change (‖x‖/‖A 0 x‖) • A 0 x=x
    have zero : A 0 x=x := by simp [raw,v]
    rw [zero]
    by_cases z : x=0
    · simp [z]
    · simp [div_self (norm_ne_zero_iff.mpr z)]
  · filter_upwards [closeA,eventually_ne_nhds pn] with x same ne
    change (‖x‖/‖A 1 x‖) • A 1 x=h x
    rw [same,norm,div_self (norm_ne_zero_iff.mpr ne),one_smul]
  · intro s x hx
    exact ⟨proj_family_smooth A Az hx (forward s x hx),
      proj_family_smooth (fun t => (A t).symm) sAz hx (backward s x hx)⟩

end AngularAdjustment

end OMA.SphereGermIsotopy

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R1_H1_R1.H2 := by
  intro n E h p hp hom norm smooth fix jet
  exact OMA.SphereGermIsotopy.AngularAdjustment.local_adjustment h p hp hom norm smooth fix jet
