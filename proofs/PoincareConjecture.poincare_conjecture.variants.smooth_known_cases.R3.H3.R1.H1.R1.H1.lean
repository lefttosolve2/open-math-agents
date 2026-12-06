import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R1_H1_R1

/-! Remove the full first jet at any chosen unit direction. Extend the map
along rays, take its derivative there, and normalize the resulting linear
equivalence on rays. The inverse function and chain rules give a residual
with identity derivative. The ancestor reduction's regular linear segment
joins the removed factor to an orthogonal transformation. The angular
extension follows the companion radial-extension proof of @titxue. -/

namespace OMA.SphereFirstJet

namespace FirstJet
open Set Filter
open scoped ContDiff Topology
open OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def regular (B : E ≃L[ℝ] E) (x : E) : E := (‖x‖ / ‖B x‖) • B x

theorem regular_norm (B : E ≃L[ℝ] E) (x : E) : ‖regular B x‖=‖x‖ := by
  by_cases hx : x=0
  · simp [regular,hx]
  · have hB : B x ≠ 0 := by simpa using hx
    simp [regular,norm_smul,norm_ne_zero_iff.mpr hB]

theorem regular_smul (B : E ≃L[ℝ] E) (r : ℝ) (hr : 0 ≤ r) (x : E) :
    regular B (r • x)=r • regular B x := normalized_linear_homogeneous B r hr x

theorem regular_inverse (B : E ≃L[ℝ] E) (x : E) : regular B.symm (regular B x)=x := by
  by_cases hx : x=0
  · simp [regular,hx]
  have hB : B x ≠ 0 := by simpa using hx
  change regular B.symm ((‖x‖ / ‖B x‖) • B x) = x
  rw [regular_smul B.symm _ (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  simp only [regular,B.symm_apply_apply,smul_smul]
  convert! one_smul ℝ x using 2
  field_simp [norm_ne_zero_iff.mpr hB,norm_ne_zero_iff.mpr hx]

noncomputable def regularEquiv (B : E ≃L[ℝ] E) : E ≃ E :=
  ⟨regular B,regular B.symm,regular_inverse B,regular_inverse B.symm⟩

theorem regular_smooth (B : E ≃L[ℝ] E) {x : E} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (regular B) x := by
  have hB : B x ≠ 0 := by simpa using hx
  exact ((contDiffAt_id.norm ℝ hx).div (B.contDiff.contDiffAt.norm ℝ hB) (norm_ne_zero_iff.mpr hB)).smul B.contDiff.contDiffAt

/-- The derivative of a positively homogeneous map at a nonzero base point
maps the radial vector at that point to its image. -/
theorem radial_derivative {f : E → E} {p : E} {D : E →L[ℝ] E} (hd : HasFDerivAt f D p)
    (hom : ∀ (r : ℝ), 0 ≤ r → ∀ x, f (r • x)=r • f x) : D p=f p := by
  have ray (x : E) : HasDerivAt (fun s : ℝ => s • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have comp := hd.comp_hasDerivAt_of_eq 1 (ray p) (by simp)
  have coincide : (fun s : ℝ => f (s • p)) =ᶠ[𝓝 1] (fun s : ℝ => s • f p) := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs using hom s hs.le p
  exact comp.unique ((ray (f p)).congr_of_eventuallyEq coincide)

theorem derivative_equiv (e : E ≃ E) {p : E} (hf : DifferentiableAt ℝ e p)
    (hg : DifferentiableAt ℝ e.symm (e p)) :
    ∃ B : E ≃L[ℝ] E, HasFDerivAt e B.toContinuousLinearMap p ∧
      HasFDerivAt e.symm B.symm.toContinuousLinearMap (e p) := by
  let L := fderiv ℝ e p
  let K := fderiv ℝ e.symm (e p)
  have dh : HasFDerivAt e L p := hf.hasFDerivAt
  have dk : HasFDerivAt e.symm K (e p) := hg.hasFDerivAt
  have left : Function.LeftInverse K L := by
    have c := dk.comp p dh
    have same : (e.symm ∘ e)=id := funext e.symm_apply_apply
    rw [same] at c
    have eq := c.unique (hasFDerivAt_id p)
    intro v
    exact DFunLike.congr_fun eq v
  have right : Function.RightInverse K L := by
    have dh' : HasFDerivAt e L (e.symm (e p)) := by simpa using dh
    have c := dh'.comp (e p) dk
    have same : (e ∘ e.symm)=id := funext e.apply_symm_apply
    rw [same] at c
    have eq := c.unique (hasFDerivAt_id (e p))
    intro v
    exact DFunLike.congr_fun eq v
  exact ⟨ContinuousLinearEquiv.equivOfInverse L K left right,dh,dk⟩

/-- Normalizing a map which fixes p to first order leaves its first derivative
unchanged. The numerator and denominator of the radial rescaling have the same
value and derivative at p. -/
theorem normalized_identity_jet {u : E → E} {p : E} (hp : p ≠ 0) (fix : u p=p)
    (hu : HasFDerivAt u (ContinuousLinearMap.id ℝ E) p) :
    HasFDerivAt (fun x => (‖x‖ / ‖u x‖) • u x) (ContinuousLinearMap.id ℝ E) p := by
  let Q (z : E × E) := (‖z.1‖ / ‖z.2‖) • z.2
  have cs : ContDiffAt ℝ ∞ Q (p,p) :=
    ((contDiffAt_fst.norm ℝ hp).div (contDiffAt_snd.norm ℝ hp) (norm_ne_zero_iff.mpr hp)).smul contDiffAt_snd
  let T := fderiv ℝ Q (p,p)
  have dQ : HasFDerivAt Q T (p,p) := (cs.differentiableAt (by simp)).hasFDerivAt
  let I := ContinuousLinearMap.id ℝ E
  have di : HasFDerivAt (fun x : E => x) I p := hasFDerivAt_id p
  have diag : HasFDerivAt (fun x : E => Q (x,x)) (T.comp (I.prod I)) p :=
    dQ.comp (f := fun x : E => (x,x)) p (di.prodMk di)
  have identity : (fun x : E => Q (x,x))=id := by
    funext x
    by_cases z : x=0
    · simp [Q,z]
    · simp [Q,div_self (norm_ne_zero_iff.mpr z)]
  rw [identity] at diag
  have e := diag.unique (hasFDerivAt_id p)
  have du : HasFDerivAt Q T (p,u p) := by simpa [fix] using dQ
  have goal : HasFDerivAt (fun x => Q (x,u x)) (T.comp (I.prod I)) p :=
    du.comp (f := fun x : E => (x,u x)) p (di.prodMk hu)
  rw [e] at goal
  exact goal

/-- Every angular diffeomorphism has a normalized linear factor carrying its
full first jet at the chosen direction. The residual fixes that direction and
has identity derivative there. -/
theorem factor_cone (t : E ≃ E)
    (hom : ∀ (r : ℝ), 0 ≤ r → ∀ x, t (r • x)=r • t x)
    (norm : ∀ x, ‖t x‖=‖x‖)
    (smooth : ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ t x ∧ ContDiffAt ℝ ∞ t.symm x)
    (p : E) (hp : ‖p‖=1) :
    ∃ (B : E ≃L[ℝ] E) (h : E ≃ E),
      (∀ (r : ℝ), 0 ≤ r → ∀ x, h (r • x)=r • h x) ∧ (∀ x, ‖h x‖=‖x‖) ∧
      (∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ h x ∧ ContDiffAt ℝ ∞ h.symm x) ∧
      h p=p ∧ HasFDerivAt h (ContinuousLinearMap.id ℝ E) p ∧
      ∀ x, t x=regular B (h x) := by
  have pn : p ≠ 0 := by intro e;simp [e] at hp
  have norm_inv (x : E) : ‖t.symm x‖=‖x‖ := by simpa using (norm (t.symm x)).symm
  have tnon {x : E} (hx : x ≠ 0) : t x ≠ 0 := norm_ne_zero_iff.mp (by rw [norm];exact norm_ne_zero_iff.mpr hx)
  obtain ⟨B,dB,_⟩ := derivative_equiv t ((smooth p pn).1.differentiableAt (by simp))
    ((smooth (t p) (tnon pn)).2.differentiableAt (by simp))
  have radial : B p=t p := radial_derivative dB hom
  let h := t.trans (regularEquiv B.symm)
  have point (x : E) : h x=regular B.symm (t x) := rfl
  have preimage (x : E) : h.symm x=t.symm (regular B x) := rfl
  have ufix : B.symm (t p)=p := radial ▸ B.symm_apply_apply p
  have hu : HasFDerivAt (fun x => B.symm (t x)) (ContinuousLinearMap.id ℝ E) p := by
    have comp := B.symm.hasFDerivAt.comp p dB
    have eq : B.symm.toContinuousLinearMap.comp B.toContinuousLinearMap=ContinuousLinearMap.id ℝ E :=
      ContinuousLinearMap.ext (fun x => B.symm_apply_apply x)
    rw [eq] at comp
    exact comp
  refine ⟨B,h,?_,?_,?_,?_,?_,?_⟩
  · intro r hr x;rw [point,hom r hr,regular_smul _ r hr,point]
  · intro x;rw [point,regular_norm,norm]
  · intro x hx
    have rn : regular B x ≠ 0 := norm_ne_zero_iff.mp (by rw [regular_norm];exact norm_ne_zero_iff.mpr hx)
    exact ⟨(regular_smooth B.symm (tnon hx)).comp x (smooth x hx).1,
      ((smooth _ rn).2).comp x (regular_smooth B hx)⟩
  · rw [point,regular,norm,ufix,div_self (norm_ne_zero_iff.mpr pn),one_smul]
  · have eq : (h : E → E)=(fun x => (‖x‖ / ‖B.symm (t x)‖) • B.symm (t x)) := by
      funext x;rw [point,regular,norm]
    rw [eq]
    exact normalized_identity_jet pn ufix hu
  · intro x;rw [point];exact (regular_inverse B.symm (t x)).symm

end FirstJet

namespace RadialExtension
open Set Filter
open scoped ContDiff Topology NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive-homogeneous extension from unit directions. The algebraic and
smooth extension argument is also used in the companion radial extension step. -/
noncomputable def rad (f : E → E) (x : E) : E := ‖x‖ • f (NormedSpace.normalize x)

theorem on_unit (f : E → E) {u : E} (hu : ‖u‖=1) : rad f u=f u := by
  simp [rad,hu,NormedSpace.normalize_eq_self_of_norm_eq_one hu]

theorem norm_rad (f : E → E) (hf : ∀ u, ‖u‖=1 → ‖f u‖=1) (x : E) : ‖rad f x‖=‖x‖ := by
  by_cases hx : x=0
  · simp [rad,hx]
  · simp [rad,norm_smul,hf _ (NormedSpace.norm_normalize hx)]

theorem rad_inverse (f g : E → E) (hf : ∀ u, ‖u‖=1 → ‖f u‖=1)
    (hgf : ∀ u, ‖u‖=1 → g (f u)=u) : Function.LeftInverse (rad g) (rad f) := by
  intro x
  by_cases hx : x=0
  · simp [hx,rad]
  have hu := NormedSpace.norm_normalize hx
  have hd : NormedSpace.normalize (rad f x)=f (NormedSpace.normalize x) :=
    (NormedSpace.normalize_smul_of_pos (norm_pos_iff.mpr hx) _).trans
      (NormedSpace.normalize_eq_self_of_norm_eq_one (hf _ hu))
  change ‖rad f x‖ • g (NormedSpace.normalize (rad f x))=x
  rw [norm_rad f hf x,hd,hgf _ hu,NormedSpace.norm_smul_normalize]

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

theorem angular_model (f g : E → E)
    (fg : ∀ u, ‖u‖=1 → ‖f u‖=1 ∧ ‖g u‖=1 ∧ g (f u)=u ∧ f (g u)=u ∧
      ContDiffAt ℝ ∞ f u ∧ ContDiffAt ℝ ∞ g u) :
    ∃ t : E ≃ E, (∀ (r : ℝ), 0 ≤ r → ∀ x, t (r • x)=r • t x) ∧
      (∀ x, ‖t x‖=‖x‖) ∧ (∀ u, ‖u‖=1 → t u=f u) ∧
      ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ t x ∧ ContDiffAt ℝ ∞ t.symm x := by
  let t : E ≃ E := ⟨rad f,rad g,rad_inverse f g (fun u h => (fg u h).1) (fun u h => (fg u h).2.2.1),
    rad_inverse g f (fun u h => (fg u h).2.1) (fun u h => (fg u h).2.2.2.1)⟩
  exact ⟨t,rad_hom f,norm_rad f (fun u h => (fg u h).1),fun u h => on_unit f h,
    fun x hx => ⟨rad_smooth f (fun u h => (fg u h).2.2.2.2.1) x hx,
      rad_smooth g (fun u h => (fg u h).2.2.2.2.2) x hx⟩⟩

end RadialExtension

namespace LinearPath
open Set Filter
open scoped ContDiff Topology
open OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3
open FirstJet RadialExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Normalize a nonsingular linear path chosen by the polar-decomposition
argument of the ancestor reduction. Both the path and its inverse are smooth
on the entire punctured cone. -/
theorem angular_linear_path (B : E ≃L[ℝ] E) :
    ∃ (a : E ≃ₗᵢ[ℝ] E) (A : ℝ → E ≃ E),
      (∀ s x, ‖A s x‖ = ‖x‖) ∧ (∀ x, A 0 x = a x) ∧
      (∀ x, A 1 x = regular B x) ∧
      ∀ s (x : E), x ≠ 0 →
        ContDiffAt ℝ ∞ (fun z : ℝ × E => A z.1 z.2) (s,x) ∧
        ContDiffAt ℝ ∞ (fun z : ℝ × E => (A z.1).symm z.2) (s,x) := by
  classical
  obtain ⟨a, step⟩ := regular_segment_from_isometry B
  let C (s : ℝ) : E →L[ℝ] E :=
    (1 - Real.smoothTransition s) • a.toContinuousLinearEquiv.toContinuousLinearMap +
    Real.smoothTransition s • B.toContinuousLinearMap
  have hC (s : ℝ) : Function.Bijective (C s) :=
    step _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let L (s : ℝ) := ContinuousLinearEquiv.ofBijective (C s)
    (LinearMap.ker_eq_bot.mpr (hC s).1) (LinearMap.range_eq_top.mpr (hC s).2)
  have lin (s : ℝ) (x : E) : L s x = C s x := rfl
  have l0 (x : E) : L 0 x = a x := by rw [lin]; simp [C]
  have l1 (x : E) : L 1 x = B x := by rw [lin]; simp [C]
  have smoothL : ContDiff ℝ ∞ (fun s => (L s).toContinuousLinearMap) := by
    change ContDiff ℝ ∞ C
    exact ((contDiff_const.sub Real.smoothTransition.contDiff).smul contDiff_const).add
      (Real.smoothTransition.contDiff.smul contDiff_const)
  have smoothInv : ContDiff ℝ ∞ (fun s => (L s).symm.toContinuousLinearMap) := by
    apply contDiff_iff_contDiffAt.mpr
    intro s
    have hh := (contDiffAt_map_inverse (n := ∞) (L s)).comp
      (f := fun q => (L q).toContinuousLinearMap) s smoothL.contDiffAt
    simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using hh
  let A (s : ℝ) := regularEquiv (L s)
  have sm (q : ℝ → E ≃L[ℝ] E) (hq : ContDiff ℝ ∞ (fun s => (q s).toContinuousLinearMap))
      (s : ℝ) (x : E) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (fun z : ℝ × E => regular (q z.1) z.2) (s,x) := by
    have hval : ContDiffAt ℝ ∞ (fun z : ℝ × E => q z.1 z.2) (s,x) :=
      (hq.comp contDiff_fst).contDiffAt.clm_apply contDiffAt_snd
    have hn : q s x ≠ 0 := by simpa using hx
    exact ((contDiffAt_snd.norm ℝ hx).div (hval.norm ℝ hn) (norm_ne_zero_iff.mpr hn)).smul hval
  have ha (x) : A 0 x = a x := by
    change (‖x‖ / ‖L 0 x‖) • L 0 x = a x
    by_cases hx : x = 0
    · simp [hx,l0]
    · rw [l0, a.norm_map, div_self (norm_ne_zero_iff.mpr hx), one_smul]
  refine ⟨a,A,fun s => regular_norm (L s),ha,?_,?_⟩
  · intro x
    change (‖x‖/‖L 1 x‖) • L 1 x = (‖x‖/‖B x‖) • B x
    rw [l1]
  · intro s x hx
    exact ⟨sm L smoothL s x hx, sm (fun v => (L v).symm) smoothInv s x hx⟩

end LinearPath

end OMA.SphereFirstJet

open OMA.SphereFirstJet

theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R1_H1_R1.H1 := by
  intro n E f g fg p hp
  obtain ⟨t,hom,norm,onUnit,smooth⟩ := RadialExtension.angular_model f g fg
  obtain ⟨B,h,hHom,hNorm,hSmooth,fix,jet,factor⟩ :=
    FirstJet.factor_cone t hom norm smooth p hp
  obtain ⟨a,L,nL,L0,L1,sL⟩ := LinearPath.angular_linear_path B
  refine ⟨a,L,h,nL,L0,?_,sL,hHom,hNorm,hSmooth,fix,jet⟩
  intro u hu
  exact (L1 (h u)).trans ((factor u).symm.trans (onUnit u hu))
