import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R3
import Mathlib

/-! Spectral generators admit smooth angular isotopies. The proper local homeomorphism of the punctured family has locally constant fiber cardinality; its identity slice has one sheet. Radial normalization and smooth reparameterization give the endpoint isotopy. The unit-direction extension and reconstruction results come from the merged R3 reduction. -/
-- Credit: @para1lel

section
open scoped ContDiff

namespace OMA.ConeNormalize
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def PosHom (f : E → E) : Prop := ∀ (r : ℝ), 0 ≤ r → ∀ x, f (r • x) = r • f x

private theorem zero_of_hom {f : E → E} (h : PosHom f) : f 0 = 0 := by simpa using h 0 le_rfl 0

private theorem inv_hom (g : E ≃ E) (h : PosHom g) : PosHom g.symm := by
  intro r hr x
  apply g.injective
  rw [g.apply_symm_apply, h r hr, g.apply_symm_apply]

noncomputable def radial (g : E → E) (x : E) : E := (‖x‖ / ‖g x‖) • g x

private theorem nonzero {g : E ≃ E} (h : PosHom g) {x : E} (hx : x ≠ 0) : g x ≠ 0 := by
  intro hg
  exact hx (g.injective (hg.trans (zero_of_hom h).symm))

theorem radial_norm (g : E ≃ E) (h : PosHom g) (x : E) : ‖radial g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, radial]
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (nonzero h hx))]

private theorem leftInv (g : E ≃ E) (h : PosHom g) : Function.LeftInverse (radial g.symm) (radial g) := by
  intro x
  by_cases hx : x = 0
  · simp [hx, radial]
  have hv : g.symm (radial g x) = (‖x‖ / ‖g x‖) • x := by
    rw [radial, inv_hom g h _ (div_nonneg (norm_nonneg _) (norm_nonneg _)), g.symm_apply_apply]
  change (‖radial g x‖ / ‖g.symm (radial g x)‖) • g.symm (radial g x) = x
  rw [radial_norm g h, hv, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)), smul_smul]
  have hscalar : ‖x‖ / (‖x‖ / ‖g x‖ * ‖x‖) * (‖x‖ / ‖g x‖) = 1 := by
    field_simp [norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr (nonzero h hx)]
  rw [hscalar, one_smul]

noncomputable def equiv (g : E ≃ E) (h : PosHom g) : E ≃ E where
  toFun := radial g
  invFun := radial g.symm
  left_inv := leftInv g h
  right_inv := leftInv g.symm (inv_hom g h)

theorem radial_hom (g : E ≃ E) (h : PosHom g) : PosHom (radial g) := by
  intro r hr x
  by_cases hz : r = 0
  · simp [hz, radial]
  by_cases hx : x = 0
  · simp [hx, radial]
  simp only [radial, h r hr, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, smul_smul]
  congr 1
  field_simp [hz, norm_ne_zero_iff.mpr (nonzero h hx)]

theorem smooth_radial {G : ℝ → E ≃ E} (h : ∀ s, PosHom (G s)) {s : ℝ} {x : E} (hx : x ≠ 0)
    (hd : ContDiffAt ℝ ∞ (fun z : ℝ × E => G z.1 z.2) (s,x)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E => (equiv (G z.1) (h z.1)) z.2) (s,x) := by
  exact ((contDiffAt_snd.norm ℝ hx).div (hd.norm ℝ (nonzero (h s) hx))
    (norm_ne_zero_iff.mpr (nonzero (h s) hx))).smul hd

theorem smooth_radial_inv {G : ℝ → E ≃ E} (h : ∀ s, PosHom (G s)) {s : ℝ} {x : E} (hx : x ≠ 0)
    (hd : ContDiffAt ℝ ∞ (fun z : ℝ × E => (G z.1).symm z.2) (s,x)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E => (equiv (G z.1) (h z.1)).symm z.2) (s,x) :=
  smooth_radial (G := fun t => (G t).symm) (fun t => inv_hom (G t) (h t)) hx hd

end OMA.ConeNormalize
end

section
/-! Angular isotopies of homogeneous permutations and their restriction to unit directions. -/


open Set
open scoped ContDiff

namespace OMA.ConeAngularProduct

open ConeNormalize
open OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A positively homogeneous family that preserves norms on the parameter interval and
is jointly smooth there, in both directions, away from the origin. -/
structure IsAngularPath (A : ℝ → Equiv.Perm E) : Prop where
  hom : ∀ s, PosHom (A s)
  norm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, ‖A s x‖ = ‖x‖
  smooth : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, x ≠ 0 →
    ContDiffAt ℝ ∞ (fun z : ℝ × E => A z.1 z.2) (s, x) ∧
    ContDiffAt ℝ ∞ (fun z : ℝ × E => (A z.1).symm z.2) (s, x)

namespace IsAngularPath

variable {A B : ℝ → Equiv.Perm E}

protected theorem const (a : E ≃ₗᵢ[ℝ] E) : IsAngularPath (fun _ => a.toEquiv) where
  hom := fun _ r _ x => a.map_smul r x
  norm := fun _ _ => a.norm_map
  smooth := fun _ _ _ _ =>
    ⟨a.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ contDiffAt_snd,
      a.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ contDiffAt_snd⟩

theorem norm_symm (hA : IsAngularPath A) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : E) :
    ‖(A s).symm x‖ = ‖x‖ := by
  simpa only [Equiv.apply_symm_apply] using (hA.norm s hs ((A s).symm x)).symm

protected theorem symm (hA : IsAngularPath A) : IsAngularPath (fun s => (A s).symm) where
  hom := fun s => inverse_positive_homogeneous (A s) (hA.hom s)
  norm := fun _ hs => hA.norm_symm hs
  smooth := fun s hs x hx => (hA.smooth s hs x hx).symm

protected theorem trans (hA : IsAngularPath A) (hB : IsAngularPath B) :
    IsAngularPath (fun s => (A s).trans (B s)) where
  hom := by
    intro s r hr x
    change B s (A s (r • x)) = r • B s (A s x)
    rw [hA.hom s r hr, hB.hom s r hr]
  norm := fun s hs x => (hB.norm s hs (A s x)).trans (hA.norm s hs x)
  smooth := by
    intro s hs x hx
    have hAx : A s x ≠ 0 := norm_ne_zero_iff.mp <| by
      rw [hA.norm s hs x]
      exact norm_ne_zero_iff.mpr hx
    have hBx : (B s).symm x ≠ 0 := norm_ne_zero_iff.mp <| by
      rw [hB.norm_symm hs x]
      exact norm_ne_zero_iff.mpr hx
    exact ⟨(hB.smooth s hs (A s x) hAx).1.comp
        (f := fun z : ℝ × E => (z.1, A z.1 z.2)) (s, x)
        (contDiffAt_fst.prodMk (hA.smooth s hs x hx).1),
      (hA.smooth s hs ((B s).symm x) hBx).2.comp
        (f := fun z : ℝ × E => (z.1, (B z.1).symm z.2)) (s, x)
        (contDiffAt_fst.prodMk (hB.smooth s hs x hx).2)⟩

end IsAngularPath

/-- A permutation that can be joined to a linear isometry by an angular isotopy. -/
def HasAngularIsotopy (t : Equiv.Perm E) : Prop :=
  ∃ (a : E ≃ₗᵢ[ℝ] E) (A : ℝ → Equiv.Perm E), IsAngularPath A ∧ A 0 = a.toEquiv ∧ A 1 = t

namespace HasAngularIsotopy

variable {t u : Equiv.Perm E}

theorem of_linearIsometry (a : E ≃ₗᵢ[ℝ] E) : HasAngularIsotopy a.toEquiv :=
  ⟨a, fun _ => a.toEquiv, IsAngularPath.const a, rfl, rfl⟩

protected theorem trans (ht : HasAngularIsotopy t) (hu : HasAngularIsotopy u) :
    HasAngularIsotopy (t.trans u) := by
  obtain ⟨a, A, hA, hA0, hA1⟩ := ht
  obtain ⟨b, B, hB, hB0, hB1⟩ := hu
  exact ⟨a.trans b, fun s => (A s).trans (B s), hA.trans hB,
    congrArg₂ Equiv.trans hA0 hB0, congrArg₂ Equiv.trans hA1 hB1⟩

protected theorem symm (ht : HasAngularIsotopy t) : HasAngularIsotopy t.symm := by
  obtain ⟨a, A, hA, hA0, hA1⟩ := ht
  exact ⟨a.symm, fun s => (A s).symm, hA.symm, congrArg Equiv.symm hA0, congrArg Equiv.symm hA1⟩

end HasAngularIsotopy

/-- The subgroup of permutations admitting an angular isotopy from a linear isometry. -/
def angularSubgroup (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Subgroup (Equiv.Perm E) where
  carrier := {t | HasAngularIsotopy t}
  one_mem' := HasAngularIsotopy.of_linearIsometry (LinearIsometryEquiv.refl ℝ E)
  mul_mem' := fun ht hu => hu.trans ht
  inv_mem' := fun ht => ht.symm

@[simp] theorem mem_angularSubgroup {t : Equiv.Perm E} :
    t ∈ angularSubgroup E ↔ HasAngularIsotopy t := Iff.rfl

theorem mem_of_linearIsometry (a : E ≃ₗᵢ[ℝ] E) : a.toEquiv ∈ angularSubgroup E :=
  HasAngularIsotopy.of_linearIsometry a

theorem mem_of_isotopy {t : Equiv.Perm E} (a : E ≃ₗᵢ[ℝ] E) (A : ℝ → Equiv.Perm E)
    (hA : IsAngularPath A) (hzero : A 0 = a.toEquiv) (hone : A 1 = t) :
    t ∈ angularSubgroup E :=
  ⟨a, A, hA, hzero, hone⟩

/-- The angular isotopy conclusion of `H3`, expressed on the unit sphere. -/
abbrev SphereIsotopy (t : E → E) : Prop :=
  ∃ (a : E ≃ₗᵢ[ℝ] E) (A : ℝ → E ≃ E),
    (∀ s (r : ℝ), 0 ≤ r → ∀ x, A s (r • x) = r • A s x) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ u, ‖u‖ = 1 → ‖A s u‖ = 1) ∧
    (∀ u, ‖u‖ = 1 → A 0 u = a u ∧ A 1 u = t u) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ u, ‖u‖ = 1 →
      ContDiffAt ℝ ∞ (fun z : ℝ × E => A z.1 z.2) (s, u) ∧
      ContDiffAt ℝ ∞ (fun z : ℝ × E => (A z.1).symm z.2) (s, u))

theorem sphere_isotopy_of_mem {t : Equiv.Perm E} (ht : t ∈ angularSubgroup E) :
    SphereIsotopy t := by
  obtain ⟨a, A, hA, hzero, hone⟩ := mem_angularSubgroup.mp ht
  refine ⟨a, A, hA.hom, ?_, ?_, ?_⟩
  · intro s hs u hu
    exact (hA.norm s hs u).trans hu
  · intro u _
    exact ⟨congrArg (fun e : Equiv.Perm E => e u) hzero,
      congrArg (fun e : Equiv.Perm E => e u) hone⟩
  · intro s hs u hu
    exact hA.smooth s hs u (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))

/-- Restriction of subgroup membership to the literal conclusion of `H3`. -/
theorem h3_of_mem (t : E ≃ₜ E) (ht : t.toEquiv ∈ angularSubgroup E) : SphereIsotopy t :=
  sphere_isotopy_of_mem ht

/-- Positive homogeneity extends the sphere formulation to the subgroup formulation. -/
theorem mem_of_sphere_isotopy {t : Equiv.Perm E} (ht : PosHom t) (h : SphereIsotopy t) :
    t ∈ angularSubgroup E := by
  obtain ⟨a, A, hhom, hnorm, hend, hsmooth⟩ := h
  refine mem_of_isotopy a A ⟨hhom, ?_, ?_⟩ (Equiv.ext ?_) (Equiv.ext ?_)
  · intro s hs x
    by_cases hx : x = 0
    · subst x
      have hzero : A s 0 = 0 := by simpa using hhom s 0 le_rfl 0
      rw [hzero]
    · rw [positive_homogeneous_reconstruct (A s) (hhom s) x, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), hnorm s hs _ (unit_direction hx), mul_one]
  · intro s hs x hx
    exact ⟨jointly_smooth_of_unit_directions (fun r y => A r y) hhom s
        (fun u hu => (hsmooth s hs u hu).1) hx,
      jointly_smooth_of_unit_directions (fun r y => (A r).symm y)
        (fun r => inverse_positive_homogeneous (A r) (hhom r)) s
        (fun u hu => (hsmooth s hs u hu).2) hx⟩
  · exact on_sphere_determines_cone (hhom 0) (fun r _ x => a.map_smul r x)
      (fun u hu => (hend u hu).1)
  · exact on_sphere_determines_cone (hhom 1) ht (fun u hu => (hend u hu).2)

end OMA.ConeAngularProduct
end

section
open Filter Set
open scoped ContDiff Convex NNReal Topology


namespace OMA.ConeDerivative

open OMA.ConeNormalize (PosHom)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f g : E → E} {K : ℝ≥0}

/-- The Fréchet derivative of a positively homogeneous map is constant along positive rays. -/
theorem fderiv_smul (hf : PosHom f) {r : ℝ} (hr : 0 < r) (x : E) :
    fderiv ℝ f (r • x) = fderiv ℝ f x := by
  let := invertibleOfNonzero hr.ne'
  have h : (fun y => f (r • y)) = r • f := funext (hf r hr.le)
  apply smul_right_injective (E →L[ℝ] E) hr.ne'
  change r • fderiv ℝ f (r • x) = r • fderiv ℝ f x
  rw [← fderiv_comp_smul, h, fderiv_const_smul_of_invertible]

/-- The derivative in the radial direction recovers the value of a homogeneous map. -/
theorem fderiv_apply_self (hf : PosHom f) {x : E} (hd : DifferentiableAt ℝ f x) :
    fderiv ℝ f x x = f x := by
  have hline : HasDerivAt (fun r : ℝ => r • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h₁ : HasDerivAt (fun r : ℝ => f (r • x)) (fderiv ℝ f x x) 1 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 1 hline (one_smul ℝ x).symm
  have h₂ : HasDerivAt (fun r : ℝ => f (r • x)) (f x) 1 := by
    have hlinear : HasDerivAt (fun r : ℝ => r • f x) (f x) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const (f x)
    apply hlinear.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
    exact hf r hr.le x
  exact h₁.deriv.symm.trans h₂.deriv


end OMA.ConeDerivative
end

section
namespace OMA.ConeChordSpectrum
open Set ConeDerivative ConeNormalize
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The derivative has no nonpositive real eigenvalue at any unit direction. -/
def AvoidsRay (t : E → E) : Prop := ∀ u, ‖u‖ = 1 → ∀ a : ℝ, a ≤ 0 →
  ∀ v : E, fderiv ℝ t u v = a • v → v = 0

def chord (t : E → E) (s : ℝ) (x : E) := (1-s) • x + s • t x

omit [FiniteDimensional ℝ E] in
theorem chord_hom {t : E → E} (hh : PosHom t) (s : ℝ) : PosHom (chord t s) := by
  intro r hr x
  simp only [chord,hh r hr,smul_add,smul_comm (1-s) r,smul_comm s r]

theorem chord_regular {t : E → E} (hh : PosHom t) (hd : ∀ x ≠ 0, DifferentiableAt ℝ t x)
    (h : AvoidsRay t) {s : ℝ} (hs : s ∈ Icc 0 1) {x : E} (hx : x ≠ 0) :
    ∃ A : E ≃L[ℝ] E, HasFDerivAt (chord t s) (A : E →L[ℝ] E) x := by
  let D := (1-s) • ContinuousLinearMap.id ℝ E + s • fderiv ℝ t x
  have hD : HasFDerivAt (chord t s) D x := ((hasFDerivAt_id x).const_smul (1-s)).add ((hd x hx).hasFDerivAt.const_smul s)
  have hi : Function.Injective D := by
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective D.toLinearMap)
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change (1-s) • v + s • (fderiv ℝ t x v) = 0 at hv
    by_cases hzero : s = 0
    · simpa [hzero] using hv
    have sp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hzero)
    have hn := norm_pos_iff.mpr hx
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
    apply h _ hu (s⁻¹ * (-(1-s))) (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.1) (by linarith [hs.2])) v
    rw [fderiv_smul hh (inv_pos.mpr hn),mul_smul,neg_smul]
    have he : s • fderiv ℝ t x v = -((1-s) • v) := eq_neg_of_add_eq_zero_right hv
    rw [← he, inv_smul_smul₀ hzero]
  exact ⟨(LinearEquiv.ofInjectiveEndo D.toLinearMap hi).toContinuousLinearEquiv,hD⟩

theorem chord_ne_zero {t : E → E} (hh : PosHom t) (hd : ∀ x ≠ 0, DifferentiableAt ℝ t x)
    (h : AvoidsRay t) {s : ℝ} (hs : s ∈ Icc 0 1) {x : E} (hx : x ≠ 0) : chord t s x ≠ 0 := by
  obtain ⟨A,hA⟩ := chord_regular hh hd h hs hx
  have he := fderiv_apply_self (chord_hom hh s) hA.differentiableAt
  rw [hA.fderiv] at he
  intro hzero
  exact hx (A.injective ((he.trans hzero).trans A.map_zero.symm))

end OMA.ConeChordSpectrum
end

section
/-! Spectral equivalence and monotonicity tests for straight homogeneous interpolation. -/

namespace OMA.ConeChordSpectrum
open Set ConeNormalize
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem avoidsRay_iff_regular {t : E → E} (hh : PosHom t) (hd : ∀ x ≠ 0, DifferentiableAt ℝ t x) :
    AvoidsRay t ↔ ∀ s ∈ Icc (0:ℝ) 1, ∀ x ≠ 0,
      ∃ A : E ≃L[ℝ] E, HasFDerivAt (chord t s) (A : E →L[ℝ] E) x := by
  refine ⟨fun h _ hs _ hx => chord_regular hh hd h hs hx,?_⟩
  intro h u hu a ha v hv
  have hp : 0 < 1-a := by linarith
  let s := (1-a)⁻¹
  have hs : s ∈ Icc (0:ℝ) 1 := ⟨(inv_pos.mpr hp).le, (inv_le_one₀ hp).mpr (by linarith)⟩
  have hu' : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  obtain ⟨A,hA⟩ := h s hs u hu'
  have hD : HasFDerivAt (chord t s) ((1-s) • ContinuousLinearMap.id ℝ E + s • fderiv ℝ t u) u :=
    ((hasFDerivAt_id u).const_smul (1-s)).add ((hd u hu').hasFDerivAt.const_smul s)
  have he := DFunLike.congr_fun (hA.unique hD) v
  change A v = (1-s) • v + s • fderiv ℝ t u v at he
  have hcoeff : 1-s+s*a = 0 := by dsimp [s]; field_simp; ring
  apply A.injective
  rw [he, hv,smul_smul,← add_smul,hcoeff,zero_smul,map_zero]


end OMA.ConeChordSpectrum
end

section
open Set

namespace ConeProperCover

variable {X Y P : Type*} {f : X → Y}

/-- A map whose fibers all have one element is bijective. -/
theorem bijective_of_forall_fiberCard_eq_one
    (h : ∀ y : Y, Nat.card (f ⁻¹' ({y} : Set Y)) = 1) : Function.Bijective f := by
  refine (Function.bijective_iff_existsUnique f).2 fun y ↦ ?_
  obtain ⟨x, hx⟩ := Nat.card_eq_one_iff_exists.mp (h y)
  exact ⟨x, x.property, fun x' hx' ↦ congrArg Subtype.val (hx ⟨x', hx'⟩)⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- The fibers of a proper local homeomorphism are compact and discrete, hence finite. -/
theorem finite_fiber (hproper : IsProperMap f) (hlocal : IsLocalHomeomorph f) (y : Y) :
    (f ⁻¹' ({y} : Set Y)).Finite := by
  apply (hproper.isCompact_preimage isCompact_singleton).finite
  refine IsDiscrete.of_openPartialHomeomorph f subset_rfl fun x _ ↦ ?_
  obtain ⟨e, hx, he⟩ := hlocal x
  exact ⟨e, hx, he.symm⟩

variable [T2Space X]

/-- A proper local homeomorphism with Hausdorff domain is a covering map. -/
theorem isCoveringMap (hproper : IsProperMap f) (hlocal : IsLocalHomeomorph f) :
    IsCoveringMap f := by
  intro y
  refine hproper.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph
    (finite_fiber hproper hlocal y) fun x _ ↦ ?_
  obtain ⟨e, hx, he⟩ := hlocal x
  exact ⟨e, hx, he.symm⟩

/-- A proper local homeomorphism has locally constant fiber cardinality. -/
theorem isLocallyConstant_fiberCard (hproper : IsProperMap f) (hlocal : IsLocalHomeomorph f) :
    IsLocallyConstant (fun y : Y ↦ Nat.card (f ⁻¹' ({y} : Set Y))) := by
  apply (IsLocallyConstant.iff_exists_open _).2
  intro y
  obtain ⟨hdiscrete, U, hy, hU, hpreimage, e, he⟩ := isCoveringMap hproper hlocal y
  refine ⟨U, hU, hy, fun z hz ↦ ?_⟩
  have hcovered : IsEvenlyCovered f z (f ⁻¹' ({y} : Set Y)) :=
    ⟨hdiscrete, U, hz, hU, hpreimage, e, he⟩
  exact Nat.card_congr hcovered.fiberHomeomorph.symm.toEquiv

/-- Fiber cardinality is constant along a continuous map from a preconnected parameter space. -/
theorem fiberCard_eq_along [TopologicalSpace P] [PreconnectedSpace P]
    (hproper : IsProperMap f) (hlocal : IsLocalHomeomorph f) {g : P → Y}
    (hg : Continuous g) (p q : P) :
    Nat.card (f ⁻¹' ({g p} : Set Y)) = Nat.card (f ⁻¹' ({g q} : Set Y)) :=
  IsLocallyConstant.apply_eq_of_preconnectedSpace
    ((isLocallyConstant_fiberCard hproper hlocal).comp_continuous hg) p q

/-- Along each slice of a product, the fibers have the same cardinality. -/
theorem fiberCard_eq_prod [TopologicalSpace P] [PreconnectedSpace P] {F : X → P × Y}
    (hproper : IsProperMap F) (hlocal : IsLocalHomeomorph F) (p q : P) (y : Y) :
    Nat.card (F ⁻¹' ({(p, y)} : Set (P × Y))) = Nat.card (F ⁻¹' ({(q, y)} : Set (P × Y))) :=
  fiberCard_eq_along hproper hlocal (continuous_id.prodMk continuous_const) p q

/-- Over a preconnected target, a singleton fiber forces every fiber to be a singleton. -/
theorem fiberCard_eq_one [PreconnectedSpace Y]
    (hproper : IsProperMap f) (hlocal : IsLocalHomeomorph f) {y₀ : Y}
    (h₀ : Nat.card (f ⁻¹' ({y₀} : Set Y)) = 1) (y : Y) :
    Nat.card (f ⁻¹' ({y} : Set Y)) = 1 :=
  (fiberCard_eq_along hproper hlocal continuous_id y y₀).trans h₀

/-- A proper local homeomorphism over a preconnected target is bijective if one fiber is a singleton. -/
theorem bijective_of_fiberCard_eq_one [PreconnectedSpace Y]
    (hproper : IsProperMap f) (hlocal : IsLocalHomeomorph f) {y₀ : Y}
    (h₀ : Nat.card (f ⁻¹' ({y₀} : Set Y)) = 1) : Function.Bijective f :=
  bijective_of_forall_fiberCard_eq_one (fiberCard_eq_one hproper hlocal h₀)

end ConeProperCover
end

section
open Set

namespace ConeFiberSlices

/-- A proper local homeomorphism preserving the parameter is bijective on each slice if its
restriction to one slice is the identity and the parameter space is preconnected. -/
theorem bijective_slices_of_proper_localHomeomorph {P Y : Type*}
    [TopologicalSpace P] [T2Space P] [PreconnectedSpace P]
    [TopologicalSpace Y] [T2Space Y] (S : P → Y → Y) (p₀ : P)
    (hproper : IsProperMap (fun z : P × Y ↦ (z.1, S z.1 z.2)))
    (hlocal : IsLocalHomeomorph (fun z : P × Y ↦ (z.1, S z.1 z.2)))
    (h₀ : S p₀ = id) (p : P) : Function.Bijective (S p) := by
  let U : P × Y → P × Y := fun z ↦ (z.1, S z.1 z.2)
  have initial_fiber (y : Y) : Nat.card (U ⁻¹' ({(p₀, y)} : Set (P × Y))) = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨(p₀, y), Prod.ext rfl (congrFun h₀ y)⟩, fun z ↦ Subtype.ext ?_⟩
    have hz : U z.val = (p₀, y) := z.property
    have hp : z.val.1 = p₀ := congrArg Prod.fst hz
    have hy : S z.val.1 z.val.2 = y := congrArg Prod.snd hz
    exact Prod.ext hp (by simpa only [hp, h₀, id_eq] using hy)
  have hU : Function.Bijective U :=
    ConeProperCover.bijective_of_forall_fiberCard_eq_one fun (q, y) ↦
      (ConeProperCover.fiberCard_eq_prod hproper hlocal q p₀ y).trans (initial_fiber y)
  constructor
  · intro x y hxy
    have h : U (p, x) = U (p, y) := Prod.ext rfl hxy
    exact congrArg Prod.snd (hU.injective h)
  · intro y
    obtain ⟨⟨q, x⟩, hx⟩ := hU.surjective (p, y)
    have hq : q = p := congrArg Prod.fst hx
    subst q
    exact ⟨x, congrArg Prod.snd hx⟩

/-- A map fixing zero and preserving nonzero elements is bijective if its restriction to the
nonzero elements is bijective. -/
theorem bijective_of_punctured {E : Type*} [Zero E] {f : E → E}
    (hzero : f 0 = 0) (hnonzero : ∀ x, x ≠ 0 → f x ≠ 0)
    (hbij : Function.Bijective
      (fun x : {x : E // x ≠ 0} ↦ (⟨f x, hnonzero x x.property⟩ : {x : E // x ≠ 0}))) :
    Function.Bijective f := by
  let punctured (x : {x : E // x ≠ 0}) : {x : E // x ≠ 0} := ⟨f x, hnonzero x x.property⟩
  change Function.Bijective punctured at hbij
  constructor
  · intro x y hxy
    by_cases hx : x = 0
    · subst x
      by_contra hy
      exact hnonzero y (Ne.symm hy) (hxy.symm.trans hzero)
    · have hy : y ≠ 0 := fun hy ↦ hnonzero x hx (hxy.trans ((congrArg f hy).trans hzero))
      have h : punctured ⟨x, hx⟩ = punctured ⟨y, hy⟩ := Subtype.ext hxy
      exact congrArg Subtype.val (hbij.injective h)
  · intro y
    by_cases hy : y = 0
    · exact ⟨0, hzero.trans hy.symm⟩
    · obtain ⟨x, hx⟩ := hbij.surjective ⟨y, hy⟩
      exact ⟨x.val, congrArg Subtype.val hx⟩

end ConeFiberSlices
end

section
open Filter Metric Set Topology

namespace ConeHomogeneousProper

variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : P → E → E}

private theorem map_zero
    (hhom : ∀ (p : P) (a : ℝ) (x : E), 0 < a → F p (a • x) = a • F p x)
    (p : P) : F p 0 = 0 := by
  have h : F p 0 = F p 0 + F p 0 := by
    simpa only [smul_zero, two_smul] using hhom p 2 0 (by norm_num)
  apply add_left_cancel (a := F p 0)
  simpa only [add_zero] using h.symm

variable [TopologicalSpace P] [CompactSpace P] [ProperSpace E]

private theorem exists_norm_lower_bound
    (hF : Continuous (fun z : P × E => F z.1 z.2))
    (hhom : ∀ (p : P) (a : ℝ) (x : E), 0 < a → F p (a • x) = a • F p x)
    (hnz : ∀ (p : P) (x : E), x ≠ 0 → F p x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : P) (x : E), c * ‖x‖ ≤ ‖F p x‖ := by
  let s : Set E := (fun z : P × E => F z.1 z.2) '' (univ ×ˢ sphere (0 : E) 1)
  have hs : IsCompact s := (isCompact_univ.prod (isCompact_sphere (0 : E) 1)).image hF
  have hzero : (0 : E) ∈ sᶜ := by
    rintro ⟨z, hz, hFz⟩
    exact hnz z.1 z.2 (ne_of_mem_sphere hz.2 one_ne_zero) hFz
  obtain ⟨c, hc, hball⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl 0 hzero
  refine ⟨c, hc, fun p x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : E := ‖x‖⁻¹ • x
  have hu : u ∈ sphere (0 : E) 1 := by
    dsimp [u]
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxpos.ne']
  have hFu : F p u ∈ s := ⟨(p, u), ⟨mem_univ _, hu⟩, rfl⟩
  have hlower : c ≤ ‖F p u‖ := le_of_not_gt fun hlt =>
    hball (mem_ball_zero_iff.mpr hlt) hFu
  have hradial : F p x = ‖x‖ • F p u := calc
    F p x = F p (‖x‖ • u) := congrArg (F p) (smul_inv_smul₀ hxpos.ne' x).symm
    _ = ‖x‖ • F p u := hhom p ‖x‖ u hxpos
  calc
    c * ‖x‖ ≤ ‖F p u‖ * ‖x‖ := mul_le_mul_of_nonneg_right hlower hxpos.le
    _ = ‖F p x‖ := by rw [hradial, norm_smul, Real.norm_of_nonneg hxpos.le, mul_comm]

variable [T2Space P]

/-- A jointly continuous, positively homogeneous family with no nonzero roots is proper
with its compact parameter retained in the target. -/
theorem isProperMap
    (hF : Continuous (fun z : P × E => F z.1 z.2))
    (hhom : ∀ (p : P) (a : ℝ) (x : E), 0 < a → F p (a • x) = a • F p x)
    (hnz : ∀ (p : P) (x : E), x ≠ 0 → F p x ≠ 0) :
    IsProperMap (fun z : P × E => (z.1, F z.1 z.2)) := by
  let g : P × E → P × E := fun z => (z.1, F z.1 z.2)
  have hg : Continuous g := continuous_fst.prodMk hF
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hg, fun K hK => ?_⟩
  obtain ⟨c, hc, hlower⟩ := exists_norm_lower_bound hF hhom hnz
  obtain ⟨R, hR⟩ := (hK.image continuous_snd).isBounded.subset_closedBall (0 : E)
  refine (isCompact_univ.prod (isCompact_closedBall (0 : E) (R / c))).of_isClosed_subset
    (hK.isClosed.preimage hg) ?_
  intro z hz
  refine ⟨mem_univ _, mem_closedBall_zero_iff.mpr ((le_div_iff₀ hc).mpr ?_)⟩
  rw [mul_comm]
  exact (hlower z.1 z.2).trans (mem_closedBall_zero_iff.mp (hR ⟨g z, hz, rfl⟩))

/-- The same family is proper after removing the origin in every source and target fiber. -/
theorem isProperMap_punctured
    (hF : Continuous (fun z : P × E => F z.1 z.2))
    (hhom : ∀ (p : P) (a : ℝ) (x : E), 0 < a → F p (a • x) = a • F p x)
    (hnz : ∀ (p : P) (x : E), x ≠ 0 → F p x ≠ 0) :
    IsProperMap (fun z : P × {x : E // x ≠ 0} =>
      (z.1, (⟨F z.1 z.2, hnz z.1 z.2 z.2.property⟩ : {x : E // x ≠ 0}))) := by
  let X := P × {x : E // x ≠ 0}
  let i : X → P × E := Prod.map id Subtype.val
  have hi : IsEmbedding i := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  let g : P × E → P × E := fun z => (z.1, F z.1 z.2)
  have hg : IsProperMap g := isProperMap hF hhom hnz
  let f : X → X := fun z => (z.1, ⟨F z.1 z.2, hnz z.1 z.2 z.2.property⟩)
  change IsProperMap f
  refine isProperMap_iff_ultrafilter_of_t2.mpr
    ⟨hi.isInducing.continuous_iff.mpr (hg.continuous.comp hi.continuous), ?_⟩
  intro U y hy
  have hy' : Tendsto g (U.map i : Filter (P × E)) (𝓝 (i y)) := by
    change Filter.map g (Filter.map i (U : Filter X)) ≤ _
    rw [Filter.map_map]
    exact (hi.continuous.tendsto y).comp hy
  obtain ⟨x, hxy, hx⟩ := hg.ultrafilter_le_nhds_of_tendsto hy'
  have hx_ne : x.2 ≠ 0 := by
    intro hx0
    have h := congrArg Prod.snd hxy
    change F x.1 x.2 = (y.2 : E) at h
    rw [hx0, map_zero hhom] at h
    exact y.2.property h.symm
  refine ⟨(x.1, ⟨x.2, hx_ne⟩), hi.isInducing.tendsto_nhds_iff.mpr ?_⟩
  exact hx

end ConeHomogeneousProper
end

section
open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace ConeChordIFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {t : E → E} {S : Set ℝ}

/-- The straight-line interpolation in the spatial variable. -/
def L (t : E → E) (s : ℝ) (x : E) : E := (1 - s) • x + s • t x

/-- The joint interpolation, keeping the parameter as its first coordinate. -/
def F (t : E → E) (p : ℝ × E) : ℝ × E := (p.1, L t p.1 p.2)

variable (S) in
/-- The domain of the interpolation with the zero section removed. -/
abbrev Domain : Set (ℝ × E) := S ×ˢ ({0}ᶜ : Set E)

variable (t S) in
/-- The interpolation on a parameter set and punctured spatial fibers. -/
def puncturedMap (hne : ∀ s ∈ S, ∀ x ≠ 0, L t s x ≠ 0) :
    Domain (E := E) S → Domain (E := E) S :=
  fun p ↦ ⟨F t p, p.2.1, hne p.1.1 p.2.1 p.1.2 p.2.2⟩

variable (t S) in
/-- The interpolation expressed on the product of the two subtypes. -/
def puncturedProdMap (hne : ∀ s ∈ S, ∀ x ≠ 0, L t s x ≠ 0) :
    S × {x : E // x ≠ 0} → S × {x : E // x ≠ 0} :=
  fun p ↦ (p.1, ⟨L t p.1 p.2, hne p.1 p.1.2 p.2 p.2.2⟩)

omit [NormedSpace ℝ E] in
private theorem isOpen_punctured : IsOpen ({0}ᶜ : Set E) := isClosed_singleton.isOpen_compl

theorem contDiffAt_F (hsmooth : ContDiffOn ℝ ∞ t ({0}ᶜ : Set E))
    {p : ℝ × E} (hx : p.2 ≠ 0) : ContDiffAt ℝ ∞ (F t) p := by
  have hfst : ContDiffAt ℝ ∞ (Prod.fst : ℝ × E → ℝ) p := contDiff_fst.contDiffAt
  have hsnd : ContDiffAt ℝ ∞ (Prod.snd : ℝ × E → E) p := contDiff_snd.contDiffAt
  have ht : ContDiffAt ℝ ∞ t p.2 := hsmooth.contDiffAt (isOpen_punctured.mem_nhds hx)
  exact hfst.prodMk (((contDiffAt_const.sub hfst).smul hsnd).add
    (hfst.smul (ht.comp p hsnd)))

theorem contDiffOn_F (hsmooth : ContDiffOn ℝ ∞ t ({0}ᶜ : Set E)) :
    ContDiffOn ℝ ∞ (F t) (Domain (E := E) S) :=
  fun _ hp ↦ (contDiffAt_F hsmooth hp.2).contDiffWithinAt

private theorem L_eq_shift (t : E → E) (s r : ℝ) (x : E) :
    L t s x = L t r x + (s - r) • (t x - x) := by
  simp only [L, sub_smul, smul_sub, one_smul]
  abel

/-- An invertible spatial derivative gives an invertible block triangular joint derivative. -/
theorem exists_joint_derivative (hsmooth : ContDiffOn ℝ ∞ t ({0}ᶜ : Set E))
    {p : ℝ × E} (hx : p.2 ≠ 0) {A : E ≃L[ℝ] E}
    (hA : HasFDerivAt (L t p.1) (A : E →L[ℝ] E) p.2) :
    ∃ D : (ℝ × E) ≃L[ℝ] (ℝ × E),
      HasFDerivAt (F t) (D : (ℝ × E) →L[ℝ] (ℝ × E)) p := by
  let P := ContinuousLinearMap.fst ℝ ℝ E
  let Q := ContinuousLinearMap.snd ℝ ℝ E
  let u : E → E := fun x ↦ t x - x
  let D := (ContinuousLinearEquiv.refl ℝ ℝ).skewProd A
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (u p.2))
  have hfst : HasFDerivAt Prod.fst P p := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd Q p := hasFDerivAt_snd
  have ht : ContDiffAt ℝ ∞ t p.2 := hsmooth.contDiffAt (isOpen_punctured.mem_nhds hx)
  have hu : HasFDerivAt u (fderiv ℝ u p.2) p.2 :=
    ((ht.sub contDiffAt_id).differentiableAt (by simp)).hasFDerivAt
  have hshift : HasFDerivAt (fun q : ℝ × E ↦ q.1 - p.1) P p := hfst.sub_const p.1
  have hterm : HasFDerivAt (fun q : ℝ × E ↦ (q.1 - p.1) • u q.2)
      (P.smulRight (u p.2)) p := by
    have h := hshift.smul (hu.comp p hsnd)
    change HasFDerivAt (fun q : ℝ × E ↦ (q.1 - p.1) • u q.2) _ p at h
    simpa using h
  have hD : (D : (ℝ × E) →L[ℝ] (ℝ × E)) =
      P.prod ((A : E →L[ℝ] E).comp Q + P.smulRight (u p.2)) := by
    ext q <;> simp [D, P, Q]
  have hF : F t = fun q : ℝ × E ↦ (q.1, L t p.1 q.2 + (q.1 - p.1) • u q.2) := by
    funext q
    exact Prod.ext rfl (L_eq_shift t q.1 p.1 q.2)
  exact ⟨D, hD.symm ▸ hF.symm ▸ hfst.prodMk ((hA.comp p hsnd).add hterm)⟩

private theorem exists_openChart [CompleteSpace E] (hsmooth : ContDiffOn ℝ ∞ t ({0}ᶜ : Set E))
    {p : ℝ × E} (hx : p.2 ≠ 0) {A : E ≃L[ℝ] E}
    (hA : HasFDerivAt (L t p.1) (A : E →L[ℝ] E) p.2) :
    ∃ e : OpenPartialHomeomorph (ℝ × E) (ℝ × E),
      p ∈ e.source ∧ (e : ℝ × E → ℝ × E) = F t ∧
      (∀ q ∈ e.source, q.2 ≠ 0) ∧ ContDiffAt ℝ ∞ e.symm (F t p) := by
  obtain ⟨D, hD⟩ := exists_joint_derivative hsmooth hx hA
  have hf := contDiffAt_F hsmooth hx
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hf.toOpenPartialHomeomorph (F t) hD hn
  let V : Set (ℝ × E) := Prod.snd ⁻¹' ({0}ᶜ : Set E)
  let e' := e.restrOpen V (isOpen_punctured.preimage continuous_snd)
  exact ⟨e', ⟨hf.mem_toOpenPartialHomeomorph_source hD hn, hx⟩, rfl,
    fun _ hq ↦ hq.2, hf.to_localInverse hD hn⟩

/-- The joint interpolation is a local homeomorphism on punctured fibers, even at
endpoints of the parameter set. -/
theorem isLocalHomeomorph_puncturedMap [CompleteSpace E]
    (hsmooth : ContDiffOn ℝ ∞ t ({0}ᶜ : Set E))
    (hD : ∀ s ∈ S, ∀ x ≠ 0, ∃ A : E ≃L[ℝ] E,
      HasFDerivAt (L t s) (A : E →L[ℝ] E) x)
    (hne : ∀ s ∈ S, ∀ x ≠ 0, L t s x ≠ 0) :
    IsLocalHomeomorph (puncturedMap t S hne) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun p ↦ ?_
  obtain ⟨A, hA⟩ := hD p.1.1 p.2.1 p.1.2 p.2.2
  obtain ⟨e, hp, he, hsrc, _⟩ := exists_openChart hsmooth p.2.2 hA
  let U : Set (Domain (E := E) S) := Subtype.val ⁻¹' e.source
  let g := e.source.domRestrict e
  have hg : IsOpenEmbedding ((Domain (E := E) S).restrictPreimage g) :=
    e.isOpenEmbedding_restrict.restrictPreimage _
  have hforward (q : U) : g ⟨q.1.1, q.2⟩ ∈ Domain (E := E) S := by
    change e q.1.1 ∈ Domain (E := E) S
    rw [he]
    exact (puncturedMap t S hne q.1).2
  have hback (q : g ⁻¹' Domain (E := E) S) : q.1.1 ∈ Domain (E := E) S := by
    have hq := q.2
    change e q.1.1 ∈ Domain (E := E) S at hq
    rw [he] at hq
    exact ⟨hq.1, hsrc q.1.1 q.1.2⟩
  let c : U ≃ₜ (g ⁻¹' Domain (E := E) S) :=
    { toFun := fun q ↦ ⟨⟨q.1.1, q.2⟩, hforward q⟩
      invFun := fun q ↦ ⟨⟨q.1.1, hback q⟩, q.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by
        refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
        change Continuous ((Subtype.val : Domain (E := E) S → ℝ × E) ∘
          (Subtype.val : U → Domain (E := E) S))
        exact continuous_subtype_val.comp continuous_subtype_val
      continuous_invFun := by
        refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
        change Continuous ((Subtype.val : e.source → ℝ × E) ∘
          (Subtype.val : (g ⁻¹' Domain (E := E) S) → e.source))
        exact continuous_subtype_val.comp continuous_subtype_val }
  refine ⟨U, (e.open_source.preimage continuous_subtype_val).mem_nhds hp, ?_⟩
  convert hg.comp c.isOpenEmbedding using 1
  funext q
  apply Subtype.ext
  exact congrFun he.symm q.1.1

/-- Product-of-subtypes form of `isLocalHomeomorph_puncturedMap`. -/
theorem isLocalHomeomorph_puncturedProdMap [CompleteSpace E]
    (hsmooth : ContDiffOn ℝ ∞ t ({0}ᶜ : Set E))
    (hD : ∀ s ∈ S, ∀ x ≠ 0, ∃ A : E ≃L[ℝ] E,
      HasFDerivAt (L t s) (A : E →L[ℝ] E) x)
    (hne : ∀ s ∈ S, ∀ x ≠ 0, L t s x ≠ 0) :
    IsLocalHomeomorph (puncturedProdMap t S hne) := by
  let c : Domain (E := E) S ≃ₜ S × {x : E // x ≠ 0} := Homeomorph.Set.prod _ _
  exact c.isLocalHomeomorph.comp
    ((isLocalHomeomorph_puncturedMap hsmooth hD hne).comp c.symm.isLocalHomeomorph)

/-- A family of bijections agreeing with the chords has jointly smooth spatial inverses
within the parameter set, including its endpoints. -/
theorem contDiffOn_symm [CompleteSpace E] (hsmooth : ContDiffOn ℝ ∞ t ({0}ᶜ : Set E))
    (hD : ∀ s ∈ S, ∀ x ≠ 0, ∃ A : E ≃L[ℝ] E,
      HasFDerivAt (L t s) (A : E →L[ℝ] E) x)
    (hne : ∀ s ∈ S, ∀ x ≠ 0, L t s x ≠ 0)
    (B : ℝ → Equiv.Perm E) (hB : ∀ s ∈ S, ∀ x, B s x = L t s x) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ (B p.1).symm p.2) (Domain (E := E) S) := by
  intro p hp
  let a : ℝ × E := (p.1, (B p.1).symm p.2)
  have hzero : B p.1 0 = 0 := by
    obtain ⟨x, hx⟩ := (B p.1).surjective 0
    have hx0 : x = 0 := by
      by_contra h
      exact hne p.1 hp.1 x h ((hB p.1 hp.1 x).symm.trans hx)
    simpa [hx0] using hx
  have hFa : F t a = p := Prod.ext rfl ((hB p.1 hp.1 a.2).symm.trans
    ((B p.1).apply_symm_apply p.2))
  have ha : a.2 ≠ 0 := fun ha ↦ hp.2 (by
    have h := congrArg (B p.1) ha
    rwa [Equiv.apply_symm_apply, hzero] at h)
  obtain ⟨A, hA⟩ := hD p.1 hp.1 a.2 ha
  obtain ⟨e, heSrc, he, _, hSmooth⟩ := exists_openChart hsmooth ha hA
  have hpTgt : p ∈ e.target := by rw [← hFa, ← he]; exact e.map_source heSrc
  have hSmooth' : ContDiffAt ℝ ∞ (fun q ↦ (e.symm q).2) p :=
    contDiff_snd.contDiffAt.comp p (hFa ▸ hSmooth)
  apply hSmooth'.contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_target.mem_nhds hpTgt),
    self_mem_nhdsWithin] with q hqTgt hq
  have hEq : F t (e.symm q) = q := he ▸ e.right_inv hqTgt
  have hs : (e.symm q).1 = q.1 := by
    have h := congrArg (Prod.fst : ℝ × E → ℝ) hEq
    exact h
  apply (B q.1).injective
  rw [Equiv.apply_symm_apply, hB q.1 hq.1, ← hs]
  exact (congrArg Prod.snd hEq).symm

/-- Pointwise joint inverse smoothness for parameters in an open set. -/
theorem contDiffAt_symm [CompleteSpace E] (hS : IsOpen S)
    (hsmooth : ContDiffOn ℝ ∞ t ({0}ᶜ : Set E))
    (hD : ∀ s ∈ S, ∀ x ≠ 0, ∃ A : E ≃L[ℝ] E,
      HasFDerivAt (L t s) (A : E →L[ℝ] E) x)
    (hne : ∀ s ∈ S, ∀ x ≠ 0, L t s x ≠ 0)
    (B : ℝ → Equiv.Perm E) (hB : ∀ s ∈ S, ∀ x, B s x = L t s x)
    {p : ℝ × E} (hp : p ∈ Domain (E := E) S) :
    ContDiffAt ℝ ∞ (fun q : ℝ × E ↦ (B q.1).symm q.2) p :=
  (contDiffOn_symm hsmooth hD hne B hB).contDiffAt ((hS.prod isOpen_punctured).mem_nhds hp)

/-- Joint smoothness of the canonical inverse of bijective spatial chords. -/
theorem contDiffOn_invFun [CompleteSpace E]
    (hsmooth : ContDiffOn ℝ ∞ t ({0}ᶜ : Set E))
    (hD : ∀ s ∈ S, ∀ x ≠ 0, ∃ A : E ≃L[ℝ] E,
      HasFDerivAt (L t s) (A : E →L[ℝ] E) x)
    (hne : ∀ s ∈ S, ∀ x ≠ 0, L t s x ≠ 0)
    (hbij : ∀ s ∈ S, Function.Bijective (L t s)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Function.invFun (L t p.1) p.2)
      (Domain (E := E) S) := by
  classical
  let B (s : ℝ) : Equiv.Perm E :=
    if hs : s ∈ S then Equiv.ofBijective (L t s) (hbij s hs) else Equiv.refl E
  have hB (s : ℝ) (hs : s ∈ S) (x : E) : B s x = L t s x := by simp [B, hs]
  apply (contDiffOn_symm hsmooth hD hne B hB).congr
  intro p hp
  apply (B p.1).injective
  rw [Equiv.apply_symm_apply, hB p.1 hp.1]
  exact Function.rightInverse_invFun (hbij p.1 hp.1).2 p.2

end ConeChordIFT
end

end

section
/-! Smooth reparameterization and radial normalization of closed-interval paths. -/

namespace OMA.ConeClosedPath
open Set Real ConeAngularProduct ConeNormalize
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem smooth_reparam {f : ℝ × E → E}
    (h : ContDiffOn ℝ ∞ f (Icc 0 1 ×ˢ ({0}ᶜ : Set E))) (s : ℝ) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : ℝ × E => f (smoothTransition z.1,z.2)) (s,x) := by
  let g := fun z : ℝ × E => (smoothTransition z.1,z.2)
  have hg : ContDiff ℝ ∞ g := (smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hh : ContDiffOn ℝ ∞ (f ∘ g) (univ ×ˢ ({0}ᶜ : Set E)) := h.comp hg.contDiffOn
    (fun z hz => ⟨⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,hz.2⟩)
  exact hh.contDiffAt ((isOpen_univ.prod isClosed_singleton.isOpen_compl).mem_nhds ⟨mem_univ _,hx⟩)

/-- Normalization and a smooth scalar reparameterization turn a closed-interval family
of homogeneous bijections into a smooth angular isotopy with the same endpoints. -/
theorem sphereIsotopy_of_closedPath (t : Equiv.Perm E) (hn : ∀ x, ‖t x‖ = ‖x‖)
    (B : ℝ → Equiv.Perm E) (hh : ∀ s ∈ Icc (0:ℝ) 1, PosHom (B s))
    (h0 : ∀ x, B 0 x = x) (h1 : ∀ x, B 1 x = t x)
    (hs : ContDiffOn ℝ ∞ (fun z : ℝ × E => B z.1 z.2) (Icc 0 1 ×ˢ ({0}ᶜ : Set E)))
    (hi : ContDiffOn ℝ ∞ (fun z : ℝ × E => (B z.1).symm z.2) (Icc 0 1 ×ˢ ({0}ᶜ : Set E))) :
    SphereIsotopy t := by
  let G := fun s => B (smoothTransition s)
  have hG : ∀ s, PosHom (G s) := fun s => hh _ ⟨smoothTransition.nonneg s,smoothTransition.le_one s⟩
  let A := fun s => ConeNormalize.equiv (G s) (hG s)
  refine ⟨LinearIsometryEquiv.refl ℝ E,A,fun s => radial_hom (G s) (hG s),
    fun s _ u hu => (radial_norm (G s) (hG s) u).trans hu,?_,?_⟩
  · intro u hu
    change radial (B (smoothTransition 0)) u = u ∧ radial (B (smoothTransition 1)) u = t u
    simp [radial,smoothTransition.zero,smoothTransition.one,h0,h1,hn,hu]
  · intro s _ u hu
    have hnz := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
    exact ⟨smooth_radial hG hnz (smooth_reparam hs s hnz),smooth_radial_inv hG hnz (smooth_reparam hi s hnz)⟩

end OMA.ConeClosedPath
end

section
/-! Smooth angular isotopies from nonsingular straight chords. -/

namespace OMA.ConeSpectralIsotopy
open Set ConeNormalize ConeChordSpectrum ConeAngularProduct ConeChordIFT
open scoped ContDiff unitInterval
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem spectral_isotopy (t : Equiv.Perm E) (hh : PosHom t) (hn : ∀ x, ‖t x‖ = ‖x‖)
    (ht : ∀ x ≠ 0, ContDiffAt ℝ ∞ t x) (hc : Continuous t) (ha : AvoidsRay t) : SphereIsotopy t := by
  classical
  have hd := fun x hx => (ht x hx).differentiableAt (by simp)
  have hD : ∀ s ∈ Icc (0:ℝ) 1, ∀ x ≠ 0, ∃ A : E ≃L[ℝ] E, HasFDerivAt (L t s) (A : E →L[ℝ] E) x :=
    (avoidsRay_iff_regular hh hd).mp ha
  have hne : ∀ s ∈ Icc (0:ℝ) 1, ∀ x ≠ 0, L t s x ≠ 0 := fun _ hs _ hx => chord_ne_zero hh hd ha hs hx
  have ho : ContDiffOn ℝ ∞ t ({0}ᶜ : Set E) := fun x hx => (ht x hx).contDiffWithinAt
  let U := {x : E // x ≠ 0}
  let S (s : I) (x : U) : U := ⟨L t s x, hne s s.property x x.property⟩
  have cont : Continuous (fun z : I × E => L t z.1 z.2) := by
    unfold L
    fun_prop
  have hp := ConeHomogeneousProper.isProperMap_punctured cont
    (fun (p : I) a x ha => chord_hom hh p a ha.le x) (fun (p : I) => hne p p.property)
  have hl := isLocalHomeomorph_puncturedProdMap ho hD hne
  have hinit : S 0 = id := by funext x; apply Subtype.ext; simp [S,L]
  have hz : t 0 = 0 := by simpa using hh 0 le_rfl 0
  have hbij (s : ℝ) (hs : s ∈ Icc 0 1) : Function.Bijective (L t s) :=
    ConeFiberSlices.bijective_of_punctured (by simp [L,hz]) (hne s hs)
      (ConeFiberSlices.bijective_slices_of_proper_localHomeomorph S 0 hp hl hinit ⟨s,hs⟩)
  let B (s : ℝ) : Equiv.Perm E := if h : s ∈ Icc 0 1 then Equiv.ofBijective (L t s) (hbij s h) else Equiv.refl E
  have hB (s : ℝ) (hs : s ∈ Icc 0 1) (x : E) : B s x = L t s x := by
    simp only [B,dif_pos hs,Equiv.ofBijective_apply]
  have h0 : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  apply ConeClosedPath.sphereIsotopy_of_closedPath t hn B
    (fun s hs r hr x => by rw [hB _ hs,hB _ hs]; exact chord_hom hh s r hr x)
    (fun x => by simp [hB _ h0,L]) (fun x => by simp [hB _ h1,L]) _ (contDiffOn_symm ho hD hne B hB)
  apply ContDiffOn.congr (f := fun z : ℝ × E => L t z.1 z.2) _ (fun z hz => hB _ hz.1 _)
  intro z hz
  exact (contDiffAt_snd.comp z (contDiffAt_F ho (p := z) hz.2)).contDiffWithinAt
end OMA.ConeSpectralIsotopy
end

open OMA.ConeAngularProduct OMA.ConeSpectralIsotopy
theorem OMA.solution : OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_known_cases_R3_H3_R3.H2 := by
  intro n E t ht
  apply sphere_isotopy_of_mem
  apply (Subgroup.closure_le (K := angularSubgroup E)).mpr _ ht
  rintro e (⟨a,rfl⟩ | ⟨hh,hn,hs,hc,ha⟩)
  · exact mem_of_linearIsometry a
  · exact mem_of_sphere_isotopy hh (spectral_isotopy e hh hn hs hc ha)
