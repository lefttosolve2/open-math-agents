import OMAStatements.S_mo_293892
import Mathlib

-- Reduction mo-293892.R1
-- Credit: @para1lel

namespace OMA.R_mo_293892_R1

open OMA.S_mo_293892 Set
open scoped RealInnerProductSpace

/-- Coordinates with complex horizontal component and real axial height. -/
private def coordinates (z : ℂ) (t : ℝ) : Space := WithLp.toLp 2 ![z.re, z.im, t]

private noncomputable def point (a : Space) (e : Space ≃ₗᵢ[ℝ] Space) (z : ℂ) (t : ℝ) : Space :=
  a + e.symm (coordinates z t)

/-- Reflections preserving the surface in the pencil around the third axis.
The unit complex number is the multiplier of complex conjugation. -/
private def meridional (S : Set Space) (a : Space) (e : Space ≃ₗᵢ[ℝ] Space) : Set UnitAddCircle :=
  {u | ∀ z t, point a e z t ∈ S ↔
    point a e ((AddCircle.toCircle u : ℂ) * starRingEnd ℂ z) t ∈ S}

private lemma continuous_orbit (a : Space) (e : Space ≃ₗᵢ[ℝ] Space) (z : ℂ) (t : ℝ) :
    Continuous (fun u : UnitAddCircle => point a e ((AddCircle.toCircle u : ℂ) * z) t) := by
  have hc : Continuous (fun u : UnitAddCircle => (AddCircle.toCircle u : ℂ) * z) := by
    let C := AddCircle.homeomorphCircle (T := 1) one_ne_zero
    have heq : (fun u : UnitAddCircle => (C u : ℂ) * z) =
        (fun u : UnitAddCircle => (AddCircle.toCircle u : ℂ) * z) := by
      funext u
      exact congrArg (fun w : Circle => (w : ℂ) * z) (AddCircle.homeomorphCircle_apply _ u)
    rw [← heq]
    exact (continuous_subtype_val.comp C.continuous).mul continuous_const
  let p (u : UnitAddCircle) : Fin 3 → ℝ :=
    ![((AddCircle.toCircle u : ℂ) * z).re, ((AddCircle.toCircle u : ℂ) * z).im, t]
  have hp : Continuous p := continuous_pi fun i => by
    fin_cases i
    · exact Complex.continuous_re.comp hc
    · exact Complex.continuous_im.comp hc
    · exact continuous_const
  have hLp : Continuous (@WithLp.toLp 2 (Fin 3 → ℝ)) := PiLp.continuous_toLp 2 (fun _ => ℝ)
  exact continuous_const.add (e.symm.continuous.comp (hLp.comp hp))

private def rotationGroup (S : Set Space) (a : Space) (e : Space ≃ₗᵢ[ℝ] Space) :
    AddSubgroup UnitAddCircle where
  carrier := {u | ∀ z t, point a e z t ∈ S ↔ point a e ((AddCircle.toCircle u : ℂ) * z) t ∈ S}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv z t
    rw [AddCircle.toCircle_add, Circle.coe_mul, mul_assoc]
    exact (hv z t).trans (hu _ t)
  neg_mem' := by
    intro u hu z t
    have h := (hu ((AddCircle.toCircle (-u) : ℂ) * z) t).symm
    simpa [AddCircle.toCircle_neg, Circle.coe_inv, ← mul_assoc, (Circle.coe_ne_zero _)] using h

private lemma sub_mem_rotationGroup {S : Set Space} {a : Space} {e : Space ≃ₗᵢ[ℝ] Space}
    {u v : UnitAddCircle} (hu : u ∈ meridional S a e) (hv : v ∈ meridional S a e) :
    u - v ∈ rotationGroup S a e := by
  intro z t
  have h := (hv z t).trans (hu ((AddCircle.toCircle v : ℂ) * starRingEnd ℂ z) t)
  simpa [sub_eq_add_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg, map_mul,
    ← Circle.coe_inv_eq_conj, mul_assoc] using h

private theorem orbit_mem_of_infinite_reflections {S : Set Space} (hS : IsClosed S)
    {a : Space} {e : Space ≃ₗᵢ[ℝ] Space} (h : (meridional S a e).Infinite)
    {z : ℂ} {t : ℝ} (hz : point a e z t ∈ S) (u : UnitAddCircle) :
    point a e ((AddCircle.toCircle u : ℂ) * z) t ∈ S := by
  obtain ⟨v, hv⟩ := h.nonempty
  have hinj : Function.Injective (fun w : UnitAddCircle => w - v) := sub_left_injective
  have hi : (rotationGroup S a e : Set UnitAddCircle).Infinite :=
    (h.image hinj.injOn).mono (by
      rintro _ ⟨w, hw, rfl⟩
      exact sub_mem_rotationGroup hw hv)
  have hd : Dense (rotationGroup S a e : Set UnitAddCircle) := by
    apply AddCircle.dense_addSubgroup_iff_ne_zmultiples.mpr
    intro w hw heq
    exact hi (heq.symm ▸ (addOrderOf_ne_zero_iff.mp hw).finite_zmultiples)
  let T := (fun w : UnitAddCircle => point a e ((AddCircle.toCircle w : ℂ) * z) t) ⁻¹' S
  have hc : IsClosed T := hS.preimage (continuous_orbit a e z t)
  have hsub : (rotationGroup S a e : Set UnitAddCircle) ⊆ T := fun _ hw => (hw z t).mp hz
  have hmem : u ∈ closure (rotationGroup S a e : Set UnitAddCircle) := hd u
  exact closure_minimal hsub hc hmem

private lemma point_recover (a : Space) (e : Space ≃ₗᵢ[ℝ] Space) (x : Space) :
    point a e ⟨e (x - a) 0, e (x - a) 1⟩ (e (x - a) 2) = x := by
  have h : coordinates ⟨e (x - a) 0, e (x - a) 1⟩ (e (x - a) 2) = e (x - a) := by
    ext i
    fin_cases i <;> rfl
  rw [point, h, e.symm_apply_apply, add_comm a, sub_add_cancel]

private lemma height_eq {a x y : Space} (e : Space ≃ₗᵢ[ℝ] Space)
    (h : ⟪x - a, e.symm (EuclideanSpace.single 2 (1 : ℝ))⟫ =
      ⟪y - a, e.symm (EuclideanSpace.single 2 (1 : ℝ))⟫) :
    e (x - a) 2 = e (y - a) 2 := by
  rw [← e.inner_map_map, ← e.inner_map_map (y - a)] at h
  simpa [EuclideanSpace.inner_single_right] using h

private lemma complex_norm_eq {x y : Space} (ht : x 2 = y 2) (hn : ‖x‖ = ‖y‖) :
    ‖(⟨x 0, x 1⟩ : ℂ)‖ = ‖(⟨y 0, y 1⟩ : ℂ)‖ := by
  have h := congrArg (· ^ (2 : ℕ)) hn
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three, ht] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  change x 0 * x 0 + x 1 * x 1 = y 0 * y 0 + y 1 * y 1
  nlinarith only [h]

private lemma circle_mul_of_norm_eq {z w : ℂ} (h : ‖z‖ = ‖w‖) :
    ∃ u : UnitAddCircle, (AddCircle.toCircle u : ℂ) * z = w := by
  by_cases hz : z = 0
  · have hw : w = 0 := norm_eq_zero.mp (by simpa [hz] using h.symm)
    exact ⟨0, by simp [hz, hw]⟩
  have hunit : w / z ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_div, ← h, div_self (norm_ne_zero_iff.mpr hz)]
  obtain ⟨u, hu⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective ⟨w / z, hunit⟩
  rw [AddCircle.homeomorphCircle_apply] at hu
  refine ⟨u, ?_⟩
  rw [hu]
  exact div_mul_cancel₀ w hz

/-- Infinitely many meridional reflections around one common line force full
rotation symmetry of a closed set. -/
theorem surfaceOfRevolution_of_infinite_meridional {S : Set Space} (hS : IsClosed S)
    {a : Space} {e : Space ≃ₗᵢ[ℝ] Space} (h : (meridional S a e).Infinite) :
    IsSurfaceOfRevolution S := by
  refine ⟨a, e.symm (EuclideanSpace.single 2 (1 : ℝ)), by simp, ?_⟩
  intro x y ht hn
  have forward {x y : Space} (ht : e (x - a) 2 = e (y - a) 2)
      (hn : ‖x - a‖ = ‖y - a‖) (hx : x ∈ S) : y ∈ S := by
    let z : ℂ := ⟨e (x - a) 0, e (x - a) 1⟩
    let w : ℂ := ⟨e (y - a) 0, e (y - a) 1⟩
    have hz : point a e z (e (x - a) 2) = x := point_recover a e x
    have hw : point a e w (e (y - a) 2) = y := point_recover a e y
    have hn' : ‖e (x - a)‖ = ‖e (y - a)‖ := by simpa only [e.norm_map] using hn
    obtain ⟨u, hu⟩ := circle_mul_of_norm_eq (complex_norm_eq ht hn')
    have hmem := orbit_mem_of_infinite_reflections hS h (hz ▸ hx) u
    rw [show (AddCircle.toCircle u : ℂ) * z = w from hu, ht, hw] at hmem
    exact hmem
  exact ⟨forward (height_eq e ht) hn, forward (height_eq e ht).symm hn.symm⟩

/-- A nonquadric with the given section property has a compatible plane of reflection. -/
def H1 : Prop := ∀ S : Set Space, IsClosed S → IsConnected S → SmoothSurface S →
  HasSectionSymmetry S → ¬ IsQuadric S → ∃ a e, (meridional S a e).Nonempty

/-- If a nonquadric has a compatible meridional reflection, some common-axis pencil
contains infinitely many such reflections. The pencil need not be the initial one. -/
def H2 : Prop := ∀ S : Set Space, IsClosed S → IsConnected S → SmoothSurface S →
  HasSectionSymmetry S → ¬ IsQuadric S → (∃ a e, (meridional S a e).Nonempty) →
    ∃ a e, (meridional S a e).Infinite

theorem main : H1 → H2 → type_of% @OMA.S_mo_293892.main := by
  intro h₁ h₂ S hclosed hconn hsmooth hsections
  by_cases hquad : IsQuadric S
  · exact Or.inl hquad
  obtain ⟨a, e, h⟩ := h₂ S hclosed hconn hsmooth hsections hquad
    (h₁ S hclosed hconn hsmooth hsections hquad)
  exact Or.inr (surfaceOfRevolution_of_infinite_meridional hclosed h)

end OMA.R_mo_293892_R1
