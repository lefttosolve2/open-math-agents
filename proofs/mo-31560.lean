import OMAStatements.S_mo_31560
import Mathlib

/-!
Remove from ℂ² the lines z = a w for every unit-modulus slope a. The complement
has two open pieces. Each has coordinates (dominant coordinate, smaller / dominant)
in the punctured line times the unit disk. Hence each retracts onto a circle and
the first complex de Rham cohomology of their disjoint union has dimension two.

Use dz/z on the piece with dominant z and the zero form on the other piece.
These give a closed form since the pieces are open. On the coordinate circles its
periods are (2πi, 0). Every defining logarithmic form has periods (2πi, 2πi).
The period obstruction below uses derivatives along paths directly and therefore
also applies to any smooth primitive for the difference. The cohomology dimension
uses the usual de Rham homotopy invariance and circle computation.
-/

namespace EqualModulus
open Complex
abbrev Point := ℂ × ℂ
def removed (p : Point) := ∃ a : ℂ, ‖a‖ = 1 ∧ p.1 = a*p.2

theorem removed_iff (p : Point) : removed p ↔ ‖p.1‖ = ‖p.2‖ := by
  constructor
  · rintro ⟨a,ha,h⟩
    rw [h,norm_mul,ha,one_mul]
  · intro h
    by_cases hw : p.2 = 0
    · have hz : p.1 = 0 := norm_eq_zero.mp (by simpa [hw] using h)
      exact ⟨1,norm_one,by simp [hz,hw]⟩
    · exact ⟨p.1/p.2,by rw [norm_div,h,div_self (norm_ne_zero_iff.mpr hw)],
        (div_mul_cancel₀ _ hw).symm⟩

abbrev Outer := {p : Point // ‖p.2‖ < ‖p.1‖}
abbrev Inner := {p : Point // ‖p.1‖ < ‖p.2‖}
abbrev Punctured := {z : ℂ // z ≠ 0}
abbrev Disk := {z : ℂ // ‖z‖ < 1}

private theorem dominant_ne (p : Outer) : p.val.1 ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt p.property)

noncomputable def outerChart : Outer ≃ₜ Punctured × Disk where
  toFun p := (⟨p.val.1,dominant_ne p⟩,⟨p.val.2/p.val.1,by
    rw [norm_div,div_lt_one (norm_pos_iff.mpr (dominant_ne p))]
    exact p.property⟩)
  invFun q := ⟨(q.1.val,q.2.val*q.1.val),by
    rw [norm_mul]
    simpa using mul_lt_mul_of_pos_right q.2.property (norm_pos_iff.mpr q.1.property)⟩
  left_inv p := by ext <;> simp [div_mul_cancel₀ _ (dominant_ne p)]
  right_inv q := by ext <;> simp [q.1.property]
  continuous_toFun := by fun_prop (disch := exact fun p => dominant_ne p)
  continuous_invFun := by fun_prop

noncomputable def innerChart : Inner ≃ₜ Punctured × Disk :=
  (show Inner ≃ₜ Outer from
    { toFun := fun p => ⟨p.val.swap,p.property⟩
      invFun := fun p => ⟨p.val.swap,p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }).trans outerChart

theorem open_pieces :
    IsOpen {p : Point | ‖p.2‖ < ‖p.1‖} ∧ IsOpen {p : Point | ‖p.1‖ < ‖p.2‖} :=
  ⟨isOpen_lt (by fun_prop) (by fun_prop),isOpen_lt (by fun_prop) (by fun_prop)⟩

noncomputable def logForm (a : ℂ) (p v : Point) : ℂ :=
  (v.1-a*v.2)/(p.1-a*p.2)

noncomputable def supported (p v : Point) : ℂ :=
  if ‖p.2‖ < ‖p.1‖ then v.1/p.1 else 0

/-- On the complement the supported form has a primitive in a neighborhood of every point. -/
theorem locally_exact (p : Point) (hx : ¬removed p) :
    ∃ U : Set Point, IsOpen U ∧ p ∈ U ∧ ∃ F : Point → ℂ,
      ∀ (γ : ℝ → Point) (t : ℝ) (v : Point), γ t ∈ U → HasDerivAt γ v t →
        HasDerivAt (F ∘ γ) (supported (γ t) v) t := by
  by_cases h : ‖p.2‖ < ‖p.1‖
  · have hn : p.1 ≠ 0 := dominant_ne ⟨p,h⟩
    let U := {q : Point | ‖q.2‖ < ‖q.1‖} ∩ (fun q : Point => q.1/p.1) ⁻¹' slitPlane
    refine ⟨U,open_pieces.1.inter (isOpen_slitPlane.preimage (by fun_prop)),?_,
      fun q => log (q.1/p.1),?_⟩
    · exact ⟨h, by simp [hn,one_mem_slitPlane]⟩
    · intro γ t v hU hγ
      have hd : HasDerivAt (fun s => (γ s).1) v.1 t := by
        change HasDerivAt (Prod.fst ∘ γ) ((ContinuousLinearMap.fst ℝ ℂ ℂ) v) t
        exact (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hγ
      have hd' := (hd.div_const p.1).clog_real hU.2
      have hlt : ‖(γ t).2‖ < ‖(γ t).1‖ := hU.1
      simpa only [supported,if_pos hlt,div_div_div_cancel_right₀ hn, Function.comp_apply,Function.comp_def] using! hd'
  · have hlt : ‖p.1‖ < ‖p.2‖ := lt_of_le_of_ne (le_of_not_gt h) (mt (removed_iff p).mpr hx)
    refine ⟨_,open_pieces.2,hlt,fun _ => 0,?_⟩
    intro γ t v hy _
    change ‖(γ t).1‖ < ‖(γ t).2‖ at hy
    simpa [supported,not_lt.mpr (le_of_lt hy),Function.comp_def] using! hasDerivAt_const t (0:ℂ)

private theorem periodic_slope {f : ℝ → ℂ} {b : ℂ}
    (hf : ∀ t, HasDerivAt f b t) (hp : f (2*Real.pi) = f 0) : b = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 2*Real.pi) (fun t _ => hf t) (intervalIntegrable_const)
  rw [hp,sub_self,intervalIntegral.integral_const] at h
  simpa [Complex.real_smul,Real.pi_ne_zero] using h

/-- No finite linear combination of the logarithmic forms differs from the supported
form by an exact differential. A primitive would obey this chain rule on each path. -/
theorem no_primitive (A : Finset ℂ) (hu : ∀ a ∈ A, ‖a‖ = 1) (c : ℂ → ℂ) :
    ¬ ∃ F : Point → ℂ, ∀ (γ : ℝ → Point) (t : ℝ) (v : Point),
        ¬removed (γ t) → HasDerivAt γ v t →
        HasDerivAt (F ∘ γ) (supported (γ t) v - ∑ a ∈ A, c a * logForm a (γ t) v) t := by
  rintro ⟨F,hF⟩
  let s := circleMap 0 1
  have hs (t : ℝ) : ‖s t‖ = 1 := by simp [s,norm_circleMap_zero]
  have hn (t : ℝ) : s t ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; norm_num)
  have hp : s (2*Real.pi) = s 0 := by simpa [s] using periodic_circleMap 0 1 0
  have hd (t : ℝ) : HasDerivAt s (s t * I) t := hasDerivAt_circleMap _ _ _
  let L (t : ℝ) : Point := (s t,0)
  let R (t : ℝ) : Point := (0,s t)
  have hL (t : ℝ) := hF L t (s t*I,0) (by simp [L,removed_iff,hs])
    ((hd t).prodMk (hasDerivAt_const t (0:ℂ)))
  have hR (t : ℝ) := hF R t (0,s t*I) (by simp [R,removed_iff,hs])
    ((hasDerivAt_const t (0:ℂ)).prodMk (hd t))
  have leftVal (a : ℂ) (t : ℝ) : logForm a (L t) (s t*I,0) = I := by
    simp [L,logForm,hn]
  have rightVal (a : ℂ) (ha : a ∈ A) (t : ℝ) : logForm a (R t) (0,s t*I) = I := by
    have hna : a ≠ 0 := norm_ne_zero_iff.mp (by rw [hu a ha]; norm_num)
    simp only [R,logForm,zero_sub,neg_div_neg_eq]
    field_simp [hna,hn]
  have h₁ : I - ∑ a ∈ A, c a*I = 0 := periodic_slope (f := F ∘ L)
    (fun t => by simpa [supported,L,hs,hn,leftVal] using hL t)
    (by simp [L,hp])
  have h₂ : 0 - ∑ a ∈ A, c a*I = 0 := periodic_slope (f := F ∘ R)
    (fun t => by
      have hsum : (∑ a ∈ A, c a * logForm a (R t) (0,s t*I)) = ∑ a ∈ A, c a*I :=
        Finset.sum_congr rfl (fun a ha => by rw [rightVal a ha])
      simpa [hsum,supported,R,hs] using hR t)
    (by simp [R,hp])
  exact I_ne_zero (by linear_combination h₁-h₂)

end EqualModulus

theorem OMA.solution : type_of% @OMA.S_mo_31560.main := by
  intro K _ A hA hall
  have he : {z : K | ∃ a ∈ A, a*z = 0} = {0} := by
    ext z
    constructor
    · rintro ⟨a,ha,h⟩
      exact (mul_eq_zero.mp h).resolve_left (hall a ha)
    · intro h
      obtain ⟨a,ha⟩ := hA
      exact ⟨a,ha,by simp [show z=0 from h]⟩
  exact ⟨he,by rw [he]; ext; rfl⟩
