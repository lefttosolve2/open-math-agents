import OMAStatements.S_mo_233454
import Mathlib

namespace OMA.MO233454

open Polynomial in
/-- A real coordinate `re + c * im` which is injective on a finite set. -/
lemma exists_injOn (S : Finset ℂ) :
    ∃ c : ℝ, Set.InjOn (fun z : ℂ => z.re + c * z.im) (S : Set ℂ) := by
  classical
  let bad : Finset ℝ :=
    (S ×ˢ S).image (fun p : ℂ × ℂ => -(p.1.re - p.2.re) / (p.1.im - p.2.im))
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset bad
  refine ⟨c, ?_⟩
  intro z hz w hw hzw
  simp only at hzw
  by_contra hne
  by_cases him : z.im = w.im
  · apply hne
    apply Complex.ext
    · rw [him] at hzw
      linarith
    · exact him
  · apply hc
    refine Finset.mem_image.mpr ⟨(z, w), Finset.mem_product.mpr ⟨hz, hw⟩, ?_⟩
    have h0 : z.im - w.im ≠ 0 := sub_ne_zero.mpr him
    simp only
    field_simp
    linarith

/-- The homeomorphism. -/
noncomputable def shear (c M : ℝ) (hM : M ≠ 0) (ψ : Polynomial ℝ) : ℂ ≃ₜ ℂ where
  toFun z := ⟨(z.re + c * z.im) / M, z.im - ψ.eval (z.re + c * z.im)⟩
  invFun w := ⟨M * w.re - c * (w.im + ψ.eval (M * w.re)), w.im + ψ.eval (M * w.re)⟩
  left_inv z := by
    apply Complex.ext
    · simp only
      have : M * ((z.re + c * z.im) / M) = z.re + c * z.im := by field_simp
      rw [this]
      ring
    · simp only
      have : M * ((z.re + c * z.im) / M) = z.re + c * z.im := by field_simp
      rw [this]
      ring
  right_inv w := by
    have e : M * w.re - c * (w.im + ψ.eval (M * w.re)) + c * (w.im + ψ.eval (M * w.re))
        = M * w.re := by ring
    apply Complex.ext
    · simp only
      rw [e]
      field_simp
    · simp only
      rw [e]
      ring
  continuous_toFun := by
    have h1 : Continuous fun z : ℂ => z.re + c * z.im :=
      Complex.continuous_re.add (continuous_const.mul Complex.continuous_im)
    have h2 : Continuous fun z : ℂ => ψ.eval (z.re + c * z.im) := ψ.continuous.comp h1
    have : Continuous fun z : ℂ =>
        (((z.re + c * z.im) / M : ℝ) : ℂ)
          + ((z.im - ψ.eval (z.re + c * z.im) : ℝ) : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.comp (h1.div_const M)).add
        ((Complex.continuous_ofReal.comp (Complex.continuous_im.sub h2)).mul continuous_const)
    convert this using 2 with z
    apply Complex.ext <;> simp
  continuous_invFun := by
    have h1 : Continuous fun w : ℂ => M * w.re := continuous_const.mul Complex.continuous_re
    have h2 : Continuous fun w : ℂ => w.im + ψ.eval (M * w.re) :=
      Complex.continuous_im.add (ψ.continuous.comp h1)
    have : Continuous fun w : ℂ =>
        ((M * w.re - c * (w.im + ψ.eval (M * w.re)) : ℝ) : ℂ)
          + ((w.im + ψ.eval (M * w.re) : ℝ) : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.comp (h1.sub (continuous_const.mul h2))).add
        ((Complex.continuous_ofReal.comp h2).mul continuous_const)
    convert this using 2 with w
    apply Complex.ext <;> simp

lemma shear_apply (c M : ℝ) (hM : M ≠ 0) (ψ : Polynomial ℝ) (z : ℂ) :
    shear c M hM ψ z = ⟨(z.re + c * z.im) / M, z.im - ψ.eval (z.re + c * z.im)⟩ := rfl

lemma eval_eval₂ (f : Fin 2 → ℝ) (L : MvPolynomial (Fin 2) ℝ) (ψ : Polynomial ℝ) :
    MvPolynomial.eval f (Polynomial.eval₂ MvPolynomial.C L ψ)
      = ψ.eval (MvPolynomial.eval f L) := by
  rw [Polynomial.hom_eval₂]
  have : (MvPolynomial.eval f).comp MvPolynomial.C = RingHom.id ℝ := by
    ext x; simp
  rw [this, Polynomial.eval₂_id]

end OMA.MO233454

open OMA.MO233454 in
theorem OMA.solution : type_of% @OMA.S_mo_233454.main := by
  classical
  intro R G hRG
  obtain ⟨c, hc⟩ := exists_injOn (R ∪ G)
  let l : ℂ → ℝ := fun z => z.re + c * z.im
  let ψ : Polynomial ℝ :=
    Lagrange.interpolate (R ∪ G) l (fun z => if z ∈ R then z.im - 2 else z.im)
  have hψ : ∀ z ∈ R ∪ G, ψ.eval (l z) = if z ∈ R then z.im - 2 else z.im := fun z hz =>
    Lagrange.eval_interpolate_at_node _ hc hz
  let M : ℝ := 1 + ∑ g ∈ G, |l g|
  have hMpos : 0 < M := by
    have : 0 ≤ ∑ g ∈ G, |l g| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [M]; linarith
  have hM : M ≠ 0 := hMpos.ne'
  let L : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1
  refine ⟨(MvPolynomial.C (1 / M) * L) ^ 2
      + (MvPolynomial.X 1 - Polynomial.eval₂ MvPolynomial.C L ψ) ^ 2 - 1,
    shear c M hM ψ, ?_, ?_, ?_⟩
  · intro z
    have hL : MvPolynomial.eval ![z.re, z.im] L = z.re + c * z.im := by simp [L]
    have hn : ‖shear c M hM ψ z‖ ^ 2
        = ((z.re + c * z.im) / M) ^ 2 + (z.im - ψ.eval (z.re + c * z.im)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, shear_apply]
      ring
    have hP : MvPolynomial.eval ![z.re, z.im] ((MvPolynomial.C (1 / M) * L) ^ 2
        + (MvPolynomial.X 1 - Polynomial.eval₂ MvPolynomial.C L ψ) ^ 2 - 1)
        = ‖shear c M hM ψ z‖ ^ 2 - 1 := by
      rw [hn]
      simp only [map_sub, map_add, map_pow, map_mul, map_one, eval_eval₂, hL,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      simp
      ring
    rw [hP]
    constructor
    · intro h
      have h1 : ‖shear c M hM ψ z‖ ^ 2 = 1 := by linarith
      have := norm_nonneg (shear c M hM ψ z)
      nlinarith
    · intro h
      rw [h]; norm_num
  · intro z hz
    have hzR : z ∉ R := fun h => (Finset.disjoint_left.mp hRG h) hz
    have h1 : ψ.eval (z.re + c * z.im) = z.im := by
      have := hψ z (Finset.mem_union_right _ hz)
      rwa [if_neg hzR] at this
    have hle : |l z| ≤ M := by
      have : |l z| ≤ ∑ g ∈ G, |l g| :=
        Finset.single_le_sum (f := fun g => |l g|) (fun _ _ => abs_nonneg _) hz
      simp only [M]; linarith
    have hn : ‖shear c M hM ψ z‖ ^ 2 = (l z / M) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, shear_apply, h1]
      simp only [l]
      ring
    have h2 : |l z / M| ≤ 1 := by
      rw [abs_div, abs_of_pos hMpos]
      exact (div_le_one hMpos).mpr hle
    have h3 : (l z / M) ^ 2 ≤ 1 := by
      have := abs_le.mp h2
      nlinarith
    have := norm_nonneg (shear c M hM ψ z)
    nlinarith
  · intro z hz
    have h1 : ψ.eval (z.re + c * z.im) = z.im - 2 := by
      have := hψ z (Finset.mem_union_left _ hz)
      rwa [if_pos hz] at this
    have him : (shear c M hM ψ z).im = 2 := by
      rw [shear_apply, h1]
      simp
    have := Complex.abs_im_le_norm (shear c M hM ψ z)
    rw [him] at this
    have h2 : |(2 : ℝ)| = 2 := by norm_num
    linarith
