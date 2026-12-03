import OMAStatements.S_mo_412115
namespace D7Carleman412115

lemma abs_remainder (c A B w z p q F : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : 0 ≤ w) (hF : 0 ≤ F) (hFW : F ≤ w*F)
    (hc : A^2+B ≤ c) (hz : |z| ≤ w) (hp : |p| ≤ A) (hq : |q| ≤ B) :
    |(z*q+p^2)*F^2| ≤ c*(w^2*F^2) := by
  have hp2 : p^2 ≤ A^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg p) hA).mpr hp
  have hpre : |z*q+p^2| ≤ w*B+A^2 := by
    calc
      |z*q+p^2| ≤ |z*q| + |p^2| := abs_add_le _ _
      _ = |z| * |q| + p^2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg p)]
      _ ≤ w*B+A^2 := add_le_add (mul_le_mul hz hq (abs_nonneg q) hw) hp2
  have hwF : 0 ≤ w*F := mul_nonneg hw hF
  have hF2 : F^2 ≤ (w*F)^2 := (sq_le_sq₀ hF hwF).mpr hFW
  have hwF2 : w*F^2 ≤ (w*F)^2 := by
    nlinarith only [mul_nonneg hwF (sub_nonneg.mpr hFW)]
  rw [abs_mul, abs_of_nonneg (sq_nonneg F)]
  calc
    |z*q+p^2| * F^2 ≤ (w*B+A^2)*F^2 := mul_le_mul_of_nonneg_right hpre (sq_nonneg F)
    _ = B*(w*F^2)+A^2*F^2 := by ring
    _ ≤ B*(w*F)^2+A^2*(w*F)^2 := add_le_add
      (mul_le_mul_of_nonneg_left hwF2 hB) (mul_le_mul_of_nonneg_left hF2 (sq_nonneg A))
    _ = (A^2+B)*(w*F)^2 := by ring
    _ ≤ c*(w*F)^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = c*(w^2*F^2) := by ring

lemma point (R c A B w z p q F G H : ℝ) (hR : 0 < R) (hc1 : 1 ≤ c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hw : 0 ≤ w) (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hFW : F ≤ w*F) (hc : A^2+B ≤ c) (hz : |z| ≤ w) (hp : |p| ≤ A)
    (hq : |q| ≤ B) (hHG : H ≤ G) :
    2*c*R^2 * |(z*q+p^2)*F^2| + 8*c*R*(|p| * F*H) ≤
      8*c^3*R^2*(w^2*F^2)+4*c*G^2 := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have hG : 0 ≤ G := hH.trans hHG
  have hAc : A ≤ c := by nlinarith [sq_nonneg (A-1)]
  have hcross_input : |p| * F*H ≤ c*(w*F)*G := by
    calc
      |p| * F*H ≤ (A*F)*G :=
        mul_le_mul (mul_le_mul_of_nonneg_right hp hF) hHG hH (mul_nonneg hA hF)
      _ ≤ c*(w*F)*G := mul_le_mul_of_nonneg_right (mul_le_mul hAc hFW hF hc0) hG
  have hy : 8*c*R*(c*(w*F)*G) ≤ 4*c^3*R^2*(w^2*F^2)+4*c*G^2 := by
    nlinarith only [mul_nonneg (by positivity : 0 ≤ 4*c) (sq_nonneg (c*R*(w*F)-G))]
  have hcross : 8*c*R*(|p| * F*H) ≤ 4*c^3*R^2*(w^2*F^2)+4*c*G^2 :=
    (mul_le_mul_of_nonneg_left hcross_input (by positivity)).trans hy
  have hc2 : 2*c^2 ≤ 4*c^3 := by
    nlinarith only [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hc1), pow_nonneg hc0 3]
  have hprod := mul_le_mul_of_nonneg_right hc2
    (mul_nonneg (sq_nonneg R) (mul_nonneg (sq_nonneg w) (sq_nonneg F)))
  have hfirst : 2*c*R^2 * |(z*q+p^2)*F^2| ≤ 4*c^3*R^2*(w^2*F^2) := by
    calc
      _ ≤ 2*c*R^2*(c*(w^2*F^2)) := mul_le_mul_of_nonneg_left
        (abs_remainder c A B w z p q F hA hB hw hF hFW hc hz hp hq) (by positivity)
      _ ≤ _ := by nlinarith only [hprod]
  nlinarith only [hfirst, hcross]

end D7Carleman412115

namespace D7Carleman412115
open MeasureTheory Filter

lemma normalized {X : Type} [MeasurableSpace X] (μ : Measure X)
    (R c A B : ℝ) (w z p q G : X → ℝ) (f D : X → ℂ)
    (hR : 0 < R) (hc1 : 1 ≤ c) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : A^2+B ≤ c)
    (hb : ∀ x, |z x| ≤ w x ∧ |p x| ≤ A ∧ |q x| ≤ B ∧ ‖D x‖ ≤ G x)
    (hs : ∀ x, f x ≠ 0 → 1 ≤ w x)
    (hE : Integrable (fun x => w x^2*‖f x‖^2) μ)
    (hH : Integrable (fun x => G x^2) μ)
    (hK : Integrable (fun x => (z x*q x+p x^2)*‖f x‖^2) μ)
    (hL : Integrable (fun x => (p x : ℂ)*star (f x)*D x) μ) :
    |2*c*R^2*(∫ x, (z x*q x+p x^2)*‖f x‖^2 ∂μ)| +
      ‖(8*c*R : ℝ) • (Complex.I*(∫ x, (p x : ℂ)*star (f x)*D x ∂μ))‖ ≤
      8*c^3*R^2*(∫ x, w x^2*‖f x‖^2 ∂μ)+4*c*(∫ x, G x^2 ∂μ) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc1
  have hcR2 : 0 ≤ 2*c*R^2 := by positivity
  have hcR : 0 ≤ 8*c*R := by positivity
  let K : X → ℝ := fun x => (z x*q x+p x^2)*‖f x‖^2
  let L : X → ℂ := fun x => (p x : ℂ)*star (f x)*D x
  let E : X → ℝ := fun x => w x^2*‖f x‖^2
  let H : X → ℝ := fun x => G x^2
  change |(2*c*R^2)*(∫ x, K x ∂μ)| +
    ‖(8*c*R : ℝ) • (Complex.I*(∫ x, L x ∂μ))‖ ≤
      8*c^3*R^2*(∫ x, E x ∂μ)+4*c*(∫ x, H x ∂μ)
  rw [abs_mul, abs_of_nonneg hcR2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcR,
    norm_mul, Complex.norm_I, one_mul]
  calc
    _ ≤ (2*c*R^2)*(∫ x, |K x| ∂μ)+(8*c*R)*(∫ x, ‖L x‖ ∂μ) :=
      add_le_add (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs (f := K) (μ := μ)) hcR2)
        (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm L) hcR)
    _ = ∫ x, (2*c*R^2) * |K x| + (8*c*R)*‖L x‖ ∂μ := by
      rw [integral_add (hK.abs.const_mul _) (hL.norm.const_mul _),
        integral_const_mul, integral_const_mul]
    _ ≤ ∫ x, (8*c^3*R^2)*E x+(4*c)*H x ∂μ := by
      apply integral_mono ((hK.abs.const_mul _).add (hL.norm.const_mul _))
        ((hE.const_mul _).add (hH.const_mul _))
      intro x
      obtain ⟨hz, hp, hq, hD⟩ := hb x
      have hFW : ‖f x‖ ≤ w x*‖f x‖ := by
        by_cases hf : f x = 0
        · simp [hf]
        · simpa only [one_mul] using mul_le_mul_of_nonneg_right (hs x hf) (norm_nonneg (f x))
      have h := point R c A B (w x) (z x) (p x) (q x) ‖f x‖ (G x) ‖D x‖
        hR hc1 hA hB ((abs_nonneg (z x)).trans hz) (norm_nonneg _) (norm_nonneg _)
        hFW hc hz hp hq hD
      simpa only [K, L, E, H, Pi.add_apply, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs] using h
    _ = _ := by
      rw [integral_add (hE.const_mul _) (hH.const_mul _), integral_const_mul, integral_const_mul]

end D7Carleman412115

namespace D7Carleman412115
open MeasureTheory
lemma whole : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X)
    (R α A B : ℝ) (w z p q G : X → ℝ) (f D : X → ℂ),
    0 < R → 0 ≤ A → 0 ≤ B → max 1 (A ^ 2 + B) * R ^ 2 ≤ α →
    (∀ x, |z x| ≤ w x ∧ |p x| ≤ A ∧ |q x| ≤ B ∧ ‖D x‖ ≤ G x) →
    (∀ x, f x ≠ 0 → 1 ≤ w x) →
    Integrable (fun x => w x ^ 2 * ‖f x‖ ^ 2) μ →
    Integrable (fun x => G x ^ 2) μ →
    Integrable (fun x => (z x * q x + p x ^ 2) * ‖f x‖ ^ 2) μ →
    Integrable (fun x => (p x : ℂ) * star (f x) * D x) μ →
    |2 * α * (∫ x, (z x * q x + p x ^ 2) * ‖f x‖ ^ 2 ∂μ)| +
      ‖(8 * α / R : ℝ) • (Complex.I * (∫ x, (p x : ℂ) * star (f x) * D x ∂μ))‖ ≤
    (16 * α ^ 3 / R ^ 4 * (∫ x, w x ^ 2 * ‖f x‖ ^ 2 ∂μ) +
      8 * α / R ^ 2 * (∫ x, G x ^ 2 ∂μ)) / 2  := by
  intro X _ μ R α A B w z p q G f D hR hA hB hα hb hs hE hH hK hL
  let c : ℝ := α/R^2
  have hR2 : 0 < R^2 := sq_pos_of_pos hR
  have hc1 : 1 ≤ c := by
    change 1 ≤ α/R^2
    apply (le_div_iff₀ hR2).mpr
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (A^2+B)) hR2.le).trans hα
  have hc : A^2+B ≤ c := by
    change A^2+B ≤ α/R^2
    exact (le_div_iff₀ hR2).mpr
      ((mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (A^2+B)) hR2.le).trans hα)
  have h := normalized μ R c A B w z p q G f D hR hc1 hA hB hc hb hs hE hH hK hL
  have hαeq : α = c*R^2 := by
    dsimp [c]
    field_simp [hR.ne'] <;> ring
  rw [hαeq]
  have hcR : 8*(c*R^2)/R = 8*c*R := by field_simp [hR.ne'] <;> ring
  have hcE : 16*(c*R^2)^3/R^4 = 16*c^3*R^2 := by field_simp [hR.ne'] <;> ring
  have hcH : 8*(c*R^2)/R^2 = 8*c := by field_simp [hR.ne'] <;> ring
  rw [hcR, hcE, hcH]
  have hrhs :
      (16*c^3*R^2*(∫ x, w x^2*‖f x‖^2 ∂μ)+8*c*(∫ x, G x^2 ∂μ))/2 =
      8*c^3*R^2*(∫ x, w x^2*‖f x‖^2 ∂μ)+4*c*(∫ x, G x^2 ∂μ) := by ring
  rw [hrhs]
  simpa only [mul_assoc] using h

end D7Carleman412115

theorem OMA.solution : type_of% @OMA.S_mo_412115.main := D7Carleman412115.whole
