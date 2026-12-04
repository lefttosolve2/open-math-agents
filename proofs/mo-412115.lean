import OMAStatements.S_mo_412115
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_412115.main := by
  intro X _ μ R α A B w z p q G f D hR hA hB hα hpoint hw hW hG _ _
  have hR2 : 0 < R^2 := sq_pos_of_pos hR
  have hC : 0 ≤ A^2+B := by positivity
  have hαR : R^2 ≤ α := by
    have h := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (A^2+B)) hR2.le
    simpa using h.trans hα
  have hαpos := hR2.trans_le hαR
  have hCR : A^2+B ≤ α / R^2 := (le_div_iff₀ hR2).mpr
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hR2.le).trans hα)
  have h1R : 1 ≤ α / R^2 := (le_div_iff₀ hR2).mpr (by simpa)
  let W (x : X) := w x^2 * ‖f x‖^2
  let V (x : X) := G x^2
  let f₁ (x : X) := (z x * q x + p x^2) * ‖f x‖^2
  let f₂ (x : X) := (p x : ℂ) * star (f x) * D x
  have hW' : Integrable W μ := hW
  have hV' : Integrable V μ := hG
  have hb1 (x : X) : |f₁ x| ≤ (A^2+B)*W x := by
    by_cases hz : f x = 0
    · simp [f₁,W,hz]
    have hww := hw x hz
    obtain ⟨hz', hp', hq', _⟩ := hpoint x
    have hw0 : 0 ≤ w x := by linarith
    have hzq : |z x*q x| ≤ w x*B := by
      rw [abs_mul]
      exact mul_le_mul hz' hq' (abs_nonneg _) hw0
    have hpp : p x^2 ≤ A^2 := by
      rw [← sq_abs (p x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hp' _
    have hW1 : 1 ≤ w x^2 := by nlinarith
    have hW2 : w x ≤ w x^2 := by nlinarith
    have hterm : |z x * q x + p x^2| ≤ (A^2+B)*w x^2 := by
      calc
        _ ≤ |z x*q x| + |p x^2| := abs_add_le _ _
        _ ≤ w x * B + A^2 := by rw [abs_of_nonneg (sq_nonneg (p x))]; exact add_le_add hzq hpp
        _ ≤ _ := by
          nlinarith [mul_le_mul_of_nonneg_right hW2 hB,
            mul_le_mul_of_nonneg_left hW1 (sq_nonneg A)]
    dsimp [W,f₁]
    rw [abs_mul, abs_of_nonneg (sq_nonneg ‖f x‖), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hterm (sq_nonneg _)
  have hb2 (x : X) : ‖f₂ x‖ ≤ (R/2)*A^2*W x + (1/(2*R))*V x := by
    obtain ⟨_,hp',_,hD⟩ := hpoint x
    have hGpos := (norm_nonneg _).trans hD
    by_cases hz : f x = 0
    · simp only [f₂, W, hz, star_zero, mul_zero, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add]
      dsimp [V]
      positivity
    have hww := hw x hz
    have hnorm : ‖f x‖ ≤ w x * ‖f x‖ := by
      simpa using mul_le_mul_of_nonneg_right hww (norm_nonneg (f x))
    have hp0 : 0 ≤ w x*‖f x‖ := (norm_nonneg _).trans hnorm
    calc
      ‖f₂ x‖ = |p x| * ‖f x‖ * ‖D x‖ := by simp [f₂, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ A * (w x * ‖f x‖) * G x :=
        mul_le_mul (mul_le_mul hp' hnorm (norm_nonneg _) hA) hD (norm_nonneg _)
          (mul_nonneg hA hp0)
      _ ≤ _ := by
        apply (mul_le_mul_iff_right₀ (show 0 < 2*R by positivity)).mp
        dsimp [W,V]
        field_simp
        nlinarith [sq_nonneg (R*A*w x*‖f x‖ - G x)]
  let U := ∫ x, W x ∂μ
  let Z := ∫ x, V x ∂μ
  have hU : 0 ≤ U := integral_nonneg (fun x => by dsimp [W]; positivity)
  have hI1 : |∫ x, f₁ x ∂μ| ≤ (A^2+B)*U := by
    have h := norm_integral_le_of_norm_le (f := f₁) (hW'.const_mul (A^2+B))
      (Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hb1 x))
    rw [Real.norm_eq_abs, integral_const_mul] at h
    exact h
  have hI2 : ‖∫ x, f₂ x ∂μ‖ ≤ (R/2)*A^2*U + (1/(2*R))*Z := by
    have h := norm_integral_le_of_norm_le
      ((hW'.const_mul ((R/2)*A^2)).add (hV'.const_mul (1/(2*R))))
      (Filter.Eventually.of_forall hb2)
    change ‖∫ x, f₂ x ∂μ‖ ≤ ∫ x, ((R/2)*A^2*W x + (1/(2*R))*V x) ∂μ at h
    rw [integral_add (hW'.const_mul _) (hV'.const_mul _), integral_const_mul, integral_const_mul] at h
    exact h
  have hcoef : 2*α*(A^2+B) + 4*α*A^2 ≤ 8*α^3/R^4 := by
    have ha : A^2 ≤ A^2+B := by linarith
    let k := α/R^2
    have hk : 1 ≤ k := h1R
    calc
      _ ≤ 6*α*(A^2+B) := by
        nlinarith [mul_le_mul_of_nonneg_left ha hαpos.le]
      _ ≤ 6*α*k := mul_le_mul_of_nonneg_left hCR (by positivity)
      _ ≤ 8*α*k^2 := by
        have hs : 6*k ≤ 8*k^2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hs hαpos.le]
      _ = _ := by dsimp [k]; ring
  change |2*α*(∫ x, f₁ x ∂μ)| + ‖(8*α/R : ℝ) • (Complex.I * (∫ x, f₂ x ∂μ))‖ ≤
    (16*α^3/R^4*U + 8*α/R^2*Z) / 2
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*α), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 8*α/R), norm_mul, Complex.norm_I, one_mul]
  have hJ1 := mul_le_mul_of_nonneg_left hI1 (show 0 ≤ 2*α by positivity)
  have hJ2 := mul_le_mul_of_nonneg_left hI2 (show 0 ≤ 8*α/R by positivity)
  rw [show 8*α/R*((R/2)*A^2*U+(1/(2*R))*Z) = 4*α*A^2*U+4*α/R^2*Z by
    field_simp <;> ring] at hJ2
  calc
    _ ≤ (2*α*((A^2+B)*U)) + (4*α*A^2*U+4*α/R^2*Z) := add_le_add hJ1 hJ2
    _ = (2*α*(A^2+B)+4*α*A^2)*U+4*α/R^2*Z := by ring
    _ ≤ (8*α^3/R^4)*U+4*α/R^2*Z :=
      add_le_add_left (mul_le_mul_of_nonneg_right hcoef hU) _
    _ = _ := by ring
