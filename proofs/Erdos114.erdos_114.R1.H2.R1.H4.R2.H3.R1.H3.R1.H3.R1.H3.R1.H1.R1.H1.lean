import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @chaselario
open Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal

-- The sextic is monic again after the two rotations u·X and u^6·F.
-- On its fourth coefficient the combined multiplier is u^(-2).
private lemma choose_rotation (c : ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u^12 = 1 ∧
      ∃ φ ∈ Icc (0 : ℝ) (2 * Real.pi / 6),
        c = (‖c‖ : ℂ) * Complex.exp ((φ : ℂ) * I) * u^2 := by
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ico
    (show (0 : ℝ) < 2 * Real.pi / 6 by positivity) (arg c) 0
  rw [zsmul_eq_mul, zero_add] at hk
  let θ : ℝ := (k : ℝ) * (2 * Real.pi / 6)
  let u := Complex.exp (((θ / 2 : ℝ) : ℂ) * I)
  refine ⟨u, Complex.norm_exp_ofReal_mul_I _, ?_, arg c - θ, ⟨hk.1, hk.2.le⟩, ?_⟩
  · unfold u θ
    rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I k]
    congr 1
    push_cast
    ring
  · unfold u
    rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    convert (Complex.norm_mul_exp_arg_mul_I c).symm using 3
    push_cast
    ring

private lemma symmetric_segment (z : ℂ) (r : ℝ) :
    -z ∈ Complex.ofReal '' Icc (-r) r ↔ z ∈ Complex.ofReal '' Icc (-r) r := by
  have hn : ∀ w : ℂ, w ∈ Complex.ofReal '' Icc (-r) r →
      -w ∈ Complex.ofReal '' Icc (-r) r := by
    rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨-x, ⟨by linarith, by linarith⟩, Complex.ofReal_neg x⟩
  exact ⟨fun h => by simpa using hn _ h, hn z⟩

-- Every truncated inverse image, not just the limiting length, is preserved.
private lemma rotate_length (F : ℂ[X]) (u : ℂ) (hu : ‖u‖ = 1) (hu12 : u^12 = 1) (r : ℝ) :
    μH[1] ((C (u^6) * F.comp (C u * X)).eval ⁻¹' (Complex.ofReal '' Icc (-r) r)) =
      μH[1] (F.eval ⁻¹' (Complex.ofReal '' Icc (-r) r)) := by
  have hne : u ≠ 0 := by intro h; simp [h] at hu
  let e : ℂ ≃ᵢ ℂ :=
    { toFun := fun z => u * z
      invFun := fun z => u⁻¹ * z
      left_inv := fun z => inv_mul_cancel_left₀ hne z
      right_inv := fun z => mul_inv_cancel_left₀ hne z
      isometry_toFun := Isometry.of_dist_eq fun z w => by
        rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hu, one_mul] }
  have hsign : u^6 = 1 ∨ u^6 = -1 := sq_eq_one_iff.mp (by rw [← pow_mul]; exact hu12)
  have he : (C (u^6) * F.comp (C u * X)).eval ⁻¹' (Complex.ofReal '' Icc (-r) r) =
      e ⁻¹' (F.eval ⁻¹' (Complex.ofReal '' Icc (-r) r)) := by
    ext z
    change (C (u^6) * F.comp (C u * X)).eval z ∈ Complex.ofReal '' Icc (-r) r ↔
      F.eval (u*z) ∈ Complex.ofReal '' Icc (-r) r
    rw [eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X]
    rcases hsign with h | h
    · rw [h, one_mul]
    · rw [h, neg_one_mul, symmetric_segment]
  rw [he, IsometryEquiv.hausdorffMeasure_preimage]

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro F hm hd h5
  obtain ⟨u, hu, hu12, φ, hφ, hc⟩ := choose_rotation (F.coeff 4)
  have hne : u ≠ 0 := by intro h; simp [h] at hu
  let Q := C (u^6) * F.comp (C u * X)
  have hdeg : Q.natDegree = 6 := by
    unfold Q
    rw [natDegree_C_mul (pow_ne_zero _ hne), natDegree_comp, hd, natDegree_C_mul_X _ hne]
  have hcoeff (j : ℕ) : Q.coeff j = u^6 * (F.coeff j * u^j) := by
    rw [show Q = C (u^6) * F.comp (C u * X) from rfl, coeff_C_mul, comp_C_mul_X_coeff]
  have hnorm (j : ℕ) : ‖Q.coeff j‖ = ‖F.coeff j‖ := by
    simp only [hcoeff, norm_mul, norm_pow, hu, one_pow, mul_one, one_mul]
  refine ⟨Q, ?_, hdeg, ?_, ?_, fun j _ => hnorm j, φ, hφ, ?_⟩
  · change Q.coeff Q.natDegree = 1
    rw [hdeg, hcoeff, show F.coeff 6 = 1 from hd ▸ hm.coeff_natDegree,
      one_mul, ← pow_add]
    exact hu12
  · rw [hcoeff, h5, zero_mul, mul_zero]
  · unfold Q
    simp only [rotate_length F u hu hu12]
  · rw [hnorm, hcoeff]
    calc
      _ = F.coeff 4 * (u^6 * u^4) := by ring
      _ = (‖F.coeff 4‖ : ℂ) * Complex.exp ((φ : ℂ) * I) * u^2 * (u^6 * u^4) :=
        congrArg (fun w => w * (u^6 * u^4)) hc
      _ = _ := by rw [mul_assoc _ (u^2), ← pow_add, ← pow_add, show 2+(6+4) = (12 : ℕ) by rfl,
          hu12, mul_one]
