import OMAReductions.R_mo_248187_R1
import Mathlib

open MeasureTheory Filter
open OMA.S_mo_248187

lemma f_deriv (x : ℝ) : HasDerivAt (fun x : ℝ => x / Real.sqrt (1 + x ^ 2)) ((1 + x ^ 2) ^ (-(3 : ℝ) / 2)) x := by
  have hp : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).const_add 1)
  have h2 := h1.sqrt hp.ne'
  have h3 := (hasDerivAt_id x).div h2 (Real.sqrt_pos.mpr hp).ne'
  have hs : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hp.le
  have hs0 : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hp
  have h33 : Real.sqrt (1 + x ^ 2) ^ 3 = (1 + x ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 + x ^ 2) ^ (1 / 2 : ℝ)) 3,
      ← Real.rpow_mul hp.le]
    norm_num
  have : (1 + x ^ 2) ^ (-(3 : ℝ) / 2) = 1 / Real.sqrt (1 + x ^ 2) ^ 3 := by
    rw [h33, neg_div, Real.rpow_neg hp.le, one_div]
  rw [this]
  refine h3.congr_deriv ?_
  simp only [id]
  field_simp
  nlinarith [hs]

theorem OMA.solution : OMA.R_mo_248187_R1.H2 := by
  intro a
  have hp : ∀ x : ℝ, (0 : ℝ) < 1 + x ^ 2 := fun x => by positivity
  have hmono : StrictMono (fun x : ℝ => x / Real.sqrt (1 + x ^ 2)) := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(f_deriv x).deriv]
    exact Real.rpow_pos_of_pos (hp x) _
  have himg : (fun x : ℝ => x / Real.sqrt (1 + x ^ 2)) '' Set.univ = Set.Ioo (-1) 1 := by
    ext y
    simp only [Set.image_univ, Set.mem_range, Set.mem_Ioo]
    constructor
    · rintro ⟨x, rfl⟩
      have hs := Real.sqrt_pos.mpr (hp x)
      have hsq : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt (hp x).le
      have h1 : |x| < Real.sqrt (1 + x ^ 2) := by
        apply abs_lt_of_sq_lt_sq _ hs.le
        nlinarith [sq_abs x]
      rw [abs_lt] at h1
      constructor
      · rw [lt_div_iff₀ hs]; linarith
      · rw [div_lt_iff₀ hs]; linarith
    · rintro ⟨h1, h2⟩
      have hy : 0 < 1 - y ^ 2 := by nlinarith
      have hs : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hy
      have hsq : Real.sqrt (1 - y ^ 2) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hy.le
      refine ⟨y / Real.sqrt (1 - y ^ 2), ?_⟩
      have e : 1 + (y / Real.sqrt (1 - y ^ 2)) ^ 2 = (1 / Real.sqrt (1 - y ^ 2)) ^ 2 := by
        field_simp
        nlinarith [hsq]
      rw [e, Real.sqrt_sq (by positivity)]
      field_simp
  have key := integral_image_eq_integral_abs_deriv_smul (s := Set.univ) MeasurableSet.univ
    (f := fun x : ℝ => x / Real.sqrt (1 + x ^ 2)) (f' := fun x => (1 + x ^ 2) ^ (-(3 : ℝ) / 2))
    (fun x _ => (f_deriv x).hasDerivWithinAt) hmono.injective.injOn
    (fun y : ℝ => Complex.exp (Complex.I * a * y))
  rw [himg] at key
  rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo, key]
  rw [Measure.restrict_univ]
  congr 1
  funext x
  have hpx := hp x
  have hamp : (amp x) ^ 2 = (1 + x ^ 2) ^ (-(3 : ℝ) / 2) := by
    unfold amp
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpx.le]
    norm_num
  have hpos : 0 ≤ (1 + x ^ 2) ^ (-(3 : ℝ) / 2) := (Real.rpow_pos_of_pos hpx _).le
  rw [abs_of_nonneg hpos, Complex.real_smul]
  unfold model
  rw [hamp]
  congr 2
  simp only [vel, phase]
  push_cast
  ring_nf
