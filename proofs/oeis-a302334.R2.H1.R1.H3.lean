import OMAReductions.R_oeis_a302334_R2_H1_R1

/-! Extend the smooth logarithmic midpoint at indices below 20 with the secant joining its values at 20 and 21. Two applications of the mean value bound control its discrete curvature. Credit: @vubui. -/

noncomputable section

namespace PrimeCurve
open Real Set

def F (x : ℝ) := x*(log x+log (log x)-3/4)
def D (x : ℝ) := log x+log (log x)+(log x)⁻¹+1/4
def J (x : ℝ) := (1+(log x)⁻¹-((log x)⁻¹)^2)/x

lemma log_large (x : ℝ) (hx : 20 ≤ x) : 1 ≤ log x :=
  (le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_three])

lemma deriv_F (x : ℝ) (hx : 20 ≤ x) : HasDerivAt F (D x) x := by
  have nz : x ≠ 0 := by linarith
  have lz : log x ≠ 0 := by linarith [log_large x hx]
  have L := hasDerivAt_log nz
  have h := (hasDerivAt_id x).mul ((L.add (L.log lz)).sub_const (3/4:ℝ))
  have coeff : D x = 1*(log x+log (log x)-3/4)+x*(x⁻¹+x⁻¹/log x) := by
    unfold D
    field_simp
    ring
  rw [coeff]
  simpa [F,Pi.sub_apply,Pi.add_apply] using! h

lemma deriv_D (x : ℝ) (hx : 20 ≤ x) : HasDerivAt D (J x) x := by
  have nz : x ≠ 0 := by linarith
  have lz : log x ≠ 0 := by linarith [log_large x hx]
  have L := hasDerivAt_log nz
  have h := (((L.add (L.log lz)).add (L.inv lz)).add_const (1/4:ℝ))
  have coeff : J x = x⁻¹+x⁻¹/log x+ -(x⁻¹/(log x)^2) := by
    unfold J
    field_simp
    ring
  rw [coeff]
  unfold D
  simpa only [Pi.add_apply,Pi.inv_apply,neg_div] using! h

lemma J_bound (x : ℝ) (hx : 20 ≤ x) : |J x| ≤ 1/10 := by
  have hl := log_large x hx
  have hp : 0 ≤ (log x)⁻¹ := by positivity
  have hle : (log x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
  have non : 0 ≤ 1+(log x)⁻¹-((log x)⁻¹)^2 := by
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hle)]
  rw [J,abs_of_nonneg (div_nonneg non (by linarith)),div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg ((log x)⁻¹)]

lemma unit_increment (f p : ℝ → ℝ) (x B : ℝ)
    (hd : ∀ y ∈ Icc x (x+1), HasDerivAt f (p y) y)
    (hb : ∀ y ∈ Ico x (x+1), |p y| ≤ B) : |f (x+1)-f x| ≤ B := by
  have step := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun y hy => (hd y hy).hasDerivWithinAt)
    (fun y hy => (Real.norm_eq_abs _).symm ▸ hb y hy)
    (x+1) (right_mem_Icc.mpr (by linarith))
  simpa [Real.norm_eq_abs] using step

lemma curvature (x : ℝ) (hx : 20 ≤ x) : |F (x+2)-2*F (x+1)+F x| ≤ 1/10 := by
  have d (y : ℝ) (hy : x ≤ y) : |D (y+1)-D y| ≤ 1/10 :=
    unit_increment D J y _ (fun t ht => deriv_D t (by linarith [ht.1]))
      (fun t ht => J_bound t (by linarith [ht.1]))
  have h := unit_increment (fun y => F (y+1)-F y) (fun y => D (y+1)-D y) x (1/10)
    (fun y hy => by
      have h' := (deriv_F (y+1) (by linarith [hy.1])).comp y ((hasDerivAt_id y).add_const 1)
      simpa [Function.comp_def,Pi.sub_apply] using! h'.sub (deriv_F y (by linarith [hy.1])))
    (fun y hy => d y hy.1)
  convert h using 2
  ring_nf

end PrimeCurve

namespace PrimeCurve
open Real Set

def line (x : ℝ) := F 20 + (x-20)*(F 21-F 20)
def g (k : ℕ) : ℝ := if 19 ≤ k then F ((k:ℝ)+1) else line ((k:ℝ)+1)

lemma discrete_curvature (k : ℕ) : |g (k+2)-2*g (k+1)+g k| ≤ 1/10 := by
  by_cases hk : 19 ≤ k
  · have h := curvature ((k:ℝ)+1) (by exact_mod_cast (show 20 ≤ k+1 by omega))
    simp only [g,if_pos hk,if_pos (show 19 ≤ k+1 by omega),if_pos (show 19 ≤ k+2 by omega),
      Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    convert h using 2
    ring_nf
  by_cases hl : k ≤ 16
  · simp only [g,if_neg hk,if_neg (show ¬19 ≤ k+1 by omega),if_neg (show ¬19 ≤ k+2 by omega),
      line,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring_nf
    norm_num
  obtain rfl | rfl : k = 17 ∨ k = 18 := by omega
  all_goals
    norm_num [g,line]
    ring_nf
    norm_num

lemma log_small (x : ℝ) (hx : 20 ≤ x) (hx' : x ≤ 21) : log x ≤ 7/2 := by
  have h := Real.log_le_log (by linarith : 0 < x) (by linarith : x ≤ (2:ℝ)^5)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

lemma slope_bounds : 0 ≤ F 21-F 20 ∧ F 21-F 20 ≤ 8 := by
  have l20 := log_large 20 (by norm_num)
  have mono : log 20 ≤ log 21 := Real.log_le_log (by norm_num) (by norm_num)
  have mono' : log (log 20) ≤ log (log 21) := Real.log_le_log (by linarith) mono
  have non : 0 ≤ log (log 20) := Real.log_nonneg l20
  have hi := unit_increment F D 20 8 (fun y hy => deriv_F y hy.1) (fun y hy => by
    have lo := log_large y hy.1
    have up := log_small y hy.1 (by linarith [hy.2])
    have il : (log y)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ lo
    have ip : 0 ≤ (log y)⁻¹ := by positivity
    have ll := Real.log_le_sub_one_of_pos (show 0 < log y by linarith)
    have ll' := Real.log_nonneg lo
    rw [D,abs_le]
    constructor <;> linarith)
  norm_num at hi
  constructor
  · unfold F
    linarith
  · exact (le_abs_self _).trans hi

lemma small_residual (k : ℕ) (hk : k < 19) :
    |(Nat.nth Nat.Prime k:ℝ)-g k| ≤ 240 := by
  have hp : Nat.nth Nat.Prime 18 = 67 := by
    have cnt : Nat.count Nat.Prime 67 = 18 := by decide
    rw [← cnt]
    exact Nat.nth_count (by decide)
  have pm := Nat.nth_monotone Nat.infinite_setOfPred_prime (show k ≤ 18 by omega)
  rw [hp] at pm
  have pr : (Nat.nth Nat.Prime k:ℝ) ≤ 67 := by exact_mod_cast pm
  have l := log_large 20 (by norm_num)
  have u := log_small 20 (by norm_num) (by norm_num)
  have d := Real.log_nonneg l
  have e := Real.log_le_sub_one_of_pos (show 0 < log 20 by linarith)
  have f0 : 0 ≤ F 20 := by unfold F; linarith
  have f1 : F 20 ≤ 140 := by unfold F; linarith
  have hks : (k:ℝ) ≤ 18 := by exact_mod_cast (show k ≤ 18 by omega)
  have v0 := slope_bounds.1
  have v1 := slope_bounds.2
  have wl := mul_le_mul_of_nonneg_right (show (-19:ℝ) ≤ (k:ℝ)+1-20 by linarith [Nat.cast_nonneg (α := ℝ) k]) v0
  have wh := mul_nonpos_of_nonpos_of_nonneg (show (k:ℝ)+1-20 ≤ 0 by linarith) v0
  rw [g,if_neg (by omega),line,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Nat.nth Nat.Prime k)]

end PrimeCurve

theorem OMA.solution : OMA.R_oeis_a302334_R2_H1_R1.H3 := by
  refine ⟨PrimeCurve.g, PrimeCurve.discrete_curvature, PrimeCurve.small_residual, ?_⟩
  intro k hk
  simp only [PrimeCurve.g, if_pos hk, PrimeCurve.F]
