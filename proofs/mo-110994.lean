import OMAStatements.S_mo_110994
import Mathlib

namespace OMA.PA110994
open OMA.S_mo_110994 MeasureTheory Set

theorem a_sub (r : ℕ) (hr : 0 < r) (j : ℕ) (hj : j < r) :
    Icc ((j : ℝ) / r) (((j : ℝ) + 1) / r) ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hj' : (j : ℝ) + 1 ≤ r := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  constructor
  · exact le_trans (div_nonneg hj0 hr'.le) hx.1
  · refine le_trans hx.2 ?_
    rw [div_le_one hr']
    exact hj'

theorem a_le (r : ℕ) (hr : 0 < r) (j : ℕ) :
    (j : ℝ) / r ≤ ((j : ℝ) + 1) / r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  exact div_le_div_of_nonneg_right (by linarith) hr'.le

theorem a_int_sub (G : ℝ → ℂ) (hG : IntervalIntegrable G volume 0 1) (r : ℕ) (hr : 0 < r)
    (j : ℕ) (hj : j < r) :
    IntervalIntegrable G volume ((j : ℝ) / r) (((j : ℝ) + 1) / r) := by
  apply hG.mono_set
  rw [uIcc_of_le (a_le r hr j), uIcc_of_le zero_le_one]
  exact a_sub r hr j hj

theorem a_split (G : ℝ → ℂ) (hG : IntervalIntegrable G volume 0 1) (r : ℕ) (hr : 0 < r) :
    ∫ t in (0 : ℝ)..1, G t
      = ∑ j ∈ Finset.range r, ∫ t in ((j : ℝ) / r)..(((j : ℝ) + 1) / r), G t := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h := intervalIntegral.sum_integral_adjacent_intervals (f := G) (μ := volume)
    (a := fun k : ℕ => (k : ℝ) / r) (n := r) (by
      intro k hk
      have := a_int_sub G hG r hr k hk
      simpa using this)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_div] at h
  rw [h, div_self hr'.ne']

theorem a_osc_le (f : ℝ → ℂ) (B : ℝ) (hB : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ B) (a b : ℝ)
    (hab : Icc a b ⊆ Icc (0 : ℝ) 1) (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f x - f y‖ ≤ oscillation f a b := by
  unfold OMA.S_mo_110994.oscillation
  apply le_csSup
  · refine ⟨B + B, ?_⟩
    rintro d ⟨u, hu, v, hv, rfl⟩
    exact le_trans (norm_sub_le _ _) (add_le_add (hB u (hab hu)) (hB v (hab hv)))
  · exact ⟨x, hx, y, hy, rfl⟩

theorem a_part4 : ∀ f : ℝ → ℂ, Function.Periodic f 1 → IntervalIntegrable f volume 0 1 → (∃ B : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ B) → ∀ r : ℕ, 0 < r → ∀ L : ℝ, (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, ‖f x - f y‖ ≤ L * |x - y|) → gap f r ≤ L / (r : ℝ) := by
  intro f _ _ _ r hr L hL
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hL0 : 0 ≤ L := by
    have h := hL 0 (by simp) 1 (by simp)
    have h2 : (0 : ℝ) ≤ ‖f 0 - f 1‖ := norm_nonneg _
    have h3 : |(0 : ℝ) - 1| = 1 := by norm_num
    rw [h3] at h
    linarith
  have hosc : ∀ j : Fin r,
      oscillation f ((j.val : ℝ) / r) (((j.val : ℝ) + 1) / r) ≤ L / r := by
    intro j
    have hsub := a_sub r hr j.val j.isLt
    have hle := a_le r hr j.val
    unfold OMA.S_mo_110994.oscillation
    apply csSup_le
    · exact ⟨‖f ((j.val : ℝ) / r) - f ((j.val : ℝ) / r)‖, (j.val : ℝ) / r, ⟨le_refl _, hle⟩,
        (j.val : ℝ) / r, ⟨le_refl _, hle⟩, rfl⟩
    · rintro d ⟨x, hx, y, hy, rfl⟩
      refine le_trans (hL x (hsub hx) y (hsub hy)) ?_
      have hxy : |x - y| ≤ 1 / r := by
        rw [abs_sub_le_iff]
        have e : ((j.val : ℝ) + 1) / r = (j.val : ℝ) / r + 1 / r := by ring
        have hx1 := hx.1
        have hx2 := hx.2
        have hy1 := hy.1
        have hy2 := hy.2
        rw [e] at hx2 hy2
        constructor <;> linarith
      calc L * |x - y| ≤ L * (1 / r) := mul_le_mul_of_nonneg_left hxy hL0
        _ = L / r := by ring
  unfold OMA.S_mo_110994.gap
  rw [div_le_iff₀ hr']
  calc ∑ j : Fin r, oscillation f ((j.val : ℝ) / r) (((j.val : ℝ) + 1) / r)
      ≤ ∑ j : Fin r, L / (r : ℝ) := Finset.sum_le_sum (fun j _ => hosc j)
    _ = L / r * r := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem a_part2 : ∀ f : ℝ → ℂ, Function.Periodic f 1 → IntervalIntegrable f volume 0 1 → (∃ B : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ B) → ∀ r : ℕ, 0 < r → ∀ x ∈ Icc (0 : ℝ) 1, ‖average f r x - coeff f 0‖ ≤ gap f r := by
  intro f _ hf hBex r hr x hx
  obtain ⟨B, hB⟩ := hBex
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h0 : coeff f 0 = ∫ t in (0 : ℝ)..1, f t := by simp [OMA.S_mo_110994.coeff]
  have key : ∀ j : Fin r,
      f ((x + (j.val : ℝ)) / r) / (r : ℂ) - ∫ t in ((j.val : ℝ) / r)..(((j.val : ℝ) + 1) / r), f t
        = ∫ t in ((j.val : ℝ) / r)..(((j.val : ℝ) + 1) / r), (f ((x + (j.val : ℝ)) / r) - f t) := by
    intro j
    rw [intervalIntegral.integral_sub intervalIntegrable_const (a_int_sub f hf r hr j.val j.isLt),
      intervalIntegral.integral_const]
    congr 1
    have e : ((j.val : ℝ) + 1) / r - (j.val : ℝ) / r = 1 / r := by ring
    rw [e, Complex.real_smul]
    push_cast
    field_simp
  have eq : average f r x - coeff f 0
      = ∑ j : Fin r, ∫ t in ((j.val : ℝ) / r)..(((j.val : ℝ) + 1) / r),
          (f ((x + (j.val : ℝ)) / r) - f t) := by
    rw [h0, a_split f hf r hr,
      ← Fin.sum_univ_eq_sum_range (fun j : ℕ => ∫ t in ((j : ℝ) / r)..(((j : ℝ) + 1) / r), f t) r]
    unfold OMA.S_mo_110994.average
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => key j)
  rw [eq]
  refine le_trans (norm_sum_le _ _) ?_
  unfold OMA.S_mo_110994.gap
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  have hsub := a_sub r hr j.val j.isLt
  have hle := a_le r hr j.val
  have hp : (x + (j.val : ℝ)) / r ∈ Icc ((j.val : ℝ) / r) (((j.val : ℝ) + 1) / r) := by
    constructor
    · exact div_le_div_of_nonneg_right (by linarith [hx.1]) hr'.le
    · exact div_le_div_of_nonneg_right (by linarith [hx.2]) hr'.le
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (j.val : ℝ) / r) (b := ((j.val : ℝ) + 1) / r)
    (C := oscillation f ((j.val : ℝ) / r) (((j.val : ℝ) + 1) / r))
    (f := fun t => f ((x + (j.val : ℝ)) / r) - f t) (by
      intro t ht
      rw [uIoc_of_le hle] at ht
      exact a_osc_le f B hB _ _ hsub _ _ hp ⟨ht.1.le, ht.2⟩)
  refine le_trans hb (le_of_eq ?_)
  have e : ((j.val : ℝ) + 1) / r - (j.val : ℝ) / r = 1 / r := by ring
  rw [e, abs_of_pos (by positivity)]
  ring

theorem a_int_comp (f : ℝ → ℂ) (hf : IntervalIntegrable f volume 0 1) (r : ℕ) (hr : 0 < r)
    (j : ℕ) (hj : j < r) :
    IntervalIntegrable (fun t : ℝ => f ((t + (j : ℝ)) / r)) volume 0 1 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 := a_int_sub f hf r hr j hj
  have h2 := h1.comp_mul_left (c := (r : ℝ)⁻¹)
  have h3 := h2.comp_add_right (j : ℝ)
  have e1 : (j : ℝ) / r / (r : ℝ)⁻¹ - j = 0 := by field_simp; ring
  have e2 : ((j : ℝ) + 1) / r / (r : ℝ)⁻¹ - j = 1 := by field_simp; ring
  rw [e1, e2] at h3
  have e3 : (fun t : ℝ => f ((t + (j : ℝ)) / r)) = (fun x : ℝ => f ((r : ℝ)⁻¹ * (x + j))) := by
    funext t
    congr 1
    field_simp
  rw [e3]
  exact h3

theorem a_cov (f : ℝ → ℂ) (r : ℕ) (hr : 0 < r) (k : ℤ) (j : ℕ) :
    ∫ t in (0 : ℝ)..1, f ((t + (j : ℝ)) / r)
        * Complex.exp (-2 * Real.pi * (k : ℂ) * (t : ℂ) * Complex.I)
      = (r : ℂ) * ∫ s in ((j : ℝ) / r)..(((j : ℝ) + 1) / r),
          f s * Complex.exp (-2 * Real.pi * (((r : ℤ) * k : ℤ) : ℂ) * (s : ℂ) * Complex.I) := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h1 : ∫ t in (0 : ℝ)..1, f ((t + (j : ℝ)) / r)
        * Complex.exp (-2 * Real.pi * (k : ℂ) * (t : ℂ) * Complex.I)
      = ∫ t in (0 : ℝ)..1, f (t / r + (j : ℝ) / r)
          * Complex.exp (-2 * Real.pi * (((r : ℤ) * k : ℤ) : ℂ)
            * ((t / r + (j : ℝ) / r : ℝ) : ℂ) * Complex.I) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only
    rw [← add_div]
    congr 1
    have h : -2 * Real.pi * (((r : ℤ) * k : ℤ) : ℂ) * (((t + (j : ℝ)) / r : ℝ) : ℂ) * Complex.I
        = -2 * Real.pi * (k : ℂ) * (t : ℂ) * Complex.I
          + ((-(k * j) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp
      ring
    rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h2 := intervalIntegral.integral_comp_div_add (a := 0) (b := 1)
    (fun s : ℝ => f s
      * Complex.exp (-2 * Real.pi * (((r : ℤ) * k : ℤ) : ℂ) * (s : ℂ) * Complex.I))
    hr' ((j : ℝ) / r)
  have e1 : (0 : ℝ) / r + (j : ℝ) / r = (j : ℝ) / r := by ring
  have e2 : (1 : ℝ) / r + (j : ℝ) / r = ((j : ℝ) + 1) / r := by ring
  rw [e1, e2, Complex.real_smul, Complex.ofReal_natCast] at h2
  rw [h1]
  exact h2

theorem a_part1 : ∀ f : ℝ → ℂ, Function.Periodic f 1 → IntervalIntegrable f volume 0 1 → (∃ B : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ B) → ∀ r : ℕ, 0 < r → ∀ k : ℤ, coeff (average f r) k = coeff f ((r : ℤ) * k) := by
  intro f _ hf _ r hr k
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hcont : ∀ m : ℤ,
      Continuous (fun t : ℝ => Complex.exp (-2 * Real.pi * (m : ℂ) * (t : ℂ) * Complex.I)) := by
    intro m
    fun_prop
  have hint : ∀ j : Fin r, IntervalIntegrable (fun t : ℝ => f ((t + (j.val : ℝ)) / r)
      * Complex.exp (-2 * Real.pi * (k : ℂ) * (t : ℂ) * Complex.I) / (r : ℂ)) volume 0 1 := by
    intro j
    exact ((a_int_comp f hf r hr j.val j.isLt).mul_continuousOn (hcont k).continuousOn).div_const _
  have hG : IntervalIntegrable (fun s : ℝ => f s
      * Complex.exp (-2 * Real.pi * (((r : ℤ) * k : ℤ) : ℂ) * (s : ℂ) * Complex.I)) volume 0 1 :=
    hf.mul_continuousOn (hcont _).continuousOn
  unfold OMA.S_mo_110994.coeff OMA.S_mo_110994.average
  have h1 : ∫ t in (0 : ℝ)..1, (∑ j : Fin r, f ((t + (j.val : ℝ)) / r)) / (r : ℂ)
        * Complex.exp (-2 * Real.pi * (k : ℂ) * (t : ℂ) * Complex.I)
      = ∫ t in (0 : ℝ)..1, ∑ j : Fin r, f ((t + (j.val : ℝ)) / r)
        * Complex.exp (-2 * Real.pi * (k : ℂ) * (t : ℂ) * Complex.I) / (r : ℂ) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only
    rw [Finset.sum_div, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h1, intervalIntegral.integral_finsetSum (fun j _ => hint j), a_split _ hG r hr,
    ← Fin.sum_univ_eq_sum_range (fun j : ℕ => ∫ s in ((j : ℝ) / r)..(((j : ℝ) + 1) / r),
      f s * Complex.exp (-2 * Real.pi * (((r : ℤ) * k : ℤ) : ℂ) * (s : ℂ) * Complex.I)) r]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_div, a_cov f r hr k j.val, mul_div_cancel_left₀ _ hrc]

end OMA.PA110994

namespace OMA.PB110994
open OMA.S_mo_110994 MeasureTheory Set

theorem b_pt (m k : ℤ) (t : ℝ) :
    star (Complex.exp (2 * Real.pi * (m : ℂ) * (t : ℂ) * Complex.I)) *
      Complex.exp (2 * Real.pi * (k : ℂ) * (t : ℂ) * Complex.I) =
    Complex.exp ((2 * Real.pi * ((k : ℂ) - (m : ℂ)) * Complex.I) * (t : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_ofNat]
  ring

theorem b_orth (m k : ℤ) :
    ∫ t in (0 : ℝ)..1, star (Complex.exp (2 * Real.pi * (m : ℂ) * (t : ℂ) * Complex.I)) *
      Complex.exp (2 * Real.pi * (k : ℂ) * (t : ℂ) * Complex.I) = if m = k then 1 else 0 := by
  simp_rw [b_pt]
  by_cases h : m = k
  · subst h
    simp
  · rw [if_neg h, integral_exp_mul_complex]
    · have h1 : Complex.exp (2 * Real.pi * ((k : ℂ) - (m : ℂ)) * Complex.I * ((1 : ℝ) : ℂ)) = 1 := by
        have h2 := Complex.exp_int_mul_two_pi_mul_I (k - m)
        rw [← h2]
        congr 1
        push_cast
        ring
      rw [h1]
      simp
    · have hkm : (k : ℂ) - (m : ℂ) ≠ 0 := by
        intro h0
        apply h
        have h3 : (k : ℂ) = (m : ℂ) := sub_eq_zero.mp h0
        exact_mod_cast h3.symm
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hkm) Complex.I_ne_zero

theorem b_coeff (g : ℝ → ℂ) (m k : ℤ) :
    coeff g (m - k) = ∫ t in (0 : ℝ)..1, g t *
      (star (Complex.exp (2 * Real.pi * (m : ℂ) * (t : ℂ) * Complex.I)) *
        Complex.exp (2 * Real.pi * (k : ℂ) * (t : ℂ) * Complex.I)) := by
  unfold coeff
  apply intervalIntegral.integral_congr
  intro t _
  simp only
  rw [b_pt]
  congr 2
  push_cast
  ring

theorem b_shift_int (f : ℝ → ℂ) (hf : IntervalIntegrable f volume 0 1) (r : ℕ) (hr : 0 < r)
    (j : Fin r) :
    IntervalIntegrable (fun t : ℝ => f ((t + (j.val : ℝ)) / (r : ℝ))) volume 0 1 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hj : (j.val : ℝ) + 1 ≤ r := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ j.val := by positivity
  have h1 : IntervalIntegrable f volume ((j.val : ℝ) / r) (((j.val : ℝ) + 1) / r) := by
    apply hf.mono_set
    rw [uIcc_of_le (by gcongr; linarith), uIcc_of_le zero_le_one]
    apply Icc_subset_Icc
    · positivity
    · rw [div_le_one hr']; exact hj
  have h2 := h1.comp_mul_left (c := (r : ℝ)⁻¹)
  have h3 := h2.comp_add_right (j.val : ℝ)
  have e1 : (j.val : ℝ) / r / (r : ℝ)⁻¹ - j.val = 0 := by field_simp; ring
  have e2 : ((j.val : ℝ) + 1) / r / (r : ℝ)⁻¹ - j.val = 1 := by field_simp; ring
  rw [e1, e2] at h3
  convert h3 using 2
  rw [div_eq_inv_mul]

theorem b_avg_int (f : ℝ → ℂ) (hf : IntervalIntegrable f volume 0 1) (r : ℕ) (hr : 0 < r) :
    IntervalIntegrable (average f r) volume 0 1 := by
  have h1 : IntervalIntegrable (∑ j : Fin r, fun t : ℝ => f ((t + (j.val : ℝ)) / (r : ℝ)))
      volume 0 1 :=
    IntervalIntegrable.sum _ (fun j _ => b_shift_int f hf r hr j)
  have h2 := h1.div_const (r : ℂ)
  convert h2 using 1
  ext x
  simp [OMA.S_mo_110994.average, Finset.sum_apply]

theorem b_int_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ s, IntervalIntegrable (F i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i ∈ s, F i t) volume 0 1 := by
  have h2 : (fun t => ∑ i ∈ s, F i t) = ∑ i ∈ s, F i := by
    ext t
    simp [Finset.sum_apply]
  rw [h2]
  exact IntervalIntegrable.sum s hF

theorem b_expand {ι : Type*} [Fintype ι] (h : ℝ → ℂ) (hh : IntervalIntegrable h volume 0 1)
    (e : ι → ℝ → ℂ) (he : ∀ i, Continuous (e i)) (u v : ι → ℂ) :
    ∫ t in (0 : ℝ)..1, h t * (star (∑ i, u i * e i t) * (∑ j, v j * e j t)) =
      ∑ i, ∑ j, star (u i) * (∫ t in (0 : ℝ)..1, h t * (star (e i t) * e j t)) * v j := by
  have key : ∀ t, h t * (star (∑ i, u i * e i t) * ∑ j, v j * e j t) =
      ∑ i, ∑ j, star (u i) * (h t * (star (e i t) * e j t)) * v j := by
    intro t
    rw [star_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul']
    ring
  have hint : ∀ i j, IntervalIntegrable (fun t => h t * (star (e i t) * e j t)) volume 0 1 := by
    intro i j
    apply hh.mul_continuousOn
    have hc : Continuous fun t => star (e i t) * e j t :=
      (continuous_star.comp (he i)).mul (he j)
    exact hc.continuousOn
  simp_rw [key]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    · intro j _
      exact ((hint i j).const_mul _).mul_const _
  · intro i _
    refine b_int_sum Finset.univ (fun j t => star (u i) * (h t * (star (e i t) * e j t)) * v j) ?_
    intro j _
    exact ((hint i j).const_mul _).mul_const _

theorem b_parseval {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ → ℂ)
    (he : ∀ i, Continuous (e i))
    (hO : ∀ i j, ∫ t in (0 : ℝ)..1, star (e i t) * e j t = if i = j then 1 else 0)
    (u : ι → ℂ) :
    ∫ t in (0 : ℝ)..1, ‖∑ i, u i * e i t‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have h1 : ∀ t : ℝ, ((‖∑ i, u i * e i t‖ ^ 2 : ℝ) : ℂ) =
      (1 : ℂ) * (star (∑ i, u i * e i t) * ∑ j, u j * e j t) := by
    intro t
    rw [one_mul, Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  simp_rw [h1]
  rw [b_expand (fun _ => (1 : ℂ)) intervalIntegrable_const e he u u]
  simp only [one_mul, hO]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [if_pos rfl, mul_one, Complex.star_def, Complex.conj_mul']
  · intro j _ hji
    rw [if_neg (Ne.symm hji)]
    ring
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem b_cs (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q) (a b : ℝ) (ha : 0 < a)
    (hb : 0 < b) (hpa : ∫ t in (0 : ℝ)..1, p t ^ 2 = a ^ 2)
    (hqb : ∫ t in (0 : ℝ)..1, q t ^ 2 = b ^ 2) :
    ∫ t in (0 : ℝ)..1, p t * q t ≤ a * b := by
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      p t * q t ≤ b / (2 * a) * p t ^ 2 + a / (2 * b) * q t ^ 2 := by
    intro t _
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div _ _ (by positivity) (by positivity),
      le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (b * p t - a * q t)]
  have hint1 : IntervalIntegrable (fun t => p t * q t) volume 0 1 :=
    (hp.mul hq).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t => b / (2 * a) * p t ^ 2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hint3 : IntervalIntegrable (fun t => a / (2 * b) * q t ^ 2) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hmono := intervalIntegral.integral_mono_on zero_le_one hint1 (hint2.add hint3) hpt
  rw [intervalIntegral.integral_add hint2 hint3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hpa, hqb] at hmono
  have hfin : b / (2 * a) * a ^ 2 + a / (2 * b) * b ^ 2 = a * b := by
    field_simp
    ring
  linarith

theorem b_core {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ → ℂ)
    (he : ∀ i, Continuous (e i))
    (hO : ∀ i j, ∫ t in (0 : ℝ)..1, star (e i t) * e j t = if i = j then 1 else 0)
    (h : ℝ → ℂ) (hh : IntervalIntegrable h volume 0 1) (G : ℝ)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ‖h t‖ ≤ G) (u v : ι → ℂ) :
    ‖∑ i, ∑ j, star (u i) * (∫ t in (0 : ℝ)..1, h t * (star (e i t) * e j t)) * v j‖ ≤
      G * Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  have hG0 : 0 ≤ G := le_trans (norm_nonneg _) (hG 0 (by simp))
  have hzero : ∀ w : ι → ℂ, Real.sqrt (∑ i, ‖w i‖ ^ 2) = 0 → ∀ i, w i = 0 := by
    intro w hw i
    rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ => by positivity)] at hw
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp hw i
      (Finset.mem_univ i)
    simpa using h0
  by_cases ha : Real.sqrt (∑ i, ‖u i‖ ^ 2) = 0
  · have hu := hzero u ha
    simp [hu]
  by_cases hb : Real.sqrt (∑ i, ‖v i‖ ^ 2) = 0
  · have hv := hzero v hb
    simp [hv]
  have ha' : 0 < Real.sqrt (∑ i, ‖u i‖ ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm ha)
  have hb' : 0 < Real.sqrt (∑ i, ‖v i‖ ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hb)
  rw [← b_expand h hh e he u v]
  have hU : Continuous fun t => ∑ i, u i * e i t :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (he i)
  have hV : Continuous fun t => ∑ j, v j * e j t :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (he i)
  have hbd : ‖∫ t in (0 : ℝ)..1, h t * (star (∑ i, u i * e i t) * ∑ j, v j * e j t)‖ ≤
      ∫ t in (0 : ℝ)..1, G * (‖∑ i, u i * e i t‖ * ‖∑ j, v j * e j t‖) := by
    apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    · refine Filter.Eventually.of_forall fun t ht => ?_
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_right (hG t (Ioc_subset_Icc_self ht)) (by positivity)
    · exact Continuous.intervalIntegrable (continuous_const.mul (hU.norm.mul hV.norm)) _ _
  have hcs := b_cs (fun t => ‖∑ i, u i * e i t‖) (fun t => ‖∑ j, v j * e j t‖) hU.norm hV.norm
    _ _ ha' hb'
    (by rw [b_parseval e he hO u, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)])
    (by rw [b_parseval e he hO v, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)])
  calc ‖∫ t in (0 : ℝ)..1, h t * (star (∑ i, u i * e i t) * ∑ j, v j * e j t)‖
      ≤ ∫ t in (0 : ℝ)..1, G * (‖∑ i, u i * e i t‖ * ‖∑ j, v j * e j t‖) := hbd
    _ = G * ∫ t in (0 : ℝ)..1, ‖∑ i, u i * e i t‖ * ‖∑ j, v j * e j t‖ :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ G * (Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hG0
    _ = G * Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by ring

theorem b_part3 : ∀ f : ℝ → ℂ, Function.Periodic f 1 → IntervalIntegrable f volume 0 1 →
    (∃ B : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ B) → ∀ r : ℕ, 0 < r →
    (∀ k : ℤ, coeff (average f r) k = coeff f ((r : ℤ) * k)) →
    (∀ x ∈ Icc (0 : ℝ) 1, ‖average f r x - coeff f 0‖ ≤ gap f r) →
    ∀ (n : ℕ) (u v : Fin n → ℂ), ‖compressed f r u v‖ ≤
      gap f r * Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
  intro f _ hf _ r hr hc hgap n u v
  have hg := b_avg_int f hf r hr
  have hcont : ∀ i : Fin n, Continuous (fun t : ℝ =>
      Complex.exp (2 * Real.pi * (((i.val : ℤ)) : ℂ) * (t : ℂ) * Complex.I)) := by
    intro i
    fun_prop
  have hO : ∀ i j : Fin n, ∫ t in (0 : ℝ)..1,
      star (Complex.exp (2 * Real.pi * (((i.val : ℤ)) : ℂ) * (t : ℂ) * Complex.I)) *
        Complex.exp (2 * Real.pi * (((j.val : ℤ)) : ℂ) * (t : ℂ) * Complex.I) =
      if i = j then 1 else 0 := by
    intro i j
    rw [b_orth]
    by_cases hij : i = j
    · simp [hij]
    · have hne : (i.val : ℤ) ≠ (j.val : ℤ) := by
        intro h'
        apply hij
        exact Fin.ext (by exact_mod_cast h')
      simp [hij, hne]
  have key := b_core (fun (i : Fin n) (t : ℝ) =>
      Complex.exp (2 * Real.pi * (((i.val : ℤ)) : ℂ) * (t : ℂ) * Complex.I)) hcont hO
    (fun t => average f r t - coeff f 0) (hg.sub intervalIntegrable_const) (gap f r) hgap u v
  have heq : compressed f r u v = ∑ i : Fin n, ∑ j : Fin n, star (u i) *
      (∫ t in (0 : ℝ)..1, (average f r t - coeff f 0) *
        (star (Complex.exp (2 * Real.pi * (((i.val : ℤ)) : ℂ) * (t : ℂ) * Complex.I)) *
          Complex.exp (2 * Real.pi * (((j.val : ℤ)) : ℂ) * (t : ℂ) * Complex.I))) * v j := by
    unfold compressed
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 2
    have hsplit : ∫ t in (0 : ℝ)..1, (average f r t - coeff f 0) *
        (star (Complex.exp (2 * Real.pi * (((i.val : ℤ)) : ℂ) * (t : ℂ) * Complex.I)) *
          Complex.exp (2 * Real.pi * (((j.val : ℤ)) : ℂ) * (t : ℂ) * Complex.I)) =
        (∫ t in (0 : ℝ)..1, average f r t *
          (star (Complex.exp (2 * Real.pi * (((i.val : ℤ)) : ℂ) * (t : ℂ) * Complex.I)) *
            Complex.exp (2 * Real.pi * (((j.val : ℤ)) : ℂ) * (t : ℂ) * Complex.I))) -
        coeff f 0 * ∫ t in (0 : ℝ)..1,
          star (Complex.exp (2 * Real.pi * (((i.val : ℤ)) : ℂ) * (t : ℂ) * Complex.I)) *
            Complex.exp (2 * Real.pi * (((j.val : ℤ)) : ℂ) * (t : ℂ) * Complex.I) := by
      have hcc : Continuous fun t : ℝ =>
          star (Complex.exp (2 * Real.pi * (((i.val : ℤ)) : ℂ) * (t : ℂ) * Complex.I)) *
            Complex.exp (2 * Real.pi * (((j.val : ℤ)) : ℂ) * (t : ℂ) * Complex.I) :=
        (continuous_star.comp (hcont i)).mul (hcont j)
      simp_rw [sub_mul]
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
      · exact hg.mul_continuousOn hcc.continuousOn
      · exact Continuous.intervalIntegrable (continuous_const.mul hcc) _ _
    rw [hsplit, hO, ← b_coeff (average f r) (i.val : ℤ) (j.val : ℤ), hc]
    split_ifs <;> simp
  rw [heq]
  exact key

end OMA.PB110994

theorem OMA.solution : type_of% @OMA.S_mo_110994.main := by
  intro f hp hi hb r hr
  exact ⟨OMA.PA110994.a_part1 f hp hi hb r hr, OMA.PA110994.a_part2 f hp hi hb r hr,
    OMA.PB110994.b_part3 f hp hi hb r hr (OMA.PA110994.a_part1 f hp hi hb r hr)
      (OMA.PA110994.a_part2 f hp hi hb r hr),
    OMA.PA110994.a_part4 f hp hi hb r hr⟩
