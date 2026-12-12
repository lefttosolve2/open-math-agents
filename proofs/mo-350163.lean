import OMAStatements.S_mo_350163
import Mathlib
open OMA.S_mo_350163

theorem OMA.S_mo_350163.term_between (a k : Fin 4 → ℝ) (i : Fin 4) (L U x : ℝ) (hL : 0 < L)
    (hLx : L ≤ x) (hxU : x ≤ U) :
    min (term a k i L) (term a k i U) ≤ term a k i x ∧
      term a k i x ≤ max (term a k i L) (term a k i U) := by
  have hx : 0 < x := lt_of_lt_of_le hL hLx
  have key : (L ^ (k i - 1) ≤ x ^ (k i - 1) ∧ x ^ (k i - 1) ≤ U ^ (k i - 1)) ∨
      (U ^ (k i - 1) ≤ x ^ (k i - 1) ∧ x ^ (k i - 1) ≤ L ^ (k i - 1)) := by
    rcases le_total 0 (k i - 1) with hc | hc
    · exact Or.inl ⟨Real.rpow_le_rpow hL.le hLx hc, Real.rpow_le_rpow hx.le hxU hc⟩
    · exact Or.inr ⟨Real.rpow_le_rpow_of_nonpos hx hxU hc, Real.rpow_le_rpow_of_nonpos hL hLx hc⟩
  simp only [term]
  rcases le_total 0 (a i * k i) with hm | hm
  · rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := mul_le_mul_of_nonneg_left h1 hm
      have := mul_le_mul_of_nonneg_left h2 hm
      exact ⟨min_le_of_left_le (by linarith), le_max_of_le_right (by linarith)⟩
    · have := mul_le_mul_of_nonneg_left h1 hm
      have := mul_le_mul_of_nonneg_left h2 hm
      exact ⟨min_le_of_right_le (by linarith), le_max_of_le_left (by linarith)⟩
  · rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := mul_le_mul_of_nonpos_left h1 hm
      have := mul_le_mul_of_nonpos_left h2 hm
      exact ⟨min_le_of_right_le (by linarith), le_max_of_le_left (by linarith)⟩
    · have := mul_le_mul_of_nonpos_left h1 hm
      have := mul_le_mul_of_nonpos_left h2 hm
      exact ⟨min_le_of_left_le (by linarith), le_max_of_le_right (by linarith)⟩

theorem OMA.S_mo_350163.clamp_lip (L U s t : ℝ) :
    |max L (min U s) - max L (min U t)| ≤ |s - t| :=
  calc |max L (min U s) - max L (min U t)| ≤ max |L - L| |min U s - min U t| :=
        abs_max_sub_max_le_max _ _ _ _
    _ = |min U s - min U t| := by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    _ ≤ max |U - U| |s - t| := abs_min_sub_min_le_max _ _ _ _
    _ = |s - t| := by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

/-- On [L, U] ⊂ (0, ∞) each derivative term a_i k_i x^(k_i − 1) lies between its endpoint values
(x^c is monotone), so value' ∈ [1 − q, 1 + q] and g(x) = x − value(x) is q-Lipschitz by the mean
value theorem. The IVT gives a root r; uniqueness follows from |y − r| = |g y − g r| ≤ q|y − r| with
q < 1; and the clamped step is the 1-Lipschitz clamp of g fixing r, giving the geometric bound. -/
theorem OMA.solution : type_of% @OMA.S_mo_350163.main := by
  intro a k e L U q hL hLU hq0 hq1 hvL hvU hmin hmax
  have hder : ∀ x, 0 < x → HasDerivAt (fun y => value a k e y)
      (∑ i, a i * (k i * x ^ (k i - 1))) x := by
    intro x hx
    exact (HasDerivAt.sum (u := Finset.univ) (fun i _ =>
      (Real.hasDerivAt_rpow_const (p := k i) (Or.inl hx.ne')).const_mul (a i))).add_const e
  have hsum : ∀ x, (∑ i, a i * (k i * x ^ (k i - 1))) = ∑ i, term a k i x := by
    intro x
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [term]
    ring
  have hbound : ∀ x ∈ Set.Icc L U, ‖1 - ∑ i, a i * (k i * x ^ (k i - 1))‖ ≤ q := by
    intro x hx
    rw [hsum, Real.norm_eq_abs, abs_le]
    have h1 : (∑ i, min (term a k i L) (term a k i U)) ≤ ∑ i, term a k i x :=
      Finset.sum_le_sum (fun i _ => (OMA.S_mo_350163.term_between a k i L U x hL hx.1 hx.2).1)
    have h2 : (∑ i, term a k i x) ≤ ∑ i, max (term a k i L) (term a k i U) :=
      Finset.sum_le_sum (fun i _ => (OMA.S_mo_350163.term_between a k i L U x hL hx.1 hx.2).2)
    constructor <;> linarith
  have hg : ∀ x ∈ Set.Icc L U, HasDerivWithinAt (fun y => y - value a k e y)
      (1 - ∑ i, a i * (k i * x ^ (k i - 1))) (Set.Icc L U) x := by
    intro x hx
    exact ((hasDerivAt_id x).sub (hder x (lt_of_lt_of_le hL hx.1))).hasDerivWithinAt
  have lip : ∀ x ∈ Set.Icc L U, ∀ y ∈ Set.Icc L U,
      |(y - value a k e y) - (x - value a k e x)| ≤ q * |y - x| := by
    intro x hx y hy
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hbound (convex_Icc L U) hx hy
    simpa only [Real.norm_eq_abs] using this
  have hcont : ContinuousOn (fun y => value a k e y) (Set.Icc L U) := fun x hx =>
    (hder x (lt_of_lt_of_le hL hx.1)).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hLU hcont ⟨hvL, hvU⟩
  replace hr0 : value a k e r = 0 := hr0
  refine ⟨r, hr, hr0, ?_, ?_⟩
  · intro y hy hy0
    have := lip r hr y hy
    rw [hy0, hr0, sub_zero, sub_zero] at this
    have hn := abs_nonneg (y - r)
    have : |y - r| ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  · intro x hx n
    have hstepr : step a k e L U r = r := by
      simp only [step]
      rw [hr0, sub_zero, min_eq_right hr.2, max_eq_right hr.1]
    induction n with
    | zero => simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]; exact ⟨hx, le_refl _⟩
    | succ n ih =>
      obtain ⟨hin, hd⟩ := ih
      rw [Function.iterate_succ_apply']
      refine ⟨⟨le_max_left _ _, max_le hLU (min_le_left _ _)⟩, ?_⟩
      have h1 := OMA.S_mo_350163.clamp_lip L U ((step a k e L U)^[n] x -
        value a k e ((step a k e L U)^[n] x)) (r - value a k e r)
      have h2 := lip r hr _ hin
      have hq := mul_le_mul_of_nonneg_left hd hq0
      calc |step a k e L U ((step a k e L U)^[n] x) - r|
          = |step a k e L U ((step a k e L U)^[n] x) - step a k e L U r| := by rw [hstepr]
        _ ≤ q * |(step a k e L U)^[n] x - r| := by
          simp only [step] at h1 ⊢
          exact h1.trans h2
        _ ≤ q * (q ^ n * |x - r|) := hq
        _ = q ^ (n + 1) * |x - r| := by ring
