import OMAStatements.S_mo_69833
import Mathlib

open Real

lemma OMA.key_small (x : ℝ) (hx : |x| ≤ π) : sin x ^ 2 * (1 + x ^ 2 / 4) ≤ x ^ 2 := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  have h1 : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have hs : sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    have := Real.abs_sin_le_abs (x := x / 2)
    nlinarith [abs_nonneg (sin (x / 2)), sq_abs (sin (x / 2)), sq_abs (x / 2)]
  have hc0 : 0 ≤ cos (x / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hc : cos (x / 2) ≤ 1 / sqrt ((x / 2) ^ 2 + 1) :=
    cos_le_one_div_sqrt_sq_add_one (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hc2 : cos (x / 2) ^ 2 * ((x / 2) ^ 2 + 1) ≤ 1 := by
    have hpos : 0 < sqrt ((x / 2) ^ 2 + 1) := by positivity
    have h3 : cos (x / 2) * sqrt ((x / 2) ^ 2 + 1) ≤ 1 := by rwa [le_div_iff₀ hpos] at hc
    have hsq : sqrt ((x / 2) ^ 2 + 1) ^ 2 = (x / 2) ^ 2 + 1 := Real.sq_sqrt (by positivity)
    nlinarith [mul_nonneg hc0 hpos.le]
  rw [h1]
  have e : (2 * sin (x / 2) * cos (x / 2)) ^ 2 * (1 + x ^ 2 / 4)
      = 4 * sin (x / 2) ^ 2 * (cos (x / 2) ^ 2 * ((x / 2) ^ 2 + 1)) := by ring
  rw [e]
  have hs0 : 0 ≤ sin (x / 2) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hc2 hs0]

lemma OMA.sinc_bound (t : ℝ) : sinc (π * t) ^ 2 * (1 + t ^ 2) ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hpt : π * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht
  rw [Real.sinc_of_ne_zero hpt, div_pow, div_mul_eq_mul_div]
  have hden : 0 < (π * t) ^ 2 := by positivity
  rw [div_le_one hden]
  have hpi := Real.pi_gt_three
  have ht2 : 0 < t ^ 2 := by positivity
  have hpi2 : 9 ≤ π ^ 2 := by nlinarith
  rcases le_or_gt |t| 1 with h | h
  · have hx : |π * t| ≤ π := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    have k := OMA.key_small (π * t) hx
    have hs0 : 0 ≤ sin (π * t) ^ 2 := sq_nonneg _
    have : t ^ 2 ≤ (π * t) ^ 2 / 4 := by rw [mul_pow]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hs0]
  · have h1 : 1 ≤ t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    have hs1 : sin (π * t) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]; exact Real.abs_sin_le_one _
    rw [mul_pow]
    nlinarith

lemma OMA.prod_ge {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hS : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg (fun i _ => ha i)
    have := ha j
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_69833.main := by
  refine ⟨1, fun n ξ => ?_⟩
  rw [← sq_le_one_iff_abs_le_one]
  unfold OMA.S_mo_69833.m
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (ξ i))),
    ← Finset.prod_pow]
  have hP : (∏ i, sinc (π * ξ i) ^ 2) * ∏ i, (1 + ξ i ^ 2) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_one (fun i _ => by positivity) (fun i _ => OMA.sinc_bound (ξ i))
  have hS := OMA.prod_ge Finset.univ (fun i => ξ i ^ 2) (fun i => sq_nonneg _)
  have hQ : 0 ≤ ∏ i, sinc (π * ξ i) ^ 2 := Finset.prod_nonneg (fun i _ => sq_nonneg _)
  nlinarith
