import OMAStatements.S_mo_478801
import Mathlib

/-!
Counterexample: a = single 0 1 + single (-1) (-1) and c j = sqrt (2^j) (single 0 1 + single (-1) 1).
The n-th partial sum paired with g telescopes to 2^n (int_0^(2^-n) g - int_(-2^-n)^0 g),
a difference of two one-sided difference quotients of a primitive of g at 0, so it tends to
g 0 - g 0 = 0 for every test function g, while a is nonzero.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478801.main) := by
  intro h
  refine absurd (h (Finsupp.single 0 1 + Finsupp.single (-1) (-1))
    (fun j => Finsupp.single 0 (Real.sqrt (2 ^ j)) + Finsupp.single (-1) (Real.sqrt (2 ^ j))) ?_).1 ?_
  · intro g
    have hI : ∀ u v : ℝ, IntervalIntegrable (fun x => g x) MeasureTheory.volume u v :=
      fun u v => g.continuous.intervalIntegrable u v
    have hsum : ∀ (f : ℤ → ℝ) (u v : ℝ),
        (Finsupp.single (0:ℤ) u + Finsupp.single (-1) v).sum (fun k b => b * f k)
          = u * f 0 + v * f (-1) := by
      intro f u v
      rw [Finsupp.sum_add_index' (h := fun k b => b * f k) (fun _ => zero_mul _)
          (fun _ _ _ => add_mul _ _ _),
        Finsupp.sum_single_index (h := fun k b => b * f k) (zero_mul _),
        Finsupp.sum_single_index (h := fun k b => b * f k) (zero_mul _)]
    have hapart : ((Finsupp.single (0:ℤ) (1:ℝ) + Finsupp.single (-1) (-1)).sum
        fun k b => b * (∫ x in (k : ℝ)..(k : ℝ) + 1, g x))
          = (∫ x in (0:ℝ)..1, g x) - (∫ x in (-1:ℝ)..0, g x) := by
      rw [hsum]
      simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_add, neg_add_cancel]
      ring
    have hterm : ∀ j : ℕ, ((Finsupp.single (0:ℤ) (Real.sqrt ((2:ℝ) ^ j))
        + Finsupp.single (-1) (Real.sqrt ((2:ℝ) ^ j))).sum
          fun k b => b * OMA.S_mo_478801.haar j k g)
        = (2:ℝ) ^ j * (((∫ x in (0:ℝ)..(1/2) ^ j / 2, g x) - (∫ x in (1/2:ℝ) ^ j / 2..(1/2) ^ j, g x))
          + ((∫ x in -(1/2:ℝ) ^ j..-((1/2) ^ j / 2), g x) - (∫ x in -((1/2:ℝ) ^ j / 2)..0, g x))) := by
      intro j
      rw [hsum]
      simp only [OMA.S_mo_478801.haar]
      have e2 : ((0:ℝ) + 1/2) * (1/2) ^ j = (1/2:ℝ) ^ j / 2 := by ring
      have e3 : ((0:ℝ) + 1) * (1/2) ^ j = (1/2:ℝ) ^ j := by ring
      have e4 : (-1:ℝ) * (1/2) ^ j = -(1/2:ℝ) ^ j := by ring
      have e5 : ((-1:ℝ) + 1/2) * (1/2) ^ j = -((1/2:ℝ) ^ j / 2) := by ring
      have e6 : ((-1:ℝ) + 1) * (1/2) ^ j = 0 := by ring
      have hs := Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ 2 ^ j)
      rw [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, e2, e3, e4, e5, e6,
        ← mul_assoc, ← mul_assoc, hs]
      ring
    have hpart : ∀ n : ℕ, ((∫ x in (0:ℝ)..1, g x) - (∫ x in (-1:ℝ)..0, g x))
        + ∑ j ∈ Finset.range n, (2:ℝ) ^ j * (((∫ x in (0:ℝ)..(1/2) ^ j / 2, g x)
          - (∫ x in (1/2:ℝ) ^ j / 2..(1/2) ^ j, g x))
          + ((∫ x in -(1/2:ℝ) ^ j..-((1/2) ^ j / 2), g x) - (∫ x in -((1/2:ℝ) ^ j / 2)..0, g x)))
        = (2:ℝ) ^ n * ((∫ x in (0:ℝ)..(1/2) ^ n, g x) - (∫ x in -(1/2:ℝ) ^ n..0, g x)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ← add_assoc, ih]
        have h1 := intervalIntegral.integral_add_adjacent_intervals (hI 0 ((1/2:ℝ) ^ n / 2))
          (hI ((1/2:ℝ) ^ n / 2) ((1/2) ^ n))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hI (-(1/2:ℝ) ^ n) (-((1/2:ℝ) ^ n / 2))) (hI (-((1/2:ℝ) ^ n / 2)) 0)
        have e : (1/2:ℝ) ^ (n + 1) = (1/2) ^ n / 2 := by ring
        rw [e, pow_succ]
        linear_combination (-(2:ℝ) ^ n) * h1 + (2:ℝ) ^ n * h2
    have hΦ : HasDerivAt (fun u => ∫ x in (0:ℝ)..u, g x) (g 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right (hI 0 0)
        (g.continuous.stronglyMeasurableAtFilter _ _) g.continuous.continuousAt
    have ht0 : Filter.Tendsto (fun n : ℕ => (1/2:ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have ht : Filter.Tendsto (fun n : ℕ => (1/2:ℝ) ^ n) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht0, Filter.Eventually.of_forall fun n =>
        Set.mem_Ioi.mpr (by positivity)⟩
    have htl : Filter.Tendsto (fun n : ℕ => -(1/2:ℝ) ^ n) Filter.atTop
        (nhdsWithin 0 (Set.Iio 0)) := by
      have hn := ht0.neg
      rw [neg_zero] at hn
      refine tendsto_nhdsWithin_iff.mpr ⟨hn, Filter.Eventually.of_forall fun n => ?_⟩
      have : (0:ℝ) < (1/2) ^ n := by positivity
      exact Set.mem_Iio.mpr (by linarith)
    have hsub := (hΦ.tendsto_slope_zero_right.comp ht).sub (hΦ.tendsto_slope_zero_left.comp htl)
    rw [sub_self] at hsub
    refine hsub.congr fun n => ?_
    simp only [hapart, hterm]
    simp only [Function.comp_apply, smul_eq_mul, zero_add, intervalIntegral.integral_same,
      sub_zero]
    have hinv : ((1/2:ℝ) ^ n)⁻¹ = 2 ^ n := by rw [one_div, inv_pow, inv_inv]
    rw [hpart n, intervalIntegral.integral_symm (-(1/2:ℝ) ^ n) 0, inv_neg, hinv]
    ring
  · intro ha
    have h0 := DFunLike.congr_fun ha 0
    simp at h0
