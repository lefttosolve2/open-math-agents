import OMAStatements.S_mo_135927
import Mathlib

/-!
The statement is false. Take d = 1, P the closed ball of radius 2 and μ the uniform measure on the
four atoms ±e, ±√2 e. Then transform μ ξ = (cos (2π t) + cos (2π √2 t)) / 2 with t = ξ 0. This is
always > -1 (both cosines equal to -1 would make √2 rational), but it gets arbitrarily close to -1
along t = y / 2 for the Pell solutions x² + 1 = 2 y² (x, y odd). So the infimum is not attained.
-/

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135927.main) := by
  intro h
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt 2 := ⟨_, rfl⟩
  have hs2 : s ^ 2 = 2 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg 2
  have hirr : Irrational s := by rw [hs]; exact irrational_sqrt_two
  have hs1 : 1 ≤ s := by nlinarith
  -- (A) the function never reaches -1
  have hA : ∀ t : ℝ, -1 < 1 / 2 * (Real.cos (2 * Real.pi * t) + Real.cos (2 * Real.pi * (s * t))) := by
    intro t
    by_contra hcon
    rw [not_lt] at hcon
    have c1 := Real.neg_one_le_cos (2 * Real.pi * t)
    have c2 := Real.neg_one_le_cos (2 * Real.pi * (s * t))
    have e1 : Real.cos (2 * Real.pi * t + Real.pi) = 1 := by rw [Real.cos_add_pi]; linarith
    have e2 : Real.cos (2 * Real.pi * (s * t) + Real.pi) = 1 := by rw [Real.cos_add_pi]; linarith
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 e1
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).1 e2
    have ht : 2 * t = 2 * (n : ℝ) - 1 := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      linear_combination -hn
    have hst : 2 * (s * t) = 2 * (m : ℝ) - 1 := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      linear_combination -hm
    have key : s * ((2 * n - 1 : ℤ) : ℝ) = ((2 * m - 1 : ℤ) : ℝ) := by
      push_cast
      linear_combination hst - s * ht
    have hne : (2 * n - 1 : ℤ) ≠ 0 := by omega
    exact (hirr.mul_intCast hne).ne_int _ key
  -- Pell solutions
  have hpell : ∀ j : ℕ, ∃ x y : ℕ, x ^ 2 + 1 = 2 * y ^ 2 ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ j + 1 ≤ y := by
    intro j
    induction j with
    | zero => exact ⟨1, 1, by norm_num, by norm_num, by norm_num, by norm_num⟩
    | succ k ih =>
      obtain ⟨x, y, h1, hx, hy, hk⟩ := ih
      exact ⟨3 * x + 4 * y, 2 * x + 3 * y, by nlinarith [h1], by omega, by omega, by omega⟩
  -- (B) the function gets arbitrarily close to -1
  have hB : ∀ c : ℝ, 0 < c → ∃ t : ℝ,
      1 / 2 * (Real.cos (2 * Real.pi * t) + Real.cos (2 * Real.pi * (s * t))) < -1 + c := by
    intro c hc
    obtain ⟨j, hj⟩ := exists_nat_gt (Real.pi ^ 2 / (4 * c))
    obtain ⟨x, y, h1, hx, hy, hjy⟩ := hpell j
    have hX : ((x : ℝ)) ^ 2 + 1 = 2 * ((y : ℝ)) ^ 2 := by exact_mod_cast h1
    have hY : (j : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hjy
    have hX0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hY0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
    have hjc : Real.pi ^ 2 < 4 * c * j := by
      rw [div_lt_iff₀ (by positivity)] at hj
      linarith
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = s * y - x := ⟨_, rfl⟩
    have hprod : u * (s * y + x) = 1 := by
      rw [hu]
      linear_combination ((y : ℝ)) ^ 2 * hs2 - hX
    have hsy := mul_le_mul_of_nonneg_right hs1 hY0
    have hpos : (j : ℝ) + 1 ≤ s * y + x := by linarith
    have hpos2 : 0 < s * (y : ℝ) + x := by linarith
    have hu0 : 0 ≤ u := by nlinarith
    have hu1 : u * ((j : ℝ) + 1) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hpos hu0]
    have hule : u ≤ 1 := by nlinarith [mul_nonneg hu0 hj0]
    have hu2 : u ^ 2 ≤ u := by nlinarith
    have h3 : Real.pi ^ 2 * u < 4 * c := by
      by_contra hcon
      rw [not_lt] at hcon
      have := mul_le_mul_of_nonneg_right hcon (by linarith : (0 : ℝ) ≤ j + 1)
      nlinarith [mul_le_mul_of_nonneg_left hu1 (sq_nonneg Real.pi)]
    have hkey : (Real.pi * u) ^ 2 < 4 * c := by
      nlinarith [mul_le_mul_of_nonneg_left hu2 (sq_nonneg Real.pi)]
    refine ⟨(y : ℝ) / 2, ?_⟩
    have e1 : 2 * Real.pi * ((y : ℝ) / 2) = (y : ℝ) * Real.pi := by ring
    have e2 : 2 * Real.pi * (s * ((y : ℝ) / 2)) = Real.pi * u + (x : ℝ) * Real.pi := by
      rw [hu]; ring
    rw [e1, e2, Real.cos_nat_mul_pi, Real.cos_add_nat_mul_pi, Odd.neg_one_pow (Nat.odd_iff.2 hy),
      Odd.neg_one_pow (Nat.odd_iff.2 hx)]
    have hcos := Real.one_sub_sq_div_two_le_cos (x := Real.pi * u)
    linarith
  -- the counterexample data
  obtain ⟨P, hP⟩ : ∃ P : Set (OMA.S_mo_135927.Space 1),
      P = Metric.closedBall (0 : OMA.S_mo_135927.Space 1) 2 := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p : OMA.S_mo_135927.Space 1, p = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q : OMA.S_mo_135927.Space 1, q = EuclideanSpace.single (0 : Fin 1) s :=
    ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (OMA.S_mo_135927.Space 1), μ = (4 : ENNReal)⁻¹ •
      (Measure.dirac p + Measure.dirac (-p) + Measure.dirac q + Measure.dirac (-q)) := ⟨_, rfl⟩
  have hneg : ∀ x, x ∈ P → -x ∈ P := by
    intro x hx
    rw [hP, mem_closedBall_zero_iff, norm_neg]
    rwa [hP, mem_closedBall_zero_iff] at hx
  have hsymm : ∀ x, x ∈ P ↔ -x ∈ P := by
    intro x
    refine ⟨hneg x, fun hx => ?_⟩
    have := hneg _ hx
    rwa [neg_neg] at this
  have hsing : ∀ a : ℝ, |a| ≤ 2 → EuclideanSpace.single (0 : Fin 1) a ∈ P := by
    intro a ha
    have hn : ‖EuclideanSpace.single (0 : Fin 1) a‖ = |a| := by simp
    rw [hP, mem_closedBall_zero_iff, hn]
    exact ha
  have hpP : p ∈ P := by
    rw [hpdef]
    exact hsing 1 (by norm_num)
  have hqP : q ∈ P := by
    rw [hqdef]
    exact hsing s (by rw [abs_of_nonneg hs0]; nlinarith)
  have hd : ∀ a ∈ P, Measure.dirac a Pᶜ = 0 := by
    intro a ha
    rw [Measure.dirac_apply, Set.indicator_of_notMem (Set.notMem_compl_iff.2 ha)]
  have hprob : IsProbabilityMeasure μ := by
    constructor
    rw [hμ]
    simp only [Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [show (1 : ENNReal) + 1 + 1 + 1 = 4 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hsupp : μ Pᶜ = 0 := by
    rw [hμ]
    simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    rw [hd _ hpP, hd _ (hneg _ hpP), hd _ hqP, hd _ (hneg _ hqP)]
    simp only [add_zero, mul_zero]
  have hm : Measurable (fun x : OMA.S_mo_135927.Space 1 => -x) := measurable_neg
  have hrefl : Measure.map (fun x : OMA.S_mo_135927.Space 1 => -x) μ = μ := by
    rw [hμ]
    simp only [Measure.map_smul, Measure.map_add _ _ hm, Measure.map_dirac' hm, neg_neg]
    congr 1
    abel
  have hT : ∀ ξ : OMA.S_mo_135927.Space 1, OMA.S_mo_135927.transform μ ξ =
      1 / 2 * (Real.cos (2 * Real.pi * ξ 0) + Real.cos (2 * Real.pi * (s * ξ 0))) := by
    intro ξ
    have hi : ∀ a : OMA.S_mo_135927.Space 1,
        Integrable (fun x => Real.cos (2 * Real.pi * inner ℝ ξ x)) (Measure.dirac a) :=
      fun a => integrable_dirac enorm_lt_top
    have hp : inner ℝ ξ p = ξ 0 := by
      rw [hpdef, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    have hq : inner ℝ ξ q = s * ξ 0 := by
      rw [hqdef, EuclideanSpace.inner_single_right, conj_trivial]
    rw [OMA.S_mo_135927.transform, hμ, integral_smul_measure,
      integral_add_measure (((hi _).add_measure (hi _)).add_measure (hi _)) (hi _),
      integral_add_measure ((hi _).add_measure (hi _)) (hi _), integral_add_measure (hi _) (hi _)]
    simp only [integral_dirac, inner_neg_right, hp, hq, mul_neg, Real.cos_neg, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  have hP1 : IsCompact P := by rw [hP]; exact isCompact_closedBall 0 2
  have hP2 : Convex ℝ P := by rw [hP]; exact convex_closedBall 0 2
  have hP3 : (interior P).Nonempty := by
    rw [hP]
    exact ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by norm_num))⟩
  obtain ⟨ξ, hξ⟩ := h 1 P hP1 hP2 hP3 hsymm μ hsupp hrefl
  obtain ⟨t, ht⟩ := hB (1 / 2 * (Real.cos (2 * Real.pi * ξ 0) + Real.cos (2 * Real.pi * (s * ξ 0))) + 1)
    (by linarith [hA (ξ 0)])
  have := hξ (EuclideanSpace.single 0 t)
  have h0 : (EuclideanSpace.single (0 : Fin 1) t) 0 = t := by simp
  rw [hT, hT, h0] at this
  linarith
