import OMAStatements.S_arxiv_2405_09741

open OMA.S_arxiv_2405_09741 MeasureTheory
open scoped ENNReal NNReal

private theorem mass_partition (μ : PMF ℕ) :
    mass μ 0 + mass μ 1 + tailMass μ = 1 := by
  have h := measure_add_measure_compl (μ := μ.toMeasure)
    (s := ({0} ∪ {1} : Set ℕ)) (MeasurableSet.union (by simp) (by simp))
  have hcompl : ({0} ∪ {1} : Set ℕ)ᶜ = Set.Ici 2 := by
    ext k
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ici]
    omega
  rw [hcompl, measure_union (by simp) (by simp),
    PMF.toMeasure_apply_singleton _ _ (by simp),
    PMF.toMeasure_apply_singleton _ _ (by simp), measure_univ] at h
  have hr := congrArg ENNReal.toReal h
  simpa [mass, tailMass, ENNReal.toReal_add, ENNReal.add_ne_top,
    PMF.apply_ne_top, measure_ne_top] using hr

private theorem mass_two_le_tail (μ : PMF ℕ) : mass μ 2 ≤ tailMass μ := by
  unfold mass tailMass
  apply (ENNReal.toReal_le_toReal (μ.apply_ne_top _) (measure_ne_top _ _)).2
  rw [← PMF.toMeasure_apply_singleton μ 2 (by simp)]
  exact measure_mono (by simp)

private theorem binary_step_sum (μ : PMF ℕ) (k : ℕ) :
    binaryStep μ k = ∑ x ∈ Finset.range (k + 2),
      μ x * ∑ y ∈ Finset.range (k + 2), if k = x + y - 1 then μ y else 0 := by
  rw [binaryStep, PMF.bind_apply, tsum_eq_sum (s := Finset.range (k + 2))]
  · apply Finset.sum_congr rfl
    intro x _
    rw [PMF.map_apply]
    congr 1
    trans ∑' y : ℕ, if k = x + y - 1 then μ y else 0
    · apply tsum_congr
      intro y
      by_cases he : k = x + y - 1 <;> simp [he]
    refine tsum_eq_sum (L := SummationFilter.unconditional ℕ) (s := Finset.range (k + 2))
      (f := fun y : ℕ => if k = x + y - 1 then μ y else 0) ?_
    intro y hy
    simp only [Finset.mem_range, not_lt] at hy
    rw [if_neg (by omega)]
  · intro x hx
    simp only [Finset.mem_range, not_lt] at hx
    rw [PMF.map_apply]
    simp [show ∀ y : ℕ, k ≠ x + y - 1 from fun y h => by omega]

private theorem step_at_zero (μ : PMF ℕ) :
    mass (binaryStep μ) 0 = mass μ 0 ^ 2 + 2 * mass μ 0 * mass μ 1 := by
  unfold mass
  rw [binary_step_sum]
  norm_num [Finset.sum_range_succ, ENNReal.toReal_add, ENNReal.add_ne_top,
    ENNReal.mul_ne_top, PMF.apply_ne_top, ENNReal.toReal_mul]
  ring

private theorem step_at_one (μ : PMF ℕ) :
    mass (binaryStep μ) 1 = mass μ 1 ^ 2 + 2 * mass μ 0 * mass μ 2 := by
  unfold mass
  rw [binary_step_sum]
  norm_num [Finset.sum_range_succ, ENNReal.toReal_add, ENNReal.add_ne_top,
    ENNReal.mul_ne_top, PMF.apply_ne_top, ENNReal.toReal_mul]
  ring

private theorem initial_apply_formula (ν : PMF ℕ) (p : ℝ≥0) (hp : p ≤ 1) (k : ℕ) :
    initial ν p hp k = (p : ℝ≥0∞) * ν k + ((1 - p : ℝ≥0) : ℝ≥0∞) * PMF.pure 0 k := by
  simp [initial, PMF.bind_apply, tsum_fintype]

private theorem initial_masses (ν : PMF ℕ) (p : ℝ≥0) (hp : p ≤ 1) (hν : ν 0 = 0) :
    mass (initial ν p hp) 1 = (p : ℝ) * mass ν 1 ∧
      tailMass (initial ν p hp) = (p : ℝ) * tailMass ν := by
  have hone : mass (initial ν p hp) 1 = (p : ℝ) * mass ν 1 := by
    simp [mass, initial_apply_formula, PMF.pure_apply, ENNReal.toReal_mul]
  have hzero : mass (initial ν p hp) 0 = 1 - (p : ℝ) := by
    have hp' : (p : ℝ≥0∞) ≤ 1 := by exact_mod_cast hp
    simp [mass, initial_apply_formula, PMF.pure_apply, hν,
      ENNReal.toReal_sub_of_le hp' ENNReal.one_ne_top]
  have hνzero : mass ν 0 = 0 := by simp [mass, hν]
  constructor
  · exact hone
  · have h := mass_partition (initial ν p hp)
    rw [hzero, hone] at h
    have hνsum := mass_partition ν
    rw [hνzero, zero_add] at hνsum
    rw [show tailMass ν = 1 - mass ν 1 by linarith]
    linarith

private theorem bad_step (μ : PMF ℕ) (h : 1 / 2 < mass (binaryStep μ) 1) :
    1 / 2 < mass μ 1 ∧ (5 / 4 : ℝ) * tailMass μ ≤ tailMass (binaryStep μ) := by
  have hsum := mass_partition μ
  have hsum' := mass_partition (binaryStep μ)
  have htwo := mass_two_le_tail μ
  have hz : 0 ≤ mass μ 0 := ENNReal.toReal_nonneg
  have hx : 0 ≤ mass μ 1 := ENNReal.toReal_nonneg
  have hq : 0 ≤ mass μ 2 := ENNReal.toReal_nonneg
  have ht : 0 ≤ tailMass μ := ENNReal.toReal_nonneg
  have hbound : (mass μ 0 + mass μ 2) ^ 2 ≤ (1 - mass μ 1) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg hz hq) (by linarith) 2
  have hlarge : 2 / 3 < mass μ 1 := by
    by_contra! hsmall
    rw [step_at_one] at h
    nlinarith [sq_nonneg (mass μ 0 - mass μ 2),
      mul_nonneg hx (sub_nonneg.mpr hsmall)]
  refine ⟨by linarith, ?_⟩
  rw [step_at_zero, step_at_one] at hsum'
  have hprod := mul_nonneg hz (sub_nonneg.mpr htwo)
  have hgrowth := mul_nonneg ht (show 0 ≤ 2 * mass μ 1 - 5 / 4 by linarith)
  have hsquare := congrArg (fun x : ℝ => x ^ 2) hsum
  nlinarith [sq_nonneg (tailMass μ)]

private theorem bad_iterate (μ : PMF ℕ) (n : ℕ)
    (h : 1 / 2 < mass (binaryStep^[n] μ) 1) :
    1 / 2 < mass μ 1 ∧ (5 / 4 : ℝ) ^ n * tailMass μ ≤ tailMass (binaryStep^[n] μ) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h ⊢
    obtain ⟨hprev, hgrow⟩ := bad_step _ h
    obtain ⟨hfirst, htail⟩ := ih hprev
    refine ⟨hfirst, le_trans ?_ hgrow⟩
    calc
      (5 / 4 : ℝ) ^ (n + 1) * tailMass μ = 5 / 4 * ((5 / 4) ^ n * tailMass μ) := by
        rw [pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htail (by norm_num)

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_09741.main := by
  intro ν p hp hν hc n hn
  by_contra! hbad
  obtain ⟨hfirst, htail⟩ := bad_iterate _ _ hbad
  obtain ⟨hinitOne, hinitTail⟩ := initial_masses ν p hp hν
  rw [hinitOne] at hfirst
  rw [hinitTail] at htail
  have hνone : mass ν 1 ≤ 1 := by
    linarith [mass_partition ν, show 0 ≤ mass ν 0 from ENNReal.toReal_nonneg]
  have hpHalf : 1 / 2 < (p : ℝ) :=
    hfirst.trans_le (by simpa using mul_le_mul_of_nonneg_left hνone p.coe_nonneg)
  have hlog : Real.logb (5 / 4) (1 / tailMass ν) < (n : ℝ) := by
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hn)
  have hpow : 1 / tailMass ν < (5 / 4 : ℝ) ^ n := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).mp hlog
  have hpowTail : 1 < (5 / 4 : ℝ) ^ n * tailMass ν := (div_lt_iff₀ hc).mp hpow
  have hfinal := mass_partition (binaryStep^[n] (initial ν p hp))
  have hfinal0 : 0 ≤ mass (binaryStep^[n] (initial ν p hp)) 0 := ENNReal.toReal_nonneg
  have hlower : (p : ℝ) ≤ tailMass (binaryStep^[n] (initial ν p hp)) := by
    calc
      (p : ℝ) = (p : ℝ) * 1 := by ring
      _ ≤ (p : ℝ) * ((5 / 4 : ℝ) ^ n * tailMass ν) :=
        mul_le_mul_of_nonneg_left hpowTail.le p.coe_nonneg
      _ ≤ _ := by simpa only [← mul_assoc, mul_comm (p : ℝ) ((5 / 4 : ℝ) ^ n)] using htail
  linarith
