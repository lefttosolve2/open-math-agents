import OMAStatements.S_arxiv_2405_09741

-- Problem: Infinite differentiability of the free energy for a Derrida-Retaux system
-- Upstream: formal-conjectures statements/arxiv-2405.09741.lean:0 (declaration OMA.S_arxiv_2405_09741.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

namespace OMA.DRProof
open OMA.S_arxiv_2405_09741
open scoped ENNReal NNReal

theorem keyR (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c ≤ 1)
    (h : 1 / 2 < a ^ 2 + 2 * b * c) :
    1 / 2 < a ∧ 5 / 4 * (1 - a - b) ≤ 1 - (a ^ 2 + 2 * b * c) - (b ^ 2 + 2 * a * b) := by
  have hc' : c ≤ 1 - a - b := by linarith
  have h2 : 1 / 2 < a ^ 2 + 2 * b * (1 - a - b) := by nlinarith
  have ha2 : 1 / 2 < a := by
    nlinarith [sq_nonneg (a - 1 / 2), sq_nonneg (b - 1 / 2), sq_nonneg (2 * b - 1 + a)]
  refine ⟨ha2, ?_⟩
  have hd0 : 0 < a - b := by linarith
  have hab : 1 / 4 ≤ a - b := by
    by_contra hlt
    push Not at hlt
    have : (a - b) ^ 2 < 1 / 16 := by nlinarith
    nlinarith [sq_nonneg (b - 1 / 3)]
  nlinarith [mul_nonneg hb (by linarith : (0:ℝ) ≤ 1 - a - b - c),
    mul_nonneg (by linarith : (0:ℝ) ≤ 1 - a - b) (by linarith : (0:ℝ) ≤ a - b - 1 / 4)]

theorem step1 (μ : PMF ℕ) : binaryStep μ 1 = μ 1 * μ 1 + 2 * (μ 0 * μ 2) := by
  unfold binaryStep
  rw [PMF.bind_apply]
  have inner : ∀ x, (μ.map fun y => x + y - 1) 1 =
      if x = 0 then μ 2 else if x = 1 then μ 1 else if x = 2 then μ 0 else 0 := by
    intro x
    rw [PMF.map_apply]
    rcases x with _ | _ | _ | x
    · rw [tsum_eq_single 2]
      · simp
      · intro y hy
        rw [if_neg]
        omega
    · rw [tsum_eq_single 1]
      · simp
      · intro y hy
        rw [if_neg]
        omega
    · rw [tsum_eq_single 0]
      · simp
      · intro y hy
        rw [if_neg]
        omega
    · simp only [show x + 1 + 1 + 1 ≠ 0 by omega, show x + 1 + 1 + 1 ≠ 1 by omega,
        show x + 1 + 1 + 1 ≠ 2 by omega, if_false]
      apply ENNReal.tsum_eq_zero.mpr
      intro y
      rw [if_neg]
      omega
  simp_rw [inner]
  rw [tsum_eq_sum (s := Finset.range 3)]
  · simp [Finset.sum_range_succ]
    ring
  · intro x hx
    simp at hx
    simp [show x ≠ 0 by omega, show x ≠ 1 by omega, show x ≠ 2 by omega]

theorem step0 (μ : PMF ℕ) : binaryStep μ 0 = μ 0 * μ 0 + 2 * (μ 0 * μ 1) := by
  unfold binaryStep
  rw [PMF.bind_apply]
  have inner : ∀ x, (μ.map fun y => x + y - 1) 0 =
      if x = 0 then μ 0 + μ 1 else if x = 1 then μ 0 else 0 := by
    intro x
    rw [PMF.map_apply]
    rcases x with _ | _ | x
    · rw [tsum_eq_sum (s := Finset.range 2)]
      · simp [Finset.sum_range_succ]
      · intro y hy
        simp at hy
        rw [if_neg]
        omega
    · rw [tsum_eq_single 0]
      · simp
      · intro y hy
        rw [if_neg]
        omega
    · simp only [show x + 1 + 1 ≠ 0 by omega, show x + 1 + 1 ≠ 1 by omega, if_false]
      apply ENNReal.tsum_eq_zero.mpr
      intro y
      rw [if_neg]
      omega
  simp_rw [inner]
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ]
    ring
  · intro x hx
    simp at hx
    simp [show x ≠ 0 by omega, show x ≠ 1 by omega]

theorem sum3 (μ : PMF ℕ) : mass μ 0 + mass μ 1 + mass μ 2 ≤ 1 := by
  have h := ENNReal.sum_le_tsum (f := fun n => μ n) (Finset.range 3)
  rw [PMF.tsum_coe] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h
  rw [ENNReal.toReal_add, ENNReal.toReal_add] at h2
  · simpa [mass] using h2
  all_goals simp [PMF.apply_ne_top]

theorem mass1 (μ : PMF ℕ) :
    mass (binaryStep μ) 1 = mass μ 1 ^ 2 + 2 * mass μ 0 * mass μ 2 := by
  simp only [mass, step1]
  rw [ENNReal.toReal_add (by simp [ENNReal.mul_ne_top, PMF.apply_ne_top])
    (by simp [ENNReal.mul_ne_top, PMF.apply_ne_top])]
  simp [ENNReal.toReal_mul]
  ring

theorem mass0 (μ : PMF ℕ) :
    mass (binaryStep μ) 0 = mass μ 0 ^ 2 + 2 * mass μ 1 * mass μ 0 := by
  simp only [mass, step0]
  rw [ENNReal.toReal_add (by simp [ENNReal.mul_ne_top, PMF.apply_ne_top])
    (by simp [ENNReal.mul_ne_top, PMF.apply_ne_top])]
  simp [ENNReal.toReal_mul]
  ring

theorem nonneg (μ : PMF ℕ) (k : ℕ) : 0 ≤ mass μ k := ENNReal.toReal_nonneg

theorem chain (μ0 : PMF ℕ) : ∀ k : ℕ, 1 / 2 < mass (binaryStep^[k] μ0) 1 →
    1 / 2 < mass μ0 1 ∧
    (5 / 4 : ℝ) ^ k * (1 - mass μ0 1 - mass μ0 0) ≤
      1 - mass (binaryStep^[k] μ0) 1 - mass (binaryStep^[k] μ0) 0 := by
  intro k
  induction k with
  | zero => intro h; simpa using h
  | succ k ih =>
    intro h
    rw [Function.iterate_succ_apply', mass1] at h
    obtain ⟨hak, hT⟩ := keyR _ _ _ (nonneg _ 1) (nonneg _ 0) (nonneg _ 2)
      (by linarith [sum3 (binaryStep^[k] μ0)]) h
    obtain ⟨h0, hk⟩ := ih hak
    refine ⟨h0, ?_⟩
    rw [Function.iterate_succ_apply', mass1, mass0, pow_succ]
    nlinarith

theorem init1 (ν : PMF ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    mass (initial ν p hp) 1 = (p : ℝ) * mass ν 1 := by
  unfold initial mass
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.ofFintype_apply, PMF.pure_apply, ENNReal.toReal_mul]

theorem init0 (ν : PMF ℕ) (p : ℝ≥0) (hp : p ≤ 1) (h0 : ν 0 = 0) :
    mass (initial ν p hp) 0 = 1 - (p : ℝ) := by
  unfold initial mass
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.ofFintype_apply, PMF.pure_apply, h0]
  rw [ENNReal.toReal_sub_of_le (by exact_mod_cast hp) ENNReal.one_ne_top]
  simp

theorem tail_eq (ν : PMF ℕ) (h0 : ν 0 = 0) : tailMass ν = 1 - mass ν 1 := by
  unfold tailMass mass
  rw [← Set.compl_Iio, MeasureTheory.prob_compl_eq_one_sub measurableSet_Iio]
  have e : (Set.Iio 2 : Set ℕ) = ((Finset.range 2 : Finset ℕ) : Set ℕ) := by
    ext x
    simp
  rw [e, PMF.toMeasure_apply_finset]
  simp [Finset.sum_range_succ, h0]
  rw [ENNReal.toReal_sub_of_le (PMF.coe_le_one ν 1) ENNReal.one_ne_top]
  simp

theorem main_aux :
    ∀ (ν : PMF ℕ) (p : ℝ≥0) (hp : p ≤ 1), ν 0 = 0 →
      ∀ (hc : 0 < tailMass ν) (n : ℕ),
        ⌊Real.logb (5 / 4) (1 / tailMass ν)⌋₊ + 1 ≤ n →
        mass (binaryStep^[n] (initial ν p hp)) 1 ≤ 1 / 2 := by
  intro ν p hp hν0 hc n hn
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, hT⟩ := chain _ n hcon
  rw [init1] at h0
  rw [init1, init0 ν p hp hν0] at hT
  rw [tail_eq ν hν0] at hc hn
  set q := 1 - mass ν 1 with hq
  have hν1 : mass ν 1 ≤ 1 := by linarith [sum3 ν, nonneg ν 0, nonneg ν 2]
  have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp
  have hp2 : 1 / 2 < (p : ℝ) := by nlinarith [nonneg ν 1]
  have hB := nonneg (binaryStep^[n] (initial ν p hp)) 0
  have hpow : 0 < (5 / 4 : ℝ) ^ n := by positivity
  have hlt : (5 / 4 : ℝ) ^ n * q < 1 := by
    have e : 1 - (p : ℝ) * mass ν 1 - (1 - (p : ℝ)) = (p : ℝ) * q := by rw [hq]; ring
    rw [e] at hT
    nlinarith [mul_pos hpow hc]
  have hlog : Real.logb (5 / 4) (1 / q) < (n : ℝ) := by
    have h1 := Nat.lt_floor_add_one (Real.logb (5 / 4) (1 / q))
    have h2 : ((⌊Real.logb (5 / 4) (1 / q)⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast at h2
    linarith
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_natCast] at hlog
  rw [div_lt_iff₀ hc] at hlog
  linarith

end OMA.DRProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_09741.main := OMA.DRProof.main_aux
