import OMAStatements.S_arxiv_2405_09741
namespace OMA.X_arxiv_2405_09741
open OMA.S_arxiv_2405_09741
open scoped ENNReal NNReal

theorem step_one (μ : PMF ℕ) : binaryStep μ 1 = μ 0 * μ 2 + μ 1 * μ 1 + μ 2 * μ 0 := by
  unfold binaryStep
  rw [PMF.bind_apply]
  have hin : ∀ x, (μ.map fun y => x + y - 1) 1 = if x ≤ 2 then μ (2 - x) else 0 := by
    intro x
    rw [PMF.map_apply]
    split_ifs with hx
    · rw [tsum_eq_single (2 - x)]
      · simp only [ite_eq_left_iff]; omega
      · intro y hy
        rw [if_neg]; omega
    · apply ENNReal.tsum_eq_zero.mpr
      intro y; rw [if_neg]; omega
  simp only [hin]
  rw [tsum_eq_sum (s := Finset.range 3)]
  · simp [Finset.sum_range_succ]
  · intro x hx
    simp only [Finset.mem_range, not_lt] at hx
    rw [if_neg (by omega), mul_zero]

theorem step_bound (μ : PMF ℕ) :
    mass (binaryStep μ) 1 ≤ 1 / 2 * (1 - mass μ 1) ^ 2 + mass μ 1 ^ 2 := by
  unfold mass
  rw [step_one]
  have h3 : μ 0 + μ 1 + μ 2 ≤ 1 := by
    have := ENNReal.sum_le_tsum (f := fun k => μ k) (Finset.range 3)
    rw [PMF.tsum_coe] at this
    simpa [Finset.sum_range_succ] using this
  have f0 : μ 0 ≠ ⊤ := PMF.apply_ne_top μ 0
  have f1 : μ 1 ≠ ⊤ := PMF.apply_ne_top μ 1
  have f2 : μ 2 ≠ ⊤ := PMF.apply_ne_top μ 2
  have hr : (μ 0).toReal + (μ 1).toReal + (μ 2).toReal ≤ 1 := by
    have := ENNReal.toReal_mono ENNReal.one_ne_top h3
    rwa [ENNReal.toReal_add (by finiteness) f2, ENNReal.toReal_add f0 f1, ENNReal.toReal_one] at this
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
  have a0 := ENNReal.toReal_nonneg (a := μ 0)
  have a1 := ENNReal.toReal_nonneg (a := μ 1)
  have a2 := ENNReal.toReal_nonneg (a := μ 2)
  nlinarith [sq_nonneg ((μ 0).toReal - (μ 2).toReal)]

theorem real_part (a : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (ha1 : ∀ n, a n ≤ 1)
    (hstep : ∀ n, a (n + 1) ≤ 1 / 2 * (1 - a n) ^ 2 + a n ^ 2) (h0 : c ≤ 1 - a 0) (ha0 : ∀ n, 0 ≤ a n) :
    ∀ n, ⌊Real.logb (5 / 4) (1 / c)⌋₊ + 1 ≤ n → a n ≤ 1 / 2 := by
  -- invariance
  have hinv : ∀ k, a k ≤ 1 / 2 → a (k + 1) ≤ 1 / 2 := by
    intro k hk
    have := hstep k
    have h0k := ha0 k
    nlinarith
  -- growth while above 1/2
  have hgrow : ∀ k, (∀ j ≤ k, 1 / 2 < a j) → (5 / 4 : ℝ) ^ k * c ≤ 1 - a k := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hall
      have hk := ih (fun j hj => hall j (by omega))
      have hak := hall k (by omega)
      have hs := hstep k
      have : 5 / 4 * (1 - a k) ≤ 1 - a (k + 1) := by nlinarith [ha1 k]
      calc (5 / 4 : ℝ) ^ (k + 1) * c = 5 / 4 * ((5 / 4) ^ k * c) := by ring
        _ ≤ 5 / 4 * (1 - a k) := by nlinarith
        _ ≤ 1 - a (k + 1) := this
  intro n hn
  by_contra hcon
  push Not at hcon
  have hall : ∀ j ≤ n, 1 / 2 < a j := by
    intro j hj
    by_contra hj'
    push Not at hj'
    have : ∀ i, a (j + i) ≤ 1 / 2 := by
      intro i; induction i with
      | zero => simpa using hj'
      | succ i ih => exact hinv _ ih
    have := this (n - j)
    rw [Nat.add_sub_cancel' hj] at this
    linarith
  set K := ⌊Real.logb (5 / 4) (1 / c)⌋₊
  have hK := hgrow K (fun j hj => hall j (by omega))
  have haK := hall K (by omega)
  have hlt : Real.logb (5 / 4) (1 / c) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow : 1 / c < (5 / 4 : ℝ) ^ (K + 1) := by
    have h1 : (5 / 4 : ℝ) ^ (Real.logb (5 / 4) (1 / c)) = 1 / c :=
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    rw [← h1]
    have : ((5 / 4 : ℝ) ^ (K + 1) : ℝ) = (5 / 4 : ℝ) ^ (((K + 1 : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast]
    rw [this]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    push_cast; exact hlt
  have : (5 / 4 : ℝ) ^ (K + 1) * c ≤ 5 / 4 * (1 - a K) := by
    rw [pow_succ]; nlinarith
  have h2 : 1 < (5 / 4 : ℝ) ^ (K + 1) * c := by
    have := (div_lt_iff₀ hc).mp hpow
    linarith
  linarith

theorem initial_one (ν : PMF ℕ) (p : ℝ≥0) (hp : p ≤ 1) :
    initial ν p hp 1 = (p : ℝ≥0∞) * ν 1 := by
  unfold initial
  simp only
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.ofFintype_apply]

theorem tail_le (ν : PMF ℕ) : tailMass ν + (ν 1).toReal ≤ 1 := by
  unfold tailMass
  have hdisj : Disjoint (Set.Ici (2 : ℕ)) {1} := by
    rw [Set.disjoint_singleton_right]; simp
  have h := MeasureTheory.measure_union (μ := ν.toMeasure) hdisj (MeasurableSet.singleton 1)
  rw [PMF.toMeasure_apply_singleton ν 1 (MeasurableSet.singleton 1)] at h
  have hle : ν.toMeasure (Set.Ici 2 ∪ {1}) ≤ 1 := MeasureTheory.prob_le_one
  rw [h] at hle
  have := ENNReal.toReal_mono ENNReal.one_ne_top hle
  rwa [ENNReal.toReal_add (by finiteness) (PMF.apply_ne_top ν 1), ENNReal.toReal_one] at this

end OMA.X_arxiv_2405_09741

open OMA.X_arxiv_2405_09741 OMA.S_arxiv_2405_09741 ENNReal NNReal in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_09741.main := by
  intro ν p hp _ hc n hn
  let a : ℕ → ℝ := fun k => mass (binaryStep^[k] (initial ν p hp)) 1
  have ha1 : ∀ k, a k ≤ 1 := by
    intro k
    show ((binaryStep^[k] (initial ν p hp)) 1).toReal ≤ 1
    have := PMF.coe_le_one (binaryStep^[k] (initial ν p hp)) 1
    have := ENNReal.toReal_mono ENNReal.one_ne_top this
    simpa using this
  have ha0 : ∀ k, 0 ≤ a k := fun k => ENNReal.toReal_nonneg
  have hstep : ∀ k, a (k + 1) ≤ 1 / 2 * (1 - a k) ^ 2 + a k ^ 2 := by
    intro k
    show mass (binaryStep^[k + 1] (initial ν p hp)) 1 ≤ _
    rw [Function.iterate_succ_apply']
    exact step_bound _
  have h0 : tailMass ν ≤ 1 - a 0 := by
    show tailMass ν ≤ 1 - mass (initial ν p hp) 1
    unfold mass
    rw [initial_one, ENNReal.toReal_mul]
    have ht := tail_le ν
    have : ((p : ℝ≥0∞)).toReal ≤ 1 := by simpa using hp
    have hn1 := ENNReal.toReal_nonneg (a := ν 1)
    nlinarith
  exact real_part a (tailMass ν) hc ha1 hstep h0 ha0 n hn
