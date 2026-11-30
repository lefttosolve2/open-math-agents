import OMAStatements.S_mo_454528

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.P_mo_454528

open Set Filter MeasureTheory Topology
open scoped ENNReal

/-! ### 1. Dyadic weights and endpoints (`p = 1/5`, `q = 4/5`) -/

private noncomputable def dyadicLen : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n + 1, k =>
      if k % 2 = 0 then (1 / 5 : ℝ) * dyadicLen n (k / 2)
      else (4 / 5 : ℝ) * dyadicLen n (k / 2)

private lemma dyadicLen_succ (n k : ℕ) :
    dyadicLen (n + 1) k =
      if k % 2 = 0 then (1 / 5 : ℝ) * dyadicLen n (k / 2)
      else (4 / 5 : ℝ) * dyadicLen n (k / 2) := rfl

private lemma dyadicLen_even (n k : ℕ) :
    dyadicLen (n + 1) (2 * k) = (1 / 5 : ℝ) * dyadicLen n k := by
  simp [dyadicLen]

private lemma dyadicLen_odd (n k : ℕ) :
    dyadicLen (n + 1) (2 * k + 1) = (4 / 5 : ℝ) * dyadicLen n k := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [dyadicLen, hdiv]

private lemma dyadicLen_pos (n k : ℕ) : 0 < dyadicLen n k := by
  induction n generalizing k with
  | zero => simp [dyadicLen]
  | succ n ih =>
    simp only [dyadicLen]
    split_ifs <;> specialize ih (k / 2) <;> linarith

private lemma dyadicLen_nonneg (n k : ℕ) : 0 ≤ dyadicLen n k :=
  (dyadicLen_pos n k).le

private lemma sum_range_two_mul (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m), f k = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma dyadicLen_sum (n : ℕ) :
    ∑ k ∈ Finset.range (2 ^ n), dyadicLen n k = 1 := by
  induction n with
  | zero => simp [dyadicLen]
  | succ n ih =>
    rw [pow_succ', sum_range_two_mul]
    simp_rw [dyadicLen_even, dyadicLen_odd]
    have : ∀ k, (1 / 5 : ℝ) * dyadicLen n k + (4 / 5 : ℝ) * dyadicLen n k = dyadicLen n k := by
      intro k; ring
    simp_rw [this]
    exact ih

private lemma dyadicLen_msb_zero (n k : ℕ) (hk : k < 2 ^ n) :
    dyadicLen (n + 1) k = (1 / 5 : ℝ) * dyadicLen n k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [dyadicLen]
  | succ n ih =>
    have hk' : k / 2 < 2 ^ n := by
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
      omega
    rw [dyadicLen_succ (n + 1) k, dyadicLen_succ n k]
    split_ifs with h
    · rw [ih (k / 2) hk']
    · rw [ih (k / 2) hk']
      ring

private lemma dyadicLen_msb_one (n k : ℕ) (hk : k < 2 ^ n) :
    dyadicLen (n + 1) (k + 2 ^ n) = (4 / 5 : ℝ) * dyadicLen n k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [dyadicLen]
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
    have hk' : k / 2 < 2 ^ n := by omega
    have hmod : (k + 2 ^ (n + 1)) % 2 = k % 2 := by omega
    have hdiv : (k + 2 ^ (n + 1)) / 2 = k / 2 + 2 ^ n := by omega
    rw [dyadicLen_succ (n + 1) (k + 2 ^ (n + 1)), dyadicLen_succ n k, hmod, hdiv]
    split_ifs with h
    · rw [ih (k / 2) hk']
      ring
    · rw [ih (k / 2) hk']

private noncomputable def dyadicLeft (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, dyadicLen n j

private lemma dyadicLeft_zero (n : ℕ) : dyadicLeft n 0 = 0 := by
  simp [dyadicLeft]

private lemma dyadicLeft_two_pow (n : ℕ) : dyadicLeft n (2 ^ n) = 1 := by
  simpa [dyadicLeft] using dyadicLen_sum n

private lemma dyadicLeft_succ (n k : ℕ) :
    dyadicLeft n (k + 1) = dyadicLeft n k + dyadicLen n k := by
  simp [dyadicLeft, Finset.sum_range_succ]

private lemma dyadicLeft_msb_zero (n k : ℕ) (hk : k ≤ 2 ^ n) :
    dyadicLeft (n + 1) k = (1 / 5 : ℝ) * dyadicLeft n k := by
  unfold dyadicLeft
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact dyadicLen_msb_zero n j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)

private lemma dyadicLeft_msb_one (n k : ℕ) (hk : k ≤ 2 ^ n) :
    dyadicLeft (n + 1) (k + 2 ^ n) = (1 / 5 : ℝ) + (4 / 5 : ℝ) * dyadicLeft n k := by
  unfold dyadicLeft
  rw [add_comm k (2 ^ n), Finset.sum_range_add]
  have h1 : ∑ j ∈ Finset.range (2 ^ n), dyadicLen (n + 1) j = 1 / 5 := by
    have := dyadicLeft_msb_zero n (2 ^ n) le_rfl
    unfold dyadicLeft at this
    rw [this, dyadicLen_sum, mul_one]
  rw [h1, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [add_comm (2 ^ n) j]
  exact dyadicLen_msb_one n j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk)

/-! ### 2. Piecewise-linear continuous approximations `psiApprox` and uniform limit `psi` -/

private noncomputable def psiApprox : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x =>
      if x ≤ 1 / 2 then (1 / 5 : ℝ) * psiApprox n (2 * x)
      else (1 / 5 : ℝ) + (4 / 5 : ℝ) * psiApprox n (2 * x - 1)

private lemma psiApprox_succ (n : ℕ) (x : ℝ) :
    psiApprox (n + 1) x =
      if x ≤ 1 / 2 then (1 / 5 : ℝ) * psiApprox n (2 * x)
      else (1 / 5 : ℝ) + (4 / 5 : ℝ) * psiApprox n (2 * x - 1) := rfl

private lemma psiApprox_zero (n : ℕ) : psiApprox n 0 = 0 := by
  induction n with
  | zero => simp [psiApprox]
  | succ n ih =>
    simp [psiApprox, ih]

private lemma psiApprox_one (n : ℕ) : psiApprox n 1 = 1 := by
  induction n with
  | zero => simp [psiApprox]
  | succ n ih =>
    have h : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [psiApprox, if_neg h]
    have h2 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rw [h2, ih]
    norm_num

private lemma psiApprox_continuous (n : ℕ) : Continuous (psiApprox n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    change Continuous (fun x : ℝ =>
      if x ≤ 1 / 2 then (1 / 5 : ℝ) * psiApprox n (2 * x)
      else (1 / 5 : ℝ) + (4 / 5 : ℝ) * psiApprox n (2 * x - 1))
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const ?_
    · exact continuous_const.mul (ih.comp (continuous_const.mul continuous_id))
    · exact continuous_const.add
        (continuous_const.mul (ih.comp ((continuous_const.mul continuous_id).sub continuous_const)))
    · intro x hx
      rw [hx]
      have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [h1, sub_self, psiApprox_one, psiApprox_zero]
      ring

private lemma psiApprox_mono (n : ℕ) : MonotoneOn (psiApprox n) (Icc 0 1) := by
  induction n with
  | zero =>
    intro x _ y _ hxy
    exact hxy
  | succ n ih =>
    intro x hx y hy hxy
    simp only [psiApprox]
    split_ifs with h1 h2 h2
    · have hx' : 2 * x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
      have hy' : 2 * y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith⟩
      have := ih hx' hy' (by linarith)
      linarith
    · have hx' : 2 * x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
      have hy' : 2 * y - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hy.2]⟩
      have hle1 : psiApprox n (2 * x) ≤ 1 := by
        rw [← psiApprox_one n]
        exact ih hx' ⟨by norm_num, le_rfl⟩ hx'.2
      have hge0 : 0 ≤ psiApprox n (2 * y - 1) := by
        rw [← psiApprox_zero n]
        exact ih ⟨le_rfl, by norm_num⟩ hy' hy'.1
      linarith
    · linarith
    · have hx' : 2 * x - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
      have hy' : 2 * y - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hy.2]⟩
      have := ih hx' hy' (by linarith)
      linarith

private lemma psiApprox_mem_Icc (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    psiApprox n x ∈ Icc 0 1 := by
  constructor
  · rw [← psiApprox_zero n]
    exact psiApprox_mono n ⟨le_rfl, by norm_num⟩ hx hx.1
  · rw [← psiApprox_one n]
    exact psiApprox_mono n hx ⟨by norm_num, le_rfl⟩ hx.2

private lemma psiApprox_dist_succ (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    dist (psiApprox n x) (psiApprox (n + 1) x) ≤ 1 * (4 / 5 : ℝ) ^ n := by
  induction n generalizing x with
  | zero =>
    have h0 := psiApprox_mem_Icc 0 hx
    have h1 := psiApprox_mem_Icc 1 hx
    rw [Real.dist_eq, pow_zero, mul_one, abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  | succ n ih =>
    rw [Real.dist_eq, psiApprox_succ n x, psiApprox_succ (n + 1) x]
    split_ifs with h
    · have hx' : 2 * x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
      have hih := ih hx'
      rw [Real.dist_eq] at hih
      have hsub : (1 / 5 : ℝ) * psiApprox n (2 * x) - (1 / 5 : ℝ) * psiApprox (n + 1) (2 * x) =
          (1 / 5 : ℝ) * (psiApprox n (2 * x) - psiApprox (n + 1) (2 * x)) := by ring
      rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
      have hpow : (0 : ℝ) ≤ (4 / 5 : ℝ) ^ n := by positivity
      calc (1 / 5 : ℝ) * |psiApprox n (2 * x) - psiApprox (n + 1) (2 * x)|
          ≤ (1 / 5 : ℝ) * (1 * (4 / 5 : ℝ) ^ n) := by gcongr
        _ ≤ (4 / 5 : ℝ) * (1 * (4 / 5 : ℝ) ^ n) := by nlinarith
        _ = 1 * (4 / 5 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
    · have hx' : 2 * x - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
      have hih := ih hx'
      rw [Real.dist_eq] at hih
      have hsub :
          ((1 / 5 : ℝ) + (4 / 5 : ℝ) * psiApprox n (2 * x - 1)) -
          ((1 / 5 : ℝ) + (4 / 5 : ℝ) * psiApprox (n + 1) (2 * x - 1)) =
          (4 / 5 : ℝ) * (psiApprox n (2 * x - 1) - psiApprox (n + 1) (2 * x - 1)) := by ring
      rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
      calc (4 / 5 : ℝ) * |psiApprox n (2 * x - 1) - psiApprox (n + 1) (2 * x - 1)|
          ≤ (4 / 5 : ℝ) * (1 * (4 / 5 : ℝ) ^ n) := by gcongr
        _ = 1 * (4 / 5 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

private lemma psiApprox_dyadic (n m k : ℕ) (hnm : n ≤ m) (hk : k ≤ 2 ^ n) :
    psiApprox m ((k : ℝ) / 2 ^ n) = dyadicLeft n k := by
  induction n generalizing m k with
  | zero =>
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · simp [psiApprox_zero, dyadicLeft_zero]
    · simp [psiApprox_one, dyadicLeft, dyadicLen]
  | succ n ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hnm' : n ≤ m' := by omega
    simp only [psiApprox]
    have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ']
    by_cases hle : k ≤ 2 ^ n
    · have hhalf : (k : ℝ) / (2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
        rw [hpow]
        have hkR : (k : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hle
        have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      rw [if_pos hhalf]
      have harg : 2 * ((k : ℝ) / (2 : ℝ) ^ (n + 1)) = (k : ℝ) / (2 : ℝ) ^ n := by
        rw [hpow]; field_simp
      rw [harg, ih m' k hnm' hle, dyadicLeft_msb_zero n k hle]
    · have hgt : ¬ (k : ℝ) / (2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
        rw [not_le, hpow]
        have hkR : (2 : ℝ) ^ n < (k : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hle
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        linarith
      rw [if_neg hgt]
      set j := k - 2 ^ n
      have hkj : k = j + 2 ^ n := by omega
      have hj : j ≤ 2 ^ n := by
        have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
        omega
      have harg : 2 * ((k : ℝ) / (2 : ℝ) ^ (n + 1)) - 1 = (j : ℝ) / (2 : ℝ) ^ n := by
        have hkR : (k : ℝ) = (j : ℝ) + (2 : ℝ) ^ n := by exact_mod_cast hkj
        rw [hkR, hpow]
        field_simp
        ring
      rw [harg, ih m' j hnm' hj, hkj, dyadicLeft_msb_one n j hj]

private noncomputable def psi (x : ℝ) : ℝ :=
  limUnder atTop (fun n => psiApprox n x)

private lemma psi_tendsto {x : ℝ} (hx : x ∈ Icc 0 1) :
    Tendsto (fun n => psiApprox n x) atTop (𝓝 (psi x)) := by
  have hc : CauchySeq (fun n => psiApprox n x) :=
    cauchySeq_of_le_geometric (4 / 5) 1 (by norm_num) (fun n => psiApprox_dist_succ n hx)
  exact hc.tendsto_limUnder

private lemma psi_dist_le (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    dist (psiApprox n x) (psi x) ≤ 5 * (4 / 5 : ℝ) ^ n := by
  have h := dist_le_of_le_geometric_of_tendsto (4 / 5) 1 (by norm_num)
    (fun k => psiApprox_dist_succ k hx) (psi_tendsto hx) n
  have hsimp : (1 : ℝ) * (4 / 5 : ℝ) ^ n / (1 - 4 / 5) = 5 * (4 / 5 : ℝ) ^ n := by ring
  linarith

private lemma psi_tendstoUniformlyOn :
    TendstoUniformlyOn psiApprox psi atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => (5 : ℝ) * (4 / 5 : ℝ) ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 5)
      (by norm_num : (4 / 5 : ℝ) < 1)).const_mul (5 : ℝ)
    simpa using this
  have hev : ∀ᶠ n in atTop, (5 : ℝ) * (4 / 5 : ℝ) ^ n < ε :=
    ht.eventually (gt_mem_nhds hε)
  filter_upwards [hev] with n hn x hx
  rw [dist_comm]
  exact lt_of_le_of_lt (psi_dist_le n hx) hn

private lemma psi_continuousOn : ContinuousOn psi (Icc 0 1) :=
  psi_tendstoUniformlyOn.continuousOn
    (Frequently.of_forall (fun n => (psiApprox_continuous n).continuousOn))

private lemma psi_mono : MonotoneOn psi (Icc 0 1) := by
  intro x hx y hy hxy
  exact le_of_tendsto_of_tendsto (psi_tendsto hx) (psi_tendsto hy)
    (Eventually.of_forall (fun n => psiApprox_mono n hx hy hxy))

private lemma psi_dyadic (n k : ℕ) (hk : k ≤ 2 ^ n) :
    psi ((k : ℝ) / 2 ^ n) = dyadicLeft n k := by
  have hx : (k : ℝ) / 2 ^ n ∈ Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      exact_mod_cast hk
  have hconst : Tendsto (fun m => psiApprox m ((k : ℝ) / 2 ^ n)) atTop (𝓝 (dyadicLeft n k)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (psiApprox_dyadic n m k hm hk).symm
  exact tendsto_nhds_unique (psi_tendsto hx) hconst

private lemma psi_zero : psi 0 = 0 := by
  simpa [dyadicLeft_zero] using psi_dyadic 0 0 (by norm_num)

private lemma psi_one : psi 1 = 1 := by
  have h := psi_dyadic 0 1 (by norm_num)
  simpa [dyadicLeft, dyadicLen] using h

private lemma psi_strictMono : StrictMonoOn psi (Icc 0 1) := by
  intro x hx y hy hxy
  have hdiff : 0 < y - x := sub_pos.mpr hxy
  have ht : Tendsto (fun n : ℕ => (2 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 : ℝ)
    simpa using this
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hdiff)).exists
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2lt : (2 : ℝ) < (y - x) * (2 : ℝ) ^ n := by
    have h1 : (2 : ℝ) * (1 / 2 : ℝ) ^ n = 2 / (2 : ℝ) ^ n := by
      rw [one_div_pow, div_eq_mul_inv]
      ring
    rw [h1] at hn
    exact (div_lt_iff₀ hpow).mp hn
  set k : ℕ := ⌊x * (2 : ℝ) ^ n⌋₊ + 1
  have hxk : x * (2 : ℝ) ^ n < (k : ℝ) := by
    simpa [k] using Nat.lt_floor_add_one (x * (2 : ℝ) ^ n)
  have hkx : (k : ℝ) ≤ x * (2 : ℝ) ^ n + 1 := by
    have hfl : (⌊x * (2 : ℝ) ^ n⌋₊ : ℝ) ≤ x * (2 : ℝ) ^ n :=
      Nat.floor_le (mul_nonneg hx.1 hpow.le)
    push_cast [k]
    linarith
  have hk1y : (k : ℝ) + 1 < y * (2 : ℝ) ^ n := by linarith
  have hk1_le : k + 1 ≤ 2 ^ n := by
    have hy1 : y * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n := by nlinarith [hy.2]
    have hlt : ((k + 1 : ℕ) : ℝ) < (2 ^ n : ℕ) := by
      push_cast
      linarith
    exact le_of_lt (by exact_mod_cast hlt)
  have hk_le : k ≤ 2 ^ n := by omega
  have ha_mem : (k : ℝ) / (2 : ℝ) ^ n ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_one hpow).mpr (by exact_mod_cast hk_le)⟩
  have hb_mem : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_one hpow).mpr (by exact_mod_cast hk1_le)⟩
  have hxa : x ≤ (k : ℝ) / (2 : ℝ) ^ n := (le_div_iff₀ hpow).mpr hxk.le
  have hby : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ y := by
    rw [div_le_iff₀ hpow]
    push_cast
    exact hk1y.le
  have h1 : psi x ≤ psi ((k : ℝ) / (2 : ℝ) ^ n) := psi_mono hx ha_mem hxa
  have h2 : psi (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ≤ psi y := psi_mono hb_mem hy hby
  rw [psi_dyadic n k hk_le] at h1
  rw [psi_dyadic n (k + 1) hk1_le, dyadicLeft_succ] at h2
  linarith [dyadicLen_pos n k]

/-! ### 3. Hellinger sum and null-image full-measure set `W` -/

private lemma hellinger_sum (n : ℕ) :
    ∑ k ∈ Finset.range (2 ^ n), Real.sqrt ((1 / 2 : ℝ) ^ n * dyadicLen n k) =
      (3 / Real.sqrt 10) ^ n := by
  induction n with
  | zero => simp [dyadicLen]
  | succ n ih =>
    rw [pow_succ', sum_range_two_mul]
    simp_rw [dyadicLen_even, dyadicLen_odd]
    have hterm : ∀ k : ℕ,
        Real.sqrt ((1 / 2 : ℝ) ^ (n + 1) * ((1 / 5 : ℝ) * dyadicLen n k)) +
        Real.sqrt ((1 / 2 : ℝ) ^ (n + 1) * ((4 / 5 : ℝ) * dyadicLen n k)) =
        (3 / Real.sqrt 10) * Real.sqrt ((1 / 2 : ℝ) ^ n * dyadicLen n k) := by
      intro k
      have hpos : 0 ≤ (1 / 2 : ℝ) ^ n * dyadicLen n k :=
        mul_nonneg (by positivity) (dyadicLen_nonneg n k)
      have h1 : (1 / 2 : ℝ) ^ (n + 1) * ((1 / 5 : ℝ) * dyadicLen n k) =
          (1 / 10 : ℝ) * ((1 / 2 : ℝ) ^ n * dyadicLen n k) := by
        rw [pow_succ]; ring
      have h2 : (1 / 2 : ℝ) ^ (n + 1) * ((4 / 5 : ℝ) * dyadicLen n k) =
          (4 / 10 : ℝ) * ((1 / 2 : ℝ) ^ n * dyadicLen n k) := by
        rw [pow_succ]; ring
      rw [h1, h2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 10),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 / 10), ← add_mul]
      congr 1
      have hs10 : Real.sqrt 10 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hs1 : Real.sqrt (1 / 10 : ℝ) = 1 / Real.sqrt 10 := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hs4 : Real.sqrt (4 / 10 : ℝ) = 2 / Real.sqrt 10 := by
        rw [Real.sqrt_div (by norm_num)]
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4]
      rw [hs1, hs4]
      ring
    simp_rw [hterm, ← Finset.mul_sum, ih]
    rw [pow_succ']

private noncomputable def dyadicI (n k : ℕ) : Set ℝ :=
  Icc ((k : ℝ) / 2 ^ n) (((k : ℝ) + 1) / 2 ^ n)

private noncomputable def goodSet (n : ℕ) : Set ℝ :=
  ⋃ k ∈ (Finset.range (2 ^ n)).filter (fun k => dyadicLen n k ≤ (1 / 2 : ℝ) ^ n), dyadicI n k

private lemma unitOpen_subset_dyadicI (n : ℕ) :
    OMA.S_mo_454528.unitOpen ⊆ ⋃ k ∈ Finset.range (2 ^ n), dyadicI n k := by
  intro x hx
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set k : ℕ := ⌊x * (2 : ℝ) ^ n⌋₊
  have hk_lt : k < 2 ^ n := by
    have hlt : x * (2 : ℝ) ^ n < ((2 ^ n : ℕ) : ℝ) := by
      push_cast
      nlinarith [hx.2]
    exact (Nat.floor_lt (mul_nonneg hx.1.le hpow.le)).mpr hlt
  refine mem_biUnion (Finset.mem_range.mpr hk_lt) ?_
  constructor
  · rw [div_le_iff₀ hpow]
    exact Nat.floor_le (mul_nonneg hx.1.le hpow.le)
  · rw [le_div_iff₀ hpow]
    exact (Nat.lt_floor_add_one (x * (2 : ℝ) ^ n)).le

private lemma volume_dyadicI (n k : ℕ) :
    volume (dyadicI n k) = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  rw [dyadicI, Real.volume_Icc]
  congr 1
  rw [one_div_pow]
  ring

private lemma volume_psi_image_dyadicI (n k : ℕ) (hk : k < 2 ^ n) :
    volume (psi '' dyadicI n k) ≤ ENNReal.ofReal (dyadicLen n k) := by
  have hsub : psi '' dyadicI n k ⊆ Icc (dyadicLeft n k) (dyadicLeft n (k + 1)) := by
    rintro y ⟨x, hx, rfl⟩
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hk_le : k ≤ 2 ^ n := hk.le
    have hk1_le : k + 1 ≤ 2 ^ n := hk
    have ha_mem : (k : ℝ) / (2 : ℝ) ^ n ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hpow).mpr (by exact_mod_cast hk_le)⟩
    have hb_mem : (((k : ℝ) + 1) / (2 : ℝ) ^ n) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one hpow).mpr ?_⟩
      have : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hk1_le
      simpa using this
    have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha_mem.1 hx.1, le_trans hx.2 hb_mem.2⟩
    constructor
    · rw [← psi_dyadic n k hk_le]
      exact psi_mono ha_mem hx_mem hx.1
    · have hcast : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n = ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
        push_cast; rfl
      rw [← psi_dyadic n (k + 1) hk1_le, hcast]
      exact psi_mono hx_mem hb_mem hx.2
  calc volume (psi '' dyadicI n k)
      ≤ volume (Icc (dyadicLeft n k) (dyadicLeft n (k + 1))) := measure_mono hsub
    _ = ENNReal.ofReal (dyadicLeft n (k + 1) - dyadicLeft n k) := Real.volume_Icc
    _ = ENNReal.ofReal (dyadicLen n k) := by rw [dyadicLeft_succ]; ring_nf

private lemma volume_psi_goodSet (n : ℕ) :
    volume (psi '' goodSet n) ≤ ENNReal.ofReal ((3 / Real.sqrt 10) ^ n) := by
  let S := (Finset.range (2 ^ n)).filter (fun k => dyadicLen n k ≤ (1 / 2 : ℝ) ^ n)
  have hsub : psi '' goodSet n ⊆ ⋃ k ∈ S, psi '' dyadicI n k := by
    rintro y ⟨x, hx, rfl⟩
    simp only [goodSet, mem_iUnion] at hx ⊢
    rcases hx with ⟨k, hk, hxk⟩
    exact ⟨k, hk, x, hxk, rfl⟩
  calc volume (psi '' goodSet n)
      ≤ volume (⋃ k ∈ S, psi '' dyadicI n k) := measure_mono hsub
    _ ≤ ∑ k ∈ S, volume (psi '' dyadicI n k) := measure_biUnion_finset_le S _
    _ ≤ ∑ k ∈ S, ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) ^ n * dyadicLen n k)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_mem := Finset.mem_filter.mp hk
        have hlt : k < 2 ^ n := Finset.mem_range.mp hk_mem.1
        have hle : dyadicLen n k ≤ (1 / 2 : ℝ) ^ n := hk_mem.2
        have hnn : 0 ≤ dyadicLen n k := dyadicLen_nonneg n k
        calc volume (psi '' dyadicI n k)
            ≤ ENNReal.ofReal (dyadicLen n k) := volume_psi_image_dyadicI n k hlt
          _ ≤ ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) ^ n * dyadicLen n k)) := by
              apply ENNReal.ofReal_le_ofReal
              calc dyadicLen n k
                  = Real.sqrt (dyadicLen n k * dyadicLen n k) := (Real.sqrt_mul_self hnn).symm
                _ ≤ Real.sqrt ((1 / 2 : ℝ) ^ n * dyadicLen n k) := by gcongr
    _ ≤ ∑ k ∈ Finset.range (2 ^ n), ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) ^ n * dyadicLen n k)) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (2 ^ n), Real.sqrt ((1 / 2 : ℝ) ^ n * dyadicLen n k)) :=
        (ENNReal.ofReal_sum_of_nonneg (fun k _ => Real.sqrt_nonneg _)).symm
    _ = ENNReal.ofReal ((3 / Real.sqrt 10) ^ n) := by rw [hellinger_sum]

private lemma volume_diff_goodSet (n : ℕ) :
    volume (OMA.S_mo_454528.unitOpen \ goodSet n) ≤ ENNReal.ofReal ((3 / Real.sqrt 10) ^ n) := by
  let T := (Finset.range (2 ^ n)).filter (fun k => ¬ dyadicLen n k ≤ (1 / 2 : ℝ) ^ n)
  have hsub : OMA.S_mo_454528.unitOpen \ goodSet n ⊆ ⋃ k ∈ T, dyadicI n k := by
    intro x hx
    have hcov := unitOpen_subset_dyadicI n hx.1
    simp only [mem_iUnion] at hcov ⊢
    rcases hcov with ⟨k, hk, hxk⟩
    refine ⟨k, Finset.mem_filter.mpr ⟨hk, ?_⟩, hxk⟩
    intro hle
    apply hx.2
    simp only [goodSet, mem_iUnion]
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hle⟩, hxk⟩
  calc volume (OMA.S_mo_454528.unitOpen \ goodSet n)
      ≤ volume (⋃ k ∈ T, dyadicI n k) := measure_mono hsub
    _ ≤ ∑ k ∈ T, volume (dyadicI n k) := measure_biUnion_finset_le T _
    _ ≤ ∑ k ∈ T, ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) ^ n * dyadicLen n k)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hgt : (1 / 2 : ℝ) ^ n < dyadicLen n k := lt_of_not_ge (Finset.mem_filter.mp hk).2
        rw [volume_dyadicI]
        apply ENNReal.ofReal_le_ofReal
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
        calc (1 / 2 : ℝ) ^ n
            = Real.sqrt ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := (Real.sqrt_mul_self hnn).symm
          _ ≤ Real.sqrt ((1 / 2 : ℝ) ^ n * dyadicLen n k) := by gcongr
    _ ≤ ∑ k ∈ Finset.range (2 ^ n), ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) ^ n * dyadicLen n k)) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (2 ^ n), Real.sqrt ((1 / 2 : ℝ) ^ n * dyadicLen n k)) :=
        (ENNReal.ofReal_sum_of_nonneg (fun k _ => Real.sqrt_nonneg _)).symm
    _ = ENNReal.ofReal ((3 / Real.sqrt 10) ^ n) := by rw [hellinger_sum]

private lemma three_div_sqrt_ten_lt_one : (3 : ℝ) / Real.sqrt 10 < 1 := by
  have hs : (0 : ℝ) < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_one hs]
  have h1 : (3 : ℝ) = Real.sqrt 9 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ### 4. Main construction and theorem -/

private noncomputable def graphS : Set (ℝ × ℝ) :=
  {p | p.1 ∈ OMA.S_mo_454528.unitOpen ∧ p.2 = psi p.1}

private noncomputable def tailW (N : ℕ) : Set ℝ :=
  OMA.S_mo_454528.unitOpen ∩ ⋂ k : ℕ, goodSet (N + k)

private noncomputable def fullW : Set ℝ :=
  ⋃ N : ℕ, tailW N

private lemma graphS_hasShadows : OMA.S_mo_454528.HasShadows graphS := by
  intro a b r hr C hne
  rcases hne with ⟨⟨x₀, y₀⟩, ⟨hx₀_unit, hy₀_eq⟩, hx₀_a, hy₀_b⟩
  dsimp only at hx₀_unit hy₀_eq
  subst hy₀_eq
  have hcontAt : ContinuousAt psi x₀ :=
    psi_continuousOn.continuousAt (Icc_mem_nhds hx₀_unit.1 hx₀_unit.2)
  have hopen1 : IsOpen (OMA.S_mo_454528.unitOpen ∩ Ioo a (a + r)) :=
    isOpen_Ioo.inter isOpen_Ioo
  have hmem1 : OMA.S_mo_454528.unitOpen ∩ Ioo a (a + r) ∈ 𝓝 x₀ :=
    hopen1.mem_nhds ⟨hx₀_unit, hx₀_a⟩
  have hmem2 : psi ⁻¹' Ioo b (b + r) ∈ 𝓝 x₀ :=
    hcontAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hy₀_b)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hmem1 hmem2)
  set δ : ℝ := ε / 2 with hδ_eq
  have hδ : 0 < δ := by positivity
  have hIcc_sub : Icc (x₀ - δ) (x₀ + δ) ⊆
      (OMA.S_mo_454528.unitOpen ∩ Ioo a (a + r)) ∩ psi ⁻¹' Ioo b (b + r) := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hδ_eq, hε]
  have hgraph_mem : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), (x, psi x) ∈ graphS ∩ C := by
    intro x hx
    have h := hIcc_sub hx
    exact ⟨⟨h.1.1, rfl⟩, h.1.2, h.2⟩
  constructor
  · have hsub1 : Icc (x₀ - δ) (x₀ + δ) ⊆ Prod.fst '' (graphS ∩ C) := by
      intro x hx
      exact ⟨(x, psi x), hgraph_mem x hx, rfl⟩
    have hvol : (0 : ℝ≥0∞) < volume (Icc (x₀ - δ) (x₀ + δ)) := by
      rw [Real.volume_Icc, ENNReal.ofReal_pos]
      linarith
    exact lt_of_lt_of_le hvol (measure_mono hsub1)
  · have hIcc_01 : Icc (x₀ - δ) (x₀ + δ) ⊆ Icc (0 : ℝ) 1 := by
      intro x hx
      have h := (hIcc_sub hx).1.1
      exact ⟨h.1.le, h.2.le⟩
    have hivt : Icc (psi (x₀ - δ)) (psi (x₀ + δ)) ⊆ psi '' Icc (x₀ - δ) (x₀ + δ) :=
      intermediate_value_Icc (by linarith) (psi_continuousOn.mono hIcc_01)
    have hsub2 : Icc (psi (x₀ - δ)) (psi (x₀ + δ)) ⊆ Prod.snd '' (graphS ∩ C) := by
      intro y hy
      rcases hivt hy with ⟨x, hx, rfl⟩
      exact ⟨(x, psi x), hgraph_mem x hx, rfl⟩
    have hlt : psi (x₀ - δ) < psi (x₀ + δ) :=
      psi_strictMono (hIcc_01 ⟨le_rfl, by linarith⟩) (hIcc_01 ⟨by linarith, le_rfl⟩) (by linarith)
    have hvol : (0 : ℝ≥0∞) < volume (Icc (psi (x₀ - δ)) (psi (x₀ + δ))) := by
      rw [Real.volume_Icc, ENNReal.ofReal_pos]
      linarith
    exact lt_of_lt_of_le hvol (measure_mono hsub2)

private lemma main_proof :
    ∃ S : Set (ℝ × ℝ), S.Nonempty ∧ S ⊆ OMA.S_mo_454528.unitOpen ×ˢ OMA.S_mo_454528.unitOpen ∧
      IsClosed (Subtype.val ⁻¹' S : Set ↥(OMA.S_mo_454528.unitOpen ×ˢ OMA.S_mo_454528.unitOpen)) ∧
      OMA.S_mo_454528.HasShadows S ∧
      ∃ W : Set ℝ, W ⊆ OMA.S_mo_454528.unitOpen ∧
        volume W = 1 ∧ volume (OMA.S_mo_454528.neighbors S W) = 0 := by
  refine ⟨graphS, ?_, ?_, ?_, graphS_hasShadows, fullW, ?_, ?_, ?_⟩
  · refine ⟨(1 / 2, psi (1 / 2)), ?_, rfl⟩
    constructor <;> norm_num
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only at hx hy
    subst hy
    refine ⟨hx, ?_, ?_⟩
    · rw [← psi_zero]
      exact psi_strictMono ⟨le_rfl, by norm_num⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
    · rw [← psi_one]
      exact psi_strictMono ⟨hx.1.le, hx.2.le⟩ ⟨by norm_num, le_rfl⟩ hx.2
  · have hEq : (Subtype.val ⁻¹' graphS : Set ↥(OMA.S_mo_454528.unitOpen ×ˢ OMA.S_mo_454528.unitOpen)) =
        {q | q.1.2 = psi q.1.1} := by
      ext q
      simp [graphS, q.2.1]
    rw [hEq]
    have h1 : Continuous (fun q : ↥(OMA.S_mo_454528.unitOpen ×ˢ OMA.S_mo_454528.unitOpen) => q.1.2) :=
      continuous_snd.comp continuous_subtype_val
    have h2 : Continuous (fun q : ↥(OMA.S_mo_454528.unitOpen ×ˢ OMA.S_mo_454528.unitOpen) => psi q.1.1) :=
      psi_continuousOn.comp_continuous (continuous_fst.comp continuous_subtype_val)
        (fun q => ⟨q.2.1.1.le, q.2.1.2.le⟩)
    exact isClosed_eq h1 h2
  · intro x hx
    simp only [fullW, tailW, mem_iUnion] at hx
    rcases hx with ⟨N, hN, _⟩
    exact hN
  · -- volume fullW = 1
    set c : ℝ≥0∞ := ENNReal.ofReal (3 / Real.sqrt 10)
    have hc_lt : c < 1 := ENNReal.ofReal_lt_one.mpr three_div_sqrt_ten_lt_one
    have hdiff_le : ∀ N : ℕ, volume (OMA.S_mo_454528.unitOpen \ fullW) ≤ c ^ N * (1 - c)⁻¹ := by
      intro N
      have hsub1 : OMA.S_mo_454528.unitOpen \ fullW ⊆
          ⋃ k : ℕ, (OMA.S_mo_454528.unitOpen \ goodSet (N + k)) := by
        intro x hx
        by_contra hnot
        simp only [mem_iUnion, not_exists, Set.mem_sdiff, not_and, not_not] at hnot
        apply hx.2
        simp only [fullW, tailW, mem_iUnion, mem_inter_iff, mem_iInter]
        exact ⟨N, hx.1, fun k => hnot k hx.1⟩
      calc volume (OMA.S_mo_454528.unitOpen \ fullW)
          ≤ volume (⋃ k : ℕ, (OMA.S_mo_454528.unitOpen \ goodSet (N + k))) := measure_mono hsub1
        _ ≤ ∑' k : ℕ, volume (OMA.S_mo_454528.unitOpen \ goodSet (N + k)) := measure_iUnion_le _
        _ ≤ ∑' k : ℕ, c ^ (N + k) := by
            refine ENNReal.tsum_le_tsum fun k => ?_
            have hpow : c ^ (N + k) = ENNReal.ofReal ((3 / Real.sqrt 10) ^ (N + k)) :=
              (ENNReal.ofReal_pow (by positivity) (N + k)).symm
            rw [hpow]
            exact volume_diff_goodSet (N + k)
        _ = c ^ N * ∑' k : ℕ, c ^ k := by
            simp_rw [pow_add]
            exact ENNReal.tsum_mul_left
        _ = c ^ N * (1 - c)⁻¹ := by rw [ENNReal.tsum_geometric]
    have htend : Tendsto (fun N : ℕ => c ^ N * (1 - c)⁻¹) atTop (𝓝 0) := by
      have h0 : Tendsto (fun N : ℕ => c ^ N) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc_lt
      have hne : (1 - c)⁻¹ ≠ ⊤ :=
        ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hc_lt).ne'
      have := ENNReal.Tendsto.mul_const h0 (Or.inr hne)
      simpa using this
    have hdiff_zero : volume (OMA.S_mo_454528.unitOpen \ fullW) = 0 :=
      le_antisymm (ge_of_tendsto htend (Eventually.of_forall hdiff_le)) bot_le
    have hW_sub : fullW ⊆ OMA.S_mo_454528.unitOpen := by
      intro x hx
      simp only [fullW, tailW, mem_iUnion] at hx
      rcases hx with ⟨N, hN, _⟩
      exact hN
    have hvol_unit : volume OMA.S_mo_454528.unitOpen = 1 := by
      simp [OMA.S_mo_454528.unitOpen, Real.volume_Ioo]
    apply le_antisymm
    · calc volume fullW ≤ volume OMA.S_mo_454528.unitOpen := measure_mono hW_sub
        _ = 1 := hvol_unit
    · have hunion : OMA.S_mo_454528.unitOpen ⊆ fullW ∪ (OMA.S_mo_454528.unitOpen \ fullW) := by
        intro x hx
        by_cases hxW : x ∈ fullW
        · exact Or.inl hxW
        · exact Or.inr ⟨hx, hxW⟩
      calc (1 : ℝ≥0∞) = volume OMA.S_mo_454528.unitOpen := hvol_unit.symm
        _ ≤ volume (fullW ∪ (OMA.S_mo_454528.unitOpen \ fullW)) := measure_mono hunion
        _ ≤ volume fullW + volume (OMA.S_mo_454528.unitOpen \ fullW) := measure_union_le _ _
        _ = volume fullW := by rw [hdiff_zero, add_zero]
  · -- volume (neighbors graphS fullW) = 0
    have hneigh : OMA.S_mo_454528.neighbors graphS fullW ⊆ ⋃ N : ℕ, psi '' tailW N := by
      rintro y ⟨x, hx, ⟨_, hy⟩⟩
      dsimp only at hy
      subst hy
      simp only [fullW, mem_iUnion] at hx ⊢
      rcases hx with ⟨N, hN⟩
      exact ⟨N, x, hN, rfl⟩
    refine measure_mono_null hneigh (measure_iUnion_null fun N => ?_)
    set c : ℝ≥0∞ := ENNReal.ofReal (3 / Real.sqrt 10)
    have hc_lt : c < 1 := ENNReal.ofReal_lt_one.mpr three_div_sqrt_ten_lt_one
    have hle : ∀ k : ℕ, volume (psi '' tailW N) ≤ c ^ (N + k) := by
      intro k
      have hsub : tailW N ⊆ goodSet (N + k) := fun x hx => (mem_iInter.mp hx.2) k
      calc volume (psi '' tailW N)
          ≤ volume (psi '' goodSet (N + k)) := measure_mono (image_mono hsub)
        _ ≤ ENNReal.ofReal ((3 / Real.sqrt 10) ^ (N + k)) := volume_psi_goodSet (N + k)
        _ = c ^ (N + k) := ENNReal.ofReal_pow (by positivity) (N + k)
    have htend : Tendsto (fun k : ℕ => c ^ (N + k)) atTop (𝓝 0) :=
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc_lt).comp
        ((tendsto_add_atTop_nat N).congr fun k => add_comm k N)
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) bot_le

end OMA.P_mo_454528

theorem OMA.solution : type_of% @OMA.S_mo_454528.main :=
  OMA.P_mo_454528.main_proof
