import OMAStatements.S_mo_307803
import Mathlib

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace OMA.S_mo_307803_Proof

private noncomputable def ramp (a : ℕ → ℕ) (k : ℕ) (s : ℝ) : ℝ :=
  max 0 (min 1 ((s - (a k : ℝ)) / ((a (k + 1) : ℝ) - (a k : ℝ))))

private lemma ramp_nonneg (a : ℕ → ℕ) (k : ℕ) (s : ℝ) : 0 ≤ ramp a k s :=
  le_max_left _ _

private lemma ramp_le_one (a : ℕ → ℕ) (k : ℕ) (s : ℝ) : ramp a k s ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private lemma ramp_eq_zero_of_le {a : ℕ → ℕ} {k : ℕ} (ha : a k < a (k + 1)) {s : ℝ}
    (hs : s ≤ (a k : ℝ)) : ramp a k s = 0 := by
  have hden : (0 : ℝ) < (a (k + 1) : ℝ) - (a k : ℝ) := by
    have : (a k : ℝ) < (a (k + 1) : ℝ) := Nat.cast_lt.mpr ha
    linarith
  have hdiv : (s - (a k : ℝ)) / ((a (k + 1) : ℝ) - (a k : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  unfold ramp
  have hmin : min 1 ((s - (a k : ℝ)) / ((a (k + 1) : ℝ) - (a k : ℝ))) ≤ 0 :=
    le_trans (min_le_right _ _) hdiv
  exact max_eq_left hmin

private lemma ramp_eq_one_of_le {a : ℕ → ℕ} {k : ℕ} (ha : a k < a (k + 1)) {s : ℝ}
    (hs : (a (k + 1) : ℝ) ≤ s) : ramp a k s = 1 := by
  have hden : (0 : ℝ) < (a (k + 1) : ℝ) - (a k : ℝ) := by
    have : (a k : ℝ) < (a (k + 1) : ℝ) := Nat.cast_lt.mpr ha
    linarith
  have hdiv : 1 ≤ (s - (a k : ℝ)) / ((a (k + 1) : ℝ) - (a k : ℝ)) := by
    rw [le_div_iff₀ hden]
    linarith
  unfold ramp
  rw [min_eq_left hdiv]
  norm_num

private lemma ramp_continuous (a : ℕ → ℕ) (k : ℕ) : Continuous (ramp a k) := by
  unfold ramp
  fun_prop

private lemma ramp_monotone {a : ℕ → ℕ} {k : ℕ} (ha : a k < a (k + 1)) :
    Monotone (ramp a k) := by
  intro s t hst
  have hden : (0 : ℝ) < (a (k + 1) : ℝ) - (a k : ℝ) := by
    have : (a k : ℝ) < (a (k + 1) : ℝ) := Nat.cast_lt.mpr ha
    linarith
  unfold ramp
  apply max_le_max_left
  apply min_le_min_left
  exact div_le_div_of_nonneg_right (by linarith) hden.le

private noncomputable def theta (a : ℕ → ℕ) (s : ℝ) : ℝ :=
  1 + ∑' k : ℕ, (2 : ℝ) ^ k * ramp a k s

private lemma theta_eq_sum {a : ℕ → ℕ} (ha : StrictMono a) (m : ℕ) {s : ℝ}
    (hs : s ≤ (a m : ℝ)) :
    theta a s = 1 + ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * ramp a k s := by
  unfold theta
  congr 1
  refine tsum_eq_sum fun k hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  have hle : s ≤ (a k : ℝ) := hs.trans (Nat.cast_le.mpr (ha.monotone hk))
  rw [ramp_eq_zero_of_le (ha (Nat.lt_succ_self k)) hle, mul_zero]

private lemma exists_le_strictMono {a : ℕ → ℕ} (ha : StrictMono a) (s : ℝ) :
    ∃ m : ℕ, s < (a m : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt s
  refine ⟨n, hn.trans_le ?_⟩
  exact Nat.cast_le.mpr (ha.id_le n)

private lemma one_le_theta {a : ℕ → ℕ} (ha : StrictMono a) (s : ℝ) : 1 ≤ theta a s := by
  obtain ⟨m, hm⟩ := exists_le_strictMono ha s
  rw [theta_eq_sum ha m hm.le]
  have hsum : 0 ≤ ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * ramp a k s :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (ramp_nonneg a k s)
  linarith

private lemma theta_continuous {a : ℕ → ℕ} (ha : StrictMono a) : Continuous (theta a) := by
  rw [continuous_iff_continuousAt]
  intro s
  obtain ⟨m, hm⟩ := exists_le_strictMono ha s
  have hcont : Continuous (fun x : ℝ => 1 + ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * ramp a k x) := by
    refine continuous_const.add (continuous_finsetSum _ fun k _ => ?_)
    exact continuous_const.mul (ramp_continuous a k)
  refine hcont.continuousAt.congr ?_
  filter_upwards [gt_mem_nhds hm] with x hx
  exact (theta_eq_sum ha m (le_of_lt hx)).symm

private lemma theta_monotone {a : ℕ → ℕ} (ha : StrictMono a) : Monotone (theta a) := by
  intro s t hst
  obtain ⟨m, hm⟩ := exists_le_strictMono ha t
  rw [theta_eq_sum ha m (hst.trans hm.le), theta_eq_sum ha m hm.le]
  gcongr with k _
  exact ramp_monotone (ha (Nat.lt_succ_self k)) hst

private lemma one_add_sum_two_pow (m : ℕ) :
    1 + ∑ k ∈ Finset.range m, (2 : ℝ) ^ k = (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    linarith [pow_succ (2 : ℝ) m]

private lemma theta_at {a : ℕ → ℕ} (ha : StrictMono a) (m : ℕ) :
    theta a (a m : ℝ) = (2 : ℝ) ^ m := by
  rw [theta_eq_sum ha m le_rfl]
  have h1 : ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * ramp a k (a m : ℝ) =
      ∑ k ∈ Finset.range m, (2 : ℝ) ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hle : (a (k + 1) : ℝ) ≤ (a m : ℝ) := Nat.cast_le.mpr (ha.monotone hk)
    rw [ramp_eq_one_of_le (ha (Nat.lt_succ_self k)) hle, mul_one]
  rw [h1, one_add_sum_two_pow]

private lemma theta_tendsto_atTop {a : ℕ → ℕ} (ha : StrictMono a) :
    Tendsto (theta a) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨m, hm⟩ : ∃ m : ℕ, M ≤ (2 : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := exists_nat_gt M
    refine ⟨m, hm.le.trans ?_⟩
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  refine ⟨(a m : ℝ), fun t ht => ?_⟩
  calc M ≤ (2 : ℝ) ^ m := hm
    _ = theta a (a m : ℝ) := (theta_at ha m).symm
    _ ≤ theta a t := theta_monotone ha ht

private noncomputable def Phi0 (a : ℕ → ℕ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, theta a s

private noncomputable def Psi (a : ℕ → ℕ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.sqrt (theta a s)

private lemma Phi0_continuous {a : ℕ → ℕ} (ha : StrictMono a) : Continuous (Phi0 a) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hderiv : HasDerivAt (Phi0 a) (theta a t) t :=
    intervalIntegral.integral_hasDerivAt_right ((theta_continuous ha).intervalIntegrable 0 t)
      ((theta_continuous ha).stronglyMeasurableAtFilter volume (𝓝 t))
      (theta_continuous ha).continuousAt
  exact hderiv.differentiableAt.continuousAt

private lemma Psi_nonneg (a : ℕ → ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Psi a t := by
  unfold Psi
  exact intervalIntegral.integral_nonneg ht fun s _ => Real.sqrt_nonneg _

private lemma Psi_hasDerivAt {a : ℕ → ℕ} (ha : StrictMono a) (t : ℝ) :
    HasDerivAt (Psi a) (Real.sqrt (theta a t)) t := by
  have hcont : Continuous (fun s => Real.sqrt (theta a s)) :=
    Real.continuous_sqrt.comp (theta_continuous ha)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

private lemma Psi_contDiff {a : ℕ → ℕ} (ha : StrictMono a) : ContDiff ℝ 1 (Psi a) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (Psi_hasDerivAt ha t).differentiableAt, ?_⟩
  have hderiv : deriv (Psi a) = fun t => Real.sqrt (theta a t) := by
    ext t
    exact (Psi_hasDerivAt ha t).deriv
  rw [hderiv]
  exact Real.continuous_sqrt.comp (theta_continuous ha)

private lemma Psi_strictMono {a : ℕ → ℕ} (ha : StrictMono a) : StrictMono (Psi a) := by
  have hcont : Continuous (fun s => Real.sqrt (theta a s)) :=
    Real.continuous_sqrt.comp (theta_continuous ha)
  intro s t hst
  have hdiff : Psi a t - Psi a s = ∫ u in s..t, Real.sqrt (theta a u) := by
    unfold Psi
    rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s t)]
  have hlb : t - s ≤ ∫ u in s..t, Real.sqrt (theta a u) := by
    have h1 : ∫ u in s..t, (1 : ℝ) ≤ ∫ u in s..t, Real.sqrt (theta a u) := by
      refine intervalIntegral.integral_mono_on hst.le
        (continuous_const.intervalIntegrable s t) (hcont.intervalIntegrable s t) fun u _ => ?_
      exact Real.one_le_sqrt.mpr (one_le_theta ha u)
    simpa using h1
  linarith

private lemma Psi_convexOn {a : ℕ → ℕ} (ha : StrictMono a) : ConvexOn ℝ (Set.Ici 0) (Psi a) := by
  have hdiff : Differentiable ℝ (Psi a) := fun t => (Psi_hasDerivAt ha t).differentiableAt
  have hmono : Monotone (deriv (Psi a)) := by
    intro s t hst
    rw [(Psi_hasDerivAt ha s).deriv, (Psi_hasDerivAt ha t).deriv]
    exact Real.sqrt_le_sqrt (theta_monotone ha hst)
  exact (hmono.monotoneOn _).convexOn_of_deriv (convex_Ici 0)
    hdiff.continuous.continuousOn hdiff.differentiableOn

private lemma Psi_superlinear {a : ℕ → ℕ} (ha : StrictMono a) :
    Tendsto (fun t => Psi a t / t) atTop atTop := by
  have hcont : Continuous (fun s => Real.sqrt (theta a s)) :=
    Real.continuous_sqrt.comp (theta_continuous ha)
  rw [tendsto_atTop_atTop]
  intro M
  let B : ℝ := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hθ := (tendsto_atTop_atTop.mp (theta_tendsto_atTop ha)) ((2 * B) ^ 2)
  obtain ⟨t0, ht0⟩ := hθ
  refine ⟨max (2 * t0) 2, fun t ht => ?_⟩
  have ht_pos : 0 < t := by linarith [le_max_right (2 * t0) 2]
  have ht2_ge : t0 ≤ t / 2 := by linarith [le_max_left (2 * t0) 2]
  have hsplit : Psi a t = (∫ s in (0 : ℝ)..(t / 2), Real.sqrt (theta a s)) +
      ∫ s in (t / 2)..t, Real.sqrt (theta a s) := by
    unfold Psi
    exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 (t / 2)) (hcont.intervalIntegrable (t / 2) t)).symm
  have hpart1 : 0 ≤ ∫ s in (0 : ℝ)..(t / 2), Real.sqrt (theta a s) :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => Real.sqrt_nonneg _
  have hpart2 : B * t ≤ ∫ s in (t / 2)..t, Real.sqrt (theta a s) := by
    have hconst : ∫ s in (t / 2)..t, (2 * B) ≤ ∫ s in (t / 2)..t, Real.sqrt (theta a s) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (continuous_const.intervalIntegrable _ _) (hcont.intervalIntegrable _ _) fun s hs => ?_
      have hts : (2 * B) ^ 2 ≤ theta a s := ht0 s (ht2_ge.trans hs.1)
      calc 2 * B = Real.sqrt ((2 * B) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (theta a s) := Real.sqrt_le_sqrt hts
    have hval : ∫ s in (t / 2)..t, (2 * B) = B * t := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  rw [le_div_iff₀ ht_pos]
  have hMt : M * t ≤ B * t := mul_le_mul_of_nonneg_right (le_max_left M 1) ht_pos.le
  linarith

private lemma t_le_Phi0 {a : ℕ → ℕ} (ha : StrictMono a) {t : ℝ} (ht : 0 ≤ t) :
    t ≤ Phi0 a t := by
  have h1 : ∫ s in (0 : ℝ)..t, (1 : ℝ) ≤ ∫ s in (0 : ℝ)..t, theta a s :=
    intervalIntegral.integral_mono_on ht (continuous_const.intervalIntegrable 0 t)
      ((theta_continuous ha).intervalIntegrable 0 t) fun s _ => one_le_theta ha s
  simpa [Phi0] using h1

private lemma Psi_le_Phi0 {a : ℕ → ℕ} (ha : StrictMono a) {t : ℝ} (ht : 0 ≤ t) :
    Psi a t ≤ Phi0 a t := by
  have hcont : Continuous (fun s => Real.sqrt (theta a s)) :=
    Real.continuous_sqrt.comp (theta_continuous ha)
  refine intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 0 t)
    ((theta_continuous ha).intervalIntegrable 0 t) fun s _ => ?_
  have h1 : 1 ≤ theta a s := one_le_theta ha s
  calc Real.sqrt (theta a s) ≤ Real.sqrt (theta a s * theta a s) := by
        apply Real.sqrt_le_sqrt
        nlinarith
    _ = theta a s := Real.sqrt_mul_self (by linarith)

private lemma Psi_le_mul_of_le {a : ℕ → ℕ} (ha : StrictMono a) {t T : ℝ}
    (ht : 0 ≤ t) (hT : t ≤ T) : Psi a t ≤ Real.sqrt (theta a T) * t := by
  have hcont : Continuous (fun s => Real.sqrt (theta a s)) :=
    Real.continuous_sqrt.comp (theta_continuous ha)
  have hle : ∫ s in (0 : ℝ)..t, Real.sqrt (theta a s) ≤
      ∫ s in (0 : ℝ)..t, Real.sqrt (theta a T) := by
    refine intervalIntegral.integral_mono_on ht (hcont.intervalIntegrable 0 t)
      (continuous_const.intervalIntegrable 0 t) fun s hs => ?_
    exact Real.sqrt_le_sqrt (theta_monotone ha (hs.2.trans hT))
  simpa [Psi, mul_comm] using hle

private lemma Psi_little_o_Phi0 {a : ℕ → ℕ} (ha : StrictMono a) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → Psi a t ≤ ε * Phi0 a t := by
  have hcont : Continuous (fun s => Real.sqrt (theta a s)) :=
    Real.continuous_sqrt.comp (theta_continuous ha)
  have hθ := (tendsto_atTop_atTop.mp (theta_tendsto_atTop ha)) ((2 / ε) ^ 2)
  obtain ⟨t1, ht1⟩ := hθ
  let t0 : ℝ := max t1 1
  have ht0_pos : 0 ≤ t0 := by positivity
  let T : ℝ := max t0 (2 * Psi a t0 / ε)
  refine ⟨T, le_trans ht0_pos (le_max_left _ _), fun t ht => ?_⟩
  have ht0_le_t : t0 ≤ t := le_trans (le_max_left _ _) ht
  have hsplit : Psi a t = Psi a t0 + ∫ s in t0..t, Real.sqrt (theta a s) := by
    unfold Psi
    exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 t0) (hcont.intervalIntegrable t0 t)).symm
  have hpart1 : Psi a t0 ≤ (ε / 2) * Phi0 a t := by
    have hT2 : 2 * Psi a t0 / ε ≤ t := le_trans (le_max_right _ _) ht
    have hPsi_le : Psi a t0 ≤ (ε / 2) * t := by
      have : 2 * Psi a t0 ≤ t * ε := (div_le_iff₀ hε).mp hT2
      linarith
    exact hPsi_le.trans (mul_le_mul_of_nonneg_left (t_le_Phi0 ha (ht0_pos.trans ht0_le_t)) (by linarith))
  have hpart2 : ∫ s in t0..t, Real.sqrt (theta a s) ≤ (ε / 2) * Phi0 a t := by
    have hint1 : ∫ s in t0..t, Real.sqrt (theta a s) ≤
        ∫ s in t0..t, (ε / 2) * theta a s := by
      refine intervalIntegral.integral_mono_on ht0_le_t
        (hcont.intervalIntegrable t0 t)
        ((continuous_const.mul (theta_continuous ha)).intervalIntegrable t0 t) fun s hs => ?_
      have hs1 : t1 ≤ s := le_trans (le_max_left _ _) hs.1
      have hts : (2 / ε) ^ 2 ≤ theta a s := ht1 s hs1
      have hsq : 2 / ε ≤ Real.sqrt (theta a s) := by
        calc 2 / ε = Real.sqrt ((2 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (theta a s) := Real.sqrt_le_sqrt hts
      have hsq_pos : 0 < Real.sqrt (theta a s) := lt_of_lt_of_le (by positivity) hsq
      have hmul : Real.sqrt (theta a s) * Real.sqrt (theta a s) = theta a s :=
        Real.mul_self_sqrt (by linarith [one_le_theta ha s])
      have h1 : (2 / ε) * Real.sqrt (theta a s) ≤ theta a s := by
        calc (2 / ε) * Real.sqrt (theta a s)
            ≤ Real.sqrt (theta a s) * Real.sqrt (theta a s) :=
              mul_le_mul_of_nonneg_right hsq hsq_pos.le
          _ = theta a s := hmul
      have h2 : 2 * Real.sqrt (theta a s) ≤ ε * theta a s := by
        have := mul_le_mul_of_nonneg_left h1 hε.le
        field_simp at this
        linarith
      linarith
    have hint2 : ∫ s in t0..t, (ε / 2) * theta a s = (ε / 2) * ∫ s in t0..t, theta a s :=
      intervalIntegral.integral_const_mul _ _
    have hint3 : ∫ s in t0..t, theta a s ≤ Phi0 a t := by
      have hPhi_split : Phi0 a t = (∫ s in (0 : ℝ)..t0, theta a s) + ∫ s in t0..t, theta a s := by
        unfold Phi0
        exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((theta_continuous ha).intervalIntegrable 0 t0)
          ((theta_continuous ha).intervalIntegrable t0 t)).symm
      have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t0, theta a s :=
        intervalIntegral.integral_nonneg ht0_pos fun s _ => by linarith [one_le_theta ha s]
      linarith
    calc ∫ s in t0..t, Real.sqrt (theta a s)
        ≤ (ε / 2) * ∫ s in t0..t, theta a s := by linarith
      _ ≤ (ε / 2) * Phi0 a t := mul_le_mul_of_nonneg_left hint3 (by linarith)
  linarith

private lemma Phi0_le_tsum {a : ℕ → ℕ} (ha : StrictMono a) {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (Phi0 a t) ≤ ENNReal.ofReal t +
      ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ k) *
        (Set.Ici (a k : ℝ)).indicator (fun x => ENNReal.ofReal x) t := by
  obtain ⟨m, hm⟩ := exists_le_strictMono ha t
  have hPhi_eq : Phi0 a t =
      t + ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * ∫ s in (0 : ℝ)..t, ramp a k s := by
    unfold Phi0
    have hcongr : ∫ s in (0 : ℝ)..t, theta a s =
        ∫ s in (0 : ℝ)..t, (1 + ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * ramp a k s) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ht] at hs
      exact theta_eq_sum ha m (hs.2.trans hm.le)
    rw [hcongr]
    have hadd : ∫ s in (0 : ℝ)..t, (1 + ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * ramp a k s) =
        (∫ _ in (0 : ℝ)..t, (1 : ℝ)) +
        ∫ s in (0 : ℝ)..t, (∑ k ∈ Finset.range m, (2 : ℝ) ^ k * ramp a k s) :=
      intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 t)
        ((continuous_finsetSum _ fun k _ => continuous_const.mul (ramp_continuous a k)).intervalIntegrable 0 t)
    rw [hadd]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    congr 1
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
    · intro k _
      exact (continuous_const.mul (ramp_continuous a k)).intervalIntegrable 0 t
  rw [hPhi_eq]
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range m, (2 : ℝ) ^ k * ∫ s in (0 : ℝ)..t, ramp a k s :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg ht fun s _ => ramp_nonneg a k s)
  rw [ENNReal.ofReal_add ht hsum_nonneg]
  gcongr
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg ht fun s _ => ramp_nonneg a k s))]
  refine (Finset.sum_le_sum fun k _ => ?_).trans (ENNReal.sum_le_tsum (Finset.range m))
  rw [ENNReal.ofReal_mul (by positivity)]
  gcongr
  by_cases htk : (a k : ℝ) ≤ t
  · rw [Set.indicator_of_mem (show t ∈ Set.Ici (a k : ℝ) from htk)]
    apply ENNReal.ofReal_le_ofReal
    have hle : ∫ s in (0 : ℝ)..t, ramp a k s ≤ ∫ s in (0 : ℝ)..t, (1 : ℝ) :=
      intervalIntegral.integral_mono_on ht ((ramp_continuous a k).intervalIntegrable 0 t)
        (continuous_const.intervalIntegrable 0 t) fun s _ => ramp_le_one a k s
    simpa using hle
  · rw [Set.indicator_of_notMem (show t ∉ Set.Ici (a k : ℝ) from htk)]
    have hzero : ∫ s in (0 : ℝ)..t, ramp a k s = 0 := by
      have hcongr : ∫ s in (0 : ℝ)..t, ramp a k s = ∫ s in (0 : ℝ)..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le ht] at hs
        exact ramp_eq_zero_of_le (ha (Nat.lt_succ_self k)) (hs.2.trans (le_of_not_ge htk))
      simpa using hcongr
    simp [hzero]

private lemma tsum_half_succ :
    (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * ENNReal.ofReal ((1 / 4 : ℝ) ^ (k + 1))) ≤ 1 := by
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have hterm : ∀ k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) * ENNReal.ofReal ((1 / 4 : ℝ) ^ (k + 1)) =
      ((2 : ℝ≥0∞)⁻¹ ^ k) * (2 : ℝ≥0∞)⁻¹ := by
    intro k
    rw [← ENNReal.ofReal_mul (by positivity)]
    have h1 : (2 : ℝ) ^ (k + 1) * (1 / 4 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := by
      rw [← mul_pow, pow_succ]
      ring
    rw [h1, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), hhalf]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    rw [ENNReal.sub_eq_of_eq_add (by norm_num)]
    exact ENNReal.inv_two_add_inv_two.symm
  rw [hsub]
  have hne0 : (2 : ℝ≥0∞)⁻¹ ≠ 0 := by norm_num
  have hnetop : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by norm_num
  rw [ENNReal.inv_mul_cancel hne0 hnetop]

private lemma main_proof :
    ∀ (Ω ι : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
      (f : ι → Ω → ℝ),
      MeasureTheory.UniformIntegrable f 1 μ →
      ∃ Φ : ℝ → ℝ,
        (∀ t, 0 ≤ t → 0 ≤ Φ t) ∧
        StrictMonoOn Φ (Set.Ici 0) ∧
        ConvexOn ℝ (Set.Ici 0) Φ ∧
        ContDiff ℝ 1 Φ ∧
        Filter.Tendsto (fun t => Φ t / t) Filter.atTop Filter.atTop ∧
        MeasureTheory.UniformIntegrable (fun i ω => Φ |f i ω|) 1 μ := by
  intro Ω ι _ μ f hf
  obtain ⟨C, hC⟩ := hf.2.2
  let g : ι → Ω → ℝ := fun i => (hf.1 i).mk (f i)
  have hg_meas : ∀ i, Measurable (g i) := fun i => (hf.1 i).stronglyMeasurable_mk.measurable
  have hfg : ∀ i, f i =ᵐ[μ] g i := fun i => (hf.1 i).ae_eq_mk
  have hg_norm : ∀ i, ∫⁻ ω, ‖g i ω‖ₑ ∂μ ≤ C := by
    intro i
    have h1 := hC i
    rw [eLpNorm_one_eq_lintegral_enorm] at h1
    have heq : ∫⁻ ω, ‖g i ω‖ₑ ∂μ = ∫⁻ ω, ‖f i ω‖ₑ ∂μ :=
      lintegral_congr_ae ((hfg i).symm.mono fun ω hω => by dsimp only; rw [hω])
    rw [heq]
    exact h1
  have hδ : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ i s, MeasurableSet s → μ s ≤ ENNReal.ofReal δ →
      eLpNorm (s.indicator (f i)) 1 μ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := fun k => by
    obtain ⟨δ, h1, h2⟩ := hf.2.1 (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ k)
    exact ⟨δ, h1, h2⟩
  choose δ hδ_pos hδ_le using hδ
  let a : ℕ → ℕ := Nat.rec 0 (fun k ak => max (ak + 1) (Nat.ceil ((C : ℝ) / δ (k + 1)) + 1))
  have ha_zero : a 0 = 0 := rfl
  have ha_succ : ∀ k, a (k + 1) = max (a k + 1) (Nat.ceil ((C : ℝ) / δ (k + 1)) + 1) := fun _ => rfl
  have ha_strict : StrictMono a := strictMono_nat_of_lt_succ fun k => by
    rw [ha_succ]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have htail : ∀ k : ℕ, ∀ i : ι,
      ∫⁻ ω in {ω | (a (k + 1) : ℝ) ≤ |g i ω|}, ‖g i ω‖ₑ ∂μ ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (k + 1)) := by
    intro k i
    let s : Set Ω := {ω | (a (k + 1) : ℝ) ≤ |g i ω|}
    have hs_meas : MeasurableSet s :=
      measurableSet_le measurable_const (hg_meas i).abs
    have ha_pos : (0 : ℝ) < (a (k + 1) : ℝ) := by
      have : 0 < a (k + 1) := lt_of_le_of_lt (Nat.zero_le _) (ha_strict (Nat.succ_pos k))
      exact Nat.cast_pos.mpr this
    have hmarkov : μ s ≤ ENNReal.ofReal (δ (k + 1)) := by
      have hmul : ENNReal.ofReal (a (k + 1) : ℝ) * μ s ≤ ∫⁻ ω, ‖g i ω‖ₑ ∂μ := by
        have hsub : s ⊆ {ω | ENNReal.ofReal (a (k + 1) : ℝ) ≤ ‖g i ω‖ₑ} := by
          intro ω hω
          show ENNReal.ofReal (a (k + 1) : ℝ) ≤ ‖g i ω‖ₑ
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal hω
        calc ENNReal.ofReal (a (k + 1) : ℝ) * μ s
            ≤ ENNReal.ofReal (a (k + 1) : ℝ) * μ {ω | ENNReal.ofReal (a (k + 1) : ℝ) ≤ ‖g i ω‖ₑ} := by
              gcongr
          _ ≤ ∫⁻ ω, ‖g i ω‖ₑ ∂μ :=
              mul_meas_ge_le_lintegral₀ ((hg_meas i).enorm.aemeasurable) _
      have hleC : ENNReal.ofReal (a (k + 1) : ℝ) * μ s ≤ ENNReal.ofReal (C : ℝ) := by
        simpa [ENNReal.ofReal_coe_nnreal] using hmul.trans (hg_norm i)
      have ha_ge : (C : ℝ) / δ (k + 1) ≤ (a (k + 1) : ℝ) := by
        have h1 : Nat.ceil ((C : ℝ) / δ (k + 1)) ≤ a (k + 1) := by
          rw [ha_succ]
          exact le_trans (Nat.le_succ _) (le_max_right _ _)
        exact (Nat.le_ceil _).trans (Nat.cast_le.mpr h1)
      have hC_le : (C : ℝ) ≤ (a (k + 1) : ℝ) * δ (k + 1) := by
        rwa [div_le_iff₀ (hδ_pos (k + 1))] at ha_ge
      have hle_prod : ENNReal.ofReal (a (k + 1) : ℝ) * μ s ≤
          ENNReal.ofReal (a (k + 1) : ℝ) * ENNReal.ofReal (δ (k + 1)) := by
        rw [← ENNReal.ofReal_mul ha_pos.le]
        exact hleC.trans (ENNReal.ofReal_le_ofReal hC_le)
      have hne0 : ENNReal.ofReal (a (k + 1) : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr ha_pos).ne'
      have hnetop : ENNReal.ofReal (a (k + 1) : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
      exact (ENNReal.mul_le_mul_iff_right hne0 hnetop).mp hle_prod
    have hbound := hδ_le (k + 1) i s hs_meas hmarkov
    rw [eLpNorm_one_eq_lintegral_enorm] at hbound
    have heq : ∫⁻ ω in s, ‖g i ω‖ₑ ∂μ = ∫⁻ ω, ‖s.indicator (f i) ω‖ₑ ∂μ := by
      rw [← lintegral_indicator hs_meas]
      refine lintegral_congr_ae ((hfg i).mono fun ω hω => ?_)
      by_cases hωs : ω ∈ s <;> simp [hωs, hω]
    rw [heq]
    exact hbound
  have hPhi0_bound : ∀ i : ι, ∫⁻ ω, ENNReal.ofReal (Phi0 a |g i ω|) ∂μ ≤ (2 * C + 1 : ℝ≥0) := by
    intro i
    let S : ℕ → Set Ω := fun k => {ω | (Nat.cast (a k) : ℝ) ≤ |g i ω|}
    have hpt : ∀ ω, ENNReal.ofReal (Phi0 a |g i ω|) ≤ ‖g i ω‖ₑ +
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ k) * (S k).indicator (fun ω => ‖g i ω‖ₑ) ω := by
      intro ω
      have h1 := Phi0_le_tsum ha_strict (abs_nonneg (g i ω))
      refine h1.trans (le_of_eq ?_)
      congr 1
      · simp [Real.enorm_eq_ofReal_abs]
      · refine tsum_congr fun k => ?_
        congr 1
        by_cases hmem : (Nat.cast (a k) : ℝ) ≤ |g i ω|
        · rw [Set.indicator_of_mem (show |g i ω| ∈ Set.Ici (Nat.cast (a k) : ℝ) from hmem),
            Set.indicator_of_mem (show ω ∈ S k from hmem),
            Real.enorm_eq_ofReal_abs]
        · rw [Set.indicator_of_notMem (show |g i ω| ∉ Set.Ici (Nat.cast (a k) : ℝ) from hmem),
            Set.indicator_of_notMem (show ω ∉ S k from hmem)]
    have hle1 : ∫⁻ ω, ENNReal.ofReal (Phi0 a |g i ω|) ∂μ ≤
        ∫⁻ ω, ‖g i ω‖ₑ ∂μ +
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ k) *
          ∫⁻ ω in S k, ‖g i ω‖ₑ ∂μ := by
      calc ∫⁻ ω, ENNReal.ofReal (Phi0 a |g i ω|) ∂μ
          ≤ ∫⁻ ω, (‖g i ω‖ₑ + ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ k) *
              (S k).indicator (fun ω => ‖g i ω‖ₑ) ω) ∂μ :=
            lintegral_mono hpt
        _ = ∫⁻ ω, ‖g i ω‖ₑ ∂μ + ∫⁻ ω, ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ k) *
              (S k).indicator (fun ω => ‖g i ω‖ₑ) ω ∂μ :=
            lintegral_add_left (hg_meas i).enorm _
        _ = ∫⁻ ω, ‖g i ω‖ₑ ∂μ + ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal ((2 : ℝ) ^ k) *
              (S k).indicator (fun ω => ‖g i ω‖ₑ) ω ∂μ := by
            congr 1
            refine lintegral_tsum fun k => ?_
            exact (((hg_meas i).enorm.indicator
              (measurableSet_le measurable_const (hg_meas i).abs)).const_mul _).aemeasurable
        _ = ∫⁻ ω, ‖g i ω‖ₑ ∂μ + ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ k) *
              ∫⁻ ω in S k, ‖g i ω‖ₑ ∂μ := by
            congr 1
            refine tsum_congr fun k => ?_
            rw [lintegral_const_mul _ ((hg_meas i).enorm.indicator
              (measurableSet_le measurable_const (hg_meas i).abs)),
              lintegral_indicator (measurableSet_le measurable_const (hg_meas i).abs)]
    have hsplit : ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ k) *
        ∫⁻ ω in S k, ‖g i ω‖ₑ ∂μ =
        ∫⁻ ω, ‖g i ω‖ₑ ∂μ +
        ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
          ∫⁻ ω in S (k + 1), ‖g i ω‖ₑ ∂μ := by
      rw [tsum_eq_zero_add' ENNReal.summable]
      congr 1
      have hset0 : S 0 = Set.univ := by
        ext ω
        simp [S, ha_zero, abs_nonneg]
      simp [hset0]
    have htail_sum : ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
        ∫⁻ ω in S (k + 1), ‖g i ω‖ₑ ∂μ ≤ 1 := by
      calc ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
            ∫⁻ ω in S (k + 1), ‖g i ω‖ₑ ∂μ
          ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (k + 1)) *
              ENNReal.ofReal ((1 / 4 : ℝ) ^ (k + 1)) := by
            refine ENNReal.tsum_le_tsum fun k => ?_
            exact mul_le_mul_right (htail k i) _
        _ ≤ 1 := tsum_half_succ
    calc ∫⁻ ω, ENNReal.ofReal (Phi0 a |g i ω|) ∂μ
        ≤ ∫⁻ ω, ‖g i ω‖ₑ ∂μ + (∫⁻ ω, ‖g i ω‖ₑ ∂μ + 1) := by
          rw [hsplit] at hle1
          exact hle1.trans (add_le_add le_rfl (add_le_add le_rfl htail_sum))
      _ ≤ (C : ℝ≥0∞) + ((C : ℝ≥0∞) + 1) :=
          add_le_add (hg_norm i) (add_le_add (hg_norm i) le_rfl)
      _ = ((2 * C + 1 : ℝ≥0) : ℝ≥0∞) := by
          push_cast
          ring
  refine ⟨Psi a, fun t ht => Psi_nonneg a ht, (Psi_strictMono ha_strict).strictMonoOn _,
    Psi_convexOn ha_strict, Psi_contDiff ha_strict, Psi_superlinear ha_strict, ?_⟩
  refine ⟨?_, ?_, ⟨2 * C + 1, ?_⟩⟩
  · intro i
    exact (Psi_contDiff ha_strict).continuous.comp_aestronglyMeasurable (hf.1 i).norm
  · intro ε hε
    let K : ℝ := 2 * (C : ℝ) + 1
    have hK_pos : 0 < K := by positivity
    have hε1 : 0 < ε / (2 * K) := by positivity
    obtain ⟨T, hT_nonneg, hT⟩ := Psi_little_o_Phi0 ha_strict hε1
    have hsq_pos : 0 < Real.sqrt (theta a T) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_theta ha_strict T))
    obtain ⟨δ', hδ'_pos, hδ'_le⟩ := hf.2.1 (by positivity : 0 < ε / (2 * Real.sqrt (theta a T)))
    refine ⟨δ', hδ'_pos, fun i s hs hμs => ?_⟩
    rw [eLpNorm_one_eq_lintegral_enorm]
    have hae : ∫⁻ ω, ‖s.indicator (fun ω => Psi a |f i ω|) ω‖ₑ ∂μ =
        ∫⁻ ω in s, ENNReal.ofReal (Psi a |g i ω|) ∂μ := by
      rw [← lintegral_indicator hs]
      refine lintegral_congr_ae ((hfg i).mono fun ω hω => ?_)
      by_cases hωs : ω ∈ s
      · simp [hωs, hω, Real.enorm_eq_ofReal (Psi_nonneg a (abs_nonneg _))]
      · simp [hωs]
    rw [hae]
    have hpt : ∀ ω, ENNReal.ofReal (Psi a |g i ω|) ≤
        ENNReal.ofReal (Real.sqrt (theta a T)) * ‖g i ω‖ₑ +
        ENNReal.ofReal (ε / (2 * K)) * ENNReal.ofReal (Phi0 a |g i ω|) := by
      intro ω
      have hreal : Psi a |g i ω| ≤ Real.sqrt (theta a T) * |g i ω| + (ε / (2 * K)) * Phi0 a |g i ω| := by
        by_cases hle : |g i ω| ≤ T
        · have h1 := Psi_le_mul_of_le ha_strict (abs_nonneg (g i ω)) hle
          have h2 : 0 ≤ (ε / (2 * K)) * Phi0 a |g i ω| :=
            mul_nonneg hε1.le (le_trans (abs_nonneg _) (t_le_Phi0 ha_strict (abs_nonneg _)))
          linarith
        · have h1 := hT |g i ω| (le_of_not_ge hle)
          have h2 : 0 ≤ Real.sqrt (theta a T) * |g i ω| := mul_nonneg hsq_pos.le (abs_nonneg _)
          linarith
      calc ENNReal.ofReal (Psi a |g i ω|)
          ≤ ENNReal.ofReal (Real.sqrt (theta a T) * |g i ω| + (ε / (2 * K)) * Phi0 a |g i ω|) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (Real.sqrt (theta a T)) * ‖g i ω‖ₑ +
            ENNReal.ofReal (ε / (2 * K)) * ENNReal.ofReal (Phi0 a |g i ω|) := by
          rw [ENNReal.ofReal_add (mul_nonneg hsq_pos.le (abs_nonneg _))
            (mul_nonneg hε1.le (le_trans (abs_nonneg _) (t_le_Phi0 ha_strict (abs_nonneg _)))),
            ENNReal.ofReal_mul hsq_pos.le, ENNReal.ofReal_mul hε1.le, Real.enorm_eq_ofReal_abs]
    have hterm1 : ∫⁻ ω in s, ‖g i ω‖ₑ ∂μ ≤ ENNReal.ofReal (ε / (2 * Real.sqrt (theta a T))) := by
      have hbd := hδ'_le i s hs hμs
      rw [eLpNorm_one_eq_lintegral_enorm] at hbd
      have heq : ∫⁻ ω in s, ‖g i ω‖ₑ ∂μ = ∫⁻ ω, ‖s.indicator (f i) ω‖ₑ ∂μ := by
        rw [← lintegral_indicator hs]
        refine lintegral_congr_ae ((hfg i).mono fun ω hω => ?_)
        by_cases hωs : ω ∈ s <;> simp [hωs, hω]
      rw [heq]
      exact hbd
    have hterm2 : ∫⁻ ω in s, ENNReal.ofReal (Phi0 a |g i ω|) ∂μ ≤ ENNReal.ofReal K := by
      have h1 := (lintegral_mono_set (Set.subset_univ s)).trans (by simpa using hPhi0_bound i)
      have hK_eq : ((2 * C + 1 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal K := by
        rw [← ENNReal.ofReal_coe_nnreal]
        simp [K]
      rwa [← hK_eq]
    have hPhi0_meas : Measurable (fun ω => ENNReal.ofReal (Phi0 a |g i ω|)) :=
      ENNReal.measurable_ofReal.comp ((Phi0_continuous ha_strict).measurable.comp (hg_meas i).abs)
    calc ∫⁻ ω in s, ENNReal.ofReal (Psi a |g i ω|) ∂μ
        ≤ ∫⁻ ω in s, (ENNReal.ofReal (Real.sqrt (theta a T)) * ‖g i ω‖ₑ +
            ENNReal.ofReal (ε / (2 * K)) * ENNReal.ofReal (Phi0 a |g i ω|)) ∂μ :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (Real.sqrt (theta a T)) * ∫⁻ ω in s, ‖g i ω‖ₑ ∂μ +
          ENNReal.ofReal (ε / (2 * K)) * ∫⁻ ω in s, ENNReal.ofReal (Phi0 a |g i ω|) ∂μ := by
          rw [lintegral_add_left ((hg_meas i).enorm.const_mul _),
            lintegral_const_mul _ (hg_meas i).enorm,
            lintegral_const_mul _ hPhi0_meas]
      _ ≤ ENNReal.ofReal (Real.sqrt (theta a T)) * ENNReal.ofReal (ε / (2 * Real.sqrt (theta a T))) +
          ENNReal.ofReal (ε / (2 * K)) * ENNReal.ofReal K := by
          gcongr
      _ = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_mul hsq_pos.le, ← ENNReal.ofReal_mul hε1.le]
          congr 2
          · field_simp
          · field_simp
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  · intro i
    rw [eLpNorm_one_eq_lintegral_enorm]
    have hae : ∫⁻ ω, ‖Psi a |f i ω|‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (Psi a |g i ω|) ∂μ := by
      refine lintegral_congr_ae ((hfg i).mono fun ω hω => ?_)
      dsimp only
      rw [hω, Real.enorm_eq_ofReal (Psi_nonneg a (abs_nonneg _))]
    rw [hae]
    calc ∫⁻ ω, ENNReal.ofReal (Psi a |g i ω|) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal (Phi0 a |g i ω|) ∂μ :=
          lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Psi_le_Phi0 ha_strict (abs_nonneg _))
      _ ≤ ((2 * C + 1 : ℝ≥0) : ℝ≥0∞) := hPhi0_bound i

end OMA.S_mo_307803_Proof

theorem OMA.solution : type_of% @OMA.S_mo_307803.main :=
  OMA.S_mo_307803_Proof.main_proof
