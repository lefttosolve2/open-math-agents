import FormalConjectures.ErdosProblems.«697»

/-!
Hall's theorem (1992): if α < 1 / log 2, then δ(m, α) → 0 as m → ∞.
-/

open Filter Set
open scoped Topology ArithmeticFunction

namespace OMA.Erdos697PartsI

section PeriodicDensity

private def goodSet (m : ℕ) (α : ℝ) : Set ℕ :=
  {n : ℕ | ∃ d : ℕ, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Ioo 1 (Real.exp ((m : ℝ) ^ α)) ∧ d ∣ n}

private lemma card_range_filter_dvd (d M : ℕ) (hd : 0 < d) (hdvd : d ∣ M) :
    ((Finset.range M).filter (d ∣ ·)).card = M / d := by
  have hbij : (Finset.range M).filter (d ∣ ·) = (Finset.range (M / d)).image (d * ·) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hn, k, rfl⟩
      refine ⟨k, ?_, rfl⟩
      have hk : d * k < d * (M / d) := by rwa [Nat.mul_div_cancel' hdvd]
      exact lt_of_mul_lt_mul_left hk hd.le
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, k, rfl⟩
      rw [← Nat.mul_div_cancel' hdvd]
      exact Nat.mul_lt_mul_of_pos_left hk hd
  rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hd.ne'), Finset.card_range]

private lemma card_range_filter_dvd_div (d M : ℕ) (hd : 0 < d) (hM : 0 < M) (hdvd : d ∣ M) :
    (((Finset.range M).filter (d ∣ ·)).card : ℝ) / M = 1 / d := by
  rw [card_range_filter_dvd d M hd hdvd]
  have hMeq : ((M / d : ℕ) : ℝ) * d = M := by exact_mod_cast Nat.div_mul_cancel hdvd
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp [hM0, hd0]
  linarith

private lemma hasDensity_of_periodic (p : ℕ → Prop) [DecidablePred p]
    (M : ℕ) (hM : 0 < M) (hp : ∀ n, p (n + M) ↔ p n) :
    Set.HasDensity {n : ℕ | p n} ((((Finset.range M).filter p).card : ℝ) / M) := by
  let count := Nat.count p
  have shift (n : ℕ) : Nat.count (fun k => p (k + M)) n = count n := by
    simp only [count, Nat.count_eq_card_filter_range]
    congr 1
    ext k
    simp [hp]
  have blocks (q r : ℕ) : count (q * M + r) = q * count M + count r := by
    induction q with
    | zero => simp
    | succ q ih =>
      change Nat.count p ((q + 1) * M + r) = _
      rw [Nat.succ_mul, add_right_comm, Nat.count_add', shift, ih, Nat.succ_mul, add_right_comm]
  have decompose (n : ℕ) : count n = n / M * count M + count (n % M) := by
    simpa [Nat.div_add_mod, mul_comm] using blocks (n / M) (n % M)
  have full : Tendsto (fun n : ℕ => ((n / M : ℕ) : ℝ) / n) atTop (𝓝 (M : ℝ)⁻¹) := by
    simpa only [Function.comp_def, ← div_eq_inv_mul, Nat.floor_div_eq_div] using
      (tendsto_nat_floor_mul_div_atTop (a := (M : ℝ)⁻¹) (by positivity)).comp
        tendsto_natCast_atTop_atTop
  have rest : Tendsto (fun n : ℕ => (count (n % M) : ℝ) / n) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity)
      (fun n => div_le_div_of_nonneg_right (by exact_mod_cast Nat.count_le (p := p)) (by positivity))
      (tendsto_mod_div_atTop_nhds_zero_nat hM)
  have limit := (full.mul_const (count M : ℝ)).add rest
  rw [add_zero] at limit
  have hcM : count M = ((Finset.range M).filter p).card := Nat.count_eq_card_filter_range p M
  rw [hcM, inv_mul_eq_div] at limit
  have limit' : Tendsto (fun n : ℕ => ((count n : ℝ) / n)) atTop
      (𝓝 ((((Finset.range M).filter p).card : ℝ) / M)) := by
    refine limit.congr fun n => ?_
    rw [decompose n]
    push_cast
    rw [hcM]
    ring
  rw [Set.HasDensity]
  refine limit'.congr fun n => ?_
  have hcard : ({k | p k} ∩ Iio n).ncard = count n := by
    rw [show {k | p k} ∩ Iio n = ↑((Finset.range n).filter p) by ext k; simp [and_comm],
      Set.ncard_coe_finset, ← Nat.count_eq_card_filter_range]
  change (count n : ℝ) / n =
    (({k | p k} ∩ univ ∩ Iio n).ncard : ℝ) / ((univ ∩ Iio n).ncard : ℝ)
  rw [inter_univ, univ_inter, ncard_Iio_nat, hcard]

private lemma delta_eq_period_avg (m : ℕ) (α : ℝ) (p : ℕ → Prop) [DecidablePred p]
    (hiff : ∀ n, p n ↔ n ∈ goodSet m α)
    (M : ℕ) (hM : 0 < M) (hp : ∀ n, p (n + M) ↔ p n) :
    Erdos697.δ m α = (((Finset.range M).filter p).card : ℝ) / M := by
  have hd1 := (Erdos697.density_exists m α).choose_spec
  have hd2 := hasDensity_of_periodic p M hM hp
  have heq : {n : ℕ | p n} = goodSet m α := by ext n; exact hiff n
  rw [heq] at hd2
  exact tendsto_nhds_unique hd1 hd2

private lemma sum_inv_nat_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k ≤ 1 + Real.log K := by
  induction K with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hdiv : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hdiv
      rw [Real.log_div (by positivity) (by positivity)] at hlog
      have h1 : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by linarith
      linarith

private lemma log_add_one_le_sum_inv_nat (K : ℕ) :
    Real.log (K + 1 : ℕ) ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by positivity) (by positivity)] at hlog
    have h1 : ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    have hstep : Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) ≤
        (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by linarith
    have heq1 : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [heq1]
    linarith

private lemma delta_nonneg (m : ℕ) (α : ℝ) : 0 ≤ Erdos697.δ m α :=
  (Erdos697.density_exists m α).choose_spec.nonneg

private lemma delta_zero_of_alpha_le_zero {α : ℝ} (hα : α ≤ 0) :
    Tendsto (Erdos697.δ · α) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with m hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hpow : (m : ℝ) ^ α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm1 hα
  have hexp : Real.exp ((m : ℝ) ^ α) < 3 :=
    (Real.exp_le_exp.mpr hpow).trans_lt (by linarith [Real.exp_one_lt_d9])
  have hempty : goodSet m α = ∅ := by
    ext n
    simp only [goodSet, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro d hd1 hdI _
    have hd_lt3 : d < 3 := by exact_mod_cast hdI.2.trans hexp
    have hd_gt1 : 1 < d := by exact_mod_cast hdI.1
    have hd2 : d = 2 := by omega
    rw [hd2, Nat.ModEq] at hd1
    have hmod1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
    have hmod2 : 2 % m = 2 := Nat.mod_eq_of_lt (by omega)
    omega
  have hd1 := (Erdos697.density_exists m α).choose_spec
  change Set.HasDensity (goodSet m α) (Erdos697.δ m α) at hd1
  rw [hempty] at hd1
  exact (tendsto_nhds_unique hd1 (Set.HasDensity.empty)).symm

private lemma delta_tendsto_of_alpha_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (Erdos697.δ · α) atTop (𝓝 0) := by
  have hbound : ∀ m : ℕ, 3 ≤ m →
      Erdos697.δ m α ≤ (2 + (m : ℝ) ^ α) / m := by
    intro m hm
    let B := Real.exp ((m : ℝ) ^ α)
    let M := (⌈B⌉₊).factorial
    have hM : 0 < M := Nat.factorial_pos _
    let D := (Finset.Ioo 1 ⌈B⌉₊).filter (fun d => d ≡ 1 [MOD m] ∧ (d : ℝ) < B)
    have hper : ∀ n, (∃ d ∈ D, d ∣ n) ↔ n ∈ goodSet m α := by
      intro n
      constructor
      · rintro ⟨d, hd, hdn⟩
        simp only [D, Finset.mem_filter, Finset.mem_Ioo] at hd
        exact ⟨d, hd.2.1, ⟨by exact_mod_cast hd.1.1, hd.2.2⟩, hdn⟩
      · rintro ⟨d, hdmod, hdI, hdn⟩
        refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by exact_mod_cast hdI.1, ?_⟩,
          hdmod, hdI.2⟩, hdn⟩
        exact Nat.lt_ceil.mpr hdI.2
    have hshift : ∀ n, (∃ d ∈ D, d ∣ n + M) ↔ (∃ d ∈ D, d ∣ n) := by
      intro n
      refine exists_congr fun d => and_congr_right fun hd => ?_
      simp only [D, Finset.mem_filter, Finset.mem_Ioo] at hd
      have hdvd : d ∣ M := Nat.dvd_factorial (by omega) hd.1.2.le
      exact (Nat.dvd_add_iff_left hdvd).symm
    classical
    rw [delta_eq_period_avg m α (fun n => ∃ d ∈ D, d ∣ n) hper M hM hshift]
    have hsub : (Finset.range M).filter (fun n => ∃ d ∈ D, d ∣ n) ⊆
        D.biUnion (fun d => (Finset.range M).filter (d ∣ ·)) := by
      intro n hn
      rw [Finset.mem_filter] at hn
      obtain ⟨d, hd, hdn⟩ := hn.2
      exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hn.1, hdn⟩⟩
    have hcard_le : ((Finset.range M).filter (fun n => ∃ d ∈ D, d ∣ n)).card ≤
        ∑ d ∈ D, ((Finset.range M).filter (d ∣ ·)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hcardR : (((Finset.range M).filter (fun n => ∃ d ∈ D, d ∣ n)).card : ℝ) / M ≤
        ∑ d ∈ D, (1 : ℝ) / d := by
      calc ((((Finset.range M).filter (fun n => ∃ d ∈ D, d ∣ n)).card : ℝ) / M)
          ≤ (∑ d ∈ D, (((Finset.range M).filter (d ∣ ·)).card : ℝ)) / M := by
            gcongr; exact_mod_cast hcard_le
        _ = ∑ d ∈ D, (((Finset.range M).filter (d ∣ ·)).card : ℝ) / M := Finset.sum_div _ _ _
        _ = ∑ d ∈ D, (1 : ℝ) / d := by
            refine Finset.sum_congr rfl fun d hd => ?_
            simp only [D, Finset.mem_filter, Finset.mem_Ioo] at hd
            exact card_range_filter_dvd_div d M (by omega) hM (Nat.dvd_factorial (by omega) hd.1.2.le)
    let K := ⌈B⌉₊
    have hDsub : D ⊆ (Finset.Icc 1 K).image (fun k => k * m + 1) := by
      intro d hd
      simp only [D, Finset.mem_filter, Finset.mem_Ioo] at hd
      have hd1 : 1 < d := hd.1.1
      have hmod : d % m = 1 % m := hd.2.1
      rw [Nat.mod_eq_of_lt (by omega : 1 < m)] at hmod
      have hdivd : d = (d / m) * m + 1 := by
        have hdm := Nat.div_add_mod d m
        rw [mul_comm, hmod] at hdm
        exact hdm.symm
      have hk1 : 1 ≤ d / m := by
        rcases Nat.eq_zero_or_pos (d / m) with h0 | hk
        · rw [h0, zero_mul, zero_add] at hdivd; omega
        · exact hk
      have hkK : d / m ≤ K := (Nat.div_le_self d m).trans hd.1.2.le
      exact Finset.mem_image.mpr ⟨d / m, Finset.mem_Icc.mpr ⟨hk1, hkK⟩, hdivd.symm⟩
    have hsumD : ∑ d ∈ D, (1 : ℝ) / d ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k * m + 1) := by
      calc ∑ d ∈ D, (1 : ℝ) / d
          ≤ ∑ d ∈ (Finset.Icc 1 K).image (fun k => k * m + 1), (1 : ℝ) / d :=
            Finset.sum_le_sum_of_subset_of_nonneg hDsub fun _ _ _ => by positivity
        _ = ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_image]
            intro a _ b _ hab
            exact Nat.mul_right_cancel (by omega) (Nat.succ.inj hab)
        _ = ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k * m + 1) := by push_cast; rfl
    have hsumK : ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k * m + 1) ≤ (1 + Real.log K) / m := by
      have h1 : ∀ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k * m + 1) ≤ (1 / m) * ((1 : ℝ) / k) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hkpos : (0 : ℝ) < k := by exact_mod_cast hk.1
        have hmpos : (0 : ℝ) < m := by positivity
        rw [one_div_mul_one_div, one_div_le_one_div (by positivity) (by positivity)]
        nlinarith
      calc ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k * m + 1)
          ≤ ∑ k ∈ Finset.Icc 1 K, (1 / (m : ℝ)) * ((1 : ℝ) / k) := Finset.sum_le_sum h1
        _ = (1 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / k := by rw [← Finset.mul_sum]
        _ ≤ (1 / (m : ℝ)) * (1 + Real.log K) := by
            gcongr; exact sum_inv_nat_le K
        _ = (1 + Real.log K) / m := by ring
    have hK_le : (K : ℝ) ≤ 2 * B := by
      have h1 : (K : ℝ) < B + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 1 ≤ B := Real.one_le_exp (by positivity)
      linarith
    have hlogK : Real.log K ≤ (m : ℝ) ^ α + 1 := by
      have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.ceil_pos.mpr (Real.exp_pos _)
      have hlog1 : Real.log K ≤ Real.log (2 * B) := Real.log_le_log hKpos hK_le
      have hlog2 : Real.log (2 * B) = Real.log 2 + (m : ℝ) ^ α := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      have hlog_two : Real.log 2 ≤ 1 := by
        rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      linarith
    calc (((Finset.range M).filter (fun n => ∃ d ∈ D, d ∣ n)).card : ℝ) / M
        ≤ ∑ d ∈ D, (1 : ℝ) / d := hcardR
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k * m + 1) := hsumD
      _ ≤ (1 + Real.log K) / m := hsumK
      _ ≤ (2 + (m : ℝ) ^ α) / m :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hlim_rhs : Tendsto (fun m : ℕ => (2 + (m : ℝ) ^ α) / m) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (2 : ℝ) / m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun m : ℕ => (m : ℝ) ^ (α - 1)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < -(α - 1))).comp tendsto_natCast_atTop_atTop).congr
        fun m => by simp [sub_eq_add_neg, add_comm]
    have hsum := h1.add h2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hmpos : (0 : ℝ) < m := by positivity
    rw [add_div, Real.rpow_sub hmpos, Real.rpow_one]
  refine squeeze_zero' (Eventually.of_forall fun m => delta_nonneg m α) ?_ hlim_rhs
  filter_upwards [eventually_ge_atTop 3] with m hm
  exact hbound m hm

end PeriodicDensity

section MertensUpperBound

private noncomputable def primesUpTo (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter Nat.Prime

private lemma sum_log_primes_le (n : ℕ) :
    ∑ p ∈ primesUpTo n, Real.log p ≤ 2 * (n : ℝ) := by
  have hprim : primorial n = ∏ p ∈ primesUpTo n, p := rfl
  have hle : primorial n ≤ 4 ^ n := primorial_le_four_pow n
  have hpos : 0 < primorial n := by
    rw [hprim]
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hlog : Real.log (primorial n : ℝ) ≤ n * Real.log 4 := by
    calc Real.log (primorial n : ℝ)
        ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
      _ = n * Real.log 4 := Real.log_pow 4 n
  have hprod : Real.log (primorial n : ℝ) = ∑ p ∈ primesUpTo n, Real.log p := by
    rw [hprim, Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.pos.ne'
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : (4 : ℝ) ≤ (2.7 : ℝ) ^ 2 := by norm_num
    have h3 : (2.7 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
    have h4 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  rw [hprod] at hlog
  nlinarith

private lemma prod_dvd_of_pairwise_coprime {ι : Type*} (s : Finset ι) (f : ι → ℕ) (m : ℕ)
    (hcop : (s : Set ι).Pairwise fun i j => (f i).Coprime (f j))
    (hdvd : ∀ i ∈ s, f i ∣ m) : (∏ i ∈ s, f i) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hit ih =>
    rw [Finset.prod_insert hit]
    have hcop1 : (f i).Coprime (∏ j ∈ t, f j) :=
      Nat.coprime_prod_right_iff.mpr fun j hj =>
        hcop (Finset.mem_insert_self i t) (Finset.mem_insert_of_mem hj) (fun h => hit (h ▸ hj))
    exact hcop1.mul_dvd_of_dvd_of_dvd (hdvd i (Finset.mem_insert_self i t))
      (ih (hcop.mono (Finset.subset_insert i t)) fun j hj => hdvd j (Finset.mem_insert_of_mem hj))

private lemma sum_div_mul_log_primes_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ primesUpTo n, ((n / p : ℕ) : ℝ) * Real.log p ≤ n * Real.log n := by
  have hdvd : (∏ p ∈ primesUpTo n, p ^ (n / p)) ∣ n.factorial := by
    refine prod_dvd_of_pairwise_coprime _ _ _ ?_ ?_
    · intro p hp q hq hpq
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      exact ((Nat.coprime_primes hp' hq').mpr hpq).pow (n / p) (n / q)
    · intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      rw [hp'.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)]
      have hlog_lt : Nat.log p n < n + 1 := (Nat.log_le_self p n).trans_lt (Nat.lt_succ_self n)
      rw [Nat.factorization_factorial hp' hlog_lt]
      have hle1 := Finset.single_le_sum (f := fun i => n / p ^ i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.mpr ⟨le_rfl, Nat.succ_le_succ hn⟩)
      simpa only [pow_one] using hle1
  have hpos : 0 < ∏ p ∈ primesUpTo n, p ^ (n / p) :=
    Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _
  have hle : ∏ p ∈ primesUpTo n, p ^ (n / p) ≤ n ^ n :=
    (Nat.le_of_dvd (Nat.factorial_pos n) hdvd).trans (Nat.factorial_le_pow n)
  have hlog : Real.log ((∏ p ∈ primesUpTo n, p ^ (n / p) : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ n) :=
    Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
  rw [Nat.cast_prod, Real.log_prod fun p hp => by
      push_cast; exact pow_ne_zero _ (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos.ne'),
    Real.log_pow] at hlog
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ => ?_)) hlog
  push_cast
  rw [Real.log_pow]

private lemma sum_log_div_primes_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ primesUpTo n, Real.log p / p ≤ Real.log n + 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmul : (n : ℝ) * ∑ p ∈ primesUpTo n, Real.log p / p ≤ n * Real.log n + 2 * n := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ primesUpTo n, (n : ℝ) * (Real.log p / p)
        ≤ ∑ p ∈ primesUpTo n, (((n / p : ℕ) : ℝ) + 1) * Real.log p := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' := (Finset.mem_filter.mp hp).2
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_lt.le
          have hlogp : 0 ≤ Real.log p := Real.log_nonneg hp1
          have hdiv : (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
            have hlt : n < (n / p + 1) * p := by
              have := Nat.div_add_mod n p
              have hmod : n % p < p := Nat.mod_lt n hp'.pos
              nlinarith [mul_comm (n / p) p]
            have hltR : (n : ℝ) < (((n / p : ℕ) : ℝ) + 1) * p := by exact_mod_cast hlt
            exact (div_le_iff₀ (by exact_mod_cast hp'.pos)).mpr hltR.le
          calc (n : ℝ) * (Real.log p / p)
              = ((n : ℝ) / p) * Real.log p := by ring
            _ ≤ (((n / p : ℕ) : ℝ) + 1) * Real.log p := by gcongr
      _ = ∑ p ∈ primesUpTo n, ((n / p : ℕ) : ℝ) * Real.log p + ∑ p ∈ primesUpTo n, Real.log p := by
          simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
      _ ≤ n * Real.log n + 2 * n :=
          add_le_add (sum_div_mul_log_primes_le n hn) (sum_log_primes_le n)
  exact ((le_div_iff₀' hnpos).mpr hmul).trans (le_of_eq (by field_simp))

private lemma sum_by_parts (A B : ℕ → ℝ) (X : ℕ) (hX : 2 ≤ X) :
    ∑ k ∈ Finset.Icc 2 X, (A k - A (k - 1)) * B k =
      A X * B X - A 1 * B 2 + ∑ k ∈ Finset.Icc 2 (X - 1), A k * (B k - B (k + 1)) := by
  induction X, hX using Nat.le_induction with
  | base => simp; ring
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hm1 : m + 1 - 1 = m := by omega
    have hm_sub : m = (m - 1) + 1 := by omega
    have hsplit : ∑ k ∈ Finset.Icc 2 m, A k * (B k - B (k + 1)) =
        ∑ k ∈ Finset.Icc 2 (m - 1), A k * (B k - B (k + 1)) + A m * (B m - B (m + 1)) := by
      conv_lhs => rw [hm_sub, Finset.sum_Icc_succ_top (by omega), ← hm_sub]
    rw [hm1, hsplit]
    ring

private lemma sum_Icc_telescope (f : ℕ → ℝ) (m : ℕ) (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Icc 2 (m - 1), (f (k + 1) - f k) = f m - f 2 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn1 : n + 1 - 1 = n := by omega
    have hn_sub : n = (n - 1) + 1 := by omega
    have hsplit : ∑ k ∈ Finset.Icc 2 n, (f (k + 1) - f k) =
        ∑ k ∈ Finset.Icc 2 (n - 1), (f (k + 1) - f k) + (f (n + 1) - f n) := by
      conv_lhs => rw [hn_sub, Finset.sum_Icc_succ_top (by omega), ← hn_sub]
    rw [hn1, hsplit, ih]
    ring

private lemma sum_inv_primes_le (X : ℕ) (hX : 3 ≤ X) :
    ∑ p ∈ primesUpTo X, (1 : ℝ) / p ≤ Real.log (Real.log X) + 10 := by
  let S (n : ℕ) : ℝ := ∑ p ∈ primesUpTo n, Real.log p / p
  have hS_step : ∀ k : ℕ, 1 ≤ k → S k - S (k - 1) = if k.Prime then Real.log k / k else 0 := by
    intro k hk
    dsimp [S, primesUpTo]
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
    rw [hk1, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hkp
    · rw [Finset.sum_insert (by simp)]
      ring
    · ring
  have hS1 : S 1 = 0 := by
    have : primesUpTo 1 = ∅ := by
      ext p
      simp only [primesUpTo, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
        not_and]
      intro hp hpr
      exact (Nat.Prime.two_le hpr).not_gt (by omega)
    simp [S, this]
  have hsum_eq : ∑ p ∈ primesUpTo X, (1 : ℝ) / p =
      ∑ k ∈ Finset.Icc 2 X, (S k - S (k - 1)) * (1 / Real.log k) := by
    have hsplit : ∑ p ∈ primesUpTo X, (1 : ℝ) / p =
        ∑ k ∈ Finset.Icc 2 X, (if k.Prime then (1 : ℝ) / k else 0) := by
      have : primesUpTo X = (Finset.Icc 2 X).filter Nat.Prime := by
        ext p
        simp only [primesUpTo, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨hp, hpr⟩; exact ⟨⟨hpr.two_le, by omega⟩, hpr⟩
        · rintro ⟨⟨_, hp⟩, hpr⟩; exact ⟨by omega, hpr⟩
      rw [this, Finset.sum_filter]
    rw [hsplit]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [hS_step k (by omega)]
    split_ifs with hkp
    · have hlog_ne : Real.log k ≠ 0 := (Real.log_pos (by exact_mod_cast hkp.one_lt)).ne'
      field_simp [hlog_ne]
    · simp
  rw [hsum_eq, sum_by_parts S (fun k => 1 / Real.log k) X (by omega), hS1, zero_mul, sub_zero]
  have hS_bd : ∀ k : ℕ, 1 ≤ k → S k ≤ Real.log k + 2 := fun k hk => sum_log_div_primes_le k hk
  have hdiff_nonneg : ∀ k ∈ Finset.Icc 2 (X - 1),
      0 ≤ 1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hlog1 : 0 < Real.log k := Real.log_pos (by linarith)
    have hlog2 : Real.log k ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast (by omega : k ≤ k + 1))
    have : 1 / Real.log ((k + 1 : ℕ) : ℝ) ≤ 1 / Real.log k :=
      one_div_le_one_div_of_le hlog1 hlog2
    linarith
  have hterm1 : S X * (1 / Real.log X) ≤ 1 + 2 / Real.log 2 := by
    have hlogX : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hlog2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ X))
    calc S X * (1 / Real.log X)
        ≤ (Real.log X + 2) * (1 / Real.log X) := by
          gcongr; exact hS_bd X (by omega)
      _ = 1 + 2 / Real.log X := by field_simp
      _ ≤ 1 + 2 / Real.log 2 := by gcongr
  have hterm2 : ∑ k ∈ Finset.Icc 2 (X - 1), S k * (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.Icc 2 (X - 1), (Real.log k + 2) * (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Finset.mem_Icc.mp hk
    exact mul_le_mul_of_nonneg_right (hS_bd k (by omega)) (hdiff_nonneg k hk)
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by
    have h1 : Real.exp 2 < (2 : ℝ) ^ 3 := by
      have ha : Real.exp 1 < 2.8 := by linarith [Real.exp_one_lt_d9]
      have hb : Real.exp 1 ^ 2 < 2.8 ^ 2 := pow_lt_pow_left₀ ha (Real.exp_pos _).le (by norm_num)
      have hc : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      linarith [show (2.8 : ℝ) ^ 2 = 7.84 by norm_num]
    have h2 : Real.exp 2 < Real.exp (((3 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      exact h1
    have h3 : (2 : ℝ) < 3 * Real.log 2 := Real.exp_lt_exp.mp h2
    linarith
  have hpart2_2 : ∑ k ∈ Finset.Icc 2 (X - 1), 2 * (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      2 / Real.log 2 := by
    have htel := sum_Icc_telescope (fun k => -(1 / Real.log k)) X (by omega)
    have htel' : ∑ k ∈ Finset.Icc 2 (X - 1), (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        1 / Real.log 2 - 1 / Real.log X := by
      calc ∑ k ∈ Finset.Icc 2 (X - 1), (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ))
          = ∑ k ∈ Finset.Icc 2 (X - 1), (-(1 / Real.log ((k + 1 : ℕ) : ℝ)) - -(1 / Real.log k)) :=
            Finset.sum_congr rfl fun k _ => by ring
        _ = -(1 / Real.log X) - -(1 / Real.log ((2 : ℕ) : ℝ)) := htel
        _ = 1 / Real.log 2 - 1 / Real.log X := by norm_num; ring
    rw [← Finset.mul_sum, htel', mul_sub, mul_one_div, mul_one_div]
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
    have hlogX_nonneg : 0 ≤ 2 / Real.log X := div_nonneg (by norm_num) (Real.log_nonneg hX1)
    linarith
  have hpart2_1 : ∑ k ∈ Finset.Icc 2 (X - 1), Real.log k * (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log X) - Real.log (Real.log 2) := by
    have hstep : ∀ k ∈ Finset.Icc 2 (X - 1),
        Real.log k * (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
          Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log k) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk.1
      have hu : 0 < Real.log k := Real.log_pos (by linarith)
      have hv : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
      have hlog := Real.log_le_sub_one_of_pos (div_pos hu hv)
      rw [Real.log_div hu.ne' hv.ne'] at hlog
      have hid : Real.log k * (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          1 - Real.log k / Real.log ((k + 1 : ℕ) : ℝ) := by field_simp
      linarith
    calc ∑ k ∈ Finset.Icc 2 (X - 1), Real.log k * (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.Icc 2 (X - 1), (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log k)) :=
          Finset.sum_le_sum hstep
      _ = Real.log (Real.log X) - Real.log (Real.log 2) := by
          simpa using sum_Icc_telescope (fun k => Real.log (Real.log k)) X (by omega)
  have hneg_log_log2 : - Real.log (Real.log 2) ≤ 1 := by
    have hpos : 0 < Real.log 2 := by linarith
    have := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at this
    linarith [show (Real.log 2)⁻¹ ≤ 3 / 2 by rw [inv_le_iff_one_le_mul₀ hpos]; linarith]
  have hsplit_sum : ∑ k ∈ Finset.Icc 2 (X - 1), (Real.log k + 2) * (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
      ∑ k ∈ Finset.Icc 2 (X - 1), Real.log k * (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ)) +
      ∑ k ∈ Finset.Icc 2 (X - 1), 2 * (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h4_div : 2 / Real.log 2 + 2 / Real.log 2 ≤ 6 := by
    have h4 : 4 / Real.log 2 ≤ 6 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith [show 2 / Real.log 2 + 2 / Real.log 2 = 4 / Real.log 2 by ring]
  calc S X * (1 / Real.log X) + ∑ k ∈ Finset.Icc 2 (X - 1), S k * (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ))
      ≤ (1 + 2 / Real.log 2) +
          ∑ k ∈ Finset.Icc 2 (X - 1), (Real.log k + 2) * (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ)) :=
        add_le_add hterm1 hterm2
    _ = (1 + 2 / Real.log 2) +
          (∑ k ∈ Finset.Icc 2 (X - 1), Real.log k * (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ)) +
           ∑ k ∈ Finset.Icc 2 (X - 1), 2 * (1 / Real.log k - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := by
        rw [hsplit_sum]
    _ ≤ (1 + 2 / Real.log 2) + ((Real.log (Real.log X) - Real.log (Real.log 2)) + 2 / Real.log 2) := by
        gcongr
    _ ≤ Real.log (Real.log X) + 10 := by linarith

end MertensUpperBound

section CRTExpectation

private lemma sum_prod_mod_eq_prod_sum {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (q : ι → ℕ) (hq : ∀ i ∈ I, 0 < q i)
    (hcop : (I : Set ι).Pairwise (fun i j => (q i).Coprime (q j)))
    (g : ι → ℕ → ℝ) (hmod : ∀ i ∈ I, ∀ a b, a ≡ b [MOD q i] → g i a = g i b) :
    ∑ n ∈ Finset.range (∏ i ∈ I, q i), ∏ i ∈ I, g i n =
      ∏ i ∈ I, ∑ a ∈ Finset.range (q i), g i a := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hqs : ∀ j ∈ s, 0 < q j := fun j hj => hq j (Finset.mem_insert_of_mem hj)
    have hcops : (s : Set ι).Pairwise (fun a b => (q a).Coprime (q b)) :=
      hcop.mono (Finset.subset_insert i s)
    have hmods : ∀ j ∈ s, ∀ a b, a ≡ b [MOD q j] → g j a = g j b :=
      fun j hj => hmod j (Finset.mem_insert_of_mem hj)
    have ih' := ih hqs hcops hmods
    rw [Finset.prod_insert his, Finset.prod_insert his]
    let A := q i
    let B := ∏ j ∈ s, q j
    have hA : 0 < A := hq i (Finset.mem_insert_self i s)
    have hB : 0 < B := Finset.prod_pos hqs
    have hcopAB : A.Coprime B := by
      refine Nat.coprime_prod_right_iff.mpr fun j hj => ?_
      exact hcop (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj) (fun heq => his (heq ▸ hj))
    let φ : ℕ → ℕ × ℕ := fun n => (n % A, n % B)
    have hinj : Set.InjOn φ (Finset.range (A * B)) := by
      intro x hx y hy hxy
      rw [Finset.coe_range, Set.mem_Iio] at hx hy
      have h1 : x ≡ y [MOD A] := congrArg Prod.fst hxy
      have h2 : x ≡ y [MOD B] := congrArg Prod.snd hxy
      have h3 : x ≡ y [MOD A * B] := (Nat.modEq_and_modEq_iff_modEq_mul hcopAB).mp ⟨h1, h2⟩
      rw [Nat.ModEq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h3
      exact h3
    have himg : (Finset.range (A * B)).image φ = Finset.range A ×ˢ Finset.range B := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro p hp
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hA),
          Finset.mem_range.mpr (Nat.mod_lt n hB)⟩
      · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range,
          Finset.card_range, Finset.card_range]
    have hrewrite : ∀ n : ℕ, ∏ j ∈ insert i s, g j n =
        g i (n % A) * ∏ j ∈ s, g j (n % B) := by
      intro n
      rw [Finset.prod_insert his]
      congr 1
      · exact hmod i (Finset.mem_insert_self i s) n (n % A) (Nat.mod_modEq n A).symm
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hqjB : q j ∣ B := Finset.dvd_prod_of_mem q hj
        have hmodB : n ≡ n % B [MOD q j] := (Nat.mod_modEq n B).symm.of_dvd hqjB
        exact hmods j hj n (n % B) hmodB
    calc ∑ n ∈ Finset.range (A * B), ∏ j ∈ insert i s, g j n
        = ∑ n ∈ Finset.range (A * B), g i (φ n).1 * ∏ j ∈ s, g j (φ n).2 :=
          Finset.sum_congr rfl fun n _ => hrewrite n
      _ = ∑ p ∈ (Finset.range (A * B)).image φ, g i p.1 * ∏ j ∈ s, g j p.2 := by
          rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      _ = ∑ p ∈ Finset.range A ×ˢ Finset.range B, g i p.1 * ∏ j ∈ s, g j p.2 := by rw [himg]
      _ = (∑ a ∈ Finset.range A, g i a) * ∑ b ∈ Finset.range B, ∏ j ∈ s, g j b := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          dsimp
          rw [Finset.mul_sum]
      _ = (∑ a ∈ Finset.range (q i), g i a) * ∏ j ∈ s, ∑ a ∈ Finset.range (q j), g j a := by
          rw [ih']

private lemma dvd_prod_prime_pow_of_factor_le {X E d : ℕ} (hd : 0 < d)
    (hpf : d.primeFactors ⊆ primesUpTo X)
    (hfac : ∀ p ∈ primesUpTo X, d.factorization p ≤ E) :
    d ∣ ∏ p ∈ primesUpTo X, p ^ E := by
  let M := ∏ p ∈ primesUpTo X, p ^ E
  have hM : 0 < M := Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _
  rw [← Nat.factorization_le_iff_dvd hd.ne' hM.ne']
  intro q
  by_cases hq : q ∈ primesUpTo X
  · have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
    have hdvdM : q ^ E ∣ M := Finset.dvd_prod_of_mem (fun p => p ^ E) hq
    have hE_le : E ≤ M.factorization q :=
      (hq_prime.pow_dvd_iff_le_factorization hM.ne').mp hdvdM
    exact (hfac q hq).trans hE_le
  · have hqn : q ∉ d.primeFactors := fun h => hq (hpf h)
    rw [← Nat.support_factorization] at hqn
    rw [Finsupp.notMem_support_iff.mp hqn]
    exact Nat.zero_le _

private lemma nat_le_dvd_prod_prime_pow {X E d : ℕ} (hd1 : 1 ≤ d) (hdX : d ≤ X) (hdE : X ≤ E) :
    d ∣ ∏ p ∈ primesUpTo X, p ^ E := by
  refine dvd_prod_prime_pow_of_factor_le hd1 ?_ ?_
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpd : p ≤ d := Nat.le_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp'⟩
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hle1 : d.factorization p ≤ 2 ^ d.factorization p := Nat.lt_two_pow_self.le
    have hle2 : 2 ^ d.factorization p ≤ p ^ d.factorization p :=
      Nat.pow_le_pow_left hp'.two_le _
    have hle3 : p ^ d.factorization p ≤ d :=
      Nat.le_of_dvd hd1 (Nat.ordProj_dvd d p)
    omega

private noncomputable def omegaLe (X n : ℕ) : ℕ :=
  ((primesUpTo X).filter (· ∣ n)).card

private noncomputable def muPrimes (X : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo X, (1 : ℝ) / p

private noncomputable def hWeight (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (p : ℝ) / (2 * p - 1)

private lemma real_pow_sum {ι : Type*} (a : ℝ) (s : Finset ι) (f : ι → ℕ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hit ih =>
    rw [Finset.sum_insert hit, Finset.prod_insert hit, pow_add, ih]

private lemma chebyshev_omega (X E L : ℕ) (hE : 1 ≤ E)
    (hL : muPrimes X < L) :
    let M := ∏ p ∈ primesUpTo X, p ^ E
    (((Finset.range M).filter (fun n => L < omegaLe X n)).card : ℝ) / M ≤
      muPrimes X / ((L : ℝ) - muPrimes X) ^ 2 := by
  intro M
  have hMpos : 0 < M := Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hpM : ∀ p ∈ primesUpTo X, p ∣ M := fun p hp =>
    dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem (fun x => x ^ E) hp)
  have homega_sum : ∀ n : ℕ, (omegaLe X n : ℝ) =
      ∑ p ∈ primesUpTo X, (if p ∣ n then (1 : ℝ) else 0) := by
    intro n
    unfold omegaLe
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> norm_num
  have hsum1 : ∑ n ∈ Finset.range M, (omegaLe X n : ℝ) = M * muPrimes X := by
    calc ∑ n ∈ Finset.range M, (omegaLe X n : ℝ)
        = ∑ n ∈ Finset.range M, ∑ p ∈ primesUpTo X, (if p ∣ n then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun n _ => homega_sum n
      _ = ∑ p ∈ primesUpTo X, ∑ n ∈ Finset.range M, (if p ∣ n then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ p ∈ primesUpTo X, (((Finset.range M).filter (p ∣ ·)).card : ℝ) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun n _ => by split_ifs <;> norm_num
      _ = ∑ p ∈ primesUpTo X, (M : ℝ) * ((1 : ℝ) / p) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp' := (Finset.mem_filter.mp hp).2
          have := card_range_filter_dvd_div p M hp'.pos hMpos (hpM p hp)
          rw [← this]
          field_simp [hM0]
      _ = M * muPrimes X := by rw [← Finset.mul_sum]; rfl
  have hsum2 : ∑ n ∈ Finset.range M, (omegaLe X n : ℝ) ^ 2 ≤
      M * (muPrimes X) ^ 2 + M * muPrimes X := by
    have hsq : ∀ n : ℕ, (omegaLe X n : ℝ) ^ 2 =
        ∑ p ∈ primesUpTo X, ∑ q ∈ primesUpTo X,
          (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) := by
      intro n
      rw [homega_sum n, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp_all
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hswap : ∀ p : ℕ,
        ∑ n ∈ Finset.range M, ∑ q ∈ primesUpTo X, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) =
        ∑ q ∈ primesUpTo X, ∑ n ∈ Finset.range M, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    calc ∑ p ∈ primesUpTo X, ∑ q ∈ primesUpTo X,
          ∑ n ∈ Finset.range M, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0)
        ≤ ∑ p ∈ primesUpTo X, (∑ q ∈ primesUpTo X, (M : ℝ) * ((1 : ℝ) / p * ((1 : ℝ) / q)) +
            (M : ℝ) * ((1 : ℝ) / p)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' := (Finset.mem_filter.mp hp).2
          have hp_sum : ∑ n ∈ Finset.range M, (if p ∣ n ∧ p ∣ n then (1 : ℝ) else 0) =
              (M : ℝ) * ((1 : ℝ) / p) := by
            have h1 : ∑ n ∈ Finset.range M, (if p ∣ n ∧ p ∣ n then (1 : ℝ) else 0) =
                (((Finset.range M).filter (p ∣ ·)).card : ℝ) := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp_all
            rw [h1]
            have := card_range_filter_dvd_div p M hp'.pos hMpos (hpM p hp)
            rw [← this]
            field_simp [hM0]
          have hq_le : ∀ q ∈ primesUpTo X,
              ∑ n ∈ Finset.range M, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) ≤
                (M : ℝ) * ((1 : ℝ) / p * ((1 : ℝ) / q)) +
                  (if q = p then (M : ℝ) * ((1 : ℝ) / p) else 0) := by
            intro q hq
            have hq' := (Finset.mem_filter.mp hq).2
            rcases eq_or_ne q p with rfl | hpq
            · rw [hp_sum, if_pos rfl]
              have hnonneg : 0 ≤ (M : ℝ) * ((1 : ℝ) / q * ((1 : ℝ) / q)) := by positivity
              linarith
            · rw [if_neg hpq, add_zero]
              have hcop : p.Coprime q := (Nat.coprime_primes hp' hq').mpr (Ne.symm hpq)
              have hdvd_pq : p * q ∣ M := hcop.mul_dvd_of_dvd_of_dvd (hpM p hp) (hpM q hq)
              have h1 : ∑ n ∈ Finset.range M, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0) =
                  (((Finset.range M).filter (p * q ∣ ·)).card : ℝ) := by
                rw [Finset.card_filter, Nat.cast_sum]
                refine Finset.sum_congr rfl fun n _ => ?_
                have : (p ∣ n ∧ q ∣ n) ↔ p * q ∣ n :=
                  ⟨fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2,
                   fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩⟩
                split_ifs with ha hb <;> simp_all
              have hcard := card_range_filter_dvd_div (p * q) M (Nat.mul_pos hp'.pos hq'.pos) hMpos hdvd_pq
              have hmul : (1 : ℝ) / ↑(p * q) = (1 : ℝ) / p * ((1 : ℝ) / q) := by
                push_cast; ring
              have heq2 : (((Finset.range M).filter (p * q ∣ ·)).card : ℝ) =
                  (M : ℝ) * ((1 : ℝ) / p * ((1 : ℝ) / q)) := by
                rw [← hmul, ← hcard]
                field_simp [hM0]
              rw [h1, heq2]
          calc ∑ q ∈ primesUpTo X, ∑ n ∈ Finset.range M, (if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0)
              ≤ ∑ q ∈ primesUpTo X, ((M : ℝ) * ((1 : ℝ) / p * ((1 : ℝ) / q)) +
                  (if q = p then (M : ℝ) * ((1 : ℝ) / p) else 0)) := Finset.sum_le_sum hq_le
            _ = ∑ q ∈ primesUpTo X, (M : ℝ) * ((1 : ℝ) / p * ((1 : ℝ) / q)) +
                  ∑ q ∈ primesUpTo X, (if q = p then (M : ℝ) * ((1 : ℝ) / p) else 0) :=
                Finset.sum_add_distrib
            _ = ∑ q ∈ primesUpTo X, (M : ℝ) * ((1 : ℝ) / p * ((1 : ℝ) / q)) +
                  (M : ℝ) * ((1 : ℝ) / p) := by
                rw [Finset.sum_ite_eq', if_pos hp]
      _ = ∑ p ∈ primesUpTo X, ∑ q ∈ primesUpTo X, (M : ℝ) * ((1 : ℝ) / p * ((1 : ℝ) / q)) +
            ∑ p ∈ primesUpTo X, (M : ℝ) * ((1 : ℝ) / p) := Finset.sum_add_distrib
      _ = M * (muPrimes X) ^ 2 + M * muPrimes X := by
            congr 1
            · rw [muPrimes, sq, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
            · rw [← Finset.mul_sum]; rfl
  have hvar : ∑ n ∈ Finset.range M, ((omegaLe X n : ℝ) - muPrimes X) ^ 2 ≤ M * muPrimes X := by
    have hexp : ∑ n ∈ Finset.range M, ((omegaLe X n : ℝ) - muPrimes X) ^ 2 =
        ∑ n ∈ Finset.range M, (omegaLe X n : ℝ) ^ 2 -
          2 * muPrimes X * ∑ n ∈ Finset.range M, (omegaLe X n : ℝ) +
          (M : ℝ) * (muPrimes X) ^ 2 := by
      have h1 : ∀ n : ℕ, ((omegaLe X n : ℝ) - muPrimes X) ^ 2 =
          (omegaLe X n : ℝ) ^ 2 - 2 * muPrimes X * (omegaLe X n : ℝ) + (muPrimes X) ^ 2 :=
        fun n => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hexp, hsum1]
    linarith
  have hmarkov : (((Finset.range M).filter (fun n => L < omegaLe X n)).card : ℝ) *
      ((L : ℝ) - muPrimes X) ^ 2 ≤ M * muPrimes X := by
    calc (((Finset.range M).filter (fun n => L < omegaLe X n)).card : ℝ) * ((L : ℝ) - muPrimes X) ^ 2
        = ∑ _n ∈ (Finset.range M).filter (fun n => L < omegaLe X n), ((L : ℝ) - muPrimes X) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ (Finset.range M).filter (fun n => L < omegaLe X n),
            ((omegaLe X n : ℝ) - muPrimes X) ^ 2 := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [Finset.mem_filter] at hn
          have hLn : (L : ℝ) ≤ omegaLe X n := by exact_mod_cast hn.2.le
          have hpos : 0 ≤ (L : ℝ) - muPrimes X := by linarith
          exact sq_le_sq' (by linarith) (by linarith)
      _ ≤ ∑ n ∈ Finset.range M, ((omegaLe X n : ℝ) - muPrimes X) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ M * muPrimes X := hvar
  have hden : 0 < ((L : ℝ) - muPrimes X) ^ 2 := sq_pos_of_pos (by linarith)
  rw [div_le_div_iff₀ (by positivity) hden]
  linarith

private lemma weighted_dvd_avg (X E d : ℕ) (hE : 1 ≤ E) (hd : 0 < d)
    (hpf : d.primeFactors ⊆ primesUpTo X)
    (hfac : ∀ p ∈ primesUpTo X, d.factorization p ≤ E) :
    let M := ∏ p ∈ primesUpTo X, p ^ E
    (1 / (M : ℝ)) * ∑ n ∈ (Finset.range M).filter (d ∣ ·), ((2 : ℝ) ^ omegaLe X n)⁻¹ =
      (∏ p ∈ primesUpTo X, (1 - (2 * (p : ℝ))⁻¹)) * (d : ℝ)⁻¹ * hWeight d := by
  intro M
  have hMpos : 0 < M := Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _
  let g (p n : ℕ) : ℝ :=
    if p ^ d.factorization p ∣ n then (if p ∣ n then (1 / 2 : ℝ) else 1) else 0
  have hprod_n : ∀ n : ℕ, (if d ∣ n then ((2 : ℝ) ^ omegaLe X n)⁻¹ else 0) =
      ∏ p ∈ primesUpTo X, g p n := by
    intro n
    have homega : ((2 : ℝ) ^ omegaLe X n)⁻¹ =
        ∏ p ∈ primesUpTo X, (if p ∣ n then (1 / 2 : ℝ) else 1) := by
      have hcard : omegaLe X n = ∑ p ∈ primesUpTo X, (if p ∣ n then 1 else 0) := by
        unfold omegaLe
        rw [Finset.card_filter]
      rw [hcard, real_pow_sum, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      split_ifs <;> simp
    have hd_iff : d ∣ n ↔ ∀ p ∈ primesUpTo X, p ^ d.factorization p ∣ n := by
      have hd_eq : d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
        Nat.prod_primeFactors_pow_factorization hd.ne'
      constructor
      · intro hdn p _
        exact dvd_trans (Nat.ordProj_dvd d p) hdn
      · intro hall
        rw [hd_eq]
        refine prod_dvd_of_pairwise_coprime _ _ _ ?_ ?_
        · intro p hp q hq hpq
          exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
            (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
        · intro p hp
          exact hall p (hpf hp)
    by_cases hdn : d ∣ n
    · rw [if_pos hdn, homega]
      refine Finset.prod_congr rfl fun p hp => ?_
      simp [g, hd_iff.mp hdn p hp]
    · rw [if_neg hdn]
      have hex : ∃ p ∈ primesUpTo X, ¬ p ^ d.factorization p ∣ n := by
        by_contra! hall
        exact hdn (hd_iff.mpr hall)
      obtain ⟨p0, hp0, hndvd⟩ := hex
      symm
      exact Finset.prod_eq_zero hp0 (by simp [g, hndvd])
  have hmod : ∀ p ∈ primesUpTo X, ∀ a b, a ≡ b [MOD p ^ E] → g p a = g p b := by
    intro p hp a b hab
    have hpe : p ^ d.factorization p ∣ p ^ E := Nat.pow_dvd_pow p (hfac p hp)
    have hp1 : p ∣ p ^ E := dvd_pow_self p (by omega)
    have hiff1 : p ^ d.factorization p ∣ a ↔ p ^ d.factorization p ∣ b :=
      Nat.ModEq.dvd_iff hab hpe
    have hiff2 : p ∣ a ↔ p ∣ b := Nat.ModEq.dvd_iff hab hp1
    simp only [g, hiff1, hiff2]
  have hcrt := sum_prod_mod_eq_prod_sum (primesUpTo X) (fun p => p ^ E)
    (fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos E)
    (fun p hp q hq hpq => ((Nat.coprime_primes (Finset.mem_filter.mp hp).2
      (Finset.mem_filter.mp hq).2).mpr hpq).pow E E)
    g hmod
  have hsum_eq : ∑ n ∈ (Finset.range M).filter (d ∣ ·), ((2 : ℝ) ^ omegaLe X n)⁻¹ =
      ∏ p ∈ primesUpTo X, ∑ a ∈ Finset.range (p ^ E), g p a := by
    rw [Finset.sum_filter]
    simp_rw [hprod_n]
    exact hcrt
  have hterm : ∀ p ∈ primesUpTo X,
      (∑ a ∈ Finset.range (p ^ E), g p a) / (p : ℝ) ^ E =
        (1 - (2 * (p : ℝ))⁻¹) * ((p : ℝ) ^ d.factorization p)⁻¹ *
          (if p ∈ d.primeFactors then (p : ℝ) / (2 * p - 1) else 1) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hppos : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    have hpe_pos : 0 < p ^ E := pow_pos hp'.pos E
    by_cases hpd : p ∈ d.primeFactors
    · have hge1 : 1 ≤ d.factorization p := hp'.dvd_iff_one_le_factorization hd.ne' |>.mp
        (Nat.dvd_of_mem_primeFactors hpd)
      have hfacE : d.factorization p ≤ E := hfac p hp
      have hdvd_p : ∀ a : ℕ, p ^ d.factorization p ∣ a → p ∣ a := fun a ha =>
        dvd_trans (dvd_pow_self p (by omega)) ha
      have hsum_p : ∑ a ∈ Finset.range (p ^ E), g p a =
          (1 / 2 : ℝ) * ((Finset.range (p ^ E)).filter (p ^ d.factorization p ∣ ·)).card := by
        calc ∑ a ∈ Finset.range (p ^ E), g p a
            = ∑ a ∈ Finset.range (p ^ E), (if p ^ d.factorization p ∣ a then (1 / 2 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases ha : p ^ d.factorization p ∣ a
              · simp [g, ha, hdvd_p a ha]
              · simp [g, ha]
          _ = ∑ a ∈ Finset.range (p ^ E), (1 / 2 : ℝ) * (if p ^ d.factorization p ∣ a then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
          _ = (1 / 2 : ℝ) * ∑ a ∈ Finset.range (p ^ E), (if p ^ d.factorization p ∣ a then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
          _ = (1 / 2 : ℝ) * ((Finset.range (p ^ E)).filter (p ^ d.factorization p ∣ ·)).card := by
              congr 1; rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun a _ => by split_ifs <;> norm_num
      rw [hsum_p, if_pos hpd]
      have hc := card_range_filter_dvd_div (p ^ d.factorization p) (p ^ E)
        (pow_pos hp'.pos _) hpe_pos (Nat.pow_dvd_pow p hfacE)
      have hc' : (((Finset.range (p ^ E)).filter (p ^ d.factorization p ∣ ·)).card : ℝ) / (p : ℝ) ^ E =
          1 / (p : ℝ) ^ d.factorization p := by
        simpa using hc
      have h2p : (2 * (p : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
        linarith
      calc ((1 / 2 : ℝ) * (((Finset.range (p ^ E)).filter (p ^ d.factorization p ∣ ·)).card : ℝ)) /
            (p : ℝ) ^ E
          = (1 / 2 : ℝ) * ((((Finset.range (p ^ E)).filter (p ^ d.factorization p ∣ ·)).card : ℝ) /
              (p : ℝ) ^ E) := by ring
        _ = (1 / 2 : ℝ) * (1 / (p : ℝ) ^ d.factorization p) := by rw [hc']
        _ = (1 - (2 * (p : ℝ))⁻¹) * ((p : ℝ) ^ d.factorization p)⁻¹ * ((p : ℝ) / (2 * p - 1)) := by
            field_simp [hppos.ne', h2p]
    · have hfac0 : d.factorization p = 0 := by
        rw [← Nat.support_factorization] at hpd
        exact Finsupp.notMem_support_iff.mp hpd
      have hsum_p : ∑ a ∈ Finset.range (p ^ E), g p a =
          (p : ℝ) ^ E - (1 / 2 : ℝ) * (((Finset.range (p ^ E)).filter (p ∣ ·)).card : ℝ) := by
        have hrew : ∀ a : ℕ, g p a = 1 - (if p ∣ a then (1 / 2 : ℝ) else 0) := by
          intro a
          simp only [g, hfac0, pow_zero, one_dvd, if_true]
          split_ifs <;> norm_num
        simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one]
        congr 1
        · norm_cast
        · rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
      rw [hsum_p, if_neg hpd, hfac0, pow_zero]
      have hc := card_range_filter_dvd_div p (p ^ E) hp'.pos hpe_pos (dvd_pow_self p (by omega))
      have h1 : (((Finset.range (p ^ E)).filter (p ∣ ·)).card : ℝ) / (p : ℝ) ^ E = 1 / p := by
        simpa using hc
      calc ((p : ℝ) ^ E - (1 / 2 : ℝ) * (((Finset.range (p ^ E)).filter (p ∣ ·)).card : ℝ)) / (p : ℝ) ^ E
          = (p : ℝ) ^ E / (p : ℝ) ^ E -
              (1 / 2 : ℝ) * ((((Finset.range (p ^ E)).filter (p ∣ ·)).card : ℝ) / (p : ℝ) ^ E) := by ring
        _ = 1 - (1 / 2 : ℝ) * (1 / p) := by
            rw [div_self (pow_ne_zero E hppos.ne'), h1]
        _ = (1 - (2 * (p : ℝ))⁻¹) * (1 : ℝ)⁻¹ * 1 := by ring
  have hd_eq : d = ∏ p ∈ primesUpTo X, p ^ d.factorization p := by
    have h0 := Nat.prod_primeFactors_pow_factorization hd.ne'
    conv_lhs => rw [h0]
    exact Finset.prod_subset hpf fun p _ hpn => by
      rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hpn
      simp [hpn]
  have hdiv_prod : (∏ p ∈ primesUpTo X, ∑ a ∈ Finset.range (p ^ E), g p a) /
      (∏ p ∈ primesUpTo X, (p : ℝ) ^ E) =
      ∏ p ∈ primesUpTo X, ((∑ a ∈ Finset.range (p ^ E), g p a) / (p : ℝ) ^ E) := by
    rw [Finset.prod_div_distrib]
  have hinv_prod : (∏ p ∈ primesUpTo X, ((p : ℝ) ^ d.factorization p)⁻¹) = (d : ℝ)⁻¹ := by
    rw [Finset.prod_inv_distrib]
    congr 1
    conv_rhs => rw [hd_eq]
    push_cast
    rfl
  calc (1 / (M : ℝ)) * ∑ n ∈ (Finset.range M).filter (d ∣ ·), ((2 : ℝ) ^ omegaLe X n)⁻¹
      = (∏ p ∈ primesUpTo X, ∑ a ∈ Finset.range (p ^ E), g p a) /
          (∏ p ∈ primesUpTo X, (p : ℝ) ^ E) := by
        rw [hsum_eq]; dsimp [M]; push_cast; ring
    _ = ∏ p ∈ primesUpTo X, ((∑ a ∈ Finset.range (p ^ E), g p a) / (p : ℝ) ^ E) := hdiv_prod
    _ = ∏ p ∈ primesUpTo X, ((1 - (2 * (p : ℝ))⁻¹) * ((p : ℝ) ^ d.factorization p)⁻¹ *
          (if p ∈ d.primeFactors then (p : ℝ) / (2 * p - 1) else 1)) :=
        Finset.prod_congr rfl hterm
    _ = (∏ p ∈ primesUpTo X, (1 - (2 * (p : ℝ))⁻¹)) *
          (∏ p ∈ primesUpTo X, ((p : ℝ) ^ d.factorization p)⁻¹) *
          (∏ p ∈ primesUpTo X, (if p ∈ d.primeFactors then (p : ℝ) / (2 * p - 1) else 1)) := by
        simp_rw [Finset.prod_mul_distrib]
    _ = (∏ p ∈ primesUpTo X, (1 - (2 * (p : ℝ))⁻¹)) * (d : ℝ)⁻¹ * hWeight d := by
        rw [hinv_prod]
        congr 1
        rw [hWeight, ← Finset.prod_filter]
        congr 1
        ext p
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hp => hpf hp

end CRTExpectation

section ProductCancellation

private lemma geom_sum_inv_le (p X : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / p ^ k ≤ 1 / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hsub : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hmul : ((p : ℝ) - 1) * ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / p ^ k ≤ 1 := by
    rw [Finset.mul_sum]
    have hstep : ∀ k ∈ Finset.Icc 1 X, ((p : ℝ) - 1) * ((1 : ℝ) / p ^ k) =
        1 / (p : ℝ) ^ (k - 1) - 1 / (p : ℝ) ^ k := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk.1
      have hpow : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * p := by
        conv_lhs => rw [← hk1, pow_succ]
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hpk0 : (p : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hp0
      rw [hpow]
      field_simp [hp0, hpk0]
    rw [Finset.sum_congr rfl hstep]
    have htel : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 / (p : ℝ) ^ (k - 1) - 1 / (p : ℝ) ^ k) =
        1 - 1 / (p : ℝ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        simp only [Nat.add_sub_cancel]
        ring
    rw [htel X]
    have hnonneg : 0 ≤ 1 / (p : ℝ) ^ X := by positivity
    linarith
  exact (le_div_iff₀' hsub).mpr hmul

private lemma sum_h_div_le (X : ℕ) :
    ∑ c ∈ Finset.Icc 1 X, hWeight c / (c : ℝ) ≤
      ∏ p ∈ primesUpTo X, (1 + (p : ℝ) / ((2 * p - 1) * (p - 1))) := by
  let f (p : ℕ) : ℝ := (p : ℝ) / (2 * p - 1) * ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / p ^ k
  have hfg : ∀ p ∈ primesUpTo X, f p ≤ (p : ℝ) / ((2 * p - 1) * (p - 1)) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    calc f p
        = (p : ℝ) / (2 * p - 1) * ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / p ^ k := rfl
      _ ≤ (p : ℝ) / (2 * p - 1) * (1 / ((p : ℝ) - 1)) := by
          gcongr
          · exact div_nonneg (by linarith) (by linarith)
          · exact geom_sum_inv_le p X hp'.two_le
      _ = (p : ℝ) / ((2 * p - 1) * (p - 1)) := by
          have h2p : 2 * (p : ℝ) - 1 ≠ 0 := by linarith
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp [h2p, hp1]
  have hprod_le : ∏ p ∈ primesUpTo X, (1 + f p) ≤
      ∏ p ∈ primesUpTo X, (1 + (p : ℝ) / ((2 * p - 1) * (p - 1))) := by
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => add_le_add_right (hfg p hp) 1)
    have hp' := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    have : 0 ≤ f p := mul_nonneg (div_nonneg (by linarith) (by linarith))
      (Finset.sum_nonneg fun _ _ => by positivity)
    linarith
  refine le_trans ?_ hprod_le
  rw [Finset.prod_one_add]
  have hpart : (Finset.Icc 1 X).filter (fun c => c.primeFactors ⊆ primesUpTo X) = Finset.Icc 1 X := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
    intro hc p hp
    have hpc : p ≤ c := Nat.le_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hp⟩
  have hfiber : ∑ c ∈ Finset.Icc 1 X, hWeight c / (c : ℝ) =
      ∑ t ∈ (primesUpTo X).powerset,
        ∑ c ∈ (Finset.Icc 1 X).filter (fun c => c.primeFactors = t), hWeight c / (c : ℝ) := by
    rw [← hpart, ← Finset.sum_fiberwise_of_maps_to (g := Nat.primeFactors)
      (fun c hc => Finset.mem_powerset.mpr (Finset.mem_filter.mp hc).2)]
  rw [hfiber]
  refine Finset.sum_le_sum fun t ht => ?_
  have ht_sub : t ⊆ primesUpTo X := Finset.mem_powerset.mp ht
  let fiber := (Finset.Icc 1 X).filter (fun c => c.primeFactors = t)
  have hfactor : ∑ c ∈ fiber, hWeight c / (c : ℝ) =
      (∏ p ∈ t, (p : ℝ) / (2 * p - 1)) * ∑ c ∈ fiber, ∏ p ∈ t, (1 : ℝ) / p ^ (c.factorization p) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_filter, Finset.mem_Icc] at hc
    have hc_eq : c = ∏ p ∈ t, p ^ c.factorization p := by
      have h0 : c = ∏ p ∈ c.primeFactors, p ^ c.factorization p :=
        Nat.prod_primeFactors_pow_factorization (by omega : c ≠ 0)
      rw [hc.2] at h0
      exact h0
    have hwc : hWeight c = ∏ p ∈ t, (p : ℝ) / (2 * p - 1) := by simp [hWeight, hc.2]
    rw [hwc, div_eq_mul_inv]
    congr 1
    conv_lhs => rw [hc_eq]
    push_cast
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => (one_div _).symm
  have hinj : Set.InjOn (fun (c : ℕ) (p : t) => Nat.factorization c p.1) (fiber : Set ℕ) := by
    intro c1 hc1 c2 hc2 heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hc1 hc2
    have h1 : c1 = ∏ p ∈ t, p ^ Nat.factorization c1 p := by
      have h0 : c1 = ∏ p ∈ c1.primeFactors, p ^ c1.factorization p :=
        Nat.prod_primeFactors_pow_factorization (by omega : c1 ≠ 0)
      rw [hc1.2] at h0
      exact h0
    have h2 : c2 = ∏ p ∈ t, p ^ Nat.factorization c2 p := by
      have h0 : c2 = ∏ p ∈ c2.primeFactors, p ^ c2.factorization p :=
        Nat.prod_primeFactors_pow_factorization (by omega : c2 ≠ 0)
      rw [hc2.2] at h0
      exact h0
    rw [h1, h2]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hval := congrFun heq ⟨p, hp⟩
    dsimp only at hval
    rw [hval]
  have himg : fiber.image (fun (c : ℕ) (p : t) => Nat.factorization c p.1) ⊆
      Fintype.piFinset (fun _ : t => Finset.Icc 1 X) := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_filter, Finset.mem_Icc] at hc
    rw [Fintype.mem_piFinset]
    rintro ⟨p, hp⟩
    rw [Finset.mem_Icc]
    have hpc : p ∈ c.primeFactors := hc.2 ▸ hp
    have hp_prime := Nat.prime_of_mem_primeFactors hpc
    have hge1 : 1 ≤ c.factorization p :=
      hp_prime.dvd_iff_one_le_factorization (by omega) |>.mp (Nat.dvd_of_mem_primeFactors hpc)
    have hleX : c.factorization p ≤ X := by
      have h1 : c.factorization p ≤ 2 ^ c.factorization p := Nat.lt_two_pow_self.le
      have h2 : 2 ^ c.factorization p ≤ p ^ c.factorization p := Nat.pow_le_pow_left hp_prime.two_le _
      have h3 : p ^ c.factorization p ≤ c := Nat.le_of_dvd hc.1.1 (Nat.ordProj_dvd c p)
      omega
    exact ⟨hge1, hleX⟩
  have hsum_in : ∑ c ∈ fiber, ∏ p ∈ t, (1 : ℝ) / p ^ (c.factorization p) ≤
      ∏ p ∈ t, ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / p ^ k := by
    calc ∑ c ∈ fiber, ∏ p ∈ t, (1 : ℝ) / p ^ (c.factorization p)
        = ∑ c ∈ fiber, ∏ p : t, (1 : ℝ) / (p.1 : ℝ) ^ (Nat.factorization c p.1) := by
          refine Finset.sum_congr rfl fun c _ => (Finset.prod_coe_sort t _).symm
      _ = ∑ e ∈ fiber.image (fun (c : ℕ) (p : t) => Nat.factorization c p.1),
            ∏ p : t, (1 : ℝ) / (p.1 : ℝ) ^ (e p) := by
          rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      _ ≤ ∑ e ∈ Fintype.piFinset (fun _ : t => Finset.Icc 1 X),
            ∏ p : t, (1 : ℝ) / (p.1 : ℝ) ^ (e p) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ p : t, ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / (p.1 : ℝ) ^ k :=
          (Finset.prod_univ_sum (fun _ : t => Finset.Icc 1 X)
            (fun (p : t) k => (1 : ℝ) / (p.1 : ℝ) ^ k)).symm
      _ = ∏ p ∈ t, ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / p ^ k :=
          Finset.prod_coe_sort t (fun p => ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / (p : ℝ) ^ k)
  rw [hfactor]
  have hprod_nonneg : 0 ≤ ∏ p ∈ t, (p : ℝ) / (2 * p - 1) := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp' := (Finset.mem_filter.mp (ht_sub hp)).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
    exact div_nonneg (by linarith) (by linarith)
  calc (∏ p ∈ t, (p : ℝ) / (2 * p - 1)) * ∑ c ∈ fiber, ∏ p ∈ t, (1 : ℝ) / p ^ (c.factorization p)
      ≤ (∏ p ∈ t, (p : ℝ) / (2 * p - 1)) * ∏ p ∈ t, ∑ k ∈ Finset.Icc 1 X, (1 : ℝ) / p ^ k :=
        mul_le_mul_of_nonneg_left hsum_in hprod_nonneg
    _ = ∏ p ∈ t, f p := by rw [← Finset.prod_mul_distrib]

private lemma sum_inv_primes_sq_le (X : ℕ) :
    ∑ p ∈ primesUpTo X, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 := by
  have hsub : primesUpTo X ⊆ Finset.Icc 2 (max X 2) := by
    intro p hp
    rw [primesUpTo, Finset.mem_filter, Finset.mem_range] at hp
    rw [Finset.mem_Icc]
    exact ⟨hp.2.two_le, le_trans (by omega) (le_max_left X 2)⟩
  calc ∑ p ∈ primesUpTo X, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ Finset.Icc 2 (max X 2), (1 : ℝ) / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ p ∈ Finset.Icc 2 (max X 2), (1 / ((p : ℝ) - 1) - 1 / p) := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [Finset.mem_Icc] at hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.1
        have hp0 : (0 : ℝ) < p := by linarith
        have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have hrew : 1 / ((p : ℝ) - 1) - 1 / p = 1 / (((p : ℝ) - 1) * p) := by
          field_simp [hpm1.ne', hp0.ne']
          ring
        rw [hrew, one_div_le_one_div (by positivity) (by positivity)]
        nlinarith
    _ = 1 - 1 / ((max X 2 : ℕ) : ℝ) := by
        have htel : ∀ m : ℕ, 2 ≤ m →
            ∑ p ∈ Finset.Icc 2 m, (1 / ((p : ℝ) - 1) - 1 / p) = 1 - 1 / m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ n hn ih =>
            rw [Finset.sum_Icc_succ_top (by omega), ih]
            push_cast; ring
        exact htel (max X 2) (le_max_right X 2)
    _ ≤ 1 := by
        have : 0 ≤ 1 / ((max X 2 : ℕ) : ℝ) := by positivity
        linarith

private lemma prod_mul_sum_h_le (X : ℕ) :
    (∏ p ∈ primesUpTo X, (1 - (2 * (p : ℝ))⁻¹)) *
      ∑ c ∈ Finset.Icc 1 X, hWeight c / (c : ℝ) ≤ Real.exp 3 := by
  have h1 : ∏ p ∈ primesUpTo X, (1 - (2 * (p : ℝ))⁻¹) ≤
      ∏ p ∈ primesUpTo X, Real.exp (-(2 * (p : ℝ))⁻¹) := by
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
    · have hp' := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
      have : (2 * (p : ℝ))⁻¹ ≤ 1 := by rw [inv_le_one₀ (by linarith)]; linarith
      linarith
    · have := Real.add_one_le_exp (-(2 * (p : ℝ))⁻¹)
      linarith
  have h2 : ∏ p ∈ primesUpTo X, (1 + (p : ℝ) / ((2 * p - 1) * (p - 1))) ≤
      ∏ p ∈ primesUpTo X, Real.exp ((p : ℝ) / ((2 * p - 1) * (p - 1))) := by
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
    · have hp' := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
      have hden : 0 < (2 * (p : ℝ) - 1) * (p - 1) := mul_pos (by linarith) (by linarith)
      have hdiv : 0 ≤ (p : ℝ) / ((2 * p - 1) * (p - 1)) := div_nonneg (by linarith) hden.le
      linarith
    · have := Real.add_one_le_exp ((p : ℝ) / ((2 * p - 1) * (p - 1)))
      linarith
  have hnonneg_sum : 0 ≤ ∑ c ∈ Finset.Icc 1 X, hWeight c / (c : ℝ) := by
    refine Finset.sum_nonneg fun c hc => ?_
    have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
    have hnum : 0 ≤ hWeight c := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_nonneg (by linarith) (by linarith)
    exact div_nonneg hnum (by exact_mod_cast (Nat.zero_le c))
  have hsum_diff : ∑ p ∈ primesUpTo X, (-(2 * (p : ℝ))⁻¹ + (p : ℝ) / ((2 * p - 1) * (p - 1))) ≤ 3 := by
    calc ∑ p ∈ primesUpTo X, (-(2 * (p : ℝ))⁻¹ + (p : ℝ) / ((2 * p - 1) * (p - 1)))
        ≤ ∑ p ∈ primesUpTo X, (3 : ℝ) / (p : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
          have hden : (0 : ℝ) < 2 * (p : ℝ) * (2 * p - 1) * (p - 1) :=
            mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)
          have hpsq : (0 : ℝ) < (p : ℝ) ^ 2 := pow_pos (by linarith) 2
          have hrew : -(2 * (p : ℝ))⁻¹ + (p : ℝ) / ((2 * p - 1) * (p - 1)) =
              (3 * p - 1) / (2 * p * (2 * p - 1) * (p - 1)) := by
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have h2p1 : (2 * (p : ℝ) - 1) ≠ 0 := by linarith
            have hp1 : ((p : ℝ) - 1) ≠ 0 := by linarith
            field_simp [hp0, h2p1, hp1]
            ring
          rw [hrew, div_le_div_iff₀ hden hpsq]
          nlinarith [show (0 : ℝ) ≤ (p - 2) * (5 * p ^ 2 + 2 * p - 3) by nlinarith]
      _ = 3 * ∑ p ∈ primesUpTo X, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 3 * 1 := by gcongr; exact sum_inv_primes_sq_le X
      _ = 3 := by ring
  calc (∏ p ∈ primesUpTo X, (1 - (2 * (p : ℝ))⁻¹)) * ∑ c ∈ Finset.Icc 1 X, hWeight c / (c : ℝ)
      ≤ (∏ p ∈ primesUpTo X, Real.exp (-(2 * (p : ℝ))⁻¹)) *
          ∏ p ∈ primesUpTo X, Real.exp ((p : ℝ) / ((2 * p - 1) * (p - 1))) :=
        mul_le_mul h1 ((sum_h_div_le X).trans h2) hnonneg_sum
          (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    _ = ∏ p ∈ primesUpTo X, Real.exp (-(2 * (p : ℝ))⁻¹ + (p : ℝ) / ((2 * p - 1) * (p - 1))) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => (Real.exp_add _ _).symm
    _ = Real.exp (∑ p ∈ primesUpTo X, (-(2 * (p : ℝ))⁻¹ + (p : ℝ) / ((2 * p - 1) * (p - 1)))) :=
        (Real.exp_sum _ _).symm
    _ ≤ Real.exp 3 := Real.exp_le_exp.mpr hsum_diff

end ProductCancellation

section TotientLowerBound

private lemma totient_prod_prime_pows (s : Finset ℕ) (e : ℕ → ℕ)
    (hpr : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p ^ e p).totient = ∏ p ∈ s, (p ^ e p).totient := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t hpt ih =>
    rw [Finset.prod_insert hpt, Finset.prod_insert hpt]
    have hp' := hpr p (Finset.mem_insert_self p t)
    have hcop : (p ^ e p).Coprime (∏ q ∈ t, q ^ e q) := by
      refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
      have hq' := hpr q (Finset.mem_insert_of_mem hq)
      exact ((Nat.coprime_primes hp' hq').mpr (fun h => hpt (h ▸ hq))).pow _ _
    rw [Nat.totient_mul hcop, ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq))]

private lemma totient_div_self_eq_prod (m : ℕ) (hm : 1 ≤ m) :
    (m.totient : ℝ) / m = ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hm
  have hm_eq : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
    Nat.prod_primeFactors_pow_factorization hm_ne
  have htot_eq : m.totient = ∏ p ∈ m.primeFactors, (p ^ m.factorization p).totient := by
    conv_lhs => rw [hm_eq]
    exact totient_prod_prime_pows m.primeFactors m.factorization fun p hp =>
      Nat.prime_of_mem_primeFactors hp
  have hterm : ∀ p ∈ m.primeFactors,
      ((p ^ m.factorization p).totient : ℝ) / (p : ℝ) ^ m.factorization p = 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hge1 : 1 ≤ m.factorization p :=
      hp'.dvd_iff_one_le_factorization hm_ne |>.mp (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.totient_prime_pow hp' (Nat.pos_of_ne_zero (Nat.ne_of_gt hge1))]
    have hk : m.factorization p - 1 + 1 = m.factorization p := Nat.sub_add_cancel hge1
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp'.pos.ne'
    have hpe : (p : ℝ) ^ m.factorization p = (p : ℝ) ^ (m.factorization p - 1) * p := by
      conv_lhs => rw [← hk, pow_succ]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp'.one_lt.le, Nat.cast_one, hpe]
    field_simp [hp0, pow_ne_zero (m.factorization p - 1) hp0]
  have hnum : (m.totient : ℝ) = ∏ p ∈ m.primeFactors, ((p ^ m.factorization p).totient : ℝ) := by
    rw [htot_eq, Nat.cast_prod]
  have hden : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p := by
    conv_lhs => rw [hm_eq]
    simp only [Nat.cast_prod, Nat.cast_pow]
  calc (m.totient : ℝ) / m
      = (∏ p ∈ m.primeFactors, ((p ^ m.factorization p).totient : ℝ)) /
          (∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p) := by rw [hnum, hden]
    _ = ∏ p ∈ m.primeFactors, (((p ^ m.factorization p).totient : ℝ) / (p : ℝ) ^ m.factorization p) := by
        rw [Finset.prod_div_distrib]
    _ = ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := Finset.prod_congr rfl hterm

private lemma div_totient_eq_prod (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (ℓ : ℝ) / ℓ.totient = ∏ p ∈ ℓ.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
  have hdiv := totient_div_self_eq_prod ℓ hℓ
  have hinv : ((ℓ.totient : ℝ) / ℓ)⁻¹ = (∏ p ∈ ℓ.primeFactors, (1 - (p : ℝ)⁻¹))⁻¹ := by rw [hdiv]
  rw [inv_div, ← Finset.prod_inv_distrib] at hinv
  rw [hinv]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hp0, hp1]
  ring

private lemma totient_lower_bound {η : ℝ} (hη0 : 0 < η) :
    let B := ⌈(2 : ℝ) ^ (1 / η)⌉₊
    ∀ m : ℕ, 1 ≤ m → ((2 : ℝ) ^ B)⁻¹ * (m : ℝ) ^ (1 - η) ≤ (m.totient : ℝ) := by
  intro B m hm
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_eq : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
    Nat.prod_primeFactors_pow_factorization hm_ne
  have hrpow_le : ∏ p ∈ m.primeFactors, (p : ℝ) ^ η ≤ (m : ℝ) ^ η := by
    have hprod_eq : (m : ℝ) ^ η = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ m.factorization p) ^ η := by
      conv_lhs => rw [hm_eq]
      simp only [Nat.cast_prod, Nat.cast_pow]
      rw [Real.finsetProd_rpow]
      intro p _
      positivity
    rw [hprod_eq]
    refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_lt.le
    have hge1 : 1 ≤ m.factorization p :=
      hp'.dvd_iff_one_le_factorization hm_ne |>.mp (Nat.dvd_of_mem_primeFactors hp)
    have hle_pow : (p : ℝ) ≤ (p : ℝ) ^ m.factorization p := by
      conv_lhs => rw [← pow_one (p : ℝ)]
      exact pow_le_pow_right₀ hp1 hge1
    exact Real.rpow_le_rpow (by positivity) hle_pow hη0.le
  have hprod_ge : ((2 : ℝ) ^ B)⁻¹ ≤ ∏ p ∈ m.primeFactors, ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ η) := by
    let S1 := m.primeFactors.filter (· ≤ B)
    let S2 := m.primeFactors.filter (B < ·)
    have hpart : m.primeFactors = S1 ∪ S2 := by
      ext p
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        rcases le_or_gt p B with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    rw [hpart, Finset.prod_union hdisj]
    have hS2 : 1 ≤ ∏ p ∈ S2, ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ η) := by
      refine Finset.one_le_prod fun p hp => ?_
      have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
      have hBlt : B < p := (Finset.mem_filter.mp hp).2
      have h2rpow : (2 : ℝ) ^ (1 / η) ≤ p := by
        have h1 : (2 : ℝ) ^ (1 / η) ≤ B := Nat.le_ceil _
        exact h1.trans (by exact_mod_cast hBlt.le)
      have hp_eta : (2 : ℝ) ≤ (p : ℝ) ^ η := by
        have h3 := Real.rpow_le_rpow (by positivity) h2rpow hη0.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη0.ne', Real.rpow_one] at h3
        exact h3
      have hhalf : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
        have : (p : ℝ)⁻¹ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
        linarith
      nlinarith
    have hS1 : ((2 : ℝ) ^ B)⁻¹ ≤ ∏ p ∈ S1, ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ η) := by
      have heach : ∀ p ∈ S1, (1 / 2 : ℝ) ≤ (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ η := by
        intro p hp
        have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
        have hhalf : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
          have : (p : ℝ)⁻¹ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
          linarith
        have hp_eta : 1 ≤ (p : ℝ) ^ η := Real.one_le_rpow (by linarith) hη0.le
        nlinarith
      have hcard : S1.card ≤ B := by
        have hsub : S1 ⊆ Finset.Icc 1 B := by
          intro p hp
          rw [Finset.mem_Icc]
          have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          exact ⟨hp'.pos, (Finset.mem_filter.mp hp).2⟩
        exact (Finset.card_le_card hsub).trans (by simp)
      calc ((2 : ℝ) ^ B)⁻¹
          = (1 / 2 : ℝ) ^ B := by rw [one_div, inv_pow]
        _ ≤ (1 / 2 : ℝ) ^ S1.card := pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
        _ = ∏ _p ∈ S1, (1 / 2 : ℝ) := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ S1, ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ η) :=
            Finset.prod_le_prod (fun _ _ => by norm_num) heach
    have hS1_nonneg : 0 ≤ ∏ p ∈ S1, ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ η) :=
      le_trans (by positivity) hS1
    calc ((2 : ℝ) ^ B)⁻¹
        = ((2 : ℝ) ^ B)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (∏ p ∈ S1, ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ η)) *
            ∏ p ∈ S2, ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ η) :=
          mul_le_mul hS1 hS2 (by norm_num) hS1_nonneg
  have hmain : ((2 : ℝ) ^ B)⁻¹ ≤ ((m.totient : ℝ) / m) * (m : ℝ) ^ η := by
    calc ((2 : ℝ) ^ B)⁻¹
        ≤ ∏ p ∈ m.primeFactors, ((1 - (p : ℝ)⁻¹) * (p : ℝ) ^ η) := hprod_ge
      _ = (∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹)) * ∏ p ∈ m.primeFactors, (p : ℝ) ^ η :=
          Finset.prod_mul_distrib
      _ = ((m.totient : ℝ) / m) * ∏ p ∈ m.primeFactors, (p : ℝ) ^ η := by
          rw [totient_div_self_eq_prod m hm]
      _ ≤ ((m.totient : ℝ) / m) * (m : ℝ) ^ η := by
          refine mul_le_mul_of_nonneg_left hrpow_le ?_
          positivity
  have hrpow_sub : (m : ℝ) ^ (1 - η) = (m : ℝ) / (m : ℝ) ^ η := by
    rw [Real.rpow_sub hm_pos, Real.rpow_one]
  rw [hrpow_sub]
  have hmeta : (0 : ℝ) < (m : ℝ) ^ η := Real.rpow_pos_of_pos hm_pos η
  have hmul_eq : ((m.totient : ℝ) / m * (m : ℝ) ^ η) * m / (m : ℝ) ^ η = (m.totient : ℝ) := by
    field_simp [hm_pos.ne', hmeta.ne']
  calc ((2 : ℝ) ^ B)⁻¹ * ((m : ℝ) / (m : ℝ) ^ η)
      = ((2 : ℝ) ^ B)⁻¹ * (m : ℝ) / (m : ℝ) ^ η := by ring
    _ ≤ ((m.totient : ℝ) / (m : ℝ) * (m : ℝ) ^ η) * (m : ℝ) / (m : ℝ) ^ η :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmain hm_pos.le) hmeta.le
    _ = (m.totient : ℝ) := hmul_eq

end TotientLowerBound

section SelbergSieve

private lemma coprime_mod_left_iff (n m : ℕ) : n.Coprime m ↔ (n % m).Coprime m := by
  simp only [Nat.Coprime]
  rw [Nat.gcd_comm n m, Nat.gcd_comm (n % m) m, Nat.gcd_rec m n, Nat.gcd_comm]

private lemma card_block_coprime_eq_totient (m a : ℕ) (hm : 0 < m) :
    ((Finset.Ioc a (a + m)).filter (·.Coprime m)).card = m.totient := by
  let φ : ℕ → ℕ := fun n => n % m
  have hinj : Set.InjOn φ (Finset.Ioc a (a + m) : Set ℕ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_Ioc] at hx hy
    have hdiv : m ∣ (max x y - min x y) := by
      rcases le_total x y with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]
        exact (Nat.modEq_iff_dvd' hle).mp hxy
      · rw [max_eq_left hle, min_eq_right hle]
        exact (Nat.modEq_iff_dvd' hle).mp hxy.symm
    have hlt : max x y - min x y < m := by omega
    have h0 : max x y - min x y = 0 := Nat.eq_zero_of_dvd_of_lt hdiv hlt
    omega
  have himg : (Finset.Ioc a (a + m)).image φ = Finset.range m := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro r hr
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (Nat.mod_lt n hm)
    · rw [Finset.card_image_of_injOn hinj, Nat.card_Ioc, Finset.card_range]
      omega
  have hfilter : ((Finset.Ioc a (a + m)).filter (·.Coprime m)).image φ =
      (Finset.range m).filter (·.Coprime m) := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨n, ⟨hn, hnc⟩, rfl⟩
      exact ⟨by rw [← himg]; exact Finset.mem_image_of_mem φ hn, (coprime_mod_left_iff n m).mp hnc⟩
    · rintro ⟨hr, hrc⟩
      rw [← himg, Finset.mem_image] at hr
      obtain ⟨n, hn, rfl⟩ := hr
      exact ⟨n, ⟨hn, (coprime_mod_left_iff n m).mpr hrc⟩, rfl⟩
  have hinj2 : Set.InjOn φ (((Finset.Ioc a (a + m)).filter (·.Coprime m)) : Set ℕ) :=
    hinj.mono fun _ hx => (Finset.mem_filter.mp hx).1
  calc ((Finset.Ioc a (a + m)).filter (·.Coprime m)).card
      = (((Finset.Ioc a (a + m)).filter (·.Coprime m)).image φ).card :=
        (Finset.card_image_of_injOn hinj2).symm
    _ = ((Finset.range m).filter (·.Coprime m)).card := by rw [hfilter]
    _ = m.totient := by
        rw [Nat.totient_eq_card_coprime]
        congr 1; ext x; simp [Nat.coprime_comm]

private lemma sum_inv_coprime_ge (m z : ℕ) (hm : 2 ≤ m) (hz : m ≤ z) :
    (m.totient : ℝ) / m * Real.log ((z : ℝ) / m) ≤
      ∑ n ∈ (Finset.Icc 1 z).filter (·.Coprime m), (1 : ℝ) / n := by
  let K := z / m
  have hm_pos : 0 < m := by omega
  have hK : 1 ≤ K := Nat.div_pos hz hm_pos
  let B (b : ℕ) : Finset ℕ := (Finset.Ioc ((b - 1) * m) (b * m)).filter (·.Coprime m)
  have hdisj : (Finset.Icc 1 K : Set ℕ).PairwiseDisjoint B := by
    intro a _ b _ hab
    change Disjoint (B a) (B b)
    rw [Finset.disjoint_left]
    intro n hna hnb
    simp only [B, Finset.mem_filter, Finset.mem_Ioc] at hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : a * m ≤ (b - 1) * m := Nat.mul_le_mul_right m (by omega)
      omega
    · have : b * m ≤ (a - 1) * m := Nat.mul_le_mul_right m (by omega)
      omega
  have hsub : (Finset.Icc 1 K).biUnion B ⊆ (Finset.Icc 1 z).filter (·.Coprime m) := by
    intro n hn
    obtain ⟨b, hb, hnb⟩ := Finset.mem_biUnion.mp hn
    rw [Finset.mem_Icc] at hb
    simp only [B, Finset.mem_filter, Finset.mem_Ioc] at hnb
    have hbm : b * m ≤ z := (Nat.mul_le_mul_right m hb.2).trans (Nat.div_mul_le_self z m)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnb.1.2.trans hbm⟩, hnb.2⟩
  have hcardB : ∀ b ∈ Finset.Icc 1 K, (B b).card = m.totient := by
    intro b hb
    rw [Finset.mem_Icc] at hb
    have hbe : b * m = (b - 1) * m + m := by
      have : b = (b - 1) + 1 := by omega
      nth_rw 1 [this]
      ring
    dsimp [B]
    rw [hbe]
    exact card_block_coprime_eq_totient m ((b - 1) * m) hm_pos
  have hblock : ∀ b ∈ Finset.Icc 1 K,
      ((m.totient : ℝ) / m) * ((1 : ℝ) / b) ≤ ∑ n ∈ B b, (1 : ℝ) / n := by
    intro b hb
    have hb' := Finset.mem_Icc.mp hb
    have hbpos : (0 : ℝ) < b := by exact_mod_cast hb'.1
    have hmp : (0 : ℝ) < m := by exact_mod_cast hm_pos
    calc ((m.totient : ℝ) / m) * ((1 : ℝ) / b)
        = (m.totient : ℝ) * (1 / ((b * m : ℕ) : ℝ)) := by push_cast; ring
      _ = ∑ _n ∈ B b, (1 / ((b * m : ℕ) : ℝ)) := by
          rw [Finset.sum_const, hcardB b hb, nsmul_eq_mul]
      _ ≤ ∑ n ∈ B b, (1 : ℝ) / n := by
          refine Finset.sum_le_sum fun n hn => ?_
          simp only [B, Finset.mem_filter, Finset.mem_Ioc] at hn
          have hnpos : 0 < n := by omega
          exact one_div_le_one_div_of_le (by exact_mod_cast hnpos) (by exact_mod_cast hn.1.2)
  have hsum_bi : ∑ b ∈ Finset.Icc 1 K, ((m.totient : ℝ) / m) * ((1 : ℝ) / b) ≤
      ∑ n ∈ (Finset.Icc 1 z).filter (·.Coprime m), (1 : ℝ) / n := by
    calc ∑ b ∈ Finset.Icc 1 K, ((m.totient : ℝ) / m) * ((1 : ℝ) / b)
        ≤ ∑ b ∈ Finset.Icc 1 K, ∑ n ∈ B b, (1 : ℝ) / n := Finset.sum_le_sum hblock
      _ = ∑ n ∈ (Finset.Icc 1 K).biUnion B, (1 : ℝ) / n := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑ n ∈ (Finset.Icc 1 z).filter (·.Coprime m), (1 : ℝ) / n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hlog_le : Real.log ((z : ℝ) / m) ≤ Real.log ((K + 1 : ℕ) : ℝ) := by
    have hz_pos : (0 : ℝ) < (z : ℝ) / m :=
      div_pos (by exact_mod_cast (by omega : 0 < z)) (by exact_mod_cast hm_pos)
    refine Real.log_le_log hz_pos ?_
    have hz_lt : z < (K + 1) * m := by
      have hdiv := Nat.div_add_mod z m
      change m * K + z % m = z at hdiv
      have hmod : z % m < m := Nat.mod_lt z hm_pos
      nlinarith
    have hzR : (z : ℝ) < ((K + 1 : ℕ) : ℝ) * m := by exact_mod_cast hz_lt
    exact (div_le_iff₀ (by positivity)).mpr hzR.le
  calc (m.totient : ℝ) / m * Real.log ((z : ℝ) / m)
      ≤ (m.totient : ℝ) / m * Real.log ((K + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ ≤ (m.totient : ℝ) / m * ∑ b ∈ Finset.Icc 1 K, (1 : ℝ) / b :=
        mul_le_mul_of_nonneg_left (log_add_one_le_sum_inv_nat K) (by positivity)
    _ = ∑ b ∈ Finset.Icc 1 K, ((m.totient : ℝ) / m) * ((1 : ℝ) / b) := Finset.mul_sum _ _ _
    _ ≤ ∑ n ∈ (Finset.Icc 1 z).filter (·.Coprime m), (1 : ℝ) / n := hsum_bi

private lemma squarefree_prod_primeFactors (n : ℕ) :
    Squarefree (∏ p ∈ n.primeFactors, p) := by
  classical
  have h : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p t hpt ih =>
      rw [Finset.prod_insert hpt]
      have hp := hs p (Finset.mem_insert_self p t)
      have hcop : p.Coprime (∏ q ∈ t, q) :=
        Nat.coprime_prod_right_iff.mpr fun q hq =>
          (Nat.coprime_primes hp (hs q (Finset.mem_insert_of_mem hq))).mpr (fun h => hpt (h ▸ hq))
      exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih fun q hq => hs q (Finset.mem_insert_of_mem hq)⟩
  exact h n.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

private lemma primeFactors_rad (n : ℕ) :
    (∏ p ∈ n.primeFactors, p).primeFactors = n.primeFactors := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  ext q
  rw [Nat.mem_primeFactors]
  simp only [ne_eq, hpos.ne', not_false_eq_true, and_true]
  constructor
  · rintro ⟨hq, hqdvd⟩
    obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hqdvd
    have hp' := Nat.prime_of_mem_primeFactors hp
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp').mp hqp
    exact heq ▸ hp
  · intro hq
    exact ⟨Nat.prime_of_mem_primeFactors hq, Finset.dvd_prod_of_mem id hq⟩

private lemma eq_prod_primeFactors_of_squarefree {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hsq : Squarefree ℓ) :
    ℓ = ∏ p ∈ ℓ.primeFactors, p := by
  have h0 := Nat.prod_primeFactors_pow_factorization (Nat.ne_of_gt hℓ1)
  conv_lhs => rw [h0]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hge1 : 1 ≤ ℓ.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization (Nat.ne_of_gt hℓ1) |>.mp
      (Nat.dvd_of_mem_primeFactors hp)
  have hle1 : ℓ.factorization p ≤ 1 := by
    by_contra! hgt
    have hdvd2 : p * p ∣ ℓ := by
      rw [← sq]
      exact dvd_trans (Nat.pow_dvd_pow p hgt) (Nat.ordProj_dvd ℓ p)
    exact Nat.not_prime_one (isUnit_iff_eq_one.mp (hsq p hdvd2) ▸ Nat.prime_of_mem_primeFactors hp)
  rw [show ℓ.factorization p = 1 by omega, pow_one]

private lemma sum_inv_coprime_le_G (m z : ℕ) :
    ∑ n ∈ (Finset.Icc 1 z).filter (·.Coprime m), (1 : ℝ) / n ≤
      ∑ ℓ ∈ (Finset.Icc 1 z).filter (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime m), (1 : ℝ) / ℓ.totient := by
  let D := (Finset.Icc 1 z).filter (fun ℓ => Squarefree ℓ ∧ ℓ.Coprime m)
  let rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p
  have hmap : ∀ n ∈ (Finset.Icc 1 z).filter (·.Coprime m), rad n ∈ D := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hrad_dvd : rad n ∣ n := by
      have hn_eq := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
      conv_rhs => rw [hn_eq]
      refine Finset.prod_dvd_prod_of_dvd id _ fun p hp => ?_
      have hge1 : 1 ≤ n.factorization p :=
        (Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization (by omega) |>.mp
          (Nat.dvd_of_mem_primeFactors hp)
      conv_lhs => rw [← pow_one p]
      exact Nat.pow_dvd_pow p hge1
    have hrad_pos : 0 < rad n :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hrad_le : rad n ≤ z := (Nat.le_of_dvd hn.1.1 hrad_dvd).trans hn.1.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrad_pos, hrad_le⟩,
      squarefree_prod_primeFactors n, hn.2.coprime_dvd_left hrad_dvd⟩
  have hfiber : ∑ n ∈ (Finset.Icc 1 z).filter (·.Coprime m), (1 : ℝ) / n =
      ∑ ℓ ∈ D, ∑ n ∈ ((Finset.Icc 1 z).filter (·.Coprime m)).filter (fun n => rad n = ℓ), (1 : ℝ) / n :=
    (Finset.sum_fiberwise_of_maps_to hmap _).symm
  rw [hfiber]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  have hℓD := Finset.mem_filter.mp hℓ
  have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓD.1).1
  let fiber := ((Finset.Icc 1 z).filter (·.Coprime m)).filter (fun n => rad n = ℓ)
  have hinj : Set.InjOn (fun (n : ℕ) (p : ℓ.primeFactors) => Nat.factorization n p.1 - 1) (fiber : Set ℕ) := by
    intro n1 hn1 n2 hn2 heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
    dsimp only [rad] at hn1 hn2
    have hpf1 : n1.primeFactors = ℓ.primeFactors := by
      rw [← primeFactors_rad n1, hn1.2]
    have hpf2 : n2.primeFactors = ℓ.primeFactors := by
      rw [← primeFactors_rad n2, hn2.2]
    have h1 : n1 = ∏ p ∈ ℓ.primeFactors, p ^ n1.factorization p := by
      have h0 := Nat.prod_primeFactors_pow_factorization (by omega : n1 ≠ 0)
      rwa [hpf1] at h0
    have h2 : n2 = ∏ p ∈ ℓ.primeFactors, p ^ n2.factorization p := by
      have h0 := Nat.prod_primeFactors_pow_factorization (by omega : n2 ≠ 0)
      rwa [hpf2] at h0
    rw [h1, h2]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : p ∈ n1.primeFactors := hpf1 ▸ hp
    have hp2 : p ∈ n2.primeFactors := hpf2 ▸ hp
    have hge1 : 1 ≤ n1.factorization p :=
      (Nat.prime_of_mem_primeFactors hp1).dvd_iff_one_le_factorization (by omega) |>.mp
        (Nat.dvd_of_mem_primeFactors hp1)
    have hge2 : 1 ≤ n2.factorization p :=
      (Nat.prime_of_mem_primeFactors hp2).dvd_iff_one_le_factorization (by omega) |>.mp
        (Nat.dvd_of_mem_primeFactors hp2)
    have hval := congrFun heq ⟨p, hp⟩
    dsimp only at hval
    have : n1.factorization p = n2.factorization p := by omega
    rw [this]
  have himg : fiber.image (fun (n : ℕ) (p : ℓ.primeFactors) => Nat.factorization n p.1 - 1) ⊆
      Fintype.piFinset (fun _ : ℓ.primeFactors => Finset.range (z + 1)) := by
    intro e he
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Fintype.mem_piFinset]
    rintro ⟨p, hp⟩
    dsimp only
    rw [Finset.mem_range]
    have hp' := Nat.prime_of_mem_primeFactors hp
    have h1 : n.factorization p ≤ 2 ^ n.factorization p := Nat.lt_two_pow_self.le
    have h2 : 2 ^ n.factorization p ≤ p ^ n.factorization p := Nat.pow_le_pow_left hp'.two_le _
    have h3 : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn.1.1.1 (Nat.ordProj_dvd n p)
    omega
  have hℓ_eq : ℓ = ∏ p ∈ ℓ.primeFactors, p := eq_prod_primeFactors_of_squarefree hℓ1 hℓD.2.1
  have hsum_fiber : ∑ n ∈ fiber, (1 : ℝ) / n =
      (1 / (ℓ : ℝ)) * ∑ n ∈ fiber, ∏ p : ℓ.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (Nat.factorization n p.1 - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hn
    dsimp only [rad] at hn
    have hpf : n.primeFactors = ℓ.primeFactors := by rw [← primeFactors_rad n, hn.2]
    have h0 : n = ∏ p ∈ ℓ.primeFactors, p ^ n.factorization p := by
      have hx := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
      rwa [hpf] at hx
    have hsplit : ∏ p ∈ ℓ.primeFactors, p ^ n.factorization p =
        ℓ * ∏ p ∈ ℓ.primeFactors, p ^ (n.factorization p - 1) := by
      conv_rhs => arg 1; rw [hℓ_eq]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : p ∈ n.primeFactors := hpf ▸ hp
      have hge1 : 1 ≤ n.factorization p :=
        (Nat.prime_of_mem_primeFactors hp1).dvd_iff_one_le_factorization (by omega) |>.mp
          (Nat.dvd_of_mem_primeFactors hp1)
      have hsum_exp : 1 + (n.factorization p - 1) = n.factorization p := by omega
      conv_lhs => rw [← hsum_exp, pow_add, pow_one]
    have hn_eq : (n : ℝ) = (ℓ : ℝ) * ∏ p : ℓ.primeFactors, (p.1 : ℝ) ^ (Nat.factorization n p.1 - 1) := by
      conv_lhs => rw [h0, hsplit]
      push_cast
      congr 1
      exact (Finset.prod_coe_sort ℓ.primeFactors
        (fun p => (p : ℝ) ^ (Nat.factorization n p - 1))).symm
    rw [hn_eq, div_eq_mul_inv, one_mul, mul_inv, ← Finset.prod_inv_distrib]
    rw [div_eq_mul_inv, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun p _ => (one_div _).symm
  have hprod_sum : ∑ n ∈ fiber, ∏ p : ℓ.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (Nat.factorization n p.1 - 1) ≤
      ∏ p ∈ ℓ.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    calc ∑ n ∈ fiber, ∏ p : ℓ.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (Nat.factorization n p.1 - 1)
        = ∑ e ∈ fiber.image (fun (n : ℕ) (p : ℓ.primeFactors) => Nat.factorization n p.1 - 1),
            ∏ p : ℓ.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (e p) := by
          rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      _ ≤ ∑ e ∈ Fintype.piFinset (fun _ : ℓ.primeFactors => Finset.range (z + 1)),
            ∏ p : ℓ.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (e p) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
      _ = ∏ p : ℓ.primeFactors, ∑ j ∈ Finset.range (z + 1), (1 : ℝ) / (p.1 : ℝ) ^ j :=
          (Finset.prod_univ_sum (fun _ : ℓ.primeFactors => Finset.range (z + 1))
            (fun (p : ℓ.primeFactors) j => (1 : ℝ) / (p.1 : ℝ) ^ j)).symm
      _ = ∏ p ∈ ℓ.primeFactors, ∑ j ∈ Finset.range (z + 1), (1 : ℝ) / (p : ℝ) ^ j :=
          Finset.prod_coe_sort ℓ.primeFactors
            (fun p => ∑ j ∈ Finset.range (z + 1), (1 : ℝ) / (p : ℝ) ^ j)
      _ ≤ ∏ p ∈ ℓ.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
          refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun p hp => ?_
          have hp' := Nat.prime_of_mem_primeFactors hp
          rw [Finset.range_eq_Ico]
          have hsplit : Finset.Ico 0 (z + 1) = insert 0 (Finset.Icc 1 z) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          simp only [pow_zero, div_one]
          exact add_le_add_right (geom_sum_inv_le p z hp'.two_le) 1
  calc ∑ n ∈ fiber, (1 : ℝ) / n
      = (1 / (ℓ : ℝ)) * ∑ n ∈ fiber, ∏ p : ℓ.primeFactors, (1 : ℝ) / (p.1 : ℝ) ^ (Nat.factorization n p.1 - 1) :=
        hsum_fiber
    _ ≤ (1 / (ℓ : ℝ)) * ∏ p ∈ ℓ.primeFactors, (1 + 1 / ((p : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hprod_sum (by positivity)
    _ = (1 / (ℓ : ℝ)) * ((ℓ : ℝ) / ℓ.totient) := by rw [div_totient_eq_prod ℓ hℓ1]
    _ = 1 / ℓ.totient := by
        have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hℓ1)
        field_simp [hℓ0]

private lemma card_block_mod_dvd (s m L r : ℕ) (hm : 0 < m) (hL : 0 < L) (hcop : L.Coprime m) :
    ((Finset.Ioc s (s + m * L)).filter (fun n => n ≡ r [MOD m] ∧ L ∣ n)).card = 1 := by
  let φ : ℕ → ℕ × ℕ := fun n => (n % m, n % L)
  have hcop_mL : m.Coprime L := hcop.symm
  have hinj : Set.InjOn φ (Finset.Ioc s (s + m * L) : Set ℕ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_Ioc] at hx hy
    have h1 : x ≡ y [MOD m] := congrArg Prod.fst hxy
    have h2 : x ≡ y [MOD L] := congrArg Prod.snd hxy
    have h3 : x ≡ y [MOD m * L] := (Nat.modEq_and_modEq_iff_modEq_mul hcop_mL).mp ⟨h1, h2⟩
    have hdiv : m * L ∣ (max x y - min x y) := by
      rcases le_total x y with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]; exact (Nat.modEq_iff_dvd' hle).mp h3
      · rw [max_eq_left hle, min_eq_right hle]; exact (Nat.modEq_iff_dvd' hle).mp h3.symm
    have hlt : max x y - min x y < m * L := by omega
    have h0 : max x y - min x y = 0 := Nat.eq_zero_of_dvd_of_lt hdiv hlt
    omega
  have himg : (Finset.Ioc s (s + m * L)).image φ = Finset.range m ×ˢ Finset.range L := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hm),
        Finset.mem_range.mpr (Nat.mod_lt n hL)⟩
    · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, Finset.card_range,
        Nat.card_Ioc]
      omega
  have htarget : (r % m, 0) ∈ Finset.range m ×ˢ Finset.range L :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hm), Finset.mem_range.mpr hL⟩
  rw [← himg, Finset.mem_image] at htarget
  obtain ⟨n0, hn0, hn0_eq⟩ := htarget
  have hsingle : (Finset.Ioc s (s + m * L)).filter (fun n => n ≡ r [MOD m] ∧ L ∣ n) = {n0} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, hmod, hdvd⟩
      apply hinj hn hn0
      have hn_eq : φ n = (r % m, 0) := Prod.ext hmod (Nat.mod_eq_zero_of_dvd hdvd)
      exact hn_eq.trans hn0_eq.symm
    · rintro rfl
      refine ⟨hn0, ?_, ?_⟩
      · exact congrArg Prod.fst hn0_eq
      · exact Nat.dvd_of_mod_eq_zero (congrArg Prod.snd hn0_eq)
  rw [hsingle, Finset.card_singleton]

private lemma card_Ioc_mod_dvd_sub_le (Q r m L : ℕ) (hm : 0 < m) (hL : 0 < L) (hcop : L.Coprime m) :
    |(((Finset.Ioc Q (2 * Q)).filter (fun n => n ≡ r [MOD m] ∧ L ∣ n)).card : ℝ) -
      (Q : ℝ) / (m * L)| ≤ 1 := by
  let q := Q / (m * L)
  let B (b : ℕ) : Finset ℕ :=
    (Finset.Ioc (Q + b * (m * L)) (Q + (b + 1) * (m * L))).filter (fun n => n ≡ r [MOD m] ∧ L ∣ n)
  have hdisj : (Finset.range q : Set ℕ).PairwiseDisjoint B := by
    intro a _ b _ hab
    change Disjoint (B a) (B b)
    rw [Finset.disjoint_left]
    intro n hna hnb
    simp only [B, Finset.mem_filter, Finset.mem_Ioc] at hna hnb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have : (a + 1) * (m * L) ≤ b * (m * L) := Nat.mul_le_mul_right (m * L) (by omega)
      omega
    · have : (b + 1) * (m * L) ≤ a * (m * L) := Nat.mul_le_mul_right (m * L) (by omega)
      omega
  let S := (Finset.Ioc Q (2 * Q)).filter (fun n => n ≡ r [MOD m] ∧ L ∣ n)
  have hlo : (Finset.range q).biUnion B ⊆ S := by
    intro n hn
    obtain ⟨b, hb, hnb⟩ := Finset.mem_biUnion.mp hn
    rw [Finset.mem_range] at hb
    simp only [B, Finset.mem_filter, Finset.mem_Ioc] at hnb
    have h1 : (b + 1) * (m * L) ≤ q * (m * L) := Nat.mul_le_mul_right (m * L) hb
    have h2 : q * (m * L) ≤ Q := Nat.div_mul_le_self Q (m * L)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hnb.2⟩
  have hcard_each : ∀ b : ℕ, (B b).card = 1 := by
    intro b
    dsimp [B]
    have hid : Q + (b + 1) * (m * L) = (Q + b * (m * L)) + m * L := by ring
    rw [hid]
    exact card_block_mod_dvd (Q + b * (m * L)) m L r hm hL hcop
  have hcard_lo : q ≤ S.card := by
    calc q = ∑ _b ∈ Finset.range q, 1 := by simp
      _ = ∑ b ∈ Finset.range q, (B b).card := Finset.sum_congr rfl fun b _ => (hcard_each b).symm
      _ = ((Finset.range q).biUnion B).card := (Finset.card_biUnion hdisj).symm
      _ ≤ S.card := Finset.card_le_card hlo
  have hQ_lt : Q < (q + 1) * (m * L) := by
    have hdiv := Nat.div_add_mod Q (m * L)
    change m * L * q + Q % (m * L) = Q at hdiv
    have hmod : Q % (m * L) < m * L := Nat.mod_lt Q (Nat.mul_pos hm hL)
    nlinarith
  have hhi : S ⊆ (Finset.range (q + 1)).biUnion B := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    let k := (n - Q - 1) / (m * L)
    have hk_le : k ≤ q := by
      have hk_div : n - Q - 1 < (q + 1) * (m * L) := by omega
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hk_div))
    have hmL : 0 < m * L := Nat.mul_pos hm hL
    have hk_mod := Nat.div_add_mod (n - Q - 1) (m * L)
    change m * L * k + (n - Q - 1) % (m * L) = n - Q - 1 at hk_mod
    have hk_mul : m * L * k = k * (m * L) := mul_comm (m * L) k
    have hmod_lt : (n - Q - 1) % (m * L) < m * L := Nat.mod_lt _ hmL
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hn.2⟩⟩
    · have hk1 : k * (m * L) ≤ n - Q - 1 := by omega
      omega
    · have hk2 : n - Q - 1 < (k + 1) * (m * L) := by
        have : (k + 1) * (m * L) = k * (m * L) + m * L := by ring
        omega
      omega
  have hcard_hi : S.card ≤ q + 1 := by
    calc S.card ≤ ((Finset.range (q + 1)).biUnion B).card := Finset.card_le_card hhi
      _ ≤ ∑ b ∈ Finset.range (q + 1), (B b).card := Finset.card_biUnion_le
      _ = ∑ _b ∈ Finset.range (q + 1), 1 := Finset.sum_congr rfl fun b _ => hcard_each b
      _ = q + 1 := by simp
  have hqR_lo : (q : ℝ) ≤ (Q : ℝ) / (m * L) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show q * (m * L) ≤ Q by rw [mul_comm]; exact Nat.mul_div_le Q (m * L))
  have hqR_hi : (Q : ℝ) / (m * L) < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast hQ_lt
  have hSlo : (q : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard_lo
  have hShi : (S.card : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hcard_hi
  change |(S.card : ℝ) - (Q : ℝ) / (m * L)| ≤ 1
  rw [abs_le]
  constructor <;> linarith

private lemma sum_divisors_moebius_eq_ite (r : ℕ) :
    ∑ s ∈ r.divisors, (ArithmeticFunction.moebius s : ℝ) = if r = 1 then 1 else 0 := by
  have hz := congrArg (fun f : ArithmeticFunction ℤ => f r) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hz
  have hreal := congrArg (fun x : ℤ => (x : ℝ)) hz
  push_cast at hreal
  simpa using hreal

private lemma div_totient_eq_sum_inv_totient {d : ℕ} (hd : 1 ≤ d) (hsq : Squarefree d) :
    (d : ℝ) / d.totient = ∑ u ∈ d.divisors, (1 : ℝ) / u.totient := by
  rw [div_totient_eq_prod d hd, Finset.prod_one_add]
  let φ : Finset ℕ → ℕ := fun t => ∏ p ∈ t, p
  have hd_eq : d = ∏ p ∈ d.primeFactors, p := eq_prod_primeFactors_of_squarefree hd hsq
  have hmap : ∀ t ∈ d.primeFactors.powerset, φ t ∈ d.divisors := by
    intro t ht
    rw [Finset.mem_powerset] at ht
    have hdvd : φ t ∣ d := by
      conv_rhs => rw [hd_eq]
      exact Finset.prod_dvd_prod_of_subset t d.primeFactors id ht
    exact Nat.mem_divisors.mpr ⟨hdvd, Nat.ne_of_gt hd⟩
  have hinj : Set.InjOn φ (d.primeFactors.powerset : Set (Finset ℕ)) := by
    intro t1 ht1 t2 ht2 heq
    rw [Finset.mem_coe, Finset.mem_powerset] at ht1 ht2
    have hpf : ∀ t ⊆ d.primeFactors, (φ t).primeFactors = t := by
      intro t ht
      have hpos : 0 < φ t := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (ht hp)).pos
      ext q
      rw [Nat.mem_primeFactors]
      simp only [ne_eq, hpos.ne', not_false_eq_true, and_true]
      constructor
      · rintro ⟨hq, hqdvd⟩
        obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hqdvd
        have hp' := Nat.prime_of_mem_primeFactors (ht hp)
        exact (Nat.prime_dvd_prime_iff_eq hq hp').mp hqp ▸ hp
      · intro hq
        exact ⟨Nat.prime_of_mem_primeFactors (ht hq), Finset.dvd_prod_of_mem id hq⟩
    rw [← hpf t1 ht1, ← hpf t2 ht2, heq]
  have hsurj : (d.primeFactors.powerset).image φ = d.divisors := by
    ext u
    simp only [Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hmap t (Finset.mem_powerset.mpr ht)
    · intro hu
      rw [Nat.mem_divisors] at hu
      have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hu; omega
      refine ⟨u.primeFactors, Nat.primeFactors_mono hu.1 hu.2, ?_⟩
      exact (eq_prod_primeFactors_of_squarefree hu_pos (hsq.squarefree_of_dvd hu.1)).symm
  have hterm : ∀ t ∈ d.primeFactors.powerset,
      ∏ i ∈ t, (1 : ℝ) / ((i : ℝ) - 1) = (1 : ℝ) / (φ t).totient := by
    intro t ht
    rw [Finset.mem_powerset] at ht
    have hpr : ∀ p ∈ t, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (ht hp)
    have htot : (φ t).totient = ∏ p ∈ t, (p - 1) := by
      have h1 := totient_prod_prime_pows t (fun _ => 1) hpr
      simp only [pow_one] at h1
      rw [h1]
      refine Finset.prod_congr rfl fun p hp => Nat.totient_prime (hpr p hp)
    rw [htot]
    push_cast
    simp only [one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (hpr p hp).one_lt.le, Nat.cast_one]
  calc ∑ t ∈ d.primeFactors.powerset, ∏ i ∈ t, (1 : ℝ) / ((i : ℝ) - 1)
      = ∑ t ∈ d.primeFactors.powerset, (1 : ℝ) / (φ t).totient := Finset.sum_congr rfl hterm
    _ = ∑ u ∈ (d.primeFactors.powerset).image φ, (1 : ℝ) / u.totient :=
        (Finset.sum_image (f := fun u : ℕ => (1 : ℝ) / u.totient) fun x hx y hy h => hinj hx hy h).symm
    _ = ∑ u ∈ d.divisors, (1 : ℝ) / u.totient := by rw [hsurj]

private lemma selberg_primes_ap (m Q r : ℕ) (hm : 20 ≤ m) (hQ : m ^ 10 ≤ Q) (_hcop : r.Coprime m) :
    (((Finset.Ioc Q (2 * Q)).filter (fun p => p.Prime ∧ p ≡ r [MOD m])).card : ℝ) ≤
      7 * (Q : ℝ) / ((m.totient : ℝ) * Real.log Q) := by
  have hm_pos : 0 < m := by omega
  have hQ_pos : 0 < Q := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hQ; exact absurd hQ (Nat.not_le_of_lt (pow_pos hm_pos 10))
  have hmR : (20 : ℝ) ≤ m := by exact_mod_cast hm
  have hQR : (m : ℝ) ^ 10 ≤ Q := by exact_mod_cast hQ
  have hQm_pos : (0 : ℝ) < (Q : ℝ) / m := by positivity
  let z : ℕ := ⌊((Q : ℝ) / m) ^ ((1 : ℝ) / 3)⌋₊
  have hz_rpow : ((m : ℝ) ^ 3) ≤ ((Q : ℝ) / m) ^ ((1 : ℝ) / 3) := by
    have h1 : (m : ℝ) ^ 9 ≤ (Q : ℝ) / m := by
      rw [le_div_iff₀ (by positivity)]
      linarith [show (m : ℝ) ^ 9 * m = (m : ℝ) ^ 10 by ring]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / 3)
    have h3 : ((m : ℝ) ^ 9) ^ ((1 : ℝ) / 3) = (m : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [h3] at h2
  have hm3_le_z : m ^ 3 ≤ z := Nat.le_floor (by exact_mod_cast hz_rpow)
  have hz_ge : 8000 ≤ z := by
    calc 8000 = 20 ^ 3 := by norm_num
      _ ≤ m ^ 3 := Nat.pow_le_pow_left hm 3
      _ ≤ z := hm3_le_z
  have hz_pos : 1 ≤ z := by omega
  have hz_lt_Q : z < Q := by
    have hz_le : (z : ℝ) ≤ ((Q : ℝ) / m) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
    have hz_le_Q : (z : ℝ) ^ 3 ≤ (Q : ℝ) / m := by
      calc (z : ℝ) ^ 3
          ≤ (((Q : ℝ) / m) ^ ((1 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ (by positivity) hz_le 3
        _ = (Q : ℝ) / m := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
    have hQ1 : (1 : ℝ) < m := by linarith
    have hz3_lt : (z : ℝ) ^ 3 < Q := lt_of_le_of_lt hz_le_Q (div_lt_self (by positivity) hQ1)
    have hz_le_cube : (z : ℝ) ≤ (z : ℝ) ^ 3 := by
      have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast hz_pos
      calc (z : ℝ) = (z : ℝ) * 1 * 1 := by ring
        _ ≤ (z : ℝ) * z * z := by gcongr
        _ = (z : ℝ) ^ 3 := by ring
    exact_mod_cast hz_le_cube.trans_lt hz3_lt
  let D := (Finset.Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime m)
  have h1D : 1 ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz_pos⟩,
    squarefree_one, Nat.coprime_one_left m⟩
  let G : ℝ := ∑ ℓ ∈ D, (1 : ℝ) / ℓ.totient
  have hG_ge1 : 1 ≤ G := by
    have hs := Finset.single_le_sum (f := fun ℓ => (1 : ℝ) / ℓ.totient)
      (fun _ _ => by positivity) h1D
    simpa [G] using hs
  have hG_pos : 0 < G := by linarith
  let lam (d : ℕ) : ℝ :=
    (ArithmeticFunction.moebius d : ℝ) * d / (G * d.totient) *
      ∑ k ∈ D.filter (fun k => k ≤ z / d ∧ k.Coprime d), (1 : ℝ) / k.totient
  have hlam1 : lam 1 = 1 := by
    have hfil : D.filter (fun k => k ≤ z / 1 ∧ k.Coprime 1) = D := by
      ext k
      rw [Finset.mem_filter, Nat.div_one]
      constructor
      · exact fun h => h.1
      · intro hk
        exact ⟨hk, (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2, Nat.coprime_one_right k⟩
    simp only [lam, ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, mul_one,
      Nat.totient_one, hfil]
    change 1 / G * G = 1
    field_simp [hG_pos.ne']
  have hlam_abs : ∀ d ∈ D, |lam d| ≤ 1 := by
    intro d hd
    have hdD := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdD.1).1
    have hdtot_pos : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd1
    let Kset := D.filter (fun k => k ≤ z / d ∧ k.Coprime d)
    have hsum_nonneg : 0 ≤ ∑ k ∈ Kset, (1 : ℝ) / k.totient :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hmu_abs : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hrem_nonneg : 0 ≤ (1 / G) * ((d : ℝ) / d.totient) * ∑ k ∈ Kset, (1 : ℝ) / k.totient :=
      mul_nonneg (mul_nonneg (one_div_nonneg.mpr hG_pos.le)
        (div_nonneg (Nat.cast_nonneg d) hdtot_pos.le)) hsum_nonneg
    have hlam_le : |lam d| ≤ (1 / G) * ((d : ℝ) / d.totient) * ∑ k ∈ Kset, (1 : ℝ) / k.totient := by
      have hid : lam d = (ArithmeticFunction.moebius d : ℝ) *
          ((1 / G) * ((d : ℝ) / d.totient) * ∑ k ∈ Kset, (1 : ℝ) / k.totient) := by
        dsimp only [lam, Kset]; ring
      rw [hid, abs_mul, abs_of_nonneg hrem_nonneg]
      exact mul_le_of_le_one_left hrem_nonneg hmu_abs
    rw [div_totient_eq_sum_inv_totient hd1 hdD.2.1] at hlam_le
    have hprod_eq : (∑ u ∈ d.divisors, (1 : ℝ) / u.totient) * ∑ k ∈ Kset, (1 : ℝ) / k.totient =
        ∑ p ∈ d.divisors ×ˢ Kset, (1 : ℝ) / (p.1 * p.2).totient := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_cop : k.Coprime d := (Finset.mem_filter.mp hk).2.2
      have hud : u ∣ d := Nat.dvd_of_mem_divisors hu
      have huk : u.Coprime k := hk_cop.symm.coprime_dvd_left hud
      rw [Nat.totient_mul huk]
      push_cast; ring
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
        ((d.divisors ×ˢ Kset : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p1 hp1 p2 hp2 heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_product] at hp1 hp2
      have hud1 : p1.1 ∣ d := Nat.dvd_of_mem_divisors hp1.1
      have hud2 : p2.1 ∣ d := Nat.dvd_of_mem_divisors hp2.1
      have hkd1 : p1.2.Coprime d := (Finset.mem_filter.mp hp1.2).2.2
      have hkd2 : p2.2.Coprime d := (Finset.mem_filter.mp hp2.2).2.2
      have hcop12 : p1.1.Coprime p2.2 := hkd2.symm.coprime_dvd_left hud1
      have hcop21 : p2.1.Coprime p1.2 := hkd1.symm.coprime_dvd_left hud2
      have hdiv1 : p1.1 ∣ p2.1 := hcop12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right p1.1 p1.2)
      have hdiv2 : p2.1 ∣ p1.1 := hcop21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right p2.1 p2.2)
      have hfst : p1.1 = p2.1 := Nat.dvd_antisymm hdiv1 hdiv2
      have hpos1 : 0 < p1.1 := Nat.pos_of_mem_divisors hp1.1
      exact Prod.ext hfst (Nat.mul_left_cancel hpos1 (by rw [← hfst] at heq; exact heq))
    have hmap : ∀ p ∈ d.divisors ×ˢ Kset, p.1 * p.2 ∈ D := by
      intro p hp
      rw [Finset.mem_product] at hp
      have hu := Nat.mem_divisors.mp hp.1
      have hk := Finset.mem_filter.mp hp.2
      have hkD := Finset.mem_filter.mp hk.1
      have hk1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hkD.1).1
      have hu1 : 1 ≤ p.1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hu; omega
      have hmul_le : p.1 * p.2 ≤ z := by
        have h1 : p.1 ≤ d := Nat.le_of_dvd hd1 hu.1
        have h2 : p.1 * p.2 ≤ d * p.2 := Nat.mul_le_mul_right p.2 h1
        have h3 : d * p.2 ≤ d * (z / d) := Nat.mul_le_mul_left d hk.2.1
        exact h2.trans (h3.trans (Nat.mul_div_le z d))
      have huk : p.1.Coprime p.2 := hk.2.2.symm.coprime_dvd_left hu.1
      have hsq_mul : Squarefree (p.1 * p.2) :=
        (Nat.squarefree_mul huk).mpr ⟨hdD.2.1.squarefree_of_dvd hu.1, hkD.2.1⟩
      have hcop_mul : (p.1 * p.2).Coprime m :=
        (hdD.2.2.coprime_dvd_left hu.1).mul_left hkD.2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hu1 hk1, hmul_le⟩,
        hsq_mul, hcop_mul⟩
    have hsum_le_G : ∑ p ∈ d.divisors ×ˢ Kset, (1 : ℝ) / (p.1 * p.2).totient ≤ G := by
      calc ∑ p ∈ d.divisors ×ˢ Kset, (1 : ℝ) / (p.1 * p.2).totient
          = ∑ ℓ ∈ (d.divisors ×ˢ Kset).image (fun p => p.1 * p.2), (1 : ℝ) / ℓ.totient :=
            (Finset.sum_image (f := fun ℓ : ℕ => (1 : ℝ) / ℓ.totient)
              fun x hx y hy h => hinj hx hy h).symm
        _ ≤ ∑ ℓ ∈ D, (1 : ℝ) / ℓ.totient :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => by
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hℓ; exact hmap p hp) (fun _ _ _ => by positivity)
    calc |lam d|
        ≤ (1 / G) * ((∑ u ∈ d.divisors, (1 : ℝ) / u.totient) * ∑ k ∈ Kset, (1 : ℝ) / k.totient) := by
          linarith [show (1 / G) * (∑ u ∈ d.divisors, (1 : ℝ) / u.totient) * ∑ k ∈ Kset, (1 : ℝ) / k.totient =
            (1 / G) * ((∑ u ∈ d.divisors, (1 : ℝ) / u.totient) * ∑ k ∈ Kset, (1 : ℝ) / k.totient) by ring]
      _ = (1 / G) * ∑ p ∈ d.divisors ×ˢ Kset, (1 : ℝ) / (p.1 * p.2).totient := by rw [hprod_eq]
      _ ≤ (1 / G) * G := mul_le_mul_of_nonneg_left hsum_le_G (one_div_nonneg.mpr hG_pos.le)
      _ = 1 := by field_simp [hG_pos.ne']
  have hy_eval : ∀ ℓ ∈ D, ∑ d ∈ D.filter (ℓ ∣ ·), lam d / d =
      (ArithmeticFunction.moebius ℓ : ℝ) / (G * ℓ.totient) := by
    intro ℓ hℓ
    have hℓD := Finset.mem_filter.mp hℓ
    have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓD.1).1
    have hℓ_le : ℓ ≤ z := (Finset.mem_Icc.mp hℓD.1).2
    let Dℓ := D.filter (fun s => s ≤ z / ℓ ∧ s.Coprime ℓ)
    have hbij : D.filter (ℓ ∣ ·) = Dℓ.image (ℓ * ·) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_image, Dℓ]
      constructor
      · rintro ⟨hd, ⟨s, rfl⟩⟩
        have hdD := Finset.mem_filter.mp hd
        have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at hdD; exact absurd (Finset.mem_Icc.mp hdD.1).1 (by omega)
        have hsq_s : Squarefree s := hdD.2.1.squarefree_of_dvd (dvd_mul_left s ℓ)
        have hcop_s : s.Coprime ℓ := Nat.coprime_of_dvd fun p hp hps hpℓ =>
          Nat.not_prime_one (isUnit_iff_eq_one.mp (hdD.2.1 p (mul_dvd_mul hpℓ hps)) ▸ hp)
        have hs_le_z : s ≤ z := le_trans (Nat.le_mul_of_pos_left s hℓ1) (Finset.mem_Icc.mp hdD.1).2
        have hs_le_div : s ≤ z / ℓ := Nat.le_div_iff_mul_le hℓ1 |>.mpr (by
          rw [mul_comm]; exact (Finset.mem_Icc.mp hdD.1).2)
        refine ⟨s, ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hs_le_z⟩,
          hsq_s, hdD.2.2.coprime_dvd_left (dvd_mul_left s ℓ)⟩, hs_le_div, hcop_s⟩, rfl⟩
      · rintro ⟨s, ⟨hs, hs_le, hcop_s⟩, rfl⟩
        have hsD := Finset.mem_filter.mp hs
        have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hsD.1).1
        have hmul_le : ℓ * s ≤ z := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le hℓ1).mp hs_le
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hℓ1 hs1, hmul_le⟩,
          (Nat.squarefree_mul hcop_s.symm).mpr ⟨hℓD.2.1, hsD.2.1⟩,
          hℓD.2.2.mul_left hsD.2.2⟩, dvd_mul_right ℓ s⟩
    rw [hbij, Finset.sum_image (fun a _ b _ h => Nat.mul_left_cancel hℓ1 h)]
    have hterm : ∀ s ∈ Dℓ, lam (ℓ * s) / ((ℓ * s : ℕ) : ℝ) =
        ∑ k ∈ D.filter (fun k => k ≤ z / (ℓ * s) ∧ k.Coprime (ℓ * s)),
          (ArithmeticFunction.moebius ℓ : ℝ) / (G * ℓ.totient) *
            ((ArithmeticFunction.moebius s : ℝ) / (s.totient * k.totient)) := by
      intro s hs
      have hs' := Finset.mem_filter.mp hs
      have hsD := Finset.mem_filter.mp hs'.1
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hsD.1).1
      have hcop_ℓs : ℓ.Coprime s := hs'.2.2.symm
      have hmu_mul : ArithmeticFunction.moebius (ℓ * s) =
          ArithmeticFunction.moebius ℓ * ArithmeticFunction.moebius s :=
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ℓs
      have htot_mul : (ℓ * s).totient = ℓ.totient * s.totient := Nat.totient_mul hcop_ℓs
      have hℓtot0 : (ℓ.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hℓ1).ne'
      have hstot0 : (s.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hs1).ne'
      have hℓ0 : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hℓ1)
      have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs1)
      have hLHS : lam (ℓ * s) / ((ℓ * s : ℕ) : ℝ) =
          ((ArithmeticFunction.moebius ℓ : ℝ) * (ArithmeticFunction.moebius s : ℝ) /
            (G * ((ℓ.totient : ℝ) * s.totient))) *
            ∑ k ∈ D.filter (fun k => k ≤ z / (ℓ * s) ∧ k.Coprime (ℓ * s)), (1 : ℝ) / k.totient := by
        dsimp only [lam]
        rw [hmu_mul, htot_mul]
        push_cast
        field_simp [hG_pos.ne', hℓtot0, hstot0, hℓ0, hs0]
      rw [hLHS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1).1
      have hktot0 : (k.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hk1).ne'
      field_simp [hG_pos.ne', hℓtot0, hstot0, hktot0]
    rw [Finset.sum_congr rfl hterm]
    let P := Dℓ.sigma fun s => D.filter (fun k => k ≤ z / (ℓ * s) ∧ k.Coprime (ℓ * s))
    have hsigma : ∑ s ∈ Dℓ, ∑ k ∈ D.filter (fun k => k ≤ z / (ℓ * s) ∧ k.Coprime (ℓ * s)),
        (ArithmeticFunction.moebius ℓ : ℝ) / (G * ℓ.totient) *
          ((ArithmeticFunction.moebius s : ℝ) / (s.totient * k.totient)) =
        (ArithmeticFunction.moebius ℓ : ℝ) / (G * ℓ.totient) *
          ∑ p ∈ P, (ArithmeticFunction.moebius p.1 : ℝ) / (p.1.totient * p.2.totient) := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.sum_sigma']
    rw [hsigma]
    have hmapP : ∀ p ∈ P, p.1 * p.2 ∈ Dℓ := by
      intro p hp
      rw [Finset.mem_sigma] at hp
      have hs' := Finset.mem_filter.mp hp.1
      have hsD := Finset.mem_filter.mp hs'.1
      have hk' := Finset.mem_filter.mp hp.2
      have hkD := Finset.mem_filter.mp hk'.1
      have hs1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hsD.1).1
      have hk1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hkD.1).1
      have hcop_ks : p.2.Coprime p.1 := hk'.2.2.coprime_dvd_right (dvd_mul_left p.1 ℓ)
      have hcop_kℓ : p.2.Coprime ℓ := hk'.2.2.coprime_dvd_right (dvd_mul_right ℓ p.1)
      have hmul_le_div : p.1 * p.2 ≤ z / ℓ := by
        have h1 : ℓ * p.1 * p.2 ≤ z := by
          rw [mul_comm (ℓ * p.1) p.2]
          exact (Nat.le_div_iff_mul_le (Nat.mul_pos hℓ1 hs1)).mp hk'.2.1
        rw [Nat.le_div_iff_mul_le hℓ1]
        linarith [show p.1 * p.2 * ℓ = ℓ * p.1 * p.2 by ring]
      have hmul_le_z : p.1 * p.2 ≤ z := hmul_le_div.trans (Nat.div_le_self z ℓ)
      have hsq_mul : Squarefree (p.1 * p.2) :=
        (Nat.squarefree_mul hcop_ks.symm).mpr ⟨hsD.2.1, hkD.2.1⟩
      have hcop_m : (p.1 * p.2).Coprime m := hsD.2.2.mul_left hkD.2.2
      have hcop_ℓ : (p.1 * p.2).Coprime ℓ := hs'.2.2.mul_left hcop_kℓ
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hs1 hk1,
        hmul_le_z⟩, hsq_mul, hcop_m⟩, hmul_le_div, hcop_ℓ⟩
    have hfib : ∑ p ∈ P, (ArithmeticFunction.moebius p.1 : ℝ) / (p.1.totient * p.2.totient) =
        ∑ r ∈ Dℓ, ∑ p ∈ P.filter (fun p => p.1 * p.2 = r),
          (ArithmeticFunction.moebius p.1 : ℝ) / (p.1.totient * p.2.totient) :=
      (Finset.sum_fiberwise_of_maps_to hmapP _).symm
    have hfib_eval : ∀ r ∈ Dℓ,
        ∑ p ∈ P.filter (fun p => p.1 * p.2 = r),
          (ArithmeticFunction.moebius p.1 : ℝ) / (p.1.totient * p.2.totient) =
        if r = 1 then 1 else 0 := by
      intro r hr
      have hr' := Finset.mem_filter.mp hr
      have hrD := Finset.mem_filter.mp hr'.1
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrD.1).1
      have hr_le_div : r ≤ z / ℓ := hr'.2.1
      have hr_cop_ℓ : r.Coprime ℓ := hr'.2.2
      let ψ : ℕ → (Σ _ : ℕ, ℕ) := fun s => ⟨s, r / s⟩
      have hbij_r : P.filter (fun p => p.1 * p.2 = r) = r.divisors.image ψ := by
        ext ⟨s', k⟩
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_image, P, ψ]
        constructor
        · rintro ⟨_, hprod⟩
          have hs_dvd : s' ∣ r := ⟨k, hprod.symm⟩
          have hs_pos : 0 < s' := by
            by_contra h0
            have : s' = 0 := by omega
            rw [this, zero_mul] at hprod; omega
          refine ⟨s', Nat.mem_divisors.mpr ⟨hs_dvd, Nat.ne_of_gt hr1⟩, ?_⟩
          have hk_eq : r / s' = k := by rw [← hprod, Nat.mul_div_cancel_left k hs_pos]
          rw [hk_eq]
        · rintro ⟨s, hs, hsk⟩
          have h12 := Sigma.ext_iff.mp hsk
          have h1 : s = s' := h12.1
          have h2 : r / s = k := eq_of_heq h12.2
          subst h1 h2
          have hs_mem := Nat.mem_divisors.mp hs
          have hs_dvd : s ∣ r := hs_mem.1
          have hs1 : 1 ≤ s := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hs_mem; omega
          have hsk_eq : s * (r / s) = r := Nat.mul_div_cancel' hs_dvd
          have hk_dvd : (r / s) ∣ r := ⟨s, by rw [mul_comm, hsk_eq]⟩
          have hk1 : 1 ≤ r / s := Nat.pos_of_ne_zero fun h0 => by
            rw [h0, mul_zero] at hsk_eq; omega
          have hsq_r : Squarefree r := hrD.2.1
          have hsq_s : Squarefree s := hsq_r.squarefree_of_dvd hs_dvd
          have hsq_k : Squarefree (r / s) := hsq_r.squarefree_of_dvd hk_dvd
          have hcop_sk : s.Coprime (r / s) := Nat.coprime_of_dvd fun q hq hqs hqk =>
            Nat.not_prime_one (isUnit_iff_eq_one.mp
              (hsq_r q (by rw [← hsk_eq]; exact mul_dvd_mul hqs hqk)) ▸ hq)
          have hs_le_r : s ≤ r := Nat.le_of_dvd hr1 hs_dvd
          have hk_le_r : r / s ≤ r := Nat.div_le_self r s
          have hsDℓ : s ∈ Dℓ := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hs_le_r.trans (Finset.mem_Icc.mp hrD.1).2⟩,
              hsq_s, hrD.2.2.coprime_dvd_left hs_dvd⟩,
              hs_le_r.trans hr_le_div, hr_cop_ℓ.coprime_dvd_left hs_dvd⟩
          have hk_div : r / s ≤ z / (ℓ * s) := by
            have hℓr : r * ℓ ≤ z := (Nat.le_div_iff_mul_le hℓ1).mp hr_le_div
            refine (Nat.le_div_iff_mul_le (Nat.mul_pos hℓ1 hs1)).mpr ?_
            calc (r / s) * (ℓ * s) = (s * (r / s)) * ℓ := by ring
              _ = r * ℓ := by rw [hsk_eq]
              _ ≤ z := hℓr
          have hk_cop : (r / s).Coprime (ℓ * s) :=
            (hr_cop_ℓ.coprime_dvd_left hk_dvd).mul_right hcop_sk.symm
          have hkD : r / s ∈ D.filter (fun k => k ≤ z / (ℓ * s) ∧ k.Coprime (ℓ * s)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hk1, hk_le_r.trans (Finset.mem_Icc.mp hrD.1).2⟩,
                hsq_k, hrD.2.2.coprime_dvd_left hk_dvd⟩, hk_div, hk_cop⟩
          exact ⟨⟨hsDℓ, Finset.mem_filter.mp hkD⟩, hsk_eq⟩
      have hinj_ψ : Set.InjOn ψ (r.divisors : Set ℕ) := by
        intro a _ b _ hab
        exact (Sigma.ext_iff.mp hab).1
      rw [hbij_r, Finset.sum_image (fun x hx y hy h => hinj_ψ hx hy h)]
      have hterm_s : ∀ s ∈ r.divisors,
          (ArithmeticFunction.moebius (ψ s).1 : ℝ) / ((ψ s).1.totient * (ψ s).2.totient) =
            (ArithmeticFunction.moebius s : ℝ) / r.totient := by
        intro s hs
        have hs_dvd : s ∣ r := Nat.dvd_of_mem_divisors hs
        have hsk_eq : s * (r / s) = r := Nat.mul_div_cancel' hs_dvd
        have hcop_sk : s.Coprime (r / s) := Nat.coprime_of_dvd fun q hq hqs hqk =>
          Nat.not_prime_one (isUnit_iff_eq_one.mp
            (hrD.2.1 q (by rw [← hsk_eq]; exact mul_dvd_mul hqs hqk)) ▸ hq)
        have htot_eq : s.totient * (r / s).totient = r.totient := by
          rw [← Nat.totient_mul hcop_sk, hsk_eq]
        dsimp only [ψ]
        rw [← Nat.cast_mul, htot_eq]
      rw [Finset.sum_congr rfl hterm_s, ← Finset.sum_div, sum_divisors_moebius_eq_ite r]
      split_ifs with hr1_eq
      · subst hr1_eq; simp
      · simp
    have h1Dℓ : 1 ∈ Dℓ := Finset.mem_filter.mpr
      ⟨h1D, Nat.div_pos hℓ_le hℓ1, Nat.coprime_one_left ℓ⟩
    have hsum1 : ∑ p ∈ P, (ArithmeticFunction.moebius p.1 : ℝ) / (p.1.totient * p.2.totient) = 1 := by
      rw [hfib, Finset.sum_congr rfl hfib_eval, Finset.sum_ite_eq', if_pos h1Dℓ]
    rw [hsum1, mul_one]
  -- Now relate primes in (Q, 2Q] ≡ r [MOD m] to the Selberg quadratic form
  let A_Q := (Finset.Ioc Q (2 * Q)).filter (· ≡ r [MOD m])
  let S_P := (Finset.Ioc Q (2 * Q)).filter (fun p => p.Prime ∧ p ≡ r [MOD m])
  have hS_P_sub : S_P ⊆ A_Q := fun p hp => by
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.2⟩
  have hS_P_sq : ∀ p ∈ S_P, (∑ d ∈ D, if d ∣ p then lam d else 0) ^ 2 = 1 := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hQp : Q < p := (Finset.mem_Ioc.mp hp'.1).1
    have hpr : p.Prime := hp'.2.1
    have huniq : ∑ d ∈ D, (if d ∣ p then lam d else 0) = (fun d => if d ∣ p then lam d else 0) 1 := by
      refine Finset.sum_eq_single (1 : ℕ) ?_ ?_
      · intro d hd hd1
        have hdD := Finset.mem_filter.mp hd
        have hd_le : d ≤ z := (Finset.mem_Icc.mp hdD.1).2
        have hd_lt : d < p := hd_le.trans_lt (hz_lt_Q.trans hQp)
        have hndvd : ¬ (d ∣ p) := fun hdvd => by
          rcases hpr.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
        simp [hndvd]
      · intro h1not; exact absurd h1D h1not
    have h1p : (fun d => if d ∣ p then lam d else 0) 1 = 1 := by simp [hlam1]
    rw [huniq, h1p, one_pow]
  have hcard_le_quad : (S_P.card : ℝ) ≤
      ∑ n ∈ A_Q, (∑ d ∈ D, if d ∣ n then lam d else 0) ^ 2 := by
    calc (S_P.card : ℝ)
        = ∑ _p ∈ S_P, (1 : ℝ) := by simp
      _ = ∑ p ∈ S_P, (∑ d ∈ D, if d ∣ p then lam d else 0) ^ 2 :=
          Finset.sum_congr rfl fun p hp => (hS_P_sq p hp).symm
      _ ≤ ∑ n ∈ A_Q, (∑ d ∈ D, if d ∣ n then lam d else 0) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_P_sub fun _ _ _ => sq_nonneg _
  have hquad_expand : ∑ n ∈ A_Q, (∑ d ∈ D, if d ∣ n then lam d else 0) ^ 2 =
      ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
        (((Finset.Ioc Q (2 * Q)).filter (fun n => n ≡ r [MOD m] ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) := by
    have hinner : ∀ n : ℕ, (∑ d ∈ D, if d ∣ n then lam d else 0) ^ 2 =
        ∑ d1 ∈ D, ∑ d2 ∈ D, if Nat.lcm d1 d2 ∣ n then lam d1 * lam d2 else 0 := by
      intro n
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d2 _ => ?_
      have hiff : d1 ∣ n ∧ d2 ∣ n ↔ Nat.lcm d1 d2 ∣ n := Nat.lcm_dvd_iff.symm
      by_cases h1 : d1 ∣ n <;> by_cases h2 : d2 ∣ n
      · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩)]
      · rw [if_pos h1, if_neg h2, mul_zero, if_neg (fun h => h2 (hiff.mpr h).2)]
      · rw [if_neg h1, zero_mul, if_neg (fun h => h1 (hiff.mpr h).1)]
      · rw [if_neg h1, zero_mul, if_neg (fun h => h1 (hiff.mpr h).1)]
    calc ∑ n ∈ A_Q, (∑ d ∈ D, if d ∣ n then lam d else 0) ^ 2
        = ∑ n ∈ A_Q, ∑ d1 ∈ D, ∑ d2 ∈ D, if Nat.lcm d1 d2 ∣ n then lam d1 * lam d2 else 0 :=
          Finset.sum_congr rfl fun n _ => hinner n
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ n ∈ A_Q, if Nat.lcm d1 d2 ∣ n then lam d1 * lam d2 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d1 _ => Finset.sum_comm
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
            (((Finset.Ioc Q (2 * Q)).filter (fun n => n ≡ r [MOD m] ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) := by
          refine Finset.sum_congr rfl fun d1 _ => Finset.sum_congr rfl fun d2 _ => ?_
          have hfil : A_Q.filter (Nat.lcm d1 d2 ∣ ·) =
              (Finset.Ioc Q (2 * Q)).filter (fun n => n ≡ r [MOD m] ∧ Nat.lcm d1 d2 ∣ n) := by
            ext n; simp only [A_Q, Finset.mem_filter, and_assoc]
          rw [← hfil, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain_quad : ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 / (Nat.lcm d1 d2 : ℝ) = 1 / G := by
    have hdiv_gcd : ∀ d1 ∈ D, ∀ d2 ∈ D, (1 : ℝ) / (Nat.lcm d1 d2 : ℝ) =
        ∑ ℓ ∈ D, if ℓ ∣ d1 ∧ ℓ ∣ d2 then (ℓ.totient : ℝ) / (d1 * d2) else 0 := by
      intro d1 hd1 d2 hd2
      have hd1' := Finset.mem_filter.mp hd1
      have hd2' := Finset.mem_filter.mp hd2
      have hd1_pos : 1 ≤ d1 := (Finset.mem_Icc.mp hd1'.1).1
      have hd2_pos : 1 ≤ d2 := (Finset.mem_Icc.mp hd2'.1).1
      have hgcd_eq : (Nat.gcd d1 d2 : ℝ) =
          ∑ ℓ ∈ D, if ℓ ∣ d1 ∧ ℓ ∣ d2 then (ℓ.totient : ℝ) else 0 := by
        have htot : (Nat.gcd d1 d2 : ℝ) = ∑ ℓ ∈ (Nat.gcd d1 d2).divisors, (ℓ.totient : ℝ) := by
          exact_mod_cast (Nat.sum_totient (Nat.gcd d1 d2)).symm
        rw [htot, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ℓ
        simp only [Finset.mem_filter, Nat.mem_divisors, D, Finset.mem_Icc]
        have hg_pos : Nat.gcd d1 d2 ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left d2 hd1_pos)
        rw [Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨h1, h2⟩, _⟩
          have hℓ1 : 1 ≤ ℓ := Nat.pos_of_ne_zero fun h0 => by
            rw [h0, zero_dvd_iff] at h1; omega
          exact ⟨⟨⟨hℓ1, (Nat.le_of_dvd hd1_pos h1).trans (Finset.mem_Icc.mp hd1'.1).2⟩,
            hd1'.2.1.squarefree_of_dvd h1, hd1'.2.2.coprime_dvd_left h1⟩, h1, h2⟩
        · rintro ⟨_, h1, h2⟩
          exact ⟨⟨h1, h2⟩, hg_pos⟩
      have hlcm_pos : (Nat.lcm d1 d2 : ℝ) ≠ 0 := by
        exact_mod_cast Nat.lcm_ne_zero (Nat.ne_of_gt hd1_pos) (Nat.ne_of_gt hd2_pos)
      have hd_pos : ((d1 : ℝ) * d2) ≠ 0 := by positivity
      have hgl : (Nat.gcd d1 d2 : ℝ) * (Nat.lcm d1 d2 : ℝ) = d1 * d2 := by
        exact_mod_cast Nat.gcd_mul_lcm d1 d2
      calc (1 : ℝ) / (Nat.lcm d1 d2 : ℝ)
          = (Nat.gcd d1 d2 : ℝ) / (d1 * d2) := by field_simp [hlcm_pos, hd_pos]; linarith
        _ = (∑ ℓ ∈ D, if ℓ ∣ d1 ∧ ℓ ∣ d2 then (ℓ.totient : ℝ) else 0) / (d1 * d2) := by rw [hgcd_eq]
        _ = ∑ ℓ ∈ D, if ℓ ∣ d1 ∧ ℓ ∣ d2 then (ℓ.totient : ℝ) / (d1 * d2) else 0 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun ℓ _ => by split_ifs <;> simp
    have hstep1 : ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 / (Nat.lcm d1 d2 : ℝ) =
        ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ ℓ ∈ D,
          if ℓ ∣ d1 ∧ ℓ ∣ d2 then (ℓ.totient : ℝ) * (lam d1 / d1) * (lam d2 / d2) else 0 := by
      refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => ?_
      rw [div_eq_mul_one_div, hdiv_gcd d1 hd1 d2 hd2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      split_ifs <;> [ring; ring]
    rw [hstep1, Finset.sum_comm]
    have hswap : ∀ d1 ∈ D, ∑ d2 ∈ D, ∑ ℓ ∈ D,
        (if ℓ ∣ d1 ∧ ℓ ∣ d2 then (ℓ.totient : ℝ) * (lam d1 / d1) * (lam d2 / d2) else 0) =
        ∑ ℓ ∈ D, ∑ d2 ∈ D,
          (if ℓ ∣ d1 ∧ ℓ ∣ d2 then (ℓ.totient : ℝ) * (lam d1 / d1) * (lam d2 / d2) else 0) :=
      fun _ _ => Finset.sum_comm
    calc ∑ d2 ∈ D, ∑ d1 ∈ D, ∑ ℓ ∈ D,
            (if ℓ ∣ d1 ∧ ℓ ∣ d2 then (ℓ.totient : ℝ) * (lam d1 / d1) * (lam d2 / d2) else 0)
        = ∑ d1 ∈ D, ∑ ℓ ∈ D, ∑ d2 ∈ D,
            (if ℓ ∣ d1 ∧ ℓ ∣ d2 then (ℓ.totient : ℝ) * (lam d1 / d1) * (lam d2 / d2) else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl hswap
      _ = ∑ ℓ ∈ D, ∑ d1 ∈ D, ∑ d2 ∈ D,
            (if ℓ ∣ d1 ∧ ℓ ∣ d2 then (ℓ.totient : ℝ) * (lam d1 / d1) * (lam d2 / d2) else 0) :=
          Finset.sum_comm
      _ = ∑ ℓ ∈ D, (ℓ.totient : ℝ) *
            ((∑ d1 ∈ D.filter (ℓ ∣ ·), lam d1 / d1) * (∑ d2 ∈ D.filter (ℓ ∣ ·), lam d2 / d2)) := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          have h1 : ∀ d1 ∈ D, ∑ d2 ∈ D,
              (if ℓ ∣ d1 ∧ ℓ ∣ d2 then (ℓ.totient : ℝ) * (lam d1 / d1) * (lam d2 / d2) else 0) =
              if ℓ ∣ d1 then (ℓ.totient : ℝ) * (lam d1 / d1) * ∑ d2 ∈ D.filter (ℓ ∣ ·), lam d2 / d2 else 0 := by
            intro d1 _
            by_cases h1 : ℓ ∣ d1
            · rw [if_pos h1, ← Finset.sum_filter, Finset.mul_sum]
              have hfil_eq : D.filter (fun d2 => ℓ ∣ d1 ∧ ℓ ∣ d2) = D.filter (ℓ ∣ ·) := by
                ext d2; simp only [Finset.mem_filter, h1, true_and]
              exact Finset.sum_congr hfil_eq fun _ _ => rfl
            · rw [if_neg h1]
              exact Finset.sum_eq_zero fun d2 _ => if_neg (fun h => h1 h.1)
          rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
      _ = ∑ ℓ ∈ D, (ℓ.totient : ℝ) *
            (((ArithmeticFunction.moebius ℓ : ℝ) / (G * ℓ.totient)) *
              ((ArithmeticFunction.moebius ℓ : ℝ) / (G * ℓ.totient))) := by
          refine Finset.sum_congr rfl fun ℓ hℓ => ?_
          rw [hy_eval ℓ hℓ]
      _ = (1 / G ^ 2) * ∑ ℓ ∈ D, (1 : ℝ) / ℓ.totient := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ hℓ => ?_
          have hℓD := Finset.mem_filter.mp hℓ
          have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓD.1).1
          have htot0 : (ℓ.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hℓ1).ne'
          have hmu_sq : (ArithmeticFunction.moebius ℓ : ℝ) ^ 2 = 1 := by
            have hmu_eq := ArithmeticFunction.moebius_apply_of_squarefree hℓD.2.1
            have hmu_int : (ArithmeticFunction.moebius ℓ : ℝ) = (-1 : ℝ) ^ ArithmeticFunction.cardFactors ℓ := by
              exact_mod_cast hmu_eq
            rw [hmu_int, ← pow_mul, mul_comm, pow_mul]
            norm_num
          calc (ℓ.totient : ℝ) * (((ArithmeticFunction.moebius ℓ : ℝ) / (G * ℓ.totient)) *
                  ((ArithmeticFunction.moebius ℓ : ℝ) / (G * ℓ.totient)))
              = ((ArithmeticFunction.moebius ℓ : ℝ) ^ 2) / (G ^ 2 * ℓ.totient) := by
                field_simp [hG_pos.ne', htot0]
            _ = (1 : ℝ) / (G ^ 2 * ℓ.totient) := by rw [hmu_sq]
            _ = (1 / G ^ 2) * ((1 : ℝ) / ℓ.totient) := by ring
      _ = 1 / G := by
          change (1 / G ^ 2) * G = 1 / G
          field_simp [hG_pos.ne']
  have herr_quad : ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
      (((Finset.Ioc Q (2 * Q)).filter (fun n => n ≡ r [MOD m] ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) ≤
      (Q : ℝ) / (m * G) + (z : ℝ) ^ 2 := by
    have hdiff : ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
        ((((Finset.Ioc Q (2 * Q)).filter (fun n => n ≡ r [MOD m] ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) -
          (Q : ℝ) / (m * Nat.lcm d1 d2)) ≤ (z : ℝ) ^ 2 := by
      have hterm_le : ∀ d1 ∈ D, ∀ d2 ∈ D,
          lam d1 * lam d2 *
            ((((Finset.Ioc Q (2 * Q)).filter (fun n => n ≡ r [MOD m] ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) -
              (Q : ℝ) / (m * Nat.lcm d1 d2)) ≤ 1 := by
        intro d1 hd1 d2 hd2
        have hd1' := Finset.mem_filter.mp hd1
        have hd2' := Finset.mem_filter.mp hd2
        have hd1_pos : 0 < d1 := (Finset.mem_Icc.mp hd1'.1).1
        have hd2_pos : 0 < d2 := (Finset.mem_Icc.mp hd2'.1).1
        have hlcm_pos : 0 < Nat.lcm d1 d2 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd1_pos.ne' hd2_pos.ne')
        have hlcm_cop : (Nat.lcm d1 d2).Coprime m :=
          (hd1'.2.2.mul_left hd2'.2.2).coprime_dvd_left (Nat.lcm_dvd_mul d1 d2)
        have herr1 := card_Ioc_mod_dvd_sub_le Q r m (Nat.lcm d1 d2) hm_pos hlcm_pos hlcm_cop
        have hlam12 : |lam d1 * lam d2| ≤ 1 := by
          rw [abs_mul]
          exact mul_le_one₀ (hlam_abs d1 hd1) (abs_nonneg _) (hlam_abs d2 hd2)
        calc lam d1 * lam d2 *
              ((((Finset.Ioc Q (2 * Q)).filter (fun n => n ≡ r [MOD m] ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) -
                (Q : ℝ) / (m * Nat.lcm d1 d2))
            ≤ |lam d1 * lam d2 *
                ((((Finset.Ioc Q (2 * Q)).filter (fun n => n ≡ r [MOD m] ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) -
                  (Q : ℝ) / (m * Nat.lcm d1 d2))| := le_abs_self _
          _ = |lam d1 * lam d2| *
                |(((Finset.Ioc Q (2 * Q)).filter (fun n => n ≡ r [MOD m] ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) -
                  (Q : ℝ) / (m * Nat.lcm d1 d2)| := abs_mul _ _
          _ ≤ 1 * 1 := mul_le_mul hlam12 herr1 (abs_nonneg _) (by norm_num)
          _ = 1 := mul_one 1
      have hD_card : (D.card : ℝ) ≤ z := by
        have hsub : D ⊆ Finset.Icc 1 z := Finset.filter_subset _ _
        have hc : D.card ≤ z := (Finset.card_le_card hsub).trans (by simp)
        exact_mod_cast hc
      calc ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
            ((((Finset.Ioc Q (2 * Q)).filter (fun n => n ≡ r [MOD m] ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) -
              (Q : ℝ) / (m * Nat.lcm d1 d2))
          ≤ ∑ _d1 ∈ D, ∑ _d2 ∈ D, (1 : ℝ) :=
            Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => hterm_le d1 hd1 d2 hd2
        _ = (D.card : ℝ) ^ 2 := by simp [sq]
        _ ≤ (z : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_card 2
    have hsplit : ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
        (((Finset.Ioc Q (2 * Q)).filter (fun n => n ≡ r [MOD m] ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) =
        ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
          ((((Finset.Ioc Q (2 * Q)).filter (fun n => n ≡ r [MOD m] ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) -
            (Q : ℝ) / (m * Nat.lcm d1 d2)) +
        ((Q : ℝ) / m) * ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 / (Nat.lcm d1 d2 : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d1 _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d2 _ => ?_
      ring
    rw [hsplit, hmain_quad]
    have heqG : (Q : ℝ) / m * (1 / G) = (Q : ℝ) / (m * G) := by ring
    linarith
  -- Lower bound G and bound z^2 error
  have hG_lb : ((m.totient : ℝ) / m) * ((3 / 20 : ℝ) * Real.log Q) ≤ G := by
    have hz_ge_half : (1 / 2 : ℝ) * ((Q : ℝ) / m) ^ ((1 : ℝ) / 3) ≤ z := by
      have h1 : ((Q : ℝ) / m) ^ ((1 : ℝ) / 3) - 1 < z := Nat.sub_one_lt_floor _
      have h2 : (8000 : ℝ) ≤ ((Q : ℝ) / m) ^ ((1 : ℝ) / 3) := by
        have : (8000 : ℝ) ≤ (m : ℝ) ^ 3 := by
          calc (8000 : ℝ) = 20 ^ 3 := by norm_num
            _ ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hmR 3
        linarith
      linarith
    have hzm_lb : (Q : ℝ) ^ ((3 / 20 : ℝ)) ≤ (z : ℝ) / m := by
      have h1 : (2 : ℝ) * m ^ (4 / 3 : ℝ) ≤ (Q : ℝ) ^ (1 / 3 - 3 / 20 : ℝ) := by
        have h11 : (4 / 3 : ℝ) + 1 / 2 = 11 / 6 := by norm_num
        have h2_le_m : (2 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
          have : (4 : ℝ) ≤ m := by linarith
          calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
            _ ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) this (by norm_num)
        have hm_Q : (m : ℝ) ≤ (Q : ℝ) ^ (1 / 10 : ℝ) := by
          have h := Real.rpow_le_rpow (by positivity) hQR (by norm_num : (0 : ℝ) ≤ 1 / 10)
          rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at h
        have hm_pow : (m : ℝ) ^ (11 / 6 : ℝ) ≤ (Q : ℝ) ^ (11 / 60 : ℝ) := by
          calc (m : ℝ) ^ (11 / 6 : ℝ)
              ≤ ((Q : ℝ) ^ (1 / 10 : ℝ)) ^ (11 / 6 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hm_Q (by norm_num)
            _ = (Q : ℝ) ^ (11 / 60 : ℝ) := by
                rw [← Real.rpow_mul (by positivity)]; norm_num
        calc (2 : ℝ) * (m : ℝ) ^ (4 / 3 : ℝ)
            ≤ (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (4 / 3 : ℝ) := by gcongr
          _ = (m : ℝ) ^ (11 / 6 : ℝ) := by rw [← Real.rpow_add (by positivity)]; norm_num
          _ ≤ (Q : ℝ) ^ (11 / 60 : ℝ) := hm_pow
          _ = (Q : ℝ) ^ (1 / 3 - 3 / 20 : ℝ) := by norm_num
      have hQposR : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
      have hmposR : (0 : ℝ) < m := by exact_mod_cast hm_pos
      calc (Q : ℝ) ^ (3 / 20 : ℝ)
          = (Q : ℝ) ^ (1 / 3 : ℝ) / (Q : ℝ) ^ (1 / 3 - 3 / 20 : ℝ) := by
            rw [← Real.rpow_sub hQposR]
            norm_num
        _ ≤ (Q : ℝ) ^ (1 / 3 : ℝ) / (2 * (m : ℝ) ^ (4 / 3 : ℝ)) := by
            gcongr
        _ = (1 / 2 : ℝ) * ((Q : ℝ) / m) ^ (1 / 3 : ℝ) / m := by
            rw [Real.div_rpow hQposR.le hmposR.le]
            have hm43 : (m : ℝ) ^ (4 / 3 : ℝ) = (m : ℝ) ^ (1 / 3 : ℝ) * m := by
              conv_rhs => arg 2; rw [← Real.rpow_one (m : ℝ)]
              rw [← Real.rpow_add hmposR]; norm_num
            rw [hm43]
            field_simp [hmposR.ne', (Real.rpow_pos_of_pos hmposR (1 / 3 : ℝ)).ne']
        _ ≤ (z : ℝ) / m := div_le_div_of_nonneg_right hz_ge_half hmposR.le
    have hlog_zm : (3 / 20 : ℝ) * Real.log Q ≤ Real.log ((z : ℝ) / m) := by
      have hQ1 : (1 : ℝ) < Q := by
        have : (20 : ℝ) ^ 10 ≤ Q := by
          calc (20 : ℝ) ^ 10 ≤ (m : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hmR 10
            _ ≤ Q := hQR
        linarith
      calc (3 / 20 : ℝ) * Real.log Q
          = Real.log ((Q : ℝ) ^ (3 / 20 : ℝ)) := (Real.log_rpow (by positivity) _).symm
        _ ≤ Real.log ((z : ℝ) / m) := Real.log_le_log (by positivity) hzm_lb
    have hm_le_z : m ≤ z := by
      calc m = m * 1 := (mul_one m).symm
        _ ≤ m * m ^ 2 := Nat.mul_le_mul_left m (by nlinarith)
        _ = m ^ 3 := by ring
        _ ≤ z := hm3_le_z
    have hcop_ge := sum_inv_coprime_ge m z (by omega : 2 ≤ m) hm_le_z
    have hcop_le := sum_inv_coprime_le_G m z
    calc ((m.totient : ℝ) / m) * ((3 / 20 : ℝ) * Real.log Q)
        ≤ ((m.totient : ℝ) / m) * Real.log ((z : ℝ) / m) := by gcongr
      _ ≤ ∑ n ∈ (Finset.Icc 1 z).filter (·.Coprime m), (1 : ℝ) / n := hcop_ge
      _ ≤ G := hcop_le
  have hQ_gt1 : (1 : ℝ) < Q := by
    have : (20 : ℝ) ^ 10 ≤ Q := by
      calc (20 : ℝ) ^ 10 ≤ (m : ℝ) ^ 10 := pow_le_pow_left₀ (by norm_num) hmR 10
        _ ≤ Q := hQR
    linarith
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos hQ_gt1
  have htot_pos : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm_pos
  have hmain_term : (Q : ℝ) / (m * G) ≤ (20 / 3 : ℝ) * (Q : ℝ) / ((m.totient : ℝ) * Real.log Q) := by
    have hden_pos : 0 < ((m.totient : ℝ) / m) * ((3 / 20 : ℝ) * Real.log Q) := by positivity
    have hGinv : 1 / G ≤ 1 / (((m.totient : ℝ) / m) * ((3 / 20 : ℝ) * Real.log Q)) :=
      one_div_le_one_div_of_le hden_pos hG_lb
    calc (Q : ℝ) / (m * G)
        = ((Q : ℝ) / m) * (1 / G) := by ring
      _ ≤ ((Q : ℝ) / m) * (1 / (((m.totient : ℝ) / m) * ((3 / 20 : ℝ) * Real.log Q))) :=
          mul_le_mul_of_nonneg_left hGinv hQm_pos.le
      _ = (20 / 3 : ℝ) * (Q : ℝ) / ((m.totient : ℝ) * Real.log Q) := by
          field_simp [htot_pos.ne', hlogQ_pos.ne', (show (m : ℝ) ≠ 0 by positivity)]
  have hz2_err : (z : ℝ) ^ 2 ≤ (1 / 40 : ℝ) * (Q : ℝ) / ((m.totient : ℝ) * Real.log Q) := by
    have hlog_bound : Real.log Q ≤ 10 * (Q : ℝ) ^ (1 / 10 : ℝ) := by
      have hQposR : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hQposR (1 / 10 : ℝ))
      rw [Real.log_rpow hQposR] at h1
      linarith
    have hz_le : (z : ℝ) ≤ ((Q : ℝ) / m) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hz2_le : (z : ℝ) ^ 2 ≤ ((Q : ℝ) / m) ^ (2 / 3 : ℝ) := by
      calc (z : ℝ) ^ 2
          ≤ (((Q : ℝ) / m) ^ (1 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hz_le 2
        _ = ((Q : ℝ) / m) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have htot_le_m : (m.totient : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
    have hm_Q : (m : ℝ) ^ (1 / 3 : ℝ) ≤ (Q : ℝ) ^ (1 / 30 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hQR (by norm_num : (0 : ℝ) ≤ 1 / 30)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((10 : ℕ) : ℝ) * (1 / 30) = 1 / 3 by norm_num] at h
    have hQ5 : (400 : ℝ) ≤ (Q : ℝ) ^ (1 / 5 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hQR (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((10 : ℕ) : ℝ) * (1 / 5) = 2 by norm_num, Real.rpow_two] at h
      calc (400 : ℝ) = 20 ^ 2 := by norm_num
        _ ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hmR 2
        _ ≤ (Q : ℝ) ^ (1 / 5 : ℝ) := h
    have hQposR : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
    have hmposR : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have hprod_le : (z : ℝ) ^ 2 * ((m.totient : ℝ) * Real.log Q) ≤ (1 / 40 : ℝ) * Q := by
      calc (z : ℝ) ^ 2 * ((m.totient : ℝ) * Real.log Q)
          ≤ ((Q : ℝ) / m) ^ (2 / 3 : ℝ) * ((m : ℝ) * (10 * (Q : ℝ) ^ (1 / 10 : ℝ))) := by
            gcongr
        _ = 10 * ((Q : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ) * (Q : ℝ) ^ (1 / 10 : ℝ)) := by
            rw [Real.div_rpow hQposR.le hmposR.le]
            have hm23 : (m : ℝ) / (m : ℝ) ^ (2 / 3 : ℝ) = (m : ℝ) ^ (1 / 3 : ℝ) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (m : ℝ)]
              rw [← Real.rpow_sub hmposR]; norm_num
            calc (Q : ℝ) ^ (2 / 3 : ℝ) / (m : ℝ) ^ (2 / 3 : ℝ) * ((m : ℝ) * (10 * (Q : ℝ) ^ (1 / 10 : ℝ)))
                = 10 * ((Q : ℝ) ^ (2 / 3 : ℝ) * ((m : ℝ) / (m : ℝ) ^ (2 / 3 : ℝ)) * (Q : ℝ) ^ (1 / 10 : ℝ)) := by ring
              _ = 10 * ((Q : ℝ) ^ (2 / 3 : ℝ) * (m : ℝ) ^ (1 / 3 : ℝ) * (Q : ℝ) ^ (1 / 10 : ℝ)) := by rw [hm23]
        _ ≤ 10 * ((Q : ℝ) ^ (2 / 3 : ℝ) * (Q : ℝ) ^ (1 / 30 : ℝ) * (Q : ℝ) ^ (1 / 10 : ℝ)) := by
            gcongr
        _ = 10 * (Q : ℝ) ^ (4 / 5 : ℝ) := by
            rw [← Real.rpow_add hQposR, ← Real.rpow_add hQposR]
            norm_num
        _ = (1 / 40 : ℝ) * (400 * (Q : ℝ) ^ (4 / 5 : ℝ)) := by ring
        _ ≤ (1 / 40 : ℝ) * ((Q : ℝ) ^ (1 / 5 : ℝ) * (Q : ℝ) ^ (4 / 5 : ℝ)) := by gcongr
        _ = (1 / 40 : ℝ) * Q := by
            rw [← Real.rpow_add hQposR, show (1 / 5 : ℝ) + 4 / 5 = 1 by norm_num, Real.rpow_one]
    exact (le_div_iff₀ (by positivity)).mpr hprod_le
  calc (S_P.card : ℝ)
      ≤ ∑ n ∈ A_Q, (∑ d ∈ D, if d ∣ n then lam d else 0) ^ 2 := hcard_le_quad
    _ = ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
          (((Finset.Ioc Q (2 * Q)).filter (fun n => n ≡ r [MOD m] ∧ Nat.lcm d1 d2 ∣ n)).card : ℝ) :=
        hquad_expand
    _ ≤ (Q : ℝ) / (m * G) + (z : ℝ) ^ 2 := herr_quad
    _ ≤ (20 / 3 : ℝ) * (Q : ℝ) / ((m.totient : ℝ) * Real.log Q) +
          (1 / 40 : ℝ) * (Q : ℝ) / ((m.totient : ℝ) * Real.log Q) := add_le_add hmain_term hz2_err
    _ ≤ 7 * (Q : ℝ) / ((m.totient : ℝ) * Real.log Q) := by
        have hdiv_nonneg : 0 ≤ (Q : ℝ) / ((m.totient : ℝ) * Real.log Q) := by positivity
        linarith [show (20 / 3 : ℝ) * (Q : ℝ) / ((m.totient : ℝ) * Real.log Q) +
          (1 / 40 : ℝ) * (Q : ℝ) / ((m.totient : ℝ) * Real.log Q) =
          (20 / 3 + 1 / 40 : ℝ) * ((Q : ℝ) / ((m.totient : ℝ) * Real.log Q)) by ring,
          show 7 * (Q : ℝ) / ((m.totient : ℝ) * Real.log Q) =
          7 * ((Q : ℝ) / ((m.totient : ℝ) * Real.log Q)) by ring]

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α) (B : α → Finset β)
    (g : β → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ b ∈ s.biUnion B, g b ≤ ∑ a ∈ s, ∑ b ∈ B a, g b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hat]
    have hadd := Finset.sum_sdiff (f := g)
      (Finset.subset_union_left : B a ⊆ B a ∪ t.biUnion B)
    have hsub : (B a ∪ t.biUnion B) \ B a ⊆ t.biUnion B := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_union] at hx
      rcases hx.1 with h1 | h2
      · exact absurd h1 hx.2
      · exact h2
    have hsdiff : ∑ b ∈ (B a ∪ t.biUnion B) \ B a, g b ≤ ∑ b ∈ t.biUnion B, g b :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hg x
    linarith

private lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (g : β → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ b ∈ s.image f, g b ≤ ∑ a ∈ s, g (f a) := by
  have himg : s.image f = s.biUnion fun a => {f a} := by
    ext b
    simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_singleton, eq_comm]
  rw [himg]
  simpa [Finset.sum_singleton] using sum_biUnion_le_sum s (fun a => {f a}) g hg

private lemma sum_inv_primes_ap_le (m P₀ X r : ℕ) (hm : 20 ≤ m) (hP₀ : 2 * m ^ 10 ≤ P₀)
    (hcop : r.Coprime m) :
    ∑ p ∈ (Finset.Ioc P₀ X).filter (fun p => p.Prime ∧ p ≡ r [MOD m]), (1 : ℝ) / p ≤
      14 * (1 + Real.log (Real.log X / Real.log 2 + 2)) / ((m.totient : ℝ) * Real.log 2) := by
  have hm_pos : 0 < m := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htot_pos : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm_pos
  have hrhs_nonneg : 0 ≤ 14 * (1 + Real.log (Real.log X / Real.log 2 + 2)) /
      ((m.totient : ℝ) * Real.log 2) := by
    have hlogX_nonneg : 0 ≤ Real.log X := by
      rcases eq_or_ne X 0 with rfl | hX0
      · simp
      · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hX0)
    have harg : 1 ≤ Real.log X / Real.log 2 + 2 := by
      have : 0 ≤ Real.log X / Real.log 2 := div_nonneg hlogX_nonneg hlog2_pos.le
      linarith
    have := Real.log_nonneg harg
    positivity
  by_cases hX_le : X ≤ P₀
  · have hfil : (Finset.Ioc P₀ X).filter (fun p => p.Prime ∧ p ≡ r [MOD m]) = ∅ := by
      rw [Finset.Ioc_eq_empty (not_lt.mpr hX_le), Finset.filter_empty]
    simpa [hfil] using hrhs_nonneg
  have hP₀_lt_X : P₀ < X := lt_of_not_ge hX_le
  have hP₀_ge4 : 4 ≤ P₀ := by
    have : 2 * 20 ^ 10 ≤ P₀ := le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hm 10)) hP₀
    omega
  let j0 := Nat.log 2 P₀
  let j1 := Nat.log 2 X
  have hj0_le : j0 ≤ j1 := Nat.log_mono_right hP₀_lt_X.le
  have hj0_ge1 : 1 ≤ j0 := by
    by_contra h0
    have hj0_0 : j0 = 0 := by omega
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) P₀
    change P₀ < 2 ^ (j0 + 1) at hlt
    rw [hj0_0] at hlt
    omega
  have hm10_le_2pow : ∀ j ∈ Finset.Icc j0 j1, m ^ 10 ≤ 2 ^ j := by
    intro j hj
    have hj_ge := (Finset.mem_Icc.mp hj).1
    have hP₀_lt : P₀ < 2 * 2 ^ j0 := by
      have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) P₀
      change P₀ < 2 ^ (j0 + 1) at h
      rwa [pow_succ'] at h
    have hm10_lt : 2 * m ^ 10 < 2 * 2 ^ j0 := hP₀.trans_lt hP₀_lt
    have h1 : m ^ 10 ≤ 2 ^ j0 := by omega
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) hj_ge)
  let Sp := (Finset.Ioc P₀ X).filter (fun p => p.Prime ∧ p ≡ r [MOD m])
  let B (j : ℕ) := (Finset.Ioc (2 ^ j) (2 * 2 ^ j)).filter (fun p => p.Prime ∧ p ≡ r [MOD m])
  have hcover : Sp ⊆ (Finset.Icc j0 j1).biUnion B := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp_Ioc := Finset.mem_Ioc.mp hp'.1
    have hp_pr := hp'.2.1
    let j := Nat.log 2 p
    have hj_mem : j ∈ Finset.Icc j0 j1 :=
      Finset.mem_Icc.mpr ⟨Nat.log_mono_right hp_Ioc.1.le, Nat.log_mono_right hp_Ioc.2⟩
    have hj_lo : 2 ^ j ≤ p := Nat.pow_log_le_self 2 hp_pr.pos.ne'
    have hj_hi : p < 2 * 2 ^ j := by
      have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p
      rwa [pow_succ'] at h
    have hj_strict : 2 ^ j < p := by
      rcases eq_or_lt_of_le hj_lo with heq | hlt
      · exfalso
        have hp_gt2 : 2 < p := lt_of_lt_of_le (by omega) hp_Ioc.1
        have hj2 : 2 ≤ j := by
          by_contra hle
          have hj_le1 : j ≤ 1 := by omega
          have h2le : 2 ^ j ≤ 2 := Nat.pow_le_pow_right (by norm_num) hj_le1 |>.trans (by norm_num)
          omega
        have h2dvd : 2 ∣ p := by
          rw [← heq]
          exact dvd_pow_self 2 (by omega)
        exact absurd (hp_pr.eq_one_or_self_of_dvd 2 h2dvd) (by rintro (h | h) <;> omega)
      · exact hlt
    exact Finset.mem_biUnion.mpr ⟨j, hj_mem,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hj_strict, hj_hi.le⟩, hp'.2⟩⟩
  have hblock : ∀ j ∈ Finset.Icc j0 j1,
      ∑ p ∈ B j, (1 : ℝ) / p ≤ 7 / ((m.totient : ℝ) * Real.log 2) * ((1 : ℝ) / j) := by
    intro j hj
    have hj1 : 1 ≤ j := hj0_ge1.trans (Finset.mem_Icc.mp hj).1
    have hsel := selberg_primes_ap m (2 ^ j) r hm (hm10_le_2pow j hj) hcop
    have hQ_pos : (0 : ℝ) < (2 ^ j : ℕ) := by positivity
    calc ∑ p ∈ B j, (1 : ℝ) / p
        ≤ ∑ _p ∈ B j, (1 : ℝ) / (2 ^ j : ℕ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_gt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          exact one_div_le_one_div_of_le hQ_pos (by exact_mod_cast hp_gt.le)
      _ = ((B j).card : ℝ) / (2 ^ j : ℕ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (7 * ((2 ^ j : ℕ) : ℝ) / ((m.totient : ℝ) * Real.log ((2 ^ j : ℕ) : ℝ))) / (2 ^ j : ℕ) :=
          div_le_div_of_nonneg_right hsel hQ_pos.le
      _ = 7 / ((m.totient : ℝ) * (j * Real.log 2)) := by
          have hlog : Real.log ((2 ^ j : ℕ) : ℝ) = j * Real.log 2 := by
            push_cast; exact Real.log_pow 2 j
          rw [hlog]
          have hjposR : (0 : ℝ) < j := by exact_mod_cast hj1
          field_simp [hQ_pos.ne', htot_pos.ne', hjposR.ne', hlog2_pos.ne']
      _ = 7 / ((m.totient : ℝ) * Real.log 2) * ((1 : ℝ) / j) := by ring
  have hsum_j : ∑ j ∈ Finset.Icc j0 j1, (1 : ℝ) / j ≤
      1 + Real.log (Real.log X / Real.log 2 + 2) := by
    have hsub : Finset.Icc j0 j1 ⊆ Finset.Icc 1 j1 :=
      Finset.Icc_subset_Icc hj0_ge1 le_rfl
    have hj1_ge1 : 1 ≤ j1 := hj0_ge1.trans hj0_le
    have hj1_le : (j1 : ℝ) ≤ Real.log X / Real.log 2 + 2 := by
      have h1 : ((2 ^ j1 : ℕ) : ℝ) ≤ X := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
      have hlog : (j1 : ℝ) * Real.log 2 ≤ Real.log X := by
        have h2 : Real.log ((2 ^ j1 : ℕ) : ℝ) ≤ Real.log X :=
          Real.log_le_log (by positivity) h1
        push_cast at h2
        rwa [Real.log_pow] at h2
      have := (le_div_iff₀ hlog2_pos).mpr hlog
      linarith
    calc ∑ j ∈ Finset.Icc j0 j1, (1 : ℝ) / j
        ≤ ∑ j ∈ Finset.Icc 1 j1, (1 : ℝ) / j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 1 + Real.log j1 := sum_inv_nat_le j1
      _ ≤ 1 + Real.log (Real.log X / Real.log 2 + 2) := by
          gcongr
  calc ∑ p ∈ Sp, (1 : ℝ) / p
      ≤ ∑ p ∈ (Finset.Icc j0 j1).biUnion B, (1 : ℝ) / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
    _ ≤ ∑ j ∈ Finset.Icc j0 j1, ∑ p ∈ B j, (1 : ℝ) / p :=
        sum_biUnion_le_sum _ _ _ fun _ => by positivity
    _ ≤ ∑ j ∈ Finset.Icc j0 j1, 7 / ((m.totient : ℝ) * Real.log 2) * ((1 : ℝ) / j) :=
        Finset.sum_le_sum hblock
    _ = 7 / ((m.totient : ℝ) * Real.log 2) * ∑ j ∈ Finset.Icc j0 j1, (1 : ℝ) / j := by
        rw [← Finset.mul_sum]
    _ ≤ 7 / ((m.totient : ℝ) * Real.log 2) * (1 + Real.log (Real.log X / Real.log 2 + 2)) := by
        gcongr
    _ ≤ 14 * (1 + Real.log (Real.log X / Real.log 2 + 2)) / ((m.totient : ℝ) * Real.log 2) := by
        have hnonneg : 0 ≤ 1 + Real.log (Real.log X / Real.log 2 + 2) := by
          have : 0 ≤ ∑ j ∈ Finset.Icc j0 j1, (1 : ℝ) / j := Finset.sum_nonneg fun _ _ => by positivity
          linarith
        have : 7 / ((m.totient : ℝ) * Real.log 2) * (1 + Real.log (Real.log X / Real.log 2 + 2)) =
            7 * ((1 + Real.log (Real.log X / Real.log 2 + 2)) / ((m.totient : ℝ) * Real.log 2)) := by ring
        have : 14 * (1 + Real.log (Real.log X / Real.log 2 + 2)) / ((m.totient : ℝ) * Real.log 2) =
            14 * ((1 + Real.log (Real.log X / Real.log 2 + 2)) / ((m.totient : ℝ) * Real.log 2)) := by ring
        have hq : 0 ≤ (1 + Real.log (Real.log X / Real.log 2 + 2)) / ((m.totient : ℝ) * Real.log 2) := by
          positivity
        linarith

end SelbergSieve

section MainTheorem

private noncomputable def k0 (m p : ℕ) : ℕ :=
  ((Finset.range (2 * m ^ 12 + 1)).filter (fun k => 2 * m ^ 12 ≤ (max p 2) ^ k)).min'
    ⟨2 * m ^ 12, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (le_max_right p 2) _)⟩⟩

private lemma k0_le_bound (m p : ℕ) : k0 m p ≤ 2 * m ^ 12 := by
  have hmem : k0 m p ∈ (Finset.range (2 * m ^ 12 + 1)).filter
      (fun k => 2 * m ^ 12 ≤ (max p 2) ^ k) := Finset.min'_mem _ _
  have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
  omega

private lemma pow_k0_ge {m p : ℕ} (hp : 2 ≤ p) : 2 * m ^ 12 ≤ p ^ k0 m p := by
  have hmem : k0 m p ∈ (Finset.range (2 * m ^ 12 + 1)).filter
      (fun k => 2 * m ^ 12 ≤ (max p 2) ^ k) := Finset.min'_mem _ _
  have h := (Finset.mem_filter.mp hmem).2
  rwa [max_eq_left hp] at h

private lemma k0_le_of_le {m p e : ℕ} (hp : 2 ≤ p) (he : 2 * m ^ 12 ≤ p ^ e) : k0 m p ≤ e := by
  by_cases h : e ≤ 2 * m ^ 12
  · refine Finset.min'_le _ e (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
    rwa [max_eq_left hp]
  · exact le_trans (k0_le_bound m p) (by omega)

private lemma density_union_dvd_le (M : ℕ) (hM : 0 < M) (Dset : Finset ℕ)
    (hdvd : ∀ d ∈ Dset, 0 < d ∧ d ∣ M) :
    (((Finset.range M).filter (fun n => ∃ d ∈ Dset, d ∣ n)).card : ℝ) / M ≤
      ∑ d ∈ Dset, (1 : ℝ) / d := by
  have hsub : (Finset.range M).filter (fun n => ∃ d ∈ Dset, d ∣ n) ⊆
      Dset.biUnion (fun d => (Finset.range M).filter (d ∣ ·)) := by
    intro n hn
    obtain ⟨hnM, d, hd, hdn⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hnM, hdn⟩⟩
  have hcard : (((Finset.range M).filter (fun n => ∃ d ∈ Dset, d ∣ n)).card : ℝ) ≤
      ∑ d ∈ Dset, (((Finset.range M).filter (d ∣ ·)).card : ℝ) := by
    have hc : ((Finset.range M).filter (fun n => ∃ d ∈ Dset, d ∣ n)).card ≤
        ∑ d ∈ Dset, ((Finset.range M).filter (d ∣ ·)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hc
  calc (((Finset.range M).filter (fun n => ∃ d ∈ Dset, d ∣ n)).card : ℝ) / M
      ≤ (∑ d ∈ Dset, (((Finset.range M).filter (d ∣ ·)).card : ℝ)) / M :=
        div_le_div_of_nonneg_right hcard (by positivity)
    _ = ∑ d ∈ Dset, (((Finset.range M).filter (d ∣ ·)).card : ℝ) / M := Finset.sum_div _ _ _
    _ = ∑ d ∈ Dset, (1 : ℝ) / d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        exact card_range_filter_dvd_div d M (hdvd d hd).1 hM (hdvd d hd).2

private lemma mod_inv_prop {m c p : ℕ} (hm : 0 < m) (hcop : c.Coprime m) (hcp : c * p ≡ 1 [MOD m]) :
    let r := (((ZMod.unitOfCoprime c hcop : (ZMod m)ˣ)⁻¹ : (ZMod m)ˣ) : ZMod m).val
    r.Coprime m ∧ p ≡ r [MOD m] := by
  have : NeZero m := ⟨hm.ne'⟩
  let u := ZMod.unitOfCoprime c hcop
  let r := ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val
  have hr_coe : (r : ZMod m) = ((u⁻¹ : (ZMod m)ˣ) : ZMod m) := ZMod.natCast_zmod_val _
  have hu_coe : (u : ZMod m) = (c : ZMod m) := ZMod.coe_unitOfCoprime c hcop
  have hmul : (c : ZMod m) * (r : ZMod m) = 1 := by
    rw [← hu_coe, hr_coe, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hcpZ : (c : ZMod m) * (p : ZMod m) = 1 := by
    have h1 := (ZMod.natCast_eq_natCast_iff (c * p) 1 m).mpr hcp
    simpa [Nat.cast_mul, Nat.cast_one] using h1
  have hp_eq : (p : ZMod m) = (r : ZMod m) := by
    calc (p : ZMod m) = 1 * (p : ZMod m) := (one_mul _).symm
      _ = ((r : ZMod m) * (c : ZMod m)) * (p : ZMod m) := by
          rw [mul_comm (r : ZMod m) (c : ZMod m), hmul]
      _ = (r : ZMod m) * ((c : ZMod m) * (p : ZMod m)) := by ring
      _ = (r : ZMod m) * 1 := by rw [hcpZ]
      _ = (r : ZMod m) := mul_one _
  have hpr : p ≡ r [MOD m] := (ZMod.natCast_eq_natCast_iff p r m).mp hp_eq
  have hrc : r * c ≡ 1 [MOD m] := by
    refine (ZMod.natCast_eq_natCast_iff (r * c) 1 m).mp ?_
    push_cast
    rw [mul_comm, hmul]
  have hrc_cop : (r * c).Coprime m := by
    rw [coprime_mod_left_iff]
    rw [Nat.ModEq] at hrc
    rw [hrc, ← coprime_mod_left_iff]
    exact Nat.coprime_one_left m
  exact ⟨hrc_cop.coprime_dvd_left (dvd_mul_right r c), hpr⟩

private noncomputable def invMod (m c : ℕ) : ℕ :=
  if h : 0 < m ∧ c.Coprime m then
    letI : NeZero m := ⟨h.1.ne'⟩
    (((ZMod.unitOfCoprime c h.2 : (ZMod m)ˣ)⁻¹ : (ZMod m)ˣ) : ZMod m).val
  else 0

private lemma invMod_coprime {m c : ℕ} (hm : 0 < m) (hcop : c.Coprime m) :
    (invMod m c).Coprime m := by
  have : NeZero m := ⟨hm.ne'⟩
  let u := ZMod.unitOfCoprime c hcop
  let r := ((u⁻¹ : (ZMod m)ˣ) : ZMod m).val
  have hr_eq : invMod m c = r := by
    dsimp only [invMod]
    rw [dif_pos ⟨hm, hcop⟩]
  have hr_coe : (r : ZMod m) = ((u⁻¹ : (ZMod m)ˣ) : ZMod m) := ZMod.natCast_zmod_val _
  have hu_coe : (u : ZMod m) = (c : ZMod m) := ZMod.coe_unitOfCoprime c hcop
  have hmul : (r : ZMod m) * (c : ZMod m) = 1 := by
    rw [← hu_coe, hr_coe, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hrc : r * c ≡ 1 [MOD m] := by
    refine (ZMod.natCast_eq_natCast_iff (r * c) 1 m).mp ?_
    push_cast
    exact hmul
  have hrc_cop : (r * c).Coprime m := by
    rw [coprime_mod_left_iff]
    rw [Nat.ModEq] at hrc
    rw [hrc, ← coprime_mod_left_iff]
    exact Nat.coprime_one_left m
  rw [hr_eq]
  exact hrc_cop.coprime_dvd_left (dvd_mul_right r c)

private lemma invMod_spec {m c p : ℕ} (hm : 0 < m) (hcop : c.Coprime m) (hcp : c * p ≡ 1 [MOD m]) :
    (invMod m c).Coprime m ∧ p ≡ invMod m c [MOD m] := by
  have : NeZero m := ⟨hm.ne'⟩
  have h := mod_inv_prop hm hcop hcp
  dsimp only [invMod]
  rw [dif_pos ⟨hm, hcop⟩]
  exact h

private lemma e3_bound_helper (m X E P₀ L B : ℕ) (α β η : ℝ)
    (hm20 : 20 ≤ m) (hP₀ : 2 * m ^ 10 ≤ P₀) (hX3 : 3 ≤ X) (hE : E = X)
    (hL_le : (L : ℝ) ≤ β * Real.log m) (hlogX_le : Real.log (X : ℝ) ≤ (m : ℝ) ^ α)
    (hη_pos : 0 < η) (hB : B = ⌈(2 : ℝ) ^ (1 / η)⌉₊) :
    let M := ∏ q ∈ primesUpTo X, q ^ E
    let Cset := (Finset.Icc 1 X).filter (·.Coprime m)
    let Pset (c : ℕ) := (Finset.Ioc P₀ X).filter (fun p => p.Prime ∧ p ≡ invMod m c [MOD m])
    let E3 := (Finset.range M).filter (fun n => omegaLe X n ≤ L ∧ ∃ cp ∈ Cset.sigma Pset, cp.1 * cp.2 ∣ n)
    (E3.card : ℝ) / M ≤
      (m : ℝ) ^ (β * Real.log 2) * Real.exp 3 *
        (14 * (1 + Real.log ((m : ℝ) ^ α / Real.log 2 + 2)) /
          (((2 : ℝ) ^ B)⁻¹ * (m : ℝ) ^ (1 - η) * Real.log 2)) := by
  intro M Cset Pset E3
  have hm_pos : 0 < m := by omega
  have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hE_ge1 : 1 ≤ E := by omega
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _
  have hM_posR : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hcard_sum : (E3.card : ℝ) / M ≤
      (2 : ℝ) ^ L * ((1 / (M : ℝ)) * ∑ n ∈ E3, ((2 : ℝ) ^ omegaLe X n)⁻¹) := by
    have h1 : (E3.card : ℝ) ≤ ∑ n ∈ E3, (2 : ℝ) ^ L * ((2 : ℝ) ^ omegaLe X n)⁻¹ := by
      calc (E3.card : ℝ) = ∑ _n ∈ E3, (1 : ℝ) := by simp
        _ ≤ ∑ n ∈ E3, (2 : ℝ) ^ L * ((2 : ℝ) ^ omegaLe X n)⁻¹ := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn_le : omegaLe X n ≤ L := (Finset.mem_filter.mp hn).2.1
            have hpow_le : (2 : ℝ) ^ omegaLe X n ≤ (2 : ℝ) ^ L :=
              pow_le_pow_right₀ (by norm_num) hn_le
            calc (1 : ℝ) = (2 : ℝ) ^ omegaLe X n * ((2 : ℝ) ^ omegaLe X n)⁻¹ :=
                  (mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))).symm
              _ ≤ (2 : ℝ) ^ L * ((2 : ℝ) ^ omegaLe X n)⁻¹ := by gcongr
    rw [← Finset.mul_sum] at h1
    calc (E3.card : ℝ) / M
        ≤ ((2 : ℝ) ^ L * ∑ n ∈ E3, ((2 : ℝ) ^ omegaLe X n)⁻¹) / M :=
          div_le_div_of_nonneg_right h1 hM_posR.le
      _ = (2 : ℝ) ^ L * ((1 / (M : ℝ)) * ∑ n ∈ E3, ((2 : ℝ) ^ omegaLe X n)⁻¹) := by ring
  have hE3_sub : E3 ⊆ (Cset.sigma Pset).biUnion (fun cp => (Finset.range M).filter (cp.1 * cp.2 ∣ ·)) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    obtain ⟨cp, hcp, hdvd⟩ := hn'.2.2
    exact Finset.mem_biUnion.mpr ⟨cp, hcp, Finset.mem_filter.mpr ⟨hn'.1, hdvd⟩⟩
  have hsum_E3 : ∑ n ∈ E3, ((2 : ℝ) ^ omegaLe X n)⁻¹ ≤
      ∑ cp ∈ Cset.sigma Pset, ∑ n ∈ (Finset.range M).filter (cp.1 * cp.2 ∣ ·),
        ((2 : ℝ) ^ omegaLe X n)⁻¹ := by
    calc ∑ n ∈ E3, ((2 : ℝ) ^ omegaLe X n)⁻¹
        ≤ ∑ n ∈ (Cset.sigma Pset).biUnion (fun cp => (Finset.range M).filter (cp.1 * cp.2 ∣ ·)),
            ((2 : ℝ) ^ omegaLe X n)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hE3_sub fun _ _ _ => by positivity
      _ ≤ ∑ cp ∈ Cset.sigma Pset, ∑ n ∈ (Finset.range M).filter (cp.1 * cp.2 ∣ ·),
            ((2 : ℝ) ^ omegaLe X n)⁻¹ :=
          sum_biUnion_le_sum _ _ _ fun _ => by positivity
  have hprod_nonneg : 0 ≤ ∏ q ∈ primesUpTo X, (1 - (2 * (q : ℝ))⁻¹) :=
    Finset.prod_nonneg fun q hq => by
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_filter.mp hq).2.two_le
      have : (2 * (q : ℝ))⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr (by linarith)
      linarith
  have hterm_cp : ∀ c ∈ Cset, ∀ p ∈ Pset c,
      (1 / (M : ℝ)) * ∑ n ∈ (Finset.range M).filter (c * p ∣ ·), ((2 : ℝ) ^ omegaLe X n)⁻¹ ≤
        (∏ q ∈ primesUpTo X, (1 - (2 * (q : ℝ))⁻¹)) * (hWeight c / c) * ((1 : ℝ) / p) := by
    intro c hc p hp
    have hc' := Finset.mem_filter.mp hc
    have hc_Icc := Finset.mem_Icc.mp hc'.1
    have hc1 : 1 ≤ c := hc_Icc.1
    have hcX : c ≤ X := hc_Icc.2
    have hp' := Finset.mem_filter.mp hp
    have hp_Ioc := Finset.mem_Ioc.mp hp'.1
    have hp_pr : p.Prime := hp'.2.1
    have hpX : p ≤ X := hp_Ioc.2
    have hcp_pos : 0 < c * p := Nat.mul_pos hc1 hp_pr.pos
    have hcp_pf : (c * p).primeFactors ⊆ primesUpTo X := by
      intro q hq
      rw [Nat.primeFactors_mul (by omega) hp_pr.ne_zero] at hq
      rcases Finset.mem_union.mp hq with hqc | hqp
      · have hq_pr := Nat.prime_of_mem_primeFactors hqc
        have hqc_le : q ≤ c := Nat.le_of_mem_primeFactors hqc
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq_pr⟩
      · rw [hp_pr.primeFactors, Finset.mem_singleton] at hqp
        subst hqp
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_pr⟩
    have hcp_fac : ∀ q ∈ primesUpTo X, (c * p).factorization q ≤ E := by
      intro q _
      rw [Nat.factorization_mul (by omega) hp_pr.ne_zero, Finsupp.add_apply]
      have hc_fac_lt : c.factorization q < X := by
        by_cases hq_mem : q ∈ c.primeFactors
        · have hq_pr := Nat.prime_of_mem_primeFactors hq_mem
          have h1 : c.factorization q < 2 ^ c.factorization q := Nat.lt_two_pow_self
          have h2 : 2 ^ c.factorization q ≤ q ^ c.factorization q := Nat.pow_le_pow_left hq_pr.two_le _
          have h3 : q ^ c.factorization q ≤ c := Nat.le_of_dvd hc1 (Nat.ordProj_dvd c q)
          omega
        · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hq_mem
          rw [hq_mem]; omega
      have hp_fac_le : p.factorization q ≤ 1 := by
        rw [hp_pr.factorization, Finsupp.single_apply]
        split_ifs <;> omega
      omega
    have hw := weighted_dvd_avg X E (c * p) hE_ge1 hcp_pos hcp_pf hcp_fac
    dsimp only at hw
    change (1 / (M : ℝ)) * ∑ n ∈ (Finset.range M).filter (c * p ∣ ·), ((2 : ℝ) ^ omegaLe X n)⁻¹ =
        (∏ p ∈ primesUpTo X, (1 - (2 * (p : ℝ))⁻¹)) * ((c * p : ℕ) : ℝ)⁻¹ * hWeight (c * p) at hw
    rw [hw]
    have hW_le : hWeight (c * p) ≤ hWeight c := by
      have hW_c_nonneg : 0 ≤ hWeight c := Finset.prod_nonneg fun q hq => by
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
        exact div_nonneg (by linarith) (by linarith)
      rw [hWeight, Nat.primeFactors_mul (by omega) hp_pr.ne_zero, hp_pr.primeFactors]
      by_cases hpc : p ∈ c.primeFactors
      · have hunion : c.primeFactors ∪ {p} = c.primeFactors :=
          Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hpc)
        rw [hunion]; rfl
      · rw [Finset.union_comm, Finset.singleton_union, Finset.prod_insert hpc]
        have hpfac : (p : ℝ) / (2 * p - 1) ≤ 1 := by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
          rw [div_le_one (by linarith)]; linarith
        exact mul_le_of_le_one_left hW_c_nonneg hpfac
    have hrew : ((c * p : ℕ) : ℝ)⁻¹ * hWeight (c * p) ≤ (hWeight c / c) * ((1 : ℝ) / p) := by
      have hc0 : (c : ℝ) ≠ 0 := by positivity
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pr.pos.ne'
      calc ((c * p : ℕ) : ℝ)⁻¹ * hWeight (c * p)
          ≤ ((c * p : ℕ) : ℝ)⁻¹ * hWeight c := by gcongr
        _ = (hWeight c / c) * ((1 : ℝ) / p) := by push_cast; field_simp [hc0, hp0]
    calc (∏ q ∈ primesUpTo X, (1 - (2 * (q : ℝ))⁻¹)) * ((c * p : ℕ) : ℝ)⁻¹ * hWeight (c * p)
        = (∏ q ∈ primesUpTo X, (1 - (2 * (q : ℝ))⁻¹)) * (((c * p : ℕ) : ℝ)⁻¹ * hWeight (c * p)) := by ring
      _ ≤ (∏ q ∈ primesUpTo X, (1 - (2 * (q : ℝ))⁻¹)) * ((hWeight c / c) * ((1 : ℝ) / p)) :=
          mul_le_mul_of_nonneg_left hrew hprod_nonneg
      _ = (∏ q ∈ primesUpTo X, (1 - (2 * (q : ℝ))⁻¹)) * (hWeight c / c) * ((1 : ℝ) / p) := by ring
  let Cap : ℝ := 14 * (1 + Real.log (Real.log X / Real.log 2 + 2)) / ((m.totient : ℝ) * Real.log 2)
  have hCap_nonneg : 0 ≤ Cap := by
    have hlogX_nonneg : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have harg : 1 ≤ Real.log (X : ℝ) / Real.log 2 + 2 := by
      have : 0 ≤ Real.log (X : ℝ) / Real.log 2 := div_nonneg hlogX_nonneg hlog2_pos.le
      linarith
    have := Real.log_nonneg harg
    have htot_pos : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm_pos
    exact div_nonneg (mul_nonneg (by norm_num) (by linarith)) (mul_nonneg htot_pos.le hlog2_pos.le)
  have hsum_sigma : (1 / (M : ℝ)) * ∑ n ∈ E3, ((2 : ℝ) ^ omegaLe X n)⁻¹ ≤ Real.exp 3 * Cap := by
    have h1 : (1 / (M : ℝ)) * ∑ n ∈ E3, ((2 : ℝ) ^ omegaLe X n)⁻¹ ≤
        ∑ c ∈ Cset, ∑ p ∈ Pset c,
          ((1 / (M : ℝ)) * ∑ n ∈ (Finset.range M).filter (c * p ∣ ·), ((2 : ℝ) ^ omegaLe X n)⁻¹) := by
      calc (1 / (M : ℝ)) * ∑ n ∈ E3, ((2 : ℝ) ^ omegaLe X n)⁻¹
          ≤ (1 / (M : ℝ)) * ∑ cp ∈ Cset.sigma Pset,
              ∑ n ∈ (Finset.range M).filter (cp.1 * cp.2 ∣ ·), ((2 : ℝ) ^ omegaLe X n)⁻¹ :=
            mul_le_mul_of_nonneg_left hsum_E3 (one_div_nonneg.mpr hM_posR.le)
        _ = ∑ cp ∈ Cset.sigma Pset, (1 / (M : ℝ)) *
              ∑ n ∈ (Finset.range M).filter (cp.1 * cp.2 ∣ ·), ((2 : ℝ) ^ omegaLe X n)⁻¹ :=
            Finset.mul_sum _ _ _
        _ = ∑ c ∈ Cset, ∑ p ∈ Pset c, (1 / (M : ℝ)) *
              ∑ n ∈ (Finset.range M).filter (c * p ∣ ·), ((2 : ℝ) ^ omegaLe X n)⁻¹ := by
            rw [Finset.sum_sigma]
    have h2 : ∑ c ∈ Cset, ∑ p ∈ Pset c,
          ((1 / (M : ℝ)) * ∑ n ∈ (Finset.range M).filter (c * p ∣ ·), ((2 : ℝ) ^ omegaLe X n)⁻¹) ≤
        (∏ q ∈ primesUpTo X, (1 - (2 * (q : ℝ))⁻¹)) * (∑ c ∈ Finset.Icc 1 X, hWeight c / c) * Cap := by
      have hstep1 : ∑ c ∈ Cset, ∑ p ∈ Pset c,
            ((1 / (M : ℝ)) * ∑ n ∈ (Finset.range M).filter (c * p ∣ ·), ((2 : ℝ) ^ omegaLe X n)⁻¹) ≤
          ∑ c ∈ Cset, ∑ p ∈ Pset c,
            (∏ q ∈ primesUpTo X, (1 - (2 * (q : ℝ))⁻¹)) * (hWeight c / c) * ((1 : ℝ) / p) :=
        Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun p hp => hterm_cp c hc p hp
      have hstep2 : ∀ c ∈ Cset,
          ∑ p ∈ Pset c, (∏ q ∈ primesUpTo X, (1 - (2 * (q : ℝ))⁻¹)) * (hWeight c / c) * ((1 : ℝ) / p) ≤
            (∏ q ∈ primesUpTo X, (1 - (2 * (q : ℝ))⁻¹)) * (hWeight c / c) * Cap := by
        intro c hc
        have hcm : c.Coprime m := (Finset.mem_filter.mp hc).2
        have hinv_cop : (invMod m c).Coprime m := invMod_coprime hm_pos hcm
        have hap := sum_inv_primes_ap_le m P₀ X (invMod m c) hm20 hP₀ hinv_cop
        have hWc_nonneg : 0 ≤ hWeight c := Finset.prod_nonneg fun q hq => by
          have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
          exact div_nonneg (by linarith) (by linarith)
        have hA_nonneg : 0 ≤ (∏ q ∈ primesUpTo X, (1 - (2 * (q : ℝ))⁻¹)) * (hWeight c / c) :=
          mul_nonneg hprod_nonneg (div_nonneg hWc_nonneg (Nat.cast_nonneg c))
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hap hA_nonneg
      have hsum_le : ∑ c ∈ Cset, hWeight c / c ≤ ∑ c ∈ Finset.Icc 1 X, hWeight c / c :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c _ _ => by
          have hWc_nonneg : 0 ≤ hWeight c := Finset.prod_nonneg fun q hq => by
            have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
            exact div_nonneg (by linarith) (by linarith)
          exact div_nonneg hWc_nonneg (Nat.cast_nonneg c)
      calc ∑ c ∈ Cset, ∑ p ∈ Pset c,
              ((1 / (M : ℝ)) * ∑ n ∈ (Finset.range M).filter (c * p ∣ ·), ((2 : ℝ) ^ omegaLe X n)⁻¹)
          ≤ ∑ c ∈ Cset, ∑ p ∈ Pset c,
              (∏ q ∈ primesUpTo X, (1 - (2 * (q : ℝ))⁻¹)) * (hWeight c / c) * ((1 : ℝ) / p) := hstep1
        _ ≤ ∑ c ∈ Cset, (∏ q ∈ primesUpTo X, (1 - (2 * (q : ℝ))⁻¹)) * (hWeight c / c) * Cap :=
            Finset.sum_le_sum hstep2
        _ = (∏ q ∈ primesUpTo X, (1 - (2 * (q : ℝ))⁻¹)) * (∑ c ∈ Cset, hWeight c / c) * Cap := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ (∏ q ∈ primesUpTo X, (1 - (2 * (q : ℝ))⁻¹)) * (∑ c ∈ Finset.Icc 1 X, hWeight c / c) * Cap :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le hprod_nonneg) hCap_nonneg
    calc (1 / (M : ℝ)) * ∑ n ∈ E3, ((2 : ℝ) ^ omegaLe X n)⁻¹
        ≤ ∑ c ∈ Cset, ∑ p ∈ Pset c,
            ((1 / (M : ℝ)) * ∑ n ∈ (Finset.range M).filter (c * p ∣ ·), ((2 : ℝ) ^ omegaLe X n)⁻¹) := h1
      _ ≤ (∏ q ∈ primesUpTo X, (1 - (2 * (q : ℝ))⁻¹)) * (∑ c ∈ Finset.Icc 1 X, hWeight c / c) * Cap := h2
      _ ≤ Real.exp 3 * Cap := mul_le_mul_of_nonneg_right (prod_mul_sum_h_le X) hCap_nonneg
  have h2L_le : (2 : ℝ) ^ L ≤ (m : ℝ) ^ (β * Real.log 2) := by
    calc (2 : ℝ) ^ L
        = Real.exp (Real.log 2 * (L : ℝ)) := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
      _ ≤ Real.exp (Real.log 2 * (β * Real.log m)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL_le hlog2_pos.le)
      _ = Real.exp (Real.log m * (β * Real.log 2)) := by
          rw [show Real.log 2 * (β * Real.log m) = Real.log m * (β * Real.log 2) by ring]
      _ = (m : ℝ) ^ (β * Real.log 2) := (Real.rpow_def_of_pos hmR_pos _).symm
  have hCap_le : Cap ≤ 14 * (1 + Real.log ((m : ℝ) ^ α / Real.log 2 + 2)) /
      (((2 : ℝ) ^ B)⁻¹ * (m : ℝ) ^ (1 - η) * Real.log 2) := by
    have hlogX_nonneg : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have harg1 : 0 < Real.log (X : ℝ) / Real.log 2 + 2 := by
      have : 0 ≤ Real.log (X : ℝ) / Real.log 2 := div_nonneg hlogX_nonneg hlog2_pos.le
      linarith
    have htot_lb := totient_lower_bound hη_pos m hm_pos
    change ((2 : ℝ) ^ ⌈(2 : ℝ) ^ (1 / η)⌉₊)⁻¹ * (m : ℝ) ^ (1 - η) ≤ (m.totient : ℝ) at htot_lb
    rw [← hB] at htot_lb
    have hden_pos : 0 < ((2 : ℝ) ^ B)⁻¹ * (m : ℝ) ^ (1 - η) * Real.log 2 := by positivity
    have hnum_le : 14 * (1 + Real.log (Real.log (X : ℝ) / Real.log 2 + 2)) ≤
        14 * (1 + Real.log ((m : ℝ) ^ α / Real.log 2 + 2)) := by
      have hdiv : Real.log (X : ℝ) / Real.log 2 + 2 ≤ (m : ℝ) ^ α / Real.log 2 + 2 := by
        linarith [div_le_div_of_nonneg_right hlogX_le hlog2_pos.le]
      have hlog := Real.log_le_log harg1 hdiv
      linarith
    have hnum_nonneg : 0 ≤ 14 * (1 + Real.log ((m : ℝ) ^ α / Real.log 2 + 2)) := by
      have h1 : 1 ≤ (m : ℝ) ^ α / Real.log 2 + 2 := by
        have : 0 ≤ (m : ℝ) ^ α / Real.log 2 := div_nonneg (Real.rpow_nonneg hmR_pos.le _) hlog2_pos.le
        linarith
      have := Real.log_nonneg h1
      linarith
    have hden_le : ((2 : ℝ) ^ B)⁻¹ * (m : ℝ) ^ (1 - η) * Real.log 2 ≤ (m.totient : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right htot_lb hlog2_pos.le
    exact div_le_div₀ hnum_nonneg hnum_le hden_pos hden_le
  have hE3_le1 : (E3.card : ℝ) / M ≤ (2 : ℝ) ^ L * (Real.exp 3 * Cap) :=
    hcard_sum.trans (mul_le_mul_of_nonneg_left hsum_sigma (pow_nonneg (by norm_num) L))
  have hRHS1 : (2 : ℝ) ^ L * (Real.exp 3 * Cap) ≤
      (m : ℝ) ^ (β * Real.log 2) * (Real.exp 3 *
        (14 * (1 + Real.log ((m : ℝ) ^ α / Real.log 2 + 2)) /
          (((2 : ℝ) ^ B)⁻¹ * (m : ℝ) ^ (1 - η) * Real.log 2))) :=
    mul_le_mul h2L_le (mul_le_mul_of_nonneg_left hCap_le (Real.exp_pos 3).le)
      (mul_nonneg (Real.exp_pos 3).le hCap_nonneg) (Real.rpow_pos_of_pos hmR_pos _).le
  calc (E3.card : ℝ) / M
      ≤ (m : ℝ) ^ (β * Real.log 2) * (Real.exp 3 *
          (14 * (1 + Real.log ((m : ℝ) ^ α / Real.log 2 + 2)) /
            (((2 : ℝ) ^ B)⁻¹ * (m : ℝ) ^ (1 - η) * Real.log 2))) := hE3_le1.trans hRHS1
    _ = (m : ℝ) ^ (β * Real.log 2) * Real.exp 3 *
          (14 * (1 + Real.log ((m : ℝ) ^ α / Real.log 2 + 2)) /
            (((2 : ℝ) ^ B)⁻¹ * (m : ℝ) ^ (1 - η) * Real.log 2)) := by ring

private lemma log_rpow_le_helper {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    Real.log (m : ℝ) ≤ (1 / ε) * (m : ℝ) ^ ε := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hmpos ε)
  rw [Real.log_rpow hmpos] at h1
  have h2 : ε * Real.log (m : ℝ) ≤ (m : ℝ) ^ ε := by linarith
  calc Real.log (m : ℝ) = (1 / ε) * (ε * Real.log (m : ℝ)) := by field_simp [hε.ne']
    _ ≤ (1 / ε) * (m : ℝ) ^ ε := by gcongr

private lemma tendsto_term1 (α β : ℝ) (hα_lt_β : α < β) :
    Tendsto (fun m : ℕ => (α * Real.log m + 10) / (((β - α) / 2) * Real.log m) ^ 2) atTop (𝓝 0) := by
  have hlog_inv : Tendsto (fun m : ℕ => (Real.log (m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  let c := ((β - α) / 2) ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (by linarith)
  have h1 : Tendsto (fun m : ℕ => (α / c) * (Real.log (m : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using hlog_inv.const_mul (α / c)
  have h2 : Tendsto (fun m : ℕ => (10 / c) * ((Real.log (m : ℝ))⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using (hlog_inv.pow 2).const_mul (10 / c)
  have hsum : Tendsto (fun m : ℕ => (α / c) * (Real.log (m : ℝ))⁻¹ +
      (10 / c) * ((Real.log (m : ℝ))⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa using h1.add h2
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hlog_ne : Real.log (m : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
  dsimp only [c]
  field_simp [hlog_ne]

private lemma tendsto_term4 (β : ℝ) (hβ_pos : 0 < β) :
    Tendsto (fun m : ℕ => (1 + (β * Real.log m) * (Real.log 2 + 12 * Real.log m)) / m) atTop (𝓝 0) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_ub : Tendsto (fun m : ℕ => (1 : ℝ) / m +
      (β * (4 * (m : ℝ) ^ (1 / 4 : ℝ)) * (Real.log 2 + 48 * (m : ℝ) ^ (1 / 4 : ℝ))) / m) atTop (𝓝 0) := by
    have ha : Tendsto (fun m : ℕ => (1 : ℝ) / m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hb1 : Tendsto (fun m : ℕ => (4 * β * Real.log 2) * (m : ℝ) ^ (-(3 / 4 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (3 / 4 : ℝ))).comp
        tendsto_natCast_atTop_atTop).const_mul (4 * β * Real.log 2)
    have hb2 : Tendsto (fun m : ℕ => (192 * β) * (m : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))).comp
        tendsto_natCast_atTop_atTop).const_mul (192 * β)
    have hsum := ha.add (hb1.add hb2)
    rw [add_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    have hr1 : (m : ℝ) ^ (1 / 4 : ℝ) / m = (m : ℝ) ^ (-(3 / 4 : ℝ)) := by
      conv_lhs => arg 2; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_sub hmpos]; norm_num
    have hr2 : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) / m = (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hmpos]
      conv_lhs => arg 2; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_sub hmpos]; norm_num
    calc (1 : ℝ) / m + ((4 * β * Real.log 2) * (m : ℝ) ^ (-(3 / 4 : ℝ)) + (192 * β) * (m : ℝ) ^ (-(1 / 2 : ℝ)))
        = (1 : ℝ) / m + (4 * β * Real.log 2) * ((m : ℝ) ^ (1 / 4 : ℝ) / m) +
            (192 * β) * ((m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) / m) := by rw [hr1, hr2]; ring
      _ = (1 : ℝ) / m + (β * (4 * (m : ℝ) ^ (1 / 4 : ℝ)) * (Real.log 2 + 48 * (m : ℝ) ^ (1 / 4 : ℝ))) / m := by
          ring
  refine squeeze_zero' (Eventually.of_forall fun m => ?_) ?_ h_ub
  · by_cases hm0 : m = 0
    · simp [hm0]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm0
      have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
      positivity
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have hlog_le := log_rpow_le_helper (by norm_num : (0 : ℝ) < 1 / 4) hm
    rw [show (1 / (1 / 4 : ℝ)) = 4 by norm_num] at hlog_le
    have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    have h12 : 12 * Real.log (m : ℝ) ≤ 48 * (m : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have hprod : (β * Real.log m) * (Real.log 2 + 12 * Real.log m) ≤
        β * (4 * (m : ℝ) ^ (1 / 4 : ℝ)) * (Real.log 2 + 48 * (m : ℝ) ^ (1 / 4 : ℝ)) := by
      gcongr
    rw [add_div]
    gcongr

private lemma tendsto_term5 (α β η : ℝ) (B : ℕ) (hα_pos : 0 ≤ α) (hη_pos : 0 < η)
    (hβ_η : β * Real.log 2 - (1 - η) = -η) :
    Tendsto (fun m : ℕ =>
      (m : ℝ) ^ (β * Real.log 2) * Real.exp 3 *
        (14 * (1 + Real.log ((m : ℝ) ^ α / Real.log 2 + 2)) /
          (((2 : ℝ) ^ B)⁻¹ * (m : ℝ) ^ (1 - η) * Real.log 2))) atTop (𝓝 0) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ε : ℝ := η / 2
  have hε_pos : 0 < ε := by positivity
  let C5 : ℝ := Real.exp 3 * 14 / (((2 : ℝ) ^ B)⁻¹ * Real.log 2)
  have hC5_pos : 0 < C5 := by positivity
  have hconst : ∃ K5 : ℝ, ∀ m : ℕ, 2 ≤ m →
      1 + Real.log ((m : ℝ) ^ α / Real.log 2 + 2) ≤ K5 * (m : ℝ) ^ ε := by
    let A5 : ℝ := max (1 / Real.log 2 + 2) 1
    let K5 : ℝ := 1 + Real.log A5 + α / ε
    refine ⟨K5, fun m hm => ?_⟩
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hm_le_ma : (m : ℝ) ^ α ≥ 1 := Real.one_le_rpow hm1 hα_pos
    have harg_le : (m : ℝ) ^ α / Real.log 2 + 2 ≤ A5 * (m : ℝ) ^ α := by
      have h1 : (m : ℝ) ^ α / Real.log 2 + 2 ≤ (1 / Real.log 2) * (m : ℝ) ^ α + 2 * (m : ℝ) ^ α := by
        rw [div_eq_inv_mul, one_div]
        linarith
      calc (m : ℝ) ^ α / Real.log 2 + 2
          ≤ (1 / Real.log 2) * (m : ℝ) ^ α + 2 * (m : ℝ) ^ α := h1
        _ = (1 / Real.log 2 + 2) * (m : ℝ) ^ α := by ring
        _ ≤ A5 * (m : ℝ) ^ α := by
            gcongr; exact le_max_left _ _
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have harg_pos : 0 < (m : ℝ) ^ α / Real.log 2 + 2 := by positivity
    have hA5_pos : 0 < A5 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hlog_le : Real.log ((m : ℝ) ^ α / Real.log 2 + 2) ≤ Real.log A5 + α * Real.log m := by
      calc Real.log ((m : ℝ) ^ α / Real.log 2 + 2)
          ≤ Real.log (A5 * (m : ℝ) ^ α) := Real.log_le_log harg_pos harg_le
        _ = Real.log A5 + Real.log ((m : ℝ) ^ α) := Real.log_mul hA5_pos.ne' (by positivity)
        _ = Real.log A5 + α * Real.log m := by rw [Real.log_rpow hm_pos]
    have hlogm := log_rpow_le_helper hε_pos (by omega : 1 ≤ m)
    have hm_eps_ge1 : 1 ≤ (m : ℝ) ^ ε := Real.one_le_rpow hm1 hε_pos.le
    have hA5_nonneg : 0 ≤ Real.log A5 := Real.log_nonneg (le_max_right _ _)
    calc 1 + Real.log ((m : ℝ) ^ α / Real.log 2 + 2)
        ≤ 1 + Real.log A5 + α * ((1 / ε) * (m : ℝ) ^ ε) := by
          have := mul_le_mul_of_nonneg_left hlogm hα_pos
          linarith
      _ ≤ (1 + Real.log A5) * (m : ℝ) ^ ε + (α / ε) * (m : ℝ) ^ ε := by
          have h1 : 1 + Real.log A5 ≤ (1 + Real.log A5) * (m : ℝ) ^ ε :=
            le_mul_of_one_le_right (by linarith) hm_eps_ge1
          linarith [show α * ((1 / ε) * (m : ℝ) ^ ε) = (α / ε) * (m : ℝ) ^ ε by ring]
      _ = K5 * (m : ℝ) ^ ε := by dsimp [K5]; ring
  obtain ⟨K5, hK5⟩ := hconst
  have hpow_neg : 0 < -(β * Real.log 2 + ε - (1 - η)) := by
    dsimp [ε]; linarith
  have h_ub : Tendsto (fun m : ℕ => (C5 * K5) * (m : ℝ) ^ (β * Real.log 2 + ε - (1 - η))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hpow_neg).comp tendsto_natCast_atTop_atTop).const_mul (C5 * K5)
      |>.congr fun m => by simp [sub_eq_add_neg, add_assoc]
  refine squeeze_zero' (Eventually.of_forall fun m => ?_) ?_ h_ub
  · have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hpow1 : 0 ≤ (m : ℝ) ^ (β * Real.log 2) := Real.rpow_nonneg hm_nonneg _
    have hpow2 : 0 ≤ (m : ℝ) ^ α := Real.rpow_nonneg hm_nonneg _
    have hpow3 : 0 ≤ (m : ℝ) ^ (1 - η) := Real.rpow_nonneg hm_nonneg _
    have harg1 : 1 ≤ (m : ℝ) ^ α / Real.log 2 + 2 := by
      have : 0 ≤ (m : ℝ) ^ α / Real.log 2 := div_nonneg hpow2 hlog2_pos.le
      linarith
    have hlog_nonneg := Real.log_nonneg harg1
    have hnum_nonneg : 0 ≤ 14 * (1 + Real.log ((m : ℝ) ^ α / Real.log 2 + 2)) :=
      mul_nonneg (by norm_num) (by linarith)
    have hden_nonneg : 0 ≤ ((2 : ℝ) ^ B)⁻¹ * (m : ℝ) ^ (1 - η) * Real.log 2 :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) B)) hpow3) hlog2_pos.le
    exact mul_nonneg (mul_nonneg hpow1 (Real.exp_pos 3).le) (div_nonneg hnum_nonneg hden_nonneg)
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hK := hK5 m hm
    have hrew : (m : ℝ) ^ (β * Real.log 2) * Real.exp 3 *
        (14 * (K5 * (m : ℝ) ^ ε) / (((2 : ℝ) ^ B)⁻¹ * (m : ℝ) ^ (1 - η) * Real.log 2)) =
        (C5 * K5) * (m : ℝ) ^ (β * Real.log 2 + ε - (1 - η)) := by
      have hpow : (m : ℝ) ^ (β * Real.log 2) * (m : ℝ) ^ ε / (m : ℝ) ^ (1 - η) =
          (m : ℝ) ^ (β * Real.log 2 + ε - (1 - η)) := by
        rw [← Real.rpow_add hmpos, ← Real.rpow_sub hmpos]
      rw [← hpow]
      dsimp only [C5]
      ring
    calc (m : ℝ) ^ (β * Real.log 2) * Real.exp 3 *
          (14 * (1 + Real.log ((m : ℝ) ^ α / Real.log 2 + 2)) /
            (((2 : ℝ) ^ B)⁻¹ * (m : ℝ) ^ (1 - η) * Real.log 2))
        ≤ (m : ℝ) ^ (β * Real.log 2) * Real.exp 3 *
          (14 * (K5 * (m : ℝ) ^ ε) / (((2 : ℝ) ^ B)⁻¹ * (m : ℝ) ^ (1 - η) * Real.log 2)) := by
          gcongr
      _ = (C5 * K5) * (m : ℝ) ^ (β * Real.log 2 + ε - (1 - η)) := hrew

private lemma delta_tendsto_of_one_le {α : ℝ} (hα1 : 1 ≤ α) (hα_lt : α < 1 / Real.log 2) :
    Tendsto (Erdos697.δ · α) atTop (𝓝 0) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let β : ℝ := (α + 1 / Real.log 2) / 2
  have hα_lt_β : α < β := by dsimp only [β]; linarith
  have hβ_lt : β < 1 / Real.log 2 := by dsimp only [β]; linarith
  have hβ_log2_lt : β * Real.log 2 < 1 := (lt_div_iff₀ hlog2_pos).mp hβ_lt
  have hβ_pos : 0 < β := by linarith
  let η : ℝ := (1 - β * Real.log 2) / 2
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  let B : ℕ := ⌈(2 : ℝ) ^ (1 / η)⌉₊
  have hX_large : ∀ᶠ m : ℕ in atTop, 2 * m ^ 12 ≤ ⌊Real.exp ((m : ℝ) ^ α)⌋₊ := by
    have hlogm : Tendsto (fun m : ℕ => (2 : ℝ) * (m : ℝ) ^ 12 / Real.exp (m : ℝ)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 12 |>.const_mul 2
        |>.comp tendsto_natCast_atTop_atTop).congr fun m => by
          change 2 * ((m : ℝ) ^ 12 * Real.exp (-(m : ℝ))) = 2 * (m : ℝ) ^ 12 / Real.exp (m : ℝ)
          rw [Real.exp_neg, ← div_eq_mul_inv, mul_div_assoc']
    have hev := hlogm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hev, eventually_ge_atTop 2] with m hm_div hm2
    have hexp_pos : (0 : ℝ) < Real.exp (m : ℝ) := Real.exp_pos _
    have hm12_le_exp : 2 * (m : ℝ) ^ 12 + 1 ≤ Real.exp (m : ℝ) := by
      have hdiv_lt : (2 : ℝ) * (m : ℝ) ^ 12 / Real.exp (m : ℝ) < 1 / 2 := hm_div
      have hm12_lt : 4 * (m : ℝ) ^ 12 < Real.exp (m : ℝ) := by
        have := (div_lt_iff₀ hexp_pos).mp hdiv_lt
        linarith
      have hm1_ge : (1 : ℝ) ≤ (m : ℝ) ^ 12 := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
        exact one_le_pow₀ this
      linarith
    have hm_le_ma : (m : ℝ) ≤ (m : ℝ) ^ α := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      conv_lhs => rw [← Real.rpow_one (m : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hm1 hα1
    have hexp_le : Real.exp (m : ℝ) ≤ Real.exp ((m : ℝ) ^ α) := Real.exp_le_exp.mpr hm_le_ma
    have hfloor : ((2 * m ^ 12 : ℕ) : ℝ) + 1 ≤ Real.exp ((m : ℝ) ^ α) := by
      push_cast; linarith
    exact Nat.le_floor (by linarith)
  have hL_large : ∀ᶠ m : ℕ in atTop,
      Real.log (Real.log (⌊Real.exp ((m : ℝ) ^ α)⌋₊ : ℝ)) + 10 +
        (β - α) / 2 * Real.log m ≤ (⌊β * Real.log m⌋₊ : ℝ) := by
    have hlog_inf : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ m : ℕ in atTop, 22 / (β - α) ≤ Real.log (m : ℝ) :=
      hlog_inf.eventually_ge_atTop (22 / (β - α))
    filter_upwards [h1, hX_large, eventually_ge_atTop 20] with m hm_log hmX hm20
    have hX_ge3 : 3 ≤ ⌊Real.exp ((m : ℝ) ^ α)⌋₊ := by
      have : 2 * 20 ^ 12 ≤ 2 * m ^ 12 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hm20 12)
      omega
    have hX_pos : (0 : ℝ) < ⌊Real.exp ((m : ℝ) ^ α)⌋₊ := by exact_mod_cast (by omega : 0 < ⌊Real.exp ((m : ℝ) ^ α)⌋₊)
    have hX_le_Y : (⌊Real.exp ((m : ℝ) ^ α)⌋₊ : ℝ) ≤ Real.exp ((m : ℝ) ^ α) :=
      Nat.floor_le (Real.exp_pos _).le
    have hlogX_le : Real.log (⌊Real.exp ((m : ℝ) ^ α)⌋₊ : ℝ) ≤ (m : ℝ) ^ α := by
      calc Real.log (⌊Real.exp ((m : ℝ) ^ α)⌋₊ : ℝ)
          ≤ Real.log (Real.exp ((m : ℝ) ^ α)) := Real.log_le_log hX_pos hX_le_Y
        _ = (m : ℝ) ^ α := Real.log_exp _
    have hlogX_gt1 : 1 < Real.log (⌊Real.exp ((m : ℝ) ^ α)⌋₊ : ℝ) := by
      have h3_gt : Real.exp 1 < (⌊Real.exp ((m : ℝ) ^ α)⌋₊ : ℝ) := by
        have h3 : (3 : ℝ) ≤ ⌊Real.exp ((m : ℝ) ^ α)⌋₊ := by exact_mod_cast hX_ge3
        linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (⌊Real.exp ((m : ℝ) ^ α)⌋₊ : ℝ) := Real.log_lt_log (Real.exp_pos 1) h3_gt
    have hloglogX : Real.log (Real.log (⌊Real.exp ((m : ℝ) ^ α)⌋₊ : ℝ)) ≤ α * Real.log m := by
      have hmpos : (0 : ℝ) < m := by positivity
      calc Real.log (Real.log (⌊Real.exp ((m : ℝ) ^ α)⌋₊ : ℝ))
          ≤ Real.log ((m : ℝ) ^ α) := Real.log_le_log (by linarith) hlogX_le
        _ = α * Real.log m := Real.log_rpow hmpos α
    have hfloor_L : β * Real.log m - 1 ≤ (⌊β * Real.log m⌋₊ : ℝ) :=
      (Nat.sub_one_lt_floor _).le
    have hgap : 11 ≤ ((β - α) / 2) * Real.log m := by
      have h2 : 22 ≤ (β - α) * Real.log m := (div_le_iff₀' (by linarith)).mp hm_log
      linarith
    linarith
  have hmain_bound : ∀ᶠ m : ℕ in atTop,
      Erdos697.δ m α ≤
        (α * Real.log m + 10) / (((β - α) / 2) * Real.log m) ^ 2 +
        (1 : ℝ) / (m : ℝ) ^ 2 +
        (1 : ℝ) / (2 * (m : ℝ) ^ 10) +
        (1 + (β * Real.log m) * (Real.log 2 + 12 * Real.log m)) / m +
        (m : ℝ) ^ (β * Real.log 2) * Real.exp 3 *
          (14 * (1 + Real.log ((m : ℝ) ^ α / Real.log 2 + 2)) /
            (((2 : ℝ) ^ B)⁻¹ * (m : ℝ) ^ (1 - η) * Real.log 2)) := by
    filter_upwards [hX_large, hL_large, eventually_ge_atTop 20] with m hmX hmL hm20
    have hm_pos : 0 < m := by omega
    have hmR_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    let Y : ℝ := Real.exp ((m : ℝ) ^ α)
    let X : ℕ := ⌊Y⌋₊
    let E : ℕ := X
    let M : ℕ := ∏ p ∈ primesUpTo X, p ^ E
    let P₀ : ℕ := 2 * m ^ 10
    let L : ℕ := ⌊β * Real.log m⌋₊
    have hX_ge3 : 3 ≤ X := by
      have : 2 * 20 ^ 12 ≤ 2 * m ^ 12 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hm20 12)
      exact le_trans (by omega) hmX
    have hE_ge1 : 1 ≤ E := by omega
    have hM_pos : 0 < M := Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _
    let p_good (n : ℕ) : Prop :=
      ∃ d ∈ Finset.Icc 2 X, d ≡ 1 [MOD m] ∧ (d : ℝ) < Y ∧ d ∣ n
    have hp_iff : ∀ n, p_good n ↔ n ∈ goodSet m α := by
      intro n
      constructor
      · rintro ⟨d, hd, hmod, hdY, hdn⟩
        have hd2 := (Finset.mem_Icc.mp hd).1
        exact ⟨d, hmod, ⟨by exact_mod_cast (by omega : 1 < d), hdY⟩, hdn⟩
      · rintro ⟨d, hmod, ⟨hd1, hdY⟩, hdn⟩
        have hd_nat : 1 < d := by exact_mod_cast hd1
        have hdX : d ≤ X := Nat.le_floor hdY.le
        exact ⟨d, Finset.mem_Icc.mpr ⟨by omega, hdX⟩, hmod, hdY, hdn⟩
    have hp_per : ∀ n, p_good (n + M) ↔ p_good n := by
      intro n
      constructor <;> rintro ⟨d, hd, hmod, hdY, hdn⟩
      · have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
        have hdM : d ∣ M := nat_le_dvd_prod_prime_pow hd1 (Finset.mem_Icc.mp hd).2 le_rfl
        exact ⟨d, hd, hmod, hdY, (Nat.dvd_add_left hdM).mp hdn⟩
      · have hd1 : 1 ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
        have hdM : d ∣ M := nat_le_dvd_prod_prime_pow hd1 (Finset.mem_Icc.mp hd).2 le_rfl
        exact ⟨d, hd, hmod, hdY, Nat.dvd_add hdn hdM⟩
    have hdelta_eq : Erdos697.δ m α =
        (((Finset.range M).filter p_good).card : ℝ) / M :=
      delta_eq_period_avg m α p_good hp_iff M hM_pos hp_per
    let Cset := (Finset.Icc 1 X).filter (·.Coprime m)
    let Pset (c : ℕ) := (Finset.Ioc P₀ X).filter (fun p => p.Prime ∧ p ≡ invMod m c [MOD m])
    let D2c := (Finset.Icc 2 (min X ((2 * m ^ 12) ^ L))).filter (· ≡ 1 [MOD m])
    let E1 := (Finset.range M).filter (fun n => L < omegaLe X n)
    let E2a := (Finset.range M).filter (fun n => ∃ p ∈ primesUpTo P₀, p ^ k0 m p ∣ n)
    let E2b := (Finset.range M).filter (fun n => ∃ p ∈ (primesUpTo X).filter (P₀ < ·), p ^ 2 ∣ n)
    let E2c := (Finset.range M).filter (fun n => ∃ d ∈ D2c, d ∣ n)
    let E3 := (Finset.range M).filter (fun n => omegaLe X n ≤ L ∧ ∃ cp ∈ Cset.sigma Pset, cp.1 * cp.2 ∣ n)
    have hcover : (Finset.range M).filter p_good ⊆ E1 ∪ E2a ∪ E2b ∪ E2c ∪ E3 := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hnM := hn'.1
      rcases hn'.2 with ⟨d, hd, hmod, _, hdn⟩
      have hd_Icc := Finset.mem_Icc.mp hd
      have hd2 : 2 ≤ d := hd_Icc.1
      have hdX : d ≤ X := hd_Icc.2
      by_cases hL : L < omegaLe X n
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnM, hL⟩))))
      have hL_le : omegaLe X n ≤ L := not_lt.mp hL
      have hne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      let pmax := d.primeFactors.max' hne
      have hpmax_mem : pmax ∈ d.primeFactors := Finset.max'_mem d.primeFactors hne
      have hpmax_pr : pmax.Prime := Nat.prime_of_mem_primeFactors hpmax_mem
      have hpmax_dvd : pmax ∣ d := Nat.dvd_of_mem_primeFactors hpmax_mem
      by_cases hp_le : pmax ≤ P₀
      · by_cases hex : ∃ q ∈ d.primeFactors, 2 * m ^ 12 ≤ q ^ d.factorization q
        · obtain ⟨q, hq, hqpow⟩ := hex
          have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
          have hq_le_P₀ : q ≤ P₀ := (Finset.le_max' d.primeFactors q hq).trans hp_le
          have hq_mem : q ∈ primesUpTo P₀ :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq_pr⟩
          have hk_le : k0 m q ≤ d.factorization q := k0_le_of_le hq_pr.two_le hqpow
          have hdvd_k0 : q ^ k0 m q ∣ n :=
            (Nat.pow_dvd_pow q hk_le).trans ((Nat.ordProj_dvd d q).trans hdn)
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnM, q, hq_mem, hdvd_k0⟩))))
        · push Not at hex
          have hd_eq : d = ∏ q ∈ d.primeFactors, q ^ d.factorization q :=
            Nat.prod_primeFactors_pow_factorization (by omega)
          have hpf_sub : d.primeFactors ⊆ (primesUpTo X).filter (· ∣ n) := by
            intro q hq
            have hq_pr := Nat.prime_of_mem_primeFactors hq
            have hqd : q ≤ d := Nat.le_of_mem_primeFactors hq
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), hq_pr⟩, (Nat.dvd_of_mem_primeFactors hq).trans hdn⟩
          have hcard_le : d.primeFactors.card ≤ L :=
            (Finset.card_le_card hpf_sub).trans hL_le
          have hd_le_pow : d ≤ (2 * m ^ 12) ^ L := by
            calc d = ∏ q ∈ d.primeFactors, q ^ d.factorization q := hd_eq
              _ ≤ ∏ _q ∈ d.primeFactors, (2 * m ^ 12) :=
                  Finset.prod_le_prod' fun q hq => (hex q hq).le
              _ = (2 * m ^ 12) ^ d.primeFactors.card := Finset.prod_const _
              _ ≤ (2 * m ^ 12) ^ L := Nat.pow_le_pow_right (by positivity) hcard_le
          have hdD : d ∈ D2c := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hd2, le_min hdX hd_le_pow⟩, hmod⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hnM, d, hdD, hdn⟩))
      · have hP₀_lt : P₀ < pmax := lt_of_not_ge hp_le
        have hpmax_X : pmax ≤ X := (Nat.le_of_dvd (by omega) hpmax_dvd).trans hdX
        have hpmax_memX : pmax ∈ (primesUpTo X).filter (P₀ < ·) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hpmax_pr⟩, hP₀_lt⟩
        by_cases hsq : pmax ^ 2 ∣ d
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hnM, pmax, hpmax_memX, hsq.trans hdn⟩)))
        · let c := d / pmax
          have hcp_eq : c * pmax = d := Nat.div_mul_cancel hpmax_dvd
          have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun h0 => by
            rw [h0, zero_mul] at hcp_eq; omega
          have hcX : c ≤ X := (Nat.div_le_self d pmax).trans hdX
          have hdm : d.Coprime m := by
            rw [coprime_mod_left_iff]
            rw [Nat.ModEq] at hmod
            rw [hmod, ← coprime_mod_left_iff]
            exact Nat.coprime_one_left m
          have hcm : c.Coprime m := hdm.coprime_dvd_left ⟨pmax, hcp_eq.symm⟩
          have hc_mem : c ∈ Cset := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, hcX⟩, hcm⟩
          have hcp_mod : c * pmax ≡ 1 [MOD m] := hcp_eq.symm ▸ hmod
          have hinv := invMod_spec hm_pos hcm hcp_mod
          have hp_mem : pmax ∈ Pset c := Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨hP₀_lt, hpmax_X⟩, hpmax_pr, hinv.2⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnM, hL_le,
            ⟨c, pmax⟩, Finset.mem_sigma.mpr ⟨hc_mem, hp_mem⟩, hcp_eq.symm ▸ hdn⟩)
    -- Bound each of the 5 pieces
    have hE1_bd : (E1.card : ℝ) / M ≤
        (α * Real.log m + 10) / (((β - α) / 2) * Real.log m) ^ 2 := by
      have hmu_le : muPrimes X ≤ α * Real.log m + 10 := by
        have h1 := sum_inv_primes_le X hX_ge3
        have hX_pos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
        have hlogX_le : Real.log X ≤ (m : ℝ) ^ α := by
          calc Real.log (X : ℝ)
              ≤ Real.log Y := Real.log_le_log hX_pos (Nat.floor_le (Real.exp_pos _).le)
            _ = (m : ℝ) ^ α := Real.log_exp _
        have hloglogX : Real.log (Real.log X) ≤ α * Real.log m := by
          have hlog3 : 1 < Real.log (X : ℝ) := by
            have h3 : Real.exp 1 < (X : ℝ) := by
              have : (3 : ℝ) ≤ X := by exact_mod_cast hX_ge3
              linarith [Real.exp_one_lt_d9]
            calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
              _ < Real.log (X : ℝ) := Real.log_lt_log (Real.exp_pos 1) h3
          calc Real.log (Real.log (X : ℝ))
              ≤ Real.log ((m : ℝ) ^ α) := Real.log_le_log (by linarith) hlogX_le
            _ = α * Real.log m := Real.log_rpow hmR_pos α
        change muPrimes X ≤ Real.log (Real.log X) + 10 at h1
        linarith
      have hgap_le : ((β - α) / 2) * Real.log m ≤ (L : ℝ) - muPrimes X := by
        have h1 := sum_inv_primes_le X hX_ge3
        change muPrimes X ≤ Real.log (Real.log (X : ℝ)) + 10 at h1
        linarith
      have hgap_pos : 0 < ((β - α) / 2) * Real.log m := by
        have : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
        positivity
      have hL_gt_mu : muPrimes X < L := by linarith
      have hcheb := chebyshev_omega X E L hE_ge1 hL_gt_mu
      have hden_le : (((β - α) / 2) * Real.log m) ^ 2 ≤ ((L : ℝ) - muPrimes X) ^ 2 :=
        pow_le_pow_left₀ hgap_pos.le hgap_le 2
      have hnum_nonneg : 0 ≤ muPrimes X := Finset.sum_nonneg fun _ _ => by positivity
      calc (E1.card : ℝ) / M
          ≤ muPrimes X / ((L : ℝ) - muPrimes X) ^ 2 := hcheb
        _ ≤ muPrimes X / (((β - α) / 2) * Real.log m) ^ 2 :=
            div_le_div_of_nonneg_left hnum_nonneg (sq_pos_of_pos hgap_pos) hden_le
        _ ≤ (α * Real.log m + 10) / (((β - α) / 2) * Real.log m) ^ 2 :=
            div_le_div_of_nonneg_right hmu_le (sq_nonneg _)
    have hE2a_bd : (E2a.card : ℝ) / M ≤ (1 : ℝ) / (m : ℝ) ^ 2 := by
      let D2a := (primesUpTo P₀).image (fun p => p ^ k0 m p)
      have hsub : E2a ⊆ (Finset.range M).filter (fun n => ∃ d ∈ D2a, d ∣ n) := by
        intro n hn
        obtain ⟨hnM, p, hp, hpdvd⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨hnM, p ^ k0 m p, Finset.mem_image.mpr ⟨p, hp, rfl⟩, hpdvd⟩
      have hdvd : ∀ d ∈ D2a, 0 < d ∧ d ∣ M := by
        intro d hd
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
        have hp_pr := (Finset.mem_filter.mp hp).2
        have hp_le_P₀ : p ≤ P₀ := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1; omega
        have hP₀_le_X : P₀ ≤ X :=
          le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hm_pos (by omega : 10 ≤ 12))) hmX
        have hp_memX : p ∈ primesUpTo X :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_pr⟩
        have hk_le_E : k0 m p ≤ E := (k0_le_bound m p).trans hmX
        exact ⟨pow_pos hp_pr.pos _,
          (Nat.pow_dvd_pow p hk_le_E).trans (Finset.dvd_prod_of_mem (fun x => x ^ E) hp_memX)⟩
      have hdens := density_union_dvd_le M hM_pos D2a hdvd
      have hcard_le : (E2a.card : ℝ) / M ≤ ∑ d ∈ D2a, (1 : ℝ) / d :=
        (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)).trans hdens
      have hsum_P₀ : ∑ d ∈ D2a, (1 : ℝ) / d ≤ ∑ p ∈ primesUpTo P₀, (1 : ℝ) / (p ^ k0 m p : ℕ) :=
        sum_image_le_of_nonneg _ _ (fun x : ℕ => (1 : ℝ) / x) fun _ => by positivity
      have hP₀_card : (primesUpTo P₀).card ≤ P₀ := by
        have hsub : primesUpTo P₀ ⊆ Finset.Icc 1 P₀ := by
          intro p hp
          have hp_pr := (Finset.mem_filter.mp hp).2
          have hp_lt := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
          exact Finset.mem_Icc.mpr ⟨hp_pr.pos, by omega⟩
        exact (Finset.card_le_card hsub).trans (by simp)
      calc (E2a.card : ℝ) / M
          ≤ ∑ p ∈ primesUpTo P₀, (1 : ℝ) / (p ^ k0 m p : ℕ) := hcard_le.trans hsum_P₀
        _ ≤ ∑ _p ∈ primesUpTo P₀, (1 : ℝ) / (2 * (m : ℝ) ^ 12) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_pr := (Finset.mem_filter.mp hp).2
            have hge := pow_k0_ge hp_pr.two_le (m := m)
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hge)
        _ = ((primesUpTo P₀).card : ℝ) / (2 * (m : ℝ) ^ 12) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (P₀ : ℝ) / (2 * (m : ℝ) ^ 12) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hP₀_card) (by positivity)
        _ = (1 : ℝ) / (m : ℝ) ^ 2 := by
            dsimp [P₀]; push_cast
            have hm0 : (m : ℝ) ≠ 0 := by positivity
            field_simp [hm0]
    have hE2b_bd : (E2b.card : ℝ) / M ≤ (1 : ℝ) / P₀ := by
      let S2b := (primesUpTo X).filter (P₀ < ·)
      let D2b := S2b.image (· ^ 2)
      have hsub : E2b ⊆ (Finset.range M).filter (fun n => ∃ d ∈ D2b, d ∣ n) := by
        intro n hn
        obtain ⟨hnM, p, hp, hpdvd⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_filter.mpr ⟨hnM, p ^ 2, Finset.mem_image.mpr ⟨p, hp, rfl⟩, hpdvd⟩
      have hdvd : ∀ d ∈ D2b, 0 < d ∧ d ∣ M := by
        intro d hd
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
        have hp_memX := (Finset.mem_filter.mp hp).1
        have hp_pr := (Finset.mem_filter.mp hp_memX).2
        exact ⟨pow_pos hp_pr.pos 2,
          (Nat.pow_dvd_pow p (by omega : 2 ≤ E)).trans
            (Finset.dvd_prod_of_mem (fun x => x ^ E) hp_memX)⟩
      have hdens := density_union_dvd_le M hM_pos D2b hdvd
      have hcard_le : (E2b.card : ℝ) / M ≤ ∑ d ∈ D2b, (1 : ℝ) / d :=
        (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)).trans hdens
      have hsum_S : ∑ d ∈ D2b, (1 : ℝ) / d ≤ ∑ p ∈ S2b, (1 : ℝ) / (p : ℝ) ^ 2 := by
        calc ∑ d ∈ D2b, (1 : ℝ) / d
            ≤ ∑ p ∈ S2b, (1 : ℝ) / (p ^ 2 : ℕ) :=
              sum_image_le_of_nonneg _ _ (fun x : ℕ => (1 : ℝ) / x) fun _ => by positivity
          _ = ∑ p ∈ S2b, (1 : ℝ) / (p : ℝ) ^ 2 := by push_cast; rfl
      have hS_sub : S2b ⊆ Finset.Icc (P₀ + 1) (max X (P₀ + 1)) := by
        intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hp_lt := Finset.mem_range.mp (Finset.mem_filter.mp hp'.1).1
        exact Finset.mem_Icc.mpr ⟨by omega, le_trans (by omega) (le_max_left X (P₀ + 1))⟩
      have hP₀_pos : 0 < P₀ := by dsimp [P₀]; positivity
      have htel : ∀ K : ℕ, P₀ + 1 ≤ K →
          ∑ p ∈ Finset.Icc (P₀ + 1) K, (1 / ((p : ℝ) - 1) - 1 / p) = 1 / (P₀ : ℝ) - 1 / K := by
        intro K hK
        induction K, hK using Nat.le_induction with
        | base =>
          simp only [Finset.Icc_self, Finset.sum_singleton]
          push_cast; ring
        | succ n hn ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          push_cast; ring
      calc (E2b.card : ℝ) / M
          ≤ ∑ p ∈ S2b, (1 : ℝ) / (p : ℝ) ^ 2 := hcard_le.trans hsum_S
        _ ≤ ∑ p ∈ Finset.Icc (P₀ + 1) (max X (P₀ + 1)), (1 : ℝ) / (p : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => by positivity
        _ ≤ ∑ p ∈ Finset.Icc (P₀ + 1) (max X (P₀ + 1)), (1 / ((p : ℝ) - 1) - 1 / p) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp1 := (Finset.mem_Icc.mp hp).1
            have hp2 : (2 : ℝ) ≤ p := by
              have : 2 ≤ P₀ + 1 := by omega
              exact_mod_cast this.trans hp1
            have hp0 : (0 : ℝ) < p := by linarith
            have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            have hrew : 1 / ((p : ℝ) - 1) - 1 / p = 1 / (((p : ℝ) - 1) * p) := by
              field_simp [hpm1.ne', hp0.ne']; ring
            rw [hrew, one_div_le_one_div (by positivity) (by positivity)]
            nlinarith
        _ = 1 / (P₀ : ℝ) - 1 / (max X (P₀ + 1) : ℕ) :=
            htel (max X (P₀ + 1)) (le_max_right X (P₀ + 1))
        _ ≤ 1 / (P₀ : ℝ) := by
            have : 0 ≤ 1 / ((max X (P₀ + 1) : ℕ) : ℝ) := by positivity
            linarith
    have hE2c_bd : (E2c.card : ℝ) / M ≤
        (1 + (β * Real.log m) * (Real.log 2 + 12 * Real.log m)) / m := by
      let Z := min X ((2 * m ^ 12) ^ L)
      have hdvd : ∀ d ∈ D2c, 0 < d ∧ d ∣ M := by
        intro d hd
        have hd_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
        have hd1 : 1 ≤ d := by omega
        have hdX : d ≤ X := hd_Icc.2.trans (min_le_left _ _)
        exact ⟨hd1, nat_le_dvd_prod_prime_pow hd1 hdX le_rfl⟩
      have hdens := density_union_dvd_le M hM_pos D2c hdvd
      have hZ_sub : D2c ⊆ (Finset.Icc 1 Z).image (fun k => k * m + 1) := by
        intro d hd
        have hd' := Finset.mem_filter.mp hd
        have hd_Icc := Finset.mem_Icc.mp hd'.1
        have hd_mod : d % m = 1 := by
          have := hd'.2
          rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < m)] at this
          exact this
        have hdivd : d / m * m + 1 = d := by
          have := Nat.div_add_mod d m
          rw [mul_comm, hd_mod] at this
          exact this
        have hmd : m ≤ d := by
          by_contra h
          have hlt : d < m := not_le.mp h
          have hmod_lt := Nat.mod_eq_of_lt hlt
          omega
        have hk1 : 1 ≤ d / m := Nat.div_pos hmd hm_pos
        exact Finset.mem_image.mpr ⟨d / m, Finset.mem_Icc.mpr ⟨hk1, (Nat.div_le_self d m).trans hd_Icc.2⟩, hdivd⟩
      have hsumD : ∑ d ∈ D2c, (1 : ℝ) / d ≤ ∑ k ∈ Finset.Icc 1 Z, (1 : ℝ) / (k * m + 1) := by
        calc ∑ d ∈ D2c, (1 : ℝ) / d
            ≤ ∑ d ∈ (Finset.Icc 1 Z).image (fun k => k * m + 1), (1 : ℝ) / d :=
              Finset.sum_le_sum_of_subset_of_nonneg hZ_sub fun _ _ _ => by positivity
          _ = ∑ k ∈ Finset.Icc 1 Z, (1 : ℝ) / ((k * m + 1 : ℕ) : ℝ) := by
              rw [Finset.sum_image]
              intro a _ b _ hab
              exact Nat.mul_right_cancel hm_pos (Nat.succ.inj hab)
          _ = ∑ k ∈ Finset.Icc 1 Z, (1 : ℝ) / (k * m + 1) := by push_cast; rfl
      have hsumZ : ∑ k ∈ Finset.Icc 1 Z, (1 : ℝ) / (k * m + 1) ≤ (1 + Real.log Z) / m := by
        have h1 : ∀ k ∈ Finset.Icc 1 Z, (1 : ℝ) / (k * m + 1) ≤ (1 / m) * ((1 : ℝ) / k) := by
          intro k hk
          have hkpos : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          rw [one_div_mul_one_div, one_div_le_one_div (by positivity) (by positivity)]
          nlinarith
        calc ∑ k ∈ Finset.Icc 1 Z, (1 : ℝ) / (k * m + 1)
            ≤ ∑ k ∈ Finset.Icc 1 Z, (1 / (m : ℝ)) * ((1 : ℝ) / k) := Finset.sum_le_sum h1
          _ = (1 / (m : ℝ)) * ∑ k ∈ Finset.Icc 1 Z, (1 : ℝ) / k := by rw [← Finset.mul_sum]
          _ ≤ (1 / (m : ℝ)) * (1 + Real.log Z) := by
              gcongr; exact sum_inv_nat_le Z
          _ = (1 + Real.log Z) / m := by ring
      have hlogZ : Real.log Z ≤ (β * Real.log m) * (Real.log 2 + 12 * Real.log m) := by
        by_cases hZ0 : Z = 0
        · rw [hZ0, Nat.cast_zero, Real.log_zero]
          have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
          positivity
        have hZpos : (0 : ℝ) < Z := by exact_mod_cast Nat.pos_of_ne_zero hZ0
        have hZ_le_pow : (Z : ℝ) ≤ ((2 * m ^ 12 : ℕ) : ℝ) ^ L := by
          exact_mod_cast min_le_right X ((2 * m ^ 12) ^ L)
        have hbase_pos : (0 : ℝ) < (2 * m ^ 12 : ℕ) := by positivity
        have hlog_base : Real.log ((2 * m ^ 12 : ℕ) : ℝ) = Real.log 2 + 12 * Real.log m := by
          push_cast
          rw [Real.log_mul (by norm_num) (pow_ne_zero 12 hmR_pos.ne'), Real.log_pow]
          ring
        have hL_le : (L : ℝ) ≤ β * Real.log m := Nat.floor_le (by
          have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
          positivity)
        have hlog_base_nonneg : 0 ≤ Real.log 2 + 12 * Real.log m := by
          have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1
          positivity
        calc Real.log (Z : ℝ)
            ≤ Real.log (((2 * m ^ 12 : ℕ) : ℝ) ^ L) := Real.log_le_log hZpos (by exact_mod_cast hZ_le_pow)
          _ = (L : ℝ) * Real.log ((2 * m ^ 12 : ℕ) : ℝ) := Real.log_pow _ L
          _ = (L : ℝ) * (Real.log 2 + 12 * Real.log m) := by rw [hlog_base]
          _ ≤ (β * Real.log m) * (Real.log 2 + 12 * Real.log m) :=
              mul_le_mul_of_nonneg_right hL_le hlog_base_nonneg
      calc (E2c.card : ℝ) / M
          ≤ ∑ d ∈ D2c, (1 : ℝ) / d := hdens
        _ ≤ ∑ k ∈ Finset.Icc 1 Z, (1 : ℝ) / (k * m + 1) := hsumD
        _ ≤ (1 + Real.log Z) / m := hsumZ
        _ ≤ (1 + (β * Real.log m) * (Real.log 2 + 12 * Real.log m)) / m :=
            div_le_div_of_nonneg_right (by linarith) hmR_pos.le
    have hE3_bd : (E3.card : ℝ) / M ≤
        (m : ℝ) ^ (β * Real.log 2) * Real.exp 3 *
          (14 * (1 + Real.log ((m : ℝ) ^ α / Real.log 2 + 2)) /
            (((2 : ℝ) ^ B)⁻¹ * (m : ℝ) ^ (1 - η) * Real.log 2)) := by
      have hX_posR : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
      have hlogX_le : Real.log (X : ℝ) ≤ (m : ℝ) ^ α := by
        calc Real.log (X : ℝ)
            ≤ Real.log Y := Real.log_le_log hX_posR (Nat.floor_le (Real.exp_pos _).le)
          _ = (m : ℝ) ^ α := Real.log_exp _
      have hL_le : (L : ℝ) ≤ β * Real.log m := Nat.floor_le (by
        have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm1; positivity)
      exact e3_bound_helper m X E P₀ L B α β η hm20 le_rfl hX_ge3 rfl hL_le hlogX_le hη_pos rfl
    have hcard_union : (((Finset.range M).filter p_good).card : ℝ) ≤
        E1.card + E2a.card + E2b.card + E2c.card + E3.card := by
      have hc : ((Finset.range M).filter p_good).card ≤
          E1.card + E2a.card + E2b.card + E2c.card + E3.card := by
        calc ((Finset.range M).filter p_good).card
            ≤ (E1 ∪ E2a ∪ E2b ∪ E2c ∪ E3).card := Finset.card_le_card hcover
          _ ≤ (E1 ∪ E2a ∪ E2b ∪ E2c).card + E3.card := Finset.card_union_le _ _
          _ ≤ (E1 ∪ E2a ∪ E2b).card + E2c.card + E3.card := by
              have := Finset.card_union_le (E1 ∪ E2a ∪ E2b) E2c; omega
          _ ≤ (E1 ∪ E2a).card + E2b.card + E2c.card + E3.card := by
              have := Finset.card_union_le (E1 ∪ E2a) E2b; omega
          _ ≤ E1.card + E2a.card + E2b.card + E2c.card + E3.card := by
              have := Finset.card_union_le E1 E2a; omega
      exact_mod_cast hc
    have hP₀_eqR : (P₀ : ℝ) = 2 * (m : ℝ) ^ 10 := by dsimp [P₀]; push_cast; rfl
    rw [hP₀_eqR] at hE2b_bd
    have hM_posR : (0 : ℝ) < M := by exact_mod_cast hM_pos
    have hsum_bd : (E1.card : ℝ) / M + (E2a.card : ℝ) / M + (E2b.card : ℝ) / M +
        (E2c.card : ℝ) / M + (E3.card : ℝ) / M ≤
        (α * Real.log m + 10) / (((β - α) / 2) * Real.log m) ^ 2 +
        (1 : ℝ) / (m : ℝ) ^ 2 +
        (1 : ℝ) / (2 * (m : ℝ) ^ 10) +
        (1 + (β * Real.log m) * (Real.log 2 + 12 * Real.log m)) / m +
        (m : ℝ) ^ (β * Real.log 2) * Real.exp 3 *
          (14 * (1 + Real.log ((m : ℝ) ^ α / Real.log 2 + 2)) /
            (((2 : ℝ) ^ B)⁻¹ * (m : ℝ) ^ (1 - η) * Real.log 2)) :=
      add_le_add (add_le_add (add_le_add (add_le_add hE1_bd hE2a_bd) hE2b_bd) hE2c_bd) hE3_bd
    calc Erdos697.δ m α
        = (((Finset.range M).filter p_good).card : ℝ) / M := hdelta_eq
      _ ≤ ((E1.card : ℝ) + E2a.card + E2b.card + E2c.card + E3.card) / M :=
          div_le_div_of_nonneg_right hcard_union hM_posR.le
      _ = (E1.card : ℝ) / M + (E2a.card : ℝ) / M + (E2b.card : ℝ) / M +
            (E2c.card : ℝ) / M + (E3.card : ℝ) / M := by ring
      _ ≤ _ := hsum_bd
  have ht1 := tendsto_term1 α β hα_lt_β
  have ht2 : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      tendsto_natCast_atTop_atTop)).congr fun m => by simp [one_div]
  have ht3 : Tendsto (fun m : ℕ => (1 : ℝ) / (2 * (m : ℝ) ^ 10)) atTop (𝓝 0) := by
    have h10 : Tendsto (fun m : ℕ => ((m : ℝ) ^ 10)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 10 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa using (h10.const_mul (1 / 2 : ℝ)).congr fun m => by ring
  have ht4 := tendsto_term4 β hβ_pos
  have ht5 := tendsto_term5 α β η B (by linarith) hη_pos (by dsimp [η]; ring)
  have hsum_tendsto : Tendsto (fun m : ℕ =>
      (α * Real.log m + 10) / (((β - α) / 2) * Real.log m) ^ 2 +
      (1 : ℝ) / (m : ℝ) ^ 2 +
      (1 : ℝ) / (2 * (m : ℝ) ^ 10) +
      (1 + (β * Real.log m) * (Real.log 2 + 12 * Real.log m)) / m +
      (m : ℝ) ^ (β * Real.log 2) * Real.exp 3 *
        (14 * (1 + Real.log ((m : ℝ) ^ α / Real.log 2 + 2)) /
          (((2 : ℝ) ^ B)⁻¹ * (m : ℝ) ^ (1 - η) * Real.log 2))) atTop (𝓝 0) := by
    simpa using (((ht1.add ht2).add ht3).add ht4).add ht5
  exact squeeze_zero' (Eventually.of_forall fun m => delta_nonneg m α) hmain_bound hsum_tendsto

end MainTheorem

end OMA.Erdos697PartsI

theorem OMA.solution : type_of% @Erdos697.erdos_697.parts.i := by
  intro α hα
  rcases le_or_gt α 0 with hle | hgt
  · exact OMA.Erdos697PartsI.delta_zero_of_alpha_le_zero hle
  · rcases lt_or_ge α 1 with hlt | hge
    · exact OMA.Erdos697PartsI.delta_tendsto_of_alpha_lt_one hgt hlt
    · exact OMA.Erdos697PartsI.delta_tendsto_of_one_le hge hα
