import OMAStatements.S_mo_231517
import Mathlib

-- Problem: A weighted ergodic average
-- Upstream: formal-conjectures statements/mo-231517.lean:0
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

namespace OMA_mo_231517_Proof

open OMA.S_mo_231517 MeasureTheory Filter
open scoped ENNReal

private def d : ℕ → ℕ
  | 0 => 1
  | m + 1 => 100 * d m + 10

private lemma d_pos (m : ℕ) : 1 ≤ d m := by
  induction m with
  | zero => decide
  | succ m ih => simp only [d]; omega

private lemma d_ge (m : ℕ) : m + 1 ≤ d m := by
  induction m with
  | zero => decide
  | succ m ih => simp only [d]; omega

private lemma d_mono : Monotone d := by
  apply monotone_nat_of_le_succ
  intro m
  have := d_pos m
  simp only [d]
  omega

private lemma d_add_ge (m j : ℕ) : d m + j ≤ d (j + m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have heq : (j + 1) + m = (j + m) + 1 := by omega
    rw [heq]
    have := d_pos (j + m)
    simp only [d]
    omega

private lemma d_gap_ge (m : ℕ) : 99 * (m + 1) ≤ d (m + 1) - d m := by
  have := d_ge m
  simp only [d]
  omega

private lemma sum_two_pow (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private noncomputable def term (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ d m

private lemma summable_term : Summable term := by
  refine Summable.of_nonneg_of_le (fun m => by unfold term; positivity) ?_
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  intro m
  unfold term
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by have := d_ge m; omega)

private noncomputable def alpha : ℝ := ∑' m : ℕ, term m

private noncomputable def prefixSum (m : ℕ) : ℝ := ∑ j ∈ Finset.range (m + 1), term j

private noncomputable def tail (m : ℕ) : ℝ := ∑' j : ℕ, term (j + (m + 1))

private lemma alpha_eq_prefix_add_tail (m : ℕ) : alpha = prefixSum m + tail m :=
  (summable_term.sum_add_tsum_nat_add (m + 1)).symm

private lemma summable_tail (m : ℕ) : Summable (fun j : ℕ => term (j + (m + 1))) :=
  summable_term.comp_injective (fun _ _ h => by omega)

private lemma tail_pos (m : ℕ) : 0 < tail m := by
  have hle : term (0 + (m + 1)) ≤ tail m :=
    (summable_tail m).le_tsum 0 (fun _ _ => by unfold term; positivity)
  have hpos : 0 < term (0 + (m + 1)) := by unfold term; positivity
  linarith

private lemma tail_le (m : ℕ) : tail m ≤ 2 / (2 : ℝ) ^ d (m + 1) := by
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ d (m + 1) * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : tail m ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ d (m + 1) * (1 / 2 : ℝ) ^ j := by
    refine (summable_tail m).tsum_le_tsum ?_ hgeom
    intro j
    unfold term
    rw [← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (d_add_ge (m + 1) j)
  have hval : (∑' j : ℕ, (1 / 2 : ℝ) ^ d (m + 1) * (1 / 2 : ℝ) ^ j) =
      2 / (2 : ℝ) ^ d (m + 1) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    rw [one_div, inv_pow, div_eq_mul_inv]
    norm_num
    ring
  linarith

private lemma prefixSum_mul_pow_eq_nat (m : ℕ) :
    ∃ K : ℕ, (2 : ℝ) ^ d m * prefixSum m = (K : ℝ) := by
  refine ⟨∑ j ∈ Finset.range (m + 1), 2 ^ (d m - d j), ?_⟩
  simp only [prefixSum, term, Finset.mul_sum, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hd : d j ≤ d m := d_mono hjm
  rw [one_div, inv_pow, ← pow_sub₀ (2 : ℝ) (by norm_num) hd]

private lemma irrational_alpha : Irrational alpha := by
  rintro ⟨q, hq⟩
  let m : ℕ := q.den
  have hqden_pos : 0 < q.den := q.pos
  have hqden_rpos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr hqden_pos
  obtain ⟨K, hK⟩ := prefixSum_mul_pow_eq_nat m
  let M : ℤ := q.num * (2 ^ d m : ℕ) - (q.den : ℤ) * (K : ℤ)
  have hM_eq : (M : ℝ) = (q.den : ℝ) * (2 : ℝ) ^ d m * tail m := by
    have hq_mul : (q.den : ℝ) * alpha = (q.num : ℝ) := by
      rw [← hq, Rat.cast_def]
      field_simp [ne_of_gt hqden_rpos]
    have hsplit := alpha_eq_prefix_add_tail m
    simp only [M, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    push_cast
    calc (q.num : ℝ) * (2 : ℝ) ^ d m - (q.den : ℝ) * (K : ℝ)
        = ((q.den : ℝ) * alpha) * (2 : ℝ) ^ d m - (q.den : ℝ) * ((2 : ℝ) ^ d m * prefixSum m) := by
          rw [hq_mul, hK]
      _ = (q.den : ℝ) * (2 : ℝ) ^ d m * (alpha - prefixSum m) := by ring
      _ = (q.den : ℝ) * (2 : ℝ) ^ d m * tail m := by rw [hsplit]; ring
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    rw [hM_eq]
    exact mul_pos (mul_pos hqden_rpos (by positivity)) (tail_pos m)
  have hgap_nat : 2 * q.den < 2 ^ (d (m + 1) - d m) := by
    have h1 := d_gap_ge m
    have h2 : d (m + 1) - d m < 2 ^ (d (m + 1) - d m) := Nat.lt_two_pow_self
    omega
  have hM_lt_one : (M : ℝ) < 1 := by
    rw [hM_eq]
    have htle := tail_le m
    have hmul : (q.den : ℝ) * (2 : ℝ) ^ d m * tail m ≤
        (q.den : ℝ) * (2 : ℝ) ^ d m * (2 / (2 : ℝ) ^ d (m + 1)) :=
      mul_le_mul_of_nonneg_left htle (by positivity)
    have hdm_le : d m ≤ d (m + 1) := d_mono (Nat.le_succ m)
    have hpow_eq : (2 : ℝ) ^ d (m + 1) = (2 : ℝ) ^ d m * (2 : ℝ) ^ (d (m + 1) - d m) := by
      rw [← pow_add, Nat.add_sub_cancel' hdm_le]
    have hrhs : (q.den : ℝ) * (2 : ℝ) ^ d m * (2 / (2 : ℝ) ^ d (m + 1)) =
        (2 * (q.den : ℝ)) / (2 : ℝ) ^ (d (m + 1) - d m) := by
      rw [hpow_eq]
      have hne1 : (2 : ℝ) ^ d m ≠ 0 := by positivity
      have hne2 : (2 : ℝ) ^ (d (m + 1) - d m) ≠ 0 := by positivity
      field_simp [hne1, hne2]
    have hlt_r : (2 * (q.den : ℝ)) < (2 : ℝ) ^ (d (m + 1) - d m) := by
      exact_mod_cast hgap_nat
    have hdiv_lt : (2 * (q.den : ℝ)) / (2 : ℝ) ^ (d (m + 1) - d m) < 1 :=
      (div_lt_one (by positivity)).mpr hlt_r
    linarith
  have hM_int_pos : (0 : ℤ) < M := by exact_mod_cast hM_pos
  have hM_int_lt : M < 1 := by exact_mod_cast hM_lt_one
  omega

private noncomputable def fCos (t : ℝ) : ℝ := Real.cos (2 * Real.pi * t)
private noncomputable def fSin (t : ℝ) : ℝ := Real.sin (2 * Real.pi * t)

private lemma fCos_onePeriodic : OnePeriodic fCos := by
  intro x
  simp only [fCos]
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]

private lemma fSin_onePeriodic : OnePeriodic fSin := by
  intro x
  simp only [fSin]
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.sin_add_two_pi]

private lemma fCos_integrable : IntegrableOn fCos (Set.Ico (0 : ℝ) 1) :=
  (by unfold fCos; fun_prop : Continuous fCos).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

private lemma fSin_integrable : IntegrableOn fSin (Set.Ico (0 : ℝ) 1) :=
  (by unfold fSin; fun_prop : Continuous fSin).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self

private lemma fCos_integral : ∫ y in Set.Ico (0 : ℝ) 1, fCos y ∂volume = 0 := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => Real.sin (2 * Real.pi * t) / (2 * Real.pi)) (fCos y) y := by
    intro y _
    have h1 : HasDerivAt (fun t => 2 * Real.pi * t) (2 * Real.pi) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * Real.pi)
    have h2 : HasDerivAt (fun t => Real.sin (2 * Real.pi * t))
        (Real.cos (2 * Real.pi * y) * (2 * Real.pi)) y :=
      (Real.hasDerivAt_sin (2 * Real.pi * y)).comp y h1
    have h3 := h2.div_const (2 * Real.pi)
    simpa [fCos, mul_div_cancel_right₀ _ hpi] using h3
  have hint : IntervalIntegrable fCos volume 0 1 :=
    (by unfold fCos; fun_prop : Continuous fCos).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.sin_two_pi]

private lemma fSin_integral : ∫ y in Set.Ico (0 : ℝ) 1, fSin y ∂volume = 0 := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => -Real.cos (2 * Real.pi * t) / (2 * Real.pi)) (fSin y) y := by
    intro y _
    have h1 : HasDerivAt (fun t => 2 * Real.pi * t) (2 * Real.pi) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * Real.pi)
    have h2 : HasDerivAt (fun t => Real.cos (2 * Real.pi * t))
        (-Real.sin (2 * Real.pi * y) * (2 * Real.pi)) y :=
      (Real.hasDerivAt_cos (2 * Real.pi * y)).comp y h1
    have h3 := h2.neg.div_const (2 * Real.pi)
    simpa [fSin, neg_mul, neg_neg, mul_div_cancel_right₀ _ hpi] using h3
  have hint : IntervalIntegrable fSin volume 0 1 :=
    (by unfold fSin; fun_prop : Continuous fSin).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.cos_two_pi]

private lemma onePeriodic_add_nat {f : ℝ → ℝ} (hf : OnePeriodic f) (t : ℝ) (n : ℕ) :
    f (t + (n : ℝ)) = f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [← add_assoc, hf, ih]

private lemma weightedAverage_approx {f : ℝ → ℝ} (hper : OnePeriodic f)
    (hbdd : ∀ t, |f t| ≤ 1)
    (hlip : ∀ u v, |f u - f v| ≤ 2 * Real.pi * |u - v|)
    (ε : ℕ → Bool) (x : ℝ) (m : ℕ) :
    |weightedAverage alpha f ε x (100 * d m) -
      f (x + (bitPrefix ε (d m) : ℝ) * alpha)| < 1 / 10 := by
  let N : ℕ := 100 * d m
  have hN_pos : 0 < N := by have := d_pos m; simp only [N]; omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let c : ℝ := f (x + (bitPrefix ε (d m) : ℝ) * alpha)
  have hc_bdd : |c| ≤ 1 := hbdd _
  have hdiff_eq :
      weightedAverage alpha f ε x N - c =
      (∑ i ∈ Finset.range N, (f (x + (bitPrefix ε i : ℝ) * alpha) - c)) / (N : ℝ) := by
    unfold weightedAverage
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div,
        mul_div_cancel_left₀ c (ne_of_gt hN_rpos)]
  rw [hdiff_eq, abs_div, abs_of_pos hN_rpos]
  have hdm_le_N : d m ≤ N := by simp only [N]; omega
  have hsplit_sum :
      (∑ i ∈ Finset.range N, (f (x + (bitPrefix ε i : ℝ) * alpha) - c)) =
      (∑ i ∈ Finset.range (d m), (f (x + (bitPrefix ε i : ℝ) * alpha) - c)) +
      (∑ i ∈ Finset.Ico (d m) N, (f (x + (bitPrefix ε i : ℝ) * alpha) - c)) :=
    (Finset.sum_range_add_sum_Ico _ hdm_le_N).symm
  have hhead :
      |∑ i ∈ Finset.range (d m), (f (x + (bitPrefix ε i : ℝ) * alpha) - c)| ≤ 2 * (d m : ℝ) := by
    calc |∑ i ∈ Finset.range (d m), (f (x + (bitPrefix ε i : ℝ) * alpha) - c)|
        ≤ ∑ i ∈ Finset.range (d m), |f (x + (bitPrefix ε i : ℝ) * alpha) - c| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (d m), (2 : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro i _
          have h1 := hbdd (x + (bitPrefix ε i : ℝ) * alpha)
          have h2 := abs_sub (f (x + (bitPrefix ε i : ℝ) * alpha)) c
          linarith
      _ = 2 * (d m : ℝ) := by simp [mul_comm]
  obtain ⟨K, hK⟩ := prefixSum_mul_pow_eq_nat m
  have hterm_tail : ∀ i ∈ Finset.Ico (d m) N,
      |f (x + (bitPrefix ε i : ℝ) * alpha) - c| ≤ 1 / 64 := by
    intro i hi
    have hdi : d m ≤ i := (Finset.mem_Ico.mp hi).1
    have hiN : i < N := (Finset.mem_Ico.mp hi).2
    let R : ℕ := ∑ k ∈ Finset.Ico (d m) i, if ε k then 2 ^ k else 0
    have hbp : bitPrefix ε i = bitPrefix ε (d m) + R := by
      unfold bitPrefix
      exact (Finset.sum_range_add_sum_Ico _ hdi).symm
    have hdvd : 2 ^ d m ∣ R := by
      refine Finset.dvd_sum ?_
      intro k hk
      split_ifs
      · exact Nat.pow_dvd_pow 2 (Finset.mem_Ico.mp hk).1
      · exact dvd_zero _
    obtain ⟨q, hq⟩ := hdvd
    have hR_le : R ≤ 2 ^ N := by
      have h1 : R ≤ ∑ k ∈ Finset.range i, 2 ^ k := by
        calc R ≤ ∑ k ∈ Finset.Ico (d m) i, 2 ^ k := by
              refine Finset.sum_le_sum ?_
              intro k _
              split_ifs
              · exact le_refl _
              · exact Nat.zero_le _
          _ ≤ ∑ k ∈ Finset.range i, 2 ^ k := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
              intro k hk
              exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      have h2 := sum_two_pow i
      have h3 : 2 ^ i ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (le_of_lt hiN)
      omega
    have hR_alpha :
        (R : ℝ) * alpha = ((q * K : ℕ) : ℝ) + (R : ℝ) * tail m := by
      rw [alpha_eq_prefix_add_tail m, mul_add]
      congr 1
      rw [hq]
      push_cast
      calc (2 : ℝ) ^ d m * (q : ℝ) * prefixSum m
          = (q : ℝ) * ((2 : ℝ) ^ d m * prefixSum m) := by ring
        _ = (q : ℝ) * (K : ℝ) := by rw [hK]
    have hf_eq :
        f (x + (bitPrefix ε i : ℝ) * alpha) =
        f (x + (bitPrefix ε (d m) : ℝ) * alpha + (R : ℝ) * tail m) := by
      rw [hbp]
      push_cast
      rw [add_mul, hR_alpha]
      have hrearr :
          x + ((bitPrefix ε (d m) : ℝ) * alpha + (((q * K : ℕ) : ℝ) + (R : ℝ) * tail m)) =
          (x + (bitPrefix ε (d m) : ℝ) * alpha + (R : ℝ) * tail m) + ((q * K : ℕ) : ℝ) := by
        ring
      rw [hrearr]
      exact onePeriodic_add_nat hper _ (q * K)
    rw [hf_eq]
    have hlip_i := hlip (x + (bitPrefix ε (d m) : ℝ) * alpha + (R : ℝ) * tail m)
      (x + (bitPrefix ε (d m) : ℝ) * alpha)
    have hsub : (x + (bitPrefix ε (d m) : ℝ) * alpha + (R : ℝ) * tail m) -
        (x + (bitPrefix ε (d m) : ℝ) * alpha) = (R : ℝ) * tail m := by ring
    rw [hsub] at hlip_i
    have hRtail_nonneg : 0 ≤ (R : ℝ) * tail m :=
      mul_nonneg (Nat.cast_nonneg R) (le_of_lt (tail_pos m))
    have hRtail_le : (R : ℝ) * tail m ≤ 1 / 512 := by
      have hdm1 : d (m + 1) = N + 10 := by simp only [d, N]
      have htle : tail m ≤ 2 / (2 : ℝ) ^ (N + 10) := by
        simpa [hdm1] using tail_le m
      have hRr : (R : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hR_le
      calc (R : ℝ) * tail m
          ≤ (2 : ℝ) ^ N * (2 / (2 : ℝ) ^ (N + 10)) :=
            mul_le_mul hRr htle (le_of_lt (tail_pos m)) (by positivity)
        _ = 1 / 512 := by
            rw [pow_add]
            have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
            field_simp [hne]
            norm_num
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    rw [abs_of_nonneg hRtail_nonneg] at hlip_i
    calc |f (x + (bitPrefix ε (d m) : ℝ) * alpha + (R : ℝ) * tail m) - c|
        ≤ 2 * Real.pi * ((R : ℝ) * tail m) := hlip_i
      _ ≤ 2 * 4 * (1 / 512) := by nlinarith [Real.pi_pos]
      _ = 1 / 64 := by norm_num
  have htail_sum :
      |∑ i ∈ Finset.Ico (d m) N, (f (x + (bitPrefix ε i : ℝ) * alpha) - c)| ≤
      (N : ℝ) * (1 / 64) := by
    calc |∑ i ∈ Finset.Ico (d m) N, (f (x + (bitPrefix ε i : ℝ) * alpha) - c)|
        ≤ ∑ i ∈ Finset.Ico (d m) N, |f (x + (bitPrefix ε i : ℝ) * alpha) - c| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.Ico (d m) N, (1 / 64 : ℝ) := Finset.sum_le_sum hterm_tail
      _ = ((N - d m : ℕ) : ℝ) * (1 / 64) := by simp [Nat.card_Ico]
      _ ≤ (N : ℝ) * (1 / 64) := by
          have hle : ((N - d m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N (d m)
          linarith
  have htotal :
      |∑ i ∈ Finset.range N, (f (x + (bitPrefix ε i : ℝ) * alpha) - c)| ≤
      2 * (d m : ℝ) + (N : ℝ) * (1 / 64) := by
    rw [hsplit_sum]
    have := abs_add_le
      (∑ i ∈ Finset.range (d m), (f (x + (bitPrefix ε i : ℝ) * alpha) - c))
      (∑ i ∈ Finset.Ico (d m) N, (f (x + (bitPrefix ε i : ℝ) * alpha) - c))
    linarith
  have hN_cast : (N : ℝ) = 100 * (d m : ℝ) := by simp only [N]; push_cast; ring
  rw [div_lt_iff₀ hN_rpos]
  linarith

private lemma coinLaw_ne_zero : coinLaw ≠ 0 := by
  have : ∀ _ : ℕ, IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) :=
    fun _ => ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure coinLaw := by
    unfold coinLaw
    infer_instance
  exact IsProbabilityMeasure.ne_zero coinLaw

private lemma volIco_ne_zero : (volume.restrict (Set.Ico (0 : ℝ) 1)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun m => m Set.univ) h
  simp [Real.volume_Ico] at h1

private theorem main_disproof :
    ¬ (∀ α : ℝ, Irrational α →
        ∀ f : ℝ → ℝ, OnePeriodic f → IntegrableOn f (Set.Ico (0 : ℝ) 1) →
          ∀ᵐ ε ∂coinLaw, ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
            Tendsto (weightedAverage α f ε x) atTop
              (nhds (∫ y in Set.Ico (0 : ℝ) 1, f y ∂volume))) := by
  intro hmain
  have hcos := hmain alpha irrational_alpha fCos fCos_onePeriodic fCos_integrable
  have hsin := hmain alpha irrational_alpha fSin fSin_onePeriodic fSin_integrable
  rw [fCos_integral] at hcos
  rw [fSin_integral] at hsin
  have : (ae coinLaw).NeBot := ae_neBot.mpr coinLaw_ne_zero
  have : (ae (volume.restrict (Set.Ico (0 : ℝ) 1))).NeBot :=
    ae_neBot.mpr volIco_ne_zero
  obtain ⟨ε, hε_cos, hε_sin⟩ := (hcos.and hsin).exists
  obtain ⟨x, hx_cos, hx_sin⟩ := (hε_cos.and hε_sin).exists
  obtain ⟨M1, hM1⟩ := (Metric.tendsto_atTop.mp hx_cos) (1 / 10) (by norm_num)
  obtain ⟨M2, hM2⟩ := (Metric.tendsto_atTop.mp hx_sin) (1 / 10) (by norm_num)
  let m : ℕ := max M1 M2
  let N : ℕ := 100 * d m
  have hdm : m + 1 ≤ d m := d_ge m
  have hN1 : M1 ≤ N := by
    have hm1 : M1 ≤ m := le_max_left M1 M2
    change M1 ≤ 100 * d m
    omega
  have hN2 : M2 ≤ N := by
    have hm2 : M2 ≤ m := le_max_right M1 M2
    change M2 ≤ 100 * d m
    omega
  have h1 : |weightedAverage alpha fCos ε x N| < 1 / 10 := by
    simpa [Real.dist_eq] using hM1 N hN1
  have h2 : |weightedAverage alpha fSin ε x N| < 1 / 10 := by
    simpa [Real.dist_eq] using hM2 N hN2
  have hcos_lip : ∀ u v, |fCos u - fCos v| ≤ 2 * Real.pi * |u - v| := by
    intro u v
    have h := Real.lipschitzWith_cos.dist_le_mul (2 * Real.pi * u) (2 * Real.pi * v)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
    have hmul : 2 * Real.pi * u - 2 * Real.pi * v = 2 * Real.pi * (u - v) := by ring
    rw [hmul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h
    exact h
  have hsin_lip : ∀ u v, |fSin u - fSin v| ≤ 2 * Real.pi * |u - v| := by
    intro u v
    have h := Real.lipschitzWith_sin.dist_le_mul (2 * Real.pi * u) (2 * Real.pi * v)
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
    have hmul : 2 * Real.pi * u - 2 * Real.pi * v = 2 * Real.pi * (u - v) := by ring
    rw [hmul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h
    exact h
  have ha1 := weightedAverage_approx fCos_onePeriodic
    (fun t => Real.abs_cos_le_one _) hcos_lip ε x m
  have ha2 := weightedAverage_approx fSin_onePeriodic
    (fun t => Real.abs_sin_le_one _) hsin_lip ε x m
  let θ : ℝ := 2 * Real.pi * (x + (bitPrefix ε (d m) : ℝ) * alpha)
  have hc_lt : |Real.cos θ| < 1 / 5 := by
    change |fCos (x + (bitPrefix ε (d m) : ℝ) * alpha)| < 1 / 5
    have htri := abs_sub_abs_le_abs_sub
      (fCos (x + (bitPrefix ε (d m) : ℝ) * alpha)) (weightedAverage alpha fCos ε x N)
    rw [abs_sub_comm] at htri
    linarith
  have hs_lt : |Real.sin θ| < 1 / 5 := by
    change |fSin (x + (bitPrefix ε (d m) : ℝ) * alpha)| < 1 / 5
    have htri := abs_sub_abs_le_abs_sub
      (fSin (x + (bitPrefix ε (d m) : ℝ) * alpha)) (weightedAverage alpha fSin ε x N)
    rw [abs_sub_comm] at htri
    linarith
  have hc_sq : Real.cos θ ^ 2 < 1 / 25 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.cos θ)]
  have hs_sq : Real.sin θ ^ 2 < 1 / 25 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Real.sin θ)]
  have hpyth := Real.cos_sq_add_sin_sq θ
  linarith

end OMA_mo_231517_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231517.main) :=
  OMA_mo_231517_Proof.main_disproof
