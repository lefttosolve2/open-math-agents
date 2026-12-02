import OMAStatements.S_mo_231517
import Mathlib

namespace OMA.P_mo_231517

open MeasureTheory Filter OMA.S_mo_231517
open scoped ENNReal

private def expSeq (m : ℕ) : ℕ := 100 ^ (m + 1)

private lemma expSeq_succ (m : ℕ) : expSeq (m + 1) = 100 * expSeq m := by
  simp [expSeq, pow_succ, mul_comm]

private lemma expSeq_ge (m : ℕ) : 100 ≤ expSeq m := by
  induction m with
  | zero => simp [expSeq]
  | succ m ih => rw [expSeq_succ]; omega

private lemma expSeq_mono : Monotone expSeq := by
  intro a b hab
  exact Nat.pow_le_pow_right (by norm_num) (Nat.add_le_add_right hab 1)

private lemma expSeq_ge_add (m k : ℕ) : expSeq m + k ≤ expSeq (k + m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : expSeq (k + 1 + m) = 100 * expSeq (k + m) := by
      have : k + 1 + m = (k + m) + 1 := by omega
      rw [this, expSeq_succ]
    have h2 := expSeq_ge (k + m)
    omega

private lemma expSeq_ge_self (m : ℕ) : m ≤ expSeq m := by
  have h := expSeq_ge_add 0 m
  rw [add_zero] at h
  have h0 : expSeq 0 = 100 := by simp [expSeq]
  omega

private noncomputable def term (m : ℕ) : ℝ := ((2 : ℝ) ^ expSeq m)⁻¹

private lemma term_nonneg (m : ℕ) : 0 ≤ term m := by
  unfold term
  positivity

private lemma term_le_geom (m : ℕ) : term m ≤ (1 / 2 : ℝ) ^ m := by
  unfold term
  rw [one_div, inv_pow]
  gcongr
  · norm_num
  · exact expSeq_ge_self m

private lemma summable_term : Summable term :=
  Summable.of_nonneg_of_le term_nonneg term_le_geom summable_geometric_two

private noncomputable def alpha : ℝ := ∑' m : ℕ, term m

private noncomputable def headSum (m : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1), term r

private noncomputable def tailSum (m : ℕ) : ℝ :=
  ∑' k : ℕ, term (k + (m + 1))

private lemma alpha_eq_head_add_tail (m : ℕ) :
    alpha = headSum m + tailSum m :=
  (summable_term.sum_add_tsum_nat_add (m + 1)).symm

private lemma tailSum_pos (m : ℕ) : 0 < tailSum m := by
  have hs : Summable (fun k => term (k + (m + 1))) :=
    summable_term.comp_injective (add_left_injective (m + 1))
  have h0 : term (0 + (m + 1)) ≤ tailSum m :=
    hs.le_tsum 0 (fun k _ => term_nonneg _)
  have hp : 0 < term (0 + (m + 1)) := by
    unfold term
    positivity
  linarith

private lemma tailSum_le (m : ℕ) :
    tailSum m ≤ 2 * ((2 : ℝ) ^ expSeq (m + 1))⁻¹ := by
  have hterm : ∀ k : ℕ, term (k + (m + 1)) ≤
      ((2 : ℝ) ^ expSeq (m + 1))⁻¹ * (1 / 2 : ℝ) ^ k := by
    intro k
    unfold term
    rw [one_div, inv_pow, ← mul_inv, ← pow_add]
    gcongr
    · norm_num
    · exact expSeq_ge_add (m + 1) k
  have hs1 : Summable (fun k => term (k + (m + 1))) :=
    summable_term.comp_injective (add_left_injective (m + 1))
  have hs2 : Summable (fun k : ℕ => ((2 : ℝ) ^ expSeq (m + 1))⁻¹ * (1 / 2 : ℝ) ^ k) :=
    summable_geometric_two.mul_left _
  calc tailSum m
      ≤ ∑' k : ℕ, ((2 : ℝ) ^ expSeq (m + 1))⁻¹ * (1 / 2 : ℝ) ^ k :=
        hs1.tsum_le_tsum hterm hs2
    _ = ((2 : ℝ) ^ expSeq (m + 1))⁻¹ * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
    _ = ((2 : ℝ) ^ expSeq (m + 1))⁻¹ * 2 := by rw [tsum_geometric_two]
    _ = 2 * ((2 : ℝ) ^ expSeq (m + 1))⁻¹ := by ring

private lemma pow_mul_headSum_eq_nat (m : ℕ) :
    (2 : ℝ) ^ expSeq m * headSum m =
      ((∑ r ∈ Finset.range (m + 1), 2 ^ (expSeq m - expSeq r) : ℕ) : ℝ) := by
  unfold headSum term
  rw [Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hle : expSeq r ≤ expSeq m :=
    expSeq_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have h2 : (2 : ℝ) ^ expSeq r ≠ 0 := by positivity
  rw [← div_eq_mul_inv, div_eq_iff h2, ← pow_add, Nat.sub_add_cancel hle]

private lemma alpha_irrational : Irrational alpha := by
  rintro ⟨q, hq⟩
  set d : ℕ := q.den
  set n : ℤ := q.num
  have hd_pos : 0 < d := q.pos
  have hda : (d : ℝ) * alpha = (n : ℝ) := by
    rw [← hq]
    have hq' : (q : ℝ) = (n : ℝ) / (d : ℝ) := by
      simpa [d, n] using Rat.cast_def q
    rw [hq']
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    field_simp
  set m : ℕ := 2 * d
  set K : ℤ := n * (2 : ℤ) ^ expSeq m -
      (d : ℤ) * ((∑ r ∈ Finset.range (m + 1), 2 ^ (expSeq m - expSeq r) : ℕ) : ℤ)
  have hK : (K : ℝ) = (d : ℝ) * (2 : ℝ) ^ expSeq m * tailSum m := by
    have h1 : (d : ℝ) * (2 : ℝ) ^ expSeq m * alpha =
        (n : ℝ) * (2 : ℝ) ^ expSeq m := by
      calc (d : ℝ) * (2 : ℝ) ^ expSeq m * alpha
          = ((d : ℝ) * alpha) * (2 : ℝ) ^ expSeq m := by ring
        _ = (n : ℝ) * (2 : ℝ) ^ expSeq m := by rw [hda]
    rw [alpha_eq_head_add_tail m, mul_add] at h1
    have h2 : (d : ℝ) * (2 : ℝ) ^ expSeq m * headSum m =
        (d : ℝ) * ((∑ r ∈ Finset.range (m + 1), 2 ^ (expSeq m - expSeq r) : ℕ) : ℝ) := by
      rw [mul_assoc, pow_mul_headSum_eq_nat]
    rw [h2] at h1
    simp only [K, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
    linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    rw [hK]
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hp : (0 : ℝ) < (2 : ℝ) ^ expSeq m := by positivity
    have ht : 0 < tailSum m := tailSum_pos m
    positivity
  have hK_lt : (K : ℝ) < 1 := by
    rw [hK]
    have hle := tailSum_le m
    have hdR : (0 : ℝ) ≤ (d : ℝ) * (2 : ℝ) ^ expSeq m := by positivity
    have h1 : (d : ℝ) * (2 : ℝ) ^ expSeq m * tailSum m ≤
        (d : ℝ) * (2 : ℝ) ^ expSeq m * (2 * ((2 : ℝ) ^ expSeq (m + 1))⁻¹) :=
      mul_le_mul_of_nonneg_left hle hdR
    have hsub : expSeq m ≤ expSeq (m + 1) := expSeq_mono (Nat.le_succ m)
    have h2 : (d : ℝ) * (2 : ℝ) ^ expSeq m * (2 * ((2 : ℝ) ^ expSeq (m + 1))⁻¹) =
        (2 * (d : ℝ)) / (2 : ℝ) ^ (expSeq (m + 1) - expSeq m) := by
      have hpow : (2 : ℝ) ^ expSeq (m + 1) =
          (2 : ℝ) ^ expSeq m * (2 : ℝ) ^ (expSeq (m + 1) - expSeq m) := by
        rw [← pow_add, Nat.add_sub_of_le hsub]
      rw [hpow]
      have hne1 : (2 : ℝ) ^ expSeq m ≠ 0 := by positivity
      have hne2 : (2 : ℝ) ^ (expSeq (m + 1) - expSeq m) ≠ 0 := by positivity
      field_simp
    have hlt_nat : 2 * d < 2 ^ (expSeq (m + 1) - expSeq m) := by
      have h3 : 2 * d < 2 ^ (2 * d) := Nat.lt_two_pow_self
      have h4 : 2 * d ≤ expSeq (m + 1) - expSeq m := by
        have hs := expSeq_succ m
        have hm := expSeq_ge_self m
        omega
      exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by norm_num) h4)
    have hlt_real : (2 * (d : ℝ)) < (2 : ℝ) ^ (expSeq (m + 1) - expSeq m) := by
      exact_mod_cast hlt_nat
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (expSeq (m + 1) - expSeq m) := by positivity
    have hdiv_lt : (2 * (d : ℝ)) / (2 : ℝ) ^ (expSeq (m + 1) - expSeq m) < 1 :=
      (div_lt_one hden_pos).mpr hlt_real
    linarith
  have hK_gt0 : (0 : ℤ) < K := by exact_mod_cast hK_pos
  have hK_lt1 : K < (1 : ℤ) := by exact_mod_cast hK_lt
  omega

private noncomputable def obs (y : ℝ) : ℝ := Real.cos (2 * Real.pi * y)

private lemma obs_onePeriodic : OnePeriodic obs := by
  intro x
  unfold obs
  have : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
  rw [this, Real.cos_add_two_pi]

private lemma obs_add_nat (x : ℝ) (k : ℕ) : obs (x + (k : ℝ)) = obs x := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [← add_assoc, obs_onePeriodic, ih]

private lemma obs_integrableOn : IntegrableOn obs (Set.Ico (0 : ℝ) 1) := by
  have hc : Continuous obs := by
    unfold obs
    fun_prop
  exact (hc.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self

private lemma integral_obs_zero :
    ∫ y in Set.Ico (0 : ℝ) 1, obs y ∂volume = 0 := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y => Real.sin (2 * Real.pi * y) / (2 * Real.pi)) (obs x) x := by
    intro x _
    have h1 : HasDerivAt (fun y => 2 * Real.pi * y) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    have h2 := (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x h1
    have h3 := h2.div_const (2 * Real.pi)
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have heq : Real.cos (2 * Real.pi * x) * (2 * Real.pi) / (2 * Real.pi) = obs x := by
      unfold obs
      field_simp
    rwa [heq] at h3
  have hint : IntervalIntegrable obs volume (0 : ℝ) 1 := by
    have hc : Continuous obs := by unfold obs; fun_prop
    exact hc.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.sin_two_pi]

private lemma integral_obs_sq (b : ℝ) :
    ∫ x in Set.Ico (0 : ℝ) 1, (obs (x + b)) ^ 2 ∂volume = 1 / 2 := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y => y / 2 + Real.sin (4 * Real.pi * (y + b)) / (8 * Real.pi))
        ((obs (x + b)) ^ 2) x := by
    intro x _
    have ha : HasDerivAt (fun y => y / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const (2 : ℝ)
    have hb1 : HasDerivAt (fun y => 4 * Real.pi * (y + b)) (4 * Real.pi) x := by
      simpa using ((hasDerivAt_id x).add_const b).const_mul (4 * Real.pi)
    have hb2 := ((Real.hasDerivAt_sin (4 * Real.pi * (x + b))).comp x hb1).div_const (8 * Real.pi)
    have hsum := ha.add hb2
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have heq : 1 / 2 + Real.cos (4 * Real.pi * (x + b)) * (4 * Real.pi) / (8 * Real.pi) =
        (obs (x + b)) ^ 2 := by
      unfold obs
      have hcos : Real.cos (4 * Real.pi * (x + b)) =
          2 * (Real.cos (2 * Real.pi * (x + b))) ^ 2 - 1 := by
        have : 4 * Real.pi * (x + b) = 2 * (2 * Real.pi * (x + b)) := by ring
        rw [this, Real.cos_two_mul]
      rw [hcos]
      field_simp
      ring
    rwa [heq] at hsum
  have hint : IntervalIntegrable (fun x => (obs (x + b)) ^ 2) volume (0 : ℝ) 1 := by
    have hc : Continuous (fun x => (obs (x + b)) ^ 2) := by unfold obs; fun_prop
    exact hc.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin : Real.sin (4 * Real.pi * (1 + b)) = Real.sin (4 * Real.pi * (0 + b)) := by
    have : 4 * Real.pi * (1 + b) = (4 * Real.pi * (0 + b) + 2 * Real.pi) + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi, Real.sin_add_two_pi]
  rw [hsin]
  ring

private lemma bp_lt_pow (ε : ℕ → Bool) (n : ℕ) :
    bitPrefix ε n < 2 ^ n := by
  induction n with
  | zero => simp [bitPrefix]
  | succ n ih =>
    unfold bitPrefix at ih ⊢
    rw [Finset.sum_range_succ, pow_succ]
    cases ε n <;> simp <;> omega

private lemma bp_split (ε : ℕ → Bool) {a i : ℕ} (hai : a ≤ i) :
    ∃ d : ℕ, bitPrefix ε i = bitPrefix ε a + 2 ^ a * d ∧ 2 ^ a * d < 2 ^ i := by
  have hsplit : bitPrefix ε i = bitPrefix ε a +
      ∑ k ∈ Finset.Ico a i, if ε k then 2 ^ k else 0 := by
    unfold bitPrefix
    rw [← Finset.sum_range_add_sum_Ico _ hai]
  set S : ℕ := ∑ k ∈ Finset.Ico a i, if ε k then 2 ^ k else 0
  have hdvd : 2 ^ a ∣ S := by
    refine Finset.dvd_sum fun k hk => ?_
    have hak : a ≤ k := (Finset.mem_Ico.mp hk).1
    cases ε k
    · simp
    · simp only [↓reduceIte]
      exact Nat.pow_dvd_pow 2 hak
  rcases hdvd with ⟨d, hd⟩
  refine ⟨d, by rw [hsplit, hd], ?_⟩
  have hlt := bp_lt_pow ε i
  omega

private lemma obs_close (ε : ℕ → Bool) (x : ℝ) (m i : ℕ)
    (h1 : expSeq m ≤ i) (h2 : i < expSeq (m + 1) - 10) :
    |obs (x + (bitPrefix ε i : ℝ) * alpha) -
      obs (x + (bitPrefix ε (expSeq m) : ℝ) * alpha)| ≤ 1 / 64 := by
  obtain ⟨d, hbp, hlt⟩ := bp_split ε h1
  set b : ℝ := (bitPrefix ε (expSeq m) : ℝ) * alpha
  have harg : x + (bitPrefix ε i : ℝ) * alpha =
      (x + b + (2 : ℝ) ^ expSeq m * (d : ℝ) * tailSum m) +
      ((d * ∑ r ∈ Finset.range (m + 1), 2 ^ (expSeq m - expSeq r) : ℕ) : ℝ) := by
    rw [hbp, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      add_mul, ← add_assoc]
    have hsplit : (2 : ℝ) ^ expSeq m * (d : ℝ) * alpha =
        (2 : ℝ) ^ expSeq m * (d : ℝ) * headSum m +
        (2 : ℝ) ^ expSeq m * (d : ℝ) * tailSum m := by
      rw [alpha_eq_head_add_tail m, mul_add]
    rw [hsplit]
    have hhead : (2 : ℝ) ^ expSeq m * (d : ℝ) * headSum m =
        ((d * ∑ r ∈ Finset.range (m + 1), 2 ^ (expSeq m - expSeq r) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, ← pow_mul_headSum_eq_nat m]
      ring
    rw [hhead]
    ring
  rw [harg, obs_add_nat]
  set δ : ℝ := (2 : ℝ) ^ expSeq m * (d : ℝ) * tailSum m
  have hδ_nonneg : 0 ≤ δ := by
    have ht := le_of_lt (tailSum_pos m)
    positivity
  have hδ_le : δ ≤ 1 / 512 := by
    have hpow_le : (2 : ℝ) ^ expSeq m * (d : ℝ) ≤ (2 : ℝ) ^ (expSeq (m + 1) - 10) := by
      have hnat : 2 ^ expSeq m * d ≤ 2 ^ (expSeq (m + 1) - 10) :=
        le_trans (le_of_lt hlt) (Nat.pow_le_pow_right (by norm_num) (le_of_lt h2))
      exact_mod_cast hnat
    have ht := tailSum_le m
    have h1' : δ ≤ (2 : ℝ) ^ (expSeq (m + 1) - 10) * (2 * ((2 : ℝ) ^ expSeq (m + 1))⁻¹) := by
      unfold δ
      exact mul_le_mul hpow_le ht (le_of_lt (tailSum_pos m)) (by positivity)
    have hge10 : 10 ≤ expSeq (m + 1) := le_trans (by norm_num) (expSeq_ge (m + 1))
    have hpow : (2 : ℝ) ^ expSeq (m + 1) =
        (2 : ℝ) ^ (expSeq (m + 1) - 10) * (2 : ℝ) ^ 10 := by
      rw [← pow_add, Nat.sub_add_cancel hge10]
    rw [hpow] at h1'
    have hne : (2 : ℝ) ^ (expSeq (m + 1) - 10) ≠ 0 := by positivity
    have hsimp : (2 : ℝ) ^ (expSeq (m + 1) - 10) *
        (2 * ((2 : ℝ) ^ (expSeq (m + 1) - 10) * (2 : ℝ) ^ 10)⁻¹) = 1 / 512 := by
      field_simp
      norm_num
    linarith
  have hlip : |obs (x + b + δ) - obs (x + b)| ≤ 2 * Real.pi * δ := by
    unfold obs
    have h := Real.lipschitzWith_cos.dist_le_mul
      (2 * Real.pi * (x + b + δ)) (2 * Real.pi * (x + b))
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
    have hdiff : 2 * Real.pi * (x + b + δ) - 2 * Real.pi * (x + b) = 2 * Real.pi * δ := by ring
    have hpi0 : 0 ≤ Real.pi := le_of_lt Real.pi_pos
    have habs : |2 * Real.pi * δ| = 2 * Real.pi * δ := abs_of_nonneg (by positivity)
    rw [hdiff, habs] at h
    exact h
  have hpi : Real.pi < 4 := Real.pi_lt_four
  nlinarith

private lemma weightedAverage_close (ε : ℕ → Bool) (x : ℝ) (m : ℕ) :
    |weightedAverage alpha obs ε x (expSeq (m + 1) - 10) -
      obs (x + (bitPrefix ε (expSeq m) : ℝ) * alpha)| ≤ 1 / 20 := by
  set N : ℕ := expSeq (m + 1) - 10
  set c : ℝ := obs (x + (bitPrefix ε (expSeq m) : ℝ) * alpha)
  have hge := expSeq_ge m
  have hsucc := expSeq_succ m
  have hN_ge : 90 * expSeq m ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have ham_le_N : expSeq m ≤ N := by omega
  have hdiff : weightedAverage alpha obs ε x N - c =
      (∑ i ∈ Finset.range N, (obs (x + (bitPrefix ε i : ℝ) * alpha) - c)) / (N : ℝ) := by
    unfold weightedAverage
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ c (ne_of_gt hN_pos)]
  rw [hdiff, abs_div, abs_of_pos hN_pos, div_le_iff₀ hN_pos]
  calc |∑ i ∈ Finset.range N, (obs (x + (bitPrefix ε i : ℝ) * alpha) - c)|
      ≤ ∑ i ∈ Finset.range N, |obs (x + (bitPrefix ε i : ℝ) * alpha) - c| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = (∑ i ∈ Finset.range (expSeq m), |obs (x + (bitPrefix ε i : ℝ) * alpha) - c|) +
        (∑ i ∈ Finset.Ico (expSeq m) N, |obs (x + (bitPrefix ε i : ℝ) * alpha) - c|) := by
        rw [Finset.sum_range_add_sum_Ico _ ham_le_N]
    _ ≤ (∑ _i ∈ Finset.range (expSeq m), (2 : ℝ)) +
        (∑ _i ∈ Finset.Ico (expSeq m) N, (1 / 64 : ℝ)) := by
        gcongr with i hi i hi
        · calc |obs (x + (bitPrefix ε i : ℝ) * alpha) - c|
              ≤ |obs (x + (bitPrefix ε i : ℝ) * alpha)| + |c| := abs_sub _ _
            _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
            _ = 2 := by norm_num
        · exact obs_close ε x m i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2
    _ = (expSeq m : ℝ) * 2 + ((N - expSeq m : ℕ) : ℝ) * (1 / 64) := by
        simp [Nat.card_Ico]
    _ ≤ (expSeq m : ℝ) * 2 + (N : ℝ) * (1 / 64) := by
        gcongr
        exact_mod_cast Nat.sub_le N (expSeq m)
    _ ≤ (1 / 20 : ℝ) * (N : ℝ) := by
        have h90 : (90 : ℝ) * (expSeq m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
        linarith

private lemma weightedAverage_abs_le_one (ε : ℕ → Bool) (x : ℝ) (N : ℕ) :
    |weightedAverage alpha obs ε x N| ≤ 1 := by
  unfold weightedAverage
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [abs_div, abs_of_pos hN_pos, div_le_one hN_pos]
    calc |∑ i ∈ Finset.range N, obs (x + (bitPrefix ε i : ℝ) * alpha)|
        ≤ ∑ i ∈ Finset.range N, |obs (x + (bitPrefix ε i : ℝ) * alpha)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _
      _ = (N : ℝ) := by simp

private lemma not_ae_tendsto (ε : ℕ → Bool) :
    ¬ (∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        Tendsto (weightedAverage alpha obs ε x) atTop (nhds 0)) := by
  intro hae
  set μ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  set seq : ℕ → ℕ := fun m => expSeq (m + 1) - 10
  have hseq_top : Tendsto seq atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => ?_⟩
    have h1 := expSeq_ge_self m
    have h2 := expSeq_succ m
    have h3 := expSeq_ge m
    dsimp [seq]
    omega
  set F : ℕ → ℝ → ℝ := fun m x => (weightedAverage alpha obs ε x (seq m)) ^ 2
  have hF_meas : ∀ m, AEStronglyMeasurable (F m) μ := by
    intro m
    have hc : Continuous (F m) := by
      unfold F weightedAverage obs
      fun_prop
    exact hc.aestronglyMeasurable
  have hbound_int : Integrable (fun _ : ℝ => (1 : ℝ)) μ :=
    integrableOn_const (by simp)
  have hF_bound : ∀ m, ∀ᵐ x ∂μ, ‖F m x‖ ≤ (1 : ℝ) := by
    intro m
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := weightedAverage_abs_le_one ε x (seq m)
    dsimp [F]
    nlinarith [sq_abs (weightedAverage alpha obs ε x (seq m)),
      abs_nonneg (weightedAverage alpha obs ε x (seq m))]
  have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun m => F m x) atTop (nhds (0 : ℝ)) := by
    filter_upwards [hae] with x hx
    have h1 : Tendsto (fun m => weightedAverage alpha obs ε x (seq m)) atTop (nhds 0) :=
      hx.comp hseq_top
    simpa [F] using h1.pow 2
  have hint_lim : Tendsto (fun m => ∫ x, F m x ∂μ) atTop (nhds (∫ _x, (0 : ℝ) ∂μ)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => (1 : ℝ)) hF_meas hbound_int hF_bound hF_lim
  simp only [MeasureTheory.integral_zero] at hint_lim
  have hlower : ∀ m : ℕ, (1 / 2 : ℝ) ≤ 2 * (∫ x, F m x ∂μ) + 1 / 200 := by
    intro m
    set b : ℝ := (bitPrefix ε (expSeq m) : ℝ) * alpha
    have hpt : ∀ x : ℝ, (obs (x + b)) ^ 2 ≤ 2 * F m x + 1 / 200 := by
      intro x
      have hc := weightedAverage_close ε x m
      have hsq : (weightedAverage alpha obs ε x (seq m) - obs (x + b)) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (weightedAverage alpha obs ε x (seq m) - obs (x + b))]
      dsimp [F, seq, b] at hsq ⊢
      nlinarith [sq_nonneg (obs (x + b) - 2 * weightedAverage alpha obs ε x (expSeq (m + 1) - 10))]
    have hint1 : Integrable (fun x => (obs (x + b)) ^ 2) μ := by
      have hc : Continuous (fun x => (obs (x + b)) ^ 2) := by unfold obs; fun_prop
      exact (hc.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
    have hint2 : Integrable (fun x => 2 * F m x + 1 / 200) μ := by
      have hc : Continuous (fun x => 2 * F m x + 1 / 200) := by
        unfold F weightedAverage obs
        fun_prop
      exact (hc.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
    have hle := MeasureTheory.integral_mono hint1 hint2 hpt
    have hlhs : ∫ x, (obs (x + b)) ^ 2 ∂μ = 1 / 2 := integral_obs_sq b
    have hrhs : ∫ x, (2 * F m x + 1 / 200) ∂μ =
        2 * (∫ x, F m x ∂μ) + 1 / 200 := by
      have hintF : Integrable (F m) μ := by
        have hc : Continuous (F m) := by unfold F weightedAverage obs; fun_prop
        exact (hc.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
      have hintC : Integrable (fun _ : ℝ => (1 / 200 : ℝ)) μ :=
        integrableOn_const (by simp)
      rw [MeasureTheory.integral_add (hintF.const_mul 2) hintC,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const]
      simp [μ]
    linarith
  have hlim2 : Tendsto (fun m => 2 * (∫ x, F m x ∂μ) + 1 / 200) atTop
      (nhds (2 * 0 + 1 / 200)) :=
    (hint_lim.const_mul 2).add_const (1 / 200)
  have hcontra : (1 / 2 : ℝ) ≤ 2 * 0 + 1 / 200 :=
    ge_of_tendsto hlim2 (Filter.Eventually.of_forall hlower)
  norm_num at hcontra

private lemma coinLaw_isProb : IsProbabilityMeasure coinLaw := by
  unfold coinLaw
  have : ∀ _ : ℕ, IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) :=
    fun _ => ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  infer_instance

end OMA.P_mo_231517

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231517.main) := by
  intro hmain
  have h := hmain OMA.P_mo_231517.alpha OMA.P_mo_231517.alpha_irrational
    OMA.P_mo_231517.obs OMA.P_mo_231517.obs_onePeriodic OMA.P_mo_231517.obs_integrableOn
  rw [OMA.P_mo_231517.integral_obs_zero] at h
  have : MeasureTheory.IsProbabilityMeasure OMA.S_mo_231517.coinLaw :=
    OMA.P_mo_231517.coinLaw_isProb
  obtain ⟨ε, hε⟩ := h.exists
  exact OMA.P_mo_231517.not_ae_tendsto ε hε
