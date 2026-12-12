import OMAReductions.R_arxiv_2007_03664_R1

namespace OMA.R_arxiv_2007_03664_R1_H2_R1

open Finset Filter Topology PowerSeries OMA.S_arxiv_2007_03664

def H1 : Prop :=
  let c := fun n : ℕ => coeff n (∑ k ∈ range (n + 1),
    (X : PowerSeries (ZMod 2)) ^ (k^2+k) *
    (∏ j ∈ Icc 1 k, (1 + (X : PowerSeries (ZMod 2)) ^ j))⁻¹)
  ∀ n : ℕ, c (2*n) ≠ 0 → ∃ p k : ℕ, p.Prime ∧ 120*n+11 = p*k^2

def H2 : Prop :=
  let c := fun n : ℕ => coeff n (∑ k ∈ range (n + 1),
    (X : PowerSeries (ZMod 2)) ^ (k^2+k) *
    (∏ j ∈ Icc 1 k, (1 + (X : PowerSeries (ZMod 2)) ^ j))⁻¹)
  Tendsto (fun N => (Nat.count (fun i => c (2*i+1) ≠ 0) N : ℝ) / N) atTop (𝓝 (1/2 : ℝ))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/oeis-a290740.R1.lean#L1262-L1268 (via LTS Wiki)
lemma cast_inv_unit_one {K : Type} [Field K] (d : PowerSeries ℤ) (h : constantCoeff d = 1) :
    PowerSeries.map (Int.castRingHom K) (invOfUnit d 1) =
      (PowerSeries.map (Int.castRingHom K) d)⁻¹ := by
  apply (PowerSeries.eq_inv_iff_mul_eq_one ?_).mpr
  · rw [← map_mul, invOfUnit_mul d 1 (by simpa using h), map_one]
  · rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, h, map_one]
    exact one_ne_zero

lemma transport {K : Type} [Field K] (e : ℕ → ℕ) (n : ℕ) :
    coeff n (∑ k ∈ range (n + 1),
      (X : PowerSeries K) ^ e k * (∏ j ∈ Icc 1 k, (1 + (X : PowerSeries K) ^ j))⁻¹) =
    ((coeff n (∑ k ∈ range (n + 1),
      (X : PowerSeries ℤ) ^ e k * invOfUnit (∏ j ∈ Icc 1 k, (1 + (X : PowerSeries ℤ) ^ j)) 1) : ℤ) : K) := by
  have h (k : ℕ) :
      constantCoeff (∏ j ∈ Icc 1 k, (1 + (X : PowerSeries ℤ) ^ j)) = 1 := by
    rw [map_prod]
    refine prod_eq_one fun j hj => ?_
    have hpos : j ≠ 0 := ne_of_gt (mem_Icc.mp hj).1
    simp [hpos]
  have cast (z : ℤ) : (z : K) = Int.castRingHom K z := rfl
  rw [cast, ← coeff_map]
  apply congrArg (coeff n)
  rw [map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, cast_inv_unit_one _ (h k)]
  simp only [map_pow, PowerSeries.map_X, map_prod, map_add, map_one]

lemma mock_integral (e : ℕ → ℕ) (n : ℕ) : ∃ z : ℤ, mockCoeff e n = z := by
  unfold mockCoeff
  exact ⟨_, transport e n⟩

lemma parity_mod_two (e : ℕ → ℕ) (n : ℕ) :
    (∃ z : ℤ, mockCoeff e n = 2 * z) ↔
    coeff n (∑ k ∈ range (n + 1),
      (X : PowerSeries (ZMod 2)) ^ e k *
      (∏ j ∈ Icc 1 k, (1 + (X : PowerSeries (ZMod 2)) ^ j))⁻¹) = 0 := by
  unfold mockCoeff
  rw [transport (K := ℚ), transport (K := ZMod 2), ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num only [Nat.cast_ofNat]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by exact_mod_cast hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, by exact_mod_cast hz⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/proofs/oeis-a352824.lean#L550-L565 (via LTS Wiki)
lemma prime_density_zero :
    Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hup := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  have hlim := hlog.const_div_atTop (Real.log 4 + 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Filter.Eventually.of_forall fun n => by positivity
  · filter_upwards [hup, eventually_gt_atTop (0 : ℕ)] with n hn hnpos
    simp only [Nat.floor_natCast] at hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    apply (div_le_iff₀ hnR).2
    calc
      (Nat.primeCounting n : ℝ) ≤ (Real.log 4 + 1) * n / Real.log n := hn
      _ = ((Real.log 4 + 1) / Real.log n) * n := by ring

lemma primeCounting_le_self (n : ℕ) : n.primeCounting ≤ n := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_zero]
  simpa using card_filter_le (Ioc 0 n) Nat.Prime

lemma primeSquare_count (P : ℕ → Prop) [DecidablePred P] {b : ℕ}
    (hb : 0 < b) (hb' : b ≤ 120)
    (h : ∀ n, P n → ∃ p k : ℕ, p.Prime ∧ 120*n+b = p*k^2) (N : ℕ) :
    ((range N).filter P).card ≤
      ∑ k ∈ range (120*N+1), Nat.primeCounting (120*N / k^2) := by
  let S := fun k : ℕ => (Nat.primesLE (120*N / k^2)).image (fun p => p*k^2)
  calc
    _ ≤ ((range (120*N+1)).biUnion S).card := by
      refine card_le_card_of_injOn (fun n => 120*n+b) ?_ ?_
      · intro n hn
        obtain ⟨hnN, hp⟩ := mem_filter.mp hn
        have hnlt := mem_range.mp hnN
        obtain ⟨p, k, hpr, hk⟩ := h n hp
        have upper : p * k^2 ≤ 120*N := by omega
        have pos : 0 < k^2 := by
          by_contra! bad
          have zero : k^2 = 0 := by omega
          rw [zero, mul_zero] at hk
          omega
        have small := (Nat.le_self_pow (by decide : 2 ≠ 0) k).trans
          (Nat.le_mul_of_pos_left (k^2) hpr.pos)
        refine mem_biUnion.mpr ⟨k, mem_range.mpr (by omega), ?_⟩
        exact mem_image.mpr ⟨p, Nat.mem_primesLE.mpr
          ⟨(Nat.le_div_iff_mul_le pos).mpr upper, hpr⟩, hk.symm⟩
      · intro i _ j _ hij
        dsimp at hij
        omega
    _ ≤ ∑ k ∈ range (120*N+1), (S k).card := card_biUnion_le
    _ ≤ _ := by
      refine sum_le_sum fun k _ => ?_
      exact card_image_le.trans (Nat.primesLE_card_eq_primeCounting _).le

lemma primeSquare_small (P : ℕ → Prop) [DecidablePred P] {b : ℕ}
    (hb : 0 < b) (hb' : b ≤ 120)
    (h : ∀ n, P n → ∃ p k : ℕ, p.Prime ∧ 120*n+b = p*k^2) :
    Tendsto (fun N => (((range N).filter P).card : ℝ) / N) atTop (𝓝 0) := by
  let f (N k : ℕ) : ℝ := (Nat.primeCounting (120*N / k^2) : ℝ) / N
  have summable : Summable (fun k : ℕ => (120 : ℝ) / (k:ℝ)^2) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).mul_left (120 : ℝ)
  have bound (N : ℕ) (hN : 0 < N) (k : ℕ) : ‖f N k‖ ≤ 120 / (k:ℝ)^2 := by
    dsimp only [f]
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hk : k = 0
    · simp [hk]
    have hπ := Nat.mul_le_mul_right (k^2) (primeCounting_le_self (120*N/k^2))
    have le := hπ.trans (Nat.div_mul_le_self (120*N) (k^2))
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by exact_mod_cast le)
  have scaled : Tendsto (fun N : ℕ => (Nat.primeCounting (120*N) : ℝ) / N) atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ => 120*N) atTop atTop :=
      tendsto_atTop_mono (fun N => show N ≤ 120*N by omega) tendsto_id
    have aux := (prime_density_zero.comp ht).mul_const (120 : ℝ)
    rw [zero_mul] at aux
    refine aux.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have pointwise (k : ℕ) : Tendsto (fun N => f N k) atTop (𝓝 0) := by
    apply squeeze_zero (fun N => by dsimp [f]; positivity) _ scaled
    intro N
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.div_le_self _ _))) (by positivity)
  have lim := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => 0)
    summable pointwise ((eventually_gt_atTop 0).mono bound)
  rw [tsum_zero] at lim
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ lim
  filter_upwards [eventually_gt_atTop 0] with N hN
  have sumf : Summable (f N) := summable.of_norm_bounded (bound N hN)
  refine le_trans ?_ (sumf.sum_le_tsum (range (120*N+1)) fun k _ => by dsimp [f]; positivity)
  dsimp [f]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (primeSquare_count P hb hb' h N)) (by positivity)

lemma interleave (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    Nat.count P (2*N) =
      Nat.count (fun i => P (2*i)) N + Nat.count (fun i => P (2*i+1)) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1) = 2*N+1+1 by omega, Nat.count_succ, Nat.count_succ, ih,
      Nat.count_succ, Nat.count_succ]
    omega

lemma half_limit :
    Tendsto (fun n : ℕ => ((n/2 : ℕ) : ℝ) / n) atTop (𝓝 (1/2 : ℝ)) := by
  have h := ((tendsto_mod_div_atTop_nhds_zero_nat (show 0 < 2 by decide)).const_sub 1).div_const 2
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have eq : ((n%2 : ℕ) : ℝ) + 2 * ((n/2 : ℕ) : ℝ) = n := by exact_mod_cast Nat.mod_add_div n 2
  field_simp
  linarith

lemma mixed_density (P : ℕ → Prop) [DecidablePred P] (a b : ℝ)
    (ha : Tendsto (fun N => (Nat.count (fun i => P (2*i)) N : ℝ) / N) atTop (𝓝 a))
    (hb : Tendsto (fun N => (Nat.count (fun i => P (2*i+1)) N : ℝ) / N) atTop (𝓝 b)) :
    Tendsto (fun N => (Nat.count P N : ℝ) / N) atTop (𝓝 ((a+b)/2)) := by
  let err (n : ℕ) : ℝ := (Nat.count P n : ℝ) - (Nat.count P (2*(n/2)) : ℝ)
  have small : Tendsto (fun n : ℕ => err n / n) atTop (𝓝 0) := by
    refine tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := 1) ?_ ?_ tendsto_natCast_atTop_atTop
    · exact Eventually.of_forall fun n => sub_nonneg.mpr
        (Nat.cast_le.mpr (Nat.count_monotone P (by omega)))
    · refine Eventually.of_forall fun n => ?_
      have h := Nat.count_monotone P (show n ≤ 2*(n/2)+1 by omega)
      rw [Nat.count_succ] at h
      have h' : Nat.count P n ≤ Nat.count P (2*(n/2)) + 1 := by split at h <;> omega
      dsimp [err]
      rw [sub_le_iff_le_add, add_comm]
      exact_mod_cast h'
  have ht := (((ha.add hb).comp (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0))).mul
    half_limit).add small
  rw [add_zero, ← div_eq_mul_one_div] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : 0 < n/2 := by omega
  simp only [Function.comp_apply, err, interleave P, Nat.cast_add]
  field_simp
  ring

lemma complement_density (P : ℕ → Prop) [DecidablePred P] (a : ℝ)
    (h : Tendsto (fun N => (Nat.count P N : ℝ) / N) atTop (𝓝 a)) :
    Tendsto (fun N => (Nat.count (fun n => ¬P n) N : ℝ) / N) atTop (𝓝 (1-a)) := by
  refine (h.const_sub 1).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have he := card_filter_add_card_filter_not (s := range N) P
  rw [card_range] at he
  simp only [Nat.count_eq_card_filter_range]
  have eq : (((range N).filter P).card : ℝ) +
      (((range N).filter (fun n => ¬ P n)).card : ℝ) = N := by exact_mod_cast he
  field_simp
  linarith


theorem main : H1 → H2 → OMA.R_arxiv_2007_03664_R1.H2 := by
  intro he ho
  classical
  let c := fun n : ℕ => coeff n (∑ k ∈ range (n + 1),
    (X : PowerSeries (ZMod 2)) ^ (k^2+k) *
    (∏ j ∈ Icc 1 k, (1 + (X : PowerSeries (ZMod 2)) ^ j))⁻¹)
  let P := fun n : ℕ => c n ≠ 0
  have sparse : Tendsto (fun N => (Nat.count (fun i => P (2*i)) N : ℝ) / N) atTop (𝓝 0) := by
    simp only [Nat.count_eq_card_filter_range]
    exact primeSquare_small _ (by decide : 0 < 11) (by decide) he
  have full := complement_density P _ (mixed_density P 0 (1/2) sparse ho)
  rw [show (1 : ℝ) - (0+1/2)/2 = 3/4 by norm_num] at full
  have match_coeff (n : ℕ) : (∃ m : ℤ, f1 n = 2*m) ↔ ¬P n := by
    change (∃ m : ℤ, mockCoeff (fun k => k^2+k) n = 2*m) ↔ ¬(c n ≠ 0)
    exact (parity_mod_two _ n).trans not_not.symm
  unfold OMA.R_arxiv_2007_03664_R1.H2 ParityType
  refine ((tendsto_add_atTop_iff_nat 1).mpr full).congr' (Eventually.of_forall ?_)
  intro n
  simp only [Nat.count_eq_card_filter_range, Nat.cast_add, Nat.cast_one]
  have same : (range (n+1)).filter (fun i => ¬P i) =
      (range (n+1)).filter (fun i => ∃ m : ℤ, f1 i = 2*m) := by
    exact filter_congr fun i _ => (match_coeff i).symm
  rw [same]

end OMA.R_arxiv_2007_03664_R1_H2_R1
