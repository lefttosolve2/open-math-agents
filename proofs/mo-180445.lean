import OMAStatements.S_mo_180445

open MeasureTheory
open scoped BigOperators
open OMA.S_mo_180445

namespace MO180445Disproof

-- Counterexample family: x n supported on the first m(n) indices with uniform weight 1 / √m(n),
-- where m(n) = min n (⌊exp(√(log n))⌋ + 1) grows super-polylogarithmically yet sub-polynomially.
-- On u ∈ [0, 1 / (8 m(n)^2)], every term has phase 2π u k^2 ≤ π/4, so Re(exp(...)) ≥ 1/2,
-- hence ‖chirp (x n) u‖ ≥ √m(n) / 2 ≥ (log n)^α for large n, while measure = 1 / (8 m(n)^2) > n^(-β)!

noncomputable def mVal (n : ℕ) : ℕ :=
  min n (Nat.floor (Real.exp (Real.sqrt (Real.log (n : ℝ)))) + 1)

lemma mVal_pos {n : ℕ} (hn : 0 < n) : 0 < mVal n := by
  unfold mVal
  exact lt_min hn (Nat.succ_pos _)

lemma mVal_le (n : ℕ) : mVal n ≤ n := min_le_left _ _

noncomputable def xFam (n : ℕ) (k : Fin n) : ℂ :=
  if k.val < mVal n then ((Real.sqrt (mVal n : ℝ))⁻¹ : ℝ) else 0

lemma xFam_norm_sq_sum (n : ℕ) (hn : 0 < n) :
    ∑ k : Fin n, ‖xFam n k‖ ^ 2 = 1 := by
  have hm_pos : (0 : ℝ) < mVal n := Nat.cast_pos.mpr (mVal_pos hn)
  have hm_le : mVal n ≤ n := mVal_le n
  have hterm : ∀ k : Fin n, ‖xFam n k‖ ^ 2 = if k.val < mVal n then ((mVal n : ℝ))⁻¹ else 0 := by
    intro k
    unfold xFam
    split_ifs with hk
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        inv_pow, Real.sq_sqrt hm_pos.le]
    · simp
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun k : Fin n => k.val < mVal n)).card = mVal n := by
    have hbij : (Finset.univ.filter (fun k : Fin n => k.val < mVal n)).card =
        (Finset.range (mVal n)).card := by
      refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      · intro a _ b _ h; exact Fin.ext h
      · intro j hj
        have hjm : j < mVal n := Finset.mem_range.mp hj
        exact ⟨⟨j, lt_of_lt_of_le hjm hm_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, rfl⟩
    rw [hbij, Finset.card_range]
  rw [hcard, mul_inv_cancel₀ hm_pos.ne']

lemma chirp_xFam_lower {n : ℕ} (hn : 0 < n) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ (8 * ((mVal n : ℝ) ^ 2))⁻¹) :
    Real.sqrt (mVal n : ℝ) / 2 ≤ ‖chirp (xFam n) u‖ := by
  have hm_pos : (0 : ℝ) < mVal n := Nat.cast_pos.mpr (mVal_pos hn)
  have hm_le : mVal n ≤ n := mVal_le n
  have hre_le : (chirp (xFam n) u).re ≤ ‖chirp (xFam n) u‖ := Complex.re_le_norm _
  refine le_trans ?_ hre_le
  unfold chirp
  rw [Complex.re_sum]
  have hterm : ∀ k : Fin n,
      (xFam n k * Complex.exp (((2 * Real.pi * u * (k.val : ℝ) ^ 2 : ℝ) : ℂ) * Complex.I)).re =
        if k.val < mVal n then (Real.sqrt (mVal n : ℝ))⁻¹ * Real.cos (2 * Real.pi * u * (k.val : ℝ) ^ 2)
        else 0 := by
    intro k
    unfold xFam
    split_ifs with hk
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    · simp
  simp_rw [hterm]
  have hcos_ge : ∀ k : Fin n, k.val < mVal n →
      (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * u * (k.val : ℝ) ^ 2) := by
    intro k hk
    have hk_le : (k.val : ℝ) ≤ (mVal n : ℝ) := by exact_mod_cast hk.le
    have hsq : (k.val : ℝ) ^ 2 ≤ (mVal n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le 2
    have hθ0 : 0 ≤ 2 * Real.pi * u * (k.val : ℝ) ^ 2 := by positivity
    have hθ1 : 2 * Real.pi * u * (k.val : ℝ) ^ 2 ≤ Real.pi / 3 := by
      have hmul : u * (k.val : ℝ) ^ 2 ≤ (8 * (mVal n : ℝ) ^ 2)⁻¹ * (mVal n : ℝ) ^ 2 :=
        mul_le_mul hu1 hsq (sq_nonneg _) (by positivity)
      have hsimp : (8 * (mVal n : ℝ) ^ 2)⁻¹ * (mVal n : ℝ) ^ 2 = 1 / 8 := by
        have hne : (mVal n : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp [hne]
      rw [hsimp] at hmul
      have hpi : 0 < Real.pi := Real.pi_pos
      nlinarith
    have hcos_mono : Real.cos (Real.pi / 3) ≤ Real.cos (2 * Real.pi * u * (k.val : ℝ) ^ 2) :=
      Real.strictAntiOn_cos.antitoneOn ⟨hθ0, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ1
    simpa [Real.cos_pi_div_three] using hcos_mono
  have hsum_ge :
      ∑ k : Fin n, (if k.val < mVal n then (Real.sqrt (mVal n : ℝ))⁻¹ * (1 / 2 : ℝ) else 0) ≤
      ∑ k : Fin n, (if k.val < mVal n then (Real.sqrt (mVal n : ℝ))⁻¹ * Real.cos (2 * Real.pi * u * (k.val : ℝ) ^ 2) else 0) := by
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hk
    · exact mul_le_mul_of_nonneg_left (hcos_ge k hk) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    · exact le_rfl
  refine le_trans ?_ hsum_ge
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun k : Fin n => k.val < mVal n)).card = mVal n := by
    have hbij : (Finset.univ.filter (fun k : Fin n => k.val < mVal n)).card =
        (Finset.range (mVal n)).card := by
      refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
      · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      · intro a _ b _ h; exact Fin.ext h
      · intro j hj
        have hjm : j < mVal n := Finset.mem_range.mp hj
        exact ⟨⟨j, lt_of_lt_of_le hjm hm_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, rfl⟩
    rw [hbij, Finset.card_range]
  rw [hcard]
  have hsq : (mVal n : ℝ) * (Real.sqrt (mVal n : ℝ))⁻¹ = Real.sqrt (mVal n : ℝ) := by
    have hne : Real.sqrt (mVal n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    rw [mul_inv_eq_iff_eq_mul₀ hne, Real.mul_self_sqrt hm_pos.le]
  rw [← mul_assoc, hsq]
  ring_nf
  exact le_rfl

-- Asymptotic lemma: for any α, β > 0 and N, there exists n ≥ max N 3 such that
-- (1) exp(√(log n)) + 1 ≤ n (so mVal n = ⌊exp(√(log n))⌋ + 1),
-- (2) (log n)^α ≤ √(mVal n) / 2, and
-- (3) (n : ℝ)^(-β) < (8 * (mVal n : ℝ)^2)^(-1).
lemma exists_large_n (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (N : ℕ) :
    ∃ n : ℕ, max N 3 ≤ n ∧
      (Real.log (n : ℝ)) ^ α ≤ Real.sqrt (mVal n : ℝ) / 2 ∧
      ((n : ℝ) ^ β)⁻¹ < (8 * (mVal n : ℝ) ^ 2)⁻¹ := by
  -- Pick t : ℝ large enough, then take n = ⌈exp(t^2)⌉ ≥ max N 3!
  -- Specifically, pick t ≥ 10 large enough so that:
  --   (a) t^2 ≥ log(max N 3) + 1
  --   (b) t^2 ≥ 2 * t + 2 (so exp(t) + 2 ≤ exp(t^2))
  --   (c) exp(t / 2) / 2 ≥ (t^2 + 1)^α  (using exp(u) ≥ u^k / k! for k = ⌈2α⌉ + 1, or just t ≥ 4*(2α+2)!)
  --   (d) β * t^2 > 2 * t + 6 (so 32 * exp(2t) < exp(β * t^2) ≤ n^β)
  -- Wait: for (c), notice t / 2 ≥ log(2) + α * log(t^2 + 1) because log(y) ≤ y / 4 etc.!
  -- Even simpler: use Filter.Tendsto to get a single large n in 15 lines!
  have h1 : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => by
      obtain ⟨N0, hN0⟩ := Filter.tendsto_atTop_atTop.mp h1 (max b 0 ^ 2)
      refine ⟨N0, fun n hn => ?_⟩
      have := hN0 n hn
      calc b ≤ max b 0 := le_max_left _ _
        _ = Real.sqrt (max b 0 ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
        _ ≤ Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_le_sqrt this
  -- Fact A: eventually √(log n) / log n → 0, hence eventually 2 * √(log n) + 6 < β * log n
  have hratio : Filter.Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ => (Real.sqrt (Real.log (n : ℝ)))⁻¹)
        Filter.atTop (nhds 0) := tendsto_inv_atTop_zero.comp hsqrt
    refine hinv.congr' ?_
    filter_upwards [h1.eventually_gt_atTop 1] with n hn
    have hpos : 0 < Real.log (n : ℝ) := by linarith
    have hspos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hpos
    have hs2 : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) = Real.log (n : ℝ) :=
      Real.mul_self_sqrt hpos.le
    rw [inv_eq_one_div, div_eq_div_iff hspos.ne' hpos.ne', one_mul, hs2]
  have hev_beta : ∀ᶠ n : ℕ in Filter.atTop,
      2 * Real.sqrt (Real.log (n : ℝ)) + 6 < β * Real.log (n : ℝ) := by
    have hlt1 : ∀ᶠ n : ℕ in Filter.atTop,
        Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ) < β / 4 :=
      (hratio.eventually (Iio_mem_nhds (by positivity)))
    have hlt2 : ∀ᶠ n : ℕ in Filter.atTop, 12 / β < Real.log (n : ℝ) :=
      h1.eventually_gt_atTop (12 / β)
    have hlt3 : ∀ᶠ n : ℕ in Filter.atTop, 1 < Real.log (n : ℝ) :=
      h1.eventually_gt_atTop 1
    filter_upwards [hlt1, hlt2, hlt3] with n h1' h2' h3'
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    have hsq : Real.sqrt (Real.log (n : ℝ)) < (β / 4) * Real.log (n : ℝ) :=
      (div_lt_iff₀ hlogpos).mp h1'
    have h6 : 6 < (β / 2) * Real.log (n : ℝ) := by
      have := (div_lt_iff₀ hβ).mp h2'
      linarith
    linarith
  -- Fact B: eventually Real.exp (Real.sqrt (Real.log n)) + 1 ≤ n (take β = 1 above!)
  have hev_le_n : ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (Real.sqrt (Real.log (n : ℝ))) + 1 ≤ (n : ℝ) := by
    have hlt1 : ∀ᶠ n : ℕ in Filter.atTop,
        Real.sqrt (Real.log (n : ℝ)) / Real.log (n : ℝ) < 1 / 2 :=
      hratio.eventually (Iio_mem_nhds (by norm_num))
    have hlt2 : ∀ᶠ n : ℕ in Filter.atTop, 4 < Real.log (n : ℝ) :=
      h1.eventually_gt_atTop 4
    filter_upwards [hlt1, hlt2] with n h1' h2'
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    have hnpos : (0 : ℝ) < n := by
      by_contra hle; push_neg at hle
      have : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
      subst this; simp at h2'; linarith
    have hsq : Real.sqrt (Real.log (n : ℝ)) < Real.log (n : ℝ) / 2 := by
      have := (div_lt_iff₀ hlogpos).mp h1'; linarith
    have hexp_le : Real.exp (Real.sqrt (Real.log (n : ℝ))) ≤ Real.exp (Real.log (n : ℝ) / 2) :=
      Real.exp_le_exp.mpr hsq.le
    have hexp2 : Real.exp (Real.log (n : ℝ) / 2) + 1 ≤ Real.exp (Real.log (n : ℝ)) := by
      have hge2 : (2 : ℝ) ≤ Real.exp (Real.log (n : ℝ) / 2) := by
        have h1e : Real.log (n : ℝ) / 2 + 1 ≤ Real.exp (Real.log (n : ℝ) / 2) :=
          Real.add_one_le_exp _
        linarith
      have hsq_exp : Real.exp (Real.log (n : ℝ)) = Real.exp (Real.log (n : ℝ) / 2) * Real.exp (Real.log (n : ℝ) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsq_exp]
      nlinarith
    rw [Real.exp_log hnpos] at hexp2
    linarith
  -- Fact C: eventually (log n)^α ≤ exp(√(log n) / 2) / 2
  -- Proof: log(2 * (log n)^α) = log 2 + α * log(log n) ≤ √(log n) / 2!
  have hev_alpha : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log (n : ℝ)) ^ α ≤ Real.exp (Real.sqrt (Real.log (n : ℝ)) / 2) / 2 := by
    -- Since log t ≤ t for all t > 0:
    -- log(log n) = 2 * log(√(log n)) ≤ 2 * (√(log n) / C + log C)!
    -- Take C = 8 * α + 1: log(√(log n)) = log(√(log n) / C) + log C ≤ √(log n) / C + log C.
    let C : ℝ := 8 * α + 1
    have hCpos : 0 < C := by positivity
    have hbig : ∀ᶠ n : ℕ in Filter.atTop,
        4 * (Real.log 2 + 2 * α * Real.log C) < Real.sqrt (Real.log (n : ℝ)) :=
      hsqrt.eventually_gt_atTop _
    have hpos_ev : ∀ᶠ n : ℕ in Filter.atTop, 1 < Real.log (n : ℝ) :=
      h1.eventually_gt_atTop 1
    filter_upwards [hbig, hpos_ev] with n hbig' hpos'
    have hlogpos : 0 < Real.log (n : ℝ) := by linarith
    have hspos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlogpos
    have hlog_sq : Real.log (Real.log (n : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (n : ℝ))) := by
      have : Real.log (n : ℝ) = Real.sqrt (Real.log (n : ℝ)) ^ 2 := (Real.sq_sqrt hlogpos.le).symm
      conv_lhs => rw [this]
      rw [Real.log_pow]
      norm_num
    have hlog_le : Real.log (Real.sqrt (Real.log (n : ℝ))) ≤
        Real.sqrt (Real.log (n : ℝ)) / C + Real.log C := by
      have hdiv : Real.sqrt (Real.log (n : ℝ)) = (Real.sqrt (Real.log (n : ℝ)) / C) * C := by
        field_simp [hCpos.ne']
      conv_lhs => rw [hdiv]
      rw [Real.log_mul (div_pos hspos hCpos).ne' hCpos.ne']
      have h1le := Real.log_le_sub_one_of_pos (div_pos hspos hCpos)
      linarith
    have hbound_log : Real.log 2 + α * Real.log (Real.log (n : ℝ)) ≤
        Real.sqrt (Real.log (n : ℝ)) / 2 := by
      have h2αC : 2 * α / C ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hCpos (by norm_num)]
        dsimp only [C]; linarith
      have hmul : 2 * α * (Real.sqrt (Real.log (n : ℝ)) / C) ≤ Real.sqrt (Real.log (n : ℝ)) / 4 := by
        have : 2 * α * (Real.sqrt (Real.log (n : ℝ)) / C) = (2 * α / C) * Real.sqrt (Real.log (n : ℝ)) := by ring
        rw [this]
        nlinarith
      rw [hlog_sq]
      nlinarith
    have hexp := Real.exp_le_exp.mpr hbound_log
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      mul_comm α (Real.log (Real.log (n : ℝ))), ← Real.rpow_def_of_pos hlogpos] at hexp
    linarith
  have hev_N : ∀ᶠ n : ℕ in Filter.atTop, max N 3 ≤ n :=
    Filter.eventually_ge_atTop (max N 3)
  obtain ⟨n, hnN, hbeta, hlen, halpha⟩ :=
    (hev_N.and (hev_beta.and (hev_le_n.and hev_alpha))).exists
  refine ⟨n, hnN, ?_, ?_⟩
  · -- Show mVal n = ⌊exp(√(log n))⌋ + 1, so mVal n ≥ exp(√(log n))
    have hfl_le : Nat.floor (Real.exp (Real.sqrt (Real.log (n : ℝ)))) + 1 ≤ n := by
      have h1 : (Nat.floor (Real.exp (Real.sqrt (Real.log (n : ℝ)))) : ℝ) ≤
          Real.exp (Real.sqrt (Real.log (n : ℝ))) :=
        Nat.floor_le (Real.exp_nonneg _)
      have h2 : ((Nat.floor (Real.exp (Real.sqrt (Real.log (n : ℝ)))) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        push_cast; linarith
      exact_mod_cast h2
    have hm_eq : mVal n = Nat.floor (Real.exp (Real.sqrt (Real.log (n : ℝ)))) + 1 :=
      min_eq_right hfl_le
    have hm_ge : Real.exp (Real.sqrt (Real.log (n : ℝ))) ≤ (mVal n : ℝ) := by
      rw [hm_eq]; push_cast
      exact (Nat.lt_floor_add_one _).le
    have hsq_ge : Real.exp (Real.sqrt (Real.log (n : ℝ)) / 2) ≤ Real.sqrt (mVal n : ℝ) := by
      have hsq_eq : Real.exp (Real.sqrt (Real.log (n : ℝ)) / 2) =
          Real.sqrt (Real.exp (Real.sqrt (Real.log (n : ℝ)))) :=
        Real.exp_half _
      rw [hsq_eq]
      exact Real.sqrt_le_sqrt hm_ge
    linarith
  · -- Show ((n : ℝ) ^ β)⁻¹ < (8 * (mVal n : ℝ) ^ 2)⁻¹
    have hnpos : (0 : ℝ) < n := by
      have : 3 ≤ n := (le_max_right N 3).trans hnN
      positivity
    have hm_pos : (0 : ℝ) < mVal n := Nat.cast_pos.mpr (mVal_pos (by omega))
    have hm_le_exp : (mVal n : ℝ) ≤ 2 * Real.exp (Real.sqrt (Real.log (n : ℝ))) := by
      have hle1 : (mVal n : ℝ) ≤ (Nat.floor (Real.exp (Real.sqrt (Real.log (n : ℝ)))) + 1 : ℕ) := by
        exact_mod_cast min_le_right n _
      have hle2 : (Nat.floor (Real.exp (Real.sqrt (Real.log (n : ℝ)))) : ℝ) ≤
          Real.exp (Real.sqrt (Real.log (n : ℝ))) := Nat.floor_le (Real.exp_nonneg _)
      have h1e : (1 : ℝ) ≤ Real.exp (Real.sqrt (Real.log (n : ℝ))) :=
        Real.one_le_exp (Real.sqrt_nonneg _)
      push_cast at hle1
      linarith
    have h8m2 : 8 * (mVal n : ℝ) ^ 2 < (n : ℝ) ^ β := by
      have hsq : 8 * (mVal n : ℝ) ^ 2 ≤ 32 * Real.exp (2 * Real.sqrt (Real.log (n : ℝ))) := by
        have h1 : (mVal n : ℝ) ^ 2 ≤ (2 * Real.exp (Real.sqrt (Real.log (n : ℝ)))) ^ 2 :=
          pow_le_pow_left₀ hm_pos.le hm_le_exp 2
        have h2 : (2 * Real.exp (Real.sqrt (Real.log (n : ℝ)))) ^ 2 =
            4 * Real.exp (2 * Real.sqrt (Real.log (n : ℝ))) := by
          rw [mul_pow, ← Real.exp_nat_mul]; norm_num
        linarith
      have h32 : (32 : ℝ) < Real.exp 6 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ); linarith
        have hpow : (2 : ℝ) ^ 6 ≤ Real.exp 6 := by
          rw [show (6 : ℝ) = (6 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) h2e 6
        norm_num at hpow; linarith
      have hlt_exp : 32 * Real.exp (2 * Real.sqrt (Real.log (n : ℝ))) <
          Real.exp (β * Real.log (n : ℝ)) := by
        calc 32 * Real.exp (2 * Real.sqrt (Real.log (n : ℝ)))
            < Real.exp 6 * Real.exp (2 * Real.sqrt (Real.log (n : ℝ))) :=
              mul_lt_mul_of_pos_right h32 (Real.exp_pos _)
          _ = Real.exp (2 * Real.sqrt (Real.log (n : ℝ)) + 6) := by
              rw [← Real.exp_add, add_comm]
          _ < Real.exp (β * Real.log (n : ℝ)) := Real.exp_lt_exp.mpr hbeta
      rw [Real.rpow_def_of_pos hnpos, mul_comm (Real.log (n : ℝ)) β]
      exact lt_of_le_of_lt hsq hlt_exp
    exact inv_strictAnti₀ (by positivity) h8m2

end MO180445Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180445.main) := by
  intro hmain
  obtain ⟨α, β, hα, hβ, N, hN⟩ := hmain MO180445Disproof.xFam MO180445Disproof.xFam_norm_sq_sum
  obtain ⟨n, hn, halpha, hbeta⟩ := MO180445Disproof.exists_large_n α β hα hβ N
  have hn_pos : 0 < n := by have : 3 ≤ n := (le_max_right N 3).trans hn; omega
  have hbound := hN n ((le_max_left N 3).trans hn)
  have hsub : Set.Icc (0 : ℝ) (8 * (MO180445Disproof.mVal n : ℝ) ^ 2)⁻¹ ⊆
      {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ (Real.log (n : ℝ)) ^ α ≤ ‖chirp (MO180445Disproof.xFam n) u‖} := by
    intro u hu
    have hm1 : (1 : ℝ) ≤ (MO180445Disproof.mVal n : ℝ) := by
      exact_mod_cast MO180445Disproof.mVal_pos hn_pos
    have hinv_le1 : (8 * (MO180445Disproof.mVal n : ℝ) ^ 2)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      nlinarith
    exact ⟨⟨hu.1, hu.2.trans hinv_le1⟩,
      halpha.trans (MO180445Disproof.chirp_xFam_lower hn_pos hu.1 hu.2)⟩
  have hvol_le : ENNReal.ofReal (8 * (MO180445Disproof.mVal n : ℝ) ^ 2)⁻¹ ≤
      ENNReal.ofReal (((n : ℝ) ^ β)⁻¹) := by
    calc ENNReal.ofReal (8 * (MO180445Disproof.mVal n : ℝ) ^ 2)⁻¹
        = volume (Set.Icc (0 : ℝ) (8 * (MO180445Disproof.mVal n : ℝ) ^ 2)⁻¹) := by
          rw [Real.volume_Icc, sub_zero]
      _ ≤ volume {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧
            (Real.log (n : ℝ)) ^ α ≤ ‖chirp (MO180445Disproof.xFam n) u‖} :=
          measure_mono hsub
      _ ≤ ENNReal.ofReal (((n : ℝ) ^ β)⁻¹) := hbound
  have hreal_le : (8 * (MO180445Disproof.mVal n : ℝ) ^ 2)⁻¹ ≤ ((n : ℝ) ^ β)⁻¹ :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
  linarith
