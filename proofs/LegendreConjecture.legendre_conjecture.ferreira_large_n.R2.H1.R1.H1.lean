import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R2_H1_R1

-- Credit: @Cameron64
/- The convolution with the truncated Möbius function leaves
a sum over pairs of large factors. After switching the order of
summation we can discard higher powers in the second factor.
-/

namespace LegendreWeighted
open Finset

def block (n p : ℕ) := Ioc (n^2 / p) ((n^2 + n) / p)

end LegendreWeighted

/-! Vaughan's identity for two independent truncation parameters.
Products of arithmetic functions in this file are Dirichlet convolutions. -/

namespace LegendreVaughan

open ArithmeticFunction
open scoped ArithmeticFunction zeta Moebius

private noncomputable def low (f : ArithmeticFunction ℝ) (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ≤ k then f d else 0, by simp⟩

private noncomputable def high (f : ArithmeticFunction ℝ) (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if k < d then f d else 0, by simp⟩

noncomputable def μ_lo (U : ℕ) : ArithmeticFunction ℝ := low μ U
noncomputable def μ_hi (U : ℕ) : ArithmeticFunction ℝ := high μ U
noncomputable def L_lo (V : ℕ) : ArithmeticFunction ℝ := low Λ V
noncomputable def L_hi (V : ℕ) : ArithmeticFunction ℝ := high Λ V

@[simp] theorem mu_lo_apply (U d : ℕ) :
    μ_lo U d = if d ≤ U then (ArithmeticFunction.moebius d : ℝ) else 0 := rfl
@[simp] theorem mu_hi_apply (U d : ℕ) :
    μ_hi U d = if U < d then (ArithmeticFunction.moebius d : ℝ) else 0 := rfl
@[simp] theorem L_lo_apply (V d : ℕ) :
    L_lo V d = if d ≤ V then Λ d else 0 := rfl
@[simp] theorem L_hi_apply (V d : ℕ) :
    L_hi V d = if V < d then Λ d else 0 := rfl

theorem mu_parts (U : ℕ) : μ_lo U + μ_hi U = (μ : ArithmeticFunction ℝ) := by
  ext d
  by_cases h : d ≤ U <;> simp [h]

theorem L_parts (V : ℕ) : L_lo V + L_hi V = Λ := by
  ext d
  by_cases h : d ≤ V <;> simp [h]

theorem mu_hi_zeta (U : ℕ) : μ_hi U * ζ = 1 - μ_lo U * ζ := by
  have h : μ_lo U * ζ + μ_hi U * ζ = 1 := by
    rw [← add_mul, mu_parts, ArithmeticFunction.coe_moebius_mul_coe_zeta]
  linear_combination h

/-- Exact decomposition of the von Mangoldt function into two type-I terms,
a lower truncation and the remaining convolution with both cutoffs. -/
theorem vaughan (U V : ℕ) :
    Λ = μ_lo U * ArithmeticFunction.log - μ_lo U * L_lo V * ζ + L_lo V +
        (μ_hi U * ζ) * L_hi V := by
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta, ← L_parts V, mu_hi_zeta]
  ring

theorem vaughan_apply_of_lt (U : ℕ) {V q : ℕ} (hq : V < q) :
    Λ q = (μ_lo U * ArithmeticFunction.log) q - (μ_lo U * L_lo V * ζ) q +
        ((μ_hi U * ζ) * L_hi V) q := by
  have h := DFunLike.congr_fun (vaughan U V) q
  change Λ q = (μ_lo U * ArithmeticFunction.log) q - (μ_lo U * L_lo V * ζ) q +
    L_lo V q + ((μ_hi U * ζ) * L_hi V) q at h
  simpa only [L_lo_apply, if_neg (Nat.not_le_of_gt hq), add_zero] using h

theorem mu_hi_zeta_zero_of_le {U a : ℕ} (ha : a ≤ U) : (μ_hi U * ζ) a = 0 := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨hdvd, han⟩ := Nat.mem_divisors.mp hd
  have hdu := (Nat.le_of_dvd (Nat.pos_of_ne_zero han) hdvd).trans ha
  simp [Nat.not_lt.mpr hdu]

theorem mu_hi_zeta_eq_neg_low {U a : ℕ} (hU : 1 ≤ U) (ha : U < a) :
    (μ_hi U * ζ) a = -(μ_lo U * ζ) a := by
  rw [mu_hi_zeta]
  change (1 : ArithmeticFunction ℝ) a - (μ_lo U * ζ) a = _
  rw [ArithmeticFunction.one_apply_ne (by omega : a ≠ 1), zero_sub]

theorem generalized_vaughan_apply (k : ArithmeticFunction ℝ) (V q : ℕ) (h : V < q) :
    Λ q = (k * ArithmeticFunction.log) q - (k * L_lo V * ζ) q +
      ((1 - k * ζ) * L_hi V) q := by
  have he : Λ = k * ArithmeticFunction.log - k * L_lo V * ζ + L_lo V +
        (1 - k * ζ) * L_hi V := by
    rw [← ArithmeticFunction.vonMangoldt_mul_zeta, ← L_parts V]
    ring
  have heq := DFunLike.congr_fun he q
  change Λ q = (k * ArithmeticFunction.log) q - (k * L_lo V * ζ) q + L_lo V q +
    ((1 - k * ζ) * L_hi V) q at heq
  simpa only [L_lo_apply, if_neg (Nat.not_le_of_gt h), add_zero] using heq

theorem correction_zero (k : ArithmeticFunction ℝ) (U a : ℕ)
    (hk : ∀ d ≤ U, k d = μ_lo U d) (ha : a ≤ U) : (1 - k * ζ) a = 0 := by
  have he : (k * ζ) a = (μ_lo U * ζ) a := by
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_mul_zeta_apply]
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hdvd, han⟩ := Nat.mem_divisors.mp hd
    exact hk d ((Nat.le_of_dvd (Nat.pos_of_ne_zero han) hdvd).trans ha)
  change (1 : ArithmeticFunction ℝ) a - (k * ζ) a = 0
  rw [he]
  change (1 - μ_lo U * ζ) a = 0
  rw [← mu_hi_zeta]
  exact mu_hi_zeta_zero_of_le ha

end LegendreVaughan

/-! The large-factor convolution in Vaughan's identity, restricted to its support. -/

namespace LegendreVaughan

open ArithmeticFunction Finset
open scoped ArithmeticFunction zeta

theorem correction_filtered (k : ArithmeticFunction ℝ) (U V q : ℕ)
    (hk : ∀ d ≤ U, k d = μ_lo U d) :
    ((1 - k * ζ) * L_hi V) q =
      ∑ ab ∈ q.divisorsAntidiagonal.filter
        (fun ab => U < ab.1 ∧ V < ab.2 ∧ IsPrimePow ab.2),
        (1 - k * ζ) ab.1 * Λ ab.2 := by
  rw [ArithmeticFunction.mul_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ab _
  by_cases ha : U < ab.1
  · by_cases hb : V < ab.2
    · by_cases hp : IsPrimePow ab.2
      · simp only [ha, hb, hp, L_hi_apply, if_true, and_self]
      · have hzero : Λ ab.2 = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp
        simp only [ha, hb, hp, hzero, L_hi_apply, if_true, if_false, and_false, mul_zero]
    · simp only [ha, hb, L_hi_apply, if_false, false_and, and_false, mul_zero]
  · have hzero := correction_zero k U ab.1 hk (Nat.le_of_not_gt ha)
    simp only [ha, hzero, zero_mul, false_and, if_false]

theorem correction_summand (k : ArithmeticFunction ℝ) {U a b : ℕ}
    (hU : 1 ≤ U) (ha : U < a) :
    (1 - k * ζ) a * Λ b = -(∑ d ∈ a.divisors, k d) * Λ b := by
  change ((1 : ArithmeticFunction ℝ) a - (k * ζ) a) * Λ b = _
  rw [ArithmeticFunction.one_apply_ne (by omega : a ≠ 1),
    ArithmeticFunction.coe_mul_zeta_apply, zero_sub]

theorem correction_filtered_divisors (k : ArithmeticFunction ℝ) (U V q : ℕ)
    (hU : 1 ≤ U) (hk : ∀ d ≤ U, k d = μ_lo U d) :
    ((1 - k * ζ) * L_hi V) q =
      ∑ ab ∈ q.divisorsAntidiagonal.filter
        (fun ab => U < ab.1 ∧ V < ab.2 ∧ IsPrimePow ab.2),
        -(∑ d ∈ ab.1.divisors, k d) * Λ ab.2 := by
  rw [correction_filtered k U V q hk]
  exact Finset.sum_congr rfl (fun ab hab => correction_summand k hU (Finset.mem_filter.mp hab).2.1)

end LegendreVaughan

namespace LegendreVaughan
open LegendreWeighted Finset Filter ArithmeticFunction
open scoped ArithmeticFunction zeta

/-- Exact dilation including both integer divisions, for arbitrary finite support. -/
theorem convolution_window (n p : ℕ) (S : Finset ℕ) (hS : ∀ d ∈ S, 0 < d)
    (f g : ArithmeticFunction ℝ) (hf : ∀ d ∉ S, f d = 0) :
    ∑ q ∈ block n p, (f*g) q =
      ∑ d ∈ S, f d * ∑ j ∈ block n (p*d), g j := by
  have hw (q : ℕ) (hq : q ∈ block n p) :
      (f*g) q = ∑ d ∈ S, if d ∣ q then f d * g (q/d) else 0 := by
    have hq0 : q ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hq).1).ne'
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun i j => f i * g j),
      ← Finset.sum_filter]
    symm
    refine sum_subset (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hq0⟩) ?_
    intro d hd hd'
    have hn : d ∉ S := fun h => hd' (mem_filter.mpr ⟨h,(Nat.mem_divisors.mp hd).1⟩)
    rw [hf _ hn, zero_mul]
  rw [sum_congr rfl hw, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have pos := hS d hd
  rw [← sum_filter, mul_sum]
  symm
  unfold block
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  apply sum_nbij' (fun j => j*d) (fun q => q/d)
  · intro j hj
    obtain ⟨lo, hi⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul pos).mp lo,
      (Nat.le_div_iff_mul_le pos).mp hi⟩, dvd_mul_left d j⟩
  · intro q hq
    obtain ⟨h, hdvd⟩ := mem_filter.mp hq
    obtain ⟨lo, hi⟩ := mem_Ioc.mp h
    have eq := Nat.div_mul_cancel hdvd
    exact mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul pos).mpr (by rwa [eq]),
      (Nat.le_div_iff_mul_le pos).mpr (by rwa [eq])⟩
  · exact fun j _ => Nat.mul_div_cancel j pos
  · exact fun q hq => Nat.div_mul_cancel (mem_filter.mp hq).2
  · intro j _
    simp only [Nat.mul_div_cancel j pos]

theorem truncation_window (n p V : ℕ) :
    ∑ q ∈ block n p, (L_lo V * ζ) q =
      ∑ b ∈ Icc 1 V, Λ b * ((block n (p*b)).card : ℝ) := by
  have hf : ∀ d ∉ Icc 1 V, L_lo V d = 0 := by
    intro d hd
    by_cases h : d = 0
    · simp [h]
    · simp [mem_Icc] at hd
      simp [not_le.mpr (hd (by omega))]
  rw [convolution_window n p _ (fun d hd => (mem_Icc.mp hd).1) _ _ hf]
  refine sum_congr rfl fun b hb => ?_
  rw [L_lo_apply, if_pos (mem_Icc.mp hb).2]
  congr 1
  calc
    _ = ∑ _j ∈ block n (p*b), (1:ℝ) := by
      refine sum_congr rfl fun j hj => ?_
      have h : j ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hj).1).ne'
      simp [ArithmeticFunction.natCoe_apply, zeta_apply_ne h]
    _ = _ := by simp

end LegendreVaughan

namespace LegendreDirect

open LegendreWeighted Finset

noncomputable def F (n d : ℕ) : ℝ :=
  ((block n d).card : ℝ) - (n : ℝ) / d

noncomputable def G (n d : ℕ) : ℝ :=
  (∑ j ∈ block n d, Real.log j) -
    (n : ℝ) / d * (Real.log ((n : ℝ)^2) - Real.log d)

private theorem quotient_bounds (x d : ℕ) (hd : 0 < d) :
    ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / d ∧
    (x : ℝ) / d ≤ ((x / d : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, (div_le_iff₀ (by exact_mod_cast hd : 0 < (d : ℝ))).2 ?_⟩
  exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self (x / d))).le

theorem abs_F_le (n d : ℕ) (_hn : 1 ≤ n) (hd : 1 ≤ d) : |F n d| ≤ 1 := by
  have h := quotient_bounds (n^2+n) d hd
  have h' := quotient_bounds (n^2) d hd
  have hle : n^2 / d ≤ (n^2+n) / d := Nat.div_le_div_right (by omega)
  unfold F block
  rw [Nat.card_Ioc, Nat.cast_sub hle]
  push_cast at h h'
  rw [add_div] at h
  exact abs_le.mpr ⟨by linarith [h.2, h'.1], by linarith [h.1, h'.2]⟩

theorem abs_G_le (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) (hD : d ≤ n^2) :
    |G n d| ≤ 2 * Real.log n + 2 := by
  let L := Real.log ((n : ℝ)^2) - Real.log d
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn0 : 0 < (n : ℝ) := by linarith
  have hd0 : 0 < (d : ℝ) := by linarith
  have hL : 0 ≤ L := sub_nonneg.mpr (Real.log_le_log hd0 (by exact_mod_cast hD))
  have hL' : L ≤ 2 * Real.log n := by
    dsimp [L]
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_nonneg hd1]
  have hlog (j : ℕ) (hj : j ∈ block n d) :
      L ≤ Real.log j ∧ Real.log j ≤ L + 1 / n := by
    obtain ⟨lo, hi⟩ := mem_Ioc.mp hj
    have hj0 : 0 < (j : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) lo)
    have hlo : (n : ℝ)^2 / d ≤ j := (div_le_iff₀ hd0).2
      (by exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp lo).le)
    have hhi : (j : ℝ) ≤ ((n : ℝ)^2 + n) / d := (le_div_iff₀ hd0).2
      (by exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hi)
    have hl := Real.log_le_log (by positivity) hlo
    have hu := Real.log_le_log hj0 hhi
    have ht : 0 < 1 + 1 / (n : ℝ) := by positivity
    have hfac : (n : ℝ)^2 + n = (n : ℝ)^2 * (1 + 1 / n) := by field_simp
    rw [Real.log_div (by positivity) hd0.ne'] at hl
    rw [hfac, Real.log_div (by positivity) hd0.ne', Real.log_mul (by positivity) ht.ne'] at hu
    exact ⟨hl, by dsimp [L]; linarith [Real.log_le_sub_one_of_pos ht]⟩
  have hlo : ((block n d).card : ℝ) * L ≤ ∑ j ∈ block n d, Real.log j := by
    simpa using sum_le_sum (fun j hj => (hlog j hj).1)
  have hhi : (∑ j ∈ block n d, Real.log j) ≤ ((block n d).card : ℝ) * (L + 1 / n) := by
    simpa [mul_add] using sum_le_sum (fun j hj => (hlog j hj).2)
  obtain ⟨hF, hF'⟩ := abs_le.mp (abs_F_le n d hn hd)
  unfold F at hF hF'
  have hdiv : (n : ℝ) / d ≤ n := (div_le_iff₀ hd0).2 (by nlinarith)
  have hcard : ((block n d).card : ℝ) * (1 / n) ≤ 2 := by
    rw [mul_one_div, div_le_iff₀ hn0]
    linarith
  have hneg := mul_le_mul_of_nonneg_right hF hL
  have hpos := mul_le_mul_of_nonneg_right hF' hL
  change |(∑ j ∈ block n d, Real.log j) - (n : ℝ) / d * L| ≤ _
  rw [mul_add] at hhi
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end LegendreDirect

namespace LegendreDirect
open LegendreWeighted LegendreVaughan ArithmeticFunction Finset Filter
open scoped ArithmeticFunction zeta Topology

noncomputable def cut (n : ℕ) := ⌊(n:ℝ)^(2/5:ℝ)⌋₊

theorem cut_le (n : ℕ) : (cut n : ℝ) ≤ (n:ℝ)^(2/5:ℝ) :=
  Nat.floor_le (by positivity)

theorem cut_bounds (n : ℕ) (hn : 1 ≤ n) : 1 ≤ cut n ∧ cut n ≤ n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨Nat.le_floor (by simpa using Real.one_le_rpow h (by norm_num : (0:ℝ) ≤ 2/5)), ?_⟩
  have he := Real.rpow_le_rpow_of_exponent_le h (by norm_num : (2/5:ℝ) ≤ 1)
  rw [Real.rpow_one] at he
  exact_mod_cast (cut_le n).trans he

theorem log_eventually : ∀ᶠ n : ℕ in atTop,
    Real.log n + 1 ≤ (n:ℝ)^(1/30:ℝ) := by
  have hr := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/30 by norm_num)).bound
    (show (0:ℝ)<1/2 by norm_num)
  have hs : ∀ᶠ n : ℕ in atTop, ‖Real.log (n:ℝ)‖ ≤
      (1/2:ℝ) * ‖(n:ℝ)^(1/30:ℝ)‖ := tendsto_natCast_atTop_atTop.eventually hr
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/30:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/30 : ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [hs, ht.eventually_ge_atTop 2] with n hn h2
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hn
  linarith [le_abs_self (Real.log n)]

end LegendreDirect

namespace LegendreDirect
open Filter Finset

-- Credit: @yuka30240
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f52d550c3075b4e38624fc69d743235682d3ccf/reductions/Erdos1109.erdos_1109.variants.konyagin_upper.R2.lean (via LTS Wiki)
private theorem succ_le_geometric (r : ℝ) (hr : 1 < r) (a : ℕ) :
    (a : ℝ) + 1 ≤ (1 + (r - 1)⁻¹) * r ^ a := by
  have h₁ := a.cast_le_pow_div_sub hr
  have h₂ : (1 : ℝ) ≤ r ^ a := one_le_pow₀ hr.le
  calc
    (a : ℝ) + 1 ≤ r ^ a / (r - 1) + r ^ a := add_le_add h₁ h₂
    _ = (1 + (r - 1)⁻¹) * r ^ a := by ring

theorem divisors_card_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let r : ℝ := (2 : ℝ) ^ ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  let c : ℝ := 1 + (r - 1)⁻¹
  have hc : 1 ≤ c := by
    have hh : 0 ≤ (r - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr.le)
    dsimp [c]
    linarith
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have ht : Tendsto (fun p : ℕ => (p : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨c ^ N, pow_pos hc0 _, ?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow hε.ne']
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < N
    · rw [if_pos hsmall]
      exact (succ_le_geometric r hr _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hε.le) _)
        hc0.le)
    · rw [if_neg hsmall, one_mul]
      have hh : (n.factorization p : ℝ) + 1 ≤ (2 : ℝ) ^ n.factorization p := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n.factorization p))
      exact hh.trans (pow_le_pow_left₀ (by norm_num) (hN p (Nat.le_of_not_gt hsmall)) _)
  have hconstant : (∏ p ∈ n.primeFactors, if p < N then c else 1) ≤ c ^ N := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
    apply pow_le_pow_right₀ hc
    exact (Finset.card_le_card (show n.primeFactors.filter (fun p => p < N) ⊆
      Finset.range N from fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans
        (by rw [Finset.card_range])
  have hpowers : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) =
      (n : ℝ) ^ ε := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) ε,
      mul_comm ε, Real.rpow_natCast_mul (Nat.cast_nonneg _) _ ε]
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn]
      push_cast
      rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p :=
      Finset.prod_le_prod (fun p _ => by positivity) hfactor
    _ = (∏ p ∈ n.primeFactors, if p < N then c else 1) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hpowers]
    _ ≤ c ^ N * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hconstant (by positivity)
end LegendreDirect

namespace LegendreDirect
open LegendreWeighted LegendreVaughan Finset ArithmeticFunction Filter
open scoped ArithmeticFunction

def topFactor (n U : ℕ) := (n^2+n)/(U+1)

noncomputable def columnSum (n U : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ b ∈ P, Λ b * ∑ a ∈ (block n b).filter (fun a => U < a), w a

end LegendreDirect

namespace LegendreDirect

open ArithmeticFunction Finset
open scoped ArithmeticFunction

/-- Chebyshev's square-root bound on the mass of proper prime powers. -/
theorem proper_power_prefix :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ,
      (∑ b ∈ (Ioc 0 M).filter (fun b => ¬ b.Prime), Λ b) ≤ C * Real.sqrt M := by
  obtain ⟨A, hA⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max A 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun M => ?_⟩
  have h := hA (M : ℝ)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

private theorem sqrt_four_mul (V : ℕ) :
    Real.sqrt ((4*V : ℕ) : ℝ) = 2 * Real.sqrt V := by
  push_cast
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num

private theorem proper_power_block {C : ℝ}
    (hC : ∀ M : ℕ, (∑ b ∈ (Ioc 0 M).filter (fun b => ¬ b.Prime), Λ b) ≤ C * Real.sqrt M)
    {V M : ℕ} (hV : 1 ≤ V) (hM : M ≤ 4*V) :
    (∑ b ∈ (Ioc V M).filter (fun b => ¬ b.Prime), Λ b / (b:ℝ)) ≤
      2*C / Real.sqrt V := by
  have hVp : (0:ℝ) < V := by exact_mod_cast (show 0 < V by omega)
  have hs : (Ioc V M).filter (fun b => ¬ b.Prime) ⊆
      (Ioc 0 (4*V)).filter (fun b => ¬ b.Prime) := by
    intro b hb
    obtain ⟨hbd, hbp⟩ := mem_filter.mp hb
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hbd
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hhi.trans hM⟩, hbp⟩
  calc
    _ ≤ ∑ b ∈ (Ioc V M).filter (fun b => ¬ b.Prime), Λ b / (V:ℝ) := by
      refine sum_le_sum fun b hb => ?_
      have hbd := (mem_Ioc.mp (mem_filter.mp hb).1).1
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg hVp (by exact_mod_cast hbd.le)
    _ ≤ (∑ b ∈ (Ioc 0 (4*V)).filter (fun b => ¬ b.Prime), Λ b) / (V:ℝ) := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => vonMangoldt_nonneg)) hVp.le
    _ ≤ C * Real.sqrt ((4*V : ℕ) : ℝ) / V := div_le_div_of_nonneg_right (hC _) hVp.le
    _ = _ := by
      rw [sqrt_four_mul]
      apply (div_eq_div_iff hVp.ne' (Real.sqrt_pos.mpr hVp).ne').mpr
      linear_combination (2*C) * (Real.sq_sqrt hVp.le)

private theorem proper_power_tail_of_prefix {C : ℝ} (hCp : 0 < C)
    (hC : ∀ M : ℕ, (∑ b ∈ (Ioc 0 M).filter (fun b => ¬ b.Prime), Λ b) ≤ C * Real.sqrt M)
    (V M : ℕ) (hV : 1 ≤ V) :
    (∑ b ∈ (Ioc V M).filter (fun b => ¬ b.Prime), Λ b / (b:ℝ)) ≤
      4*C / Real.sqrt V := by
  by_cases hM : M ≤ 4*V
  · refine (proper_power_block hC hV hM).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · have hV4 : V ≤ 4*V := by omega
    have h4M : 4*V ≤ M := by omega
    have hsmall := proper_power_block hC hV (le_refl (4*V))
    have hlarge := proper_power_tail_of_prefix hCp hC (4*V) M (by omega)
    rw [← Ioc_union_Ioc_eq_Ioc hV4 h4M, filter_union, sum_union
      (disjoint_filter_filter (Ioc_disjoint_Ioc_of_le (le_refl (4*V))))]
    apply (add_le_add hsmall hlarge).trans
    rw [sqrt_four_mul]
    have hv : (0:ℝ) < V := by exact_mod_cast (show 0<V by omega)
    have hsv := Real.sqrt_pos.mpr hv
    field_simp
    linarith
termination_by M - V
decreasing_by omega

/-- A finite reciprocal tail bound, uniform in both endpoints with positive lower endpoint. -/
theorem proper_power_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ V M : ℕ, 1 ≤ V →
      (∑ b ∈ (Ioc V M).filter (fun b => ¬ b.Prime), Λ b / (b:ℝ)) ≤
        C / Real.sqrt V := by
  obtain ⟨A, hA, hpre⟩ := proper_power_prefix
  exact ⟨4*A, by positivity, proper_power_tail_of_prefix hA hpre⟩

/-- Both inequalities with one absolute positive constant. -/
theorem proper_power_bounds :
    ∃ C : ℝ, 0 < C ∧
      (∀ M : ℕ, (∑ b ∈ (Ioc 0 M).filter (fun b => ¬ b.Prime), Λ b) ≤ C * Real.sqrt M) ∧
      (∀ V M : ℕ, 1 ≤ V →
        (∑ b ∈ (Ioc V M).filter (fun b => ¬ b.Prime), Λ b / (b:ℝ)) ≤
          C / Real.sqrt V) := by
  obtain ⟨A, hA, hpre⟩ := proper_power_prefix
  exact ⟨4*A, by positivity,
    fun M => (hpre M).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)),
    proper_power_tail_of_prefix hA hpre⟩

end LegendreDirect

namespace LegendreDirect
open LegendreWeighted LegendreVaughan Finset ArithmeticFunction Filter
open scoped ArithmeticFunction

theorem factor_sizes (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ) / Real.sqrt (cut n) ≤ 2 * (n:ℝ)^(4/5:ℝ) ∧
    Real.sqrt (topFactor n (cut n)) ≤ 2 * (n:ℝ)^(4/5:ℝ) := by
  have hnp : (0:ℝ) < n := by positivity
  have hu := (cut_bounds n hn).1
  have hv : (n:ℝ)^(2/5:ℝ) ≤ (cut n:ℝ)+1 :=
    (Nat.lt_floor_add_one _).le
  have hu' : (1:ℝ) ≤ cut n := by exact_mod_cast hu
  constructor
  · have hs : (n:ℝ)^(1/5:ℝ) ≤ 2 * Real.sqrt (cut n) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [← Real.rpow_mul_natCast hnp.le, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      norm_num
      linarith
    rw [div_le_iff₀ (by positivity : 0 < Real.sqrt (cut n))]
    have hh := mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ (n:ℝ)^(4/5:ℝ))
    rw [← Real.rpow_add hnp, show (4/5:ℝ) + 1/5 = 1 by norm_num,Real.rpow_one] at hh
    linarith
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (n:ℝ)^(2/5:ℝ))
    have hq : (topFactor n (cut n):ℝ) * ((cut n:ℝ)+1) ≤ (n:ℝ)^2 + n := by
      exact_mod_cast Nat.div_mul_le_self (n^2+n) (cut n+1)
    have hlt := (mul_le_mul_of_nonneg_left hv
      (Nat.cast_nonneg (topFactor n (cut n)) : (0:ℝ) ≤ _)).trans hq
    rw [mul_pow, mul_assoc, ← Real.rpow_mul_natCast hnp.le, ← Real.rpow_add hnp]
    norm_num
    nlinarith [show (1:ℝ) ≤ n by exact_mod_cast hn]

end LegendreDirect

namespace LegendrePlain
open LegendreWeighted LegendreVaughan ArithmeticFunction Finset Filter
open LegendreDirect (F G abs_F_le abs_G_le)
open scoped ArithmeticFunction zeta

noncomputable def mainError (n U V : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 U, μ_lo U d * (G n d -
    ∑ b ∈ Icc 1 V, Λ b * F n (d*b))

noncomputable def bilinear (n U V : ℕ) : ℝ :=
  ∑ q ∈ block n 1, ∑ ab ∈ q.divisorsAntidiagonal.filter
      (fun ab => U < ab.1 ∧ V < ab.2 ∧ IsPrimePow ab.2),
      (∑ d ∈ ab.1.divisors, μ_lo U d) * Λ ab.2

noncomputable def center (n U V : ℕ) : ℝ :=
  (n : ℝ) * ∑ d ∈ Icc 1 U, μ_lo U d / (d : ℝ) *
    (Real.log ((n : ℝ)^2) - Real.log d - ∑ b ∈ Icc 1 V, Λ b / (b : ℝ))

theorem direct_center (n U V : ℕ) :
    (∑ q ∈ block n 1, ((μ_lo U * ArithmeticFunction.log) q -
      (μ_lo U * L_lo V * ζ) q)) - center n U V = mainError n U V := by
  have hpos : ∀ d ∈ Icc 1 U, 0 < d := fun _ hd => (mem_Icc.mp hd).1
  have hoff (d : ℕ) (hd : d ∉ Icc 1 U) : μ_lo U d = 0 := by
    by_cases hz : d = 0
    · simp [hz]
    · have h : ¬ d ≤ U := fun h => hd (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hz, h⟩)
      simp [h]
  unfold mainError
  rw [sum_sub_distrib,
    convolution_window n (1:ℕ) _ hpos _ _ hoff,
    mul_assoc (μ_lo U) (L_lo V),
    convolution_window n (1:ℕ) _ hpos _ _ hoff]
  simp_rw [ArithmeticFunction.log_apply, truncation_window, one_mul]
  let x := Real.log ((n:ℝ)^2)
  let c := ∑ b ∈ Icc 1 V, Λ b / b
  have hsub (d : ℕ) :
      (∑ b ∈ Icc 1 V, Λ b * F n (d*b)) =
        (∑ b ∈ Icc 1 V, Λ b * ((block n (d*b)).card : ℝ)) -
        (n:ℝ) / d * c := by
    unfold F c
    simp_rw [mul_sub]
    rw [sum_sub_distrib, mul_sum]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    rw [Nat.cast_mul d]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hmain : (∑ d ∈ Icc 1 U,
      μ_lo U d * ((n:ℝ) / d * (x - Real.log d - c))) = center n U V := by
    calc
      _ = (n:ℝ) * ∑ d ∈ Icc 1 U, μ_lo U d / (d:ℝ) * (x - Real.log d - c) := by
        rw [mul_sum]
        refine sum_congr rfl fun d _ => ?_
        simp only [div_eq_mul_inv]
        ring
      _ = _ := rfl
  have hlocal (d : ℕ) :
      μ_lo U d * (G n d - ∑ b ∈ Icc 1 V, Λ b * F n (d*b)) =
        μ_lo U d * (∑ j ∈ block n d, Real.log j) -
        μ_lo U d * (∑ b ∈ Icc 1 V, Λ b * ((block n (d*b)).card : ℝ)) -
        μ_lo U d * ((n:ℝ) / d * (x - Real.log d - c)) := by
    rw [hsub]
    unfold G x
    ring
  simp_rw [hlocal]
  rw [sum_sub_distrib, sum_sub_distrib, hmain]

theorem direct_identity (n U V : ℕ) (hu : 1 ≤ U) (hv : V ≤ n) :
    (∑ q ∈ block n 1, Λ q) + bilinear n U V = center n U V + mainError n U V := by
  have hQ (q : ℕ) (hq : q ∈ block n 1) :
      Λ q + (∑ ab ∈ q.divisorsAntidiagonal.filter
        (fun ab => U < ab.1 ∧ V < ab.2 ∧ IsPrimePow ab.2),
        (∑ d ∈ ab.1.divisors, μ_lo U d) * Λ ab.2) =
      (μ_lo U * ArithmeticFunction.log) q - (μ_lo U * L_lo V * ζ) q := by
    have hlo := (mem_Ioc.mp hq).1
    rw [Nat.div_one] at hlo
    have hvq : V < q := lt_of_le_of_lt (hv.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)) hlo
    rw [generalized_vaughan_apply (μ_lo U) V q hvq,
      correction_filtered_divisors _ U V q hu (fun _ _ => rfl)]
    simp only [neg_mul, sum_neg_distrib]
    ring
  unfold bilinear
  rw [← sum_add_distrib, sum_congr rfl hQ]
  linarith [direct_center n U V]

theorem mainError_le (n U V : ℕ) (hn : 4 ≤ n) (hu : 1 ≤ U) (hun : U ≤ n)
    (hv : 1 ≤ V) (hvn : V ≤ n) :
    |mainError n U V| ≤ 3 * U * V * (Real.log n + 1) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hu.trans hun
  have hv' : (1:ℝ) ≤ V := by exact_mod_cast hv
  have hl := Real.log_nonneg hn'
  have hmass : (∑ d ∈ Icc 1 U, |μ_lo U d|) ≤ (U : ℝ) := by
    calc
      _ ≤ ∑ _d ∈ Icc 1 U, (1 : ℝ) := by
        refine sum_le_sum fun d hd => ?_
        rw [mu_lo_apply, if_pos (mem_Icc.mp hd).2]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      _ = _ := by simp
  have hpiece (d : ℕ) (hd : d ∈ Icc 1 U) :
      |G n d - ∑ b ∈ Icc 1 V, Λ b * F n (d*b)| ≤ 3 * V * (Real.log n + 1) := by
    have hdp : 0 < d := (mem_Icc.mp hd).1
    have hd' : d ≤ n^2 := ((mem_Icc.mp hd).2.trans hun).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) n)
    have hsum : |∑ b ∈ Icc 1 V, Λ b * F n (d*b)| ≤ (V:ℝ)*Real.log n := by
      calc
        _ ≤ ∑ b ∈ Icc 1 V, |Λ b * F n (d*b)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ Icc 1 V, Real.log n := by
          refine sum_le_sum fun b hb => ?_
          obtain ⟨hbp,hbv⟩ := mem_Icc.mp hb
          have hΛ : 0 ≤ Λ b := vonMangoldt_nonneg
          rw [abs_mul, abs_of_nonneg hΛ]
          calc
            _ ≤ Λ b * 1 := mul_le_mul_of_nonneg_left
              (abs_F_le n _ (by omega) (Nat.mul_pos hdp hbp)) hΛ
            _ ≤ Real.log n := by
              rw [mul_one]
              exact vonMangoldt_le_log.trans (Real.log_le_log
                (by positivity) (by exact_mod_cast hbv.trans hvn))
        _ = _ := by simp
    refine (abs_sub _ _).trans ?_
    have hg := abs_G_le n d ((by decide : 1 ≤ 4).trans hn) hdp hd'
    nlinarith [mul_nonneg (sub_nonneg.mpr hv') hl]
  unfold mainError
  calc
    _ ≤ ∑ d ∈ Icc 1 U, |μ_lo U d * (G n d -
        ∑ b ∈ Icc 1 V, Λ b * F n (d*b))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 U, |μ_lo U d| * (3 * V * (Real.log n + 1)) := by
      refine sum_le_sum fun d hd => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hpiece d hd) (abs_nonneg _)
    _ ≤ (U:ℝ) * (3 * V * (Real.log n + 1)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = _ := by ring

end LegendrePlain

namespace LegendrePlain

open ArithmeticFunction Filter Finset LegendreDirect LegendreVaughan LegendreWeighted
open scoped ArithmeticFunction

noncomputable def weight (U a : ℕ) : ℝ := ∑ d ∈ a.divisors, μ_lo U d

noncomputable def primeColumn (n : ℕ) : ℝ :=
  columnSum n (cut n) ((Ioc n.sqrt (topFactor n (cut n))).filter Nat.Prime) (weight (cut n))

noncomputable def allColumn (n : ℕ) : ℝ :=
  columnSum n (cut n) (Ioc n.sqrt (topFactor n (cut n))) (weight (cut n))

theorem abs_weight (U a : ℕ) : |weight U a| ≤ (a.divisors.card : ℝ) := by
  calc
    _ ≤ ∑ d ∈ a.divisors, |μ_lo U d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ a.divisors, (1:ℝ) := by
      refine sum_le_sum fun d _ => ?_
      by_cases hd : d ≤ U
      · rw [mu_lo_apply, if_pos hd]
        exact_mod_cast (abs_moebius_le_one (n := d))
      · simp [mu_lo_apply, hd]
    _ = _ := by simp

private theorem weight_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ U a : ℕ, a ≤ n^2+n → |weight U a| ≤ (n:ℝ)^(2/25:ℝ) := by
  obtain ⟨C,hCp,hC⟩ := divisors_card_le_rpow (1/50) (by norm_num)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/50:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/50)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop C, eventually_ge_atTop (2:ℕ)] with n hc hn
  intro U a ha
  have hnp : (0:ℝ) < n := by positivity
  have h3 : (a : ℝ) ≤ (n:ℝ)^3 := by
    have h2 := Nat.mul_le_mul_left (n^2) hn
    have h1 : n ≤ n^2 := Nat.le_self_pow (by decide : 2 ≠ 0) n
    exact_mod_cast (show a ≤ n^3 by nlinarith)
  calc
    _ ≤ (a.divisors.card : ℝ) := abs_weight _ _
    _ ≤ C * (a:ℝ)^(1/50:ℝ) := hC _
    _ ≤ (n:ℝ)^(1/50:ℝ) * ((n:ℝ)^3)^(1/50:ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_natCast_mul hnp.le, ← Real.rpow_add hnp]; norm_num

theorem primeColumn_error :
    ∀ᶠ n : ℕ in atTop, |LegendrePlain.allColumn n - LegendrePlain.primeColumn n| ≤
      (n:ℝ)^(9/10:ℝ) := by
  obtain ⟨C,hC,pre,tail⟩ := proper_power_bounds
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/50:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1/50:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [weight_eventually, ht.eventually_ge_atTop (4*C), eventually_ge_atTop (2:ℕ)]
    with n hw hc hn
  let U := cut n
  let M := topFactor n U
  let P := Ioc n.sqrt M
  let S := P.filter (fun b => ¬b.Prime)
  let A := (n:ℝ)^(2/25:ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hnp : (0:ℝ) < n := by positivity
  have hu : 1 ≤ U := (cut_bounds n (by omega)).1
  have hcut : U ≤ n.sqrt := by
    rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt, Real.sqrt_eq_rpow]
    exact Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num : (2/5:ℝ) ≤ 1/2))
  have hterm (b : ℕ) (hb : b ∈ S) :
      |Λ b * ∑ a ∈ (block n b).filter (fun a => U < a), weight U a| ≤
        ((n:ℝ) * (Λ b / (b:ℝ)) + Λ b) * A := by
    have hbp : 0 < b := (Nat.zero_le n.sqrt).trans_lt (mem_Ioc.mp (mem_filter.mp hb).1).1
    have hdiv : ((block n b).card : ℝ) ≤ (n:ℝ)/b + 1 := by
      have hf := (abs_le.mp (abs_F_le n b (by omega) hbp)).2
      unfold F at hf
      linarith
    let L := (block n b).filter (fun a => U < a)
    have hlc : (L.card:ℝ) ≤ (n:ℝ)/b + 1 :=
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hdiv
    have hsum : |∑ a ∈ L, weight U a| ≤ ((n:ℝ)/b+1)*A := by
      calc
        _ ≤ ∑ a ∈ L, |weight U a| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ L, A := by
          refine sum_le_sum fun a ha => ?_
          exact hw U a (((mem_Ioc.mp (mem_filter.mp ha).1).2).trans (Nat.div_le_self _ _))
        _ = (L.card:ℝ)*A := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hlc hA
    rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
    refine (mul_le_mul_of_nonneg_left hsum vonMangoldt_nonneg).trans_eq ?_
    ring
  have hpre : (∑ b ∈ S, Λ b) ≤ C * Real.sqrt M := by
    apply le_trans _ (pre M)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
    intro b hb
    obtain ⟨h1,h2⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.zero_le n.sqrt).trans_lt (mem_Ioc.mp h1).1,
      (mem_Ioc.mp h1).2⟩,h2⟩
  have htail : (∑ b ∈ S, Λ b / (b:ℝ)) ≤ C / Real.sqrt U := by
    apply le_trans _ (tail U M hu)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => div_nonneg vonMangoldt_nonneg
      (Nat.cast_nonneg b))
    intro b hb
    obtain ⟨h1,h2⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hcut.trans_lt (mem_Ioc.mp h1).1,(mem_Ioc.mp h1).2⟩,h2⟩
  have hsize : (n:ℝ) * (∑ b ∈ S, Λ b / (b:ℝ)) + (∑ b ∈ S, Λ b) ≤
      (4*C)*(n:ℝ)^(4/5:ℝ) := by
    obtain ⟨hs1,hs2⟩ := factor_sizes n (by omega)
    change (n:ℝ) / Real.sqrt U ≤ _ at hs1
    change Real.sqrt M ≤ _ at hs2
    calc
      _ ≤ n * (C / Real.sqrt U) + C * Real.sqrt M :=
        add_le_add (mul_le_mul_of_nonneg_left htail hnp.le) hpre
      _ = C * ((n:ℝ) / Real.sqrt U + Real.sqrt M) := by ring
      _ ≤ C * (2 * (n:ℝ)^(4/5:ℝ) + 2 * (n:ℝ)^(4/5:ℝ)) := by gcongr
      _ = _ := by ring
  have he : LegendrePlain.allColumn n - LegendrePlain.primeColumn n = columnSum n U S (weight U) := by
    have h := sum_filter_add_sum_filter_not P Nat.Prime
      (fun b => Λ b * ∑ a ∈ (block n b).filter (fun a => U < a), weight U a)
    exact sub_eq_of_eq_add' h.symm
  rw [he]
  unfold columnSum
  calc
    _ ≤ _ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
    _ = ((n:ℝ) * (∑ b ∈ S, Λ b / (b:ℝ)) + (∑ b ∈ S, Λ b)) * A := by
      rw [← sum_mul, sum_add_distrib, ← mul_sum]
    _ ≤ (4*C)*(n:ℝ)^(4/5:ℝ)*A := mul_le_mul_of_nonneg_right hsize hA
    _ ≤ (n:ℝ)^(1/50:ℝ)*(n:ℝ)^(4/5:ℝ)*A :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) hA
    _ = _ := by unfold A; rw [← Real.rpow_add hnp, ← Real.rpow_add hnp]; norm_num

end LegendrePlain

namespace LegendrePlain
open LegendreWeighted LegendreVaughan Finset ArithmeticFunction Filter
open LegendreDirect (columnSum topFactor cut cut_bounds cut_le log_eventually)
open scoped ArithmeticFunction

theorem bilinear_columns (n U V : ℕ) :
    bilinear n U V = columnSum n U (Ioc V (topFactor n U)) (weight U) := by
  let P := Ioc V (topFactor n U)
  let f : ArithmeticFunction ℝ := ⟨fun b => if b ∈ P then Λ b else 0, by simp⟩
  let h : ArithmeticFunction ℝ := ⟨fun a => if U < a then weight U a else 0, by simp⟩
  have hf : ∀ b ∉ P, f b = 0 := by intro b hb; simp [f, hb]
  have hP : ∀ b ∈ P, 0 < b := fun b hb => (Nat.zero_le V).trans_lt (mem_Ioc.mp hb).1
  calc
    _ = ∑ q ∈ block n 1, (h*f) q := by
      unfold bilinear
      refine sum_congr rfl fun q hq => ?_
      rw [ArithmeticFunction.mul_apply, sum_filter]
      apply sum_congr rfl
      intro ab hab
      obtain ⟨a,b⟩ := ab
      have hprod : a*b = q := (Nat.mem_divisorsAntidiagonal.mp hab).1
      have hy : q ≤ n^2+n := by simpa [block] using (mem_Ioc.mp hq).2
      by_cases ha : U < a
      · have hb : b ≤ topFactor n U := by
          apply (Nat.le_div_iff_mul_le (by omega : 0 < U+1)).mpr
          rw [mul_comm]
          exact (Nat.mul_le_mul_right b ha).trans (hprod.le.trans hy)
        by_cases ht : V < b
        · have hx : b ∈ P := mem_Ioc.mpr ⟨ht,hb⟩
          by_cases hp : IsPrimePow b
          · simp [h, f, weight, ha, ht, hp, hx]
          · simp [h, f, hp, hx, vonMangoldt_eq_zero_iff.mpr hp]
        · have hx : b ∉ P := fun h => ht (mem_Ioc.mp h).1
          simp [h, f, ht, hx]
      · simp [h, ha]
    _ = _ := by
      rw [mul_comm h f, convolution_window n 1 P hP f h hf]
      unfold columnSum
      refine sum_congr rfl fun b hb => ?_
      change b ∈ P at hb
      rw [one_mul, sum_filter]
      simp only [f, h, ArithmeticFunction.coe_mk, if_pos hb]


theorem error_asymptotic : ∀ᶠ n : ℕ in atTop,
    |mainError n (cut n) n.sqrt| ≤ 3 * (n:ℝ)^(14/15:ℝ) := by
  filter_upwards [log_eventually, eventually_ge_atTop (4:ℕ)] with n hl hn
  obtain ⟨hu,hun⟩ := cut_bounds n (by omega)
  have h1 : 1 ≤ n.sqrt := Nat.le_sqrt'.mpr (by simpa using (show 1 ≤ n by omega))
  have he : (n.sqrt : ℝ) ≤ (n:ℝ)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  have hp : (0:ℝ) < n := by positivity
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  refine (mainError_le n _ _ hn hu hun h1 (Nat.sqrt_le_self n)).trans ?_
  calc
    _ ≤ 3 * (n:ℝ)^(2/5:ℝ) * (n:ℝ)^(1/2:ℝ) * (n:ℝ)^(1/30:ℝ) := by
      have hc := cut_le n
      gcongr
    _ = 3 * (n:ℝ)^(14/15:ℝ) := by
      rw [mul_assoc 3, mul_assoc 3, ← Real.rpow_add hp, ← Real.rpow_add hp]
      norm_num

theorem approximation : ∀ᶠ n : ℕ in atTop,
    |(∑ q ∈ block n 1, Λ q) + primeColumn n - center n (cut n) n.sqrt| ≤
      4 * (n:ℝ)^(14/15:ℝ) := by
  filter_upwards [error_asymptotic, primeColumn_error, eventually_ge_atTop (1:ℕ)]
    with n he hp hn
  have hi := direct_identity n (cut n) n.sqrt (cut_bounds n hn).1 (Nat.sqrt_le_self n)
  rw [bilinear_columns] at hi
  have hle := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ))
    (show (9/10:ℝ) ≤ 14/15 by norm_num)
  change (∑ q ∈ block n 1, Λ q) + allColumn n = _ at hi
  rw [abs_le] at he hp ⊢
  constructor <;> linarith

end LegendrePlain

theorem OMA.solution : OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R2_H1_R1.H1 := by
  unfold OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R2_H1_R1.H1
  filter_upwards [LegendrePlain.approximation] with n hn
  simp only [LegendreWeighted.block, Nat.div_one] at hn
  exact hn
