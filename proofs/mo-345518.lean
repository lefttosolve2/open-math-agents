import OMAStatements.S_mo_345518
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! Proof of `mo-345518`: for every prime `p`, the field of `p`-adic numbers `ℚ_[p]` is not a
finite extension of any proper subfield `K ≤ ℚ_[p]`.

Given a subfield `K ≤ ℚ_[p]` with `[ℚ_[p] : K] < ∞`, we pass to the Galois closure `L` of
`ℚ_[p] / K` (the splitting field over `ℚ_[p]` of the minimal polynomial over `K` of a primitive
element `α` of `ℚ_[p] / K`), equipped with the unique multiplicative ultrametric spectral norm
extending the `p`-adic norm on `ℚ_[p]`. Picking any prime `ℓ > [L : ℚ_[p]]` with `ℓ ≠ p`, we
establish the purely algebraic characterization of the closed unit ball in `L`:
`‖z‖ ≤ 1 ↔ ∃ u : L, u ^ ℓ = 1 + p * z ^ ℓ`
(using Newton iteration / Hensel's lemma for `→`, and degree-divisibility of the minimal
polynomial constant term for `←`). Hence every `σ ∈ Gal(L / K)` preserves the unit ball in `L`,
which together with `σ|_ℚ = id` and density of `ℚ` in `ℚ_[p]` forces `σ` to fix `ℚ_[p]` pointwise.
By Galois theory, `ℚ_[p] ≤ L^{Gal(L / K)} = K`, so `K = ⊤`. -/

namespace MO345518Proof

open scoped Polynomial IntermediateField
open Filter Topology

private lemma norm_eq_one_of_norm_sub_one_lt {L : Type*} [NormedField L] [IsUltrametricDist L]
    {x : L} (hx : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have h1 : x = (x - 1) + 1 := by ring
  rw [h1]
  have hlt : ‖x - 1‖ < ‖(1 : L)‖ := by simpa using hx
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le, norm_one]

private lemma norm_sum_le_of_forall_le {L ι : Type*} [NormedField L] [IsUltrametricDist L]
    (s : Finset ι) (f : ι → L) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i ∈ s, ‖f i‖ ≤ c) :
    ‖∑ i ∈ s, f i‖ ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

private lemma norm_natCast_le_one_of_ultrametric {L : Type*} [NormedField L] [IsUltrametricDist L]
    (n : ℕ) : ‖(n : L)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ih (by simp))

/-- In a complete ultrametric normed field extending `ℚ_[p]`, every element `a` with
`‖a - 1‖ ≤ (p : ℝ)⁻¹` is an `ℓ`-th power for any prime `ℓ ≠ p`. -/
private lemma exists_pow_eq_of_norm_sub_one_le {p : ℕ} [hp : Fact p.Prime]
    {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
    [NormedAlgebra ℚ_[p] L]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    {a : L} (ha : ‖a - 1‖ ≤ (p : ℝ)⁻¹) :
    ∃ u : L, u ^ ℓ = a := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hpinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
  have hpinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  have hℓ_norm : ‖(ℓ : L)‖ = 1 := by
    have h1 : (ℓ : L) = algebraMap ℚ_[p] L (ℓ : ℚ_[p]) := by simp
    rw [h1, norm_algebraMap']
    have hndiv : ¬ (p ∣ ℓ) := by
      intro hd
      rcases hℓ.eq_one_or_self_of_dvd p hd with h | h
      · exact hp.out.ne_one h
      · exact hℓp h.symm
    have hval : padicValNat p ℓ = 0 := padicValNat.eq_zero_of_not_dvd hndiv
    rw [Padic.norm_eq_zpow_neg_valuation (by exact_mod_cast hℓ.ne_zero)]
    have : (ℓ : ℚ_[p]).valuation = 0 := by
      rw [Padic.valuation_natCast]
      exact_mod_cast hval
    simp [this]
  have hℓ_ne : (ℓ : L) ≠ 0 := by
    intro h0
    have : ‖(ℓ : L)‖ = 0 := by simp [h0]
    linarith
  let step : L → L := fun x => x - (x ^ ℓ - a) / ((ℓ : L) * x ^ (ℓ - 1))
  let seq : ℕ → L := fun n => step^[n] 1
  have hstep_props : ∀ x : L, ‖x - 1‖ ≤ (p : ℝ)⁻¹ → ∀ k : ℕ,
      ‖x ^ ℓ - a‖ ≤ ((p : ℝ)⁻¹) ^ (k + 1) →
      ‖step x - 1‖ ≤ (p : ℝ)⁻¹ ∧
      ‖step x - x‖ ≤ ((p : ℝ)⁻¹) ^ (k + 1) ∧
      ‖(step x) ^ ℓ - a‖ ≤ ((p : ℝ)⁻¹) ^ (k + 2) := by
    intro x hx k hxk
    have hx_norm : ‖x‖ = 1 := norm_eq_one_of_norm_sub_one_lt (lt_of_le_of_lt hx hpinv_lt1)
    have hx_ne : x ≠ 0 := by
      intro h0
      have : ‖x‖ = 0 := by simp [h0]
      linarith
    set h : L := -((x ^ ℓ - a) / ((ℓ : L) * x ^ (ℓ - 1))) with hh_def
    have hstep_eq : step x = x + h := by
      simp [step, hh_def, sub_eq_add_neg]
    have hh_norm : ‖h‖ = ‖x ^ ℓ - a‖ := by
      rw [hh_def, norm_neg, norm_div, norm_mul, norm_pow, hℓ_norm, hx_norm, one_pow, mul_one,
        div_one]
    have hh_le : ‖h‖ ≤ ((p : ℝ)⁻¹) ^ (k + 1) := by rwa [hh_norm]
    have hh_le1 : ‖h‖ ≤ (p : ℝ)⁻¹ :=
      le_trans hh_le (pow_le_of_le_one hpinv_pos.le hpinv_lt1.le (Nat.succ_ne_zero k))
    have h1 : ‖step x - 1‖ ≤ (p : ℝ)⁻¹ := by
      rw [hstep_eq]
      have : x + h - 1 = (x - 1) + h := by ring
      rw [this]
      exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hx hh_le1)
    have h2 : ‖step x - x‖ ≤ ((p : ℝ)⁻¹) ^ (k + 1) := by
      rw [hstep_eq, add_sub_cancel_left]
      exact hh_le
    have h3 : ‖(step x) ^ ℓ - a‖ ≤ ((p : ℝ)⁻¹) ^ (k + 2) := by
      rw [hstep_eq, add_pow]
      have hℓ2 : 2 ≤ ℓ := hℓ.two_le
      have hsplit :
          ∑ m ∈ Finset.range (ℓ + 1), x ^ m * h ^ (ℓ - m) * (ℓ.choose m : L) - a =
          ∑ m ∈ Finset.range (ℓ - 1), x ^ m * h ^ (ℓ - m) * (ℓ.choose m : L) := by
        have hrange : ℓ + 1 = (ℓ - 1) + 2 := by omega
        rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ]
        have h1' : ℓ - 1 + 1 = ℓ := by omega
        have h2' : ℓ - (ℓ - 1) = 1 := by omega
        have hch : ℓ.choose (ℓ - 1) = ℓ := by
          rw [← Nat.choose_symm (by omega : ℓ - 1 ≤ ℓ), h2', Nat.choose_one_right]
        rw [h1', Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
          h2', pow_one, hch]
        have hcancel : x ^ (ℓ - 1) * h * (ℓ : L) + (x ^ ℓ - a) = 0 := by
          rw [hh_def]
          have hden : (ℓ : L) * x ^ (ℓ - 1) ≠ 0 := mul_ne_zero hℓ_ne (pow_ne_zero _ hx_ne)
          field_simp [hden]
          ring
        linear_combination hcancel
      rw [hsplit]
      have hterm : ∀ m ∈ Finset.range (ℓ - 1),
          ‖x ^ m * h ^ (ℓ - m) * (ℓ.choose m : L)‖ ≤ ‖h‖ ^ 2 := by
        intro m hm
        have hm_lt : m < ℓ - 1 := Finset.mem_range.mp hm
        have hge2 : 2 ≤ ℓ - m := by omega
        rw [norm_mul, norm_mul, norm_pow, norm_pow, hx_norm, one_pow, one_mul]
        calc ‖h‖ ^ (ℓ - m) * ‖(ℓ.choose m : L)‖
            ≤ ‖h‖ ^ (ℓ - m) * 1 :=
              mul_le_mul_of_nonneg_left (norm_natCast_le_one_of_ultrametric _)
                (pow_nonneg (norm_nonneg _) _)
          _ = ‖h‖ ^ (ℓ - m) := mul_one _
          _ ≤ ‖h‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) (le_trans hh_le1 hpinv_lt1.le) hge2
      have hsum_le :
          ‖∑ m ∈ Finset.range (ℓ - 1), x ^ m * h ^ (ℓ - m) * (ℓ.choose m : L)‖ ≤ ‖h‖ ^ 2 :=
        norm_sum_le_of_forall_le _ _ (pow_nonneg (norm_nonneg _) 2) hterm
      calc ‖∑ m ∈ Finset.range (ℓ - 1), x ^ m * h ^ (ℓ - m) * (ℓ.choose m : L)‖
          ≤ ‖h‖ ^ 2 := hsum_le
        _ ≤ (((p : ℝ)⁻¹) ^ (k + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh_le 2
        _ = ((p : ℝ)⁻¹) ^ (2 * (k + 1)) := by rw [← pow_mul, mul_comm]
        _ ≤ ((p : ℝ)⁻¹) ^ (k + 2) :=
          pow_le_pow_of_le_one hpinv_pos.le hpinv_lt1.le (by omega)
    exact ⟨h1, h2, h3⟩
  have hinv : ∀ n : ℕ, ‖seq n - 1‖ ≤ (p : ℝ)⁻¹ ∧ ‖(seq n) ^ ℓ - a‖ ≤ ((p : ℝ)⁻¹) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [seq, Function.iterate_zero, id_eq, sub_self, norm_zero, one_pow, zero_add, pow_one]
      refine ⟨hpinv_pos.le, ?_⟩
      rwa [norm_sub_rev]
    | succ n ih =>
      have hnext : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n 1
      rw [hnext]
      obtain ⟨h1, _, h3⟩ := hstep_props (seq n) ih.1 n ih.2
      exact ⟨h1, h3⟩
  have hdist : ∀ n : ℕ, dist (seq n) (seq (n + 1)) ≤ (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ n := by
    intro n
    have hnext : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n 1
    rw [dist_comm, dist_eq_norm, hnext]
    obtain ⟨_, h2, _⟩ := hstep_props (seq n) (hinv n).1 n (hinv n).2
    simpa [pow_succ'] using h2
  have hcauchy : CauchySeq seq := cauchySeq_of_le_geometric (p : ℝ)⁻¹ (p : ℝ)⁻¹ hpinv_lt1 hdist
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨u, ?_⟩
  have hlim1 : Tendsto (fun n => (seq n) ^ ℓ - a) atTop (𝓝 (u ^ ℓ - a)) :=
    (hu.pow ℓ).sub tendsto_const_nhds
  have hlim2 : Tendsto (fun n => (seq n) ^ ℓ - a) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hinv n).2) ?_
    have hgeom : Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hpinv_pos.le hpinv_lt1
    simpa using (tendsto_add_atTop_iff_nat 1).mpr hgeom
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim1 hlim2)

/-- For any nonzero element `x` of a finite extension `L` of `ℚ_[p]` equipped with the spectral
norm, `(spectralNorm ℚ_[p] L x) ^ m = (p : ℝ) ^ (-v)` for some `1 ≤ m ≤ finrank ℚ_[p] L` and
`v : ℤ`. -/
private lemma exists_pow_norm_eq_zpow {p : ℕ} [hp : Fact p.Prime]
    {L : Type*} [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    {x : L} (hx : x ≠ 0) :
    ∃ (m : ℕ) (v : ℤ), 1 ≤ m ∧ m ≤ Module.finrank ℚ_[p] L ∧
      (spectralNorm ℚ_[p] L x) ^ m = (p : ℝ) ^ (-v) := by
  have h_int : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  set m := (minpoly ℚ_[p] x).natDegree with hm_def
  set c := (minpoly ℚ_[p] x).coeff 0 with hc_def
  have hm_pos : 1 ≤ m := minpoly.natDegree_pos h_int
  have hm_le : m ≤ Module.finrank ℚ_[p] L := by
    have h1 : Module.finrank ℚ_[p] ℚ_[p]⟮x⟯ = m := IntermediateField.adjoin.finrank h_int
    rw [← h1]
    exact Submodule.finrank_le ℚ_[p]⟮x⟯.toSubmodule
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hirr : Irreducible (minpoly ℚ_[p] x) := minpoly.irreducible h_int
    have hX_dvd : Polynomial.X ∣ minpoly ℚ_[p] x := Polynomial.X_dvd_iff.mpr hc0
    obtain ⟨q, hq⟩ := hX_dvd
    have hX_not_unit : ¬ IsUnit (Polynomial.X : ℚ_[p][X]) := fun h => by
      have := Polynomial.natDegree_eq_zero_of_isUnit h
      simp at this
    have hunit : IsUnit q := by
      rcases hirr.isUnit_or_isUnit hq with hXu | hqu
      · exact absurd hXu hX_not_unit
      · exact hqu
    have h0 : Polynomial.aeval x (Polynomial.X * q) = 0 := by
      rw [← hq]; exact minpoly.aeval ℚ_[p] x
    rw [map_mul, Polynomial.aeval_X] at h0
    rcases mul_eq_zero.mp h0 with rfl | hq0
    · exact hx rfl
    · have hq_eq : q = Polynomial.C (q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hunit)
      have hq_ne : q.coeff 0 ≠ 0 := by
        intro h0'; apply hunit.ne_zero; rw [hq_eq, h0', map_zero]
      rw [hq_eq, Polynomial.aeval_C] at hq0
      exact hq_ne ((algebraMap ℚ_[p] L).injective (by simpa using hq0))
  refine ⟨m, c.valuation, hm_pos, hm_le, ?_⟩
  have hspec := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := ℚ_[p]) (L := L) x
  rw [hspec, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg c)]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [one_div_mul_cancel hm_ne, Real.rpow_one]
  exact Padic.norm_eq_zpow_neg_valuation hc_ne

/-- Algebraic characterization of the closed unit ball in a finite extension `L` of `ℚ_[p]`:
for any prime `ℓ > finrank ℚ_[p] L` with `ℓ ≠ p`, `‖z‖ ≤ 1 ↔ ∃ u : L, u ^ ℓ = 1 + p * z ^ ℓ`. -/
private lemma spectralNorm_le_one_iff_exists_pow {p : ℕ} [hp : Fact p.Prime]
    {L : Type*} [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) (hℓd : Module.finrank ℚ_[p] L < ℓ)
    (z : L) :
    spectralNorm ℚ_[p] L z ≤ 1 ↔ ∃ u : L, u ^ ℓ = 1 + (p : L) * z ^ ℓ := by
  let : NormedField L := spectralNorm.normedField ℚ_[p] L
  let : NormedAlgebra ℚ_[p] L := spectralNorm.normedAlgebra ℚ_[p] L
  have : CompleteSpace L := spectralNorm.completeSpace ℚ_[p] L
  have : IsUltrametricDist L := ⟨fun a b c => by
    change spectralNorm ℚ_[p] L (a - c) ≤
      max (spectralNorm ℚ_[p] L (a - b)) (spectralNorm ℚ_[p] L (b - c))
    rw [show a - c = (a - b) + (b - c) by ring]
    exact isNonarchimedean_spectralNorm _ _⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp_norm : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
    have h1 : (p : L) = algebraMap ℚ_[p] L (p : ℚ_[p]) := by simp
    rw [h1, norm_algebraMap', Padic.norm_p]
  constructor
  · intro hz
    apply exists_pow_eq_of_norm_sub_one_le (p := p) hℓ hℓp
    have hsub : (1 + (p : L) * z ^ ℓ) - 1 = (p : L) * z ^ ℓ := by ring
    rw [hsub, norm_mul, norm_pow, hp_norm]
    have hz' : ‖z‖ ≤ 1 := hz
    calc (p : ℝ)⁻¹ * ‖z‖ ^ ℓ
        ≤ (p : ℝ)⁻¹ * 1 ^ ℓ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg z) hz' ℓ) (inv_nonneg.mpr hp_pos.le)
      _ = (p : ℝ)⁻¹ := by simp
  · rintro ⟨u, hu⟩
    by_contra hgt
    push Not at hgt
    have hz_gt1 : 1 < ‖z‖ := hgt
    have hz_ne : z ≠ 0 := by
      intro h0
      have : ‖z‖ = 0 := by simp [h0]
      linarith
    obtain ⟨mz, vz, hmz1, hmzd, hzm⟩ := exists_pow_norm_eq_zpow (p := p) (L := L) hz_ne
    have hzm' : ‖z‖ ^ mz = (p : ℝ) ^ (-vz) := hzm
    have hvz_neg : 1 ≤ -vz := by
      have h1 : (1 : ℝ) < (p : ℝ) ^ (-vz) := by
        rw [← hzm']
        exact one_lt_pow₀ hz_gt1 (by omega)
      have h2 : (0 : ℤ) < -vz := by
        by_contra hle
        push Not at hle
        have : (p : ℝ) ^ (-vz) ≤ 1 := zpow_le_one_of_nonpos₀ hp_gt1.le hle
        linarith
      omega
    have hp_le_zm : (p : ℝ) ≤ ‖z‖ ^ mz := by
      rw [hzm']
      calc (p : ℝ) = (p : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
        _ ≤ (p : ℝ) ^ (-vz) := zpow_le_zpow_right₀ hp_gt1.le hvz_neg
    have hp_lt_zℓ : (p : ℝ) < ‖z‖ ^ ℓ := by
      have hpow_lt : (p : ℝ) ^ mz < (‖z‖ ^ ℓ) ^ mz := by
        calc (p : ℝ) ^ mz
            < (p : ℝ) ^ ℓ := pow_lt_pow_right₀ hp_gt1 (by omega)
          _ ≤ (‖z‖ ^ mz) ^ ℓ := pow_le_pow_left₀ hp_pos.le hp_le_zm ℓ
          _ = (‖z‖ ^ ℓ) ^ mz := by rw [← pow_mul, ← pow_mul, mul_comm]
      by_contra hle
      push Not at hle
      have : (‖z‖ ^ ℓ) ^ mz ≤ (p : ℝ) ^ mz :=
        pow_le_pow_left₀ (pow_nonneg (norm_nonneg z) ℓ) hle mz
      linarith
    have hpz_gt1 : 1 < ‖(p : L) * z ^ ℓ‖ := by
      rw [norm_mul, norm_pow, hp_norm]
      have : 1 = (p : ℝ)⁻¹ * (p : ℝ) := (inv_mul_cancel₀ hp_pos.ne').symm
      rw [this]
      exact mul_lt_mul_of_pos_left hp_lt_zℓ (inv_pos.mpr hp_pos)
    have hu_norm_eq : ‖u‖ ^ ℓ = (p : ℝ)⁻¹ * ‖z‖ ^ ℓ := by
      have h1 : ‖(1 : L)‖ < ‖(p : L) * z ^ ℓ‖ := by simpa using hpz_gt1
      have h2 : ‖u ^ ℓ‖ = ‖(p : L) * z ^ ℓ‖ := by
        rw [hu, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne, max_eq_right h1.le]
      simpa [norm_pow, norm_mul, hp_norm] using h2
    have hu_ne : u ≠ 0 := by
      intro h0
      have : ‖u‖ ^ ℓ = 0 := by simp [h0, hℓ.ne_zero]
      rw [hu_norm_eq] at this
      have : 0 < (p : ℝ)⁻¹ * ‖z‖ ^ ℓ :=
        mul_pos (inv_pos.mpr hp_pos) (pow_pos (by linarith) ℓ)
      linarith
    obtain ⟨mu, vu, hmu1, hmud, hum⟩ := exists_pow_norm_eq_zpow (p := p) (L := L) hu_ne
    have hum' : ‖u‖ ^ mu = (p : ℝ) ^ (-vu) := hum
    have hpow_eq : (‖u‖ ^ ℓ) ^ (mz * mu) = ((p : ℝ)⁻¹ * ‖z‖ ^ ℓ) ^ (mz * mu) :=
      congrArg (fun t => t ^ (mz * mu)) hu_norm_eq
    have hlhs : (‖u‖ ^ ℓ) ^ (mz * mu) = (p : ℝ) ^ (-vu * (ℓ * mz : ℤ)) := by
      calc (‖u‖ ^ ℓ) ^ (mz * mu)
          = (‖u‖ ^ mu) ^ (ℓ * mz) := by rw [← pow_mul, ← pow_mul]; ring_nf
        _ = ((p : ℝ) ^ (-vu)) ^ (ℓ * mz) := by rw [hum']
        _ = (p : ℝ) ^ (-vu * ((ℓ * mz : ℕ) : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
        _ = (p : ℝ) ^ (-vu * (ℓ * mz : ℤ)) := by push_cast; rfl
    have hrhs : ((p : ℝ)⁻¹ * ‖z‖ ^ ℓ) ^ (mz * mu) =
        (p : ℝ) ^ (-(mz * mu : ℤ) + (-vz) * (ℓ * mu : ℤ)) := by
      rw [mul_pow, inv_pow, ← zpow_natCast (p : ℝ), ← zpow_neg]
      have h2 : (‖z‖ ^ ℓ) ^ (mz * mu) = (p : ℝ) ^ ((-vz) * (ℓ * mu : ℤ)) := by
        calc (‖z‖ ^ ℓ) ^ (mz * mu)
            = (‖z‖ ^ mz) ^ (ℓ * mu) := by rw [← pow_mul, ← pow_mul]; ring_nf
          _ = ((p : ℝ) ^ (-vz)) ^ (ℓ * mu) := by rw [hzm']
          _ = (p : ℝ) ^ ((-vz) * ((ℓ * mu : ℕ) : ℤ)) := by rw [← zpow_natCast, ← zpow_mul]
          _ = (p : ℝ) ^ ((-vz) * (ℓ * mu : ℤ)) := by push_cast; rfl
      rw [h2, ← zpow_add₀ hp_pos.ne']
      push_cast; rfl
    rw [hlhs, hrhs] at hpow_eq
    have hexp : -vu * (ℓ * mz : ℤ) = -(mz * mu : ℤ) + (-vz) * (ℓ * mu : ℤ) :=
      (zpow_right_strictMono₀ hp_gt1).injective hpow_eq
    have hdvd_int : (ℓ : ℤ) ∣ (mz * mu : ℤ) := by
      refine ⟨vu * mz - vz * mu, ?_⟩
      linarith
    have hdvd : ℓ ∣ mz * mu := Int.ofNat_dvd.mp (by exact_mod_cast hdvd_int)
    rcases hℓ.dvd_mul.mp hdvd with h1 | h2
    · have := Nat.le_of_dvd (by omega) h1
      omega
    · have := Nat.le_of_dvd (by omega) h2
      omega

private theorem solve :
    ∀ (p : ℕ) [Fact p.Prime] (K : Subfield ℚ_[p]), Module.Finite K ℚ_[p] → K = ⊤ := by
  intro p hp K hfin
  have : FiniteDimensional K ℚ_[p] := hfin
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K ℚ_[p]
  set P : K[X] := minpoly K α with hP_def
  let L := (P.map (algebraMap K ℚ_[p])).SplittingField
  have : FiniteDimensional ℚ_[p] L :=
    Polynomial.IsSplittingField.finiteDimensional L (P.map (algebraMap K ℚ_[p]))
  have : Polynomial.IsSplittingField K L P := by
    refine ⟨?_, ?_⟩
    · have heq : Polynomial.map (algebraMap K L) P =
          Polynomial.map (algebraMap ℚ_[p] L) (P.map (algebraMap K ℚ_[p])) := by
        rw [Polynomial.map_map]
        rfl
      rw [heq]
      exact Polynomial.SplittingField.splits _
    · rw [eq_top_iff]
      have hP_ne : P ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)
      have hroot_eq : (P.map (algebraMap K ℚ_[p])).rootSet L = P.rootSet L := by
        ext x
        rw [Polynomial.mem_rootSet_of_ne (Polynomial.map_ne_zero hP_ne),
          Polynomial.mem_rootSet_of_ne hP_ne, Polynomial.aeval_map_algebraMap]
      have hα_mem : algebraMap ℚ_[p] L α ∈ P.rootSet L := by
        rw [Polynomial.mem_rootSet_of_ne hP_ne,
          Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
      have hQp_le : ∀ x : ℚ_[p], algebraMap ℚ_[p] L x ∈ Algebra.adjoin K (P.rootSet L) := by
        intro x
        have hx : x ∈ (K⟮α⟯).toSubalgebra := by change x ∈ K⟮α⟯; rw [hα]; trivial
        have hmem : x ∈ Algebra.adjoin K ({α} : Set ℚ_[p]) := by
          rwa [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
            (Algebra.IsAlgebraic.isAlgebraic α)] at hx
        have himg : algebraMap ℚ_[p] L x ∈
            Subalgebra.map (IsScalarTower.toAlgHom K ℚ_[p] L) (Algebra.adjoin K ({α} : Set ℚ_[p])) :=
          ⟨x, hmem, rfl⟩
        rw [AlgHom.map_adjoin, Set.image_singleton] at himg
        exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hα_mem) himg
      have htop : Algebra.adjoin ℚ_[p] ((P.map (algebraMap K ℚ_[p])).rootSet L) = ⊤ :=
        Polynomial.SplittingField.adjoin_rootSet _
      intro y _
      have hy : y ∈ Algebra.adjoin ℚ_[p] (P.rootSet L) := by
        rw [← hroot_eq, htop]; trivial
      induction hy using Algebra.adjoin_induction with
      | mem r hr => exact Algebra.subset_adjoin hr
      | algebraMap r => exact hQp_le r
      | add a b _ _ ha hb => exact add_mem (ha trivial) (hb trivial)
      | mul a b _ _ ha hb => exact mul_mem (ha trivial) (hb trivial)
  have _hnorm : Normal K L := Normal.of_isSplittingField P
  have _hfinKL : FiniteDimensional K L := Module.Finite.trans ℚ_[p] L
  have _hgal : IsGalois K L := {}
  obtain ⟨ℓ, hℓ_ge, hℓ_prime⟩ := Nat.exists_infinite_primes (max (Module.finrank ℚ_[p] L) p + 1)
  have hℓd : Module.finrank ℚ_[p] L < ℓ := by omega
  have hℓp : ℓ ≠ p := by omega
  have hσ_ball : ∀ (σ : L ≃ₐ[K] L) (z : L),
      spectralNorm ℚ_[p] L z ≤ 1 → spectralNorm ℚ_[p] L (σ z) ≤ 1 := by
    intro σ z hz
    rw [spectralNorm_le_one_iff_exists_pow (p := p) hℓ_prime hℓp hℓd] at hz ⊢
    obtain ⟨u, hu⟩ := hz
    refine ⟨σ u, ?_⟩
    have h1 := congrArg σ hu
    have hσp : σ (p : L) = (p : L) := map_natCast σ p
    simpa [map_pow, map_add, map_one, map_mul, hσp] using h1
  have hσ_fix : ∀ (σ : L ≃ₐ[K] L) (x : ℚ_[p]),
      σ (algebraMap ℚ_[p] L x) = algebraMap ℚ_[p] L x := by
    intro σ x
    let : NormedField L := spectralNorm.normedField ℚ_[p] L
    let : NormedAlgebra ℚ_[p] L := spectralNorm.normedAlgebra ℚ_[p] L
    have : IsUltrametricDist L := ⟨fun a b c => by
      change spectralNorm ℚ_[p] L (a - c) ≤
        max (spectralNorm ℚ_[p] L (a - b)) (spectralNorm ℚ_[p] L (b - c))
      rw [show a - c = (a - b) + (b - c) by ring]
      exact isNonarchimedean_spectralNorm _ _⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have hp_norm : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
      have h1 : (p : L) = algebraMap ℚ_[p] L (p : ℚ_[p]) := by simp
      rw [h1, norm_algebraMap', Padic.norm_p]
    have hnorm_le : ∀ n : ℕ, ‖σ (algebraMap ℚ_[p] L x) - algebraMap ℚ_[p] L x‖ ≤ ((p : ℝ)⁻¹) ^ n := by
      intro n
      have hpos : (0 : ℝ) < ((p : ℝ)⁻¹) ^ n := pow_pos (inv_pos.mpr hp_pos) n
      obtain ⟨q, hq⟩ := Metric.mem_closure_iff.mp (Padic.denseRange_ratCast p x) (((p : ℝ)⁻¹) ^ n) hpos
      obtain ⟨q, rfl⟩ := hq.1
      have hxq : ‖x - (q : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ n := by
        have hdist := hq.2
        rw [dist_eq_norm] at hdist
        exact hdist.le
      have hscaled_le : spectralNorm ℚ_[p] L
          ((p : L) ^ (-(n : ℤ)) * (algebraMap ℚ_[p] L x - (q : L))) ≤ 1 := by
        change ‖(p : L) ^ (-(n : ℤ)) * (algebraMap ℚ_[p] L x - (q : L))‖ ≤ 1
        rw [norm_mul, norm_zpow, hp_norm, zpow_neg, zpow_natCast, inv_pow, inv_inv]
        have hdiff : algebraMap ℚ_[p] L x - (q : L) = algebraMap ℚ_[p] L (x - (q : ℚ_[p])) := by
          simp
        rw [hdiff, norm_algebraMap']
        calc (p : ℝ) ^ n * ‖x - (q : ℚ_[p])‖
            ≤ (p : ℝ) ^ n * ((p : ℝ)⁻¹) ^ n := mul_le_mul_of_nonneg_left hxq (pow_nonneg hp_pos.le n)
          _ = 1 := by rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero n hp_pos.ne')]
      have hσ_le := hσ_ball σ _ hscaled_le
      have hσ_map : σ ((p : L) ^ (-(n : ℤ)) * (algebraMap ℚ_[p] L x - (q : L))) =
          (p : L) ^ (-(n : ℤ)) * (σ (algebraMap ℚ_[p] L x) - (q : L)) := by
        simp [map_mul, map_sub, map_natCast, map_ratCast]
      rw [hσ_map] at hσ_le
      have hσ_q : ‖σ (algebraMap ℚ_[p] L x) - (q : L)‖ ≤ ((p : ℝ)⁻¹) ^ n := by
        change ‖(p : L) ^ (-(n : ℤ)) * (σ (algebraMap ℚ_[p] L x) - (q : L))‖ ≤ 1 at hσ_le
        rw [norm_mul, norm_zpow, hp_norm, zpow_neg, zpow_natCast, inv_pow, inv_inv] at hσ_le
        rw [inv_pow]
        exact le_of_mul_le_mul_left
          (by rwa [mul_inv_cancel₀ (pow_ne_zero n hp_pos.ne')]) (pow_pos hp_pos n)
      have hx_q : ‖algebraMap ℚ_[p] L x - (q : L)‖ ≤ ((p : ℝ)⁻¹) ^ n := by
        have hdiff : algebraMap ℚ_[p] L x - (q : L) = algebraMap ℚ_[p] L (x - (q : ℚ_[p])) := by
          simp
        rw [hdiff, norm_algebraMap']
        exact hxq
      have htri : σ (algebraMap ℚ_[p] L x) - algebraMap ℚ_[p] L x =
          (σ (algebraMap ℚ_[p] L x) - (q : L)) + (-(algebraMap ℚ_[p] L x - (q : L))) := by ring
      rw [htri]
      exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le hσ_q (by rwa [norm_neg]))
    have hnorm_zero : ‖σ (algebraMap ℚ_[p] L x) - algebraMap ℚ_[p] L x‖ = 0 := by
      apply le_antisymm _ (norm_nonneg _)
      have hgeom : Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp_pos.le) (inv_lt_one_of_one_lt₀ hp_gt1)
      exact ge_of_tendsto' hgeom hnorm_le
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  ext x
  simp only [Subfield.mem_top, iff_true]
  have hmem_fixed : algebraMap ℚ_[p] L x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
    intro σ
    exact hσ_fix σ.1 x
  have hfix_top : IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) = ⊥ :=
    @IsGalois.fixedField_top K _ L _ _ _hgal _hfinKL
  rw [hfix_top] at hmem_fixed
  obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp hmem_fixed
  have hk' : algebraMap ℚ_[p] L (k : ℚ_[p]) = algebraMap ℚ_[p] L x := hk
  have hx_eq : (k : ℚ_[p]) = x := (algebraMap ℚ_[p] L).injective hk'
  rw [← hx_eq]
  exact k.2

end MO345518Proof

theorem OMA.solution : type_of% @OMA.S_mo_345518.main := MO345518Proof.solve
