import OMAReductions.R_Erdos50_erdos_50_R3

-- Proof of Erdos50.erdos_50.R3.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos50.erdos_50.R3.H1`

Proves from `Erdos50.IsDistributionOfPhiRatio f`:
1. `f 0 = 0` (since `{n | φ n < 0} = ∅`).
2. `f 1 = 1` (since `{n | φ n < n} = {n | 2 ≤ n}` has finite complement `{0, 1}` and hence density 1).
3. `MonotoneOn f (Icc 0 1)` via `Set.HasDensity.mono`.
4. Extraction of a uniform one-sided linear lower bound `(y / 2) * h ≤ f (x + h) - f x` (when `x < 1`)
   or `(y / 2) * h ≤ f x - f (x - h)` (when `x = 1`) from `HasDerivWithinAt f y (Icc 0 1) x` with `y > 0`.
-/

namespace OMA.P_Erdos50_erdos_50_R3_H1

open Filter Set Topology
open scoped Nat

lemma f_zero_eq_zero {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f) : f 0 = 0 := by
  have hd : {n : ℕ | (φ n : ℝ) < 0 * (n : ℝ)}.HasDensity (f 0) := hf 0 ⟨le_rfl, zero_le_one⟩
  have hempty : {n : ℕ | (φ n : ℝ) < 0 * (n : ℝ)} = ∅ := by
    ext n
    simp only [zero_mul, mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
    exact Nat.cast_nonneg _
  rw [hempty] at hd
  exact tendsto_nhds_unique hd Set.HasDensity.empty

lemma hasDensity_ge_two : {n : ℕ | 2 ≤ n}.HasDensity 1 := by
  rw [Set.HasDensity]
  have h1 : ∀ n : ℕ, 2 ≤ n → ({k : ℕ | 2 ≤ k}.partialDensity Set.univ n) = ((n - 2 : ℕ) : ℝ) / (n : ℝ) := by
    intro n hn
    unfold Set.partialDensity
    have hnum : ({k : ℕ | 2 ≤ k} ∩ Set.univ ∩ Set.Iio n).ncard = n - 2 := by
      have hset : ({k : ℕ | 2 ≤ k} ∩ Set.univ ∩ Set.Iio n) = (Finset.Ico 2 n : Set ℕ) := by
        ext k; simp [Finset.mem_Ico]
      rw [hset, Set.ncard_coe_finset, Nat.card_Ico]
    have hden : (Set.univ ∩ Set.Iio n).ncard = n := by
      have hset : (Set.univ ∩ Set.Iio n : Set ℕ) = (Finset.range n : Set ℕ) := by
        ext k; simp [Finset.mem_range]
      rw [hset, Set.ncard_coe_finset, Finset.card_range]
    rw [hnum, hden]
  have htend : Tendsto (fun n : ℕ => ((n - 2 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hrew : (fun n : ℕ => ((n - 2 : ℕ) : ℝ) / (n : ℝ)) =ᶠ[atTop]
        (fun n : ℕ => (1 : ℝ) - 2 / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub hn, sub_div, div_self hn0]
      norm_num
    rw [tendsto_congr' hrew]
    have hzero : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
  exact htend.congr' ((eventually_ge_atTop 2).mono fun n hn => (h1 n hn).symm)

lemma f_one_eq_one {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f) : f 1 = 1 := by
  have hd : {n : ℕ | (φ n : ℝ) < 1 * (n : ℝ)}.HasDensity (f 1) := hf 1 ⟨zero_le_one, le_rfl⟩
  have hset : {n : ℕ | (φ n : ℝ) < 1 * (n : ℝ)} = {n : ℕ | 2 ≤ n} := by
    ext n
    simp only [one_mul, mem_setOf_eq, Nat.cast_lt]
    constructor
    · intro h
      by_contra hlt
      have hle : n ≤ 1 := by omega
      interval_cases n <;> simp at h
    · intro hn
      exact Nat.totient_lt n (by omega)
  rw [hset] at hd
  exact tendsto_nhds_unique hd hasDensity_ge_two

lemma f_monotoneOn {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f) :
    MonotoneOn f (Icc 0 1) := by
  intro a ha b hb hab
  refine Set.HasDensity.mono ?_ (hf a ha) (hf b hb)
  intro n hn
  exact lt_of_lt_of_le hn (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _))

lemma extract_secant {f : ℝ → ℝ} {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : 0 < y)
    (hderiv : HasDerivWithinAt f y (Icc 0 1) x) :
    ∃ δ > 0,
      (x < 1 ∧ ∀ h ∈ Ioo 0 δ, x + h ≤ 1 → (y / 2) * h ≤ f (x + h) - f x) ∨
      (0 < x ∧ ∀ h ∈ Ioo 0 δ, 0 ≤ x - h → (y / 2) * h ≤ f x - f (x - h)) := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at hderiv
  have hmem : Ioi (y / 2) ∈ 𝓝 y := Ioi_mem_nhds (by linarith)
  have hev := hderiv.eventually hmem
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, ?_⟩
  by_cases hx1 : x < 1
  · left
    refine ⟨hx1, fun h hh hxhl => ?_⟩
    have hmem_s : x + h ∈ Icc (0 : ℝ) 1 \ {x} := by
      refine ⟨⟨by linarith [hx.1, hh.1], hxhl⟩, ?_⟩
      simp [ne_of_gt hh.1]
    have hdist : dist (x + h) x < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh.1]
      exact hh.2
    have hsl : y / 2 < slope f x (x + h) := hball hdist hmem_s
    rw [slope_def_field, add_sub_cancel_left] at hsl
    have := (lt_div_iff₀ hh.1).mp hsl
    linarith
  · right
    have hx_eq : x = 1 := le_antisymm hx.2 (not_lt.mp hx1)
    refine ⟨by linarith, fun h hh hxh0 => ?_⟩
    have hmem_s : x - h ∈ Icc (0 : ℝ) 1 \ {x} := by
      refine ⟨⟨hxh0, by linarith [hx.2, hh.1]⟩, ?_⟩
      intro heq
      have : x - h = x := heq
      linarith [hh.1]
    have hdist : dist (x - h) x < δ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hh.1]
      exact hh.2
    have hsl : y / 2 < slope f x (x - h) := hball hdist hmem_s
    rw [slope_def_field, sub_sub_cancel_left, div_neg] at hsl
    have hlt : y / 2 < (f x - f (x - h)) / h := by
      have : -((f (x - h) - f x) / h) = (f x - f (x - h)) / h := by ring
      linarith
    have := (lt_div_iff₀ hh.1).mp hlt
    linarith

end OMA.P_Erdos50_erdos_50_R3_H1

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R3.H1 :=
  fun _ hf =>
    ⟨OMA.P_Erdos50_erdos_50_R3_H1.f_zero_eq_zero hf,
     OMA.P_Erdos50_erdos_50_R3_H1.f_one_eq_one hf,
     OMA.P_Erdos50_erdos_50_R3_H1.f_monotoneOn hf,
     fun _ hx _ hy hd => OMA.P_Erdos50_erdos_50_R3_H1.extract_secant hx hy hd⟩
