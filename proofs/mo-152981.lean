import OMAStatements.S_mo_152981
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
Disproof of MathOverflow 152981.

Take the compact metric probability space `X = [0, 1]` with Lebesgue measure `μ`.
Partition `ℕ \ {0}` into dyadic blocks `[2 ^ m, 2 ^ (m + 1))`. Writing
`k = Nat.sqrt m` and `j = m - k ^ 2`, define `f x t = true` on the `m`-th dyadic
block iff `x ∈ [j / (k + 1), (j + 1) / (k + 1)]`.

Every `x ∈ [0, 1]` belongs to such a subinterval for each `k`, giving arbitrarily
large dyadic blocks where `f x t = true`, so `upperDensity {t | f x t = true} ≥ 1 / 2`.
Yet for any `b > 0`, once `1 / (k + 1) < b`, every time `t ≥ 2 ^ (K ^ 2)` satisfies
`μ {x | f x t = true} ≤ 1 / (k + 1) < b`. Thus any set `S` of `b`-popular times is
finite and has `upperDensity S = 0`, contradicting `b < upperDensity S`.
-/

open Filter MeasureTheory

namespace OMA.P_mo_152981

open OMA.S_mo_152981

abbrev X : Type := Set.Icc (0 : ℝ) 1

noncomputable def μ : Measure X := Measure.comap Subtype.val volume

lemma μ_apply_measurable {s : Set X} (hs : MeasurableSet s) :
    μ s = volume (Subtype.val '' s) := by
  have hemb : MeasurableEmbedding (Subtype.val : X → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  exact Measure.comap_apply Subtype.val Subtype.val_injective
    (fun t ht => hemb.measurableSet_image.mpr ht) volume hs

instance : IsProbabilityMeasure μ := by
  refine ⟨?_⟩
  rw [μ_apply_measurable MeasurableSet.univ, Subtype.coe_image_univ, Real.volume_Icc]
  norm_num

lemma μ_preimage_Icc_le (c d : ℝ) :
    μ (Subtype.val ⁻¹' Set.Icc c d) ≤ ENNReal.ofReal (d - c) := by
  have hm : MeasurableSet (Subtype.val ⁻¹' Set.Icc c d : Set X) :=
    measurableSet_Icc.preimage measurable_subtype_coe
  rw [μ_apply_measurable hm, ← Real.volume_Icc]
  exact measure_mono (Set.image_preimage_subset Subtype.val (Set.Icc c d))

noncomputable def f (x : X) (t : ℕ) : Bool := by
  classical
  let m := Nat.log 2 t
  let k := Nat.sqrt m
  let j := m - k ^ 2
  exact if 1 ≤ t ∧ x.1 ∈ Set.Icc ((j : ℝ) / ((k : ℝ) + 1)) (((j : ℝ) + 1) / ((k : ℝ) + 1))
    then true else false

lemma measurable_f : Measurable f := by
  classical
  rw [measurable_pi_iff]
  intro t
  let m := Nat.log 2 t
  let k := Nat.sqrt m
  let j := m - k ^ 2
  have hs : MeasurableSet {x : X | 1 ≤ t ∧
      x.1 ∈ Set.Icc ((j : ℝ) / ((k : ℝ) + 1)) (((j : ℝ) + 1) / ((k : ℝ) + 1))} := by
    by_cases ht : 1 ≤ t
    · simp only [ht, true_and]
      exact measurableSet_Icc.preimage measurable_subtype_coe
    · simp [ht]
  exact Measurable.ite hs measurable_const measurable_const

lemma sqrt_sq_add {k j : ℕ} (hj : j ≤ k) : Nat.sqrt (k ^ 2 + j) = k := by
  have h1 : k ≤ Nat.sqrt (k ^ 2 + j) := Nat.le_sqrt.mpr (by nlinarith)
  have h2 : Nat.sqrt (k ^ 2 + j) < k + 1 := Nat.sqrt_lt'.mpr (by nlinarith)
  omega

lemma exists_subinterval_mem (x : X) (k : ℕ) :
    ∃ j ≤ k, x.1 ∈ Set.Icc ((j : ℝ) / ((k : ℝ) + 1)) (((j : ℝ) + 1) / ((k : ℝ) + 1)) := by
  let j := min k ⌊x.1 * ((k : ℝ) + 1)⌋₊
  refine ⟨j, Nat.min_le_left _ _, ?_, ?_⟩
  · have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hpos]
    have hj_le : (j : ℝ) ≤ (⌊x.1 * ((k : ℝ) + 1)⌋₊ : ℝ) :=
      Nat.cast_le.mpr (Nat.min_le_right _ _)
    exact hj_le.trans (Nat.floor_le (mul_nonneg x.2.1 hpos.le))
  · have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hpos]
    by_cases hle : k ≤ ⌊x.1 * ((k : ℝ) + 1)⌋₊
    · have hj : j = k := Nat.min_eq_left hle
      rw [hj]
      nlinarith [x.2.2]
    · have hj : j = ⌊x.1 * ((k : ℝ) + 1)⌋₊ := Nat.min_eq_right (le_of_not_ge hle)
      rw [hj]
      exact le_of_lt (Nat.lt_floor_add_one _)

lemma countingRatio_le_one (S : Set ℕ) (n : ℕ) : countingRatio S n ≤ 1 := by
  classical
  unfold countingRatio
  by_cases hn : n = 0
  · simp [hn]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [div_le_one hpos]
    have hc : ((Finset.range n).filter (fun t => t ∈ S)).card ≤ (Finset.range n).card :=
      Finset.card_filter_le _ _
    rw [Finset.card_range] at hc
    exact_mod_cast hc

lemma countingRatio_nonneg (S : Set ℕ) (n : ℕ) : 0 ≤ countingRatio S n := by
  classical
  unfold countingRatio
  positivity

lemma half_le_upperDensity (x : X) : (1 / 2 : ℝ) ≤ upperDensity {t | f x t = true} := by
  classical
  have hfreq : ∃ᶠ n in atTop, (1 / 2 : ℝ) ≤ countingRatio {t | f x t = true} n := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨j, hjk, hxmem⟩ := exists_subinterval_mem x N
    let m := N ^ 2 + j
    have hsqrt : Nat.sqrt m = N := sqrt_sq_add hjk
    have hsub : m - N ^ 2 = j := by omega
    refine ⟨2 ^ (m + 1), ?_, ?_⟩
    · have hN_le_m : N ≤ m := by
        have : N ≤ N ^ 2 := by nlinarith
        omega
      have hm_lt : m < 2 ^ m := Nat.lt_two_pow_self
      have hpow : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
      omega
    · unfold countingRatio
      have hsubset : Finset.Ico (2 ^ m) (2 ^ (m + 1)) ⊆
          (Finset.range (2 ^ (m + 1))).filter (fun t => t ∈ {t | f x t = true}) := by
        intro t ht
        rw [Finset.mem_Ico] at ht
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨ht.2, ?_⟩
        have ht1 : 1 ≤ t := le_trans (Nat.one_le_pow m 2 (by norm_num)) ht.1
        have hlog1 : m ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by norm_num) ht.1
        have hlog2 : Nat.log 2 t < m + 1 := Nat.log_lt_of_lt_pow (by omega) ht.2
        have hlog : Nat.log 2 t = m := by omega
        simp only [Set.mem_ofPred_eq, f, hlog, hsqrt, hsub, ht1, hxmem, and_self, ↓reduceIte]
      have hcard : 2 ^ m ≤
          ((Finset.range (2 ^ (m + 1))).filter (fun t => t ∈ {t | f x t = true})).card := by
        have hc := Finset.card_le_card hsubset
        rw [Nat.card_Ico] at hc
        have hdiff : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by
          rw [pow_succ]
          omega
        omega
      have hpos : (0 : ℝ) < ((2 ^ (m + 1) : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos]
      have hcard_r : ((2 ^ m : ℕ) : ℝ) ≤
          (((Finset.range (2 ^ (m + 1))).filter (fun t => t ∈ {t | f x t = true})).card : ℝ) := by
        exact_mod_cast hcard
      push_cast at hcard_r ⊢
      simpa [pow_succ] using mul_le_mul_of_nonneg_right hcard_r (by norm_num : (0 : ℝ) ≤ 2)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (countingRatio {t | f x t = true}) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall (countingRatio_le_one _))⟩
  exact Filter.le_limsup_of_frequently_le hfreq hbdd

lemma upperDensity_eq_zero_of_bdd {S : Set ℕ} {M : ℕ} (hM : ∀ t ∈ S, t < M) :
    upperDensity S = 0 := by
  classical
  have hle : ∀ n : ℕ, countingRatio S n ≤ (M : ℝ) / (n : ℝ) := by
    intro n
    unfold countingRatio
    have hsub : (Finset.range n).filter (fun t => t ∈ S) ⊆ Finset.range M := by
      intro t ht
      rw [Finset.mem_filter] at ht
      exact Finset.mem_range.mpr (hM t ht.2)
    have hc : ((Finset.range n).filter (fun t => t ∈ S)).card ≤ M := by
      simpa [Finset.card_range] using Finset.card_le_card hsub
    have hcr : (((Finset.range n).filter (fun t => t ∈ S)).card : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast hc
    exact div_le_div_of_nonneg_right hcr (Nat.cast_nonneg n)
  have htend : Tendsto (countingRatio S) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ))
      (countingRatio_nonneg S) hle
  exact htend.limsup_eq

lemma measure_slice_lt {b : ℝ} (hb : 0 < b) {K : ℕ} (hK : 1 / ((K : ℝ) + 1) < b)
    {t : ℕ} (ht : 2 ^ (K ^ 2) ≤ t) :
    μ {x : X | f x t = true} < ENNReal.ofReal b := by
  classical
  let m := Nat.log 2 t
  let k := Nat.sqrt m
  let j := m - k ^ 2
  have hm : K ^ 2 ≤ m := Nat.le_log_of_pow_le (by norm_num) ht
  have hk : K ≤ k := Nat.le_sqrt.mpr (by nlinarith)
  have hsub : {x : X | f x t = true} ⊆
      Subtype.val ⁻¹' Set.Icc ((j : ℝ) / ((k : ℝ) + 1)) (((j : ℝ) + 1) / ((k : ℝ) + 1)) := by
    intro x hx
    simp only [Set.mem_ofPred_eq, f] at hx
    split_ifs at hx with hcond
    exact hcond.2
  have hμ_le : μ {x : X | f x t = true} ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    calc μ {x : X | f x t = true}
        ≤ μ (Subtype.val ⁻¹' Set.Icc ((j : ℝ) / ((k : ℝ) + 1)) (((j : ℝ) + 1) / ((k : ℝ) + 1))) :=
          measure_mono hsub
      _ ≤ ENNReal.ofReal ((((j : ℝ) + 1) / ((k : ℝ) + 1)) - ((j : ℝ) / ((k : ℝ) + 1))) :=
          μ_preimage_Icc_le _ _
      _ = ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
          congr 1
          ring
  have hinv : 1 / ((k : ℝ) + 1) < b := by
    have hk_r : (K : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hk_r) hK
  exact lt_of_le_of_lt hμ_le ((ENNReal.ofReal_lt_ofReal_iff hb).mpr hinv)

end OMA.P_mo_152981

open OMA.P_mo_152981 OMA.S_mo_152981 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_152981.main) := by
  intro hmain
  have : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨b, S, hb_pos, hb_lt, hS⟩ :=
    hmain X μ f measurable_f (1 / 2) (by norm_num) (Eventually.of_forall half_le_upperDensity)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hb_pos
  have hbdd : ∀ t ∈ S, t < 2 ^ (K ^ 2) := by
    intro t ht
    by_contra hge
    exact not_lt_of_ge (hS t ht) (measure_slice_lt hb_pos hK (not_lt.mp hge))
  have hzero : upperDensity S = 0 := upperDensity_eq_zero_of_bdd hbdd
  linarith
