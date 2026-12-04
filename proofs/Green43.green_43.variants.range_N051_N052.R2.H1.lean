import OMAReductions.R_Green43_green_43_variants_range_N051_N052_R2

/-!
# The linear lower bound implies the `N^{1-o(1)}` lower bound for the sieved set

Let `S(N, a)` be the number of `n ∈ [1, N]` that satisfy `n ≡ a(p) (mod p)` for at least one
prime `p` with `lo N ≤ p < hi N`, and suppose that some constant `c > 0` satisfies
`c N ≤ S(N, a)` for all sufficiently large `N` and every choice of residues `a`. We show that
then, for every `ε > 0`, one has `N^{1-ε} ≤ S(N, a)` for all sufficiently large `N` and every
`a`.

The mathematical content is the comparison of the two exponents. Fix `ε > 0`. Since
`N^{1-ε} = N * N^{-ε} = N / N^{ε}`, the bound `N^{1-ε} ≤ c N` follows as soon as
`N^{-ε} ≤ c`, which is the same as `c * N^{ε} ≥ 1`: multiply `N^{-ε} = (N^{ε})^{-1} ≤ c` by the
nonnegative factor `N` to get `N^{1-ε} ≤ c N`, and then use the assumed linear bound. The
condition `c * N^{ε} ≥ 1` holds for all `N` beyond an explicit threshold, namely
`N ≥ (1/c)^{1/ε}`. Indeed `x ↦ x^{ε}` is monotone on `[0, ∞)` and
`((1/c)^{1/ε})^{ε} = (1/c)^{(1/ε)·ε} = 1/c` because `1/ε ≠ 0`, so `N ≥ (1/c)^{1/ε}` gives
`N^{ε} ≥ 1/c` and hence `c * N^{ε} ≥ c * (1/c) = 1`. Since `(1/c)^{1/ε}` is a fixed real number
once `ε` and `c` are fixed, the passage to the filter `atTop` is immediate, and the case `N = 0`
(where `N^{-ε}` is not meaningful as a reciprocal) is removed by requiring `N ≥ 1`.

Thus the quantification over `ε` in `N^{1-o(1)}` costs nothing once a linear bound is available:
each `ε > 0` only pushes the threshold to `max 1 (1/c)^{1/ε}`, and no uniformity in `ε` of that
threshold is required. The transfer is uniform in the residue choice `a`, since it only uses the
assumed bound pointwise in `a`.
-/

namespace OMAGreen43RangeN051N052R2

/-- For `c > 0` and `ε > 0`, all `N ≥ (1/c)^{1/ε}` satisfy `c * N^ε ≥ 1`. -/
lemma one_le_mul_rpow_of_ge {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) {N : ℝ}
    (hN : (1 / c) ^ (1 / ε) ≤ N) : 1 ≤ c * N ^ ε := by
  have hbase : (0 : ℝ) ≤ 1 / c := by positivity
  have hpow : ((1 / c) ^ (1 / ε)) ^ ε = 1 / c := by
    rw [← Real.rpow_mul hbase, div_mul_cancel₀ _ hε.ne', Real.rpow_one]
  have hle : 1 / c ≤ N ^ ε := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) hN hε.le
    rwa [hpow] at h
  have hmul : c * (1 / c) ≤ c * N ^ ε := mul_le_mul_of_nonneg_left hle hc.le
  rwa [mul_one_div, div_self hc.ne'] at hmul

/-- A uniform linear lower bound on a family implies the uniform `N^{1-ε}` lower bound. -/
lemma linear_le_implies_rpow_le {ι : Type*} {F : ℕ → ι → ℝ}
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, ∀ i : ι, c * (N : ℝ) ≤ F N i) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, ∀ i : ι, (N : ℝ) ^ (1 - ε) ≤ F N i := by
  obtain ⟨c, hc, hF⟩ := h
  intro ε hε
  have hthreshold : ∀ᶠ N : ℕ in Filter.atTop, (1 / c) ^ (1 / ε) ≤ (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop ⌈(1 / c) ^ (1 / ε)⌉₊] with N hN
    have h1 : (1 / c) ^ (1 / ε) ≤ ((⌈(1 / c) ^ (1 / ε)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h2 : ((⌈(1 / c) ^ (1 / ε)⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  filter_upwards [hF, hthreshold, Filter.eventually_ge_atTop (1 : ℕ)] with N hFN hNthr hN1
  intro i
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℕ) < N := hN1
    exact_mod_cast this
  have hone : (1 : ℝ) ≤ c * (N : ℝ) ^ ε := one_le_mul_rpow_of_ge hc hε hNthr
  have hpowpos : (0 : ℝ) < (N : ℝ) ^ ε := Real.rpow_pos_of_pos hNpos ε
  have hneg : (N : ℝ) ^ (-ε) ≤ c := by
    rw [Real.rpow_neg hNpos.le]
    refine (inv_le_iff_one_le_mul₀' hpowpos).mpr ?_
    calc (1 : ℝ) ≤ c * (N : ℝ) ^ ε := hone
      _ = (N : ℝ) ^ ε * c := by ring
  have hsplit : (N : ℝ) ^ (1 - ε) = (N : ℝ) * (N : ℝ) ^ (-ε) := by
    rw [show (1 : ℝ) - ε = 1 + (-ε) by ring, Real.rpow_add hNpos, Real.rpow_one]
  rw [hsplit]
  calc (N : ℝ) * (N : ℝ) ^ (-ε) ≤ (N : ℝ) * c := mul_le_mul_of_nonneg_left hneg hNpos.le
    _ = c * (N : ℝ) := by ring
    _ ≤ F N i := hFN i

end OMAGreen43RangeN051N052R2

theorem OMA.solution : OMA.R_Green43_green_43_variants_range_N051_N052_R2.H1 := by
  intro h ε hε
  exact OMAGreen43RangeN051N052R2.linear_le_implies_rpow_le h ε hε
