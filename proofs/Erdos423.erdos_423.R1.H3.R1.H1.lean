import OMAReductions.R_Erdos423_erdos_423_R1_H3_R1

/-!
# Step `Erdos423.erdos_423.R1.H3.R1.H1`: from the dyadic multiplicative bound to `a (2 ^ k) = 2 ^ k + o (2 ^ k)`

Reduction `Erdos423.erdos_423.R1.H3.R1` of step `Erdos423.erdos_423.R1.H3` (credit: @Oceanswave)
reduces the analytic statement `(a (2 ^ k) - 2 ^ k) / 2 ^ k → 0` to the pure integer bound
`m * a (2 ^ k) ≤ (m + 1) * 2 ^ k` for every `m ≥ 1` and all sufficiently large `k`.
This file proves that bridge.

The argument: fix `a` with `IsHofstadterSeq a`, ε > 0 and `m ≥ 1` with `1 / m < ε` (take
`m = ⌈ε⁻¹⌉₊ + 1`).  The hypothesis at `m` gives `K` with `m * a (2 ^ k) ≤ (m + 1) * 2 ^ k` for all
`k ≥ K`.  For such `k` there are two cases.  If `a (2 ^ k) < 2 ^ k` the truncated subtraction in
`ℕ` vanishes and the ratio is `0`.  Otherwise `a (2 ^ k) ≥ 2 ^ k`, and dividing
`m * a ≤ (m + 1) * 2 ^ k` by `m * 2 ^ k > 0` gives `(a - 2 ^ k) / 2 ^ k ≤ 1 / m < ε`; the ratio is
nonnegative since `a ≥ 2 ^ k`.  Hence the ratio is eventually in `[0, ε)`, i.e. it tends to `0`.
-/

namespace OMA.Erdos423BridgeA6

open Filter Topology
open Erdos423

/-- The step statement, copied verbatim from `reductions/Erdos423.erdos_423.R1.H3.R1.lean`. -/
def H1 : Prop :=
  (∀ a : ℕ → ℕ, IsHofstadterSeq a →
    ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      m * a (2 ^ k) ≤ (m + 1) * 2 ^ k) →
  (
    ∀ a : ℕ → ℕ, IsHofstadterSeq a →
      Tendsto (fun k : ℕ => ((a (2 ^ k) - 2 ^ k : ℕ) : ℝ) / (2 ^ k : ℝ)) atTop (𝓝 0)
  )

/-- The bridge: a dyadic multiplicative bound with every constant ratio `(m + 1) / m` implies that
the truncated `ℕ`-difference `a (2 ^ k) - 2 ^ k` is `o (2 ^ k)`. -/
theorem bridge
    (h : ∀ a : ℕ → ℕ, IsHofstadterSeq a →
      ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        m * a (2 ^ k) ≤ (m + 1) * 2 ^ k)
    (a : ℕ → ℕ) (ha : IsHofstadterSeq a) :
    Tendsto (fun k : ℕ => ((a (2 ^ k) - 2 ^ k : ℕ) : ℝ) / (2 ^ k : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- an integer `m ≥ 1` with `1 / m < ε`
  obtain ⟨m, hm1, hmε⟩ : ∃ m : ℕ, 1 ≤ m ∧ (1 : ℝ) / (m : ℝ) < ε := by
    have hpos : (0 : ℝ) < ε⁻¹ := inv_pos.2 hε
    have hc : 0 < ⌈ε⁻¹⌉₊ := Nat.ceil_pos.2 hpos
    have hc0 : (0 : ℝ) < ((⌈ε⁻¹⌉₊ : ℕ) : ℝ) := by exact_mod_cast hc
    have hle : (1 : ℝ) ≤ ε * ((⌈ε⁻¹⌉₊ : ℕ) : ℝ) := by
      have h2 : ε * ε⁻¹ ≤ ε * ((⌈ε⁻¹⌉₊ : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.le_ceil _) hε.le
      rwa [mul_inv_cancel₀ hε.ne'] at h2
    refine ⟨⌈ε⁻¹⌉₊ + 1, by omega, ?_⟩
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((⌈ε⁻¹⌉₊ + 1 : ℕ) : ℝ))]
    push_cast
    linarith
  obtain ⟨K, hK⟩ := h a ha m hm1
  -- the key bound, valid for all `k ≥ K`
  have key : ∀ k : ℕ, K ≤ k →
      ((a (2 ^ k) - 2 ^ k : ℕ) : ℝ) / (2 ^ k : ℝ) ≤ 1 / (m : ℝ) := by
    intro k hk
    have hH : m * a (2 ^ k) ≤ (m + 1) * 2 ^ k := hK k hk
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hcast : (m : ℝ) * (a (2 ^ k) : ℝ) ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ k := by
      exact_mod_cast hH
    have hden : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by
      push_cast
      ring
    rcases lt_or_ge (a (2 ^ k)) (2 ^ k) with hlt | hge
    · -- the truncated subtraction vanishes
      have h0 : a (2 ^ k) - 2 ^ k = 0 := Nat.sub_eq_zero_of_le hlt.le
      rw [h0, Nat.cast_zero, zero_div]
      positivity
    · -- `a (2 ^ k) ≥ 2 ^ k`: divide the integer bound by `m * 2 ^ k`
      have hsub : ((a (2 ^ k) - 2 ^ k : ℕ) : ℝ) = (a (2 ^ k) : ℝ) - (2 : ℝ) ^ k := by
        rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsub]
      have hle : (a (2 ^ k) : ℝ) - (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k / (m : ℝ) := by
        rw [le_div_iff₀ hm0]
        nlinarith [hcast]
      calc ((a (2 ^ k) : ℝ) - (2 : ℝ) ^ k) / (2 : ℝ) ^ k
          ≤ ((2 : ℝ) ^ k / (m : ℝ)) / (2 : ℝ) ^ k :=
            div_le_div_of_nonneg_right hle h2.le
        _ = 1 / (m : ℝ) := by
            have h2' : (2 : ℝ) ^ k ≠ 0 := ne_of_gt h2
            have hm' : (m : ℝ) ≠ 0 := ne_of_gt hm0
            field_simp
  refine ⟨K, fun k hk => ?_⟩
  have hle := key k hk
  have hnn : (0 : ℝ) ≤ ((a (2 ^ k) - 2 ^ k : ℕ) : ℝ) / (2 ^ k : ℝ) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact lt_of_le_of_lt hle hmε

end OMA.Erdos423BridgeA6

open OMA.Erdos423BridgeA6 in
theorem OMA.solution : OMA.R_Erdos423_erdos_423_R1_H3_R1.H1 := by
  intro h a ha
  exact bridge h a ha
