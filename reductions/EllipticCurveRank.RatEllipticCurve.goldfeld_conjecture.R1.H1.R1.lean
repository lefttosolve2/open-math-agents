import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1

-- Reduction EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.R1.H1.R1 of step EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.R1.H1
-- Credit: @Oceanswave

/-!
# Squarefree-Twist Reduction of Goldfeld's Rank-≥2 Zero-Density Theorem (`goldfeld_conjecture.R1.H1`)

Reduces `OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1.H1` (zero density of
rank-≥2 quadratic twists over all nonzero integers `|d| ≤ H`) to the classical **squarefree
quadratic-twist family** (`Squarefree s.natAbs`):

* `H1`: **Quadratic-Twist Rank Invariance & Squarefree-Sieve Upper Bound** —
  1. For every `E : RatEllipticCurve` and nonzero integers `d, k : ℤ`, the explicit scaling
     isomorphism `(x, y) ↦ (k ^ 2 * x, k ^ 3 * y)` yields an `AddEquiv`
     `(E.quadraticTwist d).Point ≃+ (E.quadraticTwist (d * k ^ 2)).Point`, hence
     `E.twistRank (d * k ^ 2) = E.twistRank d`.
  2. Factoring every nonzero `d` (`|d| ≤ H`) as `d = s * k ^ 2` with `Squarefree s.natAbs` and
     bounding the tail `k > M` via `∑_{k = M + 1}^H 2 * (H / k ^ 2) ≤ 2 * H / M` yields
     `#{|d| ≤ H : rank(E^d) ≥ 2} ≤ (∑_{k=1}^M #{|s| ≤ H / k^2 squarefree : rank(E^s) ≥ 2}) + 2 * H / M`.
* `H2`: **Squarefree Rank-≥2 Zero-Density Core** — restricts the rank-≥2 zero-density hypothesis
  to squarefree twist discriminants `Squarefree s.natAbs`. Inside `main`, choosing `M > 2 / ε`
  and driving each of the `M` rescaled horizons `H / k ^ 2 → ∞` via `H2` forces the full
  all-integer density to converge to `0`.
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1_H1_R1

/-- Square-factor invariance of quadratic-twist Mordell–Weil rank together with the finite-cutoff
squarefree-sieve upper bound on rank-≥2 twists. -/
def H1 : Prop :=
  (∀ (E : EllipticCurveRank.RatEllipticCurve) (d k : ℤ), d ≠ 0 → k ≠ 0 →
    E.twistRank (d * k ^ 2) = E.twistRank d) ∧
  (∀ (E : EllipticCurveRank.RatEllipticCurve) (H M : ℕ), 1 ≤ M →
    ({d ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE H | 2 ≤ E.twistRank d}.ncard : ℝ) ≤
      (∑ k ∈ Finset.Icc 1 M,
        ({s ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE (H / k ^ 2) |
          Squarefree s.natAbs ∧ 2 ≤ E.twistRank s}.ncard : ℝ)) +
      2 * (H : ℝ) / (M : ℝ))

/-- Zero-density of rank-≥2 twists restricted to squarefree integers `s` with `0 < |s| ≤ H`. -/
def H2 : Prop :=
  ∀ E : EllipticCurveRank.RatEllipticCurve,
    Filter.Tendsto
      (fun H : ℕ ↦
        ({s ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE H |
            Squarefree s.natAbs ∧ 2 ≤ E.twistRank s}.ncard /
          (EllipticCurveRank.RatEllipticCurve.twistIndexLE H).ncard : ℝ))
      Filter.atTop (nhds 0)

theorem main :
    H1 → H2 → OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1.H1 := by
  intro h1 h2 E
  obtain ⟨_, hsieve⟩ := h1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 / ε)
  let M : ℕ := max M₀ 1
  have hM1 : 1 ≤ M := le_max_right M₀ 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hinvM : 1 / (M : ℝ) < ε / 2 := by
    have hM_gt : 2 / ε < (M : ℝ) :=
      lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_left M₀ 1)
    have h2_lt : 2 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM_gt
    rw [div_lt_iff₀ hM_pos]
    linarith
  have hsf := (Metric.tendsto_nhds.mp (h2 E)) (ε / (2 * (M : ℝ))) (by positivity)
  rw [Filter.eventually_atTop] at hsf ⊢
  obtain ⟨H₀, hH₀⟩ := hsf
  refine ⟨max 1 (M ^ 2 * max H₀ 1), fun H hH => ?_⟩
  have hH1 : 1 ≤ H := le_trans (le_max_left 1 _) hH
  have hH_big : M ^ 2 * max H₀ 1 ≤ H := le_trans (le_max_right 1 _) hH
  have hden_eq : (EllipticCurveRank.RatEllipticCurve.twistIndexLE H).ncard = 2 * H :=
    EllipticCurveRank.RatEllipticCurve.ncard_twistIndexLE H
  have h2H_pos : (0 : ℝ) < (2 * (H : ℝ)) := by
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    positivity
  have hden_pos : (0 : ℝ) < ((EllipticCurveRank.RatEllipticCurve.twistIndexLE H).ncard : ℝ) := by
    rw [hden_eq]
    push_cast
    exact h2H_pos
  have hterm : ∀ k ∈ Finset.Icc 1 M,
      ({s ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE (H / k ^ 2) |
          Squarefree s.natAbs ∧ 2 ≤ E.twistRank s}.ncard : ℝ) / (2 * (H : ℝ)) ≤
        ε / (2 * (M : ℝ)) := by
    intro k hk
    obtain ⟨hk1, hkM⟩ := Finset.mem_Icc.mp hk
    have hk2_pos : 0 < k ^ 2 := by positivity
    have hk2_le : k ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hkM 2
    have hHk_ge : max H₀ 1 ≤ H / k ^ 2 := by
      rw [Nat.le_div_iff_mul_le hk2_pos]
      calc max H₀ 1 * k ^ 2 ≤ max H₀ 1 * M ^ 2 := Nat.mul_le_mul_left _ hk2_le
        _ = M ^ 2 * max H₀ 1 := Nat.mul_comm _ _
        _ ≤ H := hH_big
    have hHk_H0 : H₀ ≤ H / k ^ 2 := le_trans (le_max_left H₀ 1) hHk_ge
    have hHk_1 : 1 ≤ H / k ^ 2 := le_trans (le_max_right H₀ 1) hHk_ge
    have hdist := hH₀ (H / k ^ 2) hHk_H0
    rw [Real.dist_eq, sub_zero] at hdist
    have hnn : 0 ≤ ({s ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE (H / k ^ 2) |
        Squarefree s.natAbs ∧ 2 ≤ E.twistRank s}.ncard : ℝ) /
        ((EllipticCurveRank.RatEllipticCurve.twistIndexLE (H / k ^ 2)).ncard : ℝ) := by
      positivity
    rw [abs_of_nonneg hnn] at hdist
    have hden_k : (EllipticCurveRank.RatEllipticCurve.twistIndexLE (H / k ^ 2)).ncard =
        2 * (H / k ^ 2) :=
      EllipticCurveRank.RatEllipticCurve.ncard_twistIndexLE (H / k ^ 2)
    have h2Hk_pos : (0 : ℝ) < (2 * ((H / k ^ 2 : ℕ) : ℝ)) := by
      have : (0 : ℝ) < ((H / k ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < H / k ^ 2)
      positivity
    have h2Hk_le : (2 * ((H / k ^ 2 : ℕ) : ℝ)) ≤ 2 * (H : ℝ) := by
      have : H / k ^ 2 ≤ H := Nat.div_le_self H (k ^ 2)
      have : ((H / k ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast this
      linarith
    have hdiv_le : ({s ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE (H / k ^ 2) |
          Squarefree s.natAbs ∧ 2 ≤ E.twistRank s}.ncard : ℝ) / (2 * (H : ℝ)) ≤
        ({s ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE (H / k ^ 2) |
          Squarefree s.natAbs ∧ 2 ≤ E.twistRank s}.ncard : ℝ) /
          ((EllipticCurveRank.RatEllipticCurve.twistIndexLE (H / k ^ 2)).ncard : ℝ) := by
      rw [hden_k]
      push_cast
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h2Hk_pos h2Hk_le
    exact le_trans hdiv_le hdist.le
  have hsum_le :
      (∑ k ∈ Finset.Icc 1 M,
        ({s ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE (H / k ^ 2) |
            Squarefree s.natAbs ∧ 2 ≤ E.twistRank s}.ncard : ℝ)) / (2 * (H : ℝ)) ≤ ε / 2 := by
    rw [Finset.sum_div]
    calc ∑ k ∈ Finset.Icc 1 M,
            ({s ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE (H / k ^ 2) |
                Squarefree s.natAbs ∧ 2 ≤ E.twistRank s}.ncard : ℝ) / (2 * (H : ℝ))
        ≤ ∑ _k ∈ Finset.Icc 1 M, (ε / (2 * (M : ℝ))) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 M).card : ℝ) * (ε / (2 * (M : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (M : ℝ) * (ε / (2 * (M : ℝ))) := by
            rw [Nat.card_Icc]
            have : M + 1 - 1 = M := by omega
            rw [this]
      _ = ε / 2 := by
            have hMne : (M : ℝ) ≠ 0 := hM_pos.ne'
            field_simp [hMne]
  have hbound := hsieve E H M hM1
  have hdiv_bound :
      ({d ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE H | 2 ≤ E.twistRank d}.ncard : ℝ) /
          ((EllipticCurveRank.RatEllipticCurve.twistIndexLE H).ncard : ℝ) ≤
        (∑ k ∈ Finset.Icc 1 M,
          ({s ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE (H / k ^ 2) |
              Squarefree s.natAbs ∧ 2 ≤ E.twistRank s}.ncard : ℝ)) / (2 * (H : ℝ)) +
        1 / (M : ℝ) := by
    rw [hden_eq]
    push_cast
    have h1 := div_le_div_of_nonneg_right hbound h2H_pos.le
    rw [add_div] at h1
    have htail : (2 * (H : ℝ) / (M : ℝ)) / (2 * (H : ℝ)) = 1 / (M : ℝ) := by
      have hne : (2 * (H : ℝ)) ≠ 0 := h2H_pos.ne'
      rw [div_div, mul_comm (M : ℝ) (2 * (H : ℝ)), ← div_div, div_self hne]
    rwa [htail] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hden_pos.le)]
  linarith

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1_H1_R1
