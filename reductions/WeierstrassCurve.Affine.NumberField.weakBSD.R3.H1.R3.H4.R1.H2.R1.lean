import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1
import Mathlib

/-!
# Dyadic Grid Boundedness and Interval Oscillation Reduction for Weighted Mellin Theta Series

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H4.R1.H2` (boundedness as
`t → 0⁺` of the weighted exponential series `F_m(t) = ∑' n, (n+1)^m * E.LFunction(n+1) * exp(-(n+1)*t)`
for some `m ≥ N` over non-totally-real, non-CM number fields) to two canonical analytic steps:

- `H1` (Dyadic grid boundedness): there exists `m ≥ N` such that `F_m(2⁻¹ ^ k)` is uniformly
  bounded over all dyadic scales `k : ℕ`.
- `H2` (Dyadic interval oscillation control): whenever `F_m(2⁻¹ ^ k)` is uniformly bounded
  on the dyadic grid, the oscillation `‖F_m(t) - F_m(2⁻¹ ^ k)‖` is uniformly bounded across
  every dyadic shell `t ∈ [2⁻¹ ^ (k + 1), 2⁻¹ ^ k]`.

In `main`, we locate the dyadic shell `2⁻¹ ^ (k + 1) ≤ t ≤ 2⁻¹ ^ k` for every `t ∈ (0, 1]`
and apply the triangle inequality to obtain `F_m =O[𝓝[>] 0] fun _ ↦ (1 : ℝ)`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H2_R1

open Filter Topology NumberField Asymptotics

private lemma exists_dyadic_shell {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ k : ℕ, (2 : ℝ)⁻¹ ^ (k + 1) ≤ t ∧ t ≤ (2 : ℝ)⁻¹ ^ k := by
  have hlog_nonneg : 0 ≤ -Real.logb 2 t := by
    have hle : Real.logb 2 t ≤ 0 := Real.logb_nonpos (by norm_num) (le_of_lt ht0) ht1
    linarith
  let k : ℕ := Nat.floor (-Real.logb 2 t)
  refine ⟨k, ?_, ?_⟩
  · have hlt : -Real.logb 2 t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlog : -((k : ℝ) + 1) < Real.logb 2 t := by linarith
    have h2 : (2 : ℝ) ^ (-((k : ℝ) + 1)) ≤ (2 : ℝ) ^ (Real.logb 2 t) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hlog)
    rw [Real.rpow_logb (by norm_num) (by norm_num) ht0] at h2
    have heq : (2 : ℝ)⁻¹ ^ (k + 1) = (2 : ℝ) ^ (-((k : ℝ) + 1)) := by
      rw [inv_pow, Real.rpow_neg (by norm_num)]
      norm_cast
    linarith
  · have hle : (k : ℝ) ≤ -Real.logb 2 t := Nat.floor_le hlog_nonneg
    have hlog : Real.logb 2 t ≤ -(k : ℝ) := by linarith
    have h2 : (2 : ℝ) ^ (Real.logb 2 t) ≤ (2 : ℝ) ^ (-(k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
    rw [Real.rpow_logb (by norm_num) (by norm_num) ht0] at h2
    have heq : (2 : ℝ)⁻¹ ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by
      rw [inv_pow, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    linarith

/-- Uniform boundedness of the weighted exponential series `F_m` along the dyadic grid
`t_k = 2⁻¹ ^ k` for some degree `m ≥ N`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], ¬ IsTotallyReal K → ¬ IsCMField K →
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∃ C : ℝ, ∀ k : ℕ,
      ‖∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ m * (E.LFunction (n + 1) : ℂ) *
        Real.exp (-((n + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k)‖ ≤ C

/-- Uniform oscillation bound on dyadic shells `[2⁻¹ ^ (k + 1), 2⁻¹ ^ k]` for any weighted
exponential series `F_m` that is uniformly bounded on the dyadic grid. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], ¬ IsTotallyReal K → ¬ IsCMField K →
    ∀ m : ℕ,
      (∃ C : ℝ, ∀ k : ℕ,
        ‖∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ m * (E.LFunction (n + 1) : ℂ) *
          Real.exp (-((n + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k)‖ ≤ C) →
      ∃ D : ℝ, ∀ (k : ℕ) (t : ℝ), (2 : ℝ)⁻¹ ^ (k + 1) ≤ t → t ≤ (2 : ℝ)⁻¹ ^ k →
        ‖(∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ m * (E.LFunction (n + 1) : ℂ) *
            Real.exp (-((n + 1 : ℕ) : ℝ) * t)) -
          (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ m * (E.LFunction (n + 1) : ℂ) *
            Real.exp (-((n + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ k))‖ ≤ D

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1.H2 := by
  intro h1 h2 K _ _ _ E _ htr hcm N
  obtain ⟨m, hmN, C, hC⟩ := h1 K E htr hcm N
  obtain ⟨D, hD⟩ := h2 K E htr hcm m ⟨C, hC⟩
  refine ⟨m, hmN, ?_⟩
  let F : ℝ → ℂ := fun t ↦
    ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ m * (E.LFunction (n + 1) : ℂ) *
      Real.exp (-((n + 1 : ℕ) : ℝ) * t)
  refine IsBigO.of_bound (D + C) ?_
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  refine Filter.mem_of_superset hmem fun t ht ↦ ?_
  obtain ⟨k, hk1, hk2⟩ := exists_dyadic_shell ht.1 (le_of_lt ht.2)
  have hosc : ‖F t - F ((2 : ℝ)⁻¹ ^ k)‖ ≤ D := hD k t hk1 hk2
  have hgrid : ‖F ((2 : ℝ)⁻¹ ^ k)‖ ≤ C := hC k
  have htri : ‖F t‖ ≤ ‖F t - F ((2 : ℝ)⁻¹ ^ k)‖ + ‖F ((2 : ℝ)⁻¹ ^ k)‖ := by
    simpa [sub_add_cancel] using norm_add_le (F t - F ((2 : ℝ)⁻¹ ^ k)) (F ((2 : ℝ)⁻¹ ^ k))
  change ‖F t‖ ≤ (D + C) * ‖(1 : ℝ)‖
  simpa only [norm_one, mul_one] using le_trans htri (add_le_add hosc hgrid)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1_H2_R1
