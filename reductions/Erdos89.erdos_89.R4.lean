import FormalConjectures.ErdosProblems.«89»
import Mathlib

/-!
# Weighted Elekes–Sharir distance-energy reduction for Erdős Problem 89

Reduces Erdős's distinct distances conjecture (`n / √(log n) = O(g(n))`) via the
exact variational (weighted Elekes–Sharir) distance-quadruple principle:
- `H1`: Weighted distance-quadruple Cauchy–Schwarz inequality — for every finite
  `P : Finset ℝ²` and every pair weight `w : ℝ² × ℝ² → ℝ`,
  `(∑ e ∈ P.offDiag, w e)² ≤ distinctDistances P * Q_w(P)`, where
  `Q_w(P) = ∑ e₁ ∈ P.offDiag, ∑ e₂ ∈ P.offDiag, if dist e₁.1 e₁.2 = dist e₂.1 e₂.2 then w e₁ * w e₂ else 0`.
- `H2`: Open weighted Elekes–Sharir core — existence of `c > 0` and `N₀` such that
  every `P : Finset ℝ²` with `|P| ≥ N₀` admits a pair weight `w` with nonzero total
  weight and `c * |P| * Q_w(P) ≤ √(log |P|) * (∑ w)²`.

Unlike the unweighted `L²` distance energy `w ≡ 1` (which fails on the `√n × √n`
integer grid by a factor of `√(log n)`), the weighted variational inequality is
sharp with zero loss (equality in `H1` is attained on every point set `P` by
assigning weight `1 / r_P(dist e)` to each pair `e`).
-/

namespace OMA.R_Erdos89_erdos_89_R4

open Filter EuclideanGeometry Finset
open scoped Classical

/-- Weighted distance-quadruple Cauchy–Schwarz inequality on `P.offDiag`. -/
def H1 : Prop :=
  ∀ (P : Finset ℝ²) (w : ℝ² × ℝ² → ℝ),
    (∑ e ∈ P.offDiag, w e) ^ 2 ≤
      (distinctDistances P : ℝ) *
        ∑ e₁ ∈ P.offDiag, ∑ e₂ ∈ P.offDiag,
          if dist e₁.1 e₁.2 = dist e₂.1 e₂.2 then w e₁ * w e₂ else 0

/-- Open weighted Elekes–Sharir distance-energy core: every sufficiently large planar
set `P` admits a pair weight `w` with `c * |P| * Q_w(P) ≤ √(log |P|) * (∑ w)²`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ P : Finset ℝ², N₀ ≤ P.card →
    ∃ w : ℝ² × ℝ² → ℝ,
      0 < (∑ e ∈ P.offDiag, w e) ^ 2 ∧
      c * (P.card : ℝ) *
        (∑ e₁ ∈ P.offDiag, ∑ e₂ ∈ P.offDiag,
          if dist e₁.1 e₁.2 = dist e₂.1 e₂.2 then w e₁ * w e₂ else 0) ≤
        Real.sqrt (Real.log (P.card : ℝ)) * (∑ e ∈ P.offDiag, w e) ^ 2

theorem main : H1 → H2 → type_of% @Erdos89.erdos_89 := by
  intro h1 h2
  obtain ⟨c, hc, N₀, hcore⟩ := h2
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 / c, ?_⟩
  filter_upwards [eventually_ge_atTop (max N₀ 2)] with n hn
  have hnN0 : N₀ ≤ n := (le_max_left N₀ 2).trans hn
  have hn2 : 2 ≤ n := (le_max_right N₀ 2).trans hn
  -- Realize `minimalDistinctDistances ℝ² n` by some `n`-point set `P : Finset ℝ²`.
  let S₀ : Finset ℝ² := (Finset.range n).image (fun k : ℕ =>
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => if i = 0 then (k : ℝ) else 0))
  have hS₀_card : S₀.card = n := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range n
    · intro a b hab
      have h0 := congrArg (fun v : ℝ² => v 0) hab
      simp only [WithLp.equiv_symm_apply, ↓reduceIte, Nat.cast_inj] at h0
      exact h0
  have hne : {d : ℕ | ∃ P : Finset ℝ², P.card = n ∧ distinctDistances P = d}.Nonempty :=
    ⟨distinctDistances S₀, S₀, hS₀_card, rfl⟩
  have hmem := Nat.sInf_mem hne
  obtain ⟨P, hPcard, hPdist⟩ := hmem
  have hPge : N₀ ≤ P.card := hPcard ▸ hnN0
  obtain ⟨w, hSpos, hQle⟩ := hcore P hPge
  have hcs := h1 P w
  let S := ∑ e ∈ P.offDiag, w e
  let Q := ∑ e₁ ∈ P.offDiag, ∑ e₂ ∈ P.offDiag,
    if dist e₁.1 e₁.2 = dist e₂.1 e₂.2 then w e₁ * w e₂ else 0
  have hSpos' : 0 < S ^ 2 := hSpos
  have hcs' : S ^ 2 ≤ (distinctDistances P : ℝ) * Q := hcs
  have hQle' : c * (P.card : ℝ) * Q ≤ Real.sqrt (Real.log (P.card : ℝ)) * S ^ 2 := hQle
  have hD_nonneg : (0 : ℝ) ≤ (distinctDistances P : ℝ) := Nat.cast_nonneg _
  have hQ_pos : 0 < Q := by
    by_contra hQle0
    push Not at hQle0
    have hmul : (distinctDistances P : ℝ) * Q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD_nonneg hQle0
    linarith
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hmain_ineq : c * (n : ℝ) * Q ≤ Real.sqrt (Real.log (n : ℝ)) * (distinctDistances P : ℝ) * Q := by
    rw [hPcard] at hQle'
    calc c * (n : ℝ) * Q
        ≤ Real.sqrt (Real.log (n : ℝ)) * S ^ 2 := hQle'
      _ ≤ Real.sqrt (Real.log (n : ℝ)) * ((distinctDistances P : ℝ) * Q) :=
          mul_le_mul_of_nonneg_left hcs' hsqrt_pos.le
      _ = Real.sqrt (Real.log (n : ℝ)) * (distinctDistances P : ℝ) * Q := by ring
  have hcn : c * (n : ℝ) ≤ Real.sqrt (Real.log (n : ℝ)) * (distinctDistances P : ℝ) :=
    le_of_mul_le_mul_right hmain_ineq hQ_pos
  have hgoal : (n : ℝ) / Real.sqrt (Real.log (n : ℝ)) ≤ (1 / c) * (distinctDistances P : ℝ) := by
    rw [div_le_iff₀ hsqrt_pos]
    calc (n : ℝ) = (1 / c) * (c * (n : ℝ)) := by field_simp [hc.ne']
      _ ≤ (1 / c) * (Real.sqrt (Real.log (n : ℝ)) * (distinctDistances P : ℝ)) :=
          mul_le_mul_of_nonneg_left hcn (by positivity)
      _ = (1 / c) * (distinctDistances P : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by ring
  change ‖(n : ℝ) / Real.sqrt (Real.log (n : ℝ))‖ ≤ (1 / c) * ‖(minimalDistinctDistances ℝ² n : ℝ)‖
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  unfold minimalDistinctDistances
  rw [← hPdist]
  exact hgoal

end OMA.R_Erdos89_erdos_89_R4
