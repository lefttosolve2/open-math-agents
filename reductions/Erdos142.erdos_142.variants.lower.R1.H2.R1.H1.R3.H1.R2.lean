import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R2 of Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1
-- Credit: @Narden91

/-!
# Iterated Progression-Nesting Amplification and Zero-Dimensional Patch Realization

This reduction proves the amplified polynomial-patch source
`OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3.H1` without passing through
prime-interval polynomial-patch squaring. Instead, it separates single-step progression
density increments at sub-quarter-power log-length loss for `k = 4` (`H1`) and `k ≥ 5` (`H2`),
and proves unconditionally in `main`:

1. **Nested progression composition & AP pullback:** composing arithmetic progressions
   `n ↦ a + q * n` preserves positivity of step, containment in `[1, N]`, `k`-AP-freeness,
   and exact density transfer between `[1, M]` and `range M`.
2. **Iterated density amplification (`amplify_density`):** iterating `r = ⌈(log 2 + p^(1/2)) / log(1 + δ)⌉ + 1`
   single-step increments (with early exit if relative density exceeds `1/2`) produces a single
   subprogression `P = {a + q * n : n < M}` of `[1, N]` with density at least
   `2 * exp(p^(1/2)) * (|S| / N)` and total log-length loss at most `r * exp(D₀ * p^(1/4))`.
3. **Asymptotic budget domination:** with `ν = 1/2` (budget exponent `1 - ν/2 = 3/4 > 1/4`)
   and `U = max (r * exp(D₀ * p^(1/4))) (p + 1)`, every resource bound (`log U ≤ D * p^(1/4) * log(2 + p)`,
   `log N - U ≤ log M`, and `exp(-U) ≤ exp(p^(1/2)) * (|S| / N)`) holds for all `p ≥ p₀`.
4. **Zero-dimensional polynomial-patch realization (`d = 0`, `Φ = fun _ => 1`, `L = 0`):**
   the lattice sum over `Fin 0 → ℤ` evaluates to `1` (`tsum_unique`), converting the amplified
   subprogression density excess `(|S ∩ P| / M) - G * (|S| / N) ≥ exp(-U)` directly into the
   exact `PolynomialPatch` correlation inequality required by the target.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2

open Filter
open scoped BigOperators

/-- Single-step density increment for `4`-AP-free sets at sub-quarter-power log-length loss:
any `4`-AP-free `A ⊆ [1, M]` with density at most `1/2` and `exp(D₀ * p^(1/4)) + log 2 ≤ log M`
passes to a subprogression of `[1, M]` of length `M' ≥ 2` with `log M' ≥ log M - exp(D₀ * p^(1/4))`
on which the relative density grows by at least `1 + δ`. -/
def H1 : Prop :=
  ∃ δ D₀ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < D₀ ∧
    ∀ (M : ℕ) (A : Finset ℕ), 2 ≤ M → A ⊆ Finset.Icc 1 M → 0 < A.card → 2 * A.card ≤ M →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, a + i * d ∈ A) →
      Real.exp (D₀ * (max 2 (Real.log (2 * (M : ℝ) / (A.card : ℝ)))) ^ (1 / 4 : ℝ)) +
          Real.log 2 ≤ Real.log (M : ℝ) →
      ∃ a q M' : ℕ, 0 < q ∧ 2 ≤ M' ∧
        (∀ n < M', a + q * n ∈ Finset.Icc 1 M) ∧
        Real.log (M : ℝ) -
            Real.exp (D₀ * (max 2 (Real.log (2 * (M : ℝ) / (A.card : ℝ)))) ^ (1 / 4 : ℝ)) ≤
          Real.log (M' : ℝ) ∧
        (1 + δ) * ((A.card : ℝ) / (M : ℝ)) ≤
          (((Finset.range M').filter (fun n => a + q * n ∈ A)).card : ℝ) / (M' : ℝ)

/-- Single-step density increment for `k`-AP-free sets (`k ≥ 5`) at sub-quarter-power log-length
loss: for every `k ≥ 5`, any `k`-AP-free `A ⊆ [1, M]` with density at most `1/2` and
`exp(D₀ * p^(1/4)) + log 2 ≤ log M` passes to a subprogression of length `M' ≥ 2` with
`log M' ≥ log M - exp(D₀ * p^(1/4))` on which the relative density grows by at least `1 + δ`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ δ D₀ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < D₀ ∧
    ∀ (M : ℕ) (A : Finset ℕ), 2 ≤ M → A ⊆ Finset.Icc 1 M → 0 < A.card → 2 * A.card ≤ M →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
      Real.exp (D₀ * (max 2 (Real.log (2 * (M : ℝ) / (A.card : ℝ)))) ^ (1 / 4 : ℝ)) +
          Real.log 2 ≤ Real.log (M : ℝ) →
      ∃ a q M' : ℕ, 0 < q ∧ 2 ≤ M' ∧
        (∀ n < M', a + q * n ∈ Finset.Icc 1 M) ∧
        Real.log (M : ℝ) -
            Real.exp (D₀ * (max 2 (Real.log (2 * (M : ℝ) / (A.card : ℝ)))) ^ (1 / 4 : ℝ)) ≤
          Real.log (M' : ℝ) ∧
        (1 + δ) * ((A.card : ℝ) / (M : ℝ)) ≤
          (((Finset.range M').filter (fun n => a + q * n ∈ A)).card : ℝ) / (M' : ℝ)

section Proof

private lemma card_Icc_filter_eq_range_filter (M a q : ℕ) (S : Finset ℕ) :
    ((Finset.Icc 1 M).filter (fun x => a + q * (x - 1) ∈ S)).card =
      ((Finset.range M).filter (fun n => a + q * n ∈ S)).card := by
  refine Finset.card_bij (fun x _ => x - 1) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hx.2⟩
  · intro x hx y hy hxy
    rw [Finset.mem_filter, Finset.mem_Icc] at hx hy
    omega
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    refine ⟨n + 1, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, by simpa using hn.2⟩

private lemma ap_pullback_prog {k a q M : ℕ} {S : Finset ℕ} (hk : 0 < k) (hq : 0 < q)
    (hfree : ¬ ∃ u d : ℕ, 0 < d ∧ ∀ i < k, u + i * d ∈ S) :
    ¬ ∃ u d : ℕ, 0 < d ∧ ∀ i < k,
        u + i * d ∈ (Finset.Icc 1 M).filter (fun x => a + q * (x - 1) ∈ S) := by
  rintro ⟨u, d, hd, hAP⟩
  have hu0 := Finset.mem_filter.mp (hAP 0 hk)
  have hu1 : 1 ≤ u := by
    have := (Finset.mem_Icc.mp hu0.1).1
    simpa using this
  refine hfree ⟨a + q * (u - 1), d * q, Nat.mul_pos hd hq, fun i hi => ?_⟩
  have hmem := (Finset.mem_filter.mp (hAP i hi)).2
  have heq : a + q * (u - 1) + i * (d * q) = a + q * (u + i * d - 1) := by
    have hsub : u + i * d - 1 = (u - 1) + i * d := by omega
    rw [hsub, Nat.mul_add]
    ring
  rwa [heq]

private lemma amplify_density {k N : ℕ} {S : Finset ℕ} {δ D₀ p : ℝ}
    (hk : 4 ≤ k) (hδ0 : 0 < δ) (hD0 : 0 < D₀) (hN2 : 2 ≤ N)
    (hS : S ⊆ Finset.Icc 1 N) (hScard : 0 < S.card)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S)
    (hp : p = max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))))
    (hstep : ∀ (M : ℕ) (A : Finset ℕ), 2 ≤ M → A ⊆ Finset.Icc 1 M → 0 < A.card →
      2 * A.card ≤ M → (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
      Real.exp (D₀ * (max 2 (Real.log (2 * (M : ℝ) / (A.card : ℝ)))) ^ (1 / 4 : ℝ)) +
          Real.log 2 ≤ Real.log (M : ℝ) →
      ∃ a q M' : ℕ, 0 < q ∧ 2 ≤ M' ∧
        (∀ n < M', a + q * n ∈ Finset.Icc 1 M) ∧
        Real.log (M : ℝ) -
            Real.exp (D₀ * (max 2 (Real.log (2 * (M : ℝ) / (A.card : ℝ)))) ^ (1 / 4 : ℝ)) ≤
          Real.log (M' : ℝ) ∧
        (1 + δ) * ((A.card : ℝ) / (M : ℝ)) ≤
          (((Finset.range M').filter (fun n => a + q * n ∈ A)).card : ℝ) / (M' : ℝ)) :
    ∀ r : ℕ,
      ((r : ℝ) + 1) * Real.exp (D₀ * p ^ (1 / 4 : ℝ)) + Real.log 2 ≤ Real.log (N : ℝ) →
      ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧
        (∀ n < M, a + q * n ∈ Finset.Icc 1 N) ∧
        Real.log (N : ℝ) - (r : ℝ) * Real.exp (D₀ * p ^ (1 / 4 : ℝ)) ≤ Real.log (M : ℝ) ∧
        min ((1 : ℝ) / 2) ((1 + δ) ^ r * ((S.card : ℝ) / (N : ℝ))) ≤
          (((Finset.range M).filter (fun n => a + q * n ∈ S)).card : ℝ) / (M : ℝ) := by
  set L : ℝ := Real.exp (D₀ * p ^ (1 / 4 : ℝ))
  have hLpos : 0 < L := Real.exp_pos _
  have hp2 : (2 : ℝ) ≤ p := hp ▸ le_max_left _ _
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hSR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hScard
  have hα_pos : 0 < (S.card : ℝ) / (N : ℝ) := div_pos hSR hNR
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, 1, N, Nat.one_pos, hN2, fun n hn => Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      by simp, ?_⟩
    have hcard_eq : ((Finset.range N).filter (fun n => 1 + 1 * n ∈ S)).card = S.card := by
      have h1 := card_Icc_filter_eq_range_filter N 1 1 S
      have h2 : (Finset.Icc 1 N).filter (fun x => 1 + 1 * (x - 1) ∈ S) = S := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hx1, _⟩, hxS⟩
          have : 1 + 1 * (x - 1) = x := by omega
          rwa [this] at hxS
        · intro hxS
          have hxI := Finset.mem_Icc.mp (hS hxS)
          refine ⟨hxI, ?_⟩
          have : 1 + 1 * (x - 1) = x := by omega
          rwa [this]
      rw [h2] at h1
      exact h1.symm
    rw [hcard_eq, pow_zero, one_mul]
    exact min_le_right _ _
  | succ r ih =>
    intro hbud
    have hbud_prev : ((r : ℝ) + 1) * L + Real.log 2 ≤ Real.log (N : ℝ) := by
      have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hbud
      linarith
    obtain ⟨a, q, M, hq, hM2, hprog, hlogM, hdens⟩ := ih hbud_prev
    have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    set A : Finset ℕ := (Finset.Icc 1 M).filter (fun x => a + q * (x - 1) ∈ S)
    have hAsub : A ⊆ Finset.Icc 1 M := Finset.filter_subset _ _
    have hAcard_eq : A.card = ((Finset.range M).filter (fun n => a + q * n ∈ S)).card :=
      card_Icc_filter_eq_range_filter M a q S
    by_cases hhalf : (1 : ℝ) / 2 ≤ (A.card : ℝ) / (M : ℝ)
    · refine ⟨a, q, M, hq, hM2, hprog, ?_, ?_⟩
      · have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith
      · rw [← hAcard_eq]
        exact le_trans (min_le_left _ _) hhalf
    · push Not at hhalf
      have h2A : 2 * A.card ≤ M := by
        have hR : 2 * (A.card : ℝ) < (M : ℝ) := by
          have := (div_lt_iff₀ hMR).mp hhalf
          linarith
        have hle : ((2 * A.card : ℕ) : ℝ) ≤ (M : ℝ) := by push_cast; linarith
        exact_mod_cast hle
      have hdens_ge : (1 + δ) ^ r * ((S.card : ℝ) / (N : ℝ)) ≤ (A.card : ℝ) / (M : ℝ) := by
        rw [hAcard_eq]
        rcases min_cases ((1 : ℝ) / 2) ((1 + δ) ^ r * ((S.card : ℝ) / (N : ℝ))) with
          ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin] at hdens
          rw [hAcard_eq] at hhalf
          linarith
        · rwa [hmin] at hdens
      have h1δ_pos : (0 : ℝ) < 1 + δ := by linarith
      have hAposR : (0 : ℝ) < (A.card : ℝ) := by
        have hpos : 0 < (1 + δ) ^ r * ((S.card : ℝ) / (N : ℝ)) :=
          mul_pos (pow_pos h1δ_pos r) hα_pos
        have hdiv : 0 < (A.card : ℝ) / (M : ℝ) := lt_of_lt_of_le hpos hdens_ge
        by_contra hle
        push Not at hle
        have := div_nonpos_of_nonpos_of_nonneg hle hMR.le
        linarith
      have hApos : 0 < A.card := by exact_mod_cast hAposR
      have hdens_ge_α : (S.card : ℝ) / (N : ℝ) ≤ (A.card : ℝ) / (M : ℝ) := by
        have hpow1 : (1 : ℝ) ≤ (1 + δ) ^ r := one_le_pow₀ (by linarith)
        have := mul_le_mul_of_nonneg_right hpow1 hα_pos.le
        linarith
      set pA : ℝ := max 2 (Real.log (2 * (M : ℝ) / (A.card : ℝ)))
      have hpA_le_p : pA ≤ p := by
        rw [hp]
        refine max_le_max_left 2 ?_
        apply Real.log_le_log (by positivity)
        have hcross : (S.card : ℝ) * (M : ℝ) ≤ (A.card : ℝ) * (N : ℝ) := by
          have := (div_le_div_iff₀ hNR hMR).mp hdens_ge_α
          linarith
        rw [div_le_div_iff₀ hAposR hSR]
        linarith
      have hpA_nonneg : 0 ≤ pA := le_trans (by norm_num) (le_max_left 2 _)
      have hLA_le : Real.exp (D₀ * pA ^ (1 / 4 : ℝ)) ≤ L := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hpA_nonneg hpA_le_p (by norm_num)) hD0.le
      have hM_bud : Real.exp (D₀ * pA ^ (1 / 4 : ℝ)) + Real.log 2 ≤ Real.log (M : ℝ) := by
        have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hbud
        linarith
      have hAfree := ap_pullback_prog (a := a) (M := M) (by omega : 0 < k) hq hfree
      obtain ⟨a', q', M', hq', hM'2, hprog', hlogM', hboost⟩ :=
        hstep M A hM2 hAsub hApos h2A hAfree hM_bud
      have ha'1 : 1 ≤ a' := by
        have := (Finset.mem_Icc.mp (hprog' 0 (by omega))).1
        simpa using this
      refine ⟨a + q * (a' - 1), q * q', M', Nat.mul_pos hq hq', hM'2, ?_, ?_, ?_⟩
      · intro n hn
        have hnI := Finset.mem_Icc.mp (hprog' n hn)
        have hidx : a' + q' * n - 1 < M := by omega
        have heq : a + q * (a' - 1) + q * q' * n = a + q * (a' + q' * n - 1) := by
          have hsub : a' + q' * n - 1 = (a' - 1) + q' * n := by omega
          rw [hsub, Nat.mul_add]
          ring
        rw [heq]
        exact hprog (a' + q' * n - 1) hidx
      · have hcast : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith
      · have hfilt_eq :
            (Finset.range M').filter (fun n => a + q * (a' - 1) + q * q' * n ∈ S) =
              (Finset.range M').filter (fun n => a' + q' * n ∈ A) := by
          refine Finset.filter_congr fun n hn => ?_
          have hn' : n < M' := Finset.mem_range.mp hn
          have hnI := hprog' n hn'
          have heq : a + q * (a' - 1) + q * q' * n = a + q * (a' + q' * n - 1) := by
            have hsub : a' + q' * n - 1 = (a' - 1) + q' * n := by omega
            rw [hsub, Nat.mul_add]
            ring
          simp only [A, Finset.mem_filter, hnI, true_and, heq]
        rw [hfilt_eq]
        refine le_trans (min_le_right _ _) ?_
        have hpow_step : (1 + δ) ^ (r + 1) * ((S.card : ℝ) / (N : ℝ)) ≤
            (1 + δ) * ((A.card : ℝ) / (M : ℝ)) := by
          rw [pow_succ', mul_assoc]
          exact mul_le_mul_of_nonneg_left hdens_ge h1δ_pos.le
        exact hpow_step.trans hboost

private lemma exists_p0_bounds {δ D₀ : ℝ} (hδ0 : 0 < δ) (hD0 : 0 < D₀) :
    ∃ p₀ D : ℝ, 16 ≤ p₀ ∧ 0 ≤ D ∧
      ∀ p : ℝ, p₀ ≤ p →
        let r : ℕ := Nat.ceil ((Real.log 2 + p ^ (1 / 2 : ℝ)) / Real.log (1 + δ)) + 1
        let U : ℝ := max ((r : ℝ) * Real.exp (D₀ * p ^ (1 / 4 : ℝ))) (p + 1)
        ((r : ℝ) + 1) * Real.exp (D₀ * p ^ (1 / 4 : ℝ)) + Real.log 2 ≤
            Real.exp (p ^ (3 / 4 : ℝ)) ∧
          U ≤ Real.exp (p ^ (3 / 4 : ℝ)) ∧
          Real.log U ≤ D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1δ_pos : (0 : ℝ) < Real.log (1 + δ) := Real.log_pos (by linarith)
  set K : ℝ := (Real.log 2 + 1) / Real.log (1 + δ) + 3
  have hK_pos : 0 < K := by positivity
  set D : ℝ := D₀ + |Real.log K| + 2
  have hD_nonneg : 0 ≤ D := by positivity
  have hev1 : ∀ᶠ p : ℝ in atTop,
      (K + 1) * 4 ≤ Real.exp ((1 / 4 : ℝ) * p ^ (3 / 4 : ℝ)) :=
    (Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).const_mul_atTop
        (by norm_num : (0 : ℝ) < 1 / 4))).eventually_ge_atTop _
  have hev2 : ∀ᶠ p : ℝ in atTop,
      D₀ * 4 ≤ p ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop _
  have hev3 : ∀ᶠ p : ℝ in atTop,
      4 ≤ p ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop _
  obtain ⟨p₀', hp₀'⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (16 : ℝ)).and (hev1.and (hev2.and hev3)))
  refine ⟨max p₀' 16, D, le_max_right _ _, hD_nonneg, fun p hp => ?_⟩
  obtain ⟨hp16, h1, h2, h3⟩ := hp₀' p (le_trans (le_max_left _ _) hp)
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hp14_ge1 : (1 : ℝ) ≤ p ^ (1 / 4 : ℝ) := Real.one_le_rpow hp1 (by norm_num)
  have hp12_ge1 : (1 : ℝ) ≤ p ^ (1 / 2 : ℝ) := Real.one_le_rpow hp1 (by norm_num)
  have hp12_le_p : p ^ (1 / 2 : ℝ) ≤ p := by
    have := Real.rpow_le_rpow_of_exponent_le hp1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    simpa using this
  have hlog2p_ge1 : (1 : ℝ) ≤ Real.log (2 + p) := by
    have h4 : (4 : ℝ) ≤ 2 + p := by linarith
    have hexp1 : Real.exp 1 ≤ (4 : ℝ) := by
      have := Real.exp_one_lt_d9
      linarith
    have hle : Real.exp 1 ≤ 2 + p := le_trans hexp1 h4
    have := Real.log_le_log (Real.exp_pos 1) hle
    rwa [Real.log_exp] at this
  set r : ℕ := Nat.ceil ((Real.log 2 + p ^ (1 / 2 : ℝ)) / Real.log (1 + δ)) + 1
  set U : ℝ := max ((r : ℝ) * Real.exp (D₀ * p ^ (1 / 4 : ℝ))) (p + 1)
  have hr_le : (r : ℝ) + 1 ≤ K * p ^ (1 / 2 : ℝ) := by
    have hceil : (Nat.ceil ((Real.log 2 + p ^ (1 / 2 : ℝ)) / Real.log (1 + δ)) : ℝ) <
        (Real.log 2 + p ^ (1 / 2 : ℝ)) / Real.log (1 + δ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hcast : (r : ℝ) = (Nat.ceil ((Real.log 2 + p ^ (1 / 2 : ℝ)) / Real.log (1 + δ)) : ℝ) + 1 := by
      dsimp [r]; push_cast; ring
    have hdiv : (Real.log 2 + p ^ (1 / 2 : ℝ)) / Real.log (1 + δ) ≤
        ((Real.log 2 + 1) / Real.log (1 + δ)) * p ^ (1 / 2 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog1δ_pos]
      nlinarith
    have h3le : (3 : ℝ) ≤ 3 * p ^ (1 / 2 : ℝ) := by linarith
    have : (r : ℝ) + 1 ≤ ((Real.log 2 + 1) / Real.log (1 + δ) + 3) * p ^ (1 / 2 : ℝ) := by
      linarith
    simpa [K] using this
  have hD0_le : D₀ * p ^ (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) * p ^ (3 / 4 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hp0.le (1 / 4 : ℝ))
    have hadd : p ^ (1 / 2 : ℝ) * p ^ (1 / 4 : ℝ) = p ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hp0]
      norm_num
    rw [hadd] at hmul
    linarith
  have hp12_le_exp : p ^ (1 / 2 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * p ^ (3 / 4 : ℝ)) := by
    have hmul : 4 * p ^ (1 / 2 : ℝ) ≤ p ^ (3 / 4 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hp0.le (1 / 2 : ℝ))
      have hadd : p ^ (1 / 4 : ℝ) * p ^ (1 / 2 : ℝ) = p ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hp0]
        norm_num
      rw [hadd] at hm
      linarith
    have hadd1 := Real.add_one_le_exp ((1 / 4 : ℝ) * p ^ (3 / 4 : ℝ))
    linarith
  have hr1_exp : ((r : ℝ) + 1) * Real.exp (D₀ * p ^ (1 / 4 : ℝ)) ≤
      (1 / 2 : ℝ) * Real.exp (p ^ (3 / 4 : ℝ)) := by
    have hL1 : Real.exp (D₀ * p ^ (1 / 4 : ℝ)) ≤ Real.exp ((1 / 4 : ℝ) * p ^ (3 / 4 : ℝ)) :=
      Real.exp_le_exp.mpr hD0_le
    have hK_exp : K ≤ (1 / 2 : ℝ) * Real.exp ((1 / 4 : ℝ) * p ^ (3 / 4 : ℝ)) := by linarith
    have hr1_le : (r : ℝ) + 1 ≤
        ((1 / 2 : ℝ) * Real.exp ((1 / 4 : ℝ) * p ^ (3 / 4 : ℝ))) *
          Real.exp ((1 / 4 : ℝ) * p ^ (3 / 4 : ℝ)) :=
      hr_le.trans (mul_le_mul hK_exp hp12_le_exp (by positivity) (by positivity))
    have hprod := mul_le_mul hr1_le hL1 (Real.exp_pos _).le (by positivity)
    have hsum : Real.exp ((1 / 4 : ℝ) * p ^ (3 / 4 : ℝ)) *
        Real.exp ((1 / 4 : ℝ) * p ^ (3 / 4 : ℝ)) *
        Real.exp ((1 / 4 : ℝ) * p ^ (3 / 4 : ℝ)) =
        Real.exp ((3 / 4 : ℝ) * p ^ (3 / 4 : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have h34_le : Real.exp ((3 / 4 : ℝ) * p ^ (3 / 4 : ℝ)) ≤ Real.exp (p ^ (3 / 4 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have : 0 ≤ p ^ (3 / 4 : ℝ) := Real.rpow_nonneg hp0.le _
      linarith
    have hsimp : ((1 / 2 : ℝ) * Real.exp ((1 / 4 : ℝ) * p ^ (3 / 4 : ℝ))) *
        Real.exp ((1 / 4 : ℝ) * p ^ (3 / 4 : ℝ)) *
        Real.exp ((1 / 4 : ℝ) * p ^ (3 / 4 : ℝ)) =
        (1 / 2 : ℝ) * Real.exp ((3 / 4 : ℝ) * p ^ (3 / 4 : ℝ)) := by
      rw [← hsum]; ring
    linarith
  have hlog2_le : Real.log 2 ≤ (1 / 2 : ℝ) * Real.exp (p ^ (3 / 4 : ℝ)) := by
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hp34_ge1 : (1 : ℝ) ≤ p ^ (3 / 4 : ℝ) := Real.one_le_rpow hp1 (by norm_num)
    have hexp : (2 : ℝ) ≤ Real.exp (p ^ (3 / 4 : ℝ)) := by
      have := Real.add_one_le_exp (p ^ (3 / 4 : ℝ))
      linarith
    linarith
  have hp1_le_exp : p + 1 ≤ Real.exp (p ^ (3 / 4 : ℝ)) := by
    have hsq : p ≤ (Real.exp ((1 / 4 : ℝ) * p ^ (3 / 4 : ℝ))) ^ 2 := by
      have hmul := mul_le_mul hp12_le_exp hp12_le_exp (by positivity) (by positivity)
      have hp_eq : p ^ (1 / 2 : ℝ) * p ^ (1 / 2 : ℝ) = p := by
        rw [← Real.rpow_add hp0]
        norm_num
      rw [hp_eq, ← sq] at hmul
      exact hmul
    have hsq_eq : (Real.exp ((1 / 4 : ℝ) * p ^ (3 / 4 : ℝ))) ^ 2 =
        Real.exp ((1 / 2 : ℝ) * p ^ (3 / 4 : ℝ)) := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    have hhalf_le : Real.exp ((1 / 2 : ℝ) * p ^ (3 / 4 : ℝ)) + 1 ≤ Real.exp (p ^ (3 / 4 : ℝ)) := by
      have hp34_ge2 : (2 : ℝ) ≤ p ^ (3 / 4 : ℝ) := by
        have h1' : (4 : ℝ) ≤ p ^ (1 / 4 : ℝ) := h3
        have h2' : (1 : ℝ) ≤ p ^ (1 / 2 : ℝ) := hp12_ge1
        have hadd : p ^ (1 / 4 : ℝ) * p ^ (1 / 2 : ℝ) = p ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hp0]; norm_num
        nlinarith
      have h2exp : (2 : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * p ^ (3 / 4 : ℝ)) := by
        have := Real.add_one_le_exp ((1 / 2 : ℝ) * p ^ (3 / 4 : ℝ))
        linarith
      have hmul := mul_le_mul_of_nonneg_left h2exp (Real.exp_pos ((1 / 2 : ℝ) * p ^ (3 / 4 : ℝ))).le
      have hadd : Real.exp ((1 / 2 : ℝ) * p ^ (3 / 4 : ℝ)) *
          Real.exp ((1 / 2 : ℝ) * p ^ (3 / 4 : ℝ)) = Real.exp (p ^ (3 / 4 : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    linarith
  have hU_le : U ≤ Real.exp (p ^ (3 / 4 : ℝ)) := by
    refine max_le ?_ hp1_le_exp
    have hr_lt : (r : ℝ) * Real.exp (D₀ * p ^ (1 / 4 : ℝ)) ≤
        ((r : ℝ) + 1) * Real.exp (D₀ * p ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have : 0 ≤ Real.exp (p ^ (3 / 4 : ℝ)) := (Real.exp_pos _).le
    linarith
  have hlogU_le : Real.log U ≤ D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
    rcases max_cases ((r : ℝ) * Real.exp (D₀ * p ^ (1 / 4 : ℝ))) (p + 1) with ⟨hUeq, _⟩ | ⟨hUeq, _⟩
    · dsimp [U]; rw [hUeq]
      have hr_pos : (0 : ℝ) < (r : ℝ) := by
        dsimp [r]; positivity
      rw [Real.log_mul hr_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      have hlogr_le : Real.log (r : ℝ) ≤ Real.log K + Real.log (2 + p) := by
        have hr_le2 : (r : ℝ) ≤ K * (2 + p) := by
          have : (r : ℝ) ≤ K * p ^ (1 / 2 : ℝ) := by linarith
          have hKp : K * p ^ (1 / 2 : ℝ) ≤ K * (2 + p) :=
            mul_le_mul_of_nonneg_left (by linarith) hK_pos.le
          linarith
        have h1' := Real.log_le_log hr_pos hr_le2
        rwa [Real.log_mul hK_pos.ne' (by linarith : (2 + p : ℝ) ≠ 0)] at h1'
      have hlogK_le : Real.log K ≤ |Real.log K| * p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
        have h1' : Real.log K ≤ |Real.log K| := le_abs_self _
        have h2' : (1 : ℝ) ≤ p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
          calc (1 : ℝ) = 1 * 1 := by ring
            _ ≤ p ^ (1 / 4 : ℝ) * Real.log (2 + p) :=
              mul_le_mul hp14_ge1 hlog2p_ge1 zero_le_one (by linarith)
        have h3' := mul_le_mul_of_nonneg_left h2' (abs_nonneg (Real.log K))
        linarith
      have hlog2p_le : Real.log (2 + p) ≤ 2 * p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
        have h2p14 : (1 : ℝ) ≤ 2 * p ^ (1 / 4 : ℝ) := by linarith
        calc Real.log (2 + p) = 1 * Real.log (2 + p) := (one_mul _).symm
          _ ≤ (2 * p ^ (1 / 4 : ℝ)) * Real.log (2 + p) :=
            mul_le_mul_of_nonneg_right h2p14 (by linarith)
      have hD0_term : D₀ * p ^ (1 / 4 : ℝ) ≤ D₀ * p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
        have hpos : 0 ≤ D₀ * p ^ (1 / 4 : ℝ) := mul_nonneg hD0.le (by linarith)
        calc D₀ * p ^ (1 / 4 : ℝ) = (D₀ * p ^ (1 / 4 : ℝ)) * 1 := (mul_one _).symm
          _ ≤ (D₀ * p ^ (1 / 4 : ℝ)) * Real.log (2 + p) :=
            mul_le_mul_of_nonneg_left hlog2p_ge1 hpos
      have hD_exp : D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) =
          D₀ * p ^ (1 / 4 : ℝ) * Real.log (2 + p) +
          |Real.log K| * p ^ (1 / 4 : ℝ) * Real.log (2 + p) +
          2 * p ^ (1 / 4 : ℝ) * Real.log (2 + p) := by
        dsimp [D]; ring
      linarith
    · dsimp [U]; rw [hUeq]
      have h1' : Real.log (p + 1) ≤ Real.log (2 + p) := Real.log_le_log (by linarith) (by linarith)
      have hD_ge1 : (1 : ℝ) ≤ D := by
        dsimp [D]
        have : 0 ≤ |Real.log K| := abs_nonneg _
        linarith
      have hDp : (1 : ℝ) ≤ D * p ^ (1 / 4 : ℝ) := by
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ D * p ^ (1 / 4 : ℝ) := mul_le_mul hD_ge1 hp14_ge1 zero_le_one (by linarith)
      calc Real.log (p + 1) ≤ Real.log (2 + p) := h1'
        _ = 1 * Real.log (2 + p) := (one_mul _).symm
        _ ≤ (D * p ^ (1 / 4 : ℝ)) * Real.log (2 + p) :=
          mul_le_mul_of_nonneg_right hDp (by linarith)
  exact ⟨by linarith, hU_le, hlogU_le⟩

end Proof

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3.H1 := by
  intro h1 h2 k hk
  have hsingle : ∃ δ D₀ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < D₀ ∧
      ∀ (M : ℕ) (A : Finset ℕ), 2 ≤ M → A ⊆ Finset.Icc 1 M → 0 < A.card → 2 * A.card ≤ M →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) →
        Real.exp (D₀ * (max 2 (Real.log (2 * (M : ℝ) / (A.card : ℝ)))) ^ (1 / 4 : ℝ)) +
            Real.log 2 ≤ Real.log (M : ℝ) →
        ∃ a q M' : ℕ, 0 < q ∧ 2 ≤ M' ∧
          (∀ n < M', a + q * n ∈ Finset.Icc 1 M) ∧
          Real.log (M : ℝ) -
              Real.exp (D₀ * (max 2 (Real.log (2 * (M : ℝ) / (A.card : ℝ)))) ^ (1 / 4 : ℝ)) ≤
            Real.log (M' : ℝ) ∧
          (1 + δ) * ((A.card : ℝ) / (M : ℝ)) ≤
            (((Finset.range M').filter (fun n => a + q * n ∈ A)).card : ℝ) / (M' : ℝ) := by
    rcases eq_or_lt_of_le hk with rfl | hk5
    · exact h1
    · exact h2 k hk5
  obtain ⟨δ, D₀, hδ0, _, hD0, hstep⟩ := hsingle
  obtain ⟨p₀, D, hp₀16, hD_nonneg, hp0_bounds⟩ := exists_p0_bounds hδ0 hD0
  refine ⟨1, 1 / 2, 1, 0, D, p₀, 0, by norm_num, by norm_num, by norm_num, le_rfl, hD_nonneg, ?_⟩
  intro N S p hN2 hS hScard hfree hp hp0 hbud
  have hp16 : (16 : ℝ) ≤ p := le_trans hp₀16 hp0
  have hp0_pos : (0 : ℝ) < p := by linarith
  have hlog_eq : Real.log (2 * (N : ℝ) / (S.card : ℝ)) = p := by
    have hgt : (2 : ℝ) < p := by linarith
    rcases max_cases (2 : ℝ) (Real.log (2 * (N : ℝ) / (S.card : ℝ))) with ⟨heq, _⟩ | ⟨heq, _⟩
    · linarith [hp.trans heq]
    · exact (hp.trans heq).symm
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hSR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hScard
  have hα_eq : (S.card : ℝ) / (N : ℝ) = 2 * Real.exp (-p) := by
    have hexp : 2 * (N : ℝ) / (S.card : ℝ) = Real.exp p := by
      rw [← hlog_eq, Real.exp_log (div_pos (mul_pos (by norm_num) hNR) hSR)]
    rw [Real.exp_neg]
    have h1' : 2 * (N : ℝ) = Real.exp p * (S.card : ℝ) := (div_eq_iff hSR.ne').mp hexp
    field_simp [hNR.ne', (Real.exp_pos p).ne']
    linarith
  have hlogN_ge : Real.exp (p ^ (3 / 4 : ℝ)) ≤ Real.log (N : ℝ) := by
    have hexp_eq : (1 : ℝ) - (1 / 2 : ℝ) / 2 = 3 / 4 := by norm_num
    rw [hexp_eq, add_zero] at hbud
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have := Real.exp_le_exp.mpr hbud
    rwa [Real.exp_log hlogN_pos] at this
  obtain ⟨hamp_bud, _, hlogU_le⟩ := hp0_bounds p hp0
  set r : ℕ := Nat.ceil ((Real.log 2 + p ^ (1 / 2 : ℝ)) / Real.log (1 + δ)) + 1
  set U : ℝ := max ((r : ℝ) * Real.exp (D₀ * p ^ (1 / 4 : ℝ))) (p + 1)
  set G : ℝ := Real.exp (p ^ (1 / 2 : ℝ))
  obtain ⟨a, q, M, hq, hM2, hprog, hlogM, hdens⟩ :=
    amplify_density hk hδ0 hD0 hN2 hS hScard hfree hp hstep r (hamp_bud.trans hlogN_ge)
  have hU_ge1 : (1 : ℝ) ≤ U := le_trans (by linarith) (le_max_right _ _)
  have hU_ge_p1 : p + 1 ≤ U := le_max_right _ _
  have hU_ge_prog : (r : ℝ) * Real.exp (D₀ * p ^ (1 / 4 : ℝ)) ≤ U := le_max_left _ _
  have hlogM_U : Real.log (N : ℝ) - U ≤ Real.log (M : ℝ) := by linarith
  have hG_pos : 0 < G := Real.exp_pos _
  have hG_ge1 : (1 : ℝ) ≤ G := Real.one_le_exp (Real.rpow_nonneg hp0_pos.le _)
  have hlogG : 1 * p ^ (1 / 2 : ℝ) ≤ Real.log G := by
    dsimp [G]
    rw [Real.log_exp, one_mul]
  have hlog1δ_pos : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hpow_ge_2G : 2 * G ≤ (1 + δ) ^ r := by
    have hr_ge : (Real.log 2 + p ^ (1 / 2 : ℝ)) / Real.log (1 + δ) ≤ (r : ℝ) := by
      have h1' : (Real.log 2 + p ^ (1 / 2 : ℝ)) / Real.log (1 + δ) ≤
          (Nat.ceil ((Real.log 2 + p ^ (1 / 2 : ℝ)) / Real.log (1 + δ)) : ℝ) := Nat.le_ceil _
      have h2' : (Nat.ceil ((Real.log 2 + p ^ (1 / 2 : ℝ)) / Real.log (1 + δ)) : ℝ) ≤ (r : ℝ) := by
        dsimp [r]; push_cast; linarith
      linarith
    have hmul : Real.log 2 + p ^ (1 / 2 : ℝ) ≤ (r : ℝ) * Real.log (1 + δ) := by
      have := (div_le_iff₀ hlog1δ_pos).mp hr_ge
      linarith
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    have hr_exp : Real.exp ((r : ℝ) * Real.log (1 + δ)) = (1 + δ) ^ r := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by linarith : (0 : ℝ) < 1 + δ), Real.rpow_natCast]
    rw [hr_exp] at hexp
    exact hexp
  have h2Gα_le_half : 2 * G * ((S.card : ℝ) / (N : ℝ)) ≤ (1 : ℝ) / 2 := by
    rw [hα_eq]
    have h1' : 2 * G * (2 * Real.exp (-p)) = 4 * Real.exp (p ^ (1 / 2 : ℝ) - p) := by
      dsimp [G]
      rw [sub_eq_add_neg, Real.exp_add]
      ring
    rw [h1']
    have hp12_le_quarter : p ^ (1 / 2 : ℝ) ≤ p / 4 := by
      have hsq : (p ^ (1 / 2 : ℝ)) ^ 2 = p := by
        rw [sq, ← Real.rpow_add hp0_pos]; norm_num
      have h4le : (4 : ℝ) ≤ p ^ (1 / 2 : ℝ) := by
        have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) ≤ p ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) hp16 (by norm_num)
        have h16eq : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
          rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
          norm_num
        linarith
      nlinarith
    have hdiff : p ^ (1 / 2 : ℝ) - p ≤ -(3 : ℝ) := by linarith
    have hexp_le : Real.exp (p ^ (1 / 2 : ℝ) - p) ≤ Real.exp (-3) := Real.exp_le_exp.mpr hdiff
    have hexp3 : (8 : ℝ) ≤ Real.exp 3 := by
      have h1e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have hpow : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1e 3
      have he3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    have hexp_neg3 : Real.exp (-3) ≤ 1 / 8 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
      linarith
    linarith
  have hdens_2G : 2 * G * ((S.card : ℝ) / (N : ℝ)) ≤
      (((Finset.range M).filter (fun n => a + q * n ∈ S)).card : ℝ) / (M : ℝ) := by
    have hle : 2 * G * ((S.card : ℝ) / (N : ℝ)) ≤
        min ((1 : ℝ) / 2) ((1 + δ) ^ r * ((S.card : ℝ) / (N : ℝ))) :=
      le_min h2Gα_le_half (mul_le_mul_of_nonneg_right hpow_ge_2G (div_pos hSR hNR).le)
    exact hle.trans hdens
  have hexpU_le : Real.exp (-U) ≤ G * ((S.card : ℝ) / (N : ℝ)) := by
    rw [hα_eq]
    have h1' : Real.exp (-U) ≤ Real.exp (-p) := Real.exp_le_exp.mpr (by linarith)
    have h2' : 0 ≤ Real.exp (-p) := (Real.exp_pos _).le
    nlinarith
  refine ⟨0, M, a, q, U, G, Fin.elim0, fun i => Fin.elim0 i, fun _ => (1 : ℝ), 0,
    fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    fun _ => ⟨by norm_num, le_rfl⟩, fun _ _ i => Fin.elim0 i, LipschitzWith.const 1,
    hq, hprog, hU_ge1, hlogM_U, ?_, ?_, hlogU_le, hG_pos, hlogG, ?_⟩
  · simp only [NNReal.coe_zero, zero_add]
    exact Real.one_le_exp (by linarith)
  · simp
  · have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have htsum : (∑' _ : Fin 0 → ℤ, (1 : ℝ)) = 1 :=
      tsum_eq_single Fin.elim0 fun b hb => (hb (Subsingleton.elim b _)).elim
    simp_rw [htsum, mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have hsum_ind : (∑ n ∈ Finset.range M, if a + q * n ∈ S then (1 : ℝ) else 0) =
        (((Finset.range M).filter (fun n => a + q * n ∈ S)).card : ℝ) := by
      rw [Finset.sum_boole]
    rw [hsum_ind, sub_div, mul_div_cancel_left₀ _ hMpos.ne']
    linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2
