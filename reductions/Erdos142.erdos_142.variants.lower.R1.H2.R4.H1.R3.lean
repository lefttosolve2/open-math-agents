import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R4.H1.R3 of step Erdos142.erdos_142.variants.lower.R1.H2.R4.H1
-- Credit: @Saschadss

/-!
# Direct iterated polylogarithmic density-increment reduction for the 4-adic logarithmic moment step

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R4.H1` (divergence of the first logarithmic
moment `∑_{n ∈ A} (Nat.log 4 n) / n` on separated 4-adic blocks `(4 * 4 ^ j, 5 * 4 ^ j]`
forces `k`-APs for all `k >= 4`) directly to a single-step polylogarithmic density increment
on arithmetic sub-progressions of `Finset.range N`, split into `k = 4` (`H1`) and `k >= 5` (`H2`).

Inside `main`, we prove:
1. Affine-pullback invariance of `k`-AP-freeness along arithmetic sub-progressions.
2. Inductive Bernoulli-doubling density-increment iteration producing the stretched-exponential
   block bound `|S| ≤ exp 2 * M * exp (-c' * (log M) ^ ε)` for every `k`-AP-free `S ⊆ range M`.
3. Superpolynomial decay `exp (-c' * (log (4 ^ j)) ^ ε) ≤ C₁ / j ^ 3` via Taylor bounds.
4. Blockwise slicing of `A ∩ (4 * 4 ^ j, 5 * 4 ^ j]` into `Finset.range (4 ^ j)` and
   `summable_of_sum_le` aggregation showing `A.indicator (fun n => (Nat.log 4 n : ℝ) / n)`
   is summable for any `k`-AP-free set `A`, contradicting divergence.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3

open Finset Real
open scoped Classical

/-- One-step polylogarithmic density increment on an arithmetic sub-progression for `4`-AP-free sets. -/
def H1 : Prop :=
  ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
    ∀ (N : ℕ) (A : Finset ℕ),
      A ⊆ Finset.range N → 0 < A.card →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
        a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

/-- One-step polylogarithmic density increment on an arithmetic sub-progression for `k`-AP-free sets (`k >= 5`). -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
      ∀ (N : ℕ) (A : Finset ℕ),
        A ⊆ Finset.range N → 0 < A.card →
        C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) →
        ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
          a + (N' - 1) * d < N ∧
          Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
            (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

lemma pullback_ap_free {k a d N' : ℕ} {A : Finset ℕ}
    (hd : 0 < d)
    (hfree : ¬ ∃ x y : ℕ, 0 < y ∧ ∀ i : Fin k, x + i.val * y ∈ A) :
    ¬ ∃ x y : ℕ, 0 < y ∧
      ∀ i : Fin k, x + i.val * y ∈ (Finset.range N').filter (fun j => a + j * d ∈ A) := by
  rintro ⟨x, y, hy, hmem⟩
  apply hfree
  refine ⟨a + x * d, y * d, Nat.mul_pos hy hd, fun i => ?_⟩
  have hi := (Finset.mem_filter.mp (hmem i)).2
  have heq : a + x * d + i.val * (y * d) = a + (x + i.val * y) * d := by ring
  rwa [heq]

lemma iterate_increment {k : ℕ} {C c : ℝ} {B q : ℕ}
    (hC : 1 ≤ C) (hc : 0 < c)
    (hstep : ∀ (N : ℕ) (A : Finset ℕ),
      A ⊆ Finset.range N → 0 < A.card →
      C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
        a + (N' - 1) * d < N ∧
        Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
        (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ))
    {N₀ : ℕ} (hN₀ : 0 < N₀) {A₀ : Finset ℕ}
    (hsub₀ : A₀ ⊆ Finset.range N₀) (hA₀ : 0 < A₀.card)
    (hfree₀ : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A₀)
    (t : ℕ)
    (ht : ((t : ℝ) + 1) * C * (2 + Real.log ((N₀ : ℝ) / (A₀.card : ℝ))) ^ B ≤ Real.log (N₀ : ℝ)) :
    ∃ (N : ℕ) (A : Finset ℕ),
      0 < N ∧ A ⊆ Finset.range N ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) ∧
      Real.log (N₀ : ℝ) - (t : ℝ) * C * (2 + Real.log ((N₀ : ℝ) / (A₀.card : ℝ))) ^ B ≤
        Real.log (N : ℝ) ∧
      (1 + c / (2 + Real.log ((N₀ : ℝ) / (A₀.card : ℝ))) ^ q) ^ t * ((A₀.card : ℝ) / (N₀ : ℝ)) ≤
        (A.card : ℝ) / (N : ℝ) := by
  let R : ℝ := (N₀ : ℝ) / (A₀.card : ℝ)
  let L : ℝ := 2 + Real.log R
  have hN₀R : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀
  have hA₀R : (0 : ℝ) < (A₀.card : ℝ) := by exact_mod_cast hA₀
  have hA₀_le : (A₀.card : ℝ) ≤ (N₀ : ℝ) := by
    have := Finset.card_le_card hsub₀
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hR_ge1 : (1 : ℝ) ≤ R := (one_le_div hA₀R).mpr hA₀_le
  have hL2 : 2 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hR_ge1]
  have hLpos : 0 < L := by linarith
  have hCpos : 0 < C := by linarith
  have hCLB_nn : 0 ≤ C * L ^ B := by positivity
  induction t with
  | zero =>
    refine ⟨N₀, A₀, hN₀, hsub₀, hfree₀, ?_, ?_⟩
    · simp
    · simp
  | succ t ih =>
    have ht_prev : ((t : ℝ) + 1) * C * L ^ B ≤ Real.log (N₀ : ℝ) := by
      have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
      have ht' : (((t : ℝ) + 1) + 1) * C * L ^ B ≤ Real.log (N₀ : ℝ) := by
        simpa [L, R, hcast] using ht
      nlinarith
    obtain ⟨N, A, hNpos, hsub, hfree, hlogN, hdens⟩ := ih ht_prev
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hη_nn : 0 ≤ c / L ^ q := by positivity
    have hpow_ge1 : (1 : ℝ) ≤ (1 + c / L ^ q) ^ t := one_le_pow₀ (by linarith)
    have hdens_ge0 : (A₀.card : ℝ) / (N₀ : ℝ) ≤ (A.card : ℝ) / (N : ℝ) := by
      calc
        (A₀.card : ℝ) / (N₀ : ℝ) = 1 * ((A₀.card : ℝ) / (N₀ : ℝ)) := by ring
        _ ≤ (1 + c / L ^ q) ^ t * ((A₀.card : ℝ) / (N₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow_ge1 (by positivity)
        _ ≤ (A.card : ℝ) / (N : ℝ) := hdens
    have hAposR : (0 : ℝ) < (A.card : ℝ) := by
      have hpos : (0 : ℝ) < (A.card : ℝ) / (N : ℝ) := lt_of_lt_of_le (by positivity) hdens_ge0
      exact (div_pos_iff_of_pos_right hNposR).mp hpos
    have hApos : 0 < A.card := by exact_mod_cast hAposR
    have hcard_le : (A.card : ℝ) ≤ (N : ℝ) := by
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      exact_mod_cast this
    have hratio_ge1 : (1 : ℝ) ≤ (N : ℝ) / (A.card : ℝ) := (one_le_div hAposR).mpr hcard_le
    have hratio_le : (N : ℝ) / (A.card : ℝ) ≤ R := by
      dsimp [R]
      rw [div_le_div_iff₀ hAposR hA₀R]
      have h2 := (div_le_div_iff₀ hN₀R hNposR).mp hdens_ge0
      linarith
    let LA : ℝ := 2 + Real.log ((N : ℝ) / (A.card : ℝ))
    have hLA_ge2 : 2 ≤ LA := by
      dsimp [LA]
      linarith [Real.log_nonneg hratio_ge1]
    have hLA_le : LA ≤ L := by
      dsimp [LA, L]
      linarith [Real.log_le_log (by positivity) hratio_le]
    have hLA_pos : 0 < LA := by linarith
    have hCLA_le : C * LA ^ B ≤ C * L ^ B :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLA_pos.le hLA_le B) hCpos.le
    have hlogN_ge_CLB : C * L ^ B ≤ Real.log (N : ℝ) := by
      have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
      have ht' : (((t : ℝ) + 1) + 1) * C * L ^ B ≤ Real.log (N₀ : ℝ) := by
        simpa [L, R, hcast] using ht
      change Real.log (N₀ : ℝ) - (t : ℝ) * C * L ^ B ≤ Real.log (N : ℝ) at hlogN
      linarith
    obtain ⟨a, d, N', hd, hN'pos, _, hlogN', hdens'⟩ :=
      hstep N A hsub hApos (hCLA_le.trans hlogN_ge_CLB) hfree
    let A' := (Finset.range N').filter (fun i => a + i * d ∈ A)
    refine ⟨N', A', hN'pos, Finset.filter_subset _ _, pullback_ap_free hd hfree, ?_, ?_⟩
    · have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      change Real.log (N₀ : ℝ) - (t : ℝ) * C * L ^ B ≤ Real.log (N : ℝ) at hlogN
      change Real.log (N : ℝ) - C * LA ^ B ≤ Real.log (N' : ℝ) at hlogN'
      change Real.log (N₀ : ℝ) - ((t : ℝ) + 1) * C * L ^ B ≤ Real.log (N' : ℝ)
      linarith
    · have hpow_LA : LA ^ q ≤ L ^ q := pow_le_pow_left₀ hLA_pos.le hLA_le q
      have hdiv_ge : c / L ^ q ≤ c / LA ^ q :=
        div_le_div_of_nonneg_left hc.le (pow_pos hLA_pos q) hpow_LA
      have hstep_ge : 1 + c / L ^ q ≤ 1 + c / LA ^ q := by linarith
      change (1 + c / LA ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤ (A'.card : ℝ) / (N' : ℝ) at hdens'
      calc
        (1 + c / L ^ q) ^ (t + 1) * ((A₀.card : ℝ) / (N₀ : ℝ))
            = (1 + c / L ^ q) * ((1 + c / L ^ q) ^ t * ((A₀.card : ℝ) / (N₀ : ℝ))) := by
              rw [pow_succ]; ring
        _ ≤ (1 + c / LA ^ q) * ((A.card : ℝ) / (N : ℝ)) :=
            mul_le_mul hstep_ge hdens (by positivity) (by positivity)
        _ ≤ (A'.card : ℝ) / (N' : ℝ) := hdens'

lemma range_density_of_increment {k : ℕ}
    (hinc : ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
      ∀ (N : ℕ) (A : Finset ℕ),
        A ⊆ Finset.range N → 0 < A.card →
        C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) →
        ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
          a + (N' - 1) * d < N ∧
          Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
            (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)) :
    ∃ c' ε : ℝ, 0 < c' ∧ 0 < ε ∧
      ∀ (M : ℕ) (A₀ : Finset ℕ), 2 ≤ M → A₀ ⊆ Finset.range M →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A₀) →
        (A₀.card : ℝ) ≤ Real.exp 2 * (M : ℝ) * Real.exp (-c' * Real.log (M : ℝ) ^ ε) := by
  obtain ⟨C, c, B, q, hC, hc, hc1, hB, hstep⟩ := hinc
  let D : ℕ := B + q + 1
  have hDpos : 0 < D := by dsimp [D]; omega
  have hDposR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  let K : ℝ := 9 * C / c
  have hKpos : 0 < K := by dsimp [K]; positivity
  let ε : ℝ := 1 / (D : ℝ)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let c' : ℝ := (K ^ ε)⁻¹
  have hc' : 0 < c' := by dsimp [c']; exact inv_pos.mpr (Real.rpow_pos_of_pos hKpos ε)
  refine ⟨c', ε, hc', hε, ?_⟩
  intro M A₀ hM hsub₀ hfree₀
  by_cases hA₀ : A₀.card = 0
  · rw [hA₀]; simp only [Nat.cast_zero]; positivity
  have hA₀pos : 0 < A₀.card := Nat.pos_of_ne_zero hA₀
  have hMpos : 0 < M := by omega
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hM2R : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by linarith)
  have hA₀R : (0 : ℝ) < (A₀.card : ℝ) := by exact_mod_cast hA₀pos
  have hA₀_le : (A₀.card : ℝ) ≤ (M : ℝ) := by
    have := Finset.card_le_card hsub₀
    rw [Finset.card_range] at this
    exact_mod_cast this
  let R : ℝ := (M : ℝ) / (A₀.card : ℝ)
  have hR_ge1 : (1 : ℝ) ≤ R := (one_le_div hA₀R).mpr hA₀_le
  have hR_pos : 0 < R := by linarith
  let L : ℝ := 2 + Real.log R
  have hL2 : 2 ≤ L := by dsimp [L]; linarith [Real.log_nonneg hR_ge1]
  have hLpos : 0 < L := by linarith
  have hlogM_lt : Real.log (M : ℝ) < K * L ^ D := by
    by_contra hbig
    push Not at hbig
    let s : ℕ := Nat.ceil L
    let m : ℕ := Nat.ceil (L ^ q / c)
    let T : ℕ := 2 * s * m
    have hs_ge : L ≤ (s : ℝ) := Nat.le_ceil L
    have hs_lt : (s : ℝ) < L + 1 := Nat.ceil_lt_add_one hLpos.le
    have hs_pos : 0 < s := by
      have : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le hLpos hs_ge
      exact_mod_cast this
    have hm_ge : L ^ q / c ≤ (m : ℝ) := Nat.le_ceil (L ^ q / c)
    have hm_lt : (m : ℝ) < L ^ q / c + 1 := Nat.ceil_lt_add_one (by positivity)
    have hLqc_ge1 : (1 : ℝ) ≤ L ^ q / c := by
      rw [one_le_div hc]
      have : (1 : ℝ) ≤ L ^ q := one_le_pow₀ (by linarith)
      linarith
    have hT_le : (T : ℝ) + 1 ≤ 9 / c * L ^ (q + 1) := by
      have hs2 : (s : ℝ) ≤ 2 * L := by linarith
      have hm2 : (m : ℝ) ≤ 2 * (L ^ q / c) := by linarith
      have hTcast : (T : ℝ) = 2 * (s : ℝ) * (m : ℝ) := by dsimp [T]; push_cast; ring
      have hprod : (s : ℝ) * (m : ℝ) ≤ (2 * L) * (2 * (L ^ q / c)) :=
        mul_le_mul hs2 hm2 (by positivity) (by positivity)
      have h1_le : (1 : ℝ) ≤ 1 / c * L ^ (q + 1) := by
        rw [one_div, ← div_eq_inv_mul, one_le_div hc]
        have : (1 : ℝ) ≤ L ^ (q + 1) := one_le_pow₀ (by linarith)
        linarith
      have hring : 2 * ((2 * L) * (2 * (L ^ q / c))) = 8 / c * L ^ (q + 1) := by
        rw [pow_succ]
        field_simp [hc.ne']
        ring
      have hring2 : 8 / c * L ^ (q + 1) + 1 / c * L ^ (q + 1) = 9 / c * L ^ (q + 1) := by ring
      linarith
    have hbudget : ((T : ℝ) + 1) * C * L ^ B ≤ Real.log (M : ℝ) := by
      have hCpos : 0 < C := by linarith
      calc
        ((T : ℝ) + 1) * C * L ^ B ≤ (9 / c * L ^ (q + 1)) * C * L ^ B := by
          apply mul_le_mul_of_nonneg_right
          · exact mul_le_mul_of_nonneg_right hT_le hCpos.le
          · positivity
        _ = K * L ^ D := by
          dsimp [K, D]
          rw [show B + q + 1 = (q + 1) + B by omega, pow_add]
          ring
        _ ≤ Real.log (M : ℝ) := hbig
    obtain ⟨N', A', hN'pos, hsub', _, _, hdens'⟩ :=
      iterate_increment hC hc hstep hMpos hsub₀ hA₀pos hfree₀ T hbudget
    have hη_nn : 0 ≤ c / L ^ q := by positivity
    have hdouble : (2 : ℝ) ≤ (1 + c / L ^ q) ^ m := by
      have hbern : 1 + (m : ℝ) * (c / L ^ q) ≤ (1 + c / L ^ q) ^ m :=
        one_add_mul_le_pow (by linarith) m
      have hmη : 1 ≤ (m : ℝ) * (c / L ^ q) := by
        have := mul_le_mul_of_nonneg_right hm_ge hη_nn
        have hcancel : (L ^ q / c) * (c / L ^ q) = 1 := by
          field_simp [hc.ne', (pow_pos hLpos q).ne']
        linarith
      linarith
    have hpow_gt_R : R < (1 + c / L ^ q) ^ T := by
      have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h1 : R < Real.exp L := by
        rw [← Real.exp_log hR_pos]
        exact Real.exp_lt_exp.mpr (by dsimp [L]; linarith)
      have h2 : Real.exp L ≤ Real.exp (s : ℝ) := Real.exp_le_exp.mpr hs_ge
      have h3 : Real.exp (s : ℝ) < (4 : ℝ) ^ s := by
        have hEq : Real.exp (s : ℝ) = (Real.exp 1) ^ s := by
          rw [← Real.exp_nat_mul]; simp
        rw [hEq]
        exact pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le hs_pos.ne'
      have h4 : (4 : ℝ) ^ s = (2 : ℝ) ^ (2 * s) := by
        rw [pow_mul]
        norm_num
      have h5 : (2 : ℝ) ^ (2 * s) ≤ (1 + c / L ^ q) ^ T := by
        have hTpow : (1 + c / L ^ q) ^ T = ((1 + c / L ^ q) ^ m) ^ (2 * s) := by
          dsimp [T]
          rw [mul_comm (2 * s) m, pow_mul]
        rw [hTpow]
        exact pow_le_pow_left₀ (by norm_num) hdouble (2 * s)
      linarith
    have hgt1 : (1 : ℝ) < (A'.card : ℝ) / (N' : ℝ) := by
      have hmul_gt : (1 : ℝ) < (1 + c / L ^ q) ^ T * ((A₀.card : ℝ) / (M : ℝ)) := by
        have h1 := mul_lt_mul_of_pos_right hpow_gt_R (by positivity : (0 : ℝ) < (A₀.card : ℝ) / (M : ℝ))
        have hRmul : R * ((A₀.card : ℝ) / (M : ℝ)) = 1 := by
          dsimp [R]
          field_simp [hMR.ne', hA₀R.ne']
        linarith
      exact lt_of_lt_of_le hmul_gt hdens'
    have hle1 : (A'.card : ℝ) / (N' : ℝ) ≤ 1 := by
      have hN'posR : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast hN'pos
      rw [div_le_one hN'posR]
      have hcard := Finset.card_le_card hsub'
      rw [Finset.card_range] at hcard
      exact_mod_cast hcard
    linarith
  have hrpow : Real.log (M : ℝ) ^ ε ≤ K ^ ε * L := by
    have h1 := Real.rpow_le_rpow hlogM_pos.le hlogM_lt.le hε.le
    rw [Real.mul_rpow hKpos.le (pow_nonneg hLpos.le D), ← Real.rpow_natCast L D,
      ← Real.rpow_mul hLpos.le] at h1
    have hDε : (D : ℝ) * ε = 1 := by
      dsimp [ε]
      exact mul_one_div_cancel hDposR.ne'
    rwa [hDε, Real.rpow_one] at h1
  have hlog_bound : c' * Real.log (M : ℝ) ^ ε ≤ L := by
    dsimp [c']
    have hKε : 0 < K ^ ε := Real.rpow_pos_of_pos hKpos ε
    rw [← div_eq_inv_mul, div_le_iff₀ hKε]
    linarith
  have hL_eq : L = 2 + Real.log (M : ℝ) - Real.log (A₀.card : ℝ) := by
    dsimp [L, R]
    rw [Real.log_div hMR.ne' hA₀R.ne']
    ring
  have hlogA_le : Real.log (A₀.card : ℝ) ≤ 2 + Real.log (M : ℝ) - c' * Real.log (M : ℝ) ^ ε := by
    linarith
  have hexp_le := Real.exp_le_exp.mpr hlogA_le
  rw [Real.exp_log hA₀R, Real.exp_sub, Real.exp_add, Real.exp_log hMR, div_eq_mul_inv,
    ← Real.exp_neg] at hexp_le
  simpa only [neg_mul] using hexp_le

lemma exp_neg_rpow_le_inv_cube {c' ε : ℝ} (hc' : 0 < c') (hε : 0 < ε) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ j : ℕ, 1 ≤ j →
      Real.exp (-c' * Real.log ((4 ^ j : ℕ) : ℝ) ^ ε) ≤ C₁ / ((j : ℝ) ^ 3) := by
  let m : ℕ := Nat.ceil (3 / ε) + 1
  have hm_ge : 3 / ε ≤ (m : ℝ) := by
    dsimp [m]
    push_cast
    linarith [Nat.le_ceil (3 / ε)]
  have hmε : (3 : ℝ) ≤ ε * (m : ℝ) := by
    have h := (div_le_iff₀ hε).mp hm_ge
    linarith
  let C₁ : ℝ := (m.factorial : ℝ) / c' ^ m
  have hC₁ : 0 < C₁ := by
    dsimp [C₁]
    exact div_pos (by exact_mod_cast Nat.factorial_pos m) (pow_pos hc' m)
  refine ⟨C₁, hC₁, fun j hj => ?_⟩
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hjpos : (0 : ℝ) < (j : ℝ) := by linarith
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h := Real.log_le_log (Real.exp_pos 1) hexp1.le
    rwa [Real.log_exp] at h
  have hlog_ge : (j : ℝ) ≤ Real.log ((4 ^ j : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    nlinarith
  have hrpow_ge : (j : ℝ) ^ ε ≤ Real.log ((4 ^ j : ℕ) : ℝ) ^ ε :=
    Real.rpow_le_rpow hjpos.le hlog_ge hε.le
  let x : ℝ := c' * (j : ℝ) ^ ε
  have hxpos : 0 < x := by dsimp [x]; positivity
  have hstep1 : Real.exp (-c' * Real.log ((4 ^ j : ℕ) : ℝ) ^ ε) ≤ Real.exp (-x) := by
    apply Real.exp_le_exp.mpr
    dsimp [x]
    nlinarith
  have htaylor : x ^ m / (m.factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hxpos.le m
  have hxpow : c' ^ m * (j : ℝ) ^ 3 ≤ x ^ m := by
    dsimp [x]
    rw [mul_pow, ← Real.rpow_natCast ((j : ℝ) ^ ε) m, ← Real.rpow_mul hjpos.le]
    have h3 : (j : ℝ) ^ (3 : ℕ) ≤ (j : ℝ) ^ (ε * (m : ℝ)) := by
      rw [← Real.rpow_natCast (j : ℝ) 3]
      exact Real.rpow_le_rpow_of_exponent_le hj1 (by norm_num; exact hmε)
    exact mul_le_mul_of_nonneg_left h3 (pow_nonneg hc'.le m)
  have hlow : c' ^ m * (j : ℝ) ^ 3 / (m.factorial : ℝ) ≤ Real.exp x := by
    calc
      c' ^ m * (j : ℝ) ^ 3 / (m.factorial : ℝ) ≤ x ^ m / (m.factorial : ℝ) :=
        div_le_div_of_nonneg_right hxpow (by positivity)
      _ ≤ Real.exp x := htaylor
  have hinv : Real.exp (-x) ≤ C₁ / (j : ℝ) ^ 3 := by
    rw [Real.exp_neg, ← one_div]
    rw [div_le_div_iff₀ (Real.exp_pos x) (pow_pos hjpos 3)]
    dsimp [C₁]
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hcm : (0 : ℝ) < c' ^ m := pow_pos hc' m
    have hmul := (div_le_iff₀ hfac).mp hlow
    have hdiv := (le_div_iff₀ hcm).mpr (by nlinarith : (j : ℝ) ^ 3 * c' ^ m ≤ Real.exp x * (m.factorial : ℝ))
    have hring : (m.factorial : ℝ) / c' ^ m * Real.exp x = Real.exp x * (m.factorial : ℝ) / c' ^ m := by ring
    linarith
  exact hstep1.trans hinv

lemma summable_blocks_of_moment {A : Set ℕ}
    (hblocks : ∀ x ∈ A, ∃ j : ℕ, 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j)
    (hS : Summable (fun j : ℕ =>
      ((j + 1 : ℕ) : ℝ) *
        (((Finset.range (4 ^ j)).filter (fun r => 4 * 4 ^ j + 1 + r ∈ A)).card : ℝ) /
        ((4 ^ j : ℕ) : ℝ))) :
    Summable (A.indicator (fun n : ℕ => (Nat.log 4 n : ℝ) / (n : ℝ))) := by
  classical
  let S (j : ℕ) : Finset ℕ := (Finset.range (4 ^ j)).filter (fun r => 4 * 4 ^ j + 1 + r ∈ A)
  let g (n : ℕ) : ℝ := A.indicator (fun n : ℕ => (Nat.log 4 n : ℝ) / (n : ℝ)) n
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := by
    intro n
    dsimp [g]
    by_cases hn : n ∈ A
    · rw [Set.indicator_of_mem hn]; positivity
    · rw [Set.indicator_of_notMem hn]
  refine summable_of_sum_le hg_nn (c := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * ((S j).card : ℝ) / ((4 ^ j : ℕ) : ℝ)) ?_
  intro F
  let J : ℕ := F.sup id + 1
  let G : Finset ℕ := (Finset.range J).biUnion (fun j => (S j).image (fun r => 4 * 4 ^ j + 1 + r))
  have hFA_sub : F.filter (fun n => n ∈ A) ⊆ G := by
    intro n hn
    obtain ⟨hnF, hnA⟩ := Finset.mem_filter.mp hn
    obtain ⟨j, hlo, hhi⟩ := hblocks n hnA
    have hn_le : n ≤ F.sup id := Finset.le_sup (f := id) hnF
    have hj_lt_pow : j < 4 ^ j := Nat.lt_pow_self (by decide : 1 < 4)
    have hjJ : j ∈ Finset.range J := Finset.mem_range.mpr (by dsimp [J]; omega)
    let r : ℕ := n - (4 * 4 ^ j + 1)
    have hr_lt : r < 4 ^ j := by dsimp [r]; omega
    have hr_eq : 4 * 4 ^ j + 1 + r = n := by dsimp [r]; omega
    have hrS : r ∈ S j := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, hr_eq.symm ▸ hnA⟩
    exact Finset.mem_biUnion.mpr ⟨j, hjJ, Finset.mem_image.mpr ⟨r, hrS, hr_eq⟩⟩
  have hsum_filter : ∑ n ∈ F, g n = ∑ n ∈ F.filter (fun n => n ∈ A), (Nat.log 4 n : ℝ) / (n : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [g]
    by_cases hn : n ∈ A
    · simp [hn]
    · simp [hn]
  have hstep1 : ∑ n ∈ F.filter (fun n => n ∈ A), (Nat.log 4 n : ℝ) / (n : ℝ) ≤
      ∑ n ∈ G, (Nat.log 4 n : ℝ) / (n : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hFA_sub (fun _ _ _ => by positivity)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ)
      (fun j => (S j).image (fun r => 4 * 4 ^ j + 1 + r)) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun x hxi hxj => ?_
    obtain ⟨ri, hri, rfl⟩ := Finset.mem_image.mp hxi
    obtain ⟨rj, hrj, heq⟩ := Finset.mem_image.mp hxj
    have hri_lt : ri < 4 ^ i := Finset.mem_range.mp (Finset.mem_filter.mp hri).1
    have hrj_lt : rj < 4 ^ j := Finset.mem_range.mp (Finset.mem_filter.mp hrj).1
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : 4 ^ (i + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) hlt
      rw [pow_succ] at hpow
      omega
    · have hpow : 4 ^ (j + 1) ≤ 4 ^ i := Nat.pow_le_pow_right (by decide) hgt
      rw [pow_succ] at hpow
      omega
  have hstep2 : ∑ n ∈ G, (Nat.log 4 n : ℝ) / (n : ℝ) ≤
      ∑ j ∈ Finset.range J, ∑ n ∈ (S j).image (fun r => 4 * 4 ^ j + 1 + r),
        (Nat.log 4 n : ℝ) / (n : ℝ) :=
    le_of_eq (Finset.sum_biUnion hdisj)
  have hstep3 : ∑ j ∈ Finset.range J, ∑ n ∈ (S j).image (fun r => 4 * 4 ^ j + 1 + r),
        (Nat.log 4 n : ℝ) / (n : ℝ) ≤
      ∑ j ∈ Finset.range J, ((j + 1 : ℕ) : ℝ) * ((S j).card : ℝ) / ((4 ^ j : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    have hinj : Set.InjOn (fun r : ℕ => 4 * 4 ^ j + 1 + r) (S j : Set ℕ) := by
      intro x _ y _ hxy
      dsimp only at hxy
      omega
    rw [Finset.sum_image hinj]
    have hinner : ∑ r ∈ S j, (Nat.log 4 (4 * 4 ^ j + 1 + r) : ℝ) / ((4 * 4 ^ j + 1 + r : ℕ) : ℝ) ≤
        ∑ _r ∈ S j, ((j + 1 : ℕ) : ℝ) / ((4 ^ j : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro r hr
      have hr_lt : r < 4 ^ j := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have h4pos : 0 < 4 ^ j := by positivity
      have hlt_pow : 4 * 4 ^ j + 1 + r < 4 ^ (j + 2) := by
        have h16 : 4 ^ (j + 2) = 16 * 4 ^ j := by rw [pow_add]; ring
        omega
      have hlog_lt : Nat.log 4 (4 * 4 ^ j + 1 + r) < j + 2 :=
        Nat.log_lt_of_lt_pow (by omega) hlt_pow
      have hlog_le : (Nat.log 4 (4 * 4 ^ j + 1 + r) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show Nat.log 4 (4 * 4 ^ j + 1 + r) ≤ j + 1 by omega)
      have hden_le : ((4 ^ j : ℕ) : ℝ) ≤ ((4 * 4 ^ j + 1 + r : ℕ) : ℝ) := by
        exact_mod_cast (show 4 ^ j ≤ 4 * 4 ^ j + 1 + r by omega)
      have h4posR : (0 : ℝ) < ((4 ^ j : ℕ) : ℝ) := by exact_mod_cast h4pos
      calc
        (Nat.log 4 (4 * 4 ^ j + 1 + r) : ℝ) / ((4 * 4 ^ j + 1 + r : ℕ) : ℝ)
            ≤ ((j + 1 : ℕ) : ℝ) / ((4 * 4 ^ j + 1 + r : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hlog_le (by positivity)
        _ ≤ ((j + 1 : ℕ) : ℝ) / ((4 ^ j : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) h4posR hden_le
    calc
      ∑ r ∈ S j, (Nat.log 4 (4 * 4 ^ j + 1 + r) : ℝ) / ((4 * 4 ^ j + 1 + r : ℕ) : ℝ)
          ≤ ∑ _r ∈ S j, ((j + 1 : ℕ) : ℝ) / ((4 ^ j : ℕ) : ℝ) := hinner
      _ = ((j + 1 : ℕ) : ℝ) * ((S j).card : ℝ) / ((4 ^ j : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hstep4 : ∑ j ∈ Finset.range J, ((j + 1 : ℕ) : ℝ) * ((S j).card : ℝ) / ((4 ^ j : ℕ) : ℝ) ≤
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * ((S j).card : ℝ) / ((4 ^ j : ℕ) : ℝ) :=
    hS.sum_le_tsum (Finset.range J) (fun _ _ => by positivity)
  linarith

lemma ap_of_increment_on_blocks {k : ℕ}
    (hinc : ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
      ∀ (N : ℕ) (A : Finset ℕ),
        A ⊆ Finset.range N → 0 < A.card →
        C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) →
        ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
          a + (N' - 1) * d < N ∧
          Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
            (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ))
    {A : Set ℕ}
    (hblocks : ∀ x ∈ A, ∃ j : ℕ, 4 * 4 ^ j < x ∧ x ≤ 5 * 4 ^ j)
    (hdiv : ¬ Summable (A.indicator (fun n : ℕ => (Nat.log 4 n : ℝ) / (n : ℝ)))) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  classical
  by_contra hfree
  obtain ⟨c', ε, hc', hε, hdens⟩ := range_density_of_increment hinc
  obtain ⟨C₁, hC₁, hdecay⟩ := exp_neg_rpow_le_inv_cube hc' hε
  let S (j : ℕ) : Finset ℕ := (Finset.range (4 ^ j)).filter (fun r => 4 * 4 ^ j + 1 + r ∈ A)
  have hS_free : ∀ j : ℕ, ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ S j := by
    intro j
    rintro ⟨a, d, hd, hmem⟩
    apply hfree
    refine ⟨4 * 4 ^ j + 1 + a, d, hd, fun i hi => ?_⟩
    have hm := (Finset.mem_filter.mp (hmem ⟨i, hi⟩)).2
    have heq : 4 * 4 ^ j + 1 + a + i * d = 4 * 4 ^ j + 1 + (a + i * d) := by ring
    rwa [heq]
  have hS_sum : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * ((S j).card : ℝ) / ((4 ^ j : ℕ) : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    have hdom : Summable (fun j : ℕ => (2 * Real.exp 2 * C₁) * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      have hsq : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
        Real.summable_nat_pow_inv.mpr (by norm_num)
      exact ((summable_nat_add_iff 1).mpr hsq).mul_left (2 * Real.exp 2 * C₁)
    refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hdom
    have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
    have h4ge2 : 2 ≤ 4 ^ (j + 1) := by
      have : 4 ^ 1 ≤ 4 ^ (j + 1) := Nat.pow_le_pow_right (by decide) hj1
      omega
    have hcard := hdens (4 ^ (j + 1)) (S (j + 1)) h4ge2 (Finset.filter_subset _ _) (hS_free (j + 1))
    have h4pos : (0 : ℝ) < ((4 ^ (j + 1) : ℕ) : ℝ) := by positivity
    have hratio : ((S (j + 1)).card : ℝ) / ((4 ^ (j + 1) : ℕ) : ℝ) ≤
        Real.exp 2 * Real.exp (-c' * Real.log ((4 ^ (j + 1) : ℕ) : ℝ) ^ ε) := by
      rw [div_le_iff₀ h4pos]
      linarith
    have hdec := hdecay (j + 1) hj1
    have hjposR : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hj2 : ((j + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    calc
      ((j + 1 + 1 : ℕ) : ℝ) * ((S (j + 1)).card : ℝ) / ((4 ^ (j + 1) : ℕ) : ℝ)
          = ((j + 1 + 1 : ℕ) : ℝ) * (((S (j + 1)).card : ℝ) / ((4 ^ (j + 1) : ℕ) : ℝ)) := by ring
      _ ≤ (2 * ((j + 1 : ℕ) : ℝ)) * (Real.exp 2 * (C₁ / ((j + 1 : ℕ) : ℝ) ^ 3)) := by
            apply mul_le_mul hj2 _ (by positivity) (by positivity)
            exact hratio.trans (mul_le_mul_of_nonneg_left hdec (Real.exp_pos 2).le)
      _ = (2 * Real.exp 2 * C₁) * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
            field_simp [hjposR.ne']
  exact hdiv (summable_blocks_of_moment hblocks hS_sum)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4.H1 := by
  intro h4 h5 A hblocks hdiv k hk
  rcases eq_or_lt_of_le hk with rfl | hk5
  · exact ap_of_increment_on_blocks h4 hblocks hdiv
  · exact ap_of_increment_on_blocks (h5 k hk5) hblocks hdiv

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3
