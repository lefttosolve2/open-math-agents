import OMAStatements.S_arxiv_1804_00202
import Mathlib

/-!
Cauchy–Schwarz for the coupled series.

Write `a n = (n+1)^{-(1+αβ-2s)}` and `w n = (n+1)^{-2s} z_n²`. Then
`|coupling n · z n| = √(a n) · √(w n)` because `(n+1)^{-(1+αβ)} = (n+1)^{-(1+αβ-2s)} · (n+1)^{-2s}`.

* `a` is a `p`-series with exponent `1 + αβ - 2s > 1`, hence summable.
* By Cauchy–Schwarz (Hölder with `p = q = 2`), `√a · √w` is summable and
  `Σ √a √w ≤ (Σ a)^{1/2} (Σ w)^{1/2}`.
* Finally `(Σ coupling·z)² ≤ (Σ |coupling·z|)² ≤ Σ a · Σ w`.
-/

open OMA.S_arxiv_1804_00202

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_00202.main := by
  intro α β s hα hβ hs0 hs z hz
  set q := 1 + α * β - 2 * s with hq
  have hq1 : 1 < q := by rw [hq]; linarith
  have hidx : ∀ n, 0 < index n := fun n => by unfold index; positivity
  set a : ℕ → ℝ := fun n => index n ^ (-q) with ha
  set w : ℕ → ℝ := fun n => bathWeight s n * z n ^ 2 with hw
  have ha0 : ∀ n, 0 ≤ a n := fun n => (Real.rpow_pos_of_pos (hidx n) _).le
  have hw0 : ∀ n, 0 ≤ w n := fun n => by
    simp only [hw, bathWeight]; exact mul_nonneg (Real.rpow_pos_of_pos (hidx n) _).le (sq_nonneg _)
  -- Summability of the `p`-series.
  have hsa : Summable a := by
    have h := (Real.summable_nat_rpow_inv.mpr hq1)
    have h' := (summable_nat_add_iff 1).mpr h
    refine h'.congr (fun n => ?_)
    have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    simp only [ha, index]
    rw [Real.rpow_neg hpos]; push_cast; ring_nf
  -- The pointwise factorisation.
  have hfac : ∀ n, |coupling α β n * z n| = Real.sqrt (a n) * Real.sqrt (w n) := by
    intro n
    rw [← Real.sqrt_mul (ha0 n)]
    simp only [ha, hw, coupling, bathWeight]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq_eq_abs,
      ← Real.sqrt_mul (Real.rpow_pos_of_pos (hidx n) _).le, ← mul_assoc,
      ← Real.rpow_add (hidx n)]
    congr 2; rw [hq]; ring
  -- Cauchy–Schwarz.
  have hsq : ∀ (f : ℕ → ℝ), (∀ n, 0 ≤ f n) → ∀ n, Real.sqrt (f n) ^ (2 : ℝ) = f n := by
    intro f hf n; rw [Real.rpow_two, Real.sq_sqrt (hf n)]
  have hCS := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (f := fun n => Real.sqrt (a n)) (g := fun n => Real.sqrt (w n))
    (fun n => Real.sqrt_nonneg _) (fun n => Real.sqrt_nonneg _)
    (by simpa only [hsq a ha0] using hsa) (by simpa only [hsq w hw0] using hz)
  simp only [hsq a ha0, hsq w hw0] at hCS
  obtain ⟨hsum, hle⟩ := hCS
  have habs : Summable (fun n => |coupling α β n * z n|) := by
    simpa only [hfac] using hsum
  refine ⟨hsa, habs, ?_⟩
  -- Square the inequality.
  have h1 : |∑' n, coupling α β n * z n| ≤ ∑' n, Real.sqrt (a n) * Real.sqrt (w n) := by
    rw [← tsum_congr hfac]
    exact norm_tsum_le_tsum_norm (habs.congr fun n => (Real.norm_eq_abs _).symm)
  have hA : 0 ≤ ∑' n, a n := tsum_nonneg ha0
  have hW : 0 ≤ ∑' n, w n := tsum_nonneg hw0
  have h2 : (∑' n, Real.sqrt (a n) * Real.sqrt (w n)) ^ 2 ≤ (∑' n, a n) * (∑' n, w n) := by
    have hnn : 0 ≤ ∑' n, Real.sqrt (a n) * Real.sqrt (w n) :=
      tsum_nonneg (fun n => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    calc (∑' n, Real.sqrt (a n) * Real.sqrt (w n)) ^ 2
        ≤ ((∑' n, a n) ^ (1 / (2 : ℝ)) * (∑' n, w n) ^ (1 / (2 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hnn hle 2
      _ = (∑' n, a n) * (∑' n, w n) := by
          rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hA, Real.sq_sqrt hW]
  calc (∑' n, coupling α β n * z n) ^ 2 = |∑' n, coupling α β n * z n| ^ 2 := (sq_abs _).symm
    _ ≤ (∑' n, Real.sqrt (a n) * Real.sqrt (w n)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ _ := h2
