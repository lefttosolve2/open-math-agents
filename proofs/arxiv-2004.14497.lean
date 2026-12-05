import OMAStatements.S_arxiv_2004_14497
import Mathlib

/-!
Deterministic weighted Hoelder inequality: with M the weight mass and A, B the normalized
weighted norms, |sum w u v| <= M * (A * B) (finite Hoelder applied to pi^(1/p) |u| and
pi^(1/q) |v| with pi = |w| / M). Hence C * |c n * A * B| < |S| forces C * |c n| < M, so the
event of the conclusion is contained in the event of the hypothesis, with the same C.
-/

open OMA.S_arxiv_2004_14497 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_14497.main := by
  intro Ω _ μ _ c w u v p q hpq hw
  have hp : 0 < p := hpq.pos
  have hq : 0 < q := hpq.symm.pos
  have hs : 1 / p + 1 / q = 1 := by rw [one_div, one_div, hpq.inv_add_inv_eq_one]
  have key : ∀ (k : ℕ) (w u v : Fin k → ℝ) (x C : ℝ),
      C * |x * weightedNorm w u p * weightedNorm w v q| < |∑ i, w i * (u i * v i)| →
      C * |x| < |weightMass w| := by
    intro k w u v x C hx
    have hM0 : 0 ≤ weightMass w := by
      unfold weightMass
      exact Finset.sum_nonneg fun i _ => abs_nonneg (w i)
    have hA : 0 ≤ weightedNorm w u p := by
      unfold weightedNorm
      exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
        mul_nonneg (div_nonneg (abs_nonneg _) hM0) (Real.rpow_nonneg (abs_nonneg _) _)) _
    have hB : 0 ≤ weightedNorm w v q := by
      unfold weightedNorm
      exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
        mul_nonneg (div_nonneg (abs_nonneg _) hM0) (Real.rpow_nonneg (abs_nonneg _) _)) _
    have hS : |∑ i, w i * (u i * v i)| ≤
        weightMass w * (weightedNorm w u p * weightedNorm w v q) := by
      rcases hM0.eq_or_lt with h | h
      · have hw0 : ∀ i, w i = 0 := by
          intro i
          exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
            (fun j _ => abs_nonneg (w j))).1 h.symm i (Finset.mem_univ _))
        rw [← h, zero_mul]
        simp [hw0]
      · unfold weightedNorm
        have hπ : ∀ i, 0 ≤ |w i| / weightMass w := fun i => div_nonneg (abs_nonneg _) h.le
        have H := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
          (f := fun i => (|w i| / weightMass w) ^ (1 / p) * |u i|)
          (g := fun i => (|w i| / weightMass w) ^ (1 / q) * |v i|) hpq
          (fun i _ => mul_nonneg (Real.rpow_nonneg (hπ i) _) (abs_nonneg _))
          (fun i _ => mul_nonneg (Real.rpow_nonneg (hπ i) _) (abs_nonneg _))
        have e1 : ∀ i, (|w i| / weightMass w) ^ (1 / p) * |u i| *
            ((|w i| / weightMass w) ^ (1 / q) * |v i|) =
            |w i| / weightMass w * (|u i| * |v i|) := by
          intro i
          have h2 : (|w i| / weightMass w) ^ (1 / p) * (|w i| / weightMass w) ^ (1 / q) =
              |w i| / weightMass w := by
            rw [← Real.rpow_add' (hπ i) (by rw [hs]; norm_num), hs, Real.rpow_one]
          rw [show (|w i| / weightMass w) ^ (1 / p) * |u i| *
            ((|w i| / weightMass w) ^ (1 / q) * |v i|) =
            ((|w i| / weightMass w) ^ (1 / p) * (|w i| / weightMass w) ^ (1 / q)) *
              (|u i| * |v i|) by ring, h2]
        have e2 : ∀ i, ((|w i| / weightMass w) ^ (1 / p) * |u i|) ^ p =
            |w i| / weightMass w * |u i| ^ p := by
          intro i
          rw [Real.mul_rpow (Real.rpow_nonneg (hπ i) _) (abs_nonneg _), ← Real.rpow_mul (hπ i),
            one_div_mul_cancel hp.ne', Real.rpow_one]
        have e3 : ∀ i, ((|w i| / weightMass w) ^ (1 / q) * |v i|) ^ q =
            |w i| / weightMass w * |v i| ^ q := by
          intro i
          rw [Real.mul_rpow (Real.rpow_nonneg (hπ i) _) (abs_nonneg _), ← Real.rpow_mul (hπ i),
            one_div_mul_cancel hq.ne', Real.rpow_one]
        simp only [e1, e2, e3] at H
        calc |∑ i, w i * (u i * v i)| ≤ ∑ i, |w i * (u i * v i)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = weightMass w * ∑ i, |w i| / weightMass w * (|u i| * |v i|) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← mul_assoc (weightMass w), mul_div_cancel₀ _ h.ne', abs_mul, abs_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left H h.le
    rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hB] at hx
    rw [abs_of_nonneg hM0]
    refine lt_of_mul_lt_mul_right ?_ (mul_nonneg hA hB)
    calc C * |x| * (weightedNorm w u p * weightedNorm w v q) =
          C * (|x| * weightedNorm w u p * weightedNorm w v q) := by ring
      _ < _ := hx
      _ ≤ _ := hS
  intro ε hε
  obtain ⟨C, hC, hev⟩ := hw ε hε
  refine ⟨C, hC, hev.mono fun n hn => (MeasureTheory.measure_mono ?_).trans hn⟩
  intro ω hω
  exact key n (w n ω) (u n ω) (v n ω) (c n) C hω
