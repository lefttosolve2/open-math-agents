import OMAStatements.S_arxiv_2004_14497
import Mathlib

open OMA.S_arxiv_2004_14497 in
theorem OMA.aux_weightMass_nonneg {n : ℕ} (w : Fin n → ℝ) : 0 ≤ weightMass w :=
  Finset.sum_nonneg (fun i _ => abs_nonneg (w i))

open OMA.S_arxiv_2004_14497 in
theorem OMA.aux_weightedNorm_nonneg {n : ℕ} (w u : Fin n → ℝ) (p : ℝ) :
    0 ≤ weightedNorm w u p :=
  Real.rpow_nonneg (Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (div_nonneg (abs_nonneg _) (OMA.aux_weightMass_nonneg w))
      (Real.rpow_nonneg (abs_nonneg _) _))) _

open OMA.S_arxiv_2004_14497 in
theorem OMA.aux_holder {n : ℕ} (w u v : Fin n → ℝ) (p q : ℝ) (hpq : p.HolderConjugate q) :
    |∑ i, w i * (u i * v i)| ≤ weightMass w * (weightedNorm w u p * weightedNorm w v q) := by
  have hW0 : 0 ≤ weightMass w := OMA.aux_weightMass_nonneg w
  rcases hW0.eq_or_lt with hW | hW
  · -- all weights vanish
    have hz : ∀ i, w i = 0 := by
      intro i
      have hsum : ∑ i, |w i| = 0 := hW.symm
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (w i))).1 hsum i
        (Finset.mem_univ i)
      exact abs_eq_zero.1 h
    rw [← hW, zero_mul]
    simp [hz]
  · unfold weightedNorm
    have hp := hpq.pos
    have hq := hpq.symm.pos
    have hsum : 1 / p + 1 / q = 1 := by
      have := hpq.inv_add_inv_eq_one
      simpa [one_div] using this
    have hl : ∀ i, 0 ≤ |w i| / weightMass w := fun i => div_nonneg (abs_nonneg _) hW.le
    have key := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
      (f := fun i => (|w i| / weightMass w) ^ (1 / p) * |u i|)
      (g := fun i => (|w i| / weightMass w) ^ (1 / q) * |v i|) hpq
      (fun i _ => mul_nonneg (Real.rpow_nonneg (hl i) _) (abs_nonneg _))
      (fun i _ => mul_nonneg (Real.rpow_nonneg (hl i) _) (abs_nonneg _))
    have e1 : ∀ i, ((|w i| / weightMass w) ^ (1 / p) * |u i|) *
        ((|w i| / weightMass w) ^ (1 / q) * |v i|) =
        (|w i| / weightMass w) * (|u i| * |v i|) := by
      intro i
      have h1 : (|w i| / weightMass w) ^ (1 / p) * (|w i| / weightMass w) ^ (1 / q) =
          |w i| / weightMass w := by
        rw [← Real.rpow_add' (hl i) (by rw [hsum]; exact one_ne_zero), hsum, Real.rpow_one]
      calc ((|w i| / weightMass w) ^ (1 / p) * |u i|) *
            ((|w i| / weightMass w) ^ (1 / q) * |v i|)
          = ((|w i| / weightMass w) ^ (1 / p) * (|w i| / weightMass w) ^ (1 / q)) *
            (|u i| * |v i|) := by ring
        _ = (|w i| / weightMass w) * (|u i| * |v i|) := by rw [h1]
    have e2 : ∀ i, ((|w i| / weightMass w) ^ (1 / p) * |u i|) ^ p =
        (|w i| / weightMass w) * |u i| ^ p := by
      intro i
      rw [Real.mul_rpow (Real.rpow_nonneg (hl i) _) (abs_nonneg _), ← Real.rpow_mul (hl i),
        one_div_mul_cancel hp.ne', Real.rpow_one]
    have e3 : ∀ i, ((|w i| / weightMass w) ^ (1 / q) * |v i|) ^ q =
        (|w i| / weightMass w) * |v i| ^ q := by
      intro i
      rw [Real.mul_rpow (Real.rpow_nonneg (hl i) _) (abs_nonneg _), ← Real.rpow_mul (hl i),
        one_div_mul_cancel hq.ne', Real.rpow_one]
    simp only [e1, e2, e3] at key
    calc |∑ i, w i * (u i * v i)| ≤ ∑ i, |w i * (u i * v i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = weightMass w * ∑ i, (|w i| / weightMass w) * (|u i| * |v i|) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hne : weightMass w ≠ 0 := hW.ne'
          rw [abs_mul, abs_mul]
          field_simp
      _ ≤ weightMass w *
            ((∑ i, (|w i| / weightMass w) * |u i| ^ p) ^ (1 / p) *
              (∑ i, (|w i| / weightMass w) * |v i| ^ q) ^ (1 / q)) :=
          mul_le_mul_of_nonneg_left key hW.le

open OMA.S_arxiv_2004_14497 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2004_14497.main := by
  intro Ω _ μ _ c w u v p q hpq hW
  intro ε hε
  obtain ⟨C, hC, hev⟩ := hW ε hε
  refine ⟨C, hC, hev.mono (fun n hn => le_trans (MeasureTheory.measure_mono ?_) hn)⟩
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  have hNp : 0 ≤ weightedNorm (w n ω) (u n ω) p := OMA.aux_weightedNorm_nonneg _ _ _
  have hNq : 0 ≤ weightedNorm (w n ω) (v n ω) q := OMA.aux_weightedNorm_nonneg _ _ _
  have hWm : 0 ≤ weightMass (w n ω) := OMA.aux_weightMass_nonneg _
  have hlem := OMA.aux_holder (w n ω) (u n ω) (v n ω) p q hpq
  have hN0 : 0 ≤ weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q :=
    mul_nonneg hNp hNq
  have h1 : C * |c n * weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q| =
      C * |c n| * (weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q) := by
    rw [mul_assoc (c n), abs_mul, abs_of_nonneg hN0, mul_assoc]
  rw [h1] at hω
  have h2 : C * |c n| * (weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q) <
      weightMass (w n ω) * (weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q) :=
    lt_of_lt_of_le hω hlem
  rw [abs_of_nonneg hWm]
  exact lt_of_mul_lt_mul_right h2 hN0
