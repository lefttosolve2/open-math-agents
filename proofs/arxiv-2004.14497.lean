import OMAStatements.S_arxiv_2004_14497
import Mathlib

open Filter MeasureTheory OMA.S_arxiv_2004_14497

theorem OMA.holder_14497 {n : ℕ} (w u v : Fin n → ℝ) (p q : ℝ) (hpq : p.HolderConjugate q) :
    |∑ i, w i * (u i * v i)| ≤ weightMass w * (weightedNorm w u p * weightedNorm w v q) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hW0 : 0 ≤ weightMass w := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  rcases hW0.eq_or_lt with hW | hW
  · have hw : ∀ i, w i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (w i))).mp hW.symm i
        (Finset.mem_univ i)
      exact abs_eq_zero.mp this
    simp [hw, ← hW]
  set W := weightMass w
  set a : Fin n → ℝ := fun i => |w i| / W with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i => div_nonneg (abs_nonneg _) hW.le
  have h1 : |∑ i, w i * (u i * v i)| ≤ ∑ i, |w i| * (|u i| * |v i|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    simp [abs_mul]
  have h2 : ∑ i, |w i| * (|u i| * |v i|) =
      W * ∑ i, (a i ^ (1 / p) * |u i|) * (a i ^ (1 / q) * |v i|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e : a i ^ (1 / p) * a i ^ (1 / q) = a i := by
      have hsum : 1 / p + 1 / q = 1 := by rw [one_div, one_div]; exact hpq.inv_add_inv_eq_one
      rw [← Real.rpow_add' (ha0 i) (by rw [hsum]; norm_num), hsum, Real.rpow_one]
    calc |w i| * (|u i| * |v i|) = W * (a i * (|u i| * |v i|)) := by
          show _ = W * (|w i| / W * (|u i| * |v i|))
          field_simp
      _ = _ := by
          rw [show a i ^ (1 / p) * |u i| * (a i ^ (1 / q) * |v i|) =
            (a i ^ (1 / p) * a i ^ (1 / q)) * (|u i| * |v i|) by ring, e]
  have h3 := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun i => a i ^ (1 / p) * |u i|) (g := fun i => a i ^ (1 / q) * |v i|) hpq
    (fun i _ => mul_nonneg (Real.rpow_nonneg (ha0 i) _) (abs_nonneg _))
    (fun i _ => mul_nonneg (Real.rpow_nonneg (ha0 i) _) (abs_nonneg _))
  have hpow : ∀ (r : ℝ) (y : ℝ), 0 < r → ∀ i, (a i ^ (1 / r) * |y|) ^ r = a i * |y| ^ r := by
    intro r y hr i
    rw [Real.mul_rpow (Real.rpow_nonneg (ha0 i) _) (abs_nonneg _), ← Real.rpow_mul (ha0 i),
      one_div_mul_cancel hr.ne', Real.rpow_one]
  simp only [hpow p _ hp, hpow q _ hq] at h3
  rw [h2] at h1
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_left _ hW.le
  exact h3

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_14497.main := by
  intro Ω _ μ _ c w u v p q hpq hW ε hε
  obtain ⟨C, hC, hev⟩ := hW ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with n hn
  refine le_trans (measure_mono ?_) hn
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  have hH := OMA.holder_14497 (w n ω) (u n ω) (v n ω) p q hpq
  have hN1 : 0 ≤ weightedNorm (w n ω) (u n ω) p := Real.rpow_nonneg
    (Finset.sum_nonneg (fun i _ => mul_nonneg (div_nonneg (abs_nonneg _)
      (Finset.sum_nonneg (fun j _ => abs_nonneg _))) (Real.rpow_nonneg (abs_nonneg _) _))) _
  have hN2 : 0 ≤ weightedNorm (w n ω) (v n ω) q := Real.rpow_nonneg
    (Finset.sum_nonneg (fun i _ => mul_nonneg (div_nonneg (abs_nonneg _)
      (Finset.sum_nonneg (fun j _ => abs_nonneg _))) (Real.rpow_nonneg (abs_nonneg _) _))) _
  have hW0 : 0 ≤ weightMass (w n ω) := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  set N := weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q with hNdef
  have hN : 0 ≤ N := mul_nonneg hN1 hN2
  rw [show c n * weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q = c n * N by
    rw [hNdef]; ring, abs_mul, abs_of_nonneg hN] at hω
  rw [abs_of_nonneg hW0]
  have h4 : C * |c n| * N < weightMass (w n ω) * N := by nlinarith
  have hNpos : 0 < N := by
    rcases hN.eq_or_lt with h | h
    · rw [← h] at h4; simp at h4
    · exact h
  exact lt_of_mul_lt_mul_right h4 hN
