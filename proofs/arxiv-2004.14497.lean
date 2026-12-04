import OMAStatements.S_arxiv_2004_14497

open Filter MeasureTheory OMA.S_arxiv_2004_14497

private lemma pointwise_holder {n : ℕ} (w u v : Fin n → ℝ) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    |∑ i, w i * (u i * v i)| ≤
      weightMass w * weightedNorm w u p * weightedNorm w v q := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hW_nonneg : 0 ≤ weightMass w :=
    Finset.sum_nonneg fun i _ => abs_nonneg (w i)
  by_cases hW0 : weightMass w = 0
  · have hw0 : ∀ i : Fin n, w i = 0 := by
      intro i
      have hle : |w i| ≤ weightMass w :=
        Finset.single_le_sum (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)
      exact abs_eq_zero.mp (le_antisymm (hW0 ▸ hle) (abs_nonneg _))
    simp [hW0, hw0]
  · have hW_pos : 0 < weightMass w := lt_of_le_of_ne hW_nonneg (Ne.symm hW0)
    let a : Fin n → ℝ := fun i => (|w i| / weightMass w) ^ (1 / p) * |u i|
    let b : Fin n → ℝ := fun i => (|w i| / weightMass w) ^ (1 / q) * |v i|
    have ha_nonneg : ∀ i, 0 ≤ a i := fun i =>
      mul_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hW_nonneg) _) (abs_nonneg _)
    have hb_nonneg : ∀ i, 0 ≤ b i := fun i =>
      mul_nonneg (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hW_nonneg) _) (abs_nonneg _)
    have hholder := Real.inner_le_Lp_mul_Lq Finset.univ a b hpq
    have hprod_term : ∀ i : Fin n, a i * b i = (|w i| / weightMass w) * |u i| * |v i| := by
      intro i
      dsimp [a, b]
      have hbase : 0 ≤ |w i| / weightMass w := div_nonneg (abs_nonneg _) hW_nonneg
      calc ((|w i| / weightMass w) ^ (1 / p) * |u i|) * ((|w i| / weightMass w) ^ (1 / q) * |v i|)
          = ((|w i| / weightMass w) ^ (1 / p) * (|w i| / weightMass w) ^ (1 / q)) * |u i| * |v i| := by ring
        _ = (|w i| / weightMass w) ^ (1 / p + 1 / q) * |u i| * |v i| := by
            by_cases hwi : |w i| / weightMass w = 0
            · rw [hwi, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity),
                Real.zero_rpow (by rw [one_div, one_div, hpq.inv_add_inv_eq_one]; norm_num)]
              ring
            · rw [← Real.rpow_add (lt_of_le_of_ne hbase (Ne.symm hwi))]
        _ = (|w i| / weightMass w) * |u i| * |v i| := by
            rw [one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
    have ha_pow : ∀ i : Fin n, |a i| ^ p = (|w i| / weightMass w) * |u i| ^ p := by
      intro i
      rw [abs_of_nonneg (ha_nonneg i)]
      dsimp [a]
      rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hW_nonneg) _) (abs_nonneg _),
        ← Real.rpow_mul (div_nonneg (abs_nonneg _) hW_nonneg), one_div_mul_cancel hp_pos.ne',
        Real.rpow_one]
    have hb_pow : ∀ i : Fin n, |b i| ^ q = (|w i| / weightMass w) * |v i| ^ q := by
      intro i
      rw [abs_of_nonneg (hb_nonneg i)]
      dsimp [b]
      rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hW_nonneg) _) (abs_nonneg _),
        ← Real.rpow_mul (div_nonneg (abs_nonneg _) hW_nonneg), one_div_mul_cancel hq_pos.ne',
        Real.rpow_one]
    have hnorm_sum : ∑ i, (|w i| / weightMass w) * |u i| * |v i| ≤
        weightedNorm w u p * weightedNorm w v q := by
      calc ∑ i, (|w i| / weightMass w) * |u i| * |v i|
          = ∑ i, a i * b i := Finset.sum_congr rfl fun i _ => (hprod_term i).symm
        _ ≤ (∑ i, |a i| ^ p) ^ (1 / p) * (∑ i, |b i| ^ q) ^ (1 / q) := hholder
        _ = weightedNorm w u p * weightedNorm w v q := by
            unfold weightedNorm
            simp_rw [ha_pow, hb_pow]
    calc |∑ i, w i * (u i * v i)|
        ≤ ∑ i, |w i * (u i * v i)| := Finset.abs_sum_le_sum_abs _ _
      _ = weightMass w * ∑ i, (|w i| / weightMass w) * |u i| * |v i| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_mul]
          field_simp [hW_pos.ne']
      _ ≤ weightMass w * (weightedNorm w u p * weightedNorm w v q) :=
          mul_le_mul_of_nonneg_left hnorm_sum hW_nonneg
      _ = weightMass w * weightedNorm w u p * weightedNorm w v q := (mul_assoc _ _ _).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_14497.main := by
  intro Ω _ μ _ c w u v p q hpq hbigO ε hε
  obtain ⟨C, hC, hev⟩ := hbigO ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with n hn
  refine le_trans (measure_mono ?_) hn
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  have hpt := pointwise_holder (w n ω) (u n ω) (v n ω) hpq
  have hNp : 0 ≤ weightedNorm (w n ω) (u n ω) p :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => abs_nonneg _))
        (Real.rpow_nonneg (abs_nonneg _) _)) _
  have hNq : 0 ≤ weightedNorm (w n ω) (v n ω) q :=
    Real.rpow_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => abs_nonneg _))
        (Real.rpow_nonneg (abs_nonneg _) _)) _
  have hW : 0 ≤ weightMass (w n ω) := Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [abs_of_nonneg hW]
  have habs_rhs : |c n * weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q| =
      |c n| * weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q := by
    rw [abs_mul, abs_mul, abs_of_nonneg hNp, abs_of_nonneg hNq]
  rw [habs_rhs] at hω
  by_contra hle
  push_neg at hle
  have hbound : weightMass (w n ω) * weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q ≤
      C * |c n| * weightedNorm (w n ω) (u n ω) p * weightedNorm (w n ω) (v n ω) q := by
    have h1 := mul_le_mul_of_nonneg_right hle hNp
    exact mul_le_mul_of_nonneg_right h1 hNq
  linarith
