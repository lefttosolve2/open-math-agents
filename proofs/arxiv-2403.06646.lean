import OMAStatements.S_arxiv_2403_06646
import Mathlib

namespace OMA.S_arxiv_2403_06646

open Filter Topology

private lemma det_ne_zero_of_row_diag_dom {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hdom : ∀ i : Fin m, ∑ j ∈ Finset.univ.erase i, |A i j| < |A i i|) :
    A.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hv_ne
    ext i
    exact absurd (Finset.mem_univ i) (by simp [hempty])
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun j => |v j|) hne
  have hvi_pos : 0 < |v i| := by
    by_contra hle
    push Not at hle
    have hv0 : v = 0 := by
      ext j
      have hj : |v j| ≤ 0 := le_trans (hi_max j (Finset.mem_univ j)) hle
      exact abs_eq_zero.1 (le_antisymm hj (abs_nonneg _))
    exact hv_ne hv0
  have hrow := congrFun hv_mul i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
  have heq : A i i * v i = -(∑ j ∈ Finset.univ.erase i, A i j * v j) := by linarith
  have habs_eq : |A i i| * |v i| = |∑ j ∈ Finset.univ.erase i, A i j * v j| := by
    rw [← abs_mul, heq, abs_neg]
  have hbound : |∑ j ∈ Finset.univ.erase i, A i j * v j| ≤
      (∑ j ∈ Finset.univ.erase i, |A i j|) * |v i| := by
    calc |∑ j ∈ Finset.univ.erase i, A i j * v j|
        ≤ ∑ j ∈ Finset.univ.erase i, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i, |A i j| * |v j| :=
          Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * |v i| :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hi_max j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i, |A i j|) * |v i| := (Finset.sum_mul _ _ _).symm
  have hlt : (∑ j ∈ Finset.univ.erase i, |A i j|) * |v i| < |A i i| * |v i| :=
    mul_lt_mul_of_pos_right (hdom i) hvi_pos
  linarith

private lemma distSq_nonneg (x y : ℝ × ℝ) : 0 ≤ distanceSquared x y := by
  unfold distanceSquared
  positivity

private lemma ratio_tendsto_zero {N : ℕ} (interior : Fin N → Bool) (centers : Fin N → ℝ × ℝ)
    (farthest : Equiv.Perm (Fin N))
    (hpos : ∀ i, 0 < distanceSquared (centers i) (centers (farthest i)))
    (hlt1 : ∀ i, distanceSquared (centers i) (centers (farthest i)) < 1)
    (hmax : ∀ i j, j ≠ farthest i →
      distanceSquared (centers i) (centers j) < distanceSquared (centers i) (centers (farthest i)))
    (i j : Fin N) (hij : j ≠ i) :
    Tendsto (fun k : ℕ =>
      |kansa interior centers k i (farthest j)| / |kansa interior centers k i (farthest i)|)
      atTop (𝓝 0) := by
  set D := distanceSquared (centers i) (centers (farthest i))
  set d := distanceSquared (centers i) (centers (farthest j))
  have hD0 : 0 < D := hpos i
  have hD1 : D < 1 := hlt1 i
  have hd0 : 0 ≤ d := distSq_nonneg _ _
  have hdD : d < D := hmax i (farthest j) (fun h => hij (farthest.injective h))
  have hlogD : Real.log D < 0 := Real.log_neg hD0 hD1
  have hratio_lt : d / D < 1 := (div_lt_one hD0).2 hdD
  have hratio_nn : 0 ≤ d / D := div_nonneg hd0 hD0.le
  have hpow0 : Tendsto (fun k : ℕ => (d / D) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt
  cases hint : interior i
  · have hEq : ∀ k : ℕ,
        |kansa interior centers k i (farthest j)| / |kansa interior centers k i (farthest i)| =
          (|Real.log d| / |Real.log D|) * (d / D) ^ 2 * (d / D) ^ k := by
      intro k
      simp only [kansa, hint, Bool.false_eq_true, ↓reduceIte]
      change |d ^ (k + 2) * (Real.log d / 2)| / |D ^ (k + 2) * (Real.log D / 2)| = _
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hd0, abs_of_pos hD0,
        abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        pow_add, pow_add, div_pow, div_pow]
      have hDp : D ^ k ≠ 0 := pow_ne_zero k hD0.ne'
      have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD0.ne'
      have hlogne : |Real.log D| ≠ 0 := abs_ne_zero.2 hlogD.ne
      field_simp [hDp, hD2, hlogne]
    simp_rw [hEq]
    simpa using hpow0.const_mul ((|Real.log d| / |Real.log D|) * (d / D) ^ 2)
  · have hnum : Tendsto (fun k : ℕ => |Real.log d / 2 + ((k : ℝ) + 2)⁻¹|) atTop (𝓝 |Real.log d / 2|) := by
      have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds.add hinv).abs
    have hden : Tendsto (fun k : ℕ => |Real.log D / 2 + ((k : ℝ) + 2)⁻¹|) atTop (𝓝 |Real.log D / 2|) := by
      have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds.add hinv).abs
    have hden_ne : |Real.log D / 2| ≠ 0 := abs_ne_zero.2 (by linarith)
    have hfrac : Tendsto (fun k : ℕ =>
        |Real.log d / 2 + ((k : ℝ) + 2)⁻¹| / |Real.log D / 2 + ((k : ℝ) + 2)⁻¹|)
        atTop (𝓝 (|Real.log d / 2| / |Real.log D / 2|)) :=
      hnum.div hden hden_ne
    have hprod : Tendsto (fun k : ℕ =>
        ((d / D) * (|Real.log d / 2 + ((k : ℝ) + 2)⁻¹| / |Real.log D / 2 + ((k : ℝ) + 2)⁻¹|)) *
          (d / D) ^ k) atTop (𝓝 0) := by
      simpa using (hfrac.const_mul (d / D)).mul hpow0
    refine hprod.congr' ?_
    filter_upwards [(hden.eventually (Ioi_mem_nhds (abs_pos.2 (by linarith : Real.log D / 2 ≠ 0))))] with k hk
    simp only [kansa, hint, ↓reduceIte]
    change (d / D * (|Real.log d / 2 + ((k : ℝ) + 2)⁻¹| / |Real.log D / 2 + ((k : ℝ) + 2)⁻¹|)) * (d / D) ^ k =
      |4 * ((k : ℝ) + 2) ^ 2 * d ^ (k + 1) * (Real.log d / 2 + ((k : ℝ) + 2)⁻¹)| /
        |4 * ((k : ℝ) + 2) ^ 2 * D ^ (k + 1) * (Real.log D / 2 + ((k : ℝ) + 2)⁻¹)|
    have hc_pos : 0 < 4 * ((k : ℝ) + 2) ^ 2 := by positivity
    rw [abs_mul (4 * ((k : ℝ) + 2) ^ 2 * d ^ (k + 1)),
      abs_mul (4 * ((k : ℝ) + 2) ^ 2 * D ^ (k + 1)),
      abs_of_nonneg (by positivity : 0 ≤ 4 * ((k : ℝ) + 2) ^ 2 * d ^ (k + 1)),
      abs_of_pos (by positivity : 0 < 4 * ((k : ℝ) + 2) ^ 2 * D ^ (k + 1)),
      pow_succ, pow_succ, div_pow]
    have hDp : D ^ k ≠ 0 := pow_ne_zero k hD0.ne'
    have hkne : |Real.log D / 2 + ((k : ℝ) + 2)⁻¹| ≠ 0 := hk.ne'
    set X := |Real.log d / 2 + ((k : ℝ) + 2)⁻¹|
    set Y := |Real.log D / 2 + ((k : ℝ) + 2)⁻¹|
    set C := 4 * ((k : ℝ) + 2) ^ 2
    field_simp [hc_pos.ne', hDp, hD0.ne', hkne]
    ring

private theorem main_proof :
    ∀ {N : ℕ} (interior : Fin N → Bool) (centers : Fin N → ℝ × ℝ)
      (farthest : Equiv.Perm (Fin N)),
      (∀ i, 0 < distanceSquared (centers i) (centers (farthest i))) →
      (∀ i, distanceSquared (centers i) (centers (farthest i)) < 1) →
      (∀ i j, j ≠ farthest i →
        distanceSquared (centers i) (centers j) <
          distanceSquared (centers i) (centers (farthest i))) →
      ∀ᶠ k : ℕ in Filter.atTop, (kansa interior centers k).det ≠ 0 := by
  intro N interior centers farthest hpos hlt1 hmax
  have hrow_dom : ∀ i : Fin N, ∀ᶠ k : ℕ in atTop,
      ∑ j ∈ Finset.univ.erase i, |kansa interior centers k i (farthest j)| <
        |kansa interior centers k i (farthest i)| := by
    intro i
    have hdiag_pos : ∀ᶠ k : ℕ in atTop, 0 < |kansa interior centers k i (farthest i)| := by
      set D := distanceSquared (centers i) (centers (farthest i))
      have hD0 : 0 < D := hpos i
      have hlogD : Real.log D < 0 := Real.log_neg hD0 (hlt1 i)
      cases hint : interior i
      · refine Filter.Eventually.of_forall fun k => ?_
        simp only [kansa, hint, Bool.false_eq_true, ↓reduceIte]
        exact abs_pos.2 (mul_ne_zero (pow_ne_zero _ hD0.ne') (by linarith))
      · have hinv : Tendsto (fun k : ℕ => Real.log D / 2 + ((k : ℝ) + 2)⁻¹) atTop (𝓝 (Real.log D / 2)) := by
          have h0 : Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.add h0
        filter_upwards [hinv.eventually (Iio_mem_nhds (show Real.log D / 2 < 0 by linarith))] with k hk
        simp only [kansa, hint, ↓reduceIte]
        have h1 : 4 * ((k : ℝ) + 2) ^ 2 * D ^ (k + 1) ≠ 0 := by positivity
        exact abs_pos.2 (mul_ne_zero h1 hk.ne)
    have hsum0 : Tendsto (fun k : ℕ =>
        ∑ j ∈ Finset.univ.erase i,
          |kansa interior centers k i (farthest j)| / |kansa interior centers k i (farthest i)|)
        atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ.erase i) fun j hj =>
        ratio_tendsto_zero interior centers farthest hpos hlt1 hmax i j (Finset.ne_of_mem_erase hj)
      simpa using this
    filter_upwards [hdiag_pos, hsum0.eventually (Iio_mem_nhds (zero_lt_one' ℝ))] with k hdp hlt
    rw [← Finset.sum_div, div_lt_one hdp] at hlt
    exact hlt
  have hall : ∀ᶠ k : ℕ in atTop, ∀ i : Fin N,
      ∑ j ∈ Finset.univ.erase i, |kansa interior centers k i (farthest j)| <
        |kansa interior centers k i (farthest i)| :=
    Filter.eventually_all.2 hrow_dom
  filter_upwards [hall] with k hk
  let A : Matrix (Fin N) (Fin N) ℝ := (kansa interior centers k).submatrix id farthest
  have hAdet : A.det ≠ 0 := det_ne_zero_of_row_diag_dom A hk
  have hdet_eq : A.det = (Equiv.Perm.sign farthest : ℝ) * (kansa interior centers k).det := by
    simpa [A] using Matrix.det_permute' farthest (kansa interior centers k)
  intro h0
  rw [h0, mul_zero] at hdet_eq
  exact hAdet hdet_eq

end OMA.S_arxiv_2403_06646

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_06646.main := OMA.S_arxiv_2403_06646.main_proof
