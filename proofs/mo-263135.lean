import OMAStatements.S_mo_263135

open MeasureTheory Set
open OMA.S_mo_263135

private def box (j : ℕ) : Set (ℝ × ℝ) :=
  let t : ℝ := 2 ^ j
  Ioc t ((3 / 2) * t) ×ˢ Ioc (1 / (4 * t)) (1 / (2 * t))

private theorem measurableBox (j : ℕ) : MeasurableSet (box j) :=
  measurableSet_Ioc.prod measurableSet_Ioc

private theorem boxDisjointOfLt {i j : ℕ} (hij : i < j) : Disjoint (box i) (box j) := by
  apply Set.disjoint_left.mpr
  intro p hi hj
  have hx₁ : p.1 ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ i := hi.1.2
  have hx₂ : (2 : ℝ) ^ j < p.1 := hj.1.1
  have hp : (2 : ℝ) ^ i * 2 ≤ (2 : ℝ) ^ j := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hi' : 0 < (2 : ℝ) ^ i := by positivity
  linarith

private theorem boxDisjoint : Pairwise (fun i j => Disjoint (box i) (box j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact boxDisjointOfLt h
  · exact (boxDisjointOfLt h).symm

private theorem boxVolume (j : ℕ) : volume (box j) = ENNReal.ofReal (1 / 8) := by
  let t : ℝ := 2 ^ j
  have ht : 0 < t := by positivity
  change volume (Ioc t ((3 / 2) * t) ×ˢ Ioc (1 / (4 * t)) (1 / (2 * t))) = _
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
    ← ENNReal.ofReal_mul (by linarith : 0 ≤ (3 / 2) * t - t)]
  congr 1
  field_simp [ht.ne']
  <;> ring

private theorem boxSubset (j : ℕ) :
    box j ⊆ {p : ℝ × ℝ |
      0 < |cubic 0 1 0 (-1) p.1 (p.2 ^ 2)| ∧ |cubic 0 1 0 (-1) p.1 (p.2 ^ 2)| ≤ 1} := by
  rintro ⟨x, y⟩ hp
  let t : ℝ := 2 ^ j
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  have htp : 0 < t := lt_of_lt_of_le zero_lt_one ht
  change (x, y) ∈ Ioc t ((3 / 2) * t) ×ˢ Ioc (1 / (4 * t)) (1 / (2 * t)) at hp
  have hx₁ : 1 < x := ht.trans_lt hp.1.1
  have hy₀ : 0 < y := (by positivity : 0 < 1 / (4 * t)).trans hp.2.1
  have hyt : y * t ≤ 1 / 2 := by
    have hh := (le_div_iff₀ (show 0 < 2 * t by positivity)).mp hp.2.2
    linarith
  have hy₁ : y ≤ 1 := by
    have hy_le : y ≤ y * t := by
      simpa using (mul_le_mul_of_nonneg_left ht hy₀.le)
    linarith
  have hxy : x * y ≤ 1 := by
    have hb := mul_le_mul_of_nonneg_right hp.1.2 hy₀.le
    nlinarith only [hb, hyt]
  have hy₄ : y ^ 4 ≤ 1 := pow_le_one₀ hy₀.le hy₁
  have hx₂ : 1 < x ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hx₁) (show 0 < x + 1 by linarith)]
  have hpos : 0 < y ^ 2 * (x ^ 2 - y ^ 4) :=
    mul_pos (by positivity) (sub_pos.mpr (hy₄.trans_lt hx₂))
  have hsmall : y ^ 2 * (x ^ 2 - y ^ 4) ≤ 1 := calc
    _ ≤ (x * y) ^ 2 := by nlinarith only [show 0 ≤ y ^ 6 by positivity]
    _ ≤ 1 := pow_le_one₀ (by positivity) hxy
  have he : cubic 0 1 0 (-1) x (y ^ 2) = y ^ 2 * (x ^ 2 - y ^ 4) := by
    norm_num [cubic] <;> ring
  change 0 < |cubic 0 1 0 (-1) x (y ^ 2)| ∧ |cubic 0 1 0 (-1) x (y ^ 2)| ≤ 1
  rw [he, abs_of_pos hpos]
  exact ⟨hpos, hsmall⟩

theorem OMA.solution : type_of% @OMA.S_mo_263135.main := by
  refine ⟨0, 1, 0, -1, 2, by norm_num [cubicDiscriminant], le_rfl, ?_⟩
  apply top_unique
  calc
    ⊤ = volume (⋃ j, box j) := by
      rw [measure_iUnion boxDisjoint measurableBox]
      simp only [boxVolume]
      symm
      apply ENNReal.tsum_const_eq_top_of_ne_zero
      positivity
    _ ≤ _ := measure_mono (iUnion_subset boxSubset)
