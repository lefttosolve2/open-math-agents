import OMAStatements.S_mo_87686
open Real

/-!
# A projection DPP whose extreme pair fails the rank-two test

Source: https://mathoverflow.net/questions/87686
-/

namespace ExtremePair
open MeasureTheory Set Matrix OMA.S_mo_87686
noncomputable section

private def cell (k : ℕ) : Set ℝ := Ioo (k : ℝ) (k + 1)
def band (n r : ℕ) : Set ℝ := ⋃ i : Fin n, cell (3 * i.1 + r)

lemma cell_length (k : ℕ) : volume.real (cell k) = 1 := by
  simp [cell, volume_real_Ioo]

lemma cell_finite (k : ℕ) : volume (cell k) ≠ ⊤ := by
  simp [cell, volume_Ioo]

lemma before {i j : ℕ} (h : i < j) : (i : ℝ) + 1 ≤ j :=
  mod_cast h

lemma cells_disjoint {i j : ℕ} (h : i ≠ j) : Disjoint (cell i) (cell j) := by
  rw [disjoint_left]
  intro x hx hy
  change (i : ℝ) < x ∧ x < i + 1 at hx
  change (j : ℝ) < x ∧ x < j + 1 at hy
  rcases lt_or_gt_of_ne h with hlt | hgt
  · linarith [before hlt]
  · linarith [before hgt]

lemma band_meas (n r : ℕ) : MeasurableSet (band n r) :=
  MeasurableSet.iUnion fun _ => measurableSet_Ioo

lemma band_length (n r : ℕ) : volume.real (band n r) = n := by
  unfold band
  rw [measureReal_iUnion_fintype _ _ (fun _ => cell_finite _)]
  · simp [cell_length]
  · intro i j h
    apply cells_disjoint
    have : i.1 ≠ j.1 := fun e => h (Fin.ext e)
    omega
  · exact fun _ => measurableSet_Ioo

lemma bands_disjoint (m n p q : ℕ) (hp : p < 3) (hq : q < 3) (h : p ≠ q) :
    Disjoint (band m p) (band n q) := by
  simp only [band, disjoint_iUnion_left, disjoint_iUnion_right]
  intro i j
  apply cells_disjoint
  omega

lemma cell_between {p q k : ℕ} {x y : ℝ} (hx : x ∈ cell p) (hy : y ∈ cell q)
    (hp : k ≠ p) (hq : k ≠ q) :
    volume.real (cell k ∩ Ioo (min x y) (max x y)) =
      if p < k ∧ k < q ∨ q < k ∧ k < p then 1 else 0 := by
  change (p : ℝ) < x ∧ x < p + 1 at hx
  change (q : ℝ) < y ∧ y < q + 1 at hy
  rcases lt_or_gt_of_ne hp with kp | pk <;> rcases lt_or_gt_of_ne hq with kq | qk
  · have e : cell k ∩ Ioo (min x y) (max x y) = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      rintro z ⟨hz, hz'⟩
      have hi : z < (k : ℝ) + 1 := hz.2
      have lo := lt_min_iff.2 (show (k : ℝ) + 1 < x ∧ (k : ℝ) + 1 < y from
        ⟨lt_of_le_of_lt (before kp) hx.1, lt_of_le_of_lt (before kq) hy.1⟩)
      exact (not_lt_of_ge (le_of_lt (lo.trans hz'.1))) hi
    rw [e, measureReal_empty, if_neg (by omega)]
  · have e : cell k ∩ Ioo (min x y) (max x y) = cell k := by
      apply inter_eq_left.2
      intro z hz
      exact ⟨lt_of_le_of_lt (min_le_right _ _) ((hy.2.trans_le (before qk)).trans hz.1),
        lt_of_lt_of_le ((hz.2.trans_le (before kp)).trans hx.1) (le_max_left _ _)⟩
    rw [e, cell_length, if_pos (by omega)]
  · have e : cell k ∩ Ioo (min x y) (max x y) = cell k := by
      apply inter_eq_left.2
      intro z hz
      exact ⟨lt_of_le_of_lt (min_le_left _ _) ((hx.2.trans_le (before pk)).trans hz.1),
        lt_of_lt_of_le ((hz.2.trans_le (before kq)).trans hy.1) (le_max_right _ _)⟩
    rw [e, cell_length, if_pos (by omega)]
  · have e : cell k ∩ Ioo (min x y) (max x y) = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      rintro z ⟨hz, hz'⟩
      have hi := max_lt_iff.2 (show x < (k : ℝ) ∧ y < (k : ℝ) from
        ⟨hx.2.trans_le (before pk), hy.2.trans_le (before qk)⟩)
      exact (not_lt_of_ge (le_of_lt hz.1)) (hz'.2.trans hi)
    rw [e, measureReal_empty, if_neg (by omega)]

def counts (i j : Fin 5) : ℝ :=
  ∑ k : Fin 4, if i.1 ≤ k.1 ∧ k.1 < j.1 ∨ j.1 ≤ k.1 ∧ k.1 < i.1 then 1 else 0

lemma middle (i j : Fin 5) {x y : ℝ}
    (hx : x ∈ cell (3*i.1+0)) (hy : y ∈ cell (3*j.1+1)) :
    middleMass (band 4 2) x y = counts i j := by
  simp only [middleMass, band, iUnion_inter]
  rw [measureReal_iUnion_fintype _ _ (fun _ =>
    ne_top_of_le_ne_top (cell_finite _) (measure_mono inter_subset_left))]
  · apply Finset.sum_congr rfl
    intro k _
    rw [cell_between hx hy (by omega) (by omega)]
    apply if_congr _ rfl rfl
    omega
  · intro k l h
    apply Disjoint.mono inter_subset_left inter_subset_left
    apply cells_disjoint
    have : k.1 ≠ l.1 := fun e => h (Fin.ext e)
    omega
  · exact fun _ => measurableSet_Ioo.inter measurableSet_Ioo

lemma grid_intensity (i j : Fin 5) {x y : ℝ}
    (hx : x ∈ cell (3*i.1+0)) (hy : y ∈ cell (3*j.1+1)) :
    extremeIntensity (band 5 0) (band 5 1) (band 4 2) x y = counts i j / 100 := by
  have xa : x ∈ band 5 0 := mem_iUnion.2 ⟨i, hx⟩
  have yb : y ∈ band 5 1 := mem_iUnion.2 ⟨j, hy⟩
  have xc : x ∉ band 4 2 := disjoint_left.1 (bands_disjoint 5 4 0 2 (by decide) (by decide) (by decide)) xa
  have yc : y ∉ band 4 2 := disjoint_left.1 (bands_disjoint 5 4 1 2 (by decide) (by decide) (by decide)) yb
  simp [extremeIntensity, contribution, xa, yb, xc, yc, middle i j hx hy, band_length]
  norm_num

lemma pick {k : ℕ} {P : ℝ → Prop} (h : ∀ᵐ x ∂volume, P x) :
    ∃ x ∈ cell k, P x := by
  apply Measure.exists_mem_of_measure_ne_zero_of_ae _ (ae_restrict_of_ae h)
  simp [cell, volume_Ioo]

def distMat : Matrix (Fin 5) (Fin 5) ℝ := fun i j => counts i j

def inverse8 : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j =>
    if i.1 = j.1 then (if i.1 = 0 ∨ i.1 = 4 then -3 else -8)
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 4
    else if (i.1 = 0 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 0) then 1 else 0

lemma full_rank : 5 ≤ distMat.rank := by
  let M := (1 / 8 : ℝ) • inverse8
  have hinv : distMat * M = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [distMat, counts, Fin.sum_univ_succ]
    fin_cases i <;> fin_cases j <;>
      norm_num [M, inverse8, Matrix.one_apply]
  have h := rank_mul_le_left distMat M
  simpa [hinv] using h

lemma obstruction (a b c d : ℝ → ℝ) (xs ys : Fin 5 → ℝ)
    (h : ∀ i j, counts i j / 100 = rankTwo a b c d (xs i) (ys j)) : False := by
  let U : Matrix (Fin 5) (Fin 4) ℝ := fun i =>
    ![a (xs i) * c (xs i), a (xs i) * d (xs i),
      b (xs i) * c (xs i), b (xs i) * d (xs i)]
  let V : Matrix (Fin 4) (Fin 5) ℝ := fun k j => 100 *
    ![b (ys j) * d (ys j), -(b (ys j) * c (ys j)),
      -(a (ys j) * d (ys j)), a (ys j) * c (ys j)] k
  have heq : distMat = U * V := by
    ext i j
    change counts i j = _
    rw [(div_eq_iff (by norm_num : (100 : ℝ) ≠ 0)).1 (h i j)]
    rw [Matrix.mul_apply]
    simp [U, V, rankTwo, Fin.sum_univ_succ]
    ring
  have lo := full_rank
  have hi := (rank_mul_le_left U V).trans (rank_le_width U)
  rw [← heq] at hi
  omega

theorem counterexample : type_of% @OMA.S_mo_87686.main := by
  refine ⟨band 5 0, band 5 1, band 4 2, band_meas .., band_meas .., band_meas ..,
    bands_disjoint _ _ _ _ (by decide) (by decide) (by decide),
    bands_disjoint _ _ _ _ (by decide) (by decide) (by decide),
    bands_disjoint _ _ _ _ (by decide) (by decide) (by decide),
    by norm_num [band_length], by norm_num [band_length], by norm_num [band_length], ?_⟩
  rintro ⟨a, b, c, d, h⟩
  choose xs hxs hr using fun i : Fin 5 => pick (k := 3*i.1+0) h
  have hc := ae_all_iff.2 hr
  choose ys hys hg using fun j : Fin 5 => pick (k := 3*j.1+1) hc
  apply obstruction a b c d xs ys
  intro i j
  exact (grid_intensity i j (hxs i) (hys j)).symm.trans (hg j i)

end
end ExtremePair

theorem OMA.solution : type_of% @OMA.S_mo_87686.main :=
  ExtremePair.counterexample

