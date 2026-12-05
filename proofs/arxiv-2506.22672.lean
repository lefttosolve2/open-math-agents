import OMAStatements.S_arxiv_2506_22672

namespace OMA.S_arxiv_2506_22672

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem positive_pair_difference_root (F : Flag (V := V))
    (hQ : QuasiKahler F) (hG : GriffithsSemipositive F) {a b : V}
    (ha : a ∈ F.positive) (hb : b ∈ F.positive)
    (hsum : a + b ∈ F.roots) (hweight : F.centralWeight (a + b) ≠ 0) :
    a - b ∈ F.roots := by
  classical
  by_contra hdiff
  have hdiag : 0 ≤ (F.curvature a a b b).re := by
    have h := hG (fun x => if x = a then 1 else 0) (fun x => if x = b then 1 else 0)
    simpa only [apply_ite, star_one, star_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', if_pos ha, if_pos hb] using h
  have hma := F.metric_pos a (F.positive_roots a ha).1 (F.positive_roots a ha).2
  have hmb := F.metric_pos b (F.positive_roots b hb).1 (F.positive_roots b hb).2
  have hfactor : diagonalFactor F.positive F.metric a b < 1 := by
    by_cases hp : a + b ∈ F.positive
    · rw [diagonalFactor, if_pos hp, div_lt_one (F.metric_pos _ hsum hweight), hQ a ha b hb hp]
      linarith
    · simp [diagonalFactor, hp]
  rw [F.curvature_eq a ha b hb hsum hweight hdiff] at hdiag
  exact (not_lt_of_ge hdiag)
    (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hfactor) (F.bracket_pos a ha b hb hsum hweight)) hmb)

theorem lengthSquared_neg_eq (a : V) : lengthSquared (-a) = lengthSquared a := by
  simp [lengthSquared]

theorem lengthSquared_parallelogram (a b : V) :
    lengthSquared (a + b) + lengthSquared (a - b) =
      2 * (lengthSquared a + lengthSquared b) := by
  exact parallelogram_law (𝕜 := ℝ)

theorem centralWeight_eq_of_long_difference (F : Flag (V := V))
    (hQ : QuasiKahler F) (hG : GriffithsSemipositive F) {a b : V}
    (ha : a ∈ F.positive) (hb : b ∈ F.positive) (hdiff : a - b ∈ F.roots)
    (hla : lengthSquared a = F.shortLengthSquared)
    (hlb : lengthSquared b = F.shortLengthSquared)
    (hld : lengthSquared (a - b) = 3 * F.shortLengthSquared) :
    F.centralWeight a = F.centralWeight b := by
  have impossible {x y : V} (hx : x ∈ F.positive) (hd : x - y ∈ F.positive)
      (hy : y ∈ F.positive) (hlx : lengthSquared x = F.shortLengthSquared)
      (hly : lengthSquared y = F.shortLengthSquared)
      (hld' : lengthSquared (x - y) = 3 * F.shortLengthSquared) : False := by
    have hsum : (x - y) + y = x := sub_add_cancel x y
    have hr := positive_pair_difference_root F hQ hG hd hy
      (by rw [hsum]; exact (F.positive_roots x hx).1)
      (by rw [hsum]; exact (F.positive_roots x hx).2)
    have hbound := (F.root_bounds _ hr).2
    have hpar := lengthSquared_parallelogram (x - y) y
    rw [hsum, hlx, hld', hly] at hpar
    linarith only [F.short_pos, hbound, hpar]
  by_contra hne
  have hweight : F.centralWeight (a - b) ≠ 0 := by
    simpa only [map_sub, sub_ne_zero] using hne
  rcases F.orientation (a - b) hdiff hweight with hd | hd
  · exact impossible ha hd hb hla hlb hld
  · rw [neg_sub] at hd
    have hld' : lengthSquared (b - a) = 3 * F.shortLengthSquared := by
      rw [← neg_sub a b, lengthSquared_neg_eq, hld]
    exact impossible hb hd ha hlb hla hld'

end OMA.S_arxiv_2506_22672

open OMA.S_arxiv_2506_22672

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_22672.main := by
  intro V _ _ F hQ hG a ha b hb hsum hweight
  by_contra hnot
  let c := -(a + b)
  have hc : c ∈ F.positive := (F.orientation (a + b) hsum hweight).resolve_left hnot
  have hab : a + b = -c := by simp [c]
  have hbc : b + c = -a := by dsimp [c]; abel
  have hca : c + a = -b := by dsimp [c]; abel
  have side {x y z : V} (hx : x ∈ F.positive) (hy : y ∈ F.positive)
      (hz : z ∈ F.positive) (hs : x + y = -z) :
      x - y ∈ F.roots ∧
        lengthSquared z + lengthSquared (x - y) = 2 * (lengthSquared x + lengthSquared y) := by
    refine ⟨positive_pair_difference_root F hQ hG hx hy ?_ ?_, ?_⟩
    · rw [hs]
      exact F.roots_neg z (F.positive_roots z hz).1
    · rw [hs, map_neg, neg_ne_zero]
      exact (F.positive_roots z hz).2
    · simpa only [hs, lengthSquared_neg_eq] using lengthSquared_parallelogram x y
  obtain ⟨hrab, hpab⟩ := side ha hb hc hab
  obtain ⟨hrbc, hpbc⟩ := side hb hc ha hbc
  obtain ⟨hrca, hpca⟩ := side hc ha hb hca
  have hlow_a := (F.root_bounds a (F.positive_roots a ha).1).1
  have hlow_b := (F.root_bounds b (F.positive_roots b hb).1).1
  have hlow_c := (F.root_bounds c (F.positive_roots c hc).1).1
  have htotal : lengthSquared a + lengthSquared b + lengthSquared c ≤
      3 * F.shortLengthSquared := by
    linarith only [hpab, hpbc, hpca, (F.root_bounds _ hrab).2, (F.root_bounds _ hrbc).2,
      (F.root_bounds _ hrca).2]
  have hla : lengthSquared a = F.shortLengthSquared := by
    linarith only [htotal, hlow_a, hlow_b, hlow_c]
  have hlb : lengthSquared b = F.shortLengthSquared := by
    linarith only [htotal, hlow_a, hlow_b, hlow_c]
  have hlc : lengthSquared c = F.shortLengthSquared := by
    linarith only [htotal, hlow_a, hlow_b, hlow_c]
  have hlab : lengthSquared (a - b) = 3 * F.shortLengthSquared := by
    linarith only [hpab, hla, hlb, hlc]
  have hlbc : lengthSquared (b - c) = 3 * F.shortLengthSquared := by
    linarith only [hpbc, hla, hlb, hlc]
  have hwab := centralWeight_eq_of_long_difference F hQ hG ha hb hrab hla hlb hlab
  have hwbc := centralWeight_eq_of_long_difference F hQ hG hb hc hrbc hlb hlc hlbc
  have hwzero := congrArg F.centralWeight (show a + b + c = 0 by simp [c])
  simp only [map_add, map_zero] at hwzero
  exact (F.positive_roots a ha).2 (by linarith only [hwab, hwbc, hwzero])
