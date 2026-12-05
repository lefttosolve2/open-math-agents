import OMAStatements.S_arxiv_2506_22672

namespace OMA.S_arxiv_2506_22672

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Classical in
lemma good (F : Flag (V := V)) (hQ : QuasiKahler F) (hG : GriffithsSemipositive F)
    (x : V) (hx : x ∈ F.positive) (y : V) (hy : y ∈ F.positive)
    (hs : x + y ∈ F.roots) (hw : F.centralWeight (x + y) ≠ 0) : x - y ∈ F.roots := by
  by_contra hd
  have heq := F.curvature_eq x hx y hy hs hw hd
  have hb := F.bracket_pos x hx y hy hs hw
  have hxr := F.positive_roots x hx
  have hyr := F.positive_roots y hy
  have hmy := F.metric_pos y hyr.1 hyr.2
  have hmx := F.metric_pos x hxr.1 hxr.2
  have hdiag : diagonalFactor F.positive F.metric x y < 1 := by
    unfold diagonalFactor
    split_ifs with h
    · rw [hQ x hx y hy h, div_lt_one (by linarith)]; linarith
    · norm_num
  have hneg : (F.curvature x x y y).re < 0 := by
    rw [heq]
    have := mul_pos hb hmy
    nlinarith
  have := hG (fun t => if t = x then 1 else 0) (fun t => if t = y then 1 else 0)
  have hst : ∀ z : V, star (if z = x then (1:ℂ) else 0) = if z = x then 1 else 0 := by
    intro z; split_ifs <;> simp
  have hst2 : ∀ z : V, star (if z = y then (1:ℂ) else 0) = if z = y then 1 else 0 := by
    intro z; split_ifs <;> simp
  simp only [hst, hst2, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.sum_ite_eq, hx, hy, if_true, Finset.sum_const_zero] at this
  linarith

lemma key (F : Flag (V := V)) (hQ : QuasiKahler F) (hG : GriffithsSemipositive F)
    (x : V) (hx : x ∈ F.positive) (y : V) (hy : y ∈ F.positive)
    (hs : x + y ∈ F.roots) (hw : F.centralWeight (x + y) ≠ 0)
    (hw2 : F.centralWeight (x - y) ≠ 0) :
    lengthSquared x = F.shortLengthSquared ∧ lengthSquared y = F.shortLengthSquared ∧
      lengthSquared (x + y) = 3 * F.shortLengthSquared := by
  have hd := good F hQ hG x hx y hy hs hw
  have hxr := F.positive_roots x hx
  have hyr := F.positive_roots y hy
  have b1 := F.root_bounds _ hs
  have b2 := F.root_bounds _ hd
  have b3 := F.root_bounds _ hxr.1
  have b4 := F.root_bounds _ hyr.1
  rcases F.orientation _ hd hw2 with h | h
  · have h' : x - y + y ∈ F.roots := by simpa using hxr.1
    have h'' : F.centralWeight (x - y + y) ≠ 0 := by simpa using hxr.2
    have e := good F hQ hG _ h y hy h' h''
    have b5 := F.root_bounds _ e
    have iden : lengthSquared (x + y) + lengthSquared (x - y - y) - lengthSquared x
        - lengthSquared (x - y) = 4 * lengthSquared y := by
      simp only [lengthSquared, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, real_inner_comm x y]; ring
    refine ⟨by linarith, by linarith, by linarith⟩
  · have h' : -(x - y) + x ∈ F.roots := by simpa using hyr.1
    have h'' : F.centralWeight (-(x - y) + x) ≠ 0 := by simpa using hyr.2
    have e := good F hQ hG _ h x hx h' h''
    have b5 := F.root_bounds _ e
    have iden : lengthSquared (x + y) + lengthSquared (-(x - y) - x) - lengthSquared y
        - lengthSquared (x - y) = 4 * lengthSquared x := by
      simp only [lengthSquared, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_neg_left, inner_neg_right, real_inner_comm x y]; ring
    refine ⟨by linarith, by linarith, by linarith⟩

end OMA.S_arxiv_2506_22672

open OMA.S_arxiv_2506_22672 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_22672.main := by
  intro V _ _ F hQ hG a ha b hb hs hw
  by_contra hn
  have hc : -(a + b) ∈ F.positive := (F.orientation _ hs hw).resolve_left hn
  have hs2 : b + -(a + b) ∈ F.roots := by
    have := F.roots_neg a (F.positive_roots a ha).1
    convert this using 1; abel
  have hs3 : -(a + b) + a ∈ F.roots := by
    have := F.roots_neg b (F.positive_roots b hb).1
    convert this using 1; abel
  have wa := (F.positive_roots a ha).2
  have wb := (F.positive_roots b hb).2
  have hw' : F.centralWeight a + F.centralWeight b ≠ 0 := by simpa using hw
  have hL2 : lengthSquared (b + -(a + b)) = lengthSquared a := by
    have : b + -(a + b) = -a := by abel
    rw [this]; simp [lengthSquared]
  have hL3 : lengthSquared (-(a + b) + a) = lengthSquared b := by
    have : -(a + b) + a = -b := by abel
    rw [this]; simp [lengthSquared]
  have hsp := F.short_pos
  by_cases h1 : F.centralWeight (a - b) = 0
  · have k2 := key F hQ hG b hb _ hc hs2 (by simp only [map_add, map_neg]; intro h; apply wa; linarith)
      (by simp at h1 ⊢; intro h; apply hw'; linarith)
    have k3 := key F hQ hG _ hc a ha hs3 (by simp only [map_add, map_neg]; intro h; apply wb; linarith)
      (by simp at h1 ⊢; intro h; apply hw'; linarith)
    rw [hL3] at k3; linarith [k2.1, k3.2.2]
  · have k1 := key F hQ hG a ha b hb hs hw h1
    by_cases h2 : F.centralWeight (b - -(a + b)) = 0
    · have k3 := key F hQ hG _ hc a ha hs3 (by simp only [map_add, map_neg]; intro h; apply wb; linarith)
        (by simp at h2 ⊢; intro h; apply wa; linarith)
      rw [hL3] at k3; linarith [k1.2.1, k3.2.2]
    · have k2 := key F hQ hG b hb _ hc hs2 (by simp only [map_add, map_neg]; intro h; apply wa; linarith) h2
      rw [hL2] at k2; linarith [k1.1, k2.2.2]
