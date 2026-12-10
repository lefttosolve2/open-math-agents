import OMAStatements.S_mo_433479

-- Two-ended metamorphosis from one-sided patches with large seam tiles.
-- Credit: @para1lel

namespace OMA.R_mo_433479_R1

open Set MeasureTheory OMA.S_mo_433479

private theorem shape_area_pos {S : Set Plane} (hS : IsShape S) :
    0 < (volume S).toReal := by
  apply ENNReal.toReal_pos_iff.mpr
  refine ⟨Measure.measure_pos_of_nonempty_interior _ ?_, hS.1.measure_lt_top⟩
  by_contra he
  have hEmpty : interior S = ∅ := not_nonempty_iff_eq_empty.mp he
  have hNo := hS.2.1.nonempty
  rw [hS.2.2, hEmpty, closure_empty] at hNo
  exact not_nonempty_empty hNo

private noncomputable abbrev moved (f : Plane → Plane) (hf : Isometry f)
    (p : Placement) : Placement :=
  ⟨p.shape, f ∘ p.place, hf.comp p.distancePreserving⟩

private theorem moved_image {f : Plane → Plane} {hf : Isometry f} {p : Placement} :
    (moved f hf p).image = f '' p.image := by
  rw [Placement.image, Placement.image, range_comp]

private theorem contact_bound {S T : Set Plane} (hS : IsShape S) (hT : IsShape T)
    {C R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hscale : 4 * C < ε * R)
    (hSB : S ⊆ Metric.closedBall 0 (C * R)) (hTB : T ⊆ Metric.closedBall 0 (C * R))
    (hLarge : S = T ∨ R ^ 2 ≤ (volume S).toReal ∨ R ^ 2 ≤ (volume T).toReal) :
    Metric.hausdorffDist S T < ε * (((volume S).toReal + (volume T).toReal) / 2) := by
  rcases hLarge with rfl | hSlarge | hTlarge
  · rw [Metric.hausdorffDist_self_zero]
    positivity [shape_area_pos hS]
  all_goals
    have hSn := hS.2.1.nonempty
    have hTn := hT.2.1.nonempty
    obtain ⟨s, hs⟩ := hSn
    obtain ⟨t, ht⟩ := hTn
    have hD (x y : Plane) (hx : x ∈ Metric.closedBall 0 (C * R))
        (hy : y ∈ Metric.closedBall 0 (C * R)) : dist x y ≤ 2 * (C * R) := by
      have h := dist_triangle_right x y 0
      linarith [Metric.mem_closedBall.mp hx, Metric.mem_closedBall.mp hy]
    have hHaus : Metric.hausdorffDist S T ≤ 2 * (C * R) :=
      Metric.hausdorffDist_le_of_mem_dist (dist_nonneg.trans (hD s t (hSB hs) (hTB ht)))
        (fun x hx ↦ ⟨t, ht, hD x t (hSB hx) (hTB ht)⟩)
        (fun y hy ↦ ⟨s, hs, hD y s (hTB hy) (hSB hs)⟩)
    have hVol : R ^ 2 ≤ (volume S).toReal + (volume T).toReal := by
      first
      | linarith [hSlarge, shape_area_pos hT]
      | linarith [hTlarge, shape_area_pos hS]
    have hGap := mul_lt_mul_of_pos_right hscale hR
    have hArea := mul_le_mul_of_nonneg_left hVol hε.le
    nlinarith only [hHaus, hGap, hArea]

/-- A one-sided patch can end at a straight seam. Only large tiles meet that seam,
and every shape other than the prescribed end tile has quadratic area at the chosen scale.
The shape representatives all lie in a ball of radius linear in that scale. -/
def H1 : Prop :=
  ∀ A : Set Plane, IsTile A → ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
    ∃ (shapes : Finset (Set Plane)) (P : Set Placement) (L : ℝ), 0 ≤ L ∧
      (∀ S ∈ shapes, IsShape S ∧ S ⊆ Metric.closedBall 0 (C * R) ∧
        (S ≠ A → R ^ 2 ≤ (volume S).toReal)) ∧
      (∀ p ∈ P, p.shape ∈ shapes) ∧
      (∀ x : Plane, x 0 ≤ 0 → ∃ p ∈ P, x ∈ p.image) ∧
      (∀ p ∈ P, ∀ x ∈ p.image, x 0 ≤ 0 ∧
        (x 0 < -L → p.shape = A) ∧ (x 0 = 0 → p.shape ≠ A)) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
        ∀ x : p.shape, x.val ∈ interior p.shape → p.place x ∉ q.image)

/-- In a closed half-plane, the image of an interior point of a planar shape lies in the
open half-plane. This is the planar interior-preservation lemma needed at the seam. -/
def H2 : Prop :=
  ∀ p : Placement, (∀ x ∈ p.image, x 0 ≤ 0) →
    ∀ x : p.shape, x.val ∈ interior p.shape → (p.place x) 0 < 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_433479.main := by
  classical
  intro hPatch hInterior A B ε hA hB hε
  obtain ⟨CA, hCA, hPatchA⟩ := hPatch A hA
  obtain ⟨CB, hCB, hPatchB⟩ := hPatch B hB
  let C := max CA CB
  let R := 1 + 4 * C / ε
  have hC : 0 < C := hCA.trans_le (le_max_left _ _)
  have hRone : 1 ≤ R := by
    dsimp [R]
    exact le_add_of_nonneg_right (by positivity)
  have hR : 0 < R := zero_lt_one.trans_le hRone
  have hscale : 4 * C < ε * R := by
    dsimp [R]
    rw [mul_add, mul_one, mul_comm ε, div_mul_cancel₀ _ hε.ne']
    linarith
  obtain ⟨SA, P, LA, hLA, hSA, hPS, hPCover, hPPos, hPDisj⟩ := hPatchA R hRone
  obtain ⟨SB, Q, LB, hLB, hSB, hQS, hQCover, hQPos, hQDisj⟩ := hPatchB R hRone
  let v : Plane := EuclideanSpace.single 0 LA
  have hv : v 0 = LA := by simp [v]
  let f : Plane → Plane := fun x ↦ x + v
  let g : Plane → Plane := fun x ↦ -x + v
  have hf : Isometry f := Isometry.of_dist_eq fun x y ↦ dist_add_right x y v
  have hg : Isometry g := hf.comp isometry_neg
  have hf0 (x : Plane) : f x 0 = x 0 + LA := by simp [f, hv]
  have hg0 (x : Plane) : g x 0 = -(x 0) + LA := by simp [g, hv]
  let U : Set Placement := moved f hf '' P ∪ moved g hg '' Q
  have hAinfo (p : Placement) (hp : p ∈ P) := hSA p.shape (hPS p hp)
  have hBinfo (p : Placement) (hp : p ∈ Q) := hSB p.shape (hQS p hp)
  have hShape (S : Set Plane) (hS : S ∈ SA ∪ SB) :
      IsShape S ∧ S ⊆ Metric.closedBall 0 (C * R) := by
    rcases Finset.mem_union.mp hS with h | h
    · exact ⟨(hSA S h).1, (hSA S h).2.1.trans (Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le))⟩
    · exact ⟨(hSB S h).1, (hSB S h).2.1.trans (Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le))⟩
  have hShapeMem (p : Placement) (hp : p ∈ U) : p.shape ∈ SA ∪ SB := by
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Finset.mem_union_left _ (hPS q hq)
    · exact Finset.mem_union_right _ (hQS q hq)
  have hNoCover {a : Plane → Plane} {ha : Isometry a} {V : Set Placement}
      (hV : ∀ p ∈ V, ∀ q ∈ V, p ≠ q →
        ∀ x : p.shape, x.val ∈ interior p.shape → p.place x ∉ q.image)
      {p q : Placement} (hp : p ∈ V) (hq : q ∈ V)
      (hpq : moved a ha p ≠ moved a ha q) (x : p.shape) (hx : x.val ∈ interior p.shape) :
      a (p.place x) ∉ (moved a ha q).image := by
    rw [moved_image]
    rintro ⟨y, hy, he⟩
    exact hV p hp q hq (fun h ↦ hpq (congrArg (moved a ha) h)) x hx (ha.injective he ▸ hy)
  have hPi {p : Placement} (hp : p ∈ P) (x : p.shape) (hx : x.val ∈ interior p.shape) :
      (p.place x) 0 < 0 := hInterior p (fun z hz ↦ (hPPos p hp z hz).1) x hx
  have hQi {q : Placement} (hq : q ∈ Q) (x : q.shape) (hx : x.val ∈ interior q.shape) :
      (q.place x) 0 < 0 := hInterior q (fun z hz ↦ (hQPos q hq z hz).1) x hx
  have hLeft {p : Placement} (hp : p ∈ P) {z : Plane} (hz : z ∈ (moved f hf p).image) :
      z 0 ≤ LA := by
    rw [moved_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [hf0]
    linarith [(hPPos p hp x hx).1]
  have hRight {q : Placement} (hq : q ∈ Q) {z : Plane} (hz : z ∈ (moved g hg q).image) :
      LA ≤ z 0 := by
    rw [moved_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [hg0]
    linarith [(hQPos q hq x hx).1]
  refine ⟨SA ∪ SB, U, ⟨fun S hS ↦ (hShape S hS).1, hShapeMem, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z 0 ≤ LA
    · obtain ⟨p, hp, hx⟩ := hPCover (z - v) (by simpa [hv, sub_nonpos] using hz)
      exact ⟨moved f hf p, Or.inl (mem_image_of_mem _ hp),
        moved_image.symm ▸ ⟨z - v, hx, sub_add_cancel z v⟩⟩
    · obtain ⟨q, hq, hx⟩ := hQCover (v - z) (by simpa [hv, sub_nonpos] using (le_of_not_ge hz))
      exact ⟨moved g hg q, Or.inr (mem_image_of_mem _ hq),
        moved_image.symm ▸ ⟨v - z, hx, by dsimp [g]; abel⟩⟩
  · intro p hp q hq hpq x hx
    rcases hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
      rcases hq with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact hNoCover hPDisj ha hb hpq x hx
    · intro h
      have hRz := hRight hb h
      change LA ≤ f (a.place x) 0 at hRz
      rw [hf0] at hRz
      linarith [hPi ha x hx]
    · intro h
      have hLz := hLeft hb h
      change g (a.place x) 0 ≤ LA at hLz
      rw [hg0] at hLz
      linarith [hQi ha x hx]
    · exact hNoCover hQDisj ha hb hpq x hx
  · intro p hp z hz hz0
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [moved_image] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      rw [hf0] at hz0
      exact (hPPos q hq x hx).2.1 (by linarith)
    · linarith [hRight hq hz]
  · refine ⟨LA + LB, ?_⟩
    intro p hp z hz hz0
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · linarith [hLeft hq hz]
    · rw [moved_image] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      rw [hg0] at hz0
      exact (hQPos q hq x hx).2.1 (by linarith)
  · intro p hp q hq hTouch
    obtain ⟨hpS, hpB⟩ := hShape p.shape (hShapeMem p hp)
    obtain ⟨hqS, hqB⟩ := hShape q.shape (hShapeMem q hq)
    refine contact_bound hpS hqS hR hε hscale hpB hqB ?_
    obtain ⟨z, hzp, hzq⟩ := hTouch
    rcases hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
      rcases hq with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · by_cases h : a.shape = A
      · by_cases h' : b.shape = A
        · exact Or.inl (h.trans h'.symm)
        · exact Or.inr (Or.inr ((hAinfo b hb).2.2 h'))
      · exact Or.inr (Or.inl ((hAinfo a ha).2.2 h))
    · have hSeam : z 0 = LA := le_antisymm (hLeft ha hzp) (hRight hb hzq)
      rw [moved_image] at hzp
      obtain ⟨x, hx, rfl⟩ := hzp
      rw [hf0] at hSeam
      exact Or.inr (Or.inl ((hAinfo a ha).2.2 ((hPPos a ha x hx).2.2 (by linarith))))
    · have hSeam : z 0 = LA := le_antisymm (hLeft hb hzq) (hRight ha hzp)
      rw [moved_image] at hzp
      obtain ⟨x, hx, rfl⟩ := hzp
      rw [hg0] at hSeam
      exact Or.inr (Or.inl ((hBinfo a ha).2.2 ((hQPos a ha x hx).2.2 (by linarith))))
    · by_cases h : a.shape = B
      · by_cases h' : b.shape = B
        · exact Or.inl (h.trans h'.symm)
        · exact Or.inr (Or.inr ((hBinfo b hb).2.2 h'))
      · exact Or.inr (Or.inl ((hBinfo a ha).2.2 h))

end OMA.R_mo_433479_R1
