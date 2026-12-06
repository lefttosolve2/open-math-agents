import OMAStatements.S_mo_350735

namespace OMA.S_mo_350735
open MeasureTheory

noncomputable def pt (a b : ℝ) : Plane := !₂[a, b]

@[simp] lemma pt0 (a b : ℝ) : (pt a b) 0 = a := by simp [pt]
@[simp] lemma pt1 (a b : ℝ) : (pt a b) 1 = b := by simp [pt]

lemma ext2 {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> simp [h0, h1]

lemma coord_le_dist (x y : Plane) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  rw [EuclideanSpace.dist_eq]
  apply Real.le_sqrt_of_sq_le
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp [Real.dist_eq, sq_abs] <;> nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

def hs (p q r : ℝ) : Set Plane := {x | 0 ≤ p * x 0 + q * x 1 + r}

@[simp] lemma mem_hs (p q r : ℝ) (x : Plane) : x ∈ hs p q r ↔ 0 ≤ p * x 0 + q * x 1 + r := Iff.rfl

lemma convex_hs (p q r : ℝ) : Convex ℝ (hs p q r) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_hs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  have : p * (a * x 0 + b * y 0) + q * (a * x 1 + b * y 1) + r
      = a * (p * x 0 + q * x 1 + r) + b * (p * y 0 + q * y 1 + r) := by
    linear_combination (-r) * hab
  rw [this]; positivity

lemma mem_tri {a b c x : Plane} (α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hs : α + β + γ = 1) (h0 : x 0 = α * a 0 + β * b 0 + γ * c 0)
    (h1 : x 1 = α * a 1 + β * b 1 + γ * c 1) : x ∈ convexHull ℝ {a, b, c} := by
  have hx : x = ∑ i : Fin 3, ![α, β, γ] i • ![a, b, c] i := by
    apply ext2 <;> simp [Fin.sum_univ_three, h0, h1]
  rw [hx]
  apply (convex_convexHull ℝ _).sum_mem
  · intro i _; fin_cases i <;> simp [hα, hβ, hγ]
  · simp [Fin.sum_univ_three, hs]
  · intro i _; fin_cases i <;> simp [subset_convexHull ℝ _ (by simp : a ∈ ({a,b,c} : Set Plane)),
      subset_convexHull ℝ _ (by simp : b ∈ ({a,b,c} : Set Plane)),
      subset_convexHull ℝ _ (by simp : c ∈ ({a,b,c} : Set Plane))]

lemma interior_nonempty_of {S : Set Plane} (p : Plane) (r : ℝ) (hr : 0 < r)
    (h : ∀ x : Plane, |x 0 - p 0| < r → |x 1 - p 1| < r → x ∈ S) : (interior S).Nonempty := by
  refine ⟨p, ?_⟩
  have : Metric.ball p r ⊆ interior S := by
    apply interior_maximal _ Metric.isOpen_ball
    intro x hx
    rw [Metric.mem_ball] at hx
    exact h x (lt_of_le_of_lt (coord_le_dist x p 0) hx) (lt_of_le_of_lt (coord_le_dist x p 1) hx)
  exact this (Metric.mem_ball_self hr)

lemma disj_of {S T : Set Plane} (p q c : ℝ) (hpq : p ≠ 0 ∨ q ≠ 0)
    (hS : ∀ x ∈ S, p * x 0 + q * x 1 ≤ c) (hT : ∀ x ∈ T, c ≤ p * x 0 + q * x 1) :
    Disjoint (interior S) (interior T) := by
  rw [Set.disjoint_left]
  intro z hzS hzT
  have hU : interior S ∩ interior T ∈ nhds z :=
    (isOpen_interior.inter isOpen_interior).mem_nhds ⟨hzS, hzT⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have key : ∀ y ∈ Metric.ball z ε, p * y 0 + q * y 1 = c := by
    intro y hy
    have := hball hy
    exact le_antisymm (hS y (interior_subset this.1)) (hT y (interior_subset this.2))
  have hz := key z (Metric.mem_ball_self hε)
  have h0 := key (z + EuclideanSpace.single 0 (ε/2)) (by
    rw [Metric.mem_ball, dist_self_add_left, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (by linarith)]; linarith)
  have h1 := key (z + EuclideanSpace.single 1 (ε/2)) (by
    rw [Metric.mem_ball, dist_self_add_left, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_pos (by linarith)]; linarith)
  simp at h0 h1
  rcases hpq with hp | hq
  · apply hp
    have : p * (ε / 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · linarith
  · apply hq
    have : q * (ε / 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · linarith

noncomputable def R (c : Plane) : Plane ≃ᵢ Plane :=
  (AffineIsometryEquiv.pointReflection ℝ c).toIsometryEquiv

@[simp] lemma R0 (c x : Plane) : R c x 0 = 2 * c 0 - x 0 := by
  simp [R, AffineIsometryEquiv.pointReflection_apply]; ring
@[simp] lemma R1 (c x : Plane) : R c x 1 = 2 * c 1 - x 1 := by
  simp [R, AffineIsometryEquiv.pointReflection_apply]; ring

lemma R_inv (c x : Plane) : R c (R c x) = x := by
  apply ext2 <;> simp

lemma mem_R_image (c y : Plane) (S : Set Plane) : y ∈ R c '' S ↔ R c y ∈ S := by
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [R_inv]
  · intro h; exact ⟨R c y, h, R_inv c y⟩

lemma hull_sub3 {a b c : Plane} {S : Set Plane} (hS : Convex ℝ S) (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) : convexHull ℝ {a, b, c} ⊆ S :=
  convexHull_min (by simp [Set.insert_subset_iff, ha, hb, hc]) hS

def HA : Set Plane := hs 0 (-1) 2 ∩ hs 1 1 0 ∩ hs (-1) 7 0
def HB : Set Plane := hs 0 1 0 ∩ hs 1 (-1) 0 ∩ hs (-1) (-1) 8
def HQ : Set Plane := hs (-1) 7 0 ∩ hs (-1) (-1) 8 ∩ hs 0 (-1) 2 ∩ hs 1 (-1) 0
def HT2 : Set Plane := hs (-1) 1 0 ∩ hs 0 (-1) 2 ∩ hs 1 1 0
def HT1 : Set Plane := hs 0 (-1) 2 ∩ hs 1 1 (-8) ∩ hs (-1) 7 0

lemma memHA (x : Plane) : x ∈ HA ↔ x 1 ≤ 2 ∧ 0 ≤ x 0 + x 1 ∧ 0 ≤ 7 * x 1 - x 0 := by
  simp only [HA, Set.mem_inter_iff, mem_hs]; constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
lemma memHB (x : Plane) : x ∈ HB ↔ 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 + x 1 ≤ 8 := by
  simp only [HB, Set.mem_inter_iff, mem_hs]; constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
lemma memHQ (x : Plane) : x ∈ HQ ↔ x 0 ≤ 7 * x 1 ∧ x 0 + x 1 ≤ 8 ∧ x 1 ≤ 2 ∧ x 1 ≤ x 0 := by
  simp only [HQ, Set.mem_inter_iff, mem_hs]; constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩
lemma memHT2 (x : Plane) : x ∈ HT2 ↔ x 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ 0 ≤ x 0 + x 1 := by
  simp only [HT2, Set.mem_inter_iff, mem_hs]; constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
lemma memHT1 (x : Plane) : x ∈ HT1 ↔ x 1 ≤ 2 ∧ 8 ≤ x 0 + x 1 ∧ x 0 ≤ 7 * x 1 := by
  simp only [HT1, Set.mem_inter_iff, mem_hs]; constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

lemma cHA : Convex ℝ HA := ((convex_hs _ _ _).inter (convex_hs _ _ _)).inter (convex_hs _ _ _)
lemma cHB : Convex ℝ HB := ((convex_hs _ _ _).inter (convex_hs _ _ _)).inter (convex_hs _ _ _)
lemma cHT2 : Convex ℝ HT2 := ((convex_hs _ _ _).inter (convex_hs _ _ _)).inter (convex_hs _ _ _)
lemma cHT1 : Convex ℝ HT1 := ((convex_hs _ _ _).inter (convex_hs _ _ _)).inter (convex_hs _ _ _)
lemma cHQ : Convex ℝ HQ :=
  (((convex_hs _ _ _).inter (convex_hs _ _ _)).inter (convex_hs _ _ _)).inter (convex_hs _ _ _)

lemma hullA : triangle (pt 0 0) (pt (-2) 2) (pt 14 2) = HA := by
  apply Set.Subset.antisymm
  · apply hull_sub3 cHA <;> rw [memHA] <;> norm_num
  · intro x hx
    rw [memHA] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    exact mem_tri ((2 - x 1)/2) ((7 * x 1 - x 0)/16) ((x 0 + x 1)/16) (by linarith) (by linarith)
      (by linarith) (by ring) (by simp <;> ring) (by simp <;> ring)

lemma hullB : triangle (pt 0 0) (pt 8 0) (pt 4 4) = HB := by
  apply Set.Subset.antisymm
  · apply hull_sub3 cHB <;> rw [memHB] <;> norm_num
  · intro x hx
    rw [memHB] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    exact mem_tri ((8 - x 0 - x 1)/8) ((x 0 - x 1)/8) (x 1/4) (by linarith) (by linarith)
      (by linarith) (by ring) (by simp <;> ring) (by simp <;> ring)

lemma hullT2 : convexHull ℝ {pt 0 0, pt 2 2, pt (-2) 2} = HT2 := by
  apply Set.Subset.antisymm
  · apply hull_sub3 cHT2 <;> rw [memHT2] <;> norm_num
  · intro x hx
    rw [memHT2] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    exact mem_tri ((2 - x 1)/2) ((x 0 + x 1)/4) ((x 1 - x 0)/4) (by linarith) (by linarith)
      (by linarith) (by ring) (by simp <;> ring) (by simp <;> ring)

lemma hullT1 : convexHull ℝ {pt 14 2, pt 6 2, pt 7 1} = HT1 := by
  apply Set.Subset.antisymm
  · apply hull_sub3 cHT1 <;> rw [memHT1] <;> norm_num
  · intro x hx
    rw [memHT1] at hx
    obtain ⟨h1, h2, h3⟩ := hx
    exact mem_tri ((x 0 + x 1 - 8)/8) ((7 * x 1 - x 0)/8) (2 - x 1) (by linarith) (by linarith)
      (by linarith) (by ring) (by simp <;> ring) (by simp <;> ring)

lemma hullQ : convexHull ℝ {pt 0 0, pt 7 1, pt 6 2, pt 2 2} = HQ := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ cHQ
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, memHQ, pt0, pt1]
    norm_num
  · intro x hx
    rw [memHQ] at hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    rcases le_total (3 * x 1) (x 0) with h | h
    · have := mem_tri (a := pt 0 0) (b := pt 7 1) (c := pt 6 2) (x := x)
        ((8 - x 0 - x 1)/8) ((x 0 - 3 * x 1)/4) ((7 * x 1 - x 0)/8) (by linarith) (by linarith)
        (by linarith) (by ring) (by simp <;> ring) (by simp <;> ring)
      exact convexHull_mono (by intro y hy; simp at hy ⊢; tauto) this
    · have := mem_tri (a := pt 0 0) (b := pt 6 2) (c := pt 2 2) (x := x)
        ((2 - x 1)/2) ((x 0 - x 1)/4) ((3 * x 1 - x 0)/4) (by linarith) (by linarith)
        (by linarith) (by ring) (by simp <;> ring) (by simp <;> ring)
      exact convexHull_mono (by intro y hy; simp at hy ⊢; tauto) this

noncomputable def fM : Plane →ₗ[ℝ] Plane :=
  Matrix.toEuclideanLin !![(1:ℝ)/4, 9/4; -1/4, 7/4]

lemma fM_pt (a b : ℝ) : fM (pt a b) = pt (a/4 + 9/4 * b) (-a/4 + 7/4 * b) := by
  apply ext2 <;> simp [fM, Matrix.toLpLin_apply, dotProduct,
    Fin.sum_univ_two] <;> ring

lemma fM_det : LinearMap.det fM = 1 := by
  rw [fM, Matrix.toEuclideanLin_eq_toLin, LinearMap.det_toLin, Matrix.det_fin_two_of]; norm_num

lemma vol_eq : volume (triangle (pt 0 0) (pt (-2) 2) (pt 14 2))
    = volume (triangle (pt 0 0) (pt 8 0) (pt 4 4)) := by
  have himg : fM '' triangle (pt 0 0) (pt (-2) 2) (pt 14 2) = triangle (pt 0 0) (pt 8 0) (pt 4 4) := by
    rw [triangle, LinearMap.image_convexHull, triangle]
    congr 1
    simp only [Set.image_insert_eq, Set.image_singleton, fM_pt]
    norm_num
    rw [Set.pair_comm]
  rw [← himg, MeasureTheory.Measure.addHaar_image_linearMap, fM_det]
  simp

lemma dist_pt_sq (a b c d : ℝ) : dist (pt a b) (pt c d) ^ 2 = (a - c)^2 + (b - d)^2 := by
  rw [EuclideanSpace.dist_sq_eq]; simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

lemma dist_center (x : Plane) (hx : x ∈ HB) : dist x (pt 4 0) ≤ 4 := by
  rw [memHB] at hx
  obtain ⟨h1, h2, h3⟩ := hx
  rw [EuclideanSpace.dist_eq]
  refine le_trans (Real.sqrt_le_sqrt (y := 16) ?_)
    (by rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)])
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0:ℝ) ≤ 8 - x 0 - x 1),
    mul_nonneg h1 (by linarith : (0:ℝ) ≤ 4 - x 1)]

lemma diamB (x y : Plane) (hx : x ∈ HB) (hy : y ∈ HB) : dist x y ≤ 8 := by
  have := dist_triangle_right x y (pt 4 0)
  linarith [dist_center x hx, dist_center y hy]

lemma lower (n : ℕ) (hn : n < 3) :
    ¬ Dissects (triangle (pt 0 0) (pt (-2) 2) (pt 14 2)) (triangle (pt 0 0) (pt 8 0) (pt 4 4)) n := by
  rintro ⟨p, move, -, hcov, -, himg, -⟩
  have memA : ∀ x ∈ HA, ∃ i, x ∈ p i := fun x hx => by
    rw [← hullA, ← hcov] at hx; exact Set.mem_iUnion.mp hx
  have inB : ∀ i, ∀ x ∈ p i, move i x ∈ HB := fun i x hx => by
    rw [← hullB, ← himg]; exact Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩
  have far : ∀ i, ∀ x ∈ p i, ∀ y ∈ p i, dist x y ≤ 8 := by
    intro i x hx y hy
    rw [← (move i).dist_eq x y]
    exact diamB _ _ (inB i x hx) (inB i y hy)
  obtain ⟨i1, h1⟩ := memA (pt (-2) 2) (by rw [memHA]; norm_num)
  obtain ⟨i2, h2⟩ := memA (pt 14 2) (by rw [memHA]; norm_num)
  obtain ⟨i3, h3⟩ := memA (pt 6 1) (by rw [memHA]; norm_num)
  have := i1.isLt; have := i2.isLt; have := i3.isLt
  rcases (by omega : i1.val = i2.val ∨ i1.val = i3.val ∨ i2.val = i3.val) with h | h | h
  · have e : i1 = i2 := Fin.ext h
    subst e
    have hd := far _ _ h1 _ h2
    have hs := dist_pt_sq (-2) 2 14 2
    nlinarith [dist_nonneg (x := pt (-2) 2) (y := pt 14 2)]
  · have e : i1 = i3 := Fin.ext h
    subst e
    have hd := far _ _ h1 _ h3
    have hs := dist_pt_sq (-2) 2 6 1
    nlinarith [dist_nonneg (x := pt (-2) 2) (y := pt 6 1)]
  · have e : i2 = i3 := Fin.ext h
    subst e
    have hd := far _ _ h2 _ h3
    have hs := dist_pt_sq 14 2 6 1
    nlinarith [dist_nonneg (x := pt 14 2) (y := pt 6 1)]

lemma noncong : ¬ ∃ f : Plane ≃ᵢ Plane,
    f '' triangle (pt 0 0) (pt (-2) 2) (pt 14 2) = triangle (pt 0 0) (pt 8 0) (pt 4 4) := by
  rintro ⟨f, hf⟩
  rw [hullA, hullB] at hf
  have h1 : f (pt (-2) 2) ∈ HB := hf ▸ ⟨_, by rw [memHA]; norm_num, rfl⟩
  have h2 : f (pt 14 2) ∈ HB := hf ▸ ⟨_, by rw [memHA]; norm_num, rfl⟩
  have hd := diamB _ _ h1 h2
  rw [f.dist_eq] at hd
  have hs := dist_pt_sq (-2) 2 14 2
  nlinarith [dist_nonneg (x := pt (-2) 2) (y := pt 14 2)]

lemma poly (V : Finset Plane) (h : (interior (convexHull ℝ (V : Set Plane))).Nonempty) :
    PolygonalPiece (convexHull ℝ (V : Set Plane)) :=
  ⟨(convex_convexHull ℝ _).interior.isConnected h, 1, fun _ => V, fun _ => h, (Set.iUnion_const _).symm⟩

lemma refl_image (S : Set Plane) : (IsometryEquiv.refl Plane) '' S = S := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro h; exact ⟨x, h, rfl⟩

lemma iUnion3 (a b c : Set Plane) : ⋃ i, ![a, b, c] i = a ∪ b ∪ c := by
  ext x; simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩; fin_cases i <;> simp_all
  · rintro ((h | h) | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

lemma iUnion3' (f g h : Plane ≃ᵢ Plane) (a b c : Set Plane) :
    ⋃ i, ![f, g, h] i '' ![a, b, c] i = f '' a ∪ g '' b ∪ h '' c := by
  ext x; simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩; fin_cases i <;> simp_all
  · rintro ((h | h) | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

lemma pw3 (s : Fin 3 → Set Plane) (h01 : Disjoint (interior (s 0)) (interior (s 1)))
    (h02 : Disjoint (interior (s 0)) (interior (s 2)))
    (h12 : Disjoint (interior (s 1)) (interior (s 2))) :
    Pairwise fun i j => Disjoint (interior (s i)) (interior (s j)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij | assumption | exact Disjoint.symm ‹_›

lemma ppQ : PolygonalPiece HQ := by
  rw [← hullQ]
  have := poly {pt 0 0, pt 7 1, pt 6 2, pt 2 2} ?_
  · simpa using this
  · simp only [Finset.coe_insert, Finset.coe_singleton, hullQ]
    refine interior_nonempty_of (pt 4 (3/2)) (1/100) (by norm_num) ?_
    intro x h0 h1
    simp only [pt0, pt1, abs_lt] at h0 h1
    rw [memHQ]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma ppT2 : PolygonalPiece HT2 := by
  rw [← hullT2]
  have := poly {pt 0 0, pt 2 2, pt (-2) 2} ?_
  · simpa using this
  · simp only [Finset.coe_insert, Finset.coe_singleton, hullT2]
    refine interior_nonempty_of (pt 0 (3/2)) (1/100) (by norm_num) ?_
    intro x h0 h1
    simp only [pt0, pt1, abs_lt] at h0 h1
    rw [memHT2]; refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma ppT1 : PolygonalPiece HT1 := by
  rw [← hullT1]
  have := poly {pt 14 2, pt 6 2, pt 7 1} ?_
  · simpa using this
  · simp only [Finset.coe_insert, Finset.coe_singleton, hullT1]
    refine interior_nonempty_of (pt 9 (7/4)) (1/100) (by norm_num) ?_
    intro x h0 h1
    simp only [pt0, pt1, abs_lt] at h0 h1
    rw [memHT1]; refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma dissect3 :
    Dissects (triangle (pt 0 0) (pt (-2) 2) (pt 14 2)) (triangle (pt 0 0) (pt 8 0) (pt 4 4)) 3 := by
  refine ⟨![HQ, HT2, HT1], ![IsometryEquiv.refl Plane, R (pt 2 2), R (pt 7 1)], ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [ppQ, ppT2, ppT1]
  · rw [iUnion3, hullA]
    ext x
    simp only [Set.mem_union, memHQ, memHT2, memHT1, memHA]
    constructor
    · rintro ((⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3⟩
      rcases le_total (x 0) (x 1) with h | h
      · exact Or.inl (Or.inr ⟨h, h1, h2⟩)
      rcases le_total (x 0 + x 1) 8 with h' | h'
      · exact Or.inl (Or.inl ⟨by linarith, h', h1, h⟩)
      · exact Or.inr ⟨h1, h', by linarith⟩
  · apply pw3
    · exact disj_of (-1) 1 0 (by norm_num) (fun x (hx : x ∈ HQ) => by rw [memHQ] at hx; linarith [hx.2.2.2])
        (fun x (hx : x ∈ HT2) => by rw [memHT2] at hx; linarith [hx.1])
    · exact disj_of 1 1 8 (by norm_num) (fun x (hx : x ∈ HQ) => by rw [memHQ] at hx; linarith [hx.2.1])
        (fun x (hx : x ∈ HT1) => by rw [memHT1] at hx; linarith [hx.2.1])
    · exact disj_of 1 0 2 (by norm_num) (fun x (hx : x ∈ HT2) => by rw [memHT2] at hx; linarith [hx.1, hx.2.1])
        (fun x (hx : x ∈ HT1) => by rw [memHT1] at hx; linarith [hx.1, hx.2.1])
  · rw [iUnion3', hullB]
    ext x
    simp only [Set.mem_union, mem_R_image, refl_image, memHQ, memHT2,
      memHT1, memHB, R0, R1, pt0, pt1]
    constructor
    · rintro ((⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3⟩
      rcases le_total 2 (x 1) with h | h
      · exact Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩)
      rcases le_total (x 0) (7 * x 1) with h' | h'
      · exact Or.inl (Or.inl ⟨h', h3, h, by linarith⟩)
      · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  · apply pw3
    · exact disj_of 0 1 2 (by norm_num)
        (fun x (hx : x ∈ IsometryEquiv.refl Plane '' HQ) => by
          rw [refl_image, memHQ] at hx
          linarith [hx.2.2.1])
        (fun x (hx : x ∈ R (pt 2 2) '' HT2) => by
          rw [mem_R_image, memHT2] at hx; simp only [R0, R1, pt0, pt1] at hx
          linarith [hx.2.1])
    · exact disj_of 1 (-7) 0 (by norm_num)
        (fun x (hx : x ∈ IsometryEquiv.refl Plane '' HQ) => by
          rw [refl_image, memHQ] at hx
          linarith [hx.1])
        (fun x (hx : x ∈ R (pt 7 1) '' HT1) => by
          rw [mem_R_image, memHT1] at hx; simp only [R0, R1, pt0, pt1] at hx
          linarith [hx.2.2])
    · exact disj_of 0 (-1) (-2) (by norm_num)
        (fun x (hx : x ∈ R (pt 2 2) '' HT2) => by
          rw [mem_R_image, memHT2] at hx; simp only [R0, R1, pt0, pt1] at hx
          linarith [hx.2.1])
        (fun x (hx : x ∈ R (pt 7 1) '' HT1) => by
          rw [mem_R_image, memHT1] at hx; simp only [R0, R1, pt0, pt1] at hx
          linarith [hx.2.1, hx.2.2])

end OMA.S_mo_350735

theorem OMA.solution : type_of% @OMA.S_mo_350735.main := by
  open OMA.S_mo_350735 in
  refine ⟨triangle (pt 0 0) (pt (-2) 2) (pt 14 2), triangle (pt 0 0) (pt 8 0) (pt 4 4),
    ⟨_, _, _, rfl, ?_⟩, ⟨_, _, _, rfl, ?_⟩, vol_eq, noncong, dissect3, lower⟩
  · rw [hullA]
    refine interior_nonempty_of (pt 4 (4/3)) (1/100) (by norm_num) ?_
    intro x h0 h1
    simp only [pt0, pt1, abs_lt] at h0 h1
    rw [memHA]; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rw [hullB]
    refine interior_nonempty_of (pt 4 (4/3)) (1/100) (by norm_num) ?_
    intro x h0 h1
    simp only [pt0, pt1, abs_lt] at h0 h1
    rw [memHB]; refine ⟨?_, ?_, ?_⟩ <;> linarith
