import OMAStatements.S_mo_81109

namespace OMA.X_mo_81109
open OMA.S_mo_81109

theorem cone_convex {n : ℕ} (A : Fin n → Point) (S : Finset (Fin n)) : Convex ℝ (cone A S) := by
  rintro u ⟨c, hc, rfl⟩ v ⟨d, hd, rfl⟩ a b ha hb hab
  refine ⟨fun i => a * c i + b * d i, fun i => by have := hc i; have := hd i; positivity, ?_⟩
  simp only [Finset.smul_sum, smul_smul, add_smul, Finset.sum_add_distrib]

theorem ray_mem_cone {n : ℕ} (A : Fin n → Point) (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) :
    ray (A i) ∈ cone A S := by
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp only; split_ifs <;> norm_num, ?_⟩
  simp [ite_smul, Finset.sum_ite_eq', hi]

theorem coh_to {n : ℕ} (A : Fin n → Point) (T : Finset (Finset (Fin n)))
    (hcov : ∀ i, ∃ S ∈ T, i ∈ S) (hc : Coherent A T) : HasConvexSupport A T := by
  obtain ⟨h, hl⟩ := hc
  choose! L hL1 hL2 using hl
  rcases T.eq_empty_or_nonempty with hT | hT
  · exact ⟨fun _ => 0, convexOn_const 0 (cone_convex A _), by simp [hT]⟩
  have key : ∀ U ∈ T, ∀ S ∈ T, ∀ v ∈ cone A S, L U v ≤ L S v := by
    rintro U hU S hS v ⟨c, hc, rfl⟩
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hc i)
    rw [hL1 S hS i hi]
    by_cases hiU : i ∈ U
    · rw [hL1 U hU i hiU]
    · exact (hL2 U hU i hiU).le
  refine ⟨fun v => T.sup' hT (fun S => L S v), ⟨cone_convex A _, ?_⟩, fun S hS => ⟨L S, ?_, ?_⟩⟩
  · intro x _ y _ a b ha hb hab
    obtain ⟨S, hS, hSeq⟩ := Finset.exists_mem_eq_sup' hT (fun S => L S (a • x + b • y))
    simp only at hSeq ⊢
    rw [hSeq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun S => L S x) hS) ha)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun S => L S y) hS) hb)
  · intro v hv
    exact le_antisymm (Finset.sup'_le _ _ fun U hU => key U hU S hS v hv)
      (Finset.le_sup' (fun S => L S v) hS)
  · intro i hi
    obtain ⟨U, hU, hiU⟩ := hcov i
    calc L S (ray (A i)) < h i := hL2 S hS i hi
      _ = L U (ray (A i)) := (hL1 U hU i hiU).symm
      _ ≤ _ := Finset.le_sup' (fun S => L S (ray (A i))) hU

theorem coh_from {n : ℕ} (A : Fin n → Point) (T : Finset (Finset (Fin n)))
    (hc : HasConvexSupport A T) : Coherent A T := by
  obtain ⟨h, -, hl⟩ := hc
  refine ⟨fun i => h (ray (A i)), fun S hS => ?_⟩
  obtain ⟨l, h1, h2⟩ := hl S hS
  exact ⟨l, fun i hi => (h1 _ (ray_mem_cone A S i hi)).symm, h2⟩

theorem partA : ∀ (n : ℕ) (A : Fin n → Point) (T : Finset (Finset (Fin n))),
      Triangulates A T → (Coherent A T ↔ HasConvexSupport A T) :=
  fun _ A T hT => ⟨coh_to A T hT.2.1, coh_from A T⟩

theorem lin_comb (l : HomogeneousPoint →ₗ[ℝ] ℝ) (a b c : ℝ) (P Q R X : Point)
    (h : ray X = a • ray P + b • ray Q + c • ray R) :
    l (ray X) = a * l (ray P) + b * l (ray Q) + c * l (ray R) := by
  rw [h]; simp

theorem notCoh : ¬ Coherent points triangles := by
  rintro ⟨h, hl⟩
  obtain ⟨l1, e1, s1⟩ := hl {0, 1, 4} (by decide)
  obtain ⟨l2, e2, s2⟩ := hl {0, 2, 3} (by decide)
  obtain ⟨l3, e3, s3⟩ := hl {1, 2, 5} (by decide)
  have i1 := s1 3 (by decide)
  have i2 := s2 5 (by decide)
  have i3 := s3 4 (by decide)
  rw [lin_comb l1 (1/4) 1 (-1/4) (points 0) (points 4) (points 1) (points 3)
    (by ext j; fin_cases j <;> simp [ray, points] <;> norm_num)] at i1
  rw [lin_comb l2 (-1/4) (1/4) 1 (points 0) (points 2) (points 3) (points 5)
    (by ext j; fin_cases j <;> simp [ray, points] <;> norm_num)] at i2
  rw [lin_comb l3 (1/4) (-1/4) 1 (points 1) (points 2) (points 5) (points 4)
    (by ext j; fin_cases j <;> simp [ray, points] <;> norm_num)] at i3
  rw [e1 0 (by decide), e1 4 (by decide), e1 1 (by decide)] at i1
  rw [e2 0 (by decide), e2 2 (by decide), e2 3 (by decide)] at i2
  rw [e3 1 (by decide), e3 2 (by decide), e3 5 (by decide)] at i3
  linarith

theorem ai3 {n : ℕ} (A : Fin n → Point) (S : Finset (Fin n)) (hS : S.card = 3)
    (hc : ¬ Collinear ℝ (A '' (S : Set (Fin n)))) : AffineIndependent ℝ (fun i : S => A i) := by
  have e : Fin 3 ≃ S := (Fintype.equivFinOfCardEq (by simp [hS])).symm
  rw [← affineIndependent_equiv e, affineIndependent_iff_not_collinear, EquivLike.range_comp]
  rw [show Set.range (fun i : S => A i) = A '' (S : Set (Fin n)) by ext x; simp]
  exact hc

theorem notcol (P Q R : Point) (h : (Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1) ≠ 0) :
    ¬ Collinear ℝ ({P, Q, R} : Set Point) := by
  rw [collinear_iff_of_mem (Set.mem_insert P _)]
  rintro ⟨v, hv⟩
  obtain ⟨r, hr⟩ := hv Q (by simp)
  obtain ⟨s, hs⟩ := hv R (by simp)
  apply h
  have h1 : Q.1 = r * v.1 + P.1 := by rw [hr]; simp
  have h2 : Q.2 = r * v.2 + P.2 := by rw [hr]; simp
  have h3 : R.1 = s * v.1 + P.1 := by rw [hs]; simp
  have h4 : R.2 = s * v.2 + P.2 := by rw [hs]; simp
  rw [h1, h2, h3, h4]; ring

theorem exposed (s : Finset Point) (a b c : ℝ) (hs : ∀ y ∈ s, 0 ≤ a * y.1 + b * y.2 + c) (x : Point)
    (hx : x ∈ convexHull ℝ (s : Set Point)) (h0 : a * x.1 + b * x.2 + c = 0) :
    x ∈ convexHull ℝ ((s.filter fun y => a * y.1 + b * y.2 + c = 0 : Finset Point) : Set Point) := by
  rw [Finset.mem_convexHull'] at hx ⊢
  obtain ⟨w, hw0, hw1, rfl⟩ := hx
  have hsum : ∑ y ∈ s, w y * (a * y.1 + b * y.2 + c) = 0 := by
    rw [← h0]
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
    conv_rhs => rw [← mul_one c, ← hw1, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hz : ∀ y ∈ s, ¬ (a * y.1 + b * y.2 + c = 0) → w y = 0 := fun y hy hne =>
    (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      (fun y hy => mul_nonneg (hw0 y hy) (hs y hy))).1 hsum y hy)).resolve_right hne
  have e1 : ∑ y ∈ s.filter (fun y => ¬ (a * y.1 + b * y.2 + c = 0)), w y = 0 :=
    Finset.sum_eq_zero fun y hy => hz y (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hy).2
  have e2 : ∑ y ∈ s.filter (fun y => ¬ (a * y.1 + b * y.2 + c = 0)), w y • y = 0 :=
    Finset.sum_eq_zero fun y hy => by
      rw [hz y (Finset.mem_filter.1 hy).1 (Finset.mem_filter.1 hy).2, zero_smul]
  refine ⟨w, fun y hy => hw0 y (Finset.mem_filter.1 hy).1, ?_, ?_⟩
  · rw [← hw1, ← Finset.sum_filter_add_sum_filter_not s (fun y => a * y.1 + b * y.2 + c = 0) w, e1,
      add_zero]
  · rw [← Finset.sum_filter_add_sum_filter_not s (fun y => a * y.1 + b * y.2 + c = 0)
      (fun y => w y • y), e2, add_zero]

theorem sep {n : ℕ} (A : Fin n → Point) (S U : Finset (Fin n)) (a b c : ℝ)
    (h1 : ∀ i ∈ S, 0 ≤ a * (A i).1 + b * (A i).2 + c)
    (h2 : ∀ i ∈ U, a * (A i).1 + b * (A i).2 + c ≤ 0)
    (h3 : ∀ i ∈ S, a * (A i).1 + b * (A i).2 + c = 0 → i ∈ U) :
    face A S ∩ face A U = face A (S ∩ U) := by
  apply le_antisymm
  · rintro p ⟨hpS, hpU⟩
    have hlin : IsLinearMap ℝ (fun p : Point => a * p.1 + b * p.2) :=
      ⟨fun x y => by simp; ring, fun k x => by simp; ring⟩
    have hge : 0 ≤ a * p.1 + b * p.2 + c := by
      have hsub : face A S ⊆ {w | -c ≤ a * w.1 + b * w.2} :=
        convexHull_min (by rintro _ ⟨i, hi, rfl⟩; simp only [Set.mem_setOf_eq]; linarith [h1 i hi])
          (convex_halfSpace_ge hlin _)
      have := hsub hpS
      simp only [Set.mem_setOf_eq] at this
      linarith
    have hle : a * p.1 + b * p.2 + c ≤ 0 := by
      have hsub : face A U ⊆ {w | a * w.1 + b * w.2 ≤ -c} :=
        convexHull_min (by rintro _ ⟨i, hi, rfl⟩; simp only [Set.mem_setOf_eq]; linarith [h2 i hi])
          (convex_halfSpace_le hlin _)
      have := hsub hpU
      simp only [Set.mem_setOf_eq] at this
      linarith
    unfold face at hpS ⊢
    rw [← Finset.coe_image] at hpS ⊢
    have hx := exposed (S.image A) a b c (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      exact h1 i hi) p hpS (by linarith)
    refine convexHull_mono ?_ hx
    intro y hy
    simp only [Finset.coe_filter, Finset.mem_image, Set.mem_setOf_eq] at hy
    obtain ⟨⟨i, hi, rfl⟩, hz⟩ := hy
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_inter.2 ⟨hi, h3 i hi hz⟩, rfl⟩)
  · exact Set.subset_inter
      (convexHull_mono (Set.image_mono (Finset.coe_subset.2 Finset.inter_subset_left)))
      (convexHull_mono (Set.image_mono (Finset.coe_subset.2 Finset.inter_subset_right)))

@[simp] theorem pt0 : points 0 = (4, 0) := rfl
@[simp] theorem pt1 : points 1 = (0, 4) := rfl
@[simp] theorem pt2 : points 2 = (0, 0) := rfl
@[simp] theorem pt3 : points 3 = (2, 1) := rfl
@[simp] theorem pt4 : points 4 = (1, 2) := rfl
@[simp] theorem pt5 : points 5 = (1, 1) := rfl

theorem leaf (i j k : Fin 6) (p : Point) (a b c x1 y1 x2 y2 x3 y3 : ℝ)
    (e1 : points i = (x1, y1)) (e2 : points j = (x2, y2)) (e3 : points k = (x3, y3))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1)
    (h1 : p.1 = a * x1 + b * x2 + c * x3) (h2 : p.2 = a * y1 + b * y2 + c * y3) :
    p ∈ face points {i, j, k} := by
  have hP : p = a • points i + b • points j + c • points k := by
    rw [e1, e2, e3]
    exact Prod.ext (by simp [h1]) (by simp [h2])
  have hm := (convex_convexHull ℝ (points '' ↑({i, j, k} : Finset (Fin 6)))).sum_mem
    (t := Finset.univ) (w := ![a, b, c]) (z := ![points i, points j, points k])
    (by intro x _; fin_cases x <;> simp [ha, hb, hc]) (by simp [Fin.sum_univ_three, hs])
    (by intro x _; fin_cases x <;> exact subset_convexHull ℝ _ (Set.mem_image_of_mem _ (by simp)))
  unfold face
  convert hm using 1
  simp [Fin.sum_univ_three, hP]

theorem inj : Function.Injective points := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [points] at h ⊢ <;> norm_num at h

theorem cov : ∀ i, ∃ S ∈ triangles, i ∈ S := by
  intro i
  fin_cases i
  · exact ⟨{0, 1, 4}, by decide, by decide⟩
  · exact ⟨{0, 1, 4}, by decide, by decide⟩
  · exact ⟨{0, 2, 3}, by decide, by decide⟩
  · exact ⟨{0, 2, 3}, by decide, by decide⟩
  · exact ⟨{0, 1, 4}, by decide, by decide⟩
  · exact ⟨{1, 2, 5}, by decide, by decide⟩

theorem tri : ∀ S ∈ triangles, S.card = 3 ∧ AffineIndependent ℝ (fun i : S => points i) := by
  intro S hS
  simp only [triangles, Finset.mem_insert, Finset.mem_singleton] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, ai3 _ _ (by decide) (by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
      exact notcol _ _ _ (by norm_num))⟩

theorem union : (⋃ S ∈ triangles, face points S) = convexHull ℝ (Set.range points) := by
  apply le_antisymm
  · exact Set.iUnion₂_subset fun S _ => convexHull_mono (Set.image_subset_range _ _)
  · intro p hp
    have hb : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 4 := by
      have hsub : convexHull ℝ (Set.range points) ⊆ {q : Point | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 4} := by
        refine convexHull_min ?_ ?_
        · rintro _ ⟨i, rfl⟩
          fin_cases i <;> simp <;> norm_num
        · intro x hx y hy a b ha hb hab
          simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
            smul_eq_mul] at hx hy ⊢
          refine ⟨by nlinarith [mul_nonneg ha hx.1, mul_nonneg hb hy.1],
            by nlinarith [mul_nonneg ha hx.2.1, mul_nonneg hb hy.2.1], ?_⟩
          nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2 hb]
      exact hsub hp
    obtain ⟨h1, h2, h3⟩ := hb
    simp only [Set.mem_iUnion]
    rcases le_or_gt ((0:ℝ) * p.1 + (1:ℝ) * p.2) (1:ℝ) with c4 | c4
    · rcases le_or_gt ((1:ℝ) * p.1 + (-2:ℝ) * p.2) (0:ℝ) with c6 | c6
      · rcases le_or_gt ((1:ℝ) * p.1 + (-1:ℝ) * p.2) (0:ℝ) with c8 | c8
        · exact ⟨{1, 2, 5}, by decide, leaf 1 2 5 p (((-1:ℝ)/4) * p.1 + ((1:ℝ)/4) * p.2 + (0:ℝ)) (((-3:ℝ)/4) * p.1 + ((-1:ℝ)/4) * p.2 + (1:ℝ)) ((1:ℝ) * p.1 + (0:ℝ) * p.2 + (0:ℝ)) (0) (4) (0) (0) (1) (1) rfl rfl rfl (by linarith) (by linarith) (by linarith) (by ring) (by ring) (by ring)⟩
        · exact ⟨{2, 3, 5}, by decide, leaf 2 3 5 p ((0:ℝ) * p.1 + (-1:ℝ) * p.2 + (1:ℝ)) ((1:ℝ) * p.1 + (-1:ℝ) * p.2 + (0:ℝ)) ((-1:ℝ) * p.1 + (2:ℝ) * p.2 + (0:ℝ)) (0) (0) (2) (1) (1) (1) rfl rfl rfl (by linarith) (by linarith) (by linarith) (by ring) (by ring) (by ring)⟩
      · rcases le_or_gt ((1:ℝ) * p.1 + (2:ℝ) * p.2) (4:ℝ) with c8 | c8
        · exact ⟨{0, 2, 3}, by decide, leaf 0 2 3 p (((1:ℝ)/4) * p.1 + ((-1:ℝ)/2) * p.2 + (0:ℝ)) (((-1:ℝ)/4) * p.1 + ((-1:ℝ)/2) * p.2 + (1:ℝ)) ((0:ℝ) * p.1 + (1:ℝ) * p.2 + (0:ℝ)) (4) (0) (0) (0) (2) (1) rfl rfl rfl (by linarith) (by linarith) (by linarith) (by ring) (by ring) (by ring)⟩
        · rcases le_or_gt ((2:ℝ) * p.1 + (3:ℝ) * p.2) (8:ℝ) with c10 | c10
          · exact ⟨{0, 3, 4}, by decide, leaf 0 3 4 p ((1:ℝ) * p.1 + (1:ℝ) * p.2 + (-3:ℝ)) ((-2:ℝ) * p.1 + (-3:ℝ) * p.2 + (8:ℝ)) ((1:ℝ) * p.1 + (2:ℝ) * p.2 + (-4:ℝ)) (4) (0) (2) (1) (1) (2) rfl rfl rfl (by linarith) (by linarith) (by linarith) (by ring) (by ring) (by ring)⟩
          · exact ⟨{0, 1, 4}, by decide, leaf 0 1 4 p (((1:ℝ)/2) * p.1 + ((1:ℝ)/4) * p.2 + (-1:ℝ)) (((1:ℝ)/2) * p.1 + ((3:ℝ)/4) * p.2 + (-2:ℝ)) ((-1:ℝ) * p.1 + (-1:ℝ) * p.2 + (4:ℝ)) (4) (0) (0) (4) (1) (2) rfl rfl rfl (by linarith) (by linarith) (by linarith) (by ring) (by ring) (by ring)⟩
    · rcases le_or_gt ((1:ℝ) * p.1 + (0:ℝ) * p.2) (1:ℝ) with c6 | c6
      · rcases le_or_gt ((2:ℝ) * p.1 + (1:ℝ) * p.2) (4:ℝ) with c8 | c8
        · rcases le_or_gt ((3:ℝ) * p.1 + (1:ℝ) * p.2) (4:ℝ) with c10 | c10
          · exact ⟨{1, 2, 5}, by decide, leaf 1 2 5 p (((-1:ℝ)/4) * p.1 + ((1:ℝ)/4) * p.2 + (0:ℝ)) (((-3:ℝ)/4) * p.1 + ((-1:ℝ)/4) * p.2 + (1:ℝ)) ((1:ℝ) * p.1 + (0:ℝ) * p.2 + (0:ℝ)) (0) (4) (0) (0) (1) (1) rfl rfl rfl (by linarith) (by linarith) (by linarith) (by ring) (by ring) (by ring)⟩
          · exact ⟨{1, 4, 5}, by decide, leaf 1 4 5 p ((-1:ℝ) * p.1 + (0:ℝ) * p.2 + (1:ℝ)) ((3:ℝ) * p.1 + (1:ℝ) * p.2 + (-4:ℝ)) ((-2:ℝ) * p.1 + (-1:ℝ) * p.2 + (4:ℝ)) (0) (4) (1) (2) (1) (1) rfl rfl rfl (by linarith) (by linarith) (by linarith) (by ring) (by ring) (by ring)⟩
        · exact ⟨{0, 1, 4}, by decide, leaf 0 1 4 p (((1:ℝ)/2) * p.1 + ((1:ℝ)/4) * p.2 + (-1:ℝ)) (((1:ℝ)/2) * p.1 + ((3:ℝ)/4) * p.2 + (-2:ℝ)) ((-1:ℝ) * p.1 + (-1:ℝ) * p.2 + (4:ℝ)) (4) (0) (0) (4) (1) (2) rfl rfl rfl (by linarith) (by linarith) (by linarith) (by ring) (by ring) (by ring)⟩
      · rcases le_or_gt ((1:ℝ) * p.1 + (1:ℝ) * p.2) (3:ℝ) with c8 | c8
        · exact ⟨{3, 4, 5}, by decide, leaf 3 4 5 p ((1:ℝ) * p.1 + (0:ℝ) * p.2 + (-1:ℝ)) ((0:ℝ) * p.1 + (1:ℝ) * p.2 + (-1:ℝ)) ((-1:ℝ) * p.1 + (-1:ℝ) * p.2 + (3:ℝ)) (2) (1) (1) (2) (1) (1) rfl rfl rfl (by linarith) (by linarith) (by linarith) (by ring) (by ring) (by ring)⟩
        · rcases le_or_gt ((2:ℝ) * p.1 + (3:ℝ) * p.2) (8:ℝ) with c10 | c10
          · exact ⟨{0, 3, 4}, by decide, leaf 0 3 4 p ((1:ℝ) * p.1 + (1:ℝ) * p.2 + (-3:ℝ)) ((-2:ℝ) * p.1 + (-3:ℝ) * p.2 + (8:ℝ)) ((1:ℝ) * p.1 + (2:ℝ) * p.2 + (-4:ℝ)) (4) (0) (2) (1) (1) (2) rfl rfl rfl (by linarith) (by linarith) (by linarith) (by ring) (by ring) (by ring)⟩
          · exact ⟨{0, 1, 4}, by decide, leaf 0 1 4 p (((1:ℝ)/2) * p.1 + ((1:ℝ)/4) * p.2 + (-1:ℝ)) (((1:ℝ)/2) * p.1 + ((3:ℝ)/4) * p.2 + (-2:ℝ)) ((-1:ℝ) * p.1 + (-1:ℝ) * p.2 + (4:ℝ)) (4) (0) (0) (4) (1) (2) rfl rfl rfl (by linarith) (by linarith) (by linarith) (by ring) (by ring) (by ring)⟩

theorem partB : Triangulates points triangles := by
  refine ⟨inj, cov, tri, union, ?_⟩
  intro S hS U hU
  simp only [triangles, Finset.mem_insert, Finset.mem_singleton] at hS hU
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · exact sep points _ _ (3) (5) (-12) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (2) (3) (-8) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (5) (2) (-8) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (2) (1) (-4) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (4) (6) (-15) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (3) (4) (-11) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (-3) (-5) (12) (by norm_num) (by norm_num) (by norm_num)
  · simp
  · exact sep points _ _ (-5) (-10) (20) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (2) (-3) (0) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (2) (-20) (17) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (1) (-2) (0) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (1) (-20) (18) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (-2) (-3) (8) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (5) (10) (-20) (by norm_num) (by norm_num) (by norm_num)
  · simp
  · exact sep points _ _ (6) (2) (-9) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (3) (1) (-5) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (2) (3) (-7) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (1) (1) (-3) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (-5) (-2) (8) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (-2) (3) (0) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (-6) (-2) (9) (by norm_num) (by norm_num) (by norm_num)
  · simp
  · exact sep points _ _ (-15) (-5) (20) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (-20) (20) (0) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (-19) (-1) (20) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (-2) (-1) (4) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (-2) (20) (-17) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (-3) (-1) (5) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (15) (5) (-20) (by norm_num) (by norm_num) (by norm_num)
  · simp
  · exact sep points _ _ (-19) (20) (-1) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (-20) (0) (20) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (-4) (-6) (15) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (-1) (2) (0) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (-2) (-3) (7) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (20) (-20) (0) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (19) (-20) (1) (by norm_num) (by norm_num) (by norm_num)
  · simp
  · exact sep points _ _ (0) (-20) (20) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (-3) (-4) (11) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (-1) (20) (-18) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (-1) (-1) (3) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (19) (1) (-20) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (20) (0) (-20) (by norm_num) (by norm_num) (by norm_num)
  · exact sep points _ _ (0) (20) (-20) (by norm_num) (by norm_num) (by norm_num)
  · simp

end OMA.X_mo_81109

theorem OMA.solution : type_of% @OMA.S_mo_81109.main :=
  ⟨OMA.X_mo_81109.partA, OMA.X_mo_81109.partB, OMA.X_mo_81109.notCoh⟩
