import OMAStatements.S_mo_86876

namespace OMA.S_mo_86876.Aux
open MeasureTheory Pointwise

noncomputable def D (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

lemma tri_mem (A B C p : Plane) (l1 l2 l3 : ℝ) (h1 : 0 ≤ l1) (h2 : 0 ≤ l2) (h3 : 0 ≤ l3)
    (hs : l1 + l2 + l3 = 1) (hp : p = l1 • A + l2 • B + l3 • C) :
    p ∈ convexHull ℝ ({A, B, C} : Set Plane) := by
  have := (convex_convexHull ℝ ({A, B, C} : Set Plane)).sum_mem (t := Finset.univ)
    (w := ![l1, l2, l3]) (z := ![A, B, C]) (by intro i _; fin_cases i <;> simp [h1, h2, h3])
    (by simp [Fin.sum_univ_three, hs])
    (by intro i _; fin_cases i <;> apply subset_convexHull <;> simp)
  simpa [Fin.sum_univ_three, hp] using this

lemma key (a b c p : Plane) (hM : D a b c ≠ 0)
    (h1 : |D p b c| ≤ |D a b c|) (h2 : |D a p c| ≤ |D a b c|) (h3 : |D a b p| ≤ |D a b c|) :
    p ∈ convexHull ℝ ({b + c - a, c + a - b, a + b - c} : Set Plane) := by
  have hpos : 0 < |D a b c| := abs_pos.mpr hM
  have r : ∀ x : ℝ, |x| ≤ |D a b c| → x / D a b c ≤ 1 := by
    intro x hx
    calc x / D a b c ≤ |x / D a b c| := le_abs_self _
      _ = |x| / |D a b c| := abs_div _ _
      _ ≤ 1 := (div_le_one hpos).mpr hx
  have hsum : D p b c + D a p c + D a b p = D a b c := by unfold D; ring
  apply tri_mem _ _ _ p ((1 - D p b c / D a b c) / 2) ((1 - D a p c / D a b c) / 2)
    ((1 - D a b p / D a b c) / 2)
  · linarith [r _ h1]
  · linarith [r _ h2]
  · linarith [r _ h3]
  · field_simp; linarith
  · ext i
    fin_cases i <;> simp <;> field_simp <;> unfold D <;> ring

lemma area_hom (s : Plane) (S : Set Plane) :
    area (s +ᵥ ((-2:ℝ) • S)) = 4 * area S := by
  unfold area
  rw [measure_vadd, Measure.addHaar_smul, finrank_euclideanSpace_fin]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  norm_num

lemma collinear_case (x y z : Plane) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : D x y z = 0) :
    x ∈ segment ℝ y z ∨ y ∈ segment ℝ x z ∨ z ∈ segment ℝ x y := by
  have ht : ∃ t : ℝ, z = x + t • (y - x) := by
    unfold D at h
    by_cases h0 : y 0 - x 0 = 0
    · have h1 : y 1 - x 1 ≠ 0 := by
        intro h1; apply hxy; ext i; fin_cases i <;> simp <;> linarith
      refine ⟨(z 1 - x 1) / (y 1 - x 1), ?_⟩
      ext i; fin_cases i <;> simp
      · have : z 0 - x 0 = 0 := by
          have := h; rw [h0] at this
          rcases mul_eq_zero.mp (by linarith : (y 1 - x 1) * (z 0 - x 0) = 0) with h2 | h2
          · exact absurd h2 h1
          · exact h2
        rw [h0]; linarith
      · field_simp; ring
    · refine ⟨(z 0 - x 0) / (y 0 - x 0), ?_⟩
      ext i; fin_cases i <;> simp
      · field_simp; ring
      · field_simp; linarith
  obtain ⟨t, rfl⟩ := ht
  have t0 : t ≠ 0 := by rintro rfl; simp at hxz
  have t1 : t ≠ 1 := by rintro rfl; apply hyz; simp
  rcases lt_or_gt_of_ne t0 with tn | tp
  · left
    refine ⟨-t / (1 - t), 1 / (1 - t), by apply div_nonneg <;> linarith,
      by apply div_nonneg <;> linarith, by field_simp; ring, ?_⟩
    have : (1 - t) ≠ 0 := by linarith
    ext i; simp; field_simp; ring
  · rcases lt_or_gt_of_ne t1 with tl | tg
    · right; right
      exact ⟨1 - t, t, by linarith, by linarith, by ring, by ext i; simp; ring⟩
    · right; left
      refine ⟨1 - 1 / t, 1 / t, ?_, by positivity, by ring, ?_⟩
      · rw [sub_nonneg, div_le_one (by linarith)]; linarith
      · ext i; simp; field_simp; ring

end OMA.S_mo_86876.Aux

theorem OMA.solution : type_of% @OMA.S_mo_86876.main := by
  open OMA.S_mo_86876 OMA.S_mo_86876.Aux Pointwise in
  intro n hn v ⟨hinj, hcp⟩
  obtain ⟨⟨i, j, k⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n × Fin n × Fin n))
    (fun t => |D (v t.1) (v t.2.1) (v t.2.2)|)
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  set a := v i
  set b := v j
  set c := v k
  have hM : D a b c ≠ 0 := by
    intro h0
    have i0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have i1 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have i2 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    have hz := hmax (⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩) (Finset.mem_univ _)
    simp only [h0, abs_zero] at hz
    have hz' := abs_nonpos_iff.mp hz
    have mem : ∀ p q : Fin n, p ≠ q → v p ∈ v '' {j | j ≠ q} := fun p q h => ⟨p, h, rfl⟩
    rcases collinear_case _ _ _ (hinj.ne i0) (hinj.ne i1) (hinj.ne i2) hz' with h | h | h
    · exact hcp _ (segment_subset_convexHull (mem _ _ i0.symm) (mem _ _ i1.symm) h)
    · exact hcp _ (segment_subset_convexHull (mem _ _ i0) (mem _ _ i2.symm) h)
    · exact hcp _ (segment_subset_convexHull (mem _ _ i1) (mem _ _ i2) h)
  let w : Fin (n - 1) → Plane := fun t => if t.val = 0 then a else if t.val = 1 then b else c
  let u : Fin (n - 1) → Plane := fun t => (a + b + c) + (-2:ℝ) • w t
  have hu : Set.range u = (a + b + c) +ᵥ ((-2:ℝ) • Set.range w) := by
    rw [← Set.image_smul, ← Set.image_vadd, ← Set.range_comp, ← Set.range_comp]; rfl
  have hhull : convexHull ℝ (Set.range u) = (a + b + c) +ᵥ ((-2:ℝ) • convexHull ℝ (Set.range w)) := by
    rw [hu, convexHull_vadd, convexHull_smul]
  refine ⟨u, w, ?_, ?_, ?_⟩
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨m, rfl⟩
    have h1 := hmax (m, j, k) (Finset.mem_univ _)
    have h2 := hmax (i, m, k) (Finset.mem_univ _)
    have h3 := hmax (i, j, m) (Finset.mem_univ _)
    refine convexHull_mono ?_ (key a b c (v m) hM h1 h2 h3)
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨⟨0, by omega⟩, by ext l; simp [u, w]; ring⟩
    · exact ⟨⟨1, by omega⟩, by ext l; simp [u, w]; ring⟩
    · exact ⟨⟨2, by omega⟩, by ext l; simp [u, w]; ring⟩
  · rintro _ ⟨t, rfl⟩
    apply subset_convexHull
    simp only [w]
    split_ifs
    · exact ⟨i, rfl⟩
    · exact ⟨j, rfl⟩
    · exact ⟨k, rfl⟩
  · rw [hhull, area_hom]
