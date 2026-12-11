import LevelFace

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

private theorem face_subset_other {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (k : Fin 3) (h : ℝ)
    (h0 : 0 < h) (h1 : h < 1) {T : Fin n → Set Plane} {s : Fin n → ℝ}
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i)) (cov : (⋃ i, T i) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) (u v : Fin n)
    (hc : LevelContact (b.coord k) h (T u))
    (side : (∀ x ∈ T u, b.coord k x ≤ h) ∨ (∀ x ∈ T u, h ≤ b.coord k x))
    (finit : ∀ j, j ≠ u → j ≠ v → ((T j \ interior (T j)) ∩ {z | b.coord k z=h}).Finite) :
    T u ∩ {z | b.coord k z=h} ⊆ T v := by
  classical
  let S := convexHull ℝ (range b)
  let H := {z : Plane | b.coord k z=h}
  let B := (S \ interior S) ∩ H ∪ ⋃ j : {j : Fin n // j ≠ u ∧ j ≠ v}, (T j.val \ interior (T j.val)) ∩ H
  have hfin : B.Finite := by
    dsimp only [B]
    apply Finite.union _ (finite_iUnion fun j : {d : Fin n // d ≠ u ∧ d ≠ v} => finit j.val j.property.1 j.property.2)
    apply triangle_level_finite b (b.coord k) h
    intro i j _ hpair
    have hk := hpair.1
    rw [b.coord_apply] at hk
    split_ifs at hk <;> linarith
  have cv : Convex ℝ (T u) := by obtain ⟨_,_,_,_,_,_,_,hh⟩ := shape u; rw [hh]; exact convex_convexHull ..
  have reg : T u ⊆ closure (interior (T u)) := by
    rw [cv.closure_interior_eq_closure_of_nonempty_interior (equilateral_interior_nonempty (shape u))]
    exact subset_closure
  have ni (z : Plane) (hz : z ∈ H) : z ∉ interior (T u) := by
    intro hzu
    change b.coord k z = h at hz
    rcases side with low|up
    · have sub : T u ⊆ (b.coord k) ⁻¹' Iic h := low
      have hi := (isOpenMap_barycentric_coord b k).interior_preimage_subset_preimage_interior (interior_mono sub hzu)
      rw [interior_Iic] at hi
      exact (ne_of_lt hi) hz
    · have sub : T u ⊆ (b.coord k) ⁻¹' Ici h := up
      have hi := (isOpenMap_barycentric_coord b k).interior_preimage_subset_preimage_interior (interior_mono sub hzu)
      rw [interior_Ici] at hi
      exact (ne_of_gt hi) hz
  rintro p ⟨hpu,hpH⟩
  obtain ⟨q,hqu,hqH,hpq⟩ : ∃ q ∈ T u, b.coord k q=h ∧ p ≠ q := by
    obtain ⟨a,ha,c,hc,fa,fc,ac⟩ := hc
    by_cases pa : p=a
    · exact ⟨c,hc,fc,pa ▸ ac⟩
    · exact ⟨a,ha,fa,pa⟩
  let F : ℝ → Plane := lineMap p q
  have fi : Function.Injective F := lineMap_injective ℝ hpq
  have fin : (F ⁻¹' B).Finite := hfin.preimage fi.injOn
  have op := (fin.countable.dense_compl ℝ).open_subset_closure_inter (isOpen_Ioo (a:=(0:ℝ)) (b:=1))
  have cont : Continuous F := by dsimp [F]; fun_prop
  have cl := (equilateral_closed (shape v)).preimage cont
  have hh : Ioo (0:ℝ) 1 ∩ (F ⁻¹' B)ᶜ ⊆ F ⁻¹' T v := by
    rintro y ⟨hy,nb⟩
    have zu : F y ∈ T u := cv.segment_subset hpu hqu (lineMap_mem_segment ℝ _ _ ⟨hy.1.le,hy.2.le⟩)
    have zH : F y ∈ H := by
      change b.coord k (lineMap p q y) = h
      change b.coord k p = h at hpH
      rw [apply_lineMap,lineMap_apply_ring,hpH,hqH]; ring
    have zS : F y ∈ S := (show F y ∈ convexHull ℝ (range b) from cov ▸ mem_iUnion.mpr ⟨u,zu⟩)
    have zint : F y ∈ interior S := by by_contra hn; exact nb (Or.inl ⟨⟨zS,hn⟩,zH⟩)
    obtain ⟨j,ju,zj⟩ := other_tile_at_interior_edge (fun i => equilateral_closed (shape i)) cov u zint (ni _ zH)
    by_cases jv : j = v
    · exact jv ▸ zj
    · have nin : F y ∉ interior (T j) :=
        Set.disjoint_left.mp (((dis u j ju.symm).closure_left isOpen_interior).mono_left reg) zu
      exact (nb (Or.inr (mem_iUnion.mpr ⟨⟨j,ju,jv⟩,⟨zj,nin⟩,zH⟩))).elim
  have all := closure_minimal (op.trans (closure_minimal hh cl)) cl
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at all
  simpa [F] using all (show (0:ℝ) ∈ Icc 0 1 by simp)

/-- At an interior height with exactly one supported nondegenerate tile edge on each side,
the two complete faces coincide. -/
theorem unique_level_faces {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (k : Fin 3)
    {h : ℝ} (h0 : 0 < h) (h1 : h < 1) {T : Fin n → Set Plane} {s : Fin n → ℝ}
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i)) (cov : (⋃ i, T i) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) (u v : Fin n)
    (uc : LevelContact (b.coord k) h (T u)) (vc : LevelContact (b.coord k) h (T v))
    (us : ∀ x ∈ T u, h ≤ b.coord k x) (vs : ∀ x ∈ T v, b.coord k x ≤ h)
    (uu : ∀ j, LevelContact (b.coord k) h (T j) → (∀ x ∈ T j, h ≤ b.coord k x) → j = u)
    (vu : ∀ j, LevelContact (b.coord k) h (T j) → (∀ x ∈ T j, b.coord k x ≤ h) → j = v) :
    T u ∩ {z | b.coord k z=h} = T v ∩ {z | b.coord k z=h} := by
  have hf (j : Fin n) (ju : j ≠ u) (jv : j ≠ v) : ((T j \ interior (T j)) ∩ {z | b.coord k z=h}).Finite := by
    apply boundary_level_finite_of_no_side (shape j) _ _
    exact fun c d => d.elim (fun a => jv (vu j c a)) (fun a => ju (uu j c a))
  apply Subset.antisymm
  · exact fun x hx => ⟨face_subset_other b k h h0 h1 shape cov dis u v uc (Or.inr us) hf hx,hx.2⟩
  · exact fun x hx => ⟨face_subset_other b k h h0 h1 shape cov dis v u vc (Or.inl vs) (fun j a c => hf j c a) hx,hx.2⟩

end TriLower
