import BoundaryRay
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem one_tile_of_local_coverage {D : Type*} (T : D → Set Plane) {F : ℝ → Plane}
    (hF : Function.Injective F) (hs : ∀ i j, i ≠ j → (T i ∩ T j).Subsingleton)
    (hc : Ioo (0:ℝ) 1 ⊆ ⋃ i, interior (F ⁻¹' T i)) : ∃ i, Ioo (0:ℝ) 1 ⊆ F ⁻¹' T i := by
  let O i := interior (F ⁻¹' T i)
  have dis (i j : D) (hne : i ≠ j) : Disjoint (O i) (O j) := by
    by_contra! h
    obtain ⟨a,c,hac,hsub⟩ := (show IsOpen (O i ∩ O j) from isOpen_interior.inter isOpen_interior).exists_Ioo_subset
      (Set.not_disjoint_iff_nonempty_inter.mp h)
    have bound : F '' Ioo a c ⊆ T i ∩ T j := by
      rintro _ ⟨r,hr,rfl⟩
      exact ⟨(interior_subset (s := F ⁻¹' T i) (hsub hr).1), (interior_subset (s := F ⁻¹' T j) (hsub hr).2)⟩
    exact (Ioo_infinite hac).image hF.injOn ((hs i j hne).finite.subset bound)
  obtain ⟨d,hd⟩ := single_open_owner O (fun _ => isOpen_interior) dis (by norm_num) hc
  exact ⟨d,hd.trans interior_subset⟩

/-- If a boundary segment has no inverted tile at any interior point, one upright tile contains both ends. -/
theorem one_upright_on_clear_boundary {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (k : Fin 3)
    {T : Fin n → Set Plane} (cl : ∀ j, IsClosed (T j))
    (cov : (⋃ j,T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (orient : ∀ j, Nonempty (UpTriangle b (T j)) ∨ Nonempty (DownTriangle b (T j)))
    {p q : Plane} (hpq : p ≠ q) (pk : b.coord k p=0) (qk : b.coord k q=0)
    (hpos : ∀ x ∈ openSegment ℝ p q, ∀ i, i ≠ k → 0 < b.coord i x)
    (clear : ∀ x ∈ openSegment ℝ p q, ∀ j, Nonempty (DownTriangle b (T j)) → x ∉ T j) :
    ∃ j, Nonempty (UpTriangle b (T j)) ∧ segment ℝ p q ⊆ T j := by
  classical
  let D := {i : Fin n // Nonempty (UpTriangle b (T i))}
  let F : ℝ → Plane := lineMap p q
  have fz (t : ℝ) : b.coord k (F t)=0 := by
    simp [F,apply_lineMap,pk,qk]
  have hi (u v : D) (h : u≠v) : (T u.val ∩ T v.val).Subsingleton := by
    exact u.property.some.inter_subsingleton v.property.some (dis u.val v.val (fun e => h (Subtype.ext e)))
  have cover : Ioo (0:ℝ) 1 ⊆ ⋃ i : D, interior (F ⁻¹' T i.val) := by
    intro t ht
    have hopen : F t ∈ openSegment ℝ p q := lineMap_mem_openSegment _ _ _ ht
    obtain ⟨j,U,uk,hs⟩ := up_at_boundary b k cl cov orient (fz t) (hpos _ hopen) (clear _ hopen)
    let O := ⋂ i : {i : Fin 3 // i ≠ k}, {r : ℝ | U.a i.val < b.coord i.val (F r)}
    have op : IsOpen O := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      ((continuous_barycentric_coord b i.val).comp (lineMap p q : ℝ →ᵃ[ℝ] Plane).continuous_of_finiteDimensional)
    have sub : O ⊆ F ⁻¹' T j := by
      intro r hr
      apply (U.mem_iff _).2
      intro i
      by_cases eq : i=k
      · simp [eq,uk,fz]
      · exact (mem_iInter.mp hr ⟨i,eq⟩).le
    exact mem_iUnion.mpr ⟨⟨j,⟨U⟩⟩,interior_maximal sub op (mem_iInter.mpr fun i => hs i.val i.property)⟩
  obtain ⟨d,h⟩ := one_tile_of_local_coverage (fun j : D => T j.val) (AffineMap.lineMap_injective ℝ hpq) hi cover
  have sub : openSegment ℝ p q ⊆ T d.val := by
    rw [openSegment_eq_image_lineMap]
    rintro _ ⟨r,hr,rfl⟩
    exact h hr
  exact ⟨d.val,d.property,segment_subset_closure_openSegment.trans (closure_minimal sub (cl d.val))⟩

end TriLower
