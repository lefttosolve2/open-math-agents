import SixfoldSectors

/-! In any nontrivial equilateral dissection the three corner tiles have all
their vertices on its boundary. We keep coordinates for the original dissection. -/

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- An oriented presentation of the given real dissection, reserving the three distinct
outer-corner tiles and recording a zero barycentric coordinate at each of their vertices. -/
theorem corner_tiles_boundary {n : ℕ} (hn : 2≤n) {L : ℝ} {S : Set Plane}
    {s : Fin n → ℝ} {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i)) (cover : (⋃ i,T i)=S)
    (apart : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j))) :
    ∃ (b : AffineBasis (Fin 3) ℝ Plane) (owner : Fin 3 ↪ Fin n) (tile : ∀ i, OrientedTile b (T i)),
      4≤n ∧ (∀ i, T i ⊆ convexHull ℝ (range b)) ∧ ∀ c r : Fin 3, ∃ l, b.coord l ((tile (owner c)).vertex r)=0 := by
  classical
  obtain ⟨hL,A,B,C,hAB,hBC,hCA,rfl⟩ := outer
  let b := triangleBasis (equilateral_independent hL hAB hBC hCA)
  have hr : range b={A,B,C} := triangleBasis_range _
  have sub (i : Fin n) : T i ⊆ convexHull ℝ {A,B,C} := cover ▸ subset_iUnion T i
  have cv : (⋃ i,T i)=convexHull ℝ (range b) := cover.trans (by rw [hr])
  have mem (i : Fin 3) : b i ∈ convexHull ℝ {A,B,C} := subset_convexHull ℝ _ (hr ▸ mem_range_self i)
  have exists_owner (i : Fin 3) : ∃ j, b i ∈ T j := mem_iUnion.mp (cover ▸ mem i)
  choose owner owns using exists_owner
  have dist_side (i j : Fin 3) (h : i≠j) : dist (b i) (b j)=L := by
    fin_cases i <;> fin_cases j <;> simp_all [b,dist_comm] <;> exact (dist_comm _ _).trans hCA
  have owninj : Function.Injective owner := by
    intro i j eq
    by_contra ne
    have full := tile_eq_of_full_distance ⟨hL,A,B,C,hAB,hBC,hCA,rfl⟩ (shape (owner i))
      (sub _) (owns i) (eq ▸ owns j) (dist_side i j ne)
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨l,hl⟩ := exists_ne (owner i)
    obtain ⟨x,hx⟩ := equilateral_interior_nonempty (shape l)
    exact disjoint_left.mp (apart l _ hl) hx (full ▸ interior_mono (sub l) hx)
  have rotate (a b c : Plane) : ({a,b,c} : Set Plane)={b,c,a} := by ext; simp; tauto
  have hom (i : Fin 3) : ∃ t : ℝ, 0<t ∧ t≤1 ∧
      T (owner i)=homothety (b i) t '' convexHull ℝ (range b) := by
    have hs := sub (owner i)
    have ho := owns i
    rw [hr]
    fin_cases i
    · exact corner_shape hL hAB hBC hCA (shape _) hs ho
    · rw [rotate A B C] at hs ⊢
      exact corner_shape hL hBC hCA hAB (shape _) hs ho
    · rw [←rotate C A B] at hs ⊢
      exact corner_shape hL hCA hAB hBC (shape _) hs ho
  choose t pos atMost eq using hom
  have not_all : ¬ Function.Surjective owner := by
    intro onto
    apply three_corners_impossible b t pos atMost
    · intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp (cv ▸ hx)
      obtain ⟨i,rfl⟩ := onto j
      exact mem_iUnion.mpr ⟨i,eq i ▸ hj⟩
    · intro i j ne
      simpa only [←eq i,←eq j] using apart (owner i) (owner j) (owninj.ne ne)
  have cmp := Fintype.card_lt_of_injective_not_surjective owner owninj not_all
  simp only [Fintype.card_fin] at cmp
  have four : 4≤n := by omega
  have pick (j : Fin n) : ∃ z : OrientedTile b (T j),
      ∀ i : Fin 3, owner i=j → ∀ r : Fin 3, ∃ l, b.coord l (z.vertex r)=0 := by
    by_cases hits : ∃ i, owner i=j
    · obtain ⟨i,rfl⟩ := hits
      rw [eq i]
      let U := UpTriangle.corner b i (t i) (pos i)
      refine ⟨Sum.inl U,?_⟩
      intro _ _ r
      obtain ⟨l,li,lr⟩ : ∃ l : Fin 3, l≠i ∧ l≠r := by fin_cases i <;> fin_cases r <;> decide
      refine ⟨l,?_⟩
      change b.coord l (U.v r)=0
      rw [U.coords]
      simp [U,UpTriangle.corner,li,lr]
    · rcases orientations_of_tiling b shape cv apart (pos 0).ne' (eq 0) j with ⟨u⟩ | ⟨d⟩
      · exact ⟨Sum.inl u.some,fun i e => (hits ⟨i,e⟩).elim⟩
      · exact ⟨Sum.inr d.some,fun i e => (hits ⟨i,e⟩).elim⟩
  choose tile boundary using pick
  exact ⟨b,⟨owner,owninj⟩,tile,four,fun i => hr ▸ sub i,fun c r => boundary (owner c) c rfl r⟩

end TriLower
