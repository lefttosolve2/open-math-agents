import SixfoldIncidenceBound

/-! A sixfold extreme point uses all three upright and all three inverted corner types. -/

open Set OMA.S_oeis_a290653
namespace TriLower

private theorem up_subset {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    (U : UpTriangle b S) (V : UpTriangle b T) (r : Fin 3) (eq : U.v r=V.v r) (le : U.g≤V.g) : S ⊆ T := by
  intro x hx
  apply (V.mem_iff _).2
  intro i
  have h := congrArg (b.coord i) eq
  rw [U.coords,V.coords] at h
  have u := (U.mem_iff _).1 hx i
  by_cases ir : i=r <;> simp only [ir,if_true,if_false] at h u ⊢ <;> linarith

private theorem down_subset {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    (U : DownTriangle b S) (V : DownTriangle b T) (r : Fin 3) (eq : U.v r=V.v r) (le : U.g≤V.g) : S ⊆ T := by
  intro x hx
  apply (V.mem_iff _).2
  intro i
  have h := congrArg (b.coord i) eq
  rw [U.coords,V.coords] at h
  have u := (U.mem_iff _).1 hx i
  by_cases ir : i=r <;> simp only [ir,if_true,if_false] at h u ⊢ <;> linarith

private theorem not_contained {S T : Set Plane} {s : ℝ} (h : IsEquilateralTriangle s S)
    (apart : Disjoint (interior S) (interior T)) (sub : S ⊆ T) : False := by
  obtain ⟨x,hx⟩ := equilateral_interior_nonempty h
  exact Set.disjoint_left.mp apart hx (interior_mono sub hx)

private theorem distinct_sector {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane} {s t : ℝ}
    (U : OrientedTile b S) (V : OrientedTile b T) (hS : IsEquilateralTriangle s S)
    (hT : IsEquilateralTriangle t T) (apart : Disjoint (interior S) (interior T))
    (r : Fin 3) (sgn : U.upright=V.upright) (pt : U.vertex r=V.vertex r) : False := by
  cases U with
  | inl U =>
    cases V with
    | inl V =>
      rcases le_total U.g V.g with le | ge
      · exact not_contained hS apart (up_subset U V r pt le)
      · exact not_contained hT apart.symm (up_subset V U r pt.symm ge)
    | inr V => contradiction
  | inr U =>
    cases V with
    | inl V => contradiction
    | inr V =>
      rcases le_total U.g V.g with le | ge
      · exact not_contained hS apart (down_subset U V r pt le)
      · exact not_contained hT apart.symm (down_subset V U r pt.symm ge)

/-- All six possible oriented corner labels occur at a sixfold point. -/
theorem sixfold_sectors {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {T : Fin n → Set Plane}
    {s : Fin n → ℝ} (shape : ∀ i, IsEquilateralTriangle (s i) (T i))
    (apart : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (tile : ∀ i, OrientedTile b (T i)) {x : Plane} (J : Fin 6 ↪ Fin n)
    (vertex : ∀ a, x ∈ (T (J a)).extremePoints ℝ) :
    ∀ (sign : Bool) (r : Fin 3), ∃ i, (tile i).upright=sign ∧ (tile i).vertex r=x := by
  classical
  have rep (a : Fin 6) : ∃ r, (tile (J a)).vertex r=x :=
    (show x ∈ range (tile (J a)).vertex from extremePoints_convexHull_subset ((tile (J a)).hull ▸ vertex a))
  choose r eq using rep
  let label (a : Fin 6) : Bool × Fin 3 := ((tile (J a)).upright,r a)
  have inj : Function.Injective label := by
    intro a c same
    by_contra ne
    have sign : (tile (J a)).upright = (tile (J c)).upright := congrArg Prod.fst same
    have index : r a=r c := congrArg Prod.snd same
    have pt : (tile (J a)).vertex (r a) = (tile (J c)).vertex (r a) := (eq a).trans (index ▸ eq c).symm
    exact distinct_sector _ _ (shape _) (shape _) (apart _ _ (J.injective.ne ne)) (r a) sign pt
  have surj : Function.Surjective label :=
    (Fintype.bijective_iff_injective_and_card label).mpr ⟨inj,by simp⟩ |>.surjective
  intro sign corner
  obtain ⟨a,ha⟩ := surj (sign,corner)
  have hc : r a=corner := congrArg Prod.snd ha
  exact ⟨J a,congrArg Prod.fst ha,by rw [←hc,eq]⟩

/-- No barycentric coordinate can vanish at a sixfold point of a dissection. -/
theorem sixfold_positive_coords {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {T : Fin n → Set Plane}
    (tile : ∀ i, OrientedTile b (T i)) (sub : ∀ i, T i ⊆ convexHull ℝ (range b)) {x : Plane}
    (sectors : ∀ (sign : Bool) (r : Fin 3), ∃ i, (tile i).upright=sign ∧ (tile i).vertex r=x)
    (r : Fin 3) : 0 < b.coord r x := by
  obtain ⟨i,up,pt⟩ := sectors true r
  have pos : 0 < (tile i).signedWidth := by
    cases h : tile i with
    | inl u => exact u.pos
    | inr d => rw [h] at up; contradiction
  have non := (tile i).level_nonneg (sub i) r
  rw [←pt,(tile i).vertex_coord,if_pos rfl]
  linarith

end TriLower
