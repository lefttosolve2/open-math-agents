import ProfileTile
open Set OMA.S_oeis_a290653
namespace TriLower

/-- Each axis uses one label for the boundary and at most one positive level per tile. -/
structure PartitionProfile (n : ℕ) where
  tag : Fin 3 → Fin n → Option (Fin n)
  height : Fin 3 → Option (Fin n) → ℝ
  p : Fin n → ℝ
  nonzero : ∀ v, p v ≠ 0
  distinct : Function.Injective p
  nonneg : ∀ i l, 0 ≤ height i l
  bounds : ∀ i v, height i (tag i v) ∈ Icc (0:ℝ) 1 ∧ height i (tag i v)+p v ∈ Icc (0:ℝ) 1
  boundary : ∀ i, height i none = 0
  zero_iff : ∀ i v, height i (tag i v)=0 ↔ tag i v=none
  same_iff : ∀ i u v, height i (tag i u)=height i (tag i v) ↔ tag i u=tag i v
  at_level : ∀ i l, (∑ v, if tag i v=l then p v else 0) = if l=none then 1 else 0
  at_tile : ∀ v, p v + ∑ i, height i (tag i v) = 1

theorem partition_profile_realizes {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) {T : Fin n → Set Plane}
    {s : Fin n → ℝ} (shape : ∀ v, IsEquilateralTriangle (s v) (T v))
    (cov : (⋃ v,T v) = convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (tile : ∀ v, OrientedTile b (T v)) : ∃ p : PartitionProfile n,
      (∀ i v, p.height i (p.tag i v)=(tile v).level i) ∧ p.p=(fun v => (tile v).signedWidth) := by
  classical
  let a (i : Fin 3) (v : Fin n) := (tile v).level i
  let repr (i : Fin 3) (h : ℝ) : Option (Fin n) :=
    if h=0 then none else if ex : ∃ u,a i u=h then some ex.choose else none
  let tag (i : Fin 3) (v : Fin n) := repr i (a i v)
  let height (i : Fin 3) : Option (Fin n) → ℝ := Option.elim' 0 (a i)
  have val (i v) : height i (tag i v) = a i v := by
    by_cases hz : a i v=0
    · simp [tag,repr,height,hz]
    · have ex : ∃ u,a i u=a i v := ⟨v,rfl⟩
      simpa only [tag,repr,if_neg hz,dif_pos ex,height,Option.elim'_some] using ex.choose_spec
  have zero (i v) : a i v=0 ↔ tag i v=none := by
    constructor
    · intro h; simp [tag,repr,h]
    · intro h; have := val i v; simpa [height,h] using this.symm
  have same (i u v) : a i u = a i v ↔ tag i u=tag i v := by
    constructor
    · exact congrArg (repr i)
    · intro h
      exact (val i u).symm.trans ((congrArg (height i) h).trans (val i v))
  refine ⟨⟨tag,height,fun v => (tile v).signedWidth,fun v => (tile v).signed_ne_zero,
    ?_,?_,?_,fun _ => rfl,?_,?_,?_,?_⟩,val,rfl⟩
  · intro u v eq
    by_contra ne
    obtain ⟨w,hw⟩ := (tile u).translate_of_equal_signed_width (tile v) eq
    exact per u v ne w hw
  · intro i l
    cases l with
    | none => exact le_refl _
    | some v => exact (tile v).level_nonneg (cov ▸ subset_iUnion T v) i
  · intro i v
    rw [val]
    exact (tile v).level_bounds (cov ▸ subset_iUnion T v) i
  · intro i v
    rw [val]
    exact zero i v
  · intro i u v
    rw [val,val]
    exact same i u v
  · intro i l
    by_cases ex : ∃ v,tag i v=l
    · obtain ⟨v,rfl⟩ := ex
      have eq := signed_edge_balance b shape cov dis tile i (a i v)
      change (∑ u, if a i u=a i v then (tile u).signedWidth else 0) = _ at eq
      simpa only [same,zero] using eq
    · have bd : l≠none := by
        intro el
        subst l
        have balance := signed_edge_balance b shape cov dis tile i 0
        have all (v) : (tile v).level i≠0 := fun z => ex ⟨v,(zero i v).1 z⟩
        simp [all] at balance
      have empty (v : Fin n) : tag i v ≠ l := fun e => ex ⟨v,e⟩
      simp [empty,bd]
  · intro v
    simpa only [val,a] using (tile v).level_sum

theorem partition_profile_of_perfect {n : ℕ} (hn : 2≤n) (d : HasPerfectDissection n) :
    Nonempty (PartitionProfile n) := by
  classical
  obtain ⟨b,side,T,f,t,shape,cov,dis,per,corn,_⟩ := dissection_corners hn d
  have orient (i) := orientations_of_tiling b shape cov dis (e:=f 0) (corn 0).1.ne' (corn 0).2.2 i
  let tile (i : Fin n) : OrientedTile b (T i) :=
    if hu : Nonempty (UpTriangle b (T i)) then Sum.inl hu.some else Sum.inr ((orient i).resolve_left hu).some
  obtain ⟨p,_,_⟩ := partition_profile_realizes b shape cov dis per tile
  exact ⟨p⟩

end TriLower
