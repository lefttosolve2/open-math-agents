import RefinementSimilarity

/-! Refining a smallest tile preserves perfectness and adds the two tile counts minus one. -/

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

private theorem equilateral_side_le {s t : ℝ} {S T : Set Plane}
    (small : IsEquilateralTriangle s S) (big : IsEquilateralTriangle t T) (sub : S ⊆ T) :
    s ≤ t := by
  obtain ⟨_,p,q,r,h,_,_,rfl⟩ := small
  obtain ⟨ht,A,B,C,hAB,hBC,hCA,rfl⟩ := big
  rw [← h]
  exact dist_le_side ht.le hAB hBC hCA (sub (subset_convexHull ℝ _ (by simp)))
    (sub (subset_convexHull ℝ _ (by simp)))

private theorem translated_side {s t : ℝ} {S T : Set Plane} (v : Plane)
    (small : IsEquilateralTriangle s S) (big : IsEquilateralTriangle t T)
    (same : T = (fun x => x+v) '' S) : s = t := by
  let F := AffineEquiv.constVAdd ℝ Plane v
  have Fv : (F : Plane → Plane) = fun x => x+v := by
    funext x; change v+x=x+v; abel
  have mt := equilateral_image (show (0 : ℝ)<1 by norm_num) F
    (fun x y => by rw [Fv]; simp) small
  rw [Fv, ← same, one_mul] at mt
  exact le_antisymm (equilateral_side_le mt big Subset.rfl) (equilateral_side_le big mt Subset.rfl)

private theorem affine_image_translate (F : Plane ≃ᵃ[ℝ] Plane) (v : Plane) (S : Set Plane) :
    F '' ((fun x => x + F.linear.symm v) '' S) = (fun x => x+v) '' (F '' S) := by
  rw [image_image, image_image]
  apply image_congr
  intro x _
  have h := F.map_vadd x (F.linear.symm v)
  simpa only [vadd_eq_add, add_comm (F.linear.symm v), LinearEquiv.apply_symm_apply,
    add_comm v] using h

/-- Geometric refinement retains the same outer pieces and gives explicit images for all inserted pieces. -/
theorem refine_real_at_with_images {n m : ℕ} (hm : 2 ≤ m) {K : ℝ} {U : Set Plane}
    {t : Fin m → ℝ} {W : Fin m → Set Plane}
    (outer2 : IsEquilateralTriangle K U) (shape2 : ∀ i, IsEquilateralTriangle (t i) (W i))
    (cover2 : (⋃ i, W i) = U) (dis2 : ∀ i j, i≠j → Disjoint (interior (W i)) (interior (W j)))
    (per2 : ∀ i j, i≠j → ∀ v : Plane, W j ≠ (fun x => x+v) '' W i)
    {S : Set Plane} {s : Fin (n+1) → ℝ} {T : Fin (n+1) → Set Plane}
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i))
    (cover : (⋃ i,T i)=S) (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (p : Fin (n+1)) (hp : ∀ i, s p ≤ s i)
    (per : ∀ i j : Fin n, i ≠ j → ∀ v : Plane, T (p.succAbove j) ≠ (fun x => x+v) '' T (p.succAbove i)) :
    ∃ (F : Plane ≃ᵃ[ℝ] Plane) (u : Fin (n+m) → ℝ) (Z : Fin (n+m) → Set Plane),
      F '' U = T p ∧ (∀ i, Z (Fin.castAdd m i) = T (p.succAbove i)) ∧
      (∀ j, Z (Fin.natAdd n j) = F '' W j) ∧ (∀ i, IsEquilateralTriangle (u i) (Z i)) ∧
      (⋃ i, Z i) = S ∧ (∀ i j, i≠j → Disjoint (interior (Z i)) (interior (Z j))) ∧
      (∀ i j, i≠j → ∀ v : Plane, Z j ≠ (fun x => x+v) '' Z i) := by
  classical
  obtain ⟨F,hF,hDist⟩ := equilateral_similarity outer2 (shape p)
  let k := s p/K
  have hk : 0 < k := div_pos (shape p).1 outer2.1
  have hnew (i : Fin m) : IsEquilateralTriangle (k*t i) (F '' W i) :=
    equilateral_image hk F hDist (shape2 i)
  have hsub (i : Fin m) : (F '' W i) ⊆ T p := by
    rw [←hF,←cover2]; exact image_mono (subset_iUnion W i)
  have hlt (i : Fin m) (j : Fin n) : k*t i < s (p.succAbove j) := by
    calc
      _ < k*K := mul_lt_mul_of_pos_left (proper_tile_sides hm outer2 shape2 cover2 dis2 per2 i) hk
      _ = s p := div_mul_cancel₀ _ outer2.1.ne'
      _ ≤ _ := hp _
  let V : Fin n ⊕ Fin m → Set Plane := Sum.elim (fun i => T (p.succAbove i)) (fun i => F '' W i)
  let r : Fin n ⊕ Fin m → ℝ := Sum.elim (fun i => s (p.succAbove i)) (fun i => k*t i)
  have hshape (i : Fin n ⊕ Fin m) : IsEquilateralTriangle (r i) (V i) := by
    cases i with
    | inl i => exact shape _
    | inr i => exact hnew _
  have newCover : (⋃ i, F '' W i) = T p := by rw [←image_iUnion,cover2,hF]
  have hcover : (⋃ i,V i) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      rw [←cover]
      cases i with
      | inl i => exact mem_iUnion.mpr ⟨_,hi⟩
      | inr i => exact mem_iUnion.mpr ⟨p,hsub i hi⟩
    · intro hx
      rw [←cover] at hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      rcases Fin.eq_self_or_eq_succAbove p i with rfl | ⟨j,rfl⟩
      · rw [←newCover] at hi
        obtain ⟨j,hj⟩ := mem_iUnion.mp hi
        exact mem_iUnion.mpr ⟨Sum.inr j,hj⟩
      · exact mem_iUnion.mpr ⟨Sum.inl j,hi⟩
  have cross (i : Fin n) (j : Fin m) :
      Disjoint (interior (T (p.succAbove i))) (interior (F '' W j)) :=
    (dis _ p (p.succAbove_ne i)).mono_right (interior_mono (hsub j))
  have hdis (i j : Fin n ⊕ Fin m) (ne : i≠j) : Disjoint (interior (V i)) (interior (V j)) := by
    rcases i with i|i <;> rcases j with j|j
    · exact dis _ _ (Fin.succAbove_right_injective.ne (fun h => ne (congrArg Sum.inl h)))
    · exact cross i j
    · exact (cross j i).symm
    · let H := (AffineEquiv.toContinuousAffineEquiv F).toHomeomorph
      change Disjoint (interior (H '' W i)) (interior (H '' W j))
      rw [←H.image_interior,←H.image_interior]
      exact disjoint_image_of_injective H.injective (dis2 _ _ (fun h => ne (congrArg Sum.inr h)))
  have hper (i j : Fin n ⊕ Fin m) (ne : i≠j) (v : Plane) : V j ≠ (fun x => x+v) '' V i := by
    intro eq
    rcases i with i|i <;> rcases j with j|j
    · exact per _ _ (fun h => ne (congrArg Sum.inl h)) v eq
    · exact (hlt j i).ne' (translated_side v (shape _) (hnew _) eq)
    · exact (hlt i j).ne (translated_side v (hnew _) (shape _) eq)
    · apply per2 i j (fun h => ne (congrArg Sum.inr h)) (F.linear.symm v)
      apply Set.image_injective.mpr F.injective
      exact eq.trans (affine_image_translate F v _).symm
  let e : Fin (n+m) ≃ (Fin n ⊕ Fin m) := finSumFinEquiv.symm
  refine ⟨F,r ∘ e,V ∘ e,hF,?_,?_,fun i => hshape (e i),(e.surjective.iUnion_comp V).trans hcover,
    fun i j h => hdis _ _ (e.injective.ne h),fun i j h => hper _ _ (e.injective.ne h)⟩
  · intro i; simp [e,V,finSumFinEquiv_symm_apply_castAdd]
  · intro i; simp [e,V,finSumFinEquiv_symm_apply_natAdd]

/-- Refining a distinguished smallest tile only requires the retained tiles
to be pairwise nontranslates. The discarded tile itself may repeat. -/
theorem refine_real_at {n m : ℕ} (hm : 2 ≤ m) (second : HasRealPerfectDissection m)
    {L : ℝ} {S : Set Plane} {s : Fin (n+1) → ℝ} {T : Fin (n+1) → Set Plane}
    (outer : IsEquilateralTriangle L S) (shape : ∀ i, IsEquilateralTriangle (s i) (T i))
    (cover : (⋃ i,T i)=S) (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (p : Fin (n+1)) (hp : ∀ i, s p ≤ s i)
    (per : ∀ i j : Fin n, i ≠ j → ∀ v : Plane, T (p.succAbove j) ≠ (fun x => x+v) '' T (p.succAbove i)) :
    HasRealPerfectDissection (n+m) := by
  obtain ⟨K,U,t,W,outer2,shape2,cover2,dis2,per2⟩ := second
  obtain ⟨_,u,Z,_,_,_,shapeZ,coverZ,disZ,perZ⟩ :=
    refine_real_at_with_images hm outer2 shape2 cover2 dis2 per2 shape cover dis p hp per
  exact ⟨L,S,u,Z,outer,shapeZ,coverZ,disZ,perZ⟩

/-- Refining any smallest tile of a perfect dissection preserves perfection. -/
theorem refine_real_dissection {n m : ℕ} (hm : 2 ≤ m)
    (first : HasRealPerfectDissection (n+1)) (second : HasRealPerfectDissection m) :
    HasRealPerfectDissection (n+m) := by
  classical
  obtain ⟨L,S,s,T,outer,shape,cover,dis,per⟩ := first
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image Finset.univ s Finset.univ_nonempty
  exact refine_real_at hm second outer shape cover dis p (fun i => hp i (Finset.mem_univ _))
    (fun i j ne => per _ _ (Fin.succAbove_right_injective.ne ne))

/-- Positive integer tile lengths can be recovered after each geometric refinement. -/
theorem refine_integer_dissection {n m : ℕ} (hm : 2 ≤ m)
    (first : HasPerfectDissection (n+1)) (second : HasPerfectDissection m) :
    HasPerfectDissection (n+m) :=
  (real_iff_integer_dissection _).mp (refine_real_dissection hm
    ((real_iff_integer_dissection _).mpr first) ((real_iff_integer_dissection _).mpr second))

private theorem positive_fifteen_refinements (k : ℕ) : HasPerfectDissection (14*k+15) := by
  induction k with
  | zero => simpa using Fig8.fifteen
  | succ k ih =>
    have h : HasPerfectDissection ((14*k+14)+1) := ih
    convert refine_integer_dissection (by decide : 2 ≤ 15) h Fig8.fifteen using 1
    omega

/-- Starting from the single triangle and refining with the fifteen-tile example
realizes every count congruent to one modulo fourteen. -/
theorem fifteen_refinement_counts (k : ℕ) : HasPerfectDissection (14*k+1) := by
  cases k with
  | zero =>
    obtain ⟨L,S,_,_,outer,_,_,_,_⟩ := (real_iff_integer_dissection 15).mpr Fig8.fifteen
    apply (real_iff_integer_dissection 1).mp
    exact ⟨L,S,fun _ => L,fun _ => S,outer,fun _ => outer,Set.iUnion_const (ι := Fin 1) S,
      fun i j h => False.elim (h (Subsingleton.elim i j)),
      fun i j h => False.elim (h (Subsingleton.elim i j))⟩
  | succ k =>
    convert positive_fifteen_refinements k using 1
    omega

/-- Any sixteen-tile witness adds a second increment of fifteen to the construction. -/
theorem mixed_refinement_counts (sixteen : HasPerfectDissection 16) (a b : ℕ) :
    HasPerfectDissection (14*a+15*b+1) := by
  induction b with
  | zero => simpa using fifteen_refinement_counts a
  | succ b ih =>
    convert refine_integer_dissection (by decide : 2 ≤ 16) ih sixteen using 1
    omega

/-- With a sixteen-tile example every count at least 183 can be attained. -/
theorem all_large_refinement_counts (sixteen : HasPerfectDissection 16) {n : ℕ} (hn : 183 ≤ n) :
    HasPerfectDissection n := by
  let q := (n-1)/14
  let r := (n-1)%14
  have eq : 14*(q-r)+15*r+1 = n := by dsimp [q,r]; omega
  exact eq ▸ mixed_refinement_counts sixteen (q-r) r

end TriLower
