import LevelMatch
import EightLevel

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

private theorem upper_excludes_lower {b : AffineBasis (Fin 3) ℝ Plane} {k : Fin 3} {l h s : ℝ}
    {T : Set Plane} (ht : IsEquilateralTriangle s T) (up : UpperContact b k T l)
    (low : ∀ p ∈ T, h ≤ b.coord k p) (con : LevelContact (b.coord k) h T) : False := by
  have hne := equilateral_interior_nonempty ht
  obtain ⟨_,A,B,C,_,_,_,hh⟩ := ht
  let w : Fin 3 → Plane := ![A,B,C]
  have hw : T = convexHull ℝ (range w) := by
    simpa only [w, Matrix.range_cons,Matrix.range_empty,Set.singleton_union,insert_empty_eq] using hh
  let f := AffineMap.const ℝ Plane l - b.coord k
  let g := b.coord k - AffineMap.const ℝ Plane h
  have wg (i) : w i ∈ T := hw ▸ subset_convexHull ℝ _ (mem_range_self i)
  have hf (i) : 0 ≤ f (w i) := sub_nonneg.mpr (up.1 _ (wg i))
  have hg (i) : 0 ≤ g (w i) := sub_nonneg.mpr (low _ (wg i))
  obtain ⟨a,ha,d,hd,ad,fa,fd⟩ := up.2
  obtain ⟨p,hp,q,hq,fp,fq,pq⟩ := con
  obtain ⟨r,fr,gr⟩ := TriangleLower.common_vertex_of_two_contacts w f g hf hg
    ⟨a,hw ▸ ha,d,hw ▸ hd,sub_eq_zero.mpr fa.symm,sub_eq_zero.mpr fd.symm,ad⟩
    ⟨p,hw ▸ hp,q,hw ▸ hq,sub_eq_zero.mpr fp,sub_eq_zero.mpr fq,pq⟩
  have heq : l = h := (sub_eq_zero.mp fr).trans (sub_eq_zero.mp gr)
  obtain ⟨z,hz⟩ := hne
  have sub : T ⊆ (b.coord k) ⁻¹' Ici h := low
  have chi := (isOpenMap_barycentric_coord b k).interior_preimage_subset_preimage_interior (interior_mono sub hz)
  rw [interior_Ici] at chi
  have that := up.1 z (interior_subset hz)
  change h < b.coord k z at chi
  linarith

private theorem upright_lower {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (W : UpTriangle b T) (k : Fin 3) :
    (∀ x ∈ T, W.a k ≤ b.coord k x) ∧ LevelContact (b.coord k) (W.a k) T := by
  obtain ⟨i,j,hki,hkj,hij⟩ : ∃ i j : Fin 3, k ≠ i ∧ k ≠ j ∧ i ≠ j := by fin_cases k <;> decide
  have wg (i) : W.v i ∈ T := (Set.ext_iff.mp W.hull _).mpr (subset_convexHull ℝ _ (mem_range_self i))
  refine ⟨fun x hx => (W.mem_iff x).mp hx k,W.v i,wg i,W.v j,wg j,by simp [W.coords,hki],
    by simp [W.coords,hkj],?_⟩
  intro eq
  have ze := congrArg (b.coord i) eq
  simp [W.coords,hij] at ze
  linarith [W.pos]

theorem match_upright_level {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (k : Fin 3) {h : ℝ}
    (h0 : 0 < h) (h1 : h < 1) {T : Fin n → Set Plane} {s : Fin n → ℝ}
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i)) (cov : (⋃ i, T i) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) (u v : Fin n)
    (U : UpTriangle b (T u)) (hu : U.a k = h) (vc : UpperContact b k (T v) h)
    (uniqueUp : ∀ j (W : UpTriangle b (T j)), W.a k = h → j = u)
    (hasUpper : ∀ j, ¬ Nonempty (UpTriangle b (T j)) → ∃ l, UpperContact b k (T j) l)
    (uniqueUpper : ∀ j, ¬ Nonempty (UpTriangle b (T j)) → UpperContact b k (T j) h → j = v) :
    T u ∩ {z | b.coord k z=h} = T v ∩ {z | b.coord k z=h} := by
  obtain ⟨low,lc⟩ := upright_lower U k
  rw [hu] at low lc
  obtain ⟨p,hp,q,hq,pq,cp,cq⟩ := vc.2
  apply unique_level_faces b k h0 h1 shape cov dis u v lc ⟨p,hp,q,hq,cp,cq,pq⟩ low vc.1
  · intro j cc lower
    by_cases hw : Nonempty (UpTriangle b (T j))
    · obtain ⟨W⟩ := hw
      obtain ⟨wl,x,wx,_,_,cx,_,_⟩ := upright_lower W k
      obtain ⟨y,hy,_,_,cy,_,_⟩ := cc
      exact uniqueUp j W (le_antisymm (cy ▸ wl y hy) (cx ▸ lower x wx))
    · obtain ⟨l,upper⟩ := hasUpper j hw
      exact (upper_excludes_lower (shape j) upper lower cc).elim
  · intro j cc high
    obtain ⟨x,hx,y,hy,fx,fy,ne⟩ := cc
    have upper : UpperContact b k (T j) h := ⟨high,x,hx,y,hy,ne,fx,fy⟩
    apply uniqueUpper j _ upper
    rintro ⟨W⟩
    obtain ⟨low,lc⟩ := upright_lower W k
    exact upper_excludes_lower (shape j) upper low lc

end TriLower
