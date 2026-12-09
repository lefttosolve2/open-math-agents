import LatticeSeparationConverse
import MarkedDissection
import VertexGrid

open Fig8 Set OMA.S_oeis_a290653 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower

private theorem scaled_coords (b : AffineBasis (Fin 3) ℝ Plane) {d : ℝ} (hd : 0<d) (x y : ℝ) :
    ∃ z : Plane, d*b.coord 0 z=x ∧ d*b.coord 1 z=y ∧ d*b.coord 2 z=d-x-y := by
  let v : Fin 3 → ℝ := ![x/d,y/d,(d-x-y)/d]
  have hv : ∑ i,v i=1 := by simp [v,Fin.sum_univ_three]; field_simp; ring
  refine ⟨Finset.univ.affineCombination ℝ b v,?_⟩
  have c (i : Fin 3) := b.coord_apply_combination_of_mem (Finset.mem_univ i) hv
  simp only [c]
  change d*(x/d)=x ∧ d*(y/d)=y ∧ d*((d-x-y)/d)=d-x-y
  exact ⟨by field_simp,by field_simp,by field_simp⟩

private theorem table_of_oriented_marks {n k : ℕ} (hn : 2≤n) (b : AffineBasis (Fin 3) ℝ Plane)
    {T : Fin n → Set Plane} {s : Fin n → ℝ} (shape : ∀ v, IsEquilateralTriangle (s v) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (apart : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i)
    (t : ∀ i, OrientedTile b (T i)) (p : Fin k ↪ Plane)
    (six : ∀ j, ∃ J : Fin 6 ↪ Fin n, ∀ i, p j ∈ (T (J i)).extremePoints ℝ) :
    Nonempty (MarkedTable n k) := by
  classical
  obtain ⟨D,w,a,pos,_,wi,levels,verts,mem⟩ := integer_vertex_grid b shape cov apart per t
  let rows (v : Fin n) : Tile := ⟨a 0 v,a 1 v,w v⟩
  have pd : (0:ℝ)<D := by exact_mod_cast pos
  have nz (v) : w v≠0 := by
    intro h; exact (mul_ne_zero pd.ne' (t v).signed_ne_zero) (by rw [wi,h,Int.cast_zero])
  have inj : Function.Injective w := by
    intro i j eq
    by_contra ne
    obtain ⟨u,hu⟩ := (t i).translate_of_equal_signed_width (t j)
      (mul_left_cancel₀ pd.ne' ((wi i).trans (eq ▸ (wi j).symm)))
    exact per i j ne u hu
  have total (i) : (a 0 i:ℝ)+a 1 i+a 2 i+w i=D := by
    have h := congrArg (fun r : ℝ => (D:ℝ)*r) (t i).level_sum
    simp only [Fin.sum_univ_three,mul_add,mul_one,wi,levels] at h
    linarith
  have sub (i) : T i ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion T i
  have low (i) (r : Fin 3) : 0≤a r i ∧ 0≤a r i+w i := by
    obtain ⟨hs,ht⟩ := (t i).level_bounds (sub i) r
    have one := mul_nonneg pd.le hs.1
    have two := mul_nonneg pd.le ht.1
    rw [levels] at one; rw [mul_add,levels,wi] at two
    exact ⟨by exact_mod_cast one,by exact_mod_cast two⟩
  have bounded (i) : Bounded D (rows i) := by
    have h : a 0 i+a 1 i+a 2 i+w i=(D:ℤ) := by exact_mod_cast total i
    obtain ⟨u,U⟩ := low i 0; obtain ⟨v,V⟩ := low i 1; obtain ⟨z,Z⟩ := low i 2
    change 0≤a 0 i + min 0 (w i) ∧ 0≤a 1 i + min 0 (w i) ∧ a 0 i+a 1 i+max 0 (w i)≤D
    omega
  have covers (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (hc : x+y≤D) : ∃ i, inside (rows i) x y := by
    obtain ⟨z,c0,c1,c2⟩ := scaled_coords b pd x y
    have bz : z∈convexHull ℝ (range b) := by
      rw [b.convexHull_eq_nonneg_coord]; intro j
      apply nonneg_of_mul_nonneg_right (a:=(D:ℝ)) _ pd
      fin_cases j
      · exact c0.symm ▸ hx
      · exact c1.symm ▸ hy
      · change 0≤(D:ℝ)*b.coord 2 z; rw [c2]; linarith
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (cov ▸ bz)
    refine ⟨i,?_⟩
    have g := (mem i z).mp hi
    rcases lt_or_gt_of_ne (nz i) with neg|positive
    · rw [if_neg (not_lt.mpr neg.le)] at g
      simp only [inside,rows,if_neg (not_le.mpr neg)]
      exact ⟨by linarith only [g 0,c0],by linarith only [g 1,c1],by linarith only [g 2,c2,total i]⟩
    · rw [if_pos positive] at g
      simp only [inside,rows,if_pos positive.le]
      exact ⟨by linarith only [g 0,c0],by linarith only [g 1,c1],by linarith only [g 2,c2,total i]⟩
  have toInt (i) (x y : ℝ) (z : Plane) (c0 : (D:ℝ)*b.coord 0 z=x)
      (c1 : (D:ℝ)*b.coord 1 z=y) (c2 : (D:ℝ)*b.coord 2 z=D-x-y) :
      StrictInside (rows i) x y → z∈interior (T i) := by
    have width := wi i
    cases eq : t i with
    | inl U =>
      rw [eq] at width
      change (D:ℝ)*U.g=(w i:ℝ) at width
      have wp : 0<w i := by exact_mod_cast (width ▸ mul_pos pd U.pos : (0:ℝ)<w i)
      rintro hit
      obtain ⟨hx,hy,hz⟩ := (show (a 0 i:ℝ)<x ∧ (a 1 i:ℝ)<y ∧ x+y<(a 0 i:ℝ)+a 1 i+w i by
        simpa only [StrictInside,rows,if_pos wp.le] using hit)
      apply U.interior_of_lt; intro j; apply (mul_lt_mul_iff_right₀ pd).mp
      have lv := levels j i; rw [eq] at lv; change (D:ℝ)*U.a j=a j i at lv
      rw [lv]
      fin_cases j <;> dsimp <;> linarith only [c0,c1,c2,hx,hy,hz,total i]
    | inr V =>
      rw [eq] at width
      change (D:ℝ)* -V.g=(w i:ℝ) at width
      have wn : w i<0 := by exact_mod_cast (width ▸ mul_neg_of_pos_of_neg pd (neg_neg_of_pos V.pos) : (w i:ℝ)<0)
      rintro hit
      obtain ⟨hx,hy,hz⟩ := (show x<(a 0 i:ℝ) ∧ y<(a 1 i:ℝ) ∧ (a 0 i:ℝ)+a 1 i+w i<x+y by
        simpa only [StrictInside,rows,if_neg (not_le.mpr wn)] using hit)
      apply V.interior_of_lt; intro j; apply (mul_lt_mul_iff_right₀ pd).mp
      have lv := levels j i; rw [eq] at lv; change (D:ℝ)*V.a j=a j i at lv
      rw [lv]
      fin_cases j <;> dsimp <;> linarith only [c0,c1,c2,hx,hy,hz,total i]
  have separate (i j) (ne : i≠j) : Separated (rows i) (rows j) := by
    by_contra bad
    obtain ⟨x,y,hx,hy⟩ := strict_overlap_of_not_separated _ _ (nz i) (nz j) bad
    obtain ⟨z,c0,c1,c2⟩ := scaled_coords b pd x y
    exact Set.disjoint_left.mp (apart i j ne) (toInt _ _ _ _ c0 c1 c2 hx) (toInt _ _ _ _ c0 c1 c2 hy)
  have cert : CertifiedTable D rows := ⟨nz,fun i j ne => inj.ne ne,bounded,separate,covers⟩
  obtain ⟨P,_,width⟩ := partition_profile_realizes b shape cov apart per t
  have energy := P.area
  rw [width] at energy
  have squares : ∑ i,(w i:ℝ)^2=(D:ℝ)^2 := by simp_rw [←wi,mul_pow,←Finset.mul_sum,energy,mul_one]
  have small (i) : (w i).natAbs < D := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨j,ne⟩ := exists_ne i
    have rem := Finset.single_le_sum (f:=fun r => (w r:ℝ)^2) (fun r _ => sq_nonneg _)
      (show j ∈ Finset.univ.erase i from Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
    have sum := Finset.sum_erase_add (s:=Finset.univ) (fun r => (w r:ℝ)^2) (Finset.mem_univ i)
    have plus : 0<(w j:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast nz j)
    have sm : (w i:ℝ)^2<(D:ℝ)^2 := by linarith only [rem,sum,squares,plus]
    have finer : |(w i:ℝ)|<(D:ℝ) := (sq_lt_sq₀ (abs_nonneg _) pd.le).mp (by simpa using sm)
    have aq : (((w i).natAbs:ℕ):ℝ) < D := by simpa using finer
    exact_mod_cast aq
  choose J hits using six
  choose label pointEq using fun j u =>
    (show p j ∈ range (t (J j u)).vertex from extremePoints_convexHull_subset ((t _).hull ▸ hits j u))
  let val (j : Fin k) (c : Fin 3) : ℤ := a c (J j 0) + if c=label j 0 then w (J j 0) else 0
  have exactVal (j c) : (D:ℝ)*b.coord c (p j) = (val j c:ℝ) := by
    simpa only [←pointEq j 0,val] using verts (J j 0) c (label j 0)
  let points (j : Fin k) := (val j 0,val j 1)
  have pi : Function.Injective points := by
    intro i j e; apply p.injective; apply b.ext_elem
    have h0 := congrArg (fun t : ℤ × ℤ => (t.1:ℝ)) e
    have h1 := congrArg (fun t : ℤ × ℤ => (t.2:ℝ)) e
    change (val i 0:ℝ)=(val j 0:ℝ) at h0; change (val i 1:ℝ)=(val j 1:ℝ) at h1
    have eq0 := mul_left_cancel₀ pd.ne' ((exactVal i 0).trans (h0.trans (exactVal j 0).symm))
    have eq1 := mul_left_cancel₀ pd.ne' ((exactVal i 1).trans (h1.trans (exactVal j 1).symm))
    have si := b.sum_coord_apply_eq_one (p i); have sj := b.sum_coord_apply_eq_one (p j)
    rw [Fin.sum_univ_three] at si sj
    intro r; fin_cases r <;> dsimp <;> linarith
  refine ⟨⟨D,pos,rows,cert,small,⟨points,pi⟩,?_,?_⟩⟩
  · intro j; change 0≤val j 0
    have sub' := sub _ (extremePoints_subset (hits j 0))
    rw [b.convexHull_eq_nonneg_coord] at sub'
    exact_mod_cast ((exactVal j 0) ▸ mul_nonneg pd.le (sub' 0) : (0:ℝ)≤val j 0)
  · intro j; refine ⟨J j,fun u => ?_⟩
    have eq (r) : val j r=a r (J j u)+if r=label j u then w (J j u) else 0 := by
      have h := verts (J j u) r (label j u)
      rw [pointEq j u,exactVal] at h; exact_mod_cast h
    change atVertex ⟨a 0 (J j u),a 1 (J j u),w (J j u)⟩ (val j 0) (val j 1)
    rw [eq 0,eq 1]
    generalize label j u = l
    fin_cases l <;> simp [atVertex]

/-- Real perfect dissections with marked vertices admit an integral lattice table
with the same tile and marked-point indices and six incidences at every mark. -/
theorem real_marked_table {n k : ℕ} (hn : 2≤n) {L : ℝ} {S : Set Plane}
    {s : Fin n → ℝ} {T : Fin n → Set Plane} (outer : IsEquilateralTriangle L S)
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i)) (cover : (⋃ i,T i)=S)
    (apart : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i) (p : Fin k ↪ Plane)
    (six : ∀ j, ∃ J : Fin 6 ↪ Fin n, ∀ u, p j ∈ (T (J u)).extremePoints ℝ) :
    Nonempty (MarkedTable n k) := by
  classical
  obtain ⟨hL,A,B,C,hAB,hBC,hCA,rfl⟩ := outer
  let b := triangleBasis (equilateral_independent hL hAB hBC hCA)
  have hr : range b = {A,B,C} := triangleBasis_range _
  have cov : (⋃ i,T i)=convexHull ℝ (range b) := cover.trans (by rw [hr])
  have owner : A ∈ ⋃ i,T i := cover ▸ subset_convexHull ℝ _ (by simp)
  obtain ⟨j,hj⟩ := mem_iUnion.mp owner
  obtain ⟨h,hp,_,eq⟩ := corner_shape hL hAB hBC hCA (shape j) (cover ▸ subset_iUnion T j) hj
  rw [←hr] at eq
  have orient := orientations_of_tiling b shape cov apart hp.ne' eq
  let tile (v : Fin n) : OrientedTile b (T v) :=
    if hu : Nonempty (UpTriangle b (T v)) then Sum.inl hu.some else Sum.inr ((orient v).resolve_left hu).some
  exact table_of_oriented_marks hn b shape cov apart per tile p six

end TriLower
#print axioms TriLower.real_marked_table
