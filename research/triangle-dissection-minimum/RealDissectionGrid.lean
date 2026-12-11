import RealDissections
import VertexGrid

/-!
# A finite catalog of normalized real equilateral tilings

The outer vertices provide barycentric coordinates. Each tile is determined by
its orientation and three integer half-space thresholds on a common grid.
-/

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- Half-space data for an entire labeled tiling. The first field is the grid
denominator, followed by one orientation and three thresholds for each tile. -/
abbrev RealLayoutCode (n : ℕ) := Fin ((3^n).sqrt+1) ×
  (Fin n → Bool) × (Fin n → Fin 3 → Fin ((3^n).sqrt+1))

/-- Decode three barycentric inequalities per tile on the plane of coordinate sum one. -/
def decodeRealLayout {n : ℕ} (c : RealLayoutCode n) : Fin n → Set (Fin 3 → ℝ) :=
  fun v => {x | ∑ i, x i = 1 ∧ if c.2.1 v then
    ∀ i, ((c.2.2 v i).val : ℝ) ≤ (c.1.val : ℝ)*x i
    else ∀ i, (c.1.val : ℝ)*x i ≤ ((c.2.2 v i).val : ℝ)}

/-- The catalog includes all realizable layouts and can also contain non-tilings. -/
theorem finite_real_layout_catalog (n : ℕ) : (range (@decodeRealLayout n)).Finite :=
  Set.finite_range _

/-- An explicit upper bound on the number of normalized labeled layouts before
checking the tiling and perfection conditions. -/
theorem real_layout_catalog_card_le (n : ℕ) :
    let B := (3^n).sqrt+1
    (range (@decodeRealLayout n)).ncard ≤ B*(2^n*(B^3)^n) := by
  have h := Set.ncard_image_le (f:=@decodeRealLayout n) (s:=Set.univ) (Set.finite_univ)
  rw [Set.image_univ,Set.ncard_univ,Nat.card_eq_fintype_card] at h
  simpa [RealLayoutCode,Fintype.card_fun] using h

private theorem basis_geometry {L : ℝ} {S : Set Plane} (outer : IsEquilateralTriangle L S) :
    ∃ b : AffineBasis (Fin 3) ℝ Plane, S=convexHull ℝ (range b) ∧
      ∀ i j : Fin 3, i≠j → dist (b i) (b j)=L := by
  obtain ⟨hL,A,B,C,hAB,hBC,hCA,rfl⟩ := outer
  let b := triangleBasis (equilateral_independent hL hAB hBC hCA)
  refine ⟨b,by rw [triangleBasis_range],?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [b,dist_comm] <;> exact (dist_comm _ _).trans hCA

private noncomputable def physicalTiles {n : ℕ} {L : ℝ} (b : AffineBasis (Fin 3) ℝ Plane)
    (lp : 0 < L) (distances : ∀ i j : Fin 3, i ≠ j → dist (b i) (b j)=L)
    {side : Fin n → ℝ} {T : Fin n → Set Plane} (shape : ∀ i, IsEquilateralTriangle (side i) (T i))
    (cov : (⋃ i,T i)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j))) :
    ∀ i, OrientedTile b (T i) := by
  classical
  have hr : range b = {b 0,b 1,b 2} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩; fin_cases i <;> simp
    · rintro (h|h|h)
      · exact ⟨0,h.symm⟩
      · exact ⟨1,h.symm⟩
      · exact ⟨2,h.symm⟩
  have corner : b 0 ∈ ⋃ i,T i := by rw [cov]; exact subset_convexHull _ _ (mem_range_self _)
  let j := (mem_iUnion.mp corner).choose
  have hj := (mem_iUnion.mp corner).choose_spec
  have sub : T j ⊆ convexHull ℝ {b 0,b 1,b 2} := by rw [←hr,←cov]; exact subset_iUnion T j
  have existsTile := corner_shape lp (distances 0 1 (by decide)) (distances 1 2 (by decide))
    (distances 2 0 (by decide)) (shape j) sub hj
  have eq := existsTile.choose_spec.2.2.trans (congrArg
    (fun X : Set Plane => homothety (b 0) existsTile.choose '' convexHull ℝ X) hr.symm)
  have orient := orientations_of_tiling b shape cov dis existsTile.choose_spec.1.ne' eq
  exact fun v => if h : Nonempty (UpTriangle b (T v)) then Sum.inl h.some else Sum.inr ((orient v).resolve_left h).some

private theorem coord_bounds (b : AffineBasis (Fin 3) ℝ Plane) {x : Plane}
    (member : x ∈ convexHull ℝ (range b)) (i : Fin 3) : 0 ≤ b.coord i x ∧ b.coord i x ≤ 1 := by
  rw [b.convexHull_eq_nonneg_coord] at member
  exact ⟨member i,(Finset.single_le_sum (f:=fun k => b.coord k x)
    (fun j _ => member j) (Finset.mem_univ i)).trans_eq (b.sum_coord_apply_eq_one _)⟩

/-- In every outer basis, every normalized physical tiling occurs in the same
finite catalog. The equalities describe the full tile regions. -/
theorem real_layout_mem_catalog {n : ℕ} {L : ℝ} (b : AffineBasis (Fin 3) ℝ Plane)
    (lp : 0 < L) (distances : ∀ i j : Fin 3, i≠j → dist (b i) (b j)=L)
    {side : Fin n → ℝ} {T : Fin n → Set Plane} (shape : ∀ i, IsEquilateralTriangle (side i) (T i))
    (cov : (⋃ i,T i)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ u : Plane, T j≠(fun x=>x+u) '' T i) :
    (fun v => (fun x i => b.coord i x) '' T v) ∈ range (@decodeRealLayout n) := by
  classical
  let t := physicalTiles b lp distances shape cov dis
  obtain ⟨D,w,a,pos,cap,_,_,verts,tileMem⟩ := integer_vertex_grid b shape cov dis per t
  have small : D ≤ (3^n).sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using cap)
  have bounds (v : Fin n) (i : Fin 3) : 0 ≤ a i v ∧ a i v ≤ (D:ℤ) := by
    obtain ⟨j,hj⟩ := exists_ne i
    have bound := verts v i j
    simp only [if_neg hj.symm,add_zero] at bound
    have hv : (t v).vertex j ∈ T v := (Set.ext_iff.mp (t v).hull _).mpr
      (subset_convexHull ℝ _ (mem_range_self (f:=(t v).vertex) j))
    have h := coord_bounds b (cov ▸ (subset_iUnion T v hv)) i
    have h1 : (0:ℝ) ≤ (a i v : ℝ) := bound ▸ mul_nonneg (Nat.cast_nonneg D) h.1
    have h2 : (a i v : ℝ) ≤ (D:ℝ) := by rw [←bound]; exact mul_le_of_le_one_right (Nat.cast_nonneg D) h.2
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  let A (v : Fin n) (i : Fin 3) : Fin ((3^n).sqrt+1) :=
    ⟨(a i v).toNat,by have p := (bounds v i).1; have q := (bounds v i).2; omega⟩
  let code : RealLayoutCode n := ⟨⟨D,by omega⟩,fun v=>decide (0<w v),A⟩
  refine ⟨code,?_⟩
  funext v; ext y
  have cast (i : Fin 3) : ((A v i).val : ℝ) = (a i v : ℝ) := by
    change (((a i v).toNat : ℕ):ℝ) = (a i v:ℝ)
    exact_mod_cast Int.toNat_of_nonneg (bounds v i).1
  change ((∑ i,y i)=1 ∧ (if decide (0<w v)=true then _ else _)) ↔ _
  simp only [code,decide_eq_true_eq,cast]
  constructor
  · rintro ⟨sum,region⟩
    let x := Finset.univ.affineCombination ℝ b y
    have xy (i) : b.coord i x = y i := b.coord_apply_combination_of_mem (Finset.mem_univ _) sum
    refine ⟨x,(tileMem v x).mpr ?_,funext xy⟩
    simpa only [xy] using region
  · rintro ⟨x,member,rfl⟩
    exact ⟨b.sum_coord_apply_eq_one _,(tileMem v x).mp member⟩

/-- The catalog applies directly to arbitrary real-side perfect dissections,
with the outer triangle supplying the normalization. -/
theorem real_dissection_in_finite_catalog {n : ℕ} {L : ℝ} {S : Set Plane}
    {side : Fin n → ℝ} {T : Fin n → Set Plane}
    (outer : IsEquilateralTriangle L S) (shape : ∀ i, IsEquilateralTriangle (side i) (T i))
    (cover : (⋃ i,T i)=S) (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ v : Plane, T j≠(fun x=>x+v) '' T i) :
    ∃ b : AffineBasis (Fin 3) ℝ Plane, S=convexHull ℝ (range b) ∧
      (∀ i j : Fin 3, i≠j → dist (b i) (b j)=L) ∧
      (fun v => (fun x i => b.coord i x) '' T v) ∈ range (@decodeRealLayout n) := by
  obtain ⟨b,hb,dist⟩ := basis_geometry outer
  exact ⟨b,hb,dist,real_layout_mem_catalog b outer.1 dist shape (cover.trans hb) dis per⟩

/-- On a specified outer equilateral triangle there are only finitely many full
labeled tilings of each order, allowing arbitrary real side lengths. -/
theorem fixed_outer_real_tilings_finite (n : ℕ) {L : ℝ} {S : Set Plane}
    (outer : IsEquilateralTriangle L S) :
    {T : Fin n → Set Plane | ∃ side : Fin n → ℝ,
      (∀ v, IsEquilateralTriangle (side v) (T v)) ∧ (⋃ v,T v)=S ∧
      (∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j))) ∧
      (∀ i j, i≠j → ∀ u : Plane, T j≠(fun x=>x+u) '' T i)}.Finite := by
  classical
  obtain ⟨b,hb,dist⟩ := basis_geometry outer
  let coords := fun (x : Plane) (i : Fin 3) => b.coord i x
  let normalize (T : Fin n → Set Plane) := fun v => coords '' T v
  have cinj : Function.Injective coords := fun _ _ h => b.ext_elem (congrFun h)
  have inj : Function.Injective normalize := fun _ _ h => funext fun v =>
    Set.image_injective.mpr cinj (congrFun h v)
  apply ((finite_real_layout_catalog n).preimage inj.injOn).subset
  rintro T ⟨side,shape,cover,dis,per⟩
  exact real_layout_mem_catalog b outer.1 dist shape (cover.trans hb) dis per

/-- The least common multiple through the determinant bound for this tile count. -/
def realVertexDenominator (n : ℕ) := (Finset.Icc 1 (3^n).sqrt).lcm id

theorem realVertexDenominator_pos (n : ℕ) : 0 < realVertexDenominator n :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun k hk => by have h := (Finset.mem_Icc.mp hk).1; change k ≠ 0; omega))

/-- One grid works for all vertices of every real perfect tiling with `n` tiles.
Its denominator is the least common multiple through `floor(sqrt(3^n))`. -/
theorem uniform_real_vertex_grid {n : ℕ} {L : ℝ} {S : Set Plane}
    {side : Fin n → ℝ} {T : Fin n → Set Plane}
    (outer : IsEquilateralTriangle L S) (shape : ∀ i, IsEquilateralTriangle (side i) (T i))
    (cover : (⋃ i,T i)=S) (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ v : Plane, T j≠(fun x=>x+v) '' T i) :
    let H := realVertexDenominator n
    ∃ (b : AffineBasis (Fin 3) ℝ Plane) (V : Fin n → Fin 3 → Plane),
      S = convexHull ℝ (range b) ∧ (∀ i j : Fin 3, i≠j → dist (b i) (b j)=L) ∧
      (∀ v, T v=convexHull ℝ (range (V v))) ∧
      ∀ v i j, ∃ k : Fin (H+1), (H:ℝ)*b.coord i (V v j)=(k.val:ℝ) := by
  classical
  let H := realVertexDenominator n
  obtain ⟨b,hb,dist⟩ := basis_geometry outer
  have cov := cover.trans hb
  let t := physicalTiles b outer.1 dist shape cov dis
  obtain ⟨D,w,a,pos,cap,_,_,verts,_⟩ := integer_vertex_grid b shape cov dis per t
  have small : D ≤ (3^n).sqrt := Nat.le_sqrt.mpr (by simpa [pow_two] using cap)
  obtain ⟨q,fac⟩ : D ∣ H := Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨pos,small⟩)
  refine ⟨b,fun v => (t v).vertex,hb,dist,fun v => (t v).hull,?_⟩
  intro v i j
  let k : ℤ := (q:ℤ)*(a i v + if i=j then w v else 0)
  have eq : (H:ℝ)*b.coord i ((t v).vertex j) = (k:ℝ) := by
    rw [fac,Nat.cast_mul,mul_comm (D:ℝ),mul_assoc,verts]
    simp only [k,Int.cast_mul,Int.cast_natCast]
  have hv : (t v).vertex j ∈ T v := (Set.ext_iff.mp (t v).hull _).mpr
      (subset_convexHull ℝ _ (mem_range_self (f:=(t v).vertex) j))
  have h := coord_bounds b (cov ▸ (subset_iUnion T v hv)) i
  have h1 : 0 ≤ k := by exact_mod_cast (eq ▸ mul_nonneg (Nat.cast_nonneg H) h.1 : (0:ℝ)≤(k:ℝ))
  have h2 : k ≤ (H:ℤ) := by
    have hh : (k:ℝ) ≤ (H:ℝ) := by rw [←eq]; exact mul_le_of_le_one_right (Nat.cast_nonneg H) h.2
    exact_mod_cast hh
  refine ⟨⟨k.toNat,by change k.toNat < H+1; omega⟩,eq.trans ?_⟩
  change (k:ℝ) = ((k.toNat:ℕ):ℝ)
  exact_mod_cast (Int.toNat_of_nonneg h1).symm

end TriLower

#print axioms TriLower.finite_real_layout_catalog
#print axioms TriLower.real_layout_catalog_card_le
#print axioms TriLower.real_layout_mem_catalog
#print axioms TriLower.real_dissection_in_finite_catalog
#print axioms TriLower.fixed_outer_real_tilings_finite
#print axioms TriLower.uniform_real_vertex_grid
