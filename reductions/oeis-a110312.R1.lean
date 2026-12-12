import OMAStatements.S_oeis_a110312

namespace OMA.R_oeis_a110312_R1
open OMA.S_oeis_a110312 Set Filter Topology
open scoped Classical

/-- Finite Hall obstruction for prescribed rigid motions. Distinct compositions
are counted as maps; crossings of the unknown piece boundaries do not have
to be supplied by the certificate. -/
theorem finite_matching {k : ℕ} (C : Fin k → Set P) (g : Fin k → P ≃ᵢ P)
    (A B : Set P) (closed : ∀ i, IsClosed (C i)) (hB : IsClosed B)
    (cover : (⋃ i,C i)=A) (target : ∀ i, g i '' C i⊆B)
    (separate : Pairwise fun i j => Disjoint (interior (g i '' C i)) (interior (g j '' C j)))
    (x : P) (F D : Finset (P ≃ᵢ P)) (inA : ∀ u∈F, u x∈interior A)
    (inD : ∀ u∈F, ∀ i, g i (u x)∈B → u.trans (g i)∈D) : F.card≤D.card := by
  classical
  have src : ∀ᶠ y in 𝓝 x, ∀ u : F, u.val y∈A := by
    apply Filter.eventually_all.mpr; intro u
    exact (u.val.continuous.tendsto x).eventually (mem_interior_iff_mem_nhds.mp (inA u u.property))
  have dst : ∀ᶠ y in 𝓝 x, ∀ u : F, ∀ i, g i (u.val y)∈B → g i (u.val x)∈B := by
    apply Filter.eventually_all.mpr; intro u
    apply Filter.eventually_all.mpr; intro i
    by_cases h : g i (u.val x)∈B
    · exact Filter.Eventually.of_forall (fun _ _ => h)
    · have h' := (hB.preimage ((g i).continuous.comp u.val.continuous)).isOpen_compl.mem_nhds h
      filter_upwards [h'] with z hz
      exact fun hf => (hz hf).elim
  let G (ij : F×Fin k) := (frontier (ij.1.val ⁻¹' C ij.2))ᶜ
  have dense : Dense (⋂ t,G t) := by
    apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
    intro t p
    rw [closure_compl,interior_frontier ((closed t.2).preimage t.1.val.continuous)]
    simp
  obtain ⟨y,hy,sy,dy⟩ := ((mem_closure_iff_frequently.mp (dense x)).and_eventually (src.and dst)).exists
  have choosePiece (u : F) : ∃ i, u.val y∈interior (C i) := by
    have hu := sy u
    rw [← cover,mem_iUnion] at hu
    obtain ⟨i,hi⟩ := hu
    refine ⟨i,?_⟩
    have away := mem_iInter.mp hy (u,i)
    have inside : y∈interior (u.val ⁻¹' C i) := by
      by_contra h; exact away ⟨subset_closure hi,h⟩
    change y∈u.val.toHomeomorph ⁻¹' interior (C i)
    rw [u.val.toHomeomorph.preimage_interior]; exact inside
  choose i hi using choosePiece
  let T (u : F) := u.val.trans (g (i u))
  have owned (u : F) : T u y∈interior (g (i u) '' C (i u)) := by
    change T u y∈interior ((g (i u)).toHomeomorph '' C (i u))
    rw [← (g (i u)).toHomeomorph.image_interior]
    exact ⟨u.val y,hi u,rfl⟩
  have memD (u : F) : T u∈D := inD u u.property (i u) (dy u _ (target _ ⟨u.val y,interior_subset (hi u),rfl⟩))
  let put (u : F) : D := ⟨T u,memD u⟩
  have inj : Function.Injective put := by
    intro u v eq
    have maps : T u=T v := congrArg Subtype.val eq
    have same : i u=i v := by
      by_contra ne
      exact Set.disjoint_left.mp (separate ne) (owned u) (maps ▸ owned v)
    apply Subtype.ext; apply IsometryEquiv.ext
    intro z; apply (g (i u)).injective
    have ev := congrArg (fun h : P ≃ᵢ P => h z) maps
    simpa [T,same] using ev
  simpa using Fintype.card_le_of_injective put inj

theorem piece_closed {S : Set P} (h : IsPolygonalPiece S) : IsClosed S :=
  h.2.1 ▸ isClosed_closure

theorem target_closed (s : ℝ) : IsClosed (square s) := by
  have h (i : Fin 2) : Continuous (fun p:P => p i) := by fun_prop
  exact (isClosed_le continuous_const (h 0)).inter ((isClosed_le (h 0) continuous_const).inter
    ((isClosed_le continuous_const (h 1)).inter (isClosed_le (h 1) continuous_const)))

theorem poly_closed (n : ℕ) : IsClosed (regularPolygon n) :=
  ((Set.finite_range _).isCompact_convexHull ℝ).isClosed

/-- Forward and reverse orbit tests for one and the same tuple of isometries. -/
theorem motions_pass {n k : ℕ} {s : ℝ} (h : DissectsInto (regularPolygon n) (square s) k) :
    let A := regularPolygon n
    let B := square s
    ∃ g : Fin k → P ≃ᵢ P, (∃ C : Fin k → Set P, (∀ j, IsPolygonalPiece (C j)) ∧
      (⋃ j,C j)=A ∧ (Pairwise fun j l => Disjoint (interior (C j)) (interior (C l))) ∧
      (⋃ j,g j '' C j)=B ∧ (Pairwise fun j l => Disjoint (interior (g j '' C j)) (interior (g l '' C l)))) ∧
      ∀ (b : Bool) (x : P) (F D : Finset (P ≃ᵢ P)),
      (∀ u∈F, u x∈interior (if b then B else A)) →
      (∀ u∈F, ∀ i, (if b then (g i).symm else g i) (u x)∈(if b then A else B) →
        u.trans (if b then (g i).symm else g i)∈D) → F.card≤D.card := by
  intro A B
  obtain ⟨C,g,poly,old,pold,new,pnew⟩ := h
  have back (i : Fin k) : (g i).symm '' (g i '' C i)=C i := by
    ext p; simp
  refine ⟨g,⟨C,poly,old,pold,new,pnew⟩,fun b x F D => ?_⟩
  cases b
  · exact finite_matching C g A B (fun i => piece_closed (poly i)) (target_closed s) old
      (fun i => by change _ ⊆ square s; rw [←new]; exact subset_iUnion (fun j => g j '' C j) i) pnew x F D
  · apply finite_matching (fun i => g i '' C i) (fun i => (g i).symm) B A
      (fun i => (g i).toHomeomorph.isClosedMap _ (piece_closed (poly i))) (poly_closed n) new
    · intro i; rw [back]; change C i ⊆ regularPolygon n; rw [←old]; exact subset_iUnion C i
    · simpa only [back] using pold

theorem positive_pieces {n k : ℕ} {s : ℝ} (hn : 0<n)
    (h : DissectsInto (regularPolygon n) (square s) k) : 0<k := by
  by_contra! h0
  have hk : k=0 := by omega
  subst k
  obtain ⟨C,g,_,eq,_⟩ := h
  have hem : regularPolygon n=∅ := by simpa using eq.symm
  have hv : vertex n 0∈regularPolygon n := subset_convexHull ℝ _ ⟨⟨0,hn⟩,rfl⟩
  simp [hem] at hv

theorem dist_sq (p q : P) : dist p q ^ 2=(p 0-q 0)^2+(p 1-q 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]; simp [Real.dist_eq,sq_abs]

theorem vertex_dist (n j : ℕ) : dist (vertex n j) 0=1 := by
  have hh := dist_sq (vertex n j) 0
  change dist (vertex n j) 0 ^ 2=(Real.cos _-0)^2+(Real.sin _-0)^2 at hh
  rw [sub_zero,sub_zero,Real.cos_sq_add_sin_sq] at hh
  nlinarith [dist_nonneg (x:=vertex n j) (y:=0)]

theorem distinct_vertices (n : ℕ) : Function.Injective (fun i : Fin n => vertex n i.val) := by
  intro i j h
  let ang (r : Fin n) : ℝ := 2*Real.pi*r.val/n
  have hn : (0:ℝ)<n := by exact_mod_cast i.pos
  have bound (r : Fin n) : ang r∈Set.Ico 0 (0+2*Real.pi) := by
    refine ⟨by dsimp [ang]; positivity,?_⟩
    rw [zero_add]; apply (div_lt_iff₀ hn).mpr
    exact mul_lt_mul_of_pos_left (by exact_mod_cast r.isLt) (by positivity)
  have hc : Real.cos (ang i)=Real.cos (ang j) := congrArg (fun p:P => p 0) h
  have hs : Real.sin (ang i)=Real.sin (ang j) := congrArg (fun p:P => p 1) h
  let : Fact (0<2*Real.pi) := ⟨by positivity⟩
  have ha := (AddCircle.coe_eq_coe_iff_of_mem_Ico (bound i) (bound j)).mp (Real.Angle.cos_sin_inj hc hs)
  have mult := (div_left_inj' hn.ne').mp ha
  have ev : (i.val:ℝ)=j.val := (mul_right_inj' (show (2*Real.pi)≠0 by positivity)).mp mult
  exact Fin.ext (by exact_mod_cast ev)

theorem endpoint_contact {x s a b R : ℝ} (hx : 0≤x) (hs : x ≤ s)
    (low : (0-a)^2+b≤R) (high : (s-a)^2+b≤R) (hit : (x-a)^2+b=R) : x=0 ∨ x=s := by
  by_contra! h
  have h1 : 0<x := lt_of_le_of_ne hx (Ne.symm h.1)
  have h2 : x<s := lt_of_le_of_ne hs h.2
  have same : (s-x)*(R-((0-a)^2+b))+x*(R-((s-a)^2+b)) = -s*x*(s-x) := by rw [← hit]; ring
  have pos := mul_pos (mul_pos (h1.trans h2) h1) (sub_pos.mpr h2)
  nlinarith only [same,pos,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr low),mul_nonneg hx (sub_nonneg.mpr high)]

/-- A square contained in a closed disk can touch its circle only at corners.
An isometric regular n-gon therefore cannot fill a square in one piece for n>4. -/
theorem one_piece_bound {n : ℕ} {s : ℝ} (hs : 0<s)
    (h : DissectsInto (regularPolygon n) (square s) 1) : n≤4 := by
  obtain ⟨C,g,_,hA,_,hB,_⟩ := h
  have union_one (f : Fin 1 → Set P) : (⋃ j,f j)=f 0 := by
    ext x; simp only [mem_iUnion]; constructor
    · rintro ⟨j,hj⟩; simpa only [Subsingleton.elim j 0] using hj
    · exact fun hx => ⟨0,hx⟩
  have im : g 0 '' regularPolygon n=square s := by rw [← hA,union_one,←hB,union_one]
  have disk : regularPolygon n⊆Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩; exact (vertex_dist n j).le
  let O := g 0 0
  have inside (p : P) (hp : p∈square s) : (p 0-O 0)^2+(p 1-O 1)^2≤1 := by
    rw [← im] at hp; obtain ⟨z,hz,rfl⟩ := hp
    rw [← dist_sq]; change dist (g 0 z) (g 0 0)^2≤1
    rw [(g 0).dist_eq]
    have := disk hz
    change dist z 0≤1 at this
    nlinarith [sq_nonneg (1-dist z 0),mul_nonneg (sub_nonneg.mpr this) (show 0≤1+dist z 0 by positivity)]
  let V (i : Fin n) := g 0 (vertex n i.val)
  have sqmem (i : Fin n) : V i∈square s := im ▸ ⟨vertex n i.val,subset_convexHull ℝ _ ⟨i,rfl⟩,rfl⟩
  have xy (i : Fin n) : ((V i) 0=0 ∨ (V i) 0=s) ∧ ((V i) 1=0 ∨ (V i) 1=s) := by
    obtain ⟨x0,xs,y0,ys⟩ := sqmem i
    have hit : ((V i 0)-O 0)^2+((V i 1)-O 1)^2=1 := by
      rw [← dist_sq]; change dist (g 0 _) (g 0 0)^2=1
      rw [(g 0).dist_eq,vertex_dist]; norm_num
    constructor
    · exact endpoint_contact x0 xs (inside !₂[0,V i 1] ⟨le_rfl,hs.le,y0,ys⟩)
        (inside !₂[s,V i 1] ⟨hs.le,le_rfl,y0,ys⟩) hit
    · apply endpoint_contact y0 ys (a:=O 1) (b:=(V i 0-O 0)^2) (R:=1)
      · rw [add_comm]; exact inside !₂[V i 0,0] ⟨x0,xs,le_rfl,hs.le⟩
      · rw [add_comm]; exact inside !₂[V i 0,s] ⟨x0,xs,hs.le,le_rfl⟩
      · linarith
  let code (i : Fin n) := (decide (V i 0=0),decide (V i 1=0))
  have inj : Function.Injective code := by
    intro i j e
    apply distinct_vertices n; apply (g 0).injective
    change V i=V j
    have same {a b : ℝ} (ha : a=0 ∨ a=s) (hb : b=0 ∨ b=s)
        (he : decide (a=0)=decide (b=0)) : a=b := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all
    ext t
    fin_cases t
    · exact same (xy i).1 (xy j).1 (congrArg Prod.fst e)
    · exact same (xy i).2 (xy j).2 (congrArg Prod.snd e)
  simpa using Fintype.card_le_of_injective code inj

theorem one_piece_size {n : ℕ} {s : ℝ} (hs : 0<s)
    (h : DissectsInto (regularPolygon n) (square s) 1) : n=4 := by
  apply Nat.le_antisymm (one_piece_bound hs h)
  obtain ⟨C,g,_,hA,_,hB,_⟩ := h
  have union_one (f : Fin 1 → Set P) : (⋃ j,f j)=f 0 := by
    ext x; simp only [mem_iUnion]; constructor
    · rintro ⟨j,hj⟩; simpa only [Subsingleton.elim j 0] using hj
    · exact fun hx => ⟨0,hx⟩
  have im : g 0 '' regularPolygon n=square s := by rw [← hA,union_one,←hB,union_one]
  let V (i : Fin n) := g 0 (vertex n i.val)
  have hull : convexHull ℝ (range V)=square s := by
    let f := (g 0).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    have eq := f.image_convexHull (range fun i : Fin n => vertex n i.val)
    rw [← range_comp] at eq
    exact eq.symm.trans im
  let code (b : Bool) : ℝ := if b then s else 0
  let corner (j : Bool×Bool) : P := !₂[code j.1,code j.2]
  let O : P := !₂[s/2,s/2]
  let r := dist (corner (false,false)) O
  have corner_d (j : Bool×Bool) : dist (corner j) O^2=s^2/2 := by
    rw [dist_sq]; rcases j with ⟨a,b⟩
    cases a <;> cases b <;> dsimp [corner,code,O] <;> ring
  have hr : r≠0 := by
    intro eq; have sq := corner_d (false,false)
    change r^2=s^2/2 at sq; rw [eq] at sq; nlinarith [sq_pos_of_pos hs]
  have sub : square s ⊆ Metric.closedBall O r := by
    intro x hx; obtain ⟨x0,xs,y0,ys⟩ := hx
    have rr := corner_d (false,false)
    change r^2=s^2/2 at rr
    have xx := dist_sq x O
    change dist x O^2=(x 0-s/2)^2+(x 1-s/2)^2 at xx
    change dist x O≤r
    have pos : 0≤r := dist_nonneg
    nlinarith [mul_nonneg x0 (sub_nonneg.mpr xs),mul_nonneg y0 (sub_nonneg.mpr ys)]
  have corners (j : Bool×Bool) : corner j ∈ range V := by
    apply extremePoints_convexHull_subset (𝕜:=ℝ)
    rw [hull]
    apply inter_extremePoints_subset_extremePoints_of_subset sub
    constructor
    · rcases j with ⟨a,b⟩; cases a <;> cases b <;> change _ ∧ _ ∧ _ ∧ _ <;>
        simp [corner,code,hs.le]
    · apply StrictConvexSpace.sphere_subset_extremePoints_closedBall O hr
      change dist (corner j) O=r
      have hh := corner_d j
      have rr := corner_d (false,false)
      change r^2=s^2/2 at rr
      have pos : 0≤r := dist_nonneg
      nlinarith [dist_nonneg (x:=corner j) (y:=O)]
  choose idx hit using corners
  have digit : Function.Injective code := by
    intro a b hab; cases a <;> cases b <;> simp_all [code,hs.ne']
  have inj : Function.Injective idx := by
    intro a b eq
    have e : corner a=corner b := (hit a).symm.trans ((congrArg V eq).trans (hit b))
    exact Prod.ext (digit (congrArg (fun p:P => p 0) e)) (digit (congrArg (fun p:P => p 1) e))
  simpa using Fintype.card_le_of_injective idx inj

open MeasureTheory

/-- Each triangle can lose at most a null set when replaced by its interior.
The argument also covers degenerate triangles in a finite presentation. -/
theorem piece_area {S : Set P} (h : IsPolygonalPiece S) :
    volume S = volume (interior S) := by
  obtain ⟨T, rfl⟩ := h.1
  let R (t : Fin 3 → P) := convexHull ℝ (range t)
  let N := ⋃ t : T, frontier (R t.val)
  have hn : volume N = 0 := by
    apply measure_iUnion_null
    exact fun t => (convex_convexHull ℝ (range t.val)).addHaar_frontier volume
  apply le_antisymm _ (measure_mono interior_subset)
  rw [← measure_sdiff_null hn]
  apply measure_mono
  rintro x ⟨hx, hxN⟩
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
  have hi : x ∈ interior (R t) := by
    by_contra ho
    exact hxN (mem_iUnion.mpr ⟨⟨t,ht⟩, subset_closure hxt, ho⟩)
  exact interior_mono (subset_iUnion₂_of_subset t ht Subset.rfl) hi

theorem motion_area (g : P ≃ᵢ P) (S : Set P) : volume (g '' S) = volume S := by
  have hp := g.symm.measurePreserving_euclideanHausdorffMeasure 2
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hp
  rw [show g '' S = g.symm ⁻¹' S by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change g.symm (g y) ∈ S
      simpa using hy
    · intro hx
      exact ⟨g.symm x, hx, g.apply_symm_apply x⟩]
  exact hp.measure_preimage_emb g.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding S

theorem union_area {k : ℕ} (C : Fin k → Set P)
    (hd : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j)))
    (hn : ∀ i, volume (C i) = volume (interior (C i))) :
    volume (⋃ i, C i) = ∑ i, volume (C i) := by
  apply le_antisymm (measure_iUnion_fintype_le _ _)
  calc
    _ = ∑ i, volume (interior (C i)) := Finset.sum_congr rfl fun i _ => hn i
    _ = volume (⋃ i, interior (C i)) := by
      rw [measure_iUnion hd (fun _ => isOpen_interior.measurableSet), tsum_fintype]
    _ ≤ _ := measure_mono (iUnion_mono fun _ => interior_subset)

/-- Invariance of area in the precise closed-piece model of the statement. -/
theorem dissection_area {A B : Set P} {k : ℕ} (h : DissectsInto A B k) :
    volume A = volume B := by
  obtain ⟨C,g,hp,rfl,hd,rfl,he⟩ := h
  have hi (i : Fin k) : volume (g i '' C i) = volume (interior (g i '' C i)) := by
    have eq : interior (g i '' C i) = g i '' interior (C i) :=
      ((g i).toHomeomorph.image_interior (C i)).symm
    rw [eq, motion_area, motion_area, piece_area (hp i)]
  rw [union_area C hd (fun i => piece_area (hp i)), union_area _ he hi]
  exact Finset.sum_congr rfl fun i _ => (motion_area (g i) _).symm

theorem coord_area (S : Set (ℝ × ℝ)) :
    volume ((fun p : P => (p 0,p 1)) ⁻¹' S) = (volume.prod volume) S := by
  let e : P ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    MeasurableEquiv.finTwoArrow
  have hp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  exact hp.measure_preimage_equiv S

theorem square_area {s : ℝ} (hs : 0 < s) : volume (square s) = ENNReal.ofReal (s^2) := by
  have eq : square s = (fun p : P => (p 0,p 1)) ⁻¹' (Icc 0 s ×ˢ Icc 0 s) := by
    ext x; simp [square, and_assoc]; tauto
  rw [eq, coord_area, Measure.prod_prod, Real.volume_Icc, sub_zero, pow_two,
    ENNReal.ofReal_mul hs.le]

theorem three_vertices :
    vertex 3 0 = !₂[(1:ℝ),0] ∧
    vertex 3 1 = !₂[(-1/2:ℝ),Real.sqrt 3/2] ∧
    vertex 3 2 = !₂[(-1/2:ℝ),-(Real.sqrt 3/2)] := by
  have hc : Real.cos (2 * Real.pi / 3) = -1/2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3/2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  norm_num [vertex, show 2 * Real.pi * 2 / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring,
    Real.sin_two_pi_sub, Real.cos_two_pi_sub, hc, hs]

/-- A rational outer trapezoid. Its open sloping edges miss all three vertices. -/
theorem triangle_area_bound : volume (regularPolygon 3) ≤ ENNReal.ofReal (69/50) := by
  let f (x : ℝ) := 3/5*x - 61/100
  let g (x : ℝ) := 61/100 - 3/5*x
  let I := Icc (-1/2 : ℝ) 1
  let T := (fun p : P => (p 0,p 1)) ⁻¹' regionBetween f g I
  have cT : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    change (-1/2 ≤ x 0 ∧ x 0 ≤ 1) ∧ f (x 0) < x 1 ∧ x 1 < g (x 0) at hx
    change (-1/2 ≤ y 0 ∧ y 0 ≤ 1) ∧ f (y 0) < y 1 ∧ y 1 < g (y 0) at hy
    obtain ⟨⟨x₁,x₂⟩,x₃,x₄⟩ := hx
    obtain ⟨⟨y₁,y₂⟩,y₃,y₄⟩ := hy
    let z := a • x + b • y
    change (-1/2 ≤ z 0 ∧ z 0 ≤ 1) ∧ f (z 0) < z 1 ∧ z 1 < g (z 0)
    have blend (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : 0 < a*u+b*v := by
      rcases ha.eq_or_lt with h|h
      · rw [← h, show b = 1 by linarith]; simpa
      · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)
    have l := blend _ _ (sub_pos.mpr x₃) (sub_pos.mpr y₃)
    have r := blend _ _ (sub_pos.mpr x₄) (sub_pos.mpr y₄)
    simp only [f,g,z,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at l r ⊢
    exact ⟨⟨by nlinarith [mul_le_mul_of_nonneg_left x₁ ha, mul_le_mul_of_nonneg_left y₁ hb],
      by nlinarith [mul_le_mul_of_nonneg_left x₂ ha, mul_le_mul_of_nonneg_left y₂ hb]⟩,
      by linarith, by linarith⟩
  have sub : regularPolygon 3 ⊆ T := by
    apply convexHull_min _ cT
    rintro _ ⟨i,rfl⟩
    obtain ⟨h0,h1,h2⟩ := three_vertices
    have hu : Real.sqrt 3 < 9/5 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    have hl := Real.sqrt_nonneg 3
    fin_cases i <;> norm_num [T, regionBetween, I, f, g, h0, h1, h2] <;> constructor <;> linarith
  have fi : IntegrableOn f I := (show Continuous f by unfold f; fun_prop).integrableOn_Icc
  have gi : IntegrableOn g I := (show Continuous g by unfold g; fun_prop).integrableOn_Icc
  have fg : ∀ x ∈ I, f x ≤ g x := by intro x hx; dsimp [f,g]; linarith [hx.2]
  refine (measure_mono sub).trans_eq ?_
  unfold T
  rw [coord_area, volume_regionBetween_eq_integral fi gi measurableSet_Icc fg]
  congr 1
  have eq : g - f = fun x => 61/50 - 6/5*x := by ext x; simp [f,g]; ring
  rw [eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1/2:ℝ) ≤ 1),
    intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun x : ℝ => 6/5*x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  norm_num

/-- A set of points farther apart than the diagonal forces distinct pieces. -/
theorem packing_bound {A : Set P} {k m : ℕ} {s : ℝ} (h : DissectsInto A (square s) k)
    (v : Fin m → P) (inside : ∀ i, v i ∈ A)
    (far : ∀ i j, i ≠ j → 2*s^2 < dist (v i) (v j)^2) : m ≤ k := by
  obtain ⟨C,g,_,hA,_,hB,_⟩ := h
  have assign (i : Fin m) : ∃ j, v i ∈ C j := by
    rw [← mem_iUnion, hA]; exact inside i
  choose c hc using assign
  have target (i : Fin m) : g (c i) (v i) ∈ square s := by
    rw [← hB]; exact mem_iUnion.mpr ⟨c i,v i,hc i,rfl⟩
  have bound {x y : ℝ} (hx : 0 ≤ x) (hxs : x ≤ s) (hy : 0 ≤ y) (hys : y ≤ s) :
      (x-y)^2 ≤ s^2 := by
    nlinarith [mul_nonneg (show 0 ≤ s-(x-y) by linarith) (show 0 ≤ s+(x-y) by linarith)]
  have inj : Function.Injective c := by
    intro i j he
    by_contra hn
    have H := far i j hn
    rw [← (g (c i)).dist_eq, dist_sq] at H
    have hj := target j
    rw [← he] at hj
    obtain ⟨a,b,d,e⟩ := target i
    obtain ⟨f,l,p,q⟩ := hj
    linarith [bound a b f l, bound d e p q]
  simpa using Fintype.card_le_of_injective c inj

/-- Two pieces cannot suffice even when either isometry reverses orientation. -/
theorem triangle_lower {k : ℕ} {s : ℝ} (hs : 0 < s)
    (h : DissectsInto (regularPolygon 3) (square s) k) : 3 ≤ k := by
  have ha := triangle_area_bound
  rw [dissection_area h, square_area hs] at ha
  have small : s^2 ≤ 69/50 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp ha
  apply packing_bound h (fun i : Fin 3 => vertex 3 i.val)
  · intro i; exact subset_convexHull ℝ _ ⟨i,rfl⟩
  intro i j hij
  obtain ⟨h0,h1,h2⟩ := three_vertices
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [dist_sq]
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
    (norm_num [h0,h1,h2]; nlinarith)


theorem square_convex (s : ℝ) : Convex ℝ (square s) := by
  have H (i : Fin 2) : IsLinearMap ℝ (fun x : P => x i) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  exact (convex_halfSpace_ge (H 0) 0).inter ((convex_halfSpace_le (H 0) s).inter
    ((convex_halfSpace_ge (H 1) 0).inter (convex_halfSpace_le (H 1) s)))

theorem square_outside (s : ℝ) : IsConnected (square s)ᶜ := by
  let L : Set P := {x | x 0 < 0}
  let U : Set P := {x | s < x 1}
  let R : Set P := {x | s < x 0}
  let D : Set P := {x | x 1 < 0}
  have H (i : Fin 2) : IsLinearMap ℝ (fun x : P => x i) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have lu : (L ∩ U).Nonempty :=
    ⟨!₂[-1,s+1],show (-1:ℝ) < 0 by norm_num,show s < s+1 by linarith⟩
  have rd : (R ∩ D).Nonempty :=
    ⟨!₂[s+1,-1],show s < s+1 by linarith,show (-1:ℝ) < 0 by norm_num⟩
  have both : ((L ∪ U) ∩ (R ∪ D)).Nonempty :=
    ⟨!₂[-1,-1], Or.inl (show (-1:ℝ) < 0 by norm_num), Or.inr (show (-1:ℝ) < 0 by norm_num)⟩
  have eq : (square s)ᶜ = (L ∪ U) ∪ (R ∪ D) := by
    ext x; simp [square,L,U,R,D]; grind
  rw [eq]
  exact IsConnected.union both
    (IsConnected.union lu ((convex_halfSpace_lt (H 0) 0).isConnected lu.left)
      ((convex_halfSpace_gt (H 1) s).isConnected lu.right))
    (IsConnected.union rd ((convex_halfSpace_gt (H 0) s).isConnected rd.left)
      ((convex_halfSpace_lt (H 1) 0).isConnected rd.right))

theorem square_triangles {s : ℝ} (hs : 0 < s) :
    let a : Fin 3 → P := ![!₂[0,0],!₂[s,0],!₂[0,s]]
    let b : Fin 3 → P := ![!₂[s,s],!₂[s,0],!₂[0,s]]
    square s = convexHull ℝ (range a) ∪ convexHull ℝ (range b) := by
  intro a b
  apply Subset.antisymm
  · intro p hp
    obtain ⟨hx,hxs,hy,hys⟩ := hp
    rcases le_total (p 0+p 1) s with h|h
    · left
      apply mem_convexHull_of_exists_fintype ![(s-p 0-p 1)/s,p 0/s,p 1/s] a
      · intro i; fin_cases i <;> norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> apply div_nonneg _ hs.le <;> linarith
      · simp [Fin.sum_univ_succ]; field_simp; ring
      · exact fun i => mem_range_self i
      · ext i; fin_cases i <;> simp [Fin.sum_univ_succ,a] <;> field_simp
    · right
      apply mem_convexHull_of_exists_fintype ![(p 0+p 1-s)/s,(s-p 1)/s,(s-p 0)/s] b
      · intro i; fin_cases i <;> norm_num only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] <;> apply div_nonneg _ hs.le <;> linarith
      · simp [Fin.sum_univ_succ]; field_simp; ring
      · exact fun i => mem_range_self i
      · ext i; fin_cases i <;> simp [Fin.sum_univ_succ,b] <;> field_simp <;> ring
  · apply union_subset <;> apply convexHull_min _ (square_convex s) <;>
      rintro _ ⟨i,rfl⟩ <;> fin_cases i <;> simp [a,b,square,hs.le]

theorem square_piece {s : ℝ} (hs : 0 < s) : IsPolygonalPiece (square s) := by
  have cont (i : Fin 2) : Continuous (fun p:P => p i) := by fun_prop
  have hin : (interior (square s)).Nonempty := by
    let V : Set P := {p | 0 < p 0 ∧ p 0 < s ∧ 0 < p 1 ∧ p 1 < s}
    have ho : IsOpen V := (isOpen_lt continuous_const (cont 0)).inter
      ((isOpen_lt (cont 0) continuous_const).inter
        ((isOpen_lt continuous_const (cont 1)).inter (isOpen_lt (cont 1) continuous_const)))
    have hh : V ⊆ square s := fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩
    have mid : 0 < s/2 := by linarith
    have mid' : s/2 < s := by linarith
    exact ⟨!₂[s/2,s/2], interior_maximal hh ho ⟨mid,mid',mid,mid'⟩⟩
  refine ⟨?_, ((square_convex s).closure_interior_eq_closure_of_nonempty_interior hin).trans
    (target_closed s).closure_eq, (square_convex s).interior.isConnected hin, square_outside s⟩
  let a : Fin 3 → P := ![!₂[0,0],!₂[s,0],!₂[0,s]]
  let b : Fin 3 → P := ![!₂[s,s],!₂[s,0],!₂[0,s]]
  refine ⟨{a,b}, ?_⟩
  simpa only [Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
    iUnion_iUnion_eq_left] using (square_triangles hs)

theorem image_piece {A : Set P} (g : P ≃ᵢ P) (h : IsPolygonalPiece A) :
    IsPolygonalPiece (g '' A) := by
  obtain ⟨⟨T,ht⟩,hr,hi,hc⟩ := h
  have int : interior (g '' A) = g '' interior A := (g.toHomeomorph.image_interior _).symm
  refine ⟨?_,?_,?_,?_⟩
  · let f := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    refine ⟨T.image (fun t => g ∘ t), ?_⟩
    rw [ht, image_iUnion]
    simp only [image_iUnion]
    have eq (t : Fin 3 → P) : g '' convexHull ℝ (range t) = convexHull ℝ (range (g ∘ t)) := by
      rw [range_comp]
      exact f.image_convexHull (range t)
    simp only [eq]
    ext x
    constructor
    · intro hx
      obtain ⟨t,ht',hx'⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨g ∘ t,Finset.mem_image.mpr ⟨t,ht',rfl⟩,hx'⟩
    · intro hx
      obtain ⟨u,hu,hx'⟩ := mem_iUnion₂.mp hx
      obtain ⟨t,ht',rfl⟩ := Finset.mem_image.mp hu
      exact mem_iUnion₂.mpr ⟨t,ht',hx'⟩
  · rw [int]
    exact (g.toHomeomorph.image_closure _).symm.trans (congrArg (fun S => g '' S) hr)
  · rw [int]; exact hi.image _ g.continuous.continuousOn
  · rw [← image_compl_eq g.bijective]
    exact hc.image _ g.continuous.continuousOn

theorem four_motion : ∃ (s : ℝ) (g : P ≃ᵢ P), 0 < s ∧ g '' regularPolygon 4 = square s := by
  let t := Real.sqrt 2 / 2
  have ht : 0 < t := by unfold t; positivity
  have h2 : t^2 = 1/2 := by unfold t; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  let s := 2*t
  have hs : 0 < s := by dsimp [s]; positivity
  let f (p : P) : P := !₂[(1+p 0-p 1)*t,(1+p 0+p 1)*t]
  let r (q : P) : P := !₂[(q 0+q 1)*t-1,(q 1-q 0)*t]
  have lf : Function.LeftInverse r f := by
    intro p; ext i; fin_cases i <;> simp [r,f] <;> ring_nf <;> rw [h2] <;> ring
  have rf : Function.RightInverse r f := by
    intro p; ext i; fin_cases i <;> simp [r,f] <;> ring_nf <;> rw [h2] <;> ring
  have iso : Isometry f := by
    apply Isometry.of_dist_eq
    intro p q
    have H : dist (f p) (f q)^2 = dist p q ^ 2 := by
      rw [dist_sq,dist_sq]; simp [f]; ring_nf; rw [h2]; ring
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp H
  let g : P ≃ᵢ P := ⟨⟨f,r,lf,rf⟩,iso⟩
  refine ⟨s,g,hs,?_⟩
  let V (i : Fin 4) := g (vertex 4 i.val)
  have he : g '' regularPolygon 4 = convexHull ℝ (range V) := by
    let F := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    have eq := F.image_convexHull (range fun i : Fin 4 => vertex 4 i.val)
    rw [← range_comp] at eq
    exact eq
  have vv : V = ![!₂[s,s],!₂[0,s],!₂[0,0],!₂[s,0]] := by
    have h1 : 2*Real.pi/4 = Real.pi/2 := by ring
    have h2' : 2*Real.pi*2/4 = Real.pi := by ring
    have h3 : 2*Real.pi*3/4 = 2*Real.pi - Real.pi/2 := by ring
    funext i
    change f (vertex 4 i.val) = _
    fin_cases i <;> ext j <;> fin_cases j <;>
      norm_num [vertex,f,s,h1,h2',h3,Real.cos_two_pi_sub,Real.sin_two_pi_sub]
  rw [he]
  apply Subset.antisymm
  · apply convexHull_min _ (square_convex s)
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> simp [vv,square,hs.le]
  · have c0 : !₂[s,s] ∈ range V := ⟨0, by simp [vv]⟩
    have c1 : !₂[0,s] ∈ range V := ⟨1, by simp [vv]⟩
    have c2 : !₂[(0:ℝ),0] ∈ range V := ⟨2, by simp [vv]⟩
    have c3 : !₂[s,0] ∈ range V := ⟨3, by simp [vv]⟩
    rw [square_triangles hs]
    apply union_subset <;> apply convexHull_mono <;> rintro _ ⟨i,rfl⟩ <;> fin_cases i <;>
      first | exact c0 | exact c1 | exact c2 | exact c3

theorem four_exists : ∃ s : ℝ, 0 < s ∧ DissectsInto (regularPolygon 4) (square s) 1 := by
  obtain ⟨s,g,hs,he⟩ := four_motion
  have hp := image_piece g.symm (square_piece hs)
  rw [← he] at hp
  have back : g.symm '' (g '' regularPolygon 4) = regularPolygon 4 := by ext x; simp
  rw [back] at hp
  refine ⟨s,hs,(fun _ => regularPolygon 4),(fun _ => g),fun _ => hp,Set.iUnion_const (ι := Fin 1) _,
    fun i j h => (h (Subsingleton.elim i j)).elim,(Set.iUnion_const (ι := Fin 1) _).trans he,
    fun i j h => (h (Subsingleton.elim i j)).elim⟩

theorem four_value : a 4 = 1 := by
  let S := {k : ℕ | ∃ s : ℝ, 0 < s ∧ DissectsInto (regularPolygon 4) (square s) k}
  have known : 1 ∈ S := four_exists
  change sInf S = 1
  apply Nat.le_antisymm (Nat.sInf_le known)
  obtain ⟨s,_,h⟩ := show sInf S ∈ S from Nat.sInf_mem ⟨_,known⟩
  exact positive_pieces (by decide) h


/-- For n ≥ 5 the two incident edges at a vertex form an obtuse angle.
The squared-distance formulation does not choose an orientation. -/
theorem vertex_obtuse {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    ∃ p ∈ regularPolygon n, ∃ q ∈ regularPolygon n,
      dist (vertex n i.val) p ^ 2 + dist (vertex n i.val) q ^ 2 < dist p q ^ 2 := by
  let d := 2 * Real.pi / n
  let a := 2 * Real.pi * i.val / n
  let u (b : ℝ) : P := !₂[Real.cos b,Real.sin b]
  have nn : (5:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have pd : 0 < d := by unfold d; positivity
  have hd : d < Real.pi/2 := by
    apply (div_lt_iff₀ pos).mpr
    nlinarith [Real.pi_pos]
  have hc : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith,hd⟩
  have hl : Real.cos d < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨pd.le,by linarith⟩ pd
  have mem (j : ℕ) (hj : j < n) : u (2 * Real.pi * j / n) ∈ regularPolygon n :=
    subset_convexHull ℝ _ ⟨⟨j,hj⟩,rfl⟩
  have period (b : ℝ) : u (b + 2 * Real.pi) = u b := by simp [u]
  have prev : u (a-d) ∈ regularPolygon n := by
    by_cases hz : i.val = 0
    · rw [← period, show a-d+2*Real.pi = 2*Real.pi*((n-1 : ℕ):ℝ)/n by
        dsimp [a,d]; rw [hz,Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; field_simp; ring]
      exact mem _ (by omega)
    · rw [show a-d = 2*Real.pi*((i.val-1 : ℕ):ℝ)/n by
        dsimp [a,d]; rw [Nat.cast_sub (by omega : 1 ≤ i.val)]; push_cast; ring]
      exact mem _ (by omega)
  have nextmem : u (a+d) ∈ regularPolygon n := by
    by_cases hz : i.val+1 = n
    · rw [show a+d = 0+2*Real.pi by
        have hcast : (i.val:ℝ)+1 = n := by exact_mod_cast hz
        dsimp [a,d]; field_simp; rw [← hcast]; ring, period]
      simpa using mem 0 (by omega)
    · rw [show a+d = 2*Real.pi*((i.val+1 : ℕ):ℝ)/n by dsimp [a,d]; push_cast; ring]
      exact mem _ (by omega)
  have chord (x y : ℝ) : dist (u x) (u y)^2 = 2 - 2*Real.cos (x-y) := by
    rw [dist_sq,Real.cos_sub]
    change (Real.cos x - Real.cos y)^2 + (Real.sin x - Real.sin y)^2 = _
    nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]
  refine ⟨_,prev,_,nextmem,?_⟩
  change dist (u a) (u (a-d))^2 + dist (u a) (u (a+d))^2 < dist (u (a-d)) (u (a+d))^2
  rw [chord,chord,chord,show a-(a-d)=d by ring, show a-(a+d)= -d by ring,
    show a-d-(a+d)= -(2*d) by ring,Real.cos_neg,Real.cos_neg,Real.cos_two_mul]
  nlinarith [mul_pos hc (sub_pos.mpr hl)]

theorem square_corner_acute {s : ℝ} {v p q : P}
    (hv : (v 0 = 0 ∨ v 0 = s) ∧ (v 1 = 0 ∨ v 1 = s))
    (hp : p ∈ square s) (hq : q ∈ square s) :
    dist p q ^ 2 ≤ dist v p ^ 2 + dist v q ^ 2 := by
  have coord {x y z : ℝ} (h : x=0 ∨ x=s) (a : 0 ≤ y) (b : y ≤ s) (c : 0 ≤ z) (d : z ≤ s) :
      (y-z)^2 ≤ (x-y)^2 + (x-z)^2 := by
    rcases h with rfl|rfl
    · nlinarith [mul_nonneg a c]
    · nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr d)]
  rw [dist_sq,dist_sq,dist_sq]
  obtain ⟨a,b,c,d⟩ := hp
  obtain ⟨e,f,g,h⟩ := hq
  linarith [coord hv.1 a b e f,coord hv.2 c d g h]

theorem local_obtuse {A : Set P} (ha : Convex ℝ A) {v p q : P}
    (hv : v ∈ A) (hp : p ∈ A) (hq : q ∈ A)
    (hlt : dist v p ^ 2 + dist v q ^ 2 < dist p q ^ 2)
    {U : Set P} (hu : U ∈ 𝓝 v) :
    ∃ x ∈ A ∩ U, ∃ y ∈ A ∩ U, dist v x ^ 2 + dist v y ^ 2 < dist x y ^ 2 := by
  let f (z : P) (t : ℝ) := (1-t) • v + t • z
  have small (z : P) : ∀ᶠ t in 𝓝[>] (0:ℝ), f z t ∈ U := by
    have hc : Continuous (f z) := by unfold f; fun_prop
    have lim : Tendsto (f z) (𝓝[>] 0) (𝓝 v) := by
      simpa [f] using (hc.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
    exact lim.eventually hu
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨t,⟨ht,ht'⟩,hx,hy⟩ := (hh.and ((small p).and (small q))).exists
  have sub (z : P) (hz : z ∈ A) : f z t ∈ A :=
    ha hv hz (sub_nonneg.mpr ht'.le) ht.le (by ring)
  refine ⟨_,⟨sub p hp,hx⟩,_,⟨sub q hq,hy⟩,?_⟩
  have scale (x y : P) : dist (f x t) (f y t) = t*dist x y := by
    unfold f
    rw [dist_add_left,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ht,dist_eq_norm]
  have hfix : f v t = v := by unfold f; rw [← add_smul,sub_add_cancel,one_smul]
  have atv (z : P) : dist v (f z t) = t*dist v z := by simpa only [hfix] using scale v z
  rw [atv,atv,scale]
  nlinarith only [mul_lt_mul_of_pos_left hlt (sq_pos_of_pos ht)]


/-- If a linear functional attains its maximum at a vertex, compare it
with the two adjacent vertices in radial and tangential coordinates. -/
theorem support_radius {c d M N : ℝ} (hc : c < 1) (hcd : d^2+c^2=1)
    (hl : c*M - d*N ≤ M) (hr : c*M + d*N ≤ M) :
    0 ≤ M ∧ (1+c)*(M^2+N^2) ≤ 2*M^2 := by
  have hp : 0 < 1-c := by linarith
  constructor
  · exact nonneg_of_mul_nonneg_right (by nlinarith : 0 ≤ (1-c)*M) hp
  · have H := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [H, congrArg (fun x : ℝ => x*N^2) hcd]

theorem planar_support {A B x y u v r : ℝ}
    (huv : u^2+v^2=1) (hxy : x^2+y^2 ≤ r^2)
    (h0 : 0 ≤ A*u+B*v)
    (hh : (2*r^2)*((A*u+B*v)^2+(B*u-A*v)^2) ≤ 2*(A*u+B*v)^2) :
    A*x+B*y ≤ A*u+B*v := by
  have H : (A*u+B*v)^2+(B*u-A*v)^2=A^2+B^2 := by
    calc
      _ = (A^2+B^2)*(u^2+v^2) := by ring
      _ = _ := by rw [huv,mul_one]
  rw [H] at hh
  have hsq : (A*x+B*y)^2 ≤ (A*u+B*v)^2 := by
    nlinarith only [hh,sq_nonneg (A*y-B*x),mul_le_mul_of_nonneg_left hxy
      (show 0 ≤ A^2+B^2 by positivity)]
  nlinarith only [hsq,h0]

open Real in
theorem polygon_inball {n : ℕ} (hn : 5 ≤ n) :
    Metric.closedBall (0:P) (Real.cos (Real.pi / n)) ⊆ regularPolygon n := by
  intro x hx
  by_contra hout
  obtain ⟨f,w,hs,hxw⟩ := geometric_hahn_banach_closed_point
    (show Convex ℝ (regularPolygon n) from convex_convexHull ℝ _) (poly_closed n) hout
  have ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image _ (fun j : Fin n => f (vertex n j.val)) ne
  let d := 2 * Real.pi / n
  let a := 2 * Real.pi * i.val / n
  let u (b : ℝ) : P := !₂[Real.cos b,Real.sin b]
  have nn : (5:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have pd : 0 < d := by unfold d; positivity
  have hd : d < Real.pi/2 := by
    apply (div_lt_iff₀ pos).mpr
    nlinarith [Real.pi_pos]
  have hl : Real.cos d < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨pd.le,by linarith⟩ pd
  have mem (j : ℕ) (hj : j < n) : f (u (2 * Real.pi * j / n)) ≤ f (u a) :=
    hi ⟨j,hj⟩ (Finset.mem_univ _)
  have period (b : ℝ) : u (b + 2 * Real.pi) = u b := by simp [u]
  have prev : f (u (a-d)) ≤ f (u a) := by
    by_cases hz : i.val = 0
    · rw [← period, show a-d+2*Real.pi = 2*Real.pi*((n-1 : ℕ):ℝ)/n by
        dsimp [a,d]; rw [hz,Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; field_simp; ring]
      exact mem _ (by omega)
    · rw [show a-d = 2*Real.pi*((i.val-1 : ℕ):ℝ)/n by
        dsimp [a,d]; rw [Nat.cast_sub (by omega : 1 ≤ i.val)]; push_cast; ring]
      exact mem _ (by omega)
  have nextmem : f (u (a+d)) ≤ f (u a) := by
    by_cases hz : i.val+1 = n
    · rw [show a+d = 0+2*Real.pi by
        have hcast : (i.val:ℝ)+1 = n := by exact_mod_cast hz
        dsimp [a,d]; field_simp; rw [← hcast]; ring, period]
      simpa using mem 0 (by omega)
    · rw [show a+d = 2*Real.pi*((i.val+1 : ℕ):ℝ)/n by dsimp [a,d]; push_cast; ring]
      exact mem _ (by omega)
  let A := f !₂[1,0]
  let B := f !₂[0,1]
  have coords (y : P) : f y = A*y 0+B*y 1 := by
    have eq : y 0 • (!₂[(1:ℝ),0] : P) + y 1 • (!₂[(0:ℝ),1] : P) = y := by
      ext k; fin_cases k <;> simp
    calc
      f y = f (y 0 • (!₂[(1:ℝ),0] : P) + y 1 • (!₂[(0:ℝ),1] : P)) := by rw [eq]
      _ = _ := by rw [map_add,map_smul,map_smul]; change y 0*A+y 1*B = _; ring
  have angle (t : ℝ) : f (u t) = A*cos t+B*sin t := coords _
  rw [angle,angle,cos_sub,sin_sub] at prev
  rw [angle,angle,cos_add,sin_add] at nextmem
  have proj := support_radius (M:=A*cos a+B*sin a) (N:=B*cos a-A*sin a) hl
    (sin_sq_add_cos_sq d) (by linarith only [prev]) (by linarith only [nextmem])
  have eqd : 1 + cos d = 2 * cos (π/n)^2 := by
    rw [show d = 2*(π/n) by unfold d; ring, cos_two_mul]; ring
  rw [eqd] at proj
  have len : x 0^2+x 1^2 ≤ cos (π/n)^2 := by
    have dd : dist x 0 ≤ cos (π/n) := hx
    have h := pow_le_pow_left₀ dist_nonneg dd 2
    rw [dist_sq] at h; simpa using h
  have ub := planar_support (cos_sq_add_sin_sq a) len proj.1 proj.2
  have bad : f (u a) < f x := (hs _ (subset_convexHull ℝ _ ⟨i,rfl⟩)).trans hxw
  rw [angle,coords x] at bad
  exact (not_lt_of_ge ub) bad

theorem polygon_side {n k : ℕ} {s : ℝ} (hn : 5 ≤ n) (hs : 0 < s)
    (h : DissectsInto (regularPolygon n) (square s) k) :
    2 < Real.pi * Real.cos (Real.pi / n)^2 ∧ Real.pi * Real.cos (Real.pi / n)^2 ≤ s^2 := by
  have nn : (5:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have hcos : 4/5 < Real.cos (Real.pi/n) := by
    have h5 : 4/5 < Real.cos (Real.pi/5) := by
      rw [Real.cos_pi_div_five]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤5), Real.sqrt_nonneg 5]
    refine h5.trans_le (Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) ?_)
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) nn
  constructor
  · have hh : (4/5:ℝ)^2 < Real.cos (Real.pi/n)^2 := by nlinarith
    nlinarith only [mul_lt_mul_of_pos_left hh Real.pi_pos, Real.pi_gt_d2]
  · have m := measure_mono (μ:=volume) (polygon_inball hn)
    rw [dissection_area h,square_area hs,EuclideanSpace.volume_closedBall] at m
    have cp : 0 ≤ Real.cos (Real.pi/n) := by linarith
    rw [Fintype.card_fin, ← ENNReal.ofReal_pow cp, ← ENNReal.ofReal_mul (sq_nonneg _),
      Real.sq_sqrt Real.pi_pos.le] at m
    norm_num at m
    rw [mul_comm]
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg s)).mp m


theorem centers_apart {n k : ℕ} {s : ℝ} (hn : 5 ≤ n) (hs : 0 < s)
    (g : Fin k → P ≃ᵢ P)
    (shape : ∃ C : Fin k → Set P, (∀ j, IsPolygonalPiece (C j)) ∧
      (⋃ j,C j)=regularPolygon n ∧
      (Pairwise fun j l => Disjoint (interior (C j)) (interior (C l))) ∧
      (⋃ j,g j '' C j)=square s ∧
      (Pairwise fun j l => Disjoint (interior (g j '' C j)) (interior (g l '' C l)))) :
    ∃ i j, i ≠ j ∧ 0 < Real.sqrt 2*s-2 ∧ Real.sqrt 2*s-2 ≤ dist (g i 0) (g j 0) := by
  obtain ⟨C,hC,hA,hD,hB,hE⟩ := shape
  obtain ⟨lo,hi⟩ := polygon_side hn hs (k:=k) ⟨C,g,hC,hA,hD,hB,hE⟩
  have side : 2 < s^2 := lo.trans_le hi
  have disk : regularPolygon n ⊆ Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩; exact (vertex_dist n j).le
  have cover (p : P) (hp : p ∈ square s) : ∃ j, dist p (g j 0) ≤ 1 := by
    rw [← hB] at hp
    obtain ⟨j,z,hz,rfl⟩ := mem_iUnion.mp hp
    refine ⟨j,?_⟩
    rw [(g j).dist_eq]
    exact disk (by rw [← hA]; exact mem_iUnion.mpr ⟨j,hz⟩)
  let a : P := !₂[0,0]
  let b : P := !₂[s,s]
  obtain ⟨i,hi'⟩ := cover a ⟨le_rfl,hs.le,le_rfl,hs.le⟩
  obtain ⟨j,hj'⟩ := cover b ⟨hs.le,le_rfl,hs.le,le_rfl⟩
  have eq : dist a b = Real.sqrt 2 * s := by
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [dist_sq,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    change (0-s)^2+(0-s)^2=2*s^2
    ring
  have pos : 0 < Real.sqrt 2*s-2 := by
    have e : (Real.sqrt 2*s)^2 = 2*s^2 := by
      rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [show 0 ≤ Real.sqrt 2*s by positivity]
  have sep : Real.sqrt 2*s-2 ≤ dist (g i 0) (g j 0) := by
    linarith [dist_triangle a (g i 0) b, dist_triangle_right (g i 0) b (g j 0)]
  refine ⟨i,j,?_,pos,sep⟩
  rintro rfl
  rw [dist_self] at sep
  exact (not_lt_of_ge sep) pos


/-- Covering the square by two images of subsets of the unit disk forces
5 s² ≤ 16. Five square points otherwise form an odd cycle of distances > 2. -/
theorem two_piece_side {n : ℕ} {s : ℝ} (hs : 0 < s)
    (h : DissectsInto (regularPolygon n) (square s) 2) : 5*s^2 ≤ 16 := by
  obtain ⟨C,g,_,hA,_,hB,_⟩ := h
  have disk : regularPolygon n ⊆ Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩; exact (vertex_dist n j).le
  have cov (p : P) (hp : p ∈ square s) : ∃ i : Fin 2, dist p (g i 0) ≤ 1 := by
    rw [← hB] at hp
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hp
    refine ⟨i, ?_⟩
    rw [(g i).dist_eq]
    exact disk (by rw [← hA]; exact mem_iUnion.mpr ⟨i,hz⟩)
  have diff {p q : P} {i j : Fin 2} (hp : dist p (g i 0) ≤ 1)
      (hq : dist q (g j 0) ≤ 1) (far : dist p q ^ 2 > 4) : i ≠ j := by
    rintro rfl
    have hu := dist_triangle_right p q (g i 0)
    have h' : dist p q ≤ 2 := by linarith
    nlinarith [dist_nonneg (x := p) (y := q)]
  by_contra! big
  obtain ⟨a,ha⟩ := cov !₂[0,0] ⟨le_rfl,hs.le,le_rfl,hs.le⟩
  obtain ⟨b,hb⟩ := cov !₂[s,s] ⟨hs.le,le_rfl,hs.le,le_rfl⟩
  obtain ⟨c,hc⟩ := cov !₂[0,s/2] ⟨le_rfl,hs.le,show 0 ≤ s/2 by linarith,show s/2 ≤ s by linarith⟩
  obtain ⟨d,hd⟩ := cov !₂[s,0] ⟨hs.le,le_rfl,le_rfl,hs.le⟩
  obtain ⟨e,he⟩ := cov !₂[s/2,s] ⟨show 0 ≤ s/2 by linarith,show s/2 ≤ s by linarith,hs.le,le_rfl⟩
  have ab := diff ha hb (by rw [dist_sq]; change (0-s)^2+(0-s)^2>4; nlinarith)
  have bc := diff hb hc (by rw [dist_sq]; change (s-0)^2+(s-s/2)^2>4; nlinarith)
  have cd := diff hc hd (by rw [dist_sq]; change (0-s)^2+(s/2-0)^2>4; nlinarith)
  have de := diff hd he (by rw [dist_sq]; change (s-s/2)^2+(0-s)^2>4; nlinarith)
  have ea := diff he ha (by rw [dist_sq]; change (s/2-0)^2+(s-0)^2>4; nlinarith)
  omega

/-- Thickening a nonempty proper subset of a cycle by one step strictly
increases its size. This gives a chord bound even at composite orders. -/
theorem cyclic_gap {n : ℕ} [NeZero n] (A : Finset (ZMod n)) (k : ℕ)
    (hk : 2*k ≤ n) (many : k < A.card) :
    ∃ i ∈ A, ∃ j ∈ A, j.val + k ≤ i.val ∧ i.val + k ≤ j.val + n := by
  by_contra! h
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  let B (d : ℕ) := Finset.univ.filter (fun x : ZMod n =>
    ∃ j ∈ A, ∃ t : ℕ, t ≤ d ∧ x = j + ((k+t:ℕ) : ZMod n))
  have hk0 : 0 < k := by
    have := h a ha a ha
    omega
  have dis (d : ℕ) (hd : d ≤ n-2*k) : Disjoint A (B d) := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hb
    obtain ⟨_,j,hj,t,ht,e⟩ := Finset.mem_filter.mp hb
    have step : (i-j).val = k+t := by
      rw [e,add_sub_cancel_left,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    rcases le_or_gt j.val i.val with he|he
    · rw [ZMod.val_sub he] at step
      specialize h i hi j hj
      omega
    · have hne : j - i ≠ 0 := sub_ne_zero.mpr (fun e => he.ne (congrArg ZMod.val e.symm))
      let : NeZero (j-i) := ⟨hne⟩
      rw [←neg_sub j i, ZMod.val_neg_of_ne_zero, ZMod.val_sub he.le] at step
      specialize h j hj i hi
      omega
  have first (d : ℕ) (j : ZMod n) (hj : j ∈ A) : j + (k:ZMod n) ∈ B d :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hj,0,Nat.zero_le _,rfl⟩
  have grows (d : ℕ) (hd : d ≤ n-2*k) : A.card + d ≤ (B d).card := by
    induction d with
    | zero =>
      rw [Nat.add_zero]
      exact Finset.card_le_card_of_injOn (fun j => j + (k : ZMod n))
        (fun j hj => first 0 j hj) (fun _ _ _ _ e => add_right_cancel e)
    | succ d ih =>
      have lt : B d ⊂ B (d+1) := by
        constructor
        · intro x hx
          obtain ⟨u,j,hj,t,ht,e⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨u,j,hj,t,by omega,e⟩
        · intro back
          have step (x : ZMod n) (hx : x ∈ B d) : x + 1 ∈ B d := by
            apply back
            obtain ⟨_,j,hj,t,ht,e⟩ := Finset.mem_filter.mp hx
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hj,t+1,by omega,?_⟩
            simp [e,add_assoc]
          have all (r : ℕ) : a + (k:ZMod n) + (r:ZMod n) ∈ B d := by
            induction r with
            | zero => simpa using first d a ha
            | succ r hr => simpa [add_assoc] using step _ hr
          have bad := all (-(k:ZMod n)).val
          rw [ZMod.natCast_zmod_val,add_neg_cancel_right] at bad
          exact Finset.disjoint_left.mp (dis d (by omega)) ha bad
      have := Finset.card_lt_card lt
      specialize ih (by omega)
      omega
  have bound := Finset.card_le_univ (A ∪ B (n-2*k))
  rw [Finset.card_union_of_disjoint (dis _ le_rfl),ZMod.card] at bound
  have := grows (n-2*k) le_rfl
  omega


/-- Two rational outer trapezoids, integrated in the vertical direction. -/
theorem hex_trapezoid (l r m : ℝ) (lr : l ≤ r)
    (fg : ∀ y ∈ Icc l r, m*y ≤ 1) :
    volume {p : P | p 1 ∈ Icc l r ∧ m*p 1 - 1.001 < p 0 ∧ p 0 < 1.001 - m*p 1} =
    ENNReal.ofReal ((r-l)*2.002 - 2*m*((r^2-l^2)/2)) := by
  let f (y : ℝ) := m*y - 1.001
  let g (y : ℝ) := 1.001 - m*y
  let S := regionBetween f g (Icc l r)
  have sw : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) (volume.prod volume)
      (volume.prod volume) := Measure.measurePreserving_swap
  change volume ((fun p : P => (p 0,p 1)) ⁻¹' ((MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) ⁻¹' S)) = _
  rw [coord_area, sw.measure_preimage_equiv]
  have fi : IntegrableOn f (Icc l r) := (show Continuous f by unfold f; fun_prop).integrableOn_Icc
  have gi : IntegrableOn g (Icc l r) := (show Continuous g by unfold g; fun_prop).integrableOn_Icc
  have ord : ∀ x ∈ Icc l r, f x ≤ g x := by intro x hx; dsimp [f,g]; linarith [fg x hx]
  unfold S
  rw [volume_regionBetween_eq_integral fi gi measurableSet_Icc ord]
  congr 1
  have eq : g - f = fun x => 2.002 - 2*m*x := by ext x; simp [f,g]; ring
  rw [eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le lr,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun x : ℝ => 2*m*x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]

open Real in
theorem hex_bounds (m : ℝ) (hm : -0.576 ≤ m) (hm' : m ≤ 0.576) :
    regularPolygon 6 ⊆ {p | (-0.867:ℝ) ≤ p 1 ∧ p 1 ≤ 0.867 ∧
      m*p 1 - 1.001 < p 0 ∧ p 0 < 1.001 - m*p 1} := by
  let T := {p : P | (-0.867:ℝ) ≤ p 1 ∧ p 1 ≤ 0.867 ∧
      m*p 1 - 1.001 < p 0 ∧ p 0 < 1.001 - m*p 1}
  have cT : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    obtain ⟨x₁,x₂,x₃,x₄⟩ := hx
    obtain ⟨y₁,y₂,y₃,y₄⟩ := hy
    have blend (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : 0 < a*u+b*v := by
      rcases ha.eq_or_lt with h|h
      · rw [← h, show b = 1 by linarith]; simpa
      · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)
    have l := blend _ _ (sub_pos.mpr x₃) (sub_pos.mpr y₃)
    have r := blend _ _ (sub_pos.mpr x₄) (sub_pos.mpr y₄)
    simp only [T, Set.mem_ofPred, PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left x₁ ha, mul_le_mul_of_nonneg_left y₁ hb],
      by linarith [mul_le_mul_of_nonneg_left x₂ ha, mul_le_mul_of_nonneg_left y₂ hb],
      by linarith only [l,hab], by linarith only [r,hab]⟩
  apply convexHull_min _ cT
  rintro _ ⟨i,rfl⟩
  have hu : Real.sqrt 3 < 1.734 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hl := Real.sqrt_nonneg 3
  have p := mul_le_mul_of_nonneg_right hm hl
  have q := mul_le_mul_of_nonneg_right hm' hl
  have a : 2*π*1/6 = π/3 := by ring
  have a' : 2*π/6 = π/3 := by ring
  have b : 2*π*2/6 = π-π/3 := by ring
  have c : 2*π*3/6 = π := by ring
  have d : 2*π*4/6 = π/3+π := by ring
  have e : 2*π*5/6 = 2*π-π/3 := by ring
  fin_cases i <;> norm_num [T,vertex,a,a',b,c,d,e,Real.cos_pi_sub,Real.sin_pi_sub,
    Real.cos_add_pi,Real.sin_add_pi,Real.sin_two_pi_sub,Real.cos_two_pi_sub,
    Real.cos_pi_div_three,Real.sin_pi_div_three] <;> repeat' first | constructor | linarith

theorem hex_side {s : ℝ} (hs : 0 < s) (h : DissectsInto (regularPolygon 6) (square s) 2) :
    s ≤ 1.618 := by
  let T (l r m : ℝ) := {p : P | p 1 ∈ Icc l r ∧ m*p 1 - 1.001 < p 0 ∧ p 0 < 1.001 - m*p 1}
  have sub : regularPolygon 6 ⊆ T (-0.867) 0 (-0.576) ∪ T 0 0.867 0.576 := by
    intro p hp
    rcases le_total (p 1) 0 with a|a
    · have h₁ := hex_bounds (-0.576) le_rfl (by norm_num) hp
      exact Or.inl ⟨⟨h₁.1,a⟩,h₁.2.2⟩
    · have h₁ := hex_bounds 0.576 (by norm_num) le_rfl hp
      exact Or.inr ⟨⟨a,h₁.2.1⟩,h₁.2.2⟩
  have le := (measure_mono (μ:=volume) sub).trans (measure_union_le _ _)
  unfold T at le
  rw [dissection_area h,square_area hs,hex_trapezoid _ _ _ (by norm_num)
    (by intro y hy; linarith [hy.1]),hex_trapezoid _ _ _ (by norm_num)
    (by intro y hy; linarith [hy.2]),← ENNReal.ofReal_add (by norm_num) (by norm_num)] at le
  rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)] at le
  nlinarith only [le]


open Real in
theorem distant_pair {n : ℕ} [NeZero n] (hn : 5 ≤ n) (A : Finset (ZMod n))
    (many : (n-1)/2 < A.card) :
    ∃ i ∈ A, ∃ j ∈ A, (n=6 ∧ 3 ≤ dist (vertex n i.val) (vertex n j.val)^2) ∨
      3.4 ≤ dist (vertex n i.val) (vertex n j.val)^2 := by
  let k := (n-1)/2
  have hk : 2*k ≤ n := by unfold k; omega
  obtain ⟨i,hi,j,hj,h1,h2⟩ := cyclic_gap A k hk many
  refine ⟨i,hi,j,hj,?_⟩
  have a : (j.val:ℝ) + k ≤ i.val := by exact_mod_cast h1
  have b : (i.val:ℝ) + k ≤ j.val + n := by exact_mod_cast h2
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  let t := 2*π*((i.val:ℝ)-j.val)/n
  have aux1 := mul_le_mul_of_nonneg_left a Real.pi_pos.le
  have aux2 := mul_le_mul_of_nonneg_left b Real.pi_pos.le
  have ang (v : ℝ) (mid : ((n:ℝ)-2*k)*π ≤ v*n) (vp : v ≤ π) :
      Real.cos v ≤ -Real.cos t := by
    have bd : |t-π| ≤ v := by
      apply abs_le.mpr
      constructor
      · apply (le_sub_iff_add_le).mpr
        exact (le_div_iff₀ np).mpr (by linarith only [mid,aux1])
      · apply (sub_le_iff_le_add).mpr
        exact (div_le_iff₀ np).mpr (by linarith only [mid,aux2])
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) vp bd
    rw [Real.cos_abs,Real.cos_sub_pi] at h
    exact h
  have chord : dist (vertex n i.val) (vertex n j.val)^2 = 2 - 2*Real.cos t := by
    rw [dist_sq, show t=2*π*i.val/n-2*π*j.val/n by unfold t; ring,Real.cos_sub]
    dsimp [vertex]
    linarith only [Real.cos_sq_add_sin_sq (2*π*i.val/n),Real.cos_sq_add_sin_sq (2*π*j.val/n)]
  by_cases six : n = 6
  · refine Or.inl ⟨six,?_⟩
    have le : (n:ℝ) ≤ 3*k := by exact_mod_cast (show n ≤ 3*k by unfold k; omega)
    have h := ang (π/3) (by linarith only [mul_le_mul_of_nonneg_left le Real.pi_pos.le])
      (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_three] at h
    linarith only [chord,h]
  · right
    have le : (3:ℝ)*n ≤ 8*k := by exact_mod_cast (show 3*n ≤ 8*k by unfold k; omega)
    have h := ang (π/4) (by linarith only [mul_le_mul_of_nonneg_left le Real.pi_pos.le])
      (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_four] at h
    have h2 : (1.4:ℝ) ≤ Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
    linarith only [chord,h,h2]


/-- If the disk covers both ends of a horizontal side, its circle below
the centre can meet the square only at those ends. -/
theorem lower_contact {s a b x y : ℝ} (x0 : 0 ≤ x) (xs : x ≤ s) (y0 : 0 ≤ y)
    (left : (0-a)^2+b^2 ≤ 1) (right : (s-a)^2+b^2 ≤ 1)
    (hit : (x-a)^2+(y-b)^2=1) (lower : y < b) : (x=0 ∨ x=s) ∧ y=0 := by
  have bound : (x-a)^2+b^2 ≤ 1 := by
    rcases le_total x (2*a) with le|le
    · nlinarith only [left,mul_nonneg x0 (sub_nonneg.mpr le)]
    · nlinarith only [right,mul_nonneg (sub_nonneg.mpr xs)
        (show 0 ≤ s+x-2*a by linarith)]
  have yz : y=0 := by
    by_contra h
    have pos := mul_pos (lt_of_le_of_ne y0 (Ne.symm h)) (show 0 < 2*b-y by linarith)
    nlinarith only [bound,hit,pos]
  refine ⟨endpoint_contact x0 xs left right ?_,yz⟩
  rw [yz] at hit
  linarith

/-- The extra row of two forced points raises the bottom of the
available circular arc by at least s - sqrt 2 above its center. -/
theorem arc_floor {x y a b s t : ℝ} (x0 : 0 ≤ x) (xs : x ≤ s) (up : b ≤ y)
    (left : (0-a)^2+b^2 ≤ 1) (right : (s-a)^2+b^2 ≤ 1)
    (left' : (0-a)^2+(t-b)^2 ≤ 1) (right' : (s-a)^2+(t-b)^2 ≤ 1)
    (hit : (x-a)^2+(y-b)^2=1) : t/2 ≤ y-b := by
  have aux (w : ℝ) (l : (0-a)^2+w^2 ≤ 1) (r : (s-a)^2+w^2 ≤ 1) : w ≤ y-b := by
    have bound : (x-a)^2+w^2 ≤ 1 := by
      rcases le_total x (2*a) with le|le
      · nlinarith only [l,mul_nonneg x0 (sub_nonneg.mpr le)]
      · nlinarith only [r,mul_nonneg (sub_nonneg.mpr xs)
          (show 0 ≤ s+x-2*a by linarith)]
    nlinarith only [bound,hit,up]
  linarith only [aux b left right,aux (t-b) left' right']

theorem short_arc {x y z w s D d : ℝ} (h : x^2+y^2=1) (k : z^2+w^2=1)
    (hy : s-Real.sqrt 2 ≤ y) (hw : s-Real.sqrt 2 ≤ w)
    (base : Real.sqrt 2 ≤ s) (ord : z ≤ x) (width : x-z ≤ s) (dd : 0 ≤ d)
    (gap : s^2+d^2 < D) (cap : 2*s - 2*(s-Real.sqrt 2)*d < D) :
    (x-z)^2+(y-w)^2 < D := by
  by_contra! far
  have high : d^2 < (y-w)^2 := by
    nlinarith only [far,gap,pow_le_pow_left₀ (sub_nonneg.mpr ord) width 2]
  rcases le_total y w with le|le
  · have dif : d ≤ w-y := by nlinarith only [high,dd,le]
    have px : x ≤ 1 := by nlinarith [sq_nonneg y]
    have prod := mul_le_mul hy dif dd (show 0 ≤ y by linarith)
    nlinarith only [h,k,far,cap,prod,width,mul_nonneg (sub_nonneg.mpr ord) (sub_nonneg.mpr px)]
  · have dif : d ≤ y-w := by nlinarith only [high,dd,le]
    have pz : -1 ≤ z := by nlinarith [sq_nonneg w]
    have prod := mul_le_mul hw dif dd (show 0 ≤ w by linarith)
    nlinarith only [h,k,far,cap,prod,width,mul_nonneg (sub_nonneg.mpr ord) (sub_nonneg.mpr pz)]

open Real in
theorem side_count {n : ℕ} [NeZero n] (hn : 5 ≤ n) (s t : ℝ) (hex : n = 6 → s ≤ 1.618)
    (A : Finset (ZMod n)) (X Y : ZMod n → ℝ) (a b : ℝ)
    (big : 2 < s^2) (hs : 0 < s) (cap : 5*s^2 ≤ 16)
    (inside : ∀ i ∈ A, 0 ≤ X i ∧ X i ≤ s ∧ 0 ≤ Y i ∧ Y i ≤ s)
    (radius : ∀ i ∈ A, (X i-a)^2+(Y i-b)^2=1)
    (metric : ∀ i j, dist (vertex n i.val) (vertex n j.val)^2=(X i-X j)^2+(Y i-Y j)^2)
    (left : (0-a)^2+b^2 ≤ 1) (right : (s-a)^2+b^2 ≤ 1)
    (left' : (0-a)^2+(t-b)^2 ≤ 1) (right' : (s-a)^2+(t-b)^2 ≤ 1)
    (te : t=2*(s-Real.sqrt 2))
    (avoid : ∀ i ∈ A, (X i=0 ∨ X i=s) → Y i=0 →
      0 < a → a < s → 0 < b → b < s → False) :
    A.card ≤ (n-1)/2 := by
  have up (i : ZMod n) (hi : i ∈ A) : b ≤ Y i := by
    by_contra! h
    obtain ⟨l,r,y,_⟩ := inside i hi
    have hh := lower_contact l r y left right (radius i hi) h
    have large : 1 < s := by nlinarith
    exact avoid i hi hh.1 hh.2 (by nlinarith [sq_nonneg b]) (by nlinarith [sq_nonneg b])
      (by linarith) (by nlinarith [sq_nonneg a])
  have floor (i : ZMod n) (hi : i ∈ A) : s-Real.sqrt 2 ≤ Y i-b := by
    have u := inside i hi
    have h := arc_floor u.1 u.2.1 (up i hi) left right left' right' (radius i hi)
    linarith only [h,te]
  have base : Real.sqrt 2 ≤ s := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have ub : Real.sqrt 2 ≤ 1.415 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have ordered (i : ZMod n) (hi : i ∈ A) (j : ZMod n) (hj : j ∈ A) (ord : X j ≤ X i)
      (D d : ℝ) (dd : 0 ≤ d) (gap : s^2+d^2 < D) (bound : 2*s - 2*(s-Real.sqrt 2)*d < D) :
      dist (vertex n i.val) (vertex n j.val)^2 < D := by
    have w : X i-a-(X j-a) ≤ s := by linarith only [(inside i hi).2.1,(inside j hj).1]
    have bd := short_arc (radius i hi) (radius j hj) (floor i hi) (floor j hj) base
      (sub_le_sub_right ord a) w dd gap bound
    rw [metric]; linarith only [bd]
  by_contra! h
  obtain ⟨i,hi,j,hj,d⟩ := distant_pair hn A h
  have small (D d : ℝ) (dd : 0 ≤ d) (gap : s^2+d^2 < D) (bound : 2*s - 2*(s-Real.sqrt 2)*d < D) :
      dist (vertex n i.val) (vertex n j.val)^2 < D := by
    rcases le_total (X j) (X i) with le|le
    · exact ordered i hi j hj le D d dd gap bound
    · rw [dist_comm]; exact ordered j hj i hi le D d dd gap bound
  rcases d with ⟨six,d⟩|d
  · have sh := hex six
    exact (not_lt_of_ge d) (small 3 0.6 (by norm_num) (by nlinarith only [hs,sh])
      (by linarith only [ub,sh]))
  · have sh : s ≤ 1.79 := by nlinarith only [cap]
    exact (not_lt_of_ge d) (small 3.4 0.4 (by norm_num) (by linarith only [cap])
      (by linarith only [ub,sh]))


theorem inner_square {p : P} {s : ℝ} (h : 0 < p 0 ∧ p 0 < s ∧ 0 < p 1 ∧ p 1 < s) :
    p ∈ interior (square s) := by
  let T := {x : P | 0 < x 0 ∧ x 0 < s ∧ 0 < x 1 ∧ x 1 < s}
  have c (i : Fin 2) : Continuous (fun x:P => x i) := by fun_prop
  have op : IsOpen T := (isOpen_lt continuous_const (c 0)).inter ((isOpen_lt (c 0) continuous_const).inter
    ((isOpen_lt continuous_const (c 1)).inter (isOpen_lt (c 1) continuous_const)))
  have sub : T ⊆ square s := fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩
  exact interior_maximal sub op h

/-- A vertex at a corner under both motions would be forced into both
pieces on a common open set, provided both transformed centers are interior. -/
theorem corner_collision {s : ℝ} (hs : 0 < s) (big : 2 < s^2)
    (C : Fin 2 → Set P) (g : Fin 2 → P ≃ᵢ P)
    (sep : Pairwise fun j l => Disjoint (interior (C j)) (interior (C l)))
    (hB : (⋃ j,g j '' C j) = square s)
    (cov : ∀ p ∈ square s, ∃ i : Fin 2, dist p (g i 0) ≤ 1)
    (disk : ∀ j, ∀ x ∈ C j, dist x 0 ≤ 1)
    (v : P) (hv : dist v 0 = 1)
    (corn : ∀ j, (g j v 0 = 0 ∨ g j v 0 = s) ∧ (g j v 1 = 0 ∨ g j v 1 = s))
    (cen : ∀ j, g j 0 ∈ interior (square s)) : False := by
  let T (j : Fin 2) := g j ⁻¹' square s
  have convex (j : Fin 2) : Convex ℝ (T j) :=
    (square_convex s).affine_preimage (g j).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  have inside (j : Fin 2) : (0:P) ∈ interior (T j) := by
    change (0:P) ∈ interior ((g j).toHomeomorph ⁻¹' square s)
    rw [← (g j).toHomeomorph.preimage_interior]
    exact cen j
  have close : v ∈ closure (interior (T 0 ∩ T 1)) := by
    have mem (j : Fin 2) : v ∈ T j := by
      have ⟨x,y⟩ := corn j
      change g j v ∈ square s
      rcases x with x|x <;> rcases y with y|y <;> simp [square,x,y,hs.le]
    have ne : (interior (T 0 ∩ T 1)).Nonempty := by
      rw [interior_inter]; exact ⟨0,inside 0,inside 1⟩
    rw [((convex 0).inter (convex 1)).closure_interior_eq_closure_of_nonempty_interior ne]
    exact subset_closure ⟨mem 0,mem 1⟩
  let U (j l : Fin 2) := {x : P | 1 < dist (g j x) (g l 0)}
  have op (j l : Fin 2) : IsOpen (U j l) :=
    isOpen_lt continuous_const ((g j).continuous.dist continuous_const)
  have excl (j l : Fin 2) (ne : j ≠ l) : v ∈ U j l := by
    let p := g j v
    let q : P := !₂[s-p 0,s-p 1]
    have ⟨x,y⟩ := corn j
    change p 0 = 0 ∨ p 0 = s at x
    change p 1 = 0 ∨ p 1 = s at y
    have hq : q ∈ square s := by
      rcases x with x|x <;> rcases y with y|y <;> simp [q,square,x,y,hs.le]
    have far : 4 < dist p q ^ 2 := by
      rw [dist_sq]
      change 4 < (p 0-(s-p 0))^2 + (p 1-(s-p 1))^2
      rcases x with x|x <;> rcases y with y|y <;> rw [x,y] <;> linarith
    obtain ⟨i,hi⟩ := cov q hq
    have miss : 1 < dist p (g i 0) := by
      by_contra! h
      have le : dist p q ≤ 2 := by linarith [dist_triangle_right p q (g i 0)]
      nlinarith [dist_nonneg (x:=p) (y:=q)]
    have diff : j ≠ i := by
      rintro rfl
      unfold p at miss; rw [(g j).dist_eq,hv] at miss; exact lt_irrefl _ miss
    rw [show l=i by omega]
    exact miss
  obtain ⟨x,⟨h0,h1⟩,hx⟩ := mem_closure_iff.mp close _ ((op 0 1).inter (op 1 0))
    ⟨excl 0 1 (by decide),excl 1 0 (by decide)⟩
  rw [interior_inter] at hx
  have own (j l : Fin 2) (ne : j ≠ l) (hu : x ∈ U j l) (ht : x ∈ interior (T j)) :
      x ∈ interior (C j) := by
    refine interior_maximal (t:=U j l ∩ interior (T j)) ?_ ((op j l).inter isOpen_interior) ⟨hu,ht⟩
    rintro z ⟨hz,hit⟩
    have mem : g j z ∈ square s := (show z ∈ T j from interior_subset hit)
    rw [← hB] at mem
    obtain ⟨i,y,hy,eq⟩ := mem_iUnion.mp mem
    by_cases e : i=j
    · subst i; exact (g j).injective eq ▸ hy
    · have hdist : 1 < dist (g j z) (g l 0) := hz
      rw [show l=i by omega,← eq,(g i).dist_eq] at hdist
      exact (not_lt_of_ge (disk i y hy) hdist).elim
  exact Set.disjoint_left.mp (sep (by decide : (0:Fin 2) ≠ 1))
    (own 0 1 (by decide) h0 hx.1) (own 1 0 (by decide) h1 hx.2)


/-- A two-piece obstruction for every n ≥ 5.
The argument uses arbitrary isometries, including reflections. -/
theorem no_two_large {n : ℕ} {s : ℝ} (hn : 5 ≤ n)
    (hs : 0 < s) (h : DissectsInto (regularPolygon n) (square s) 2) : False := by
  let : NeZero n := ⟨by omega⟩
  have cap := two_piece_side hs h
  obtain ⟨lo,hi⟩ := polygon_side hn hs h
  have big : 2 < s^2 := lo.trans_le hi
  have hex : n = 6 → s ≤ 1.618 := by
    rintro rfl; exact hex_side hs h
  obtain ⟨C,g,gp,hA,sep,hB,_⟩ := h
  have disk : regularPolygon n ⊆ Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩; exact (vertex_dist n j).le
  have cdisk (j : Fin 2) (x : P) (hx : x ∈ C j) : dist x 0 ≤ 1 :=
    disk (by rw [← hA]; exact mem_iUnion.mpr ⟨j,hx⟩)
  have cov (p : P) (hp : p ∈ square s) : ∃ i : Fin 2, dist p (g i 0) ≤ 1 := by
    rw [← hB] at hp
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hp
    refine ⟨i, ?_⟩
    rw [(g i).dist_eq]
    exact cdisk i z hz
  have put {j : Fin 2} {x : P} (hx : x ∈ C j) : g j x ∈ square s := by
    rw [← hB]; exact mem_iUnion.mpr ⟨j,x,hx,rfl⟩
  let V (i : ZMod n) := vertex n i.val
  let corner (p : P) := (p 0 = 0 ∨ p 0 = s) ∧ (p 1 = 0 ∨ p 1 = s)
  let A (j : Fin 2) := Finset.univ.filter (fun i : ZMod n =>
    g j (V i) ∈ square s ∧ ¬ (corner (g j (V i)) ∧ g j 0 ∈ interior (square s)))
  have both : (Finset.univ : Finset (ZMod n)) ⊆ A 0 ∪ A 1 := by
    intro i _
    by_contra miss
    have bad (j : Fin 2) (hj : g j (V i) ∈ square s) :
        corner (g j (V i)) ∧ g j 0 ∈ interior (square s) := by
      by_contra no
      have mem : i ∈ A j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,no⟩
      apply miss
      rw [Finset.mem_union]; fin_cases j
      · exact Or.inl mem
      · exact Or.inr mem
    have vi : V i ∈ regularPolygon n :=
      subset_convexHull ℝ _ ⟨⟨i.val,ZMod.val_lt i⟩,rfl⟩
    have all (j : Fin 2) : V i ∈ C j := by
      by_contra absent
      let l : Fin 2 := if j = 0 then 1 else 0
      have ne : j ≠ l := by unfold l; split <;> omega
      have nearby : regularPolygon n ∩ (C j)ᶜ ⊆ C l := by
        rintro x ⟨hx,hxj⟩
        rw [← hA] at hx
        obtain ⟨m,hm⟩ := mem_iUnion.mp hx
        have mj : m ≠ j := by rintro rfl; exact hxj hm
        rw [show l=m by omega]; exact hm
      have hit := (bad l (put (nearby ⟨vi,absent⟩))).1
      obtain ⟨p,hp,q,hq,hpq⟩ := vertex_obtuse hn ⟨i.val,ZMod.val_lt i⟩
      obtain ⟨x,hx,y,hy,lt⟩ := local_obtuse (convex_convexHull ℝ _) vi hp hq hpq
        ((piece_closed (gp j)).isOpen_compl.mem_nhds absent)
      have acute := square_corner_acute (v:=g l (V i)) hit (put (nearby hx)) (put (nearby hy))
      rw [(g l).dist_eq,(g l).dist_eq,(g l).dist_eq] at acute
      exact (not_lt_of_ge acute) lt
    exact corner_collision hs big C g sep hB cov cdisk (V i) (vertex_dist n i.val)
      (fun j => (bad j (put (all j))).1) (fun j => (bad j (put (all j))).2)
  have few (j : Fin 2) : (A j).card ≤ (n-1)/2 := by
    have inside (i : ZMod n) (hi : i ∈ A j) : g j (V i) ∈ square s := (Finset.mem_filter.mp hi).2.1
    have avoid (i : ZMod n) (hi : i ∈ A j) (c : corner (g j (V i))) (h : g j 0 ∈ interior (square s)) :
        False := (Finset.mem_filter.mp hi).2.2 ⟨c,h⟩
    obtain ⟨a,ha⟩ := cov !₂[0,0] ⟨le_rfl,hs.le,le_rfl,hs.le⟩
    obtain ⟨b,hb⟩ := cov !₂[s,0] ⟨hs.le,le_rfl,le_rfl,hs.le⟩
    obtain ⟨c,hc⟩ := cov !₂[0,s] ⟨le_rfl,hs.le,hs.le,le_rfl⟩
    obtain ⟨d,hd⟩ := cov !₂[s,s] ⟨hs.le,le_rfl,hs.le,le_rfl⟩
    have diff {p q : P} {i j : Fin 2} (hp : dist p (g i 0) ≤ 1)
        (hq : dist q (g j 0) ≤ 1) (far : dist p q ^ 2 > 4) : i ≠ j := by
      rintro rfl
      have hu := dist_triangle_right p q (g i 0)
      have h' : dist p q ≤ 2 := by linarith
      nlinarith [dist_nonneg (x := p) (y := q)]
    have ad := diff ha hd (by rw [dist_sq]; change (0-s)^2+(0-s)^2>4; nlinarith)
    have bc := diff hb hc (by rw [dist_sq]; change (s-0)^2+(0-s)^2>4; nlinarith)
    have side : (a=j ∧ b=j) ∨ (c=j ∧ d=j) ∨ (a=j ∧ c=j) ∨ (b=j ∧ d=j) := by omega
    have corn {x y : ℝ} (h : dist (!₂[x,y]:P) (g j 0) ≤ 1) :
        (x-g j 0 0)^2 + (y-g j 0 1)^2 ≤ 1 := by
      have hsq := pow_le_pow_left₀ dist_nonneg h 2
      rw [dist_sq,one_pow] at hsq
      exact hsq
    let t := 2*(s-Real.sqrt 2)
    have root := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have lt : Real.sqrt 2 < s := by nlinarith
    have ht : 0 ≤ t := by unfold t; linarith
    have ts : t ≤ s := by unfold t; nlinarith [Real.sqrt_nonneg 2]
    have strip : 4 < s^2+(s-t)^2 := by
      unfold t
      nlinarith only [root,sq_pos_of_pos (sub_pos.mpr lt)]
    have force {x y u v : ℝ} {l : Fin 2} (hx : 0 ≤ x) (hxs : x ≤ s) (hy : 0 ≤ y) (hys : y ≤ s)
        (hq : dist (!₂[u,v]:P) (g l 0) ≤ 1) (ne : j ≠ l) (far : 4 < (x-u)^2+(y-v)^2) :
        (x-g j 0 0)^2 + (y-g j 0 1)^2 ≤ 1 := by
      obtain ⟨m,hm⟩ := cov !₂[x,y] ⟨hx,hxs,hy,hys⟩
      have ml := diff hm hq (by rw [dist_sq]; exact far)
      rw [show m=j by omega] at hm
      exact corn hm
    let X (i : ZMod n) := g j (V i) 0
    let Y (i : ZMod n) := g j (V i) 1
    have rad (i : ZMod n) : (X i-g j 0 0)^2+(Y i-g j 0 1)^2=1 := by
      change (g j (V i) 0-g j 0 0)^2+(g j (V i) 1-g j 0 1)^2=1
      rw [← dist_sq,(g j).dist_eq]
      unfold V; rw [vertex_dist,one_pow]
    have mt (i k : ZMod n) : dist (V i) (V k)^2=(X i-X k)^2+(Y i-Y k)^2 := by
      rw [←(g j).dist_eq (V i) (V k),dist_sq]
    rcases side with ⟨rfl',rfl''⟩|⟨rfl',rfl''⟩|⟨rfl',rfl''⟩|⟨rfl',rfl''⟩
    · rw [rfl'] at ha; rw [rfl''] at hb
      have rowL := force le_rfl hs.le ht ts hd (by omega) (by linarith only [strip])
      have rowR := force hs.le le_rfl ht ts hc (by omega) (by linarith only [strip])
      refine side_count hn s t hex (A j) X Y (g j 0 0) (g j 0 1) big hs cap inside (fun i _ => rad i) mt
        (by linarith only [corn ha]) (by linarith only [corn hb])
        (by linarith only [rowL]) (by linarith only [rowR]) rfl ?_
      · intro i hi hx hy a₁ a₂ b₁ b₂
        exact avoid i hi ⟨hx,Or.inl hy⟩ (inner_square ⟨a₁,a₂,b₁,b₂⟩)
    · rw [rfl'] at hc; rw [rfl''] at hd
      have rowL := force le_rfl hs.le (sub_nonneg.mpr ts) (sub_le_self _ ht) hb (by omega) (by linarith only [strip])
      have rowR := force hs.le le_rfl (sub_nonneg.mpr ts) (sub_le_self _ ht) ha (by omega) (by linarith only [strip])
      refine side_count hn s t hex (A j) X (fun i => s-Y i) (g j 0 0) (s-g j 0 1) big hs cap ?_ ?_ ?_
        (by linarith only [corn hc]) (by linarith only [corn hd])
        (by linarith only [rowL]) (by linarith only [rowR]) rfl ?_
      · intro i hi; obtain ⟨x0,xs,y0,ys⟩ := inside i hi
        exact ⟨x0,xs,sub_nonneg.mpr ys,sub_le_self _ y0⟩
      · intro i _; linarith only [rad i]
      · intro i k; linarith only [mt i k]
      · intro i hi hx hy a₁ a₂ b₁ b₂
        have yy : Y i = s := by linarith
        exact avoid i hi ⟨hx,Or.inr yy⟩ (inner_square ⟨a₁,a₂,by linarith,by linarith⟩)
    · rw [rfl'] at ha; rw [rfl''] at hc
      have rowL := force ht ts le_rfl hs.le hd (by omega) (by linarith only [strip])
      have rowR := force ht ts hs.le le_rfl hb (by omega) (by linarith only [strip])
      refine side_count hn s t hex (A j) Y X (g j 0 1) (g j 0 0) big hs cap ?_ ?_ ?_
        (by linarith only [corn ha]) (by linarith only [corn hc])
        (by linarith only [rowL]) (by linarith only [rowR]) rfl ?_
      · intro i hi; obtain ⟨x0,xs,y0,ys⟩ := inside i hi; exact ⟨y0,ys,x0,xs⟩
      · intro i _; linarith only [rad i]
      · intro i k; linarith only [mt i k]
      · intro i hi hx hy a₁ a₂ b₁ b₂
        exact avoid i hi ⟨Or.inl hy,hx⟩ (inner_square ⟨b₁,b₂,a₁,a₂⟩)
    · rw [rfl'] at hb; rw [rfl''] at hd
      have rowL := force (sub_nonneg.mpr ts) (sub_le_self _ ht) le_rfl hs.le hc (by omega) (by linarith only [strip])
      have rowR := force (sub_nonneg.mpr ts) (sub_le_self _ ht) hs.le le_rfl ha (by omega) (by linarith only [strip])
      refine side_count hn s t hex (A j) Y (fun i => s-X i) (g j 0 1) (s-g j 0 0) big hs cap ?_ ?_ ?_
        (by linarith only [corn hb]) (by linarith only [corn hd])
        (by linarith only [rowL]) (by linarith only [rowR]) rfl ?_
      · intro i hi; obtain ⟨x0,xs,y0,ys⟩ := inside i hi
        exact ⟨y0,ys,sub_nonneg.mpr xs,sub_le_self _ x0⟩
      · intro i _; linarith only [rad i]
      · intro i k; linarith only [mt i k]
      · intro i hi hx hy a₁ a₂ b₁ b₂
        have xx : X i = s := by linarith
        exact avoid i hi ⟨Or.inr xx,hx⟩ (inner_square ⟨by linarith,by linarith,a₁,a₂⟩)
  have low := (Finset.card_le_card both).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ,ZMod.card] at low
  have ha := few 0
  have hb := few 1
  omega

/-- This lower bound is stated for actual dissections. No attainment
of the infimum is assumed for an empty set of piece counts. -/
theorem at_least_three {n k : ℕ} {s : ℝ} (hn : 3 ≤ n) (ne : n ≠ 4)
    (hs : 0 < s) (h : DissectsInto (regularPolygon n) (square s) k) : 3 ≤ k := by
  by_cases tri : n=3
  · subst n; exact triangle_lower hs h
  have pos := positive_pieces (by omega : 0 < n) h
  by_contra! hsmall
  rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
  · exact ne (one_piece_size hs h)
  · exact no_two_large (by omega : 5 ≤ n) hs h

/- Exact four-piece upper bound for the equilateral triangle.
Coordinates adapted to the dissection in Dudeney, The Canterbury Puzzles,
problem 26. Finite half-plane tests certify both cut trees. -/
namespace Dudeney

/-- A compact convex planar set with a point has connected complement.
Two separating half-planes can be joined on a sufficiently large circle. -/
theorem exterior_connected {S : Set P} (cv : Convex ℝ S) (hc : IsCompact S)
    (ne : S.Nonempty) : IsConnected Sᶜ := by
  obtain ⟨o,ho⟩ := ne
  have rank : 1 < Module.rank ℝ P :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [P])
  have circle (r : ℝ) (hr : 0 < r) (sub : S ⊆ Metric.ball o r) :
      IsConnected (Metric.sphere o r) ∧ Metric.sphere o r ⊆ Sᶜ := by
    refine ⟨isConnected_sphere rank o hr.le,?_⟩
    intro x hx hxs
    exact (Metric.mem_ball.mp (sub hxs)).ne (Metric.mem_sphere.mp hx)
  constructor
  · obtain ⟨r,hr,sub⟩ := hc.isBounded.subset_ball_lt 0 o
    obtain ⟨c,d⟩ := circle r hr sub
    exact c.nonempty.mono d
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  obtain ⟨r,hr,sub⟩ := hc.isBounded.subset_ball_lt (max (dist x o) (dist y o)) o
  have xr := (le_max_left _ _).trans_lt hr
  have yr := (le_max_right _ _).trans_lt hr
  have rp : 0 < r := dist_nonneg.trans_lt xr
  obtain ⟨cs,ds⟩ := circle r rp sub
  have arm (z : P) (hz : z ∉ S) (zr : dist z o < r) :
      ∃ U : Set P, z ∈ U ∧ U ⊆ Sᶜ ∧ IsConnected U ∧ (U ∩ Metric.sphere o r).Nonempty := by
    obtain ⟨f,w,hs,hz'⟩ := geometric_hahn_banach_closed_point cv hc.isClosed hz
    let U := {p : P | w < f p}
    have inside : z ∈ U := hz'
    have lin : IsLinearMap ℝ f := ⟨fun x y => map_add f x y,fun t x => map_smul f t x⟩
    have hcv : Convex ℝ U := convex_halfSpace_gt lin w
    refine ⟨U,inside,fun p hp hps => (hs p hps).not_ge (le_of_lt (show w < f p from hp)),
      hcv.isConnected ⟨z,inside⟩,?_⟩
    have d : 0 < dist z o := dist_pos.mpr (by rintro rfl; exact hz ho)
    let t := r/dist z o
    have ht : 1 ≤ t := (one_le_div d).mpr zr.le
    refine ⟨o + t • (z-o),?_,?_⟩
    · change w < f (o + t • (z-o))
      rw [map_add,map_smul,map_sub,smul_eq_mul]
      linarith only [hz',mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr ((hs o ho).trans hz').le)]
    · rw [Metric.mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ t), ← dist_eq_norm]
      exact div_mul_cancel₀ _ d.ne'
  obtain ⟨U,xu,su,cu,hu⟩ := arm x hx xr
  obtain ⟨W,yw,sw,cw,hw⟩ := arm y hy yr
  refine ⟨(U ∪ Metric.sphere o r) ∪ W,union_subset (union_subset su ds) sw,
    Or.inl (Or.inl xu),Or.inr yw,?_⟩
  apply IsConnected.isPreconnected
  apply IsConnected.union _ (IsConnected.union hu cu cs) cw
  obtain ⟨z,zw,zc⟩ := hw
  exact ⟨z,Or.inr zc,zw⟩

/-- All nondegenerate finite convex hulls meet the exact piece convention.
Enumerate triangles via the minimal affine-independent subsets. -/
theorem finite_hull_piece (V : Finset P)
    (hi : (interior (convexHull ℝ (V:Set P))).Nonempty) :
    IsPolygonalPiece (convexHull ℝ (V:Set P)) := by
  have cp := V.finite_toSet.isCompact_convexHull ℝ
  have cv := convex_convexHull ℝ (V:Set P)
  refine ⟨?_,(cv.closure_interior_eq_closure_of_nonempty_interior hi).trans cp.isClosed.closure_eq,
    cv.interior.isConnected hi,exterior_connected cv cp (hi.mono interior_subset)⟩
  let code (t : Fin 3 → V) : Fin 3 → P := fun i => (t i).val
  refine ⟨Finset.univ.image code,Subset.antisymm ?_ ?_⟩
  · intro x hx
    let A := Caratheodory.minCardFinsetOfMemConvexHull hx
    have sub : (A:Set P) ⊆ (V:Set P) := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hx
    have small : Fintype.card A ≤ Fintype.card (Fin 3) := by
      have ind := Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hx
      refine ind.card_le_finrank_succ.trans ?_
      apply (Nat.add_le_add_right (Submodule.finrank_le _) 1).trans
      simp [P]
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le small
    obtain ⟨a,ha⟩ := Caratheodory.minCardFinsetOfMemConvexHull_nonempty hx
    let : Nonempty A := ⟨⟨a,ha⟩⟩
    let t (j : Fin 3) : V := ⟨(Function.invFun e j).val, sub (Function.invFun e j).property⟩
    refine mem_iUnion₂.mpr ⟨code t,Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩,?_⟩
    apply convexHull_mono _ (Caratheodory.mem_minCardFinsetOfMemConvexHull hx)
    intro z hz
    obtain ⟨j,hj⟩ := Function.invFun_surjective e.injective (⟨z,hz⟩ : A)
    exact ⟨j,congrArg Subtype.val hj⟩
  · intro x hx
    obtain ⟨u,hu,hx'⟩ := mem_iUnion₂.mp hx
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hu
    apply convexHull_mono _ hx'
    rintro _ ⟨i,rfl⟩
    exact (t i).property

theorem turn_cont :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    ∀ (a b : P),
    Continuous (turn a b) := by
  intro turn a b
  unfold turn
  fun_prop

theorem turn_combo :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    ∀ (a b p q : P) (r t : ℝ) (_e : r+t=1),
    turn a b (r • p + t • q) = r*turn a b p + t*turn a b q := by
  intro turn a b p q r t e
  simp only [turn,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  rw [show r=1-t by linarith]; ring

theorem turn_hull :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    ∀ {S : Set P} {a b : P} (_h : ∀ p ∈ S, 0 ≤ turn a b p),
    ∀ p ∈ convexHull ℝ S, 0 ≤ turn a b p := by
  intro turn S a b h
  have cv : Convex ℝ {p | 0 ≤ turn a b p} := by
    intro x hx y hy r t hr ht e
    change 0 ≤ turn a b (r • x+t • y)
    have co : turn a b (r • x+t • y) = r*turn a b x + t*turn a b y := turn_combo a b x y r t e
    rw [co]
    exact add_nonneg (mul_nonneg hr hx) (mul_nonneg ht hy)
  exact fun _ hp => convexHull_min (fun p hx => h p hx) cv hp

theorem turn_reverse :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    ∀ (a b p : P),
    turn b a p = -turn a b p := by
  intro turn a b p
  unfold turn; ring

/-- Two supporting lines bound the whole zero slice by their contacts. -/
theorem between_contacts :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    ∀ (a b c d u v z : P)
    (_u0 : turn a b u = 0) (_v0 : turn c d v = 0)
    (_uv : 0 < turn a b v) (_vu : 0 < turn c d u)
    (_zu : 0 ≤ turn a b z) (_zv : 0 ≤ turn c d z) (_col : turn u v z = 0),
    z ∈ segment ℝ u v := by
  intro turn a b c d u v z u0 v0 uv vu zu zv col
  let t := turn a b z / turn a b v
  have eq : (1-t) • u + t • v = z := by
    ext i
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    have id : (turn a b v-turn a b u)*(z i-u i) - (turn a b z-turn a b u)*(v i-u i) =
        -(b i-a i)*turn u v z := by fin_cases i <;> simp [turn] <;> ring
    rw [u0,col] at id
    unfold t
    field_simp
    linarith only [id]
  have low : 0 ≤ t := div_nonneg zu uv.le
  have high : 0 ≤ 1-t := by
    have co : turn c d ((1-t) • u + t • v) = (1-t)*turn c d u + t*turn c d v :=
      turn_combo c d u v (1-t) t (by ring)
    rw [← eq,co,v0,mul_zero,add_zero] at zv
    exact nonneg_of_mul_nonneg_left zv vu
  exact ⟨_,_,high,low,by ring,eq⟩

theorem polygon_cut :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    ∀ (X Y : Set P) (u v a b c d : P)
    (_ux : u ∈ X) (_uy : u ∈ Y) (_vx : v ∈ X) (_vy : v ∈ Y)
    (_xp : ∀ p ∈ X, 0 ≤ turn u v p) (_yn : ∀ p ∈ Y, 0 ≤ turn v u p)
    (_sx : ∀ p ∈ X ∪ Y, 0 ≤ turn a b p) (_sy : ∀ p ∈ X ∪ Y, 0 ≤ turn c d p)
    (_u0 : turn a b u = 0) (_v0 : turn c d v = 0)
    (_uv : 0 < turn a b v) (_vu : 0 < turn c d u),
    convexHull ℝ (X ∪ Y) = convexHull ℝ X ∪ convexHull ℝ Y := by
  intro turn X Y u v a b c d ux uy vx vy xp yn sx sy u0 v0 uv vu
  apply Subset.antisymm _ (union_subset (convexHull_mono subset_union_left)
    (convexHull_mono subset_union_right))
  intro p hp
  rw [convexHull_union ⟨u,ux⟩ ⟨u,uy⟩] at hp
  obtain ⟨x,hx,y,hy,hp⟩ := mem_convexJoin.mp hp
  have a1 := turn_hull xp x hx
  have a2 := turn_hull yn y hy
  rw [turn_reverse] at a2
  have con := (convex_segment (𝕜:=ℝ) x y).isPreconnected
  obtain ⟨z,hz,h0⟩ := con.intermediate_value (right_mem_segment ℝ x y)
    (left_mem_segment ℝ x y) (turn_cont u v).continuousOn
    (show (0:ℝ) ∈ Icc (turn u v y) (turn u v x) from ⟨by linarith,a1⟩)
  have both : z ∈ convexHull ℝ (X ∪ Y) := by
    rw [convexHull_union ⟨u,ux⟩ ⟨u,uy⟩]
    exact mem_convexJoin.mpr ⟨x,hx,y,hy,hz⟩
  have seg := between_contacts a b c d u v z u0 v0 uv vu (turn_hull sx _ both) (turn_hull sy _ both) h0
  have zx := segment_subset_convexHull (𝕜:=ℝ) ux vx seg
  have zy := segment_subset_convexHull (𝕜:=ℝ) uy vy seg
  have on : z ∈ range (AffineMap.lineMap x y : ℝ → P) := by
    rw [segment_eq_image_lineMap] at hz
    exact image_subset_range _ _ hz
  suffices segment ℝ x y ⊆ convexHull ℝ X ∪ convexHull ℝ Y from this hp
  rw [← insert_endpoints_openSegment,insert_subset_iff,insert_subset_iff]
  refine ⟨Or.inl hx,Or.inr hy,?_⟩
  refine (openSegment_subset_union x y on).trans (insert_subset (Or.inl zx) (union_subset_union ?_ ?_))
  · exact (openSegment_subset_segment _ _ _).trans ((convex_convexHull ℝ X).segment_subset hx zx)
  · exact (openSegment_subset_segment _ _ _).trans ((convex_convexHull ℝ Y).segment_subset zy hy)

theorem hull_separation :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    ∀ (X Y : Set P) (u v w : P) (_off : 0 < turn u v w)
    (_xp : ∀ p ∈ X, 0 ≤ turn u v p) (_yn : ∀ p ∈ Y, 0 ≤ turn v u p),
    Disjoint (interior (convexHull ℝ X)) (interior (convexHull ℝ Y)) := by
  intro turn X Y u v w off xp yn
  refine Set.disjoint_left.mpr ?_
  intro p hx hy
  let f (t : ℝ) := (1-t) • p + t • w
  have cf : Continuous f := by unfold f; fun_prop
  have lim : Tendsto f (𝓝[>] 0) (𝓝 p) := by
    simpa [f] using (cf.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨t,⟨ht,_⟩,hp,hq⟩ := (hh.and ((lim.eventually (mem_interior_iff_mem_nhds.mp hx)).and
    (lim.eventually (mem_interior_iff_mem_nhds.mp hy)))).exists
  have h := turn_hull yn _ hq
  have eq : turn u v p = 0 := by
    have q := turn_hull yn _ (interior_subset hy)
    rw [turn_reverse] at q
    linarith only [q,turn_hull xp _ (interior_subset hx)]
  unfold f at h
  rw [turn_reverse,turn_combo _ _ _ _ _ _ (by ring)] at h
  change 0 ≤ -((1-t)*turn u v p + t*turn u v w) at h
  rw [eq] at h
  linarith only [h,mul_pos ht off]

theorem positive_hull :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    ∀ {X : Set P} {a b c : P} (_ha : a ∈ X) (_hb : b ∈ X) (_hc : c ∈ X)
    (_pos : 0 < turn a b c),
    (interior (convexHull ℝ X)).Nonempty := by
  intro turn X a b c ha hb hc pos
  let T := {p : P | 0 < turn a b p ∧ 0 < turn b c p ∧ 0 < turn c a p}
  have op : IsOpen T := (isOpen_lt continuous_const (turn_cont a b)).inter
    ((isOpen_lt continuous_const (turn_cont b c)).inter (isOpen_lt continuous_const (turn_cont c a)))
  let p := (1/3:ℝ) • a + (1/3:ℝ) • b + (1/3:ℝ) • c
  have pm : p ∈ T := by
    change 0 < turn a b p ∧ 0 < turn b c p ∧ 0 < turn c a p
    simp only [p,turn,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at pos ⊢
    exact ⟨by linarith only [pos],by linarith only [pos],by linarith only [pos]⟩
  refine ⟨p,interior_maximal ?_ op pm⟩
  rintro z ⟨ab,bc,ca⟩
  let q := turn a b c
  have qp : 0 < q := pos
  apply mem_convexHull_of_exists_fintype ![turn b c z/q,turn c a z/q,turn a b z/q] ![a,b,c]
  · intro j; fin_cases j <;> simp <;> apply div_nonneg _ qp.le <;> linarith
  · simp [Fin.sum_univ_succ]; field_simp; unfold q turn; ring
  · intro j; fin_cases j <;> simp [ha,hb,hc]
  · ext j; fin_cases j <;> simp [Fin.sum_univ_succ] <;> field_simp <;> unfold q turn <;> ring

theorem finite_piece_set (X : Set P) (h : X.Finite) (hi : (interior (convexHull ℝ X)).Nonempty) :
    IsPolygonalPiece (convexHull ℝ X) := by
  have H := finite_hull_piece h.toFinset
  rw [h.coe_toFinset] at H
  exact H hi

theorem inside_triangle :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    ∀ {a b c z : P} (_pos : 0 < turn a b c)
    (_ab : 0 ≤ turn a b z) (_bc : 0 ≤ turn b c z) (_ca : 0 ≤ turn c a z),
    z ∈ convexHull ℝ ({a,b,c}:Set P) := by
  intro turn a b c z pos ab bc ca
  let q := turn a b c
  have qp : 0 < q := pos
  apply mem_convexHull_of_exists_fintype ![turn b c z/q,turn c a z/q,turn a b z/q] ![a,b,c]
  · intro j; fin_cases j <;> simp <;> apply div_nonneg _ qp.le <;> linarith
  · simp [Fin.sum_univ_succ]; field_simp; unfold q turn; ring
  · intro j; fin_cases j <;> simp
  · ext j; fin_cases j <;> simp [Fin.sum_univ_succ] <;> field_simp <;> unfold q turn <;> ring

theorem turn_scale :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    ∀ (s x y u v p q : ℝ),
    turn !₂[s*x,s*y] !₂[s*u,s*v] !₂[s*p,s*q] = s^2*((u-x)*(q-y)-(v-y)*(p-x)) := by
  intro turn s x y u v p q
  simp [turn]; ring

theorem hull_split_cover (Z X Y : Set P) (h : Z ⊆ X ∪ Y)
    (cut : convexHull ℝ (X ∪ Y) = convexHull ℝ X ∪ convexHull ℝ Y) :
    convexHull ℝ Z ⊆ convexHull ℝ X ∪ convexHull ℝ Y :=
  (convexHull_mono h).trans cut.subset

theorem corners_in :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) {z : P}
    (_a : 0 ≤ turn (pL s w) (pI s w) z) (_b : 0 ≤ turn (pI s w) (pR s w) z)
    (_c : 0 ≤ turn (pR s w) (pT s w) z) (_d : 0 ≤ turn (pT s w) (pL s w) z),
    z ∈ square s := by
  intro turn pL pI pR pT s w hs z a b c d
  simp [pL,pI,pR,pT,turn] at a b c d
  change 0 ≤ z 0 ∧ z 0 ≤ s ∧ 0 ≤ z 1 ∧ z 1 ≤ s
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

theorem detJEA :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pE s w) (pA s w) := by
  intro turn rootOK pA pE pJ s w hs hw
  unfold pJ pE pA
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detJEB :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pE s w) (pB s w) := by
  intro turn rootOK pB pE pJ s w hs hw
  unfold pJ pE pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detEJC :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pJ s w) (pC s w) := by
  intro turn rootOK pC pE pJ s w hs hw
  unfold pE pJ pC
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detACJ :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pA s w) (pC s w) (pJ s w) = 0 := by
  intro turn rootOK pA pC pJ s w hs hw
  unfold pA pC pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detACE :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pC s w) (pE s w) := by
  intro turn rootOK pA pC pE s w hs hw
  unfold pA pC pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detACB :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pC s w) (pB s w) := by
  intro turn rootOK pA pB pC s w hs hw
  unfold pA pC pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detCBA :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pC s w) (pB s w) (pA s w) := by
  intro turn rootOK pA pB pC s w hs hw
  unfold pC pB pA
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detCBJ :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pC s w) (pB s w) (pJ s w) := by
  intro turn rootOK pB pC pJ s w hs hw
  unfold pC pB pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detCBE :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pC s w) (pB s w) (pE s w) = 0 := by
  intro turn rootOK pB pC pE s w hs hw
  unfold pC pB pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLDA :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pD s w) (pA s w) := by
  intro turn rootOK pA pD pL s w hs hw
  unfold pL pD pA
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLDJ :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pD s w) (pJ s w) := by
  intro turn rootOK pD pJ pL s w hs hw
  unfold pL pD pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detDLE :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pD s w) (pL s w) (pE s w) := by
  intro turn rootOK pD pE pL s w hs hw
  unfold pD pL pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detDLB :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pD s w) (pL s w) (pB s w) := by
  intro turn rootOK pB pD pL s w hs hw
  unfold pD pL pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detJEL :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pJ s w) (pE s w) (pL s w) = 0 := by
  intro turn rootOK pE pJ pL s w hs hw
  unfold pJ pE pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detJED :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pE s w) (pD s w) := by
  intro turn rootOK pD pE pJ s w hs hw
  unfold pJ pE pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBAJ :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pA s w) (pJ s w) := by
  intro turn rootOK pA pB pJ s w hs hw
  unfold pB pA pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBAL :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pA s w) (pL s w) := by
  intro turn rootOK pA pB pL s w hs hw
  unfold pB pA pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBAD :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pB s w) (pA s w) (pD s w) = 0 := by
  intro turn rootOK pA pB pD s w hs hw
  unfold pB pA pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBAE :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pA s w) (pE s w) := by
  intro turn rootOK pA pB pE s w hs hw
  unfold pB pA pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detKMJ :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pM s w) (pJ s w) := by
  intro turn rootOK pJ pK pM s w hs hw
  unfold pK pM pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detMKC :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pM s w) (pK s w) (pC s w) := by
  intro turn rootOK pC pK pM s w hs hw
  unfold pM pK pC
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detMKE :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pM s w) (pK s w) (pE s w) := by
  intro turn rootOK pE pK pM s w hs hw
  unfold pM pK pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detJCK :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pJ s w) (pC s w) (pK s w) = 0 := by
  intro turn rootOK pC pJ pK s w hs hw
  unfold pJ pC pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detJCM :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pC s w) (pM s w) := by
  intro turn rootOK pC pJ pM s w hs hw
  unfold pJ pC pM
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detJCE :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pC s w) (pE s w) := by
  intro turn rootOK pC pE pJ s w hs hw
  unfold pJ pC pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detEJK :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pJ s w) (pK s w) := by
  intro turn rootOK pE pJ pK s w hs hw
  unfold pE pJ pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detEJM :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pE s w) (pJ s w) (pM s w) = 0 := by
  intro turn rootOK pE pJ pM s w hs hw
  unfold pE pJ pM
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detGFL :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pG s w) (pF s w) (pL s w) := by
  intro turn rootOK pL pF pG s w hs hw
  unfold pG pF pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detGFI :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pG s w) (pF s w) (pI s w) := by
  intro turn rootOK pI pF pG s w hs hw
  unfold pG pF pI
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detGFT :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pG s w) (pF s w) (pT s w) := by
  intro turn rootOK pT pF pG s w hs hw
  unfold pG pF pT
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detFGR :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pF s w) (pG s w) (pR s w) := by
  intro turn rootOK pR pF pG s w hs hw
  unfold pF pG pR
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detIRL :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pR s w) (pL s w) := by
  intro turn rootOK pL pI pR s w hs hw
  unfold pI pR pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detIRG :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pI s w) (pR s w) (pG s w) = 0 := by
  intro turn rootOK pI pR pG s w hs hw
  unfold pI pR pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detIRF :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pR s w) (pF s w) := by
  intro turn rootOK pI pR pF s w hs hw
  unfold pI pR pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detIRT :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pR s w) (pT s w) := by
  intro turn rootOK pI pR pT s w hs hw
  unfold pI pR pT
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detRTL :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pR s w) (pT s w) (pL s w) := by
  intro turn rootOK pL pR pT s w hs hw
  unfold pR pT pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detRTI :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pR s w) (pT s w) (pI s w) := by
  intro turn rootOK pI pR pT s w hs hw
  unfold pR pT pI
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detRTG :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pR s w) (pT s w) (pG s w) := by
  intro turn rootOK pR pT pG s w hs hw
  unfold pR pT pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detRTF :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pR s w) (pT s w) (pF s w) = 0 := by
  intro turn rootOK pR pT pF s w hs hw
  unfold pR pT pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detEBL :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pB s w) (pL s w) := by
  intro turn rootOK pB pE pL s w hs hw
  unfold pE pB pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detEBF :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pB s w) (pF s w) := by
  intro turn rootOK pB pE pF s w hs hw
  unfold pE pB pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detEBT :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pB s w) (pT s w) := by
  intro turn rootOK pB pE pT s w hs hw
  unfold pE pB pT
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBEG :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pE s w) (pG s w) := by
  intro turn rootOK pB pE pG s w hs hw
  unfold pB pE pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBEI :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pE s w) (pI s w) := by
  intro turn rootOK pB pE pI s w hs hw
  unfold pB pE pI
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLIE :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pL s w) (pI s w) (pE s w) = 0 := by
  intro turn rootOK pE pL pI s w hs hw
  unfold pL pI pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLIB :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pI s w) (pB s w) := by
  intro turn rootOK pB pL pI s w hs hw
  unfold pL pI pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLIF :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pI s w) (pF s w) := by
  intro turn rootOK pL pI pF s w hs hw
  unfold pL pI pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLIT :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pI s w) (pT s w) := by
  intro turn rootOK pL pI pT s w hs hw
  unfold pL pI pT
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLIG :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pI s w) (pG s w) := by
  intro turn rootOK pL pI pG s w hs hw
  unfold pL pI pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detGFE :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pG s w) (pF s w) (pE s w) := by
  intro turn rootOK pE pF pG s w hs hw
  unfold pG pF pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detGFB :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pG s w) (pF s w) (pB s w) = 0 := by
  intro turn rootOK pB pF pG s w hs hw
  unfold pG pF pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detDBF :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pD s w) (pB s w) (pF s w) := by
  intro turn rootOK pB pD pF s w hs hw
  unfold pD pB pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detDBT :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pD s w) (pB s w) (pT s w) := by
  intro turn rootOK pB pD pT s w hs hw
  unfold pD pB pT
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBDL :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pD s w) (pL s w) := by
  intro turn rootOK pB pD pL s w hs hw
  unfold pB pD pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBDE :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pD s w) (pE s w) := by
  intro turn rootOK pB pD pE s w hs hw
  unfold pB pD pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detTLB :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pT s w) (pL s w) (pB s w) := by
  intro turn rootOK pB pL pT s w hs hw
  unfold pT pL pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detTLF :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pT s w) (pL s w) (pF s w) := by
  intro turn rootOK pL pT pF s w hs hw
  unfold pT pL pF
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detTLD :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pT s w) (pL s w) (pD s w) = 0 := by
  intro turn rootOK pD pL pT s w hs hw
  unfold pT pL pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detTLE :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pT s w) (pL s w) (pE s w) := by
  intro turn rootOK pE pL pT s w hs hw
  unfold pT pL pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detEBD :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pB s w) (pD s w) := by
  intro turn rootOK pB pD pE s w hs hw
  unfold pE pB pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detJLA :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pL s w) (pA s w) := by
  intro turn rootOK pA pJ pL s w hs hw
  unfold pJ pL pA
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detJLD :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pL s w) (pD s w) := by
  intro turn rootOK pD pJ pL s w hs hw
  unfold pJ pL pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLJK :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pJ s w) (pK s w) := by
  intro turn rootOK pJ pK pL s w hs hw
  unfold pL pJ pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLJM :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pL s w) (pJ s w) (pM s w) = 0 := by
  intro turn rootOK pJ pL pM s w hs hw
  unfold pL pJ pM
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLJC :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pJ s w) (pC s w) := by
  intro turn rootOK pC pJ pL s w hs hw
  unfold pL pJ pC
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLJE :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pL s w) (pJ s w) (pE s w) = 0 := by
  intro turn rootOK pE pJ pL s w hs hw
  unfold pL pJ pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLEB :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pE s w) (pB s w) := by
  intro turn rootOK pB pE pL s w hs hw
  unfold pL pE pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLED :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pE s w) (pD s w) := by
  intro turn rootOK pD pE pL s w hs hw
  unfold pL pE pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detELJ :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pE s w) (pL s w) (pJ s w) = 0 := by
  intro turn rootOK pE pJ pL s w hs hw
  unfold pE pL pJ
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detELK :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pL s w) (pK s w) := by
  intro turn rootOK pE pK pL s w hs hw
  unfold pE pL pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detELM :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pE s w) (pL s w) (pM s w) = 0 := by
  intro turn rootOK pE pL pM s w hs hw
  unfold pE pL pM
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detELC :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pE s w) (pL s w) (pC s w) := by
  intro turn rootOK pC pE pL s w hs hw
  unfold pE pL pC
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBFT :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pF s w) (pT s w) := by
  intro turn rootOK pB pT pF s w hs hw
  unfold pB pF pT
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBFD :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pF s w) (pD s w) := by
  intro turn rootOK pB pD pF s w hs hw
  unfold pB pF pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detFBG :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pF s w) (pB s w) (pG s w) = 0 := by
  intro turn rootOK pB pF pG s w hs hw
  unfold pF pB pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detFBR :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pF s w) (pB s w) (pR s w) := by
  intro turn rootOK pB pR pF s w hs hw
  unfold pF pB pR
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBDG :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pD s w) (pG s w) := by
  intro turn rootOK pB pD pG s w hs hw
  unfold pB pD pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBDI :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pD s w) (pI s w) := by
  intro turn rootOK pB pD pI s w hs hw
  unfold pB pD pI
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detGFD :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pG s w) (pF s w) (pD s w) := by
  intro turn rootOK pD pF pG s w hs hw
  unfold pG pF pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detAJL :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pJ s w) (pL s w) := by
  intro turn rootOK pA pJ pL s w hs hw
  unfold pA pJ pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detACL :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pC s w) (pL s w) := by
  intro turn rootOK pA pC pL s w hs hw
  unfold pA pC pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detCBL :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pC s w) (pB s w) (pL s w) := by
  intro turn rootOK pB pC pL s w hs hw
  unfold pC pB pL
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detACD :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pC s w) (pD s w) := by
  intro turn rootOK pA pC pD s w hs hw
  unfold pA pC pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detCBD :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pC s w) (pB s w) (pD s w) := by
  intro turn rootOK pB pC pD s w hs hw
  unfold pC pB pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detIRB :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pR s w) (pB s w) := by
  intro turn rootOK pB pI pR s w hs hw
  unfold pI pR pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detRTB :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pR s w) (pT s w) (pB s w) := by
  intro turn rootOK pB pR pT s w hs hw
  unfold pR pT pB
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLID :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pI s w) (pD s w) := by
  intro turn rootOK pD pL pI s w hs hw
  unfold pL pI pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detIRD :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pR s w) (pD s w) := by
  intro turn rootOK pD pI pR s w hs hw
  unfold pI pR pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detRTD :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pR s w) (pT s w) (pD s w) := by
  intro turn rootOK pD pR pT s w hs hw
  unfold pR pT pD
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detIRE :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pI s w) (pR s w) (pE s w) := by
  intro turn rootOK pE pI pR s w hs hw
  unfold pI pR pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detRTE :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pR s w) (pT s w) (pE s w) := by
  intro turn rootOK pE pR pT s w hs hw
  unfold pR pT pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detJKM :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pJ s w) (pK s w) (pM s w) := by
  intro turn rootOK pJ pK pM s w hs hw
  unfold pJ pK pM
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detACK :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    turn (pA s w) (pC s w) (pK s w) = 0 := by
  intro turn rootOK pA pC pK s w hs hw
  unfold pA pC pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  rw [mul_eq_zero]; right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detCBK :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pC s w) (pB s w) (pK s w) := by
  intro turn rootOK pB pC pK s w hs hw
  unfold pC pB pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBAK :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pA s w) (pK s w) := by
  intro turn rootOK pA pB pK s w hs hw
  unfold pB pA pK
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detACM :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pA s w) (pC s w) (pM s w) := by
  intro turn rootOK pA pC pM s w hs hw
  unfold pA pC pM
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detCBM :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pC s w) (pB s w) (pM s w) := by
  intro turn rootOK pB pC pM s w hs hw
  unfold pC pB pM
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBAM :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pA s w) (pM s w) := by
  intro turn rootOK pA pB pM s w hs hw
  unfold pB pA pM
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detTLG :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pT s w) (pL s w) (pG s w) := by
  intro turn rootOK pL pT pG s w hs hw
  unfold pT pL pG
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detLIR :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pL s w) (pI s w) (pR s w) := by
  intro turn rootOK pL pI pR s w hs hw
  unfold pL pI pR
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detTLR :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pT s w) (pL s w) (pR s w) := by
  intro turn rootOK pL pR pT s w hs hw
  unfold pT pL pR
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detKCE :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pK s w) (pC s w) (pE s w) := by
  intro turn rootOK pC pE pK s w hs hw
  unfold pK pC pE
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detBAC :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pB s w) (pA s w) (pC s w) := by
  intro turn rootOK pA pB pC s w hs hw
  unfold pB pA pC
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem detTLI :
    let turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    0 < turn (pT s w) (pL s w) (pI s w) := by
  intro turn rootOK pL pI pT s w hs hw
  unfold pT pL pI
  have scale (r x y u v p q : ℝ) :
      turn !₂[r*x,r*y] !₂[r*u,r*v] !₂[r*p,r*q] = r^2*((u-x)*(q-y)-(v-y)*(p-x)) :=
    turn_scale r x y u v p q
  rw [scale]
  apply mul_pos (sq_pos_of_pos hs)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hw
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

theorem cut0 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pA s w),(pC s w),(pB s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pJ s w),(pE s w),(pB s w)} : Set P)) ∪ (convexHull ℝ ({(pJ s w),(pC s w),(pE s w)} : Set P)) := by
  intro turn rootOK pA pB pC pE pJ s w hs hw
  apply hull_split_cover
  · intro z hz
    rcases hz with rfl|rfl|rfl <;> simp
  exact polygon_cut ({(pA s w),(pJ s w),(pE s w),(pB s w)} : Set P) ({(pJ s w),(pC s w),(pE s w)} : Set P)
    (pJ s w) (pE s w) (pA s w) (pC s w) (pC s w) (pB s w)
    (by simp) (by simp) (by simp) (by simp)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detJEA s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detJEB s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detEJC s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pA s w),(pJ s w),(pE s w),(pB s w)} : Set P), 0 ≤ turn (pA s w) (pC s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detACJ s w hs hw).ge
      · exact (detACE s w hs hw).le
      · exact (detACB s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pJ s w),(pC s w),(pE s w)} : Set P), 0 ≤ turn (pA s w) (pC s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detACJ s w hs hw).ge
      · exact (by simp [turn,mul_comm])
      · exact (detACE s w hs hw).le)) z h))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pA s w),(pJ s w),(pE s w),(pB s w)} : Set P), 0 ≤ turn (pC s w) (pB s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detCBA s w hs hw).le
      · exact (detCBJ s w hs hw).le
      · exact (detCBE s w hs hw).ge
      · exact (by simp [turn,mul_comm]))) z h)
      (fun h => (show ∀ z ∈ ({(pJ s w),(pC s w),(pE s w)} : Set P), 0 ≤ turn (pC s w) (pB s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detCBJ s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detCBE s w hs hw).ge)) z h))
    (detACJ s w hs hw) (detCBE s w hs hw) (detACE s w hs hw) (detCBJ s w hs hw)

theorem cut1 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pA s w),(pJ s w),(pE s w),(pB s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P)) ∪ (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro turn rootOK pA pB pD pE pJ pL s w hs hw
  apply hull_split_cover
  · intro z hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp
  exact polygon_cut ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P) ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P)
    (pL s w) (pD s w) (pJ s w) (pE s w) (pB s w) (pA s w)
    (by simp) (by simp) (by simp) (by simp)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detLDA s w hs hw).le
      · exact (detLDJ s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detDLE s w hs hw).le
      · exact (detDLB s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P), 0 ≤ turn (pJ s w) (pE s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detJEA s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detJEL s w hs hw).ge
      · exact (detJED s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P), 0 ≤ turn (pJ s w) (pE s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detJEL s w hs hw).ge
      · exact (by simp [turn,mul_comm])
      · exact (detJEB s w hs hw).le
      · exact (detJED s w hs hw).le)) z h))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P), 0 ≤ turn (pB s w) (pA s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detBAJ s w hs hw).le
      · exact (detBAL s w hs hw).le
      · exact (detBAD s w hs hw).ge)) z h)
      (fun h => (show ∀ z ∈ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P), 0 ≤ turn (pB s w) (pA s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detBAL s w hs hw).le
      · exact (detBAE s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detBAD s w hs hw).ge)) z h))
    (detJEL s w hs hw) (detBAD s w hs hw) (detJED s w hs hw) (detBAL s w hs hw)

theorem cut2 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pJ s w),(pC s w),(pE s w)} : Set P)) ⊆ (convexHull ℝ ({(pJ s w),(pK s w),(pM s w)} : Set P)) ∪ (convexHull ℝ ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P)) := by
  intro turn rootOK pC pE pJ pK pM s w hs hw
  apply hull_split_cover
  · intro z hz
    rcases hz with rfl|rfl|rfl <;> simp
  exact polygon_cut ({(pJ s w),(pK s w),(pM s w)} : Set P) ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P)
    (pK s w) (pM s w) (pJ s w) (pC s w) (pE s w) (pJ s w)
    (by simp) (by simp) (by simp) (by simp)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detKMJ s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detMKC s w hs hw).le
      · exact (detMKE s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pJ s w),(pK s w),(pM s w)} : Set P), 0 ≤ turn (pJ s w) (pC s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detJCK s w hs hw).ge
      · exact (detJCM s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P), 0 ≤ turn (pJ s w) (pC s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detJCK s w hs hw).ge
      · exact (by simp [turn,mul_comm])
      · exact (detJCE s w hs hw).le
      · exact (detJCM s w hs hw).le)) z h))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pJ s w),(pK s w),(pM s w)} : Set P), 0 ≤ turn (pE s w) (pJ s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detEJK s w hs hw).le
      · exact (detEJM s w hs hw).ge)) z h)
      (fun h => (show ∀ z ∈ ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P), 0 ≤ turn (pE s w) (pJ s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detEJK s w hs hw).le
      · exact (detEJC s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detEJM s w hs hw).ge)) z h))
    (detJCK s w hs hw) (detEJM s w hs hw) (detJCM s w hs hw) (detEJK s w hs hw)

theorem cut3 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pL s w),(pI s w),(pR s w),(pT s w)} : Set P)) ⊆ (convexHull ℝ ({(pL s w),(pI s w),(pG s w),(pF s w),(pT s w)} : Set P)) ∪ (convexHull ℝ ({(pF s w),(pG s w),(pR s w)} : Set P)) := by
  intro turn rootOK pL pI pR pT pF pG s w hs hw
  apply hull_split_cover
  · intro z hz
    rcases hz with rfl|rfl|rfl|rfl <;> simp
  exact polygon_cut ({(pL s w),(pI s w),(pG s w),(pF s w),(pT s w)} : Set P) ({(pF s w),(pG s w),(pR s w)} : Set P)
    (pG s w) (pF s w) (pI s w) (pR s w) (pR s w) (pT s w)
    (by simp) (by simp) (by simp) (by simp)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl|rfl
      · exact (detGFL s w hs hw).le
      · exact (detGFI s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detGFT s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detFGR s w hs hw).le)
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pL s w),(pI s w),(pG s w),(pF s w),(pT s w)} : Set P), 0 ≤ turn (pI s w) (pR s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl|rfl
      · exact (detIRL s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detIRG s w hs hw).ge
      · exact (detIRF s w hs hw).le
      · exact (detIRT s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pF s w),(pG s w),(pR s w)} : Set P), 0 ≤ turn (pI s w) (pR s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detIRF s w hs hw).le
      · exact (detIRG s w hs hw).ge
      · exact (by simp [turn,mul_comm]))) z h))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pL s w),(pI s w),(pG s w),(pF s w),(pT s w)} : Set P), 0 ≤ turn (pR s w) (pT s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl|rfl
      · exact (detRTL s w hs hw).le
      · exact (detRTI s w hs hw).le
      · exact (detRTG s w hs hw).le
      · exact (detRTF s w hs hw).ge
      · exact (by simp [turn,mul_comm]))) z h)
      (fun h => (show ∀ z ∈ ({(pF s w),(pG s w),(pR s w)} : Set P), 0 ≤ turn (pR s w) (pT s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detRTF s w hs hw).ge
      · exact (detRTG s w hs hw).le
      · exact (by simp [turn,mul_comm]))) z h))
    (detIRG s w hs hw) (detRTF s w hs hw) (detIRF s w hs hw) (detRTG s w hs hw)

theorem cut4 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pL s w),(pI s w),(pG s w),(pF s w),(pT s w)} : Set P)) ⊆ (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pF s w),(pT s w)} : Set P)) ∪ (convexHull ℝ ({(pG s w),(pB s w),(pE s w),(pI s w)} : Set P)) := by
  intro turn rootOK pB pE pL pI pT pF pG s w hs hw
  apply hull_split_cover
  · intro z hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> simp
  exact polygon_cut ({(pL s w),(pE s w),(pB s w),(pF s w),(pT s w)} : Set P) ({(pG s w),(pB s w),(pE s w),(pI s w)} : Set P)
    (pE s w) (pB s w) (pL s w) (pI s w) (pG s w) (pF s w)
    (by simp) (by simp) (by simp) (by simp)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl|rfl
      · exact (detEBL s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detEBF s w hs hw).le
      · exact (detEBT s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detBEG s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detBEI s w hs hw).le)
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pL s w),(pE s w),(pB s w),(pF s w),(pT s w)} : Set P), 0 ≤ turn (pL s w) (pI s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detLIE s w hs hw).ge
      · exact (detLIB s w hs hw).le
      · exact (detLIF s w hs hw).le
      · exact (detLIT s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pG s w),(pB s w),(pE s w),(pI s w)} : Set P), 0 ≤ turn (pL s w) (pI s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detLIG s w hs hw).le
      · exact (detLIB s w hs hw).le
      · exact (detLIE s w hs hw).ge
      · exact (by simp [turn,mul_comm]))) z h))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pL s w),(pE s w),(pB s w),(pF s w),(pT s w)} : Set P), 0 ≤ turn (pG s w) (pF s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl|rfl
      · exact (detGFL s w hs hw).le
      · exact (detGFE s w hs hw).le
      · exact (detGFB s w hs hw).ge
      · exact (by simp [turn,mul_comm])
      · exact (detGFT s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pG s w),(pB s w),(pE s w),(pI s w)} : Set P), 0 ≤ turn (pG s w) (pF s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detGFB s w hs hw).ge
      · exact (detGFE s w hs hw).le
      · exact (detGFI s w hs hw).le)) z h))
    (detLIE s w hs hw) (detGFB s w hs hw) (detLIB s w hs hw) (detGFE s w hs hw)

theorem cut5 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pF s w),(pT s w)} : Set P)) ⊆ (convexHull ℝ ({(pB s w),(pF s w),(pT s w),(pD s w)} : Set P)) ∪ (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro turn rootOK pB pD pE pL pT pF s w hs hw
  apply hull_split_cover
  · intro z hz
    rcases hz with rfl|rfl|rfl|rfl|rfl <;> simp
  exact polygon_cut ({(pB s w),(pF s w),(pT s w),(pD s w)} : Set P) ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P)
    (pD s w) (pB s w) (pT s w) (pL s w) (pE s w) (pB s w)
    (by simp) (by simp) (by simp) (by simp)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detDBF s w hs hw).le
      · exact (detDBT s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detBDL s w hs hw).le
      · exact (detBDE s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pB s w),(pF s w),(pT s w),(pD s w)} : Set P), 0 ≤ turn (pT s w) (pL s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detTLB s w hs hw).le
      · exact (detTLF s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detTLD s w hs hw).ge)) z h)
      (fun h => (show ∀ z ∈ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P), 0 ≤ turn (pT s w) (pL s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detTLE s w hs hw).le
      · exact (detTLB s w hs hw).le
      · exact (detTLD s w hs hw).ge)) z h))
    (fun z h => h.elim (fun h => (show ∀ z ∈ ({(pB s w),(pF s w),(pT s w),(pD s w)} : Set P), 0 ≤ turn (pE s w) (pB s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detEBF s w hs hw).le
      · exact (detEBT s w hs hw).le
      · exact (detEBD s w hs hw).le)) z h)
      (fun h => (show ∀ z ∈ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P), 0 ≤ turn (pE s w) (pB s w) z from (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detEBL s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detEBD s w hs hw).le)) z h))
    (detTLD s w hs hw) (by simp [turn,mul_comm]) (detTLB s w hs hw) (detEBD s w hs hw)

theorem src01 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P))) := by
  intro turn rootOK pA pB pD pE pJ pL s w hs hw
  exact hull_separation _ _ (pL s w) (pD s w) (pA s w) (detLDA s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detLDA s w hs hw).le
      · exact (detLDJ s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detDLE s w hs hw).le
      · exact (detDLB s w hs hw).le
      · exact (by simp [turn,mul_comm]))

theorem src02 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pJ s w),(pK s w),(pM s w)} : Set P))) := by
  intro turn rootOK pA pD pJ pK pL pM s w hs hw
  exact hull_separation _ _ (pJ s w) (pL s w) (pA s w) (detJLA s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detJLA s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detJLD s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detLJK s w hs hw).le
      · exact (detLJM s w hs hw).ge)

theorem src03 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P))) := by
  intro turn rootOK pA pC pD pE pJ pK pL pM s w hs hw
  exact hull_separation _ _ (pJ s w) (pL s w) (pA s w) (detJLA s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detJLA s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detJLD s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detLJK s w hs hw).le
      · exact (detLJC s w hs hw).le
      · exact (detLJE s w hs hw).ge
      · exact (detLJM s w hs hw).ge)

theorem src12 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pJ s w),(pK s w),(pM s w)} : Set P))) := by
  intro turn rootOK pB pD pE pJ pK pL pM s w hs hw
  exact hull_separation _ _ (pL s w) (pE s w) (pB s w) (detLEB s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detLEB s w hs hw).le
      · exact (detLED s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detELJ s w hs hw).ge
      · exact (detELK s w hs hw).le
      · exact (detELM s w hs hw).ge)

theorem src13 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P))) := by
  intro turn rootOK pB pC pD pE pK pL pM s w hs hw
  exact hull_separation _ _ (pL s w) (pE s w) (pB s w) (detLEB s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detLEB s w hs hw).le
      · exact (detLED s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detELK s w hs hw).le
      · exact (detELC s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detELM s w hs hw).ge)

theorem src23 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pJ s w),(pK s w),(pM s w)} : Set P))) (interior (convexHull ℝ ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P))) := by
  intro turn rootOK pC pE pJ pK pM s w hs hw
  exact hull_separation _ _ (pK s w) (pM s w) (pJ s w) (detKMJ s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (detKMJ s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detMKC s w hs hw).le
      · exact (detMKE s w hs hw).le
      · exact (by simp [turn,mul_comm]))

theorem dst01 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pB s w),(pF s w),(pT s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P))) := by
  intro turn rootOK pB pD pE pL pT pF s w hs hw
  exact hull_separation _ _ (pD s w) (pB s w) (pF s w) (detDBF s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detDBF s w hs hw).le
      · exact (detDBT s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detBDL s w hs hw).le
      · exact (detBDE s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm]))

theorem dst02 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pB s w),(pF s w),(pT s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pF s w),(pG s w),(pR s w)} : Set P))) := by
  intro turn rootOK pB pD pR pT pF pG s w hs hw
  exact hull_separation _ _ (pB s w) (pF s w) (pT s w) (detBFT s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detBFT s w hs hw).le
      · exact (detBFD s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detFBG s w hs hw).ge
      · exact (detFBR s w hs hw).le)

theorem dst03 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pB s w),(pF s w),(pT s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pG s w),(pB s w),(pE s w),(pI s w)} : Set P))) := by
  intro turn rootOK pB pD pE pI pT pF pG s w hs hw
  exact hull_separation _ _ (pD s w) (pB s w) (pF s w) (detDBF s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detDBF s w hs hw).le
      · exact (detDBT s w hs hw).le
      · exact (by simp [turn,mul_comm]))
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detBDG s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (detBDE s w hs hw).le
      · exact (detBDI s w hs hw).le)

theorem dst12 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pF s w),(pG s w),(pR s w)} : Set P))) := by
  intro turn rootOK pB pD pE pL pR pF pG s w hs hw
  exact hull_separation _ _ (pG s w) (pF s w) (pL s w) (detGFL s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detGFL s w hs hw).le
      · exact (detGFE s w hs hw).le
      · exact (detGFB s w hs hw).ge
      · exact (detGFD s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detFGR s w hs hw).le)

theorem dst13 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P))) (interior (convexHull ℝ ({(pG s w),(pB s w),(pE s w),(pI s w)} : Set P))) := by
  intro turn rootOK pB pD pE pL pI pG s w hs hw
  exact hull_separation _ _ (pE s w) (pB s w) (pL s w) (detEBL s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detEBL s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detEBD s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (detBEG s w hs hw).le
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detBEI s w hs hw).le)

theorem dst23 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    Disjoint (interior (convexHull ℝ ({(pF s w),(pG s w),(pR s w)} : Set P))) (interior (convexHull ℝ ({(pG s w),(pB s w),(pE s w),(pI s w)} : Set P))) := by
  intro turn rootOK pB pE pI pR pF pG s w hs hw
  exact hull_separation _ _ (pF s w) (pG s w) (pR s w) (detFGR s w hs hw)
    (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (by simp [turn,mul_comm])
      · exact (detFGR s w hs hw).le)
    (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact (by simp [turn,mul_comm])
      · exact (detGFB s w hs hw).ge
      · exact (detGFE s w hs hw).le
      · exact (detGFI s w hs hw).le)

theorem good0 :
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    IsPolygonalPiece (convexHull ℝ ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P)) := by
  intro rootOK pA pD pJ pL s w hs hw
  apply finite_piece_set _ (by simp)
  exact positive_hull (a:=(pA s w)) (b:=(pJ s w)) (c:=(pL s w)) (by simp) (by simp) (by simp) (detAJL s w hs hw)

theorem inside0 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pC s w),(pB s w)} : Set P)) := by
  intro turn rootOK pA pB pC pD pJ pL s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact inside_triangle (detACB s w hs hw) (by simp [turn,mul_comm]) (detCBA s w hs hw).le (by simp [turn,mul_comm])
      · exact inside_triangle (detACB s w hs hw) (detACJ s w hs hw).ge (detCBJ s w hs hw).le (detBAJ s w hs hw).le
      · exact inside_triangle (detACB s w hs hw) (detACL s w hs hw).le (detCBL s w hs hw).le (detBAL s w hs hw).le
      · exact inside_triangle (detACB s w hs hw) (detACD s w hs hw).le (detCBD s w hs hw).le (detBAD s w hs hw).ge) (convex_convexHull ℝ _)

theorem fits0 :
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pB s w),(pF s w),(pT s w),(pD s w)} : Set P)) ⊆ square s := by
  intro rootOK pB pD pT pF s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact corners_in s w hs (detLIB s w hs hw).le (detIRB s w hs hw).le (detRTB s w hs hw).le (detTLB s w hs hw).le
      · exact corners_in s w hs (detLIF s w hs hw).le (detIRF s w hs hw).le (detRTF s w hs hw).ge (detTLF s w hs hw).le
      · exact corners_in s w hs (detLIT s w hs hw).le (detIRT s w hs hw).le (by simp [pT,mul_comm]) (by simp [pT])
      · exact corners_in s w hs (detLID s w hs hw).le (detIRD s w hs hw).le (detRTD s w hs hw).le (detTLD s w hs hw).ge) (square_convex s)

theorem good1 :
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    IsPolygonalPiece (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P)) := by
  intro rootOK pB pD pE pL s w hs hw
  apply finite_piece_set _ (by simp)
  exact positive_hull (a:=(pL s w)) (b:=(pE s w)) (c:=(pB s w)) (by simp) (by simp) (by simp) (detLEB s w hs hw)

theorem inside1 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pC s w),(pB s w)} : Set P)) := by
  intro turn rootOK pA pB pC pD pE pL s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact inside_triangle (detACB s w hs hw) (detACL s w hs hw).le (detCBL s w hs hw).le (detBAL s w hs hw).le
      · exact inside_triangle (detACB s w hs hw) (detACE s w hs hw).le (detCBE s w hs hw).ge (detBAE s w hs hw).le
      · exact inside_triangle (detACB s w hs hw) (detACB s w hs hw).le (by simp [turn,mul_comm]) (by simp [turn,mul_comm])
      · exact inside_triangle (detACB s w hs hw) (detACD s w hs hw).le (detCBD s w hs hw).le (detBAD s w hs hw).ge) (convex_convexHull ℝ _)

theorem fits1 :
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pL s w),(pE s w),(pB s w),(pD s w)} : Set P)) ⊆ square s := by
  intro rootOK pB pD pE pL s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact corners_in s w hs (by simp [pL]) (detIRL s w hs hw).le (detRTL s w hs hw).le (by simp [pL,mul_comm])
      · exact corners_in s w hs (detLIE s w hs hw).ge (detIRE s w hs hw).le (detRTE s w hs hw).le (detTLE s w hs hw).le
      · exact corners_in s w hs (detLIB s w hs hw).le (detIRB s w hs hw).le (detRTB s w hs hw).le (detTLB s w hs hw).le
      · exact corners_in s w hs (detLID s w hs hw).le (detIRD s w hs hw).le (detRTD s w hs hw).le (detTLD s w hs hw).ge) (square_convex s)

theorem good2 :
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    IsPolygonalPiece (convexHull ℝ ({(pJ s w),(pK s w),(pM s w)} : Set P)) := by
  intro rootOK pJ pK pM s w hs hw
  apply finite_piece_set _ (by simp)
  exact positive_hull (a:=(pJ s w)) (b:=(pK s w)) (c:=(pM s w)) (by simp) (by simp) (by simp) (detJKM s w hs hw)

theorem inside2 :
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pJ s w),(pK s w),(pM s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pC s w),(pB s w)} : Set P)) := by
  intro rootOK pA pB pC pJ pK pM s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact inside_triangle (detACB s w hs hw) (detACJ s w hs hw).ge (detCBJ s w hs hw).le (detBAJ s w hs hw).le
      · exact inside_triangle (detACB s w hs hw) (detACK s w hs hw).ge (detCBK s w hs hw).le (detBAK s w hs hw).le
      · exact inside_triangle (detACB s w hs hw) (detACM s w hs hw).le (detCBM s w hs hw).le (detBAM s w hs hw).le) (convex_convexHull ℝ _)

theorem fits2 :
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pF s w),(pG s w),(pR s w)} : Set P)) ⊆ square s := by
  intro rootOK pR pF pG s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl
      · exact corners_in s w hs (detLIF s w hs hw).le (detIRF s w hs hw).le (detRTF s w hs hw).ge (detTLF s w hs hw).le
      · exact corners_in s w hs (detLIG s w hs hw).le (detIRG s w hs hw).ge (detRTG s w hs hw).le (detTLG s w hs hw).le
      · exact corners_in s w hs (detLIR s w hs hw).le (by simp [pR,mul_comm]) (by simp [pR]) (detTLR s w hs hw).le) (square_convex s)

theorem good3 :
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    IsPolygonalPiece (convexHull ℝ ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P)) := by
  intro rootOK pC pE pK pM s w hs hw
  apply finite_piece_set _ (by simp)
  exact positive_hull (a:=(pK s w)) (b:=(pC s w)) (c:=(pE s w)) (by simp) (by simp) (by simp) (detKCE s w hs hw)

theorem inside3 :
    let _turn (a b p : P) : ℝ := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P)) ⊆ (convexHull ℝ ({(pA s w),(pC s w),(pB s w)} : Set P)) := by
  intro turn rootOK pA pB pC pE pK pM s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact inside_triangle (detACB s w hs hw) (detACK s w hs hw).ge (detCBK s w hs hw).le (detBAK s w hs hw).le
      · exact inside_triangle (detACB s w hs hw) (by simp [turn,mul_comm]) (by simp [turn,mul_comm]) (detBAC s w hs hw).le
      · exact inside_triangle (detACB s w hs hw) (detACE s w hs hw).le (detCBE s w hs hw).ge (detBAE s w hs hw).le
      · exact inside_triangle (detACB s w hs hw) (detACM s w hs hw).le (detCBM s w hs hw).le (detBAM s w hs hw).le) (convex_convexHull ℝ _)

theorem fits3 :
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ) (_hs : 0 < s) (_hw : rootOK w),
    (convexHull ℝ ({(pG s w),(pB s w),(pE s w),(pI s w)} : Set P)) ⊆ square s := by
  intro rootOK pB pE pI pG s w hs hw
  exact convexHull_min (by
      rintro z h; rcases h with rfl|rfl|rfl|rfl
      · exact corners_in s w hs (detLIG s w hs hw).le (detIRG s w hs hw).ge (detRTG s w hs hw).le (detTLG s w hs hw).le
      · exact corners_in s w hs (detLIB s w hs hw).le (detIRB s w hs hw).le (detRTB s w hs hw).le (detTLB s w hs hw).le
      · exact corners_in s w hs (detLIE s w hs hw).ge (detIRE s w hs hw).le (detRTE s w hs hw).le (detTLE s w hs hw).le
      · exact corners_in s w hs (by simp [pI,mul_comm]) (by simp [pI]) (detRTI s w hs hw).le (detTLI s w hs hw).le) (square_convex s)

theorem input_parameters :
    let rootOK (w : ℝ) : Prop := 48*w^4+24*w^2-13=0 ∧ 48*w^5+24*w^3-13*w=0 ∧ 0.572 ≤ w ∧ w ≤ 0.573 ∧ 0.572^2 ≤ w^2 ∧ w^2 ≤ 0.573^2 ∧ 0.572^3 ≤ w^3 ∧ w^3 ≤ 0.573^3
    ∃ s w : ℝ, 0 < s ∧ rootOK w ∧
    3*w^2+3/4 = Real.sqrt 3 ∧ s^2 = 3*Real.sqrt 3/4 := by
  intro rootOK
  let u := Real.sqrt 3
  have us : u^2=3 := Real.sq_sqrt (by norm_num)
  have ul : 1.732 ≤ u := by nlinarith [show 0 ≤ u from Real.sqrt_nonneg _]
  have uh : u ≤ 1.733 := by nlinarith
  let w := Real.sqrt (u/3-1/4)
  have ws : w^2=u/3-1/4 := Real.sq_sqrt (by linarith)
  have wl : 0.572 ≤ w := by nlinarith [show 0 ≤ w from Real.sqrt_nonneg _]
  have wh : w ≤ 0.573 := by nlinarith
  have fourth : 48*w^4+24*w^2-13=0 := by
    rw [show w^4=(w^2)^2 by ring,ws]; linarith only [us]
  have fifth : 48*w^5+24*w^3-13*w=0 := by linarith only [congrArg (fun x => x*w) fourth]
  exact ⟨Real.sqrt (3*u/4),w,Real.sqrt_pos.mpr (by linarith),
    ⟨fourth,fifth,wl,wh,pow_le_pow_left₀ (by norm_num) wl 2,pow_le_pow_left₀ (by linarith) wh 2,
      pow_le_pow_left₀ (by norm_num) wl 3,pow_le_pow_left₀ (by linarith) wh 3⟩,
    show 3*w^2+3/4=u by linarith, Real.sq_sqrt (by linarith)⟩

theorem affine_rotate (a b x y : ℝ) (norm : a^2+b^2=1) :
    ∃ g : P ≃ᵢ P, ∀ p : P, g p =
      !₂[x+a*(p 0-1)-b*p 1,y+b*(p 0-1)+a*p 1] := by
  let f (p : P) : P := !₂[x+a*(p 0-1)-b*p 1,y+b*(p 0-1)+a*p 1]
  let r (q : P) : P := !₂[1+a*(q 0-x)+b*(q 1-y),a*(q 1-y)-b*(q 0-x)]
  have lf : Function.LeftInverse r f := by
    intro p; ext i; fin_cases i <;> simp [r,f] <;> ring_nf <;>
      rw [show a^2=1-b^2 by linarith] <;> ring
  have rf : Function.RightInverse r f := by
    intro p; ext i; fin_cases i <;> simp [r,f] <;> ring_nf <;>
      rw [show a^2=1-b^2 by linarith] <;> ring
  have iso : Isometry f := by
    apply Isometry.of_dist_eq
    intro p q
    have H : dist (f p) (f q)^2 = dist p q ^ 2 := by
      rw [dist_sq,dist_sq]; simp [f]; ring_nf; rw [show a^2=1-b^2 by linarith]; ring
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp H
  exact ⟨⟨⟨f,r,lf,rf⟩,iso⟩,fun p => rfl⟩

theorem oriented_triangle :
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    ∀ (s w : ℝ) (_hw : 3*w^2+3/4=Real.sqrt 3)
    (_hs : s^2=3*Real.sqrt 3/4),
    ∃ g : P ≃ᵢ P, g '' regularPolygon 3 = convexHull ℝ ({pA s w,pC s w,pB s w}:Set P) := by
  intro pA pB pC s w hw hs
  let u := Real.sqrt 3
  have hu : u^2=3 := Real.sq_sqrt (by norm_num)
  have hw' : w^2=u/3-1/4 := by change 3*w^2+3/4=u at hw; linarith
  have hs' : s^2=3*u/4 := hs
  have norm : (s*u/3)^2+(2*s*u*w/3)^2=1 := by
    ring_nf
    rw [hw',hs',hu]
    ring_nf
    rw [hu]
    norm_num
  obtain ⟨g,hg⟩ := affine_rotate _ _ (pB s w 0) (pB s w 1) norm
  refine ⟨g,?_⟩
  let F := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  have eq := F.image_convexHull (range fun i : Fin 3 => vertex 3 i.val)
  rw [← range_comp] at eq
  refine eq.trans (congrArg (convexHull ℝ) ?_)
  obtain ⟨h0,h1,h2⟩ := three_vertices
  have vv : (fun i : Fin 3 => g (vertex 3 i.val)) = ![pB s w,pA s w,pC s w] := by
    funext i; fin_cases i <;> ext j <;> fin_cases j <;>
      simp [hg,h0,h1,h2,pA,pB,pC,hw,show Real.sqrt 3 = u from rfl] <;>
      ring_nf <;> try rw [hu] <;> ring
  change range (fun i : Fin 3 => g (vertex 3 i.val)) = _
  rw [vv]
  ext p
  simp
  <;> tauto

theorem pullback {A B S : Set P} {k : ℕ} (f : P ≃ᵢ P) (eq : f '' A = B)
    (h : DissectsInto B S k) : DissectsInto A S k := by
  obtain ⟨C,g,good,allC,sep,allG,sepG⟩ := h
  have back (j : Fin k) : (f.trans (g j)) '' (f.symm '' C j) = g j '' C j := by
    rw [image_image]
    simp
  refine ⟨fun j => f.symm '' C j,fun j => f.trans (g j),
    fun j => image_piece f.symm (good j),?_,?_,?_,?_⟩
  · rw [←image_iUnion,allC,←eq,image_image]; simp
  · intro j l ne
    have I (p : Fin k) : interior (f.symm '' C p) = f.symm '' interior (C p) :=
      (f.symm.toHomeomorph.image_interior _).symm
    rw [I,I]
    exact Set.disjoint_image_of_injective f.symm.injective (sep ne)
  · simpa only [back] using allG
  · intro j l ne; rw [back,back]; exact sepG ne

theorem four_partition {U V X Y Z : Set P}
    (c : Z ⊆ U ∪ V ∪ (X ∪ Y)) (a : U ⊆ Z) (b : V ⊆ Z) (d : X ⊆ Z) (e : Y ⊆ Z) :
    (⋃ i : Fin 4, ![U,V,X,Y] i) = Z := by
  ext p
  simp only [mem_iUnion,Fin.exists_fin_succ]
  constructor
  · intro hp
    rcases hp with h|h|h|h|h
    · exact a h
    · exact b h
    · exact d h
    · exact e h
    · obtain ⟨i,_⟩ := h; exact Fin.elim0 i
  · intro hp
    rcases c hp with (h|h)|(h|h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem four_separate {U V X Y : Set P}
    (a : Disjoint (interior U) (interior V)) (b : Disjoint (interior U) (interior X))
    (c : Disjoint (interior U) (interior Y)) (d : Disjoint (interior V) (interior X))
    (e : Disjoint (interior V) (interior Y)) (f : Disjoint (interior X) (interior Y)) :
    Pairwise fun i j : Fin 4 => Disjoint (interior (![U,V,X,Y] i)) (interior (![U,V,X,Y] j)) := by
  intro i j ne
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · exact a
  · exact b
  · exact c
  · exact a.symm
  · exact (ne rfl).elim
  · exact d
  · exact e
  · exact b.symm
  · exact d.symm
  · exact (ne rfl).elim
  · exact f
  · exact c.symm
  · exact e.symm
  · exact f.symm
  · exact (ne rfl).elim

theorem square_four :
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    ∀ (s w : ℝ) (_hs : 0 < s),
    square s ⊆ convexHull ℝ ({pL s w,pI s w,pR s w,pT s w}:Set P) := by
  intro pL pI pR pT s w hs
  rw [square_triangles hs]
  apply union_subset <;> apply convexHull_mono <;> rintro _ ⟨i,rfl⟩ <;>
    fin_cases i <;> simp [pL,pI,pR,pT]

theorem image_hull (g : P ≃ᵢ P) (X : Set P) :
    g '' convexHull ℝ X = convexHull ℝ (g '' X) :=
  g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull X

theorem move0 :
    let pA (s w : ℝ) : P := !₂[s*(-(w/2 + (3*w^2+3/4)/4)),s*(1-(1/4 + (3*w^2+3/4)*w/2))]
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pD (s _w : ℝ) : P := !₂[s*(0),s*(1/2)]
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pL (s _w : ℝ) : P := !₂[s*(0),s*(0)]
    let pT (s _w : ℝ) : P := !₂[s*(0),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    ∀ (s w : ℝ),
    (IsometryEquiv.constVSub (pT s w) : P ≃ᵢ P) '' (convexHull ℝ ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P)) = (convexHull ℝ ({(pB s w),(pF s w),(pT s w),(pD s w)} : Set P)) := by
  intro pA pB pD pJ pL pT pF s w
  rw [image_hull]
  apply congrArg (convexHull ℝ)
  let g : P ≃ᵢ P := IsometryEquiv.constVSub (pT s w)
  have e0 : g (pA s w) = (pB s w) := by
    change pT s w - (pA s w) = _
    ext j; fin_cases j <;> simp [pA,pB,pT] <;> ring
  have e1 : g (pJ s w) = (pF s w) := by
    change pT s w - (pJ s w) = _
    ext j; fin_cases j <;> simp [pJ,pF,pT] <;> ring
  have e2 : g (pL s w) = (pT s w) := by
    change pT s w - (pL s w) = _
    ext j; fin_cases j <;> simp [pL,pT] <;> ring
  have e3 : g (pD s w) = (pD s w) := by
    change pT s w - (pD s w) = _
    ext j; fin_cases j <;> simp [pD,pD,pT] <;> ring
  change g '' ({(pA s w),(pJ s w),(pL s w),(pD s w)} : Set P) = _
  simp only [Set.image_insert_eq,Set.image_singleton,e0,e1,e2,e3]

theorem move2 :
    let pJ (s w : ℝ) : P := !₂[s*(w-1),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    let pR (s _w : ℝ) : P := !₂[s*(1),s*(1)]
    let pF (s w : ℝ) : P := !₂[s*(1-w),s*(1)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ),
    (IsometryEquiv.vaddConst (!₂[s*(2-2*w),s]:P) : P ≃ᵢ P) '' (convexHull ℝ ({(pJ s w),(pK s w),(pM s w)} : Set P)) = (convexHull ℝ ({(pF s w),(pG s w),(pR s w)} : Set P)) := by
  intro pJ pK pM pR pF pG s w
  rw [image_hull]
  apply congrArg (convexHull ℝ)
  let g : P ≃ᵢ P := IsometryEquiv.vaddConst (!₂[s*(2-2*w),s]:P)
  have e0 : g (pJ s w) = (pF s w) := by
    change (pJ s w) + (!₂[s*(2-2*w),s]:P) = _
    ext j; fin_cases j <;> simp [pJ,pF] <;> ring
  have e1 : g (pK s w) = (pG s w) := by
    change (pK s w) + (!₂[s*(2-2*w),s]:P) = _
    ext j; fin_cases j <;> simp [pK,pG] <;> ring
  have e2 : g (pM s w) = (pR s w) := by
    change (pM s w) + (!₂[s*(2-2*w),s]:P) = _
    ext j; fin_cases j <;> simp [pM,pR] <;> ring
  change g '' ({(pJ s w),(pK s w),(pM s w)} : Set P) = _
  simp only [Set.image_insert_eq,Set.image_singleton,e0,e1,e2]

theorem move3 :
    let pB (s w : ℝ) : P := !₂[s*((w/2 + (3*w^2+3/4)/4)),s*((1/4 + (3*w^2+3/4)*w/2))]
    let pC (s w : ℝ) : P := !₂[s*(2*w-(w/2 + (3*w^2+3/4)/4)),s*(-(1/4 + (3*w^2+3/4)*w/2))]
    let pE (s w : ℝ) : P := !₂[s*(w),s*(0)]
    let pK (s w : ℝ) : P := !₂[s*(2*w-1),s*(-1/2)]
    let pM (s w : ℝ) : P := !₂[s*(2*w-1),s*(0)]
    let pI (s _w : ℝ) : P := !₂[s*(1),s*(0)]
    let pG (s _w : ℝ) : P := !₂[s*(1),s*(1/2)]
    ∀ (s w : ℝ),
    (IsometryEquiv.constVSub (!₂[2*s*w,0]:P) : P ≃ᵢ P) '' (convexHull ℝ ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P)) = (convexHull ℝ ({(pG s w),(pB s w),(pE s w),(pI s w)} : Set P)) := by
  intro pB pC pE pK pM pI pG s w
  rw [image_hull]
  apply congrArg (convexHull ℝ)
  let g : P ≃ᵢ P := IsometryEquiv.constVSub (!₂[2*s*w,0]:P)
  have e0 : g (pK s w) = (pG s w) := by
    change (!₂[2*s*w,0]:P) - (pK s w) = _
    ext j; fin_cases j <;> simp [pK,pG] <;> ring
  have e1 : g (pC s w) = (pB s w) := by
    change (!₂[2*s*w,0]:P) - (pC s w) = _
    ext j; fin_cases j <;> simp [pC,pB] <;> ring
  have e2 : g (pE s w) = (pE s w) := by
    change (!₂[2*s*w,0]:P) - (pE s w) = _
    ext j; fin_cases j <;> simp [pE,pE] <;> ring
  have e3 : g (pM s w) = (pI s w) := by
    change (!₂[2*s*w,0]:P) - (pM s w) = _
    ext j; fin_cases j <;> simp [pM,pI] <;> ring
  change g '' ({(pK s w),(pC s w),(pE s w),(pM s w)} : Set P) = _
  simp only [Set.image_insert_eq,Set.image_singleton,e0,e1,e2,e3]

theorem glue_four {A B U V X Y U' X' Y' : Set P} {f g h : P ≃ᵢ P}
    (uf : f '' U = U') (xg : g '' X = X') (yh : h '' Y = Y')
    (u : IsPolygonalPiece U) (v : IsPolygonalPiece V) (x : IsPolygonalPiece X) (y : IsPolygonalPiece Y)
    (src : (⋃ i : Fin 4, ![U,V,X,Y] i) = A)
    (sp : Pairwise fun i j : Fin 4 => Disjoint (interior (![U,V,X,Y] i)) (interior (![U,V,X,Y] j)))
    (dst : (⋃ i : Fin 4, ![U',V,X',Y'] i) = B)
    (dp : Pairwise fun i j : Fin 4 => Disjoint (interior (![U',V,X',Y'] i)) (interior (![U',V,X',Y'] j))) :
    DissectsInto A B 4 := by
  let C : Fin 4 → Set P := ![U,V,X,Y]
  let T : Fin 4 → Set P := ![U',V,X',Y']
  let G : Fin 4 → P ≃ᵢ P := ![f,IsometryEquiv.refl P,g,h]
  have eqG (i : Fin 4) : G i '' C i = T i := by
    fin_cases i
    · exact uf
    · exact Set.image_id V
    · exact xg
    · exact yh
  refine ⟨C,G,?_,src,sp,?_,?_⟩
  · intro j
    fin_cases j
    · exact u
    · exact v
    · exact x
    · exact y
  · simp only [eqG]; exact dst
  · intro i j ne
    rw [eqG,eqG]; exact dp ne

/- Dudeney's four-piece construction in the official circumradius-one model. -/
set_option maxHeartbeats 350000 in
theorem triangle_four : ∃ s : ℝ, 0 < s ∧ DissectsInto (regularPolygon 3) (square s) 4 := by
  obtain ⟨s,w,hs,hw,eq,side⟩ := input_parameters
  obtain ⟨f,orient⟩ := oriented_triangle s w eq side
  refine ⟨s,hs,pullback f orient ?_⟩
  refine glue_four (move0 s w) (move2 s w) (move3 s w)
    (good0 s w hs hw) (good1 s w hs hw) (good2 s w hs hw) (good3 s w hs hw) ?_ ?_ ?_ ?_
  · apply four_partition _ (inside0 s w hs hw) (inside1 s w hs hw) (inside2 s w hs hw) (inside3 s w hs hw)
    exact (cut0 s w hs hw).trans (union_subset_union (cut1 s w hs hw) (cut2 s w hs hw))
  · exact four_separate (src01 s w hs hw)
      (src02 s w hs hw)
      (src03 s w hs hw)
      (src12 s w hs hw)
      (src13 s w hs hw)
      (src23 s w hs hw)
  · apply four_partition _ (fits0 s w hs hw) (fits1 s w hs hw) (fits2 s w hs hw) (fits3 s w hs hw)
    intro z hz
    rcases cut3 s w hs hw (square_four s w hs hz) with u|v
    · rcases cut4 s w hs hw u with a|b
      · exact Or.inl (cut5 s w hs hw a)
      · exact Or.inr (Or.inr b)
    · exact Or.inr (Or.inl v)
  · exact four_separate (dst01 s w hs hw)
      (dst02 s w hs hw)
      (dst03 s w hs hw)
      (dst12 s w hs hw)
      (dst13 s w hs hw)
      (dst23 s w hs hw)

end Dudeney

theorem triangle_interval : 3 ≤ a 3 ∧ a 3 ≤ 4 := by
  let S := {k : ℕ | ∃ s : ℝ, 0 < s ∧ DissectsInto (regularPolygon 3) (square s) k}
  have known : 4 ∈ S := Dudeney.triangle_four
  change 3 ≤ sInf S ∧ sInf S ≤ 4
  refine ⟨?_,Nat.sInf_le known⟩
  obtain ⟨s,hs,h⟩ := show sInf S ∈ S from Nat.sInf_mem ⟨_,known⟩
  exact triangle_lower hs h

/-- Only the sixteen upper bounds for n = 5 through n = 20 remain. -/
def H1 : Prop := ∀ i : Fin 18, i ≠ 0 → i ≠ 1 → ∃ s : ℝ, 0<s ∧
  DissectsInto (regularPolygon (i.val+3)) (square s) (conjectured i)

/-- Only tuples passing all finite matching tests, forward and backward,
remain for the polygonal obstruction at other subrecord counts. -/
def H2 : Prop := ∀ (i : Fin 18) (k : ℕ) (s : ℝ), 0<s → 3≤k → k<conjectured i →
  volume (regularPolygon (i.val+3)) = ENNReal.ofReal (s^2) →
  ∀ g : Fin k → P ≃ᵢ P,
  (5 ≤ i.val+3 → ∃ j l, j ≠ l ∧ 0 < Real.sqrt 2*s-2 ∧
    Real.sqrt 2*s-2 ≤ dist (g j 0) (g l 0)) →
  (∀ (b : Bool) (x : P) (F D : Finset (P ≃ᵢ P)),
    (∀ u∈F, u x∈interior (if b then square s else regularPolygon (i.val+3))) →
    (∀ u∈F, ∀ j, (if b then (g j).symm else g j) (u x)∈(if b then regularPolygon (i.val+3) else square s) →
      u.trans (if b then (g j).symm else g j)∈D) → F.card≤D.card) →
  ¬ ∃ C : Fin k → Set P, (∀ j, IsPolygonalPiece (C j)) ∧ (⋃ j,C j)=regularPolygon (i.val+3) ∧
    (Pairwise fun j l => Disjoint (interior (C j)) (interior (C l))) ∧ (⋃ j,g j '' C j)=square s ∧
    (Pairwise fun j l => Disjoint (interior (g j '' C j)) (interior (g l '' C l)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a110312.main := by
  intro upper obstruction i
  by_cases idx4 : i = 1
  · subst i
    change a 4 = 1
    exact four_value
  let S := {k : ℕ | ∃ s : ℝ, 0<s ∧ DissectsInto (regularPolygon (i.val+3)) (square s) k}
  have known : conjectured i ∈ S := by
    by_cases tri : i = 0
    · subst i; exact Dudeney.triangle_four
    · exact upper i tri idx4
  change sInf S=conjectured i
  apply Nat.le_antisymm (Nat.sInf_le known)
  by_contra! less
  have att : sInf S∈S := Nat.sInf_mem ⟨_,known⟩
  generalize he : sInf S=k at att less
  obtain ⟨s,hs,h⟩ := att
  have ne : i.val+3 ≠ 4 := by
    intro eq
    exact idx4 (Fin.ext (by omega))
  have three := at_least_three (by omega : 3 ≤ i.val+3) ne hs h
  obtain ⟨g,C,good⟩ := motions_pass h
  exact obstruction i k s hs three less ((dissection_area h).trans (square_area hs)) g
    (fun hn => centers_apart hn hs g C) good C

end OMA.R_oeis_a110312_R1
