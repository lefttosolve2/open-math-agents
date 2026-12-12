-- Derived from proofs/mo-100554.lean on main
import OMAReductions.R_mo_100554_R1

/-!
Simple polygonal cycles admit recursive chord subdivisions, and the same subdivisions
triangulate the convex reference polygons. Compactness yields simultaneous tilings from
arbitrarily large patches and gives a uniform forbidden radius on a rational parameter box.
-/

open Set
open scoped BigOperators ENNReal
open OMA.S_mo_100554

namespace Mo100554

theorem tiles_mono {n : ℕ} {P : Fin n → Set Plane} {S U : Finset (Fin n)}
    (hSU : S ⊆ U) (hS : Tiles P S) : Tiles P U := by
  obtain ⟨T, cover, disjoint, kinds⟩ := hS
  refine ⟨T, cover, disjoint, ?_⟩
  intro Q hQ
  obtain ⟨i, hi, hcong⟩ := kinds Q hQ
  exact ⟨i, hSU hi, hcong⟩

theorem not_tiles_empty {n : ℕ} (P : Fin n → Set Plane) : ¬ Tiles P ∅ := by
  rintro ⟨T, cover, _, kinds⟩
  have h : (0 : Plane) ∈ ⋃ Q ∈ T, Q := by rw [cover]; trivial
  obtain ⟨Q, hQ, _⟩ := mem_iUnion₂.mp h
  obtain ⟨i, hi, _⟩ := kinds Q hQ
  exact Finset.notMem_empty i hi

theorem minimal_subset {n : ℕ} {P : Fin n → Set Plane} {S : Finset (Fin n)}
    (hS : Tiles P S) : ∃ U ⊆ S, IsMinimalTilingSet P U := by
  classical
  revert hS
  refine S.strongInductionOn ?_
  intro S ih hS
  by_cases hmin : IsMinimalTilingSet P S
  · exact ⟨S, Finset.Subset.rfl, hmin⟩
  · have hsmall : ∃ U, U ⊆ S ∧ U ≠ S ∧ Tiles P U := by
      simpa [IsMinimalTilingSet, hS] using hmin
    obtain ⟨U, hUS, hne, hU⟩ := hsmall
    have hproper : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hUS, hne⟩
    obtain ⟨V, hVU, hV⟩ := ih U hproper hU
    exact ⟨V, hVU.trans hUS, hV⟩

theorem maximal_forbidden_superset {n : ℕ} {edges : Finset (Finset (Fin n))}
    {S : Finset (Fin n)} (hS : IsForbidden edges S) :
    ∃ U, S ⊆ U ∧ IsMaximalForbidden edges U := by
  classical
  have aux (k : ℕ) (S : Finset (Fin n)) (hcard : n - S.card = k)
      (hS : IsForbidden edges S) : ∃ U, S ⊆ U ∧ IsMaximalForbidden edges U := by
    induction k using Nat.strong_induction_on generalizing S with
    | h k ih =>
      by_cases hmax : IsMaximalForbidden edges S
      · exact ⟨S, Finset.Subset.rfl, hmax⟩
      · have hbig : ∃ U, S ⊆ U ∧ IsForbidden edges U ∧ U ≠ S := by
          simpa [IsMaximalForbidden, hS] using hmax
        obtain ⟨U, hSU, hU, hne⟩ := hbig
        have hlt : S.card < U.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSU, Ne.symm hne⟩)
        have hle : U.card ≤ n := by
          simpa using Finset.card_le_univ U
        obtain ⟨V, hUV, hV⟩ := ih (n - U.card) (by omega) U rfl hU
        exact ⟨V, hSU.trans hUV, hV⟩
  exact aux _ S rfl hS

theorem clutter_of_minimal {n : ℕ} {P : Fin n → Set Plane}
    {edges : Finset (Finset (Fin n))}
    (h : ∀ S, S ∈ edges ↔ IsMinimalTilingSet P S) : IsClutter edges := by
  refine ⟨fun hempty => not_tiles_empty P ((h _).mp hempty).1, ?_⟩
  intro S hS U hU hSU
  by_contra hne
  exact ((h U).mp hU).2 S hSU hne ((h S).mp hS).1

theorem minimal_of_edges {n : ℕ} {P : Fin n → Set Plane}
    {edges : Finset (Finset (Fin n))} (hclutter : IsClutter edges)
    (hpos : ∀ E ∈ edges, Tiles P E)
    (hneg : ∀ F, IsMaximalForbidden edges F → ¬ Tiles P F) :
    ∀ S, S ∈ edges ↔ IsMinimalTilingSet P S := by
  have hsupport (S : Finset (Fin n)) : Tiles P S ↔ ∃ E ∈ edges, E ⊆ S := by
    constructor
    · intro hS
      by_contra hforbidden
      change IsForbidden edges S at hforbidden
      obtain ⟨U, hSU, hU⟩ := maximal_forbidden_superset hforbidden
      exact hneg U hU (tiles_mono hSU hS)
    · rintro ⟨E, hE, hES⟩
      exact tiles_mono hES (hpos E hE)
  intro S
  constructor
  · intro hS
    refine ⟨hpos S hS, ?_⟩
    intro U hUS hne hU
    obtain ⟨E, hE, hEU⟩ := (hsupport U).mp hU
    have hES : E = S := hclutter.2 E hE S hS (hEU.trans hUS)
    exact hne (Finset.Subset.antisymm hUS (hES ▸ hEU))
  · intro hS
    obtain ⟨E, hE, hES⟩ := (hsupport S).mp hS.1
    have heq : E = S := by
      by_contra hne
      exact hS.2 E hES hne (hpos E hE)
    exact heq ▸ hE

theorem isCompact_box {n : ℕ} (code : PatchCode n) :
    IsCompact {p : Parameters code | InBox code p} := by
  unfold InBox
  exact isCompact_pi_infinite fun v => isCompact_pi_infinite fun i =>
    isCompact_pi_infinite fun k => isCompact_Icc

theorem compact_assignment {ι X D : Type*} [TopologicalSpace X] [TopologicalSpace D]
    (K : Set X) (F : ι → Set D) (R : ι → ι → Set (X × D × D))
    (hK : IsCompact K) (hF : ∀ i, IsCompact (F i))
    (hFn : ∀ i, (F i).Nonempty) (hR : ∀ i j, IsClosed (R i j))
    (hfinite : ∀ I : Finset ι, ∃ p ∈ K, ∃ d : ι → D,
      (∀ i ∈ I, d i ∈ F i) ∧ ∀ i ∈ I, ∀ j ∈ I, (p, d i, d j) ∈ R i j) :
    ∃ p ∈ K, ∃ d : ι → D, (∀ i, d i ∈ F i) ∧ ∀ i j, (p, d i, d j) ∈ R i j := by
  classical
  let ambient : Set (X × (ι → D)) := K ×ˢ {d | ∀ i, d i ∈ F i}
  let V : ι × ι → Set (X × (ι → D)) := fun ij =>
    (fun z => (z.1, z.2 ij.1, z.2 ij.2)) ⁻¹' R ij.1 ij.2
  have hc : IsCompact ambient := hK.prod (isCompact_pi_infinite hF)
  have hv (ij : ι × ι) : IsClosed (V ij) :=
    (hR ij.1 ij.2).preimage (continuous_fst.prodMk
      (((continuous_apply ij.1).comp continuous_snd).prodMk
        ((continuous_apply ij.2).comp continuous_snd)))
  have hf (J : Finset (ι × ι)) : (ambient ∩ ⋂ ij ∈ J, V ij).Nonempty := by
    let I := J.image Prod.fst ∪ J.image Prod.snd
    obtain ⟨p, hp, d, hd, hrel⟩ := hfinite I
    let e : ι → D := fun i => if i ∈ I then d i else (hFn i).choose
    have he (i : ι) : e i ∈ F i := by
      by_cases hi : i ∈ I
      · simpa [e, hi] using hd i hi
      · simpa [e, hi] using (hFn i).choose_spec
    refine ⟨(p, e), ⟨hp, he⟩, ?_⟩
    simp only [mem_iInter]
    intro ij hij
    have h1 : ij.1 ∈ I := Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hij))
    have h2 : ij.2 ∈ I := Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hij))
    exact show (p, e ij.1, e ij.2) ∈ R ij.1 ij.2 by
      simpa [e, h1, h2] using hrel ij.1 h1 ij.2 h2
  obtain ⟨⟨p, d⟩, ⟨hp, hd⟩, hr⟩ := hc.inter_iInter_nonempty V hv hf
  exact ⟨p, hp, d, hd, fun i j => mem_iInter.mp hr (i, j)⟩

theorem isClosed_mem_faceHull {X : Type*} [TopologicalSpace X] {m : ℕ}
    (p : X → Fin m → Coordinates) (x : X → Coordinates)
    (hp : Continuous p) (hx : Continuous x) (face : Finset (Fin m)) :
    IsClosed {z : X | x z ∈ FaceHull (p z) face} := by
  let C := stdSimplex ℝ (Fin m)
  let W : Set (X × C) := {w | (∀ i, i ∉ face → w.2.val i = 0) ∧
    ∀ k, x w.1 k = ∑ i, w.2.val i * p w.1 i k}
  have hw (i : Fin m) : Continuous (fun w : X × C => w.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hW : IsClosed W := by
    have eqW : W = ((⋂ i, ⋂ _ : i ∉ face, {w : X × C | w.2.val i = 0}) ∩
      ⋂ k, {w : X × C | x w.1 k = ∑ i, w.2.val i * p w.1 i k}) := by
      ext w
      simp [W]
    rw [eqW]
    refine (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (hw i) continuous_const).inter (isClosed_iInter fun k => ?_)
    exact isClosed_eq ((continuous_apply k).comp (hx.comp continuous_fst))
      (continuous_finsetSum _ fun i _ => (hw i).mul
        ((continuous_apply k).comp ((continuous_apply i).comp (hp.comp continuous_fst))))
  convert isClosedMap_fst_of_compactSpace W hW using 1
  ext z
  constructor
  · rintro ⟨t, hnonneg, hzero, hsum, heq⟩
    exact ⟨(z, ⟨t, hnonneg, hsum⟩), ⟨hzero, heq⟩, rfl⟩
  · rintro ⟨⟨y, t⟩, ⟨hzero, heq⟩, rfl⟩
    exact ⟨t.val, t.property.1, hzero, t.property.2, heq⟩

theorem isClosed_mem_meshRegion {X : Type*} [TopologicalSpace X] {mesh : Mesh}
    (p : X → Fin mesh.vertexCount → Coordinates) (x : X → Coordinates)
    (hp : Continuous p) (hx : Continuous x) :
    IsClosed {z : X | x z ∈ MeshRegion mesh (p z)} := by
  have h : {z : X | x z ∈ MeshRegion mesh (p z)} =
      ⋃ f ∈ mesh.faces, {z : X | x z ∈ FaceHull (p z) f} := by
    ext z
    simp [MeshRegion]
  rw [h]
  exact isClosed_biUnion_finset fun f _ => isClosed_mem_faceHull p x hp hx f

theorem image_faceHull {m : ℕ} (p : Fin m → Coordinates) (face : Finset (Fin m))
    (A : Matrix (Fin 2) (Fin 2) ℝ) (t : Coordinates) :
    AffineCopy A t (FaceHull p face) =
      FaceHull (fun i k => (∑ j, A k j * p i j) + t k) face := by
  have commute (w : Fin m → ℝ) (hw : ∑ i, w i = 1) (k : Fin 2) :
      ∑ i, w i * ((∑ j, A k j * p i j) + t k) =
        (∑ j, A k j * (∑ i, w i * p i j)) + t k := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  ext x
  constructor
  · rintro ⟨y, ⟨w, hn, hz, hs, hy⟩, rfl⟩
    exact ⟨w, hn, hz, hs, fun k => by rw [commute w hs k]; simp_rw [hy]⟩
  · rintro ⟨w, hn, hz, hs, hx⟩
    refine ⟨fun k => ∑ i, w i * p i k, ⟨w, hn, hz, hs, fun _ => rfl⟩, ?_⟩
    funext k
    exact (commute w hs k).symm.trans (hx k).symm

theorem image_meshRegion {mesh : Mesh} (p : Fin mesh.vertexCount → Coordinates)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (t : Coordinates) :
    AffineCopy A t (MeshRegion mesh p) =
      MeshRegion mesh (fun i k => (∑ j, A k j * p i j) + t k) := by
  simp only [MeshRegion, AffineCopy, image_iUnion]
  congr 1
  funext f
  congr 1
  funext hf
  exact image_faceHull p f A t

noncomputable def planeCoordinates : Plane ≃ₜ Coordinates :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toHomeomorph

theorem planeCoordinates_apply (x : Plane) (i : Fin 2) : planeCoordinates x i = x i := rfl

theorem sqdist_coordinates (x y : Plane) :
    SquaredDistance (planeCoordinates x) (planeCoordinates y) = dist x y ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [SquaredDistance, planeCoordinates_apply, Real.dist_eq, sq_abs]

theorem coordinateInterior_eq (P : Set Coordinates) : CoordinateInterior P = interior P := by
  ext x
  let y := planeCoordinates.symm x
  have hy : planeCoordinates y = x := planeCoordinates.apply_symm_apply x
  rw [← hy]
  change planeCoordinates y ∈ CoordinateInterior P ↔
    y ∈ planeCoordinates ⁻¹' interior P
  rw [planeCoordinates.preimage_interior]
  constructor
  · rintro ⟨ε, hε, hεP⟩
    apply mem_interior_iff_mem_nhds.mpr
    refine Metric.mem_nhds_iff.mpr ⟨ε, hε, ?_⟩
    intro z hz
    refine hεP (planeCoordinates z) ?_
    rw [sqdist_coordinates, dist_comm]
    have hz' : dist z y < ε := hz
    nlinarith [dist_nonneg (x := z) (y := y)]
  · intro h
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    refine ⟨ε, hε, fun z hz => ?_⟩
    obtain ⟨u, rfl⟩ := planeCoordinates.surjective z
    apply hball
    change dist u y < ε
    rw [sqdist_coordinates, dist_comm] at hz
    nlinarith [dist_nonneg (x := u) (y := y)]

theorem orthogonal_transpose_mul (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsOrthogonalMatrix A) : A.transpose * A = 1 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply] using hA i j

theorem orthogonal_entry_bound (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsOrthogonalMatrix A) (i j : Fin 2) : |A i j| ≤ 1 := by
  have h := hA j j
  have h' : (A i j) ^ 2 ≤ ∑ k, A k j * A k j := by
    simpa [pow_two] using (Finset.single_le_sum (f := fun k => A k j * A k j)
      (fun k _ => mul_self_nonneg (A k j)) (Finset.mem_univ i))
  rw [h, if_pos rfl] at h'
  nlinarith [abs_nonneg (A i j), sq_abs (A i j)]

theorem affine_norm_sq (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsOrthogonalMatrix A) (x : Coordinates) :
    ∑ i, (∑ j, A i j * x j) ^ 2 = ∑ j, (x j) ^ 2 := by
  have h0 := hA 0 0
  have h1 := hA 1 1
  have h01 := hA 0 1
  simp [Fin.sum_univ_two] at h0 h1 h01 ⊢
  linear_combination (x 0)^2 * h0 + (x 1)^2 * h1 + 2 * x 0 * x 1 * h01

noncomputable def motionOfMatrix (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsOrthogonalMatrix A) (t : Coordinates) : Plane ≃ᵢ Plane := by
  let f : Plane →ₗ[ℝ] Plane := Matrix.toEuclideanLin A
  let g : Plane →ₗ[ℝ] Plane := Matrix.toEuclideanLin A.transpose
  have hgf : g.comp f = LinearMap.id := by
    dsimp [g, f]
    rw [← Matrix.toLpLin_mul_same, orthogonal_transpose_mul A hA, Matrix.toLpLin_one]
  have hfg : f.comp g = LinearMap.id := by
    dsimp [g, f]
    rw [← Matrix.toLpLin_mul_same,
      mul_eq_one_comm.mp (orthogonal_transpose_mul A hA), Matrix.toLpLin_one]
  have hnorm (x : Plane) : ‖f x‖ = ‖x‖ := by
    have H : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      exact affine_norm_sq A hA (planeCoordinates x)
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  let e : Plane ≃ₗᵢ[ℝ] Plane :=
    { toLinearEquiv := LinearEquiv.ofLinearMap f g hfg hgf
      norm_map' := hnorm }
  exact e.toIsometryEquiv.trans (IsometryEquiv.addRight (planeCoordinates.symm t))

theorem motionOfMatrix_coordinates (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsOrthogonalMatrix A) (t : Coordinates) (x : Plane) (k : Fin 2) :
    planeCoordinates (motionOfMatrix A hA t x) k = (∑ j, A k j * planeCoordinates x j) + t k :=
  rfl

theorem polygonCongruent_of_affineCongruent {P Q : Set Coordinates}
    (h : AffineCongruent P Q) :
    PolygonCongruent (planeCoordinates ⁻¹' P) (planeCoordinates ⁻¹' Q) := by
  obtain ⟨A, t, hA, rfl⟩ := h
  refine ⟨motionOfMatrix A hA t, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨planeCoordinates x, hx, ?_⟩
    funext k
    exact (motionOfMatrix_coordinates A hA t x k).symm
  · rintro ⟨z, hz, heq⟩
    refine ⟨planeCoordinates.symm z, by simpa using hz, planeCoordinates.injective ?_⟩
    funext k
    simpa [motionOfMatrix_coordinates] using congrFun heq k

theorem motion_matrix (motion : Plane ≃ᵢ Plane) :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (t : Coordinates),
      IsOrthogonalMatrix A ∧ ∀ x k, planeCoordinates (motion x) k =
        (∑ j, A k j * planeCoordinates x j) + t k := by
  let e := motion.toRealAffineIsometryEquiv
  let f := e.linearIsometryEquiv
  let A := Matrix.toEuclideanLin.symm f.toLinearEquiv.toLinearMap
  have hAx (x : Plane) (k : Fin 2) :
      f x k = ∑ j, A k j * x j := by
    change (f.toLinearEquiv.toLinearMap x) k = _
    rw [← Matrix.toEuclideanLin.apply_symm_apply f.toLinearEquiv.toLinearMap]
    rfl
  have hsingle (i k : Fin 2) : f (EuclideanSpace.single i 1) k = A k i := by
    rw [hAx]
    simp [mul_ite]
  refine ⟨A, planeCoordinates (motion 0), ?_, ?_⟩
  · intro i j
    have h := f.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_single_left] at h
    simp [dotProduct, hsingle, Fin.sum_univ_two] at h ⊢
    linear_combination h
  · intro x k
    have h := e.map_vadd (0 : Plane) x
    change e (x + 0) = f x + e 0 at h
    rw [add_zero] at h
    change e x k = _ + e 0 k
    rw [h]
    exact congrArg (fun z : ℝ => z + e 0 k) (hAx x k)

theorem affineCongruent_of_polygonCongruent {P Q : Set Coordinates}
    (h : PolygonCongruent (planeCoordinates ⁻¹' P) (planeCoordinates ⁻¹' Q)) :
    AffineCongruent P Q := by
  obtain ⟨motion, hmotion⟩ := h
  obtain ⟨A, t, hA, ht⟩ := motion_matrix motion
  refine ⟨A, t, hA, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h₁ : planeCoordinates.symm x ∈ planeCoordinates ⁻¹' P := by simpa using hx
    have h₂ : motion (planeCoordinates.symm x) ∈ planeCoordinates ⁻¹' Q := by
      rw [← hmotion]
      exact mem_image_of_mem motion h₁
    have heq : planeCoordinates (motion (planeCoordinates.symm x)) =
        fun k => (∑ j, A k j * x j) + t k := by
      funext k
      simpa only [Homeomorph.apply_symm_apply] using ht (planeCoordinates.symm x) k
    change planeCoordinates (motion (planeCoordinates.symm x)) ∈ Q at h₂
    simpa only [heq] using h₂
  · intro hy
    have h₁ : planeCoordinates.symm y ∈ planeCoordinates ⁻¹' Q := by simpa using hy
    rw [← hmotion] at h₁
    obtain ⟨x, hx, heq⟩ := h₁
    refine ⟨planeCoordinates x, hx, ?_⟩
    funext k
    change (∑ j, A k j * planeCoordinates x j) + t k = y k
    rw [← ht x k, heq, Homeomorph.apply_symm_apply]

def triangleUV : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 + z.2 ≤ 1}

def triangleMap (a b c : Coordinates) (z : ℝ × ℝ) : Coordinates :=
  fun k => a k + (b k - a k) * z.1 + (c k - a k) * z.2

noncomputable def triangleInverse (a b c x : Coordinates) : ℝ × ℝ :=
  (doubledSignedArea a x c / doubledSignedArea a b c,
    doubledSignedArea a b x / doubledSignedArea a b c)

theorem triangleMap_continuous (a b c : Coordinates) : Continuous (triangleMap a b c) := by
  apply continuous_pi
  intro k
  unfold triangleMap
  fun_prop

theorem doubledSignedArea_continuous {X : Type*} [TopologicalSpace X]
    (a b c : X → Coordinates) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) : Continuous (fun x => doubledSignedArea (a x) (b x) (c x)) := by
  unfold doubledSignedArea
  fun_prop

theorem triangleInverse_continuous {X : Type*} [TopologicalSpace X]
    (a b c x : X → Coordinates) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hx : Continuous x)
    (hd : ∀ z, doubledSignedArea (a z) (b z) (c z) ≠ 0) :
    Continuous (fun z => triangleInverse (a z) (b z) (c z) (x z)) := by
  exact ((doubledSignedArea_continuous a x c ha hx hc).div
    (doubledSignedArea_continuous a b c ha hb hc) hd).prodMk
    ((doubledSignedArea_continuous a b x ha hb hx).div
      (doubledSignedArea_continuous a b c ha hb hc) hd)

noncomputable def triangleHomeomorph (a b c : Coordinates)
    (hd : doubledSignedArea a b c ≠ 0) : (ℝ × ℝ) ≃ₜ Coordinates where
  toFun := triangleMap a b c
  invFun := triangleInverse a b c
  left_inv := by
    intro z
    apply Prod.ext
    all_goals
      dsimp [triangleInverse, triangleMap]
      field_simp [hd]
      simp only [doubledSignedArea, triangleMap]
      ring
  right_inv := by
    intro x
    funext k
    fin_cases k <;> dsimp [triangleMap, triangleInverse]
    all_goals
      field_simp [hd]
      simp only [doubledSignedArea]
      ring
  continuous_toFun := triangleMap_continuous a b c
  continuous_invFun := triangleInverse_continuous _ _ _ _
    continuous_const continuous_const continuous_const continuous_id (fun _ => hd)

theorem interior_triangleUV :
    interior triangleUV = {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < 1} := by
  let sumChart : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun z => (z.1 + z.2, z.2)
      invFun := fun z => (z.1 - z.2, z.2)
      left_inv := fun z => Prod.ext (add_sub_cancel_right z.1 z.2) rfl
      right_inv := fun z => Prod.ext (sub_add_cancel z.1 z.2) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hopen : IsOpenMap (fun z : ℝ × ℝ => z.1 + z.2) :=
    isOpenMap_fst.comp sumChart.isOpenMap
  have hUV : triangleUV = ((Prod.fst ⁻¹' Ici 0 ∩ Prod.snd ⁻¹' Ici 0) ∩
      (fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Iic 1) := by
    ext z
    simp [triangleUV, and_assoc]
  rw [hUV, interior_inter, interior_inter,
    ← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst,
    ← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd,
    ← hopen.preimage_interior_eq_interior_preimage (by fun_prop),
    interior_Ici, interior_Iic]
  ext z
  simp [and_assoc]

theorem faceHull_eq_triangle {m : ℕ} (p : Fin m → Coordinates)
    {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    FaceHull p {i, j, k} = triangleMap (p i) (p j) (p k) '' triangleUV := by
  classical
  have sum3 (w : Fin m → ℝ) (hw : ∀ l, l ∉ ({i, j, k} : Finset (Fin m)) → w l = 0) :
      ∑ l, w l = w i + w j + w k := by
    rw [← Finset.sum_subset (Finset.subset_univ {i, j, k}) (fun l _ hl => hw l hl)]
    simp [hij, hik, hjk, add_assoc]
  have sum3mul (w : Fin m → ℝ) (hw : ∀ l, l ∉ ({i, j, k} : Finset (Fin m)) → w l = 0)
      (u : Fin 2) :
      ∑ l, w l * p l u = w i * p i u + w j * p j u + w k * p k u :=
    sum3 _ (fun l hl => by simp [hw l hl])
  ext x
  constructor
  · rintro ⟨w, hn, hz, hs, he⟩
    rw [sum3 w hz] at hs
    refine ⟨(w j, w k), ⟨hn j, hn k, by linarith [hn i]⟩, ?_⟩
    funext u
    rw [he u, sum3mul w hz u]
    have hi : w i = 1 - w j - w k := by linarith
    rw [hi]
    dsimp [triangleMap]
    ring
  · rintro ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, rfl⟩
    let w : Fin m → ℝ := fun l => if l = i then 1 - u - v else if l = j then u else
      if l = k then v else 0
    have hw (l : Fin m) (hl : l ∉ ({i, j, k} : Finset (Fin m))) : w l = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [w, hl.1, hl.2.1, hl.2.2]
    have hi : w i = 1 - u - v := by simp [w]
    have hj : w j = u := by simp [w, Ne.symm hij]
    have hk : w k = v := by simp [w, Ne.symm hik, Ne.symm hjk]
    refine ⟨w, ?_, hw, ?_, ?_⟩
    · intro l
      dsimp [w]
      split_ifs
      · change u + v ≤ 1 at huv
        linarith
      · exact hu
      · exact hv
      · rfl
    · rw [sum3 w hw, hi, hj, hk]
      ring
    · intro l
      rw [sum3mul w hw l, hi, hj, hk]
      dsimp [triangleMap]
      ring

theorem isOpen_mem_interior_triangle {X : Type*} [TopologicalSpace X] {m : ℕ}
    (p : X → Fin m → Coordinates) (x : X → Coordinates)
    (hp : Continuous p) (hx : Continuous x) {i j k : Fin m}
    (hd : ∀ z, doubledSignedArea (p z i) (p z j) (p z k) ≠ 0)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsOpen {z : X | x z ∈ interior (FaceHull (p z) {i, j, k})} := by
  have hpost (z : X) :
      x z ∈ interior (FaceHull (p z) {i, j, k}) ↔
      triangleInverse (p z i) (p z j) (p z k) (x z) ∈ interior triangleUV := by
    rw [faceHull_eq_triangle _ hij hik hjk]
    let e := triangleHomeomorph (p z i) (p z j) (p z k) (hd z)
    change x z ∈ interior (e '' triangleUV) ↔ e.symm (x z) ∈ interior triangleUV
    rw [← e.image_interior, ← Homeomorph.preimage_symm]
    rfl
  have heq : {z : X | x z ∈ interior (FaceHull (p z) {i, j, k})} =
      (fun z => triangleInverse (p z i) (p z j) (p z k) (x z)) ⁻¹' interior triangleUV := by
    ext z
    exact hpost z
  rw [heq]
  exact isOpen_interior.preimage (triangleInverse_continuous _ _ _ _
    ((continuous_apply i).comp hp) ((continuous_apply j).comp hp)
    ((continuous_apply k).comp hp) hx hd)

theorem isOpen_mem_interior_triangle_local {X : Type*} [TopologicalSpace X] {m : ℕ}
    (p : X → Fin m → Coordinates) (x : X → Coordinates)
    (hp : Continuous p) (hx : Continuous x) {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsOpen {z : X | doubledSignedArea (p z i) (p z j) (p z k) ≠ 0 ∧
      x z ∈ interior (FaceHull (p z) {i, j, k})} := by
  let V : Set X := {z | doubledSignedArea (p z i) (p z j) (p z k) ≠ 0}
  have hV : IsOpen V := (isClosed_eq (doubledSignedArea_continuous _ _ _
    ((continuous_apply i).comp hp) ((continuous_apply j).comp hp) ((continuous_apply k).comp hp))
    continuous_const).isOpen_compl
  have ho := isOpen_mem_interior_triangle (p ∘ (Subtype.val : V → X)) (x ∘ Subtype.val)
    (hp.comp continuous_subtype_val) (hx.comp continuous_subtype_val)
    (fun z => z.property) hij hik hjk
  convert hV.isOpenMap_subtype_val _ ho using 1
  ext z
  constructor
  · rintro ⟨hd, hm⟩
    exact ⟨⟨z, hd⟩, hm, rfl⟩
  · rintro ⟨⟨z, hd⟩, hm, rfl⟩
    exact ⟨hd, hm⟩

theorem isClosed_faceHull {m : ℕ} (p : Fin m → Coordinates) (f : Finset (Fin m)) :
    IsClosed (FaceHull p f) :=
  isClosed_mem_faceHull (fun _ => p) id continuous_const continuous_id f

theorem exists_in_face_interiors {mesh mesh' : Mesh}
    (p : Fin mesh.vertexCount → Coordinates) (q : Fin mesh'.vertexCount → Coordinates)
    (h : ¬ Disjoint (interior (MeshRegion mesh p)) (interior (MeshRegion mesh' q))) :
    ∃ f ∈ mesh.faces, ∃ g ∈ mesh'.faces, ∃ x : Coordinates,
      x ∈ interior (FaceHull p f) ∧ x ∈ interior (FaceHull q g) := by
  have hd (m : Mesh) (v : Fin m.vertexCount → Coordinates) :
      Dense (⋂ f ∈ m.faces, (frontier (FaceHull v f))ᶜ) := by
    exact dense_biInter_of_isOpen (S := (↑m.faces : Set (Finset (Fin m.vertexCount))))
      (fun _ _ => isClosed_frontier.isOpen_compl) m.faces.finite_toSet.countable
      (fun f _ => interior_eq_empty_iff_dense_compl.mp (interior_frontier (isClosed_faceHull v f)))
  let O := interior (MeshRegion mesh p) ∩ interior (MeshRegion mesh' q)
  have hopen : IsOpen O := isOpen_interior.inter isOpen_interior
  have hnonempty : O.Nonempty := not_disjoint_iff_nonempty_inter.mp h
  have hd' := (hd mesh p).inter_of_isOpen_left (hd mesh' q)
    (isOpen_biInter_finset fun _ _ => isClosed_frontier.isOpen_compl)
  obtain ⟨x, ⟨hxp, hxq⟩, ⟨hp', hq'⟩⟩ := hd'.inter_open_nonempty O hopen hnonempty
  have hxpi := interior_subset hxp
  have hxqi := interior_subset hxq
  obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hxpi
  obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp hxqi
  refine ⟨f, hf, g, hg, x, ?_, ?_⟩
  · have hn := mem_iInter₂.mp hp' f hf
    exact (by
      by_contra hn'
      exact hn ⟨subset_closure hxf, hn'⟩)
  · have hn := mem_iInter₂.mp hq' g hg
    exact (by
      by_contra hn'
      exact hn ⟨subset_closure hxg, hn'⟩)

theorem isClosed_disjoint_meshRegion {X : Type*} [TopologicalSpace X] {mesh mesh' : Mesh}
    (p : X → Fin mesh.vertexCount → Coordinates) (q : X → Fin mesh'.vertexCount → Coordinates)
    (hp : Continuous p) (hq : Continuous q)
    (hmesh : ∀ z, ∀ f ∈ mesh.faces, ∃ i j k, f = {i, j, k} ∧
      doubledSignedArea (p z i) (p z j) (p z k) ≠ 0)
    (hmesh' : ∀ z, ∀ f ∈ mesh'.faces, ∃ i j k, f = {i, j, k} ∧
      doubledSignedArea (q z i) (q z j) (q z k) ≠ 0) :
    IsClosed {z : X | Disjoint (interior (MeshRegion mesh (p z)))
      (interior (MeshRegion mesh' (q z)))} := by
  classical
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨f, hf, g, hg, x, hxf, hxg⟩ := exists_in_face_interiors (p z) (q z) hz
  obtain ⟨i, j, k, rfl, hdet⟩ := hmesh z f hf
  obtain ⟨i', j', k', rfl, hdet'⟩ := hmesh' z g hg
  have distinct {a b c : Coordinates} (hd : doubledSignedArea a b c ≠ 0) :
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    refine ⟨fun h => hd ?_, fun h => hd ?_, fun h => hd ?_⟩
    all_goals
      subst_vars
      simp [doubledSignedArea] <;> ring
  obtain ⟨hij, hik, hjk⟩ := distinct hdet
  obtain ⟨hij', hik', hjk'⟩ := distinct hdet'
  have O₁ := isOpen_mem_interior_triangle_local p (fun _ => x) hp continuous_const
    (fun h => hij (congrArg (p z) h)) (fun h => hik (congrArg (p z) h))
    (fun h => hjk (congrArg (p z) h))
  have O₂ := isOpen_mem_interior_triangle_local q (fun _ => x) hq continuous_const
    (fun h => hij' (congrArg (q z) h)) (fun h => hik' (congrArg (q z) h))
    (fun h => hjk' (congrArg (q z) h))
  refine Filter.mem_of_superset ((O₁.inter O₂).mem_nhds ⟨⟨hdet, hxf⟩, ⟨hdet', hxg⟩⟩) ?_
  rintro w ⟨⟨_, hw⟩, ⟨_, hw'⟩⟩
  apply not_disjoint_iff_nonempty_inter.mpr
  have hsub : FaceHull (p w) {i, j, k} ⊆ MeshRegion mesh (p w) :=
    fun a ha => mem_iUnion₂.mpr ⟨_, hf, ha⟩
  have hsub' : FaceHull (q w) {i', j', k'} ⊆ MeshRegion mesh' (q w) :=
    fun a ha => mem_iUnion₂.mpr ⟨_, hg, ha⟩
  exact ⟨x, interior_mono hsub hw, interior_mono hsub' hw'⟩

theorem orthogonal_det_ne_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsOrthogonalMatrix A) :
    A.det ≠ 0 := by
  have h := congrArg Matrix.det (orthogonal_transpose_mul A hA)
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  intro hz
  simp [hz] at h

def placePoint (A : Matrix (Fin 2) (Fin 2) ℝ) (t x : Coordinates) : Coordinates :=
  fun k => (∑ j, A k j * x j) + t k

theorem placePoint_continuous {X : Type*} [TopologicalSpace X]
    (A : X → Matrix (Fin 2) (Fin 2) ℝ) (t x : X → Coordinates)
    (hA : Continuous A) (ht : Continuous t) (hx : Continuous x) :
    Continuous (fun z => placePoint (A z) (t z) (x z)) := by
  apply continuous_pi
  intro k
  exact (continuous_finsetSum _ fun j _ =>
    ((continuous_apply_apply k j).comp hA).mul ((continuous_apply j).comp hx)).add
    ((continuous_apply k).comp ht)

theorem doubledSignedArea_placePoint (A : Matrix (Fin 2) (Fin 2) ℝ)
    (t a b c : Coordinates) :
    doubledSignedArea (placePoint A t a) (placePoint A t b) (placePoint A t c) =
      A.det * doubledSignedArea a b c := by
  simp [doubledSignedArea, placePoint, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem placed_mesh_faces {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (h : MeshEmbedding mesh p) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : IsOrthogonalMatrix A) (t : Coordinates) :
    ∀ f ∈ mesh.faces, ∃ i j k, f = {i, j, k} ∧
      doubledSignedArea (placePoint A t (p i)) (placePoint A t (p j))
        (placePoint A t (p k)) ≠ 0 := by
  intro f hf
  obtain ⟨i, j, k, hijk, hd⟩ := h.2.1 f hf
  refine ⟨i, j, k, hijk, ?_⟩
  rw [doubledSignedArea_placePoint]
  exact mul_ne_zero (orthogonal_det_ne_zero A hA) hd

theorem translation_close {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    {B : ℝ} (hB : 0 ≤ B) (hverts : ∀ i, SquaredDistance (p i) 0 ≤ B ^ 2)
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsOrthogonalMatrix A) {t x : Coordinates}
    (h : x ∈ AffineCopy A t (MeshRegion mesh p)) (k : Fin 2) : |x k - t k| ≤ B := by
  rw [image_meshRegion] at h
  obtain ⟨f, _, hxf⟩ := mem_iUnion₂.mp h
  obtain ⟨w, hn, _, hs, hx⟩ := hxf
  have hvertex (i : Fin mesh.vertexCount) : |∑ j, A k j * p i j| ≤ B := by
    have hu := Finset.single_le_sum (f := fun l => (∑ j, A l j * p i j) ^ 2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ k)
    rw [affine_norm_sq A hA] at hu
    have hv := hverts i
    simp only [SquaredDistance, Pi.zero_apply, sub_zero] at hv
    have habs : 0 ≤ |∑ j, A k j * p i j| := abs_nonneg _
    have hsquare := sq_abs (∑ j, A k j * p i j)
    nlinarith
  have heq : x k - t k = ∑ i, w i * ∑ j, A k j * p i j := by
    rw [hx k]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul, add_sub_cancel_right]
  rw [heq]
  calc
    _ ≤ ∑ i, |w i * ∑ j, A k j * p i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, w i * B := Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (hn i)]
      exact mul_le_mul_of_nonneg_left (hvertex i) (hn i)
    _ = B := by rw [← Finset.sum_mul, hs, one_mul]

abbrev Orthogonal2 := {A : Matrix (Fin 2) (Fin 2) ℝ // IsOrthogonalMatrix A}

abbrev Placement (n : ℕ) := Fin n × (Orthogonal2 × Coordinates)

theorem isCompact_orthogonal :
    IsCompact {A : Matrix (Fin 2) (Fin 2) ℝ | IsOrthogonalMatrix A} := by
  let B : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    {A | ∀ i j, A i j ∈ Icc (-1 : ℝ) 1}
  have hc : IsCompact B := isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
    isCompact_Icc
  apply hc.of_isClosed_subset
  · have eqO : {A : Matrix (Fin 2) (Fin 2) ℝ | IsOrthogonalMatrix A} =
        ⋂ i, ⋂ j, {A | (∑ k, A k i * A k j) = if i = j then 1 else 0} := by
      ext A
      simp [IsOrthogonalMatrix]
    rw [eqO]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_finsetSum _ fun k _ =>
        (continuous_apply_apply k i).mul (continuous_apply_apply k j)) continuous_const
  · intro A hA i j
    exact abs_le.mp (orthogonal_entry_bound A hA i j)

instance : CompactSpace Orthogonal2 := isCompact_iff_compactSpace.mp isCompact_orthogonal

def placementRegion {n : ℕ} {code : PatchCode n} (p : Parameters code)
    (d : Placement n) : Set Coordinates :=
  AffineCopy d.2.1.val d.2.2 (MeshRegion (code.mesh d.1) (p d.1))

theorem isClosed_by_finite_label {X L : Type*} [TopologicalSpace X] [TopologicalSpace L]
    [T1Space L] [Finite L] (label : X → L) (hl : Continuous label)
    (U : L → Set X) (hU : ∀ l, IsClosed (U l)) :
    IsClosed {z : X | z ∈ U (label z)} := by
  have heq : {z : X | z ∈ U (label z)} = ⋃ l, ({z | label z = l} ∩ U l) := by
    ext z
    simp
  rw [heq]
  exact isClosed_iUnion_of_finite fun l => (isClosed_eq hl continuous_const).inter (hU l)

theorem isClosed_placement_cover {n : ℕ} {code : PatchCode n}
    (x : Coordinates) :
    IsClosed {z : Parameters code × Placement n | x ∈ placementRegion z.1 z.2} := by
  let U (v : Fin n) : Set (Parameters code × Placement n) := {z |
    x ∈ AffineCopy z.2.2.1.val z.2.2.2 (MeshRegion (code.mesh v) (z.1 v))}
  apply isClosed_by_finite_label (fun z => z.2.1) continuous_snd.fst U
  intro v
  have heq : U v = {z | x ∈ MeshRegion (code.mesh v)
      (fun i => placePoint z.2.2.1.val z.2.2.2 (z.1 v i))} := by
    ext z
    change x ∈ AffineCopy _ _ _ ↔ _
    rw [image_meshRegion]
    rfl
  rw [heq]
  refine isClosed_mem_meshRegion _ _ (continuous_pi fun i => ?_) continuous_const
  exact placePoint_continuous _ _ _ (continuous_subtype_val.comp continuous_snd.snd.fst)
    continuous_snd.snd.snd ((continuous_apply i).comp ((continuous_apply v).comp continuous_fst))

theorem isClosed_placement_disjoint {n : ℕ} {code : PatchCode n} {X : Type*}
    [TopologicalSpace X] (p : X → Parameters code) (hp : Continuous p)
    (hmesh : ∀ z v, MeshEmbedding (code.mesh v) (p z v))
    (d e : X → Placement n) (hd : Continuous d) (he : Continuous e) :
    IsClosed {z | Disjoint (interior (placementRegion (p z) (d z)))
      (interior (placementRegion (p z) (e z)))} := by
  let U (v w : Fin n) : Set X := {z | Disjoint
    (interior (AffineCopy (d z).2.1.val (d z).2.2 (MeshRegion (code.mesh v) (p z v))))
    (interior (AffineCopy (e z).2.1.val (e z).2.2 (MeshRegion (code.mesh w) (p z w))))}
  apply isClosed_by_finite_label (fun z => ((d z).1, (e z).1)) (hd.fst.prodMk he.fst)
    (fun vw => U vw.1 vw.2)
  rintro ⟨v, w⟩
  have heq : U v w = {z | Disjoint
      (interior (MeshRegion (code.mesh v) (fun i => placePoint (d z).2.1.val (d z).2.2 (p z v i))))
      (interior (MeshRegion (code.mesh w) (fun i => placePoint (e z).2.1.val (e z).2.2 (p z w i))))} := by
    ext z
    change Disjoint
      (interior (AffineCopy (d z).2.1.val (d z).2.2 (MeshRegion (code.mesh v) (p z v))))
      (interior (AffineCopy (e z).2.1.val (e z).2.2 (MeshRegion (code.mesh w) (p z w)))) ↔ _
    rw [image_meshRegion, image_meshRegion]
    rfl
  rw [heq]
  refine isClosed_disjoint_meshRegion _ _ (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
    (fun z => placed_mesh_faces (hmesh z v) _ (d z).2.1.property _) (fun z =>
      placed_mesh_faces (hmesh z w) _ (e z).2.1.property _)
  · exact placePoint_continuous _ _ _ (continuous_subtype_val.comp hd.snd.fst)
      hd.snd.snd ((continuous_apply i).comp ((continuous_apply v).comp hp))
  · exact placePoint_continuous _ _ _ (continuous_subtype_val.comp he.snd.fst)
      he.snd.snd ((continuous_apply i).comp ((continuous_apply w).comp hp))

theorem patch_select {n : ℕ} {code : PatchCode n} {p : Parameters code}
    {S : Finset (Fin n)} {r : ℕ} (h : HasPatch code p S r) :
    ∃ d : {x : Coordinates // ∀ k, |x k| ≤ (r : ℝ)} → Placement n,
      (∀ x, (d x).1 ∈ S ∧ x.val ∈ placementRegion p (d x)) ∧
      ∀ x y, d x = d y ∨
        Disjoint (interior (placementRegion p (d x))) (interior (placementRegion p (d y))) := by
  classical
  obtain ⟨m, kind, A, t, _, hkind, hd, hc⟩ := h
  let pick (x : {x : Coordinates // ∀ k, |x k| ≤ (r : ℝ)}) := (hc x.val x.property).choose
  let d x : Placement n := (kind (pick x), ⟨A (pick x), (hkind (pick x)).2.1⟩, t (pick x))
  refine ⟨d, fun x => ⟨(hkind (pick x)).1, (hc x.val x.property).choose_spec⟩, ?_⟩
  intro x y
  by_cases hxy : pick x = pick y
  · left
    simp only [d, hxy]
  · right
    simpa only [coordinateInterior_eq, d, placementRegion] using hd (pick x) (pick y) hxy

theorem tiles_of_placements {n : ℕ} {code : PatchCode n} {p : Parameters code}
    {S : Finset (Fin n)} (d : Coordinates → Placement n)
    (hs : ∀ x, (d x).1 ∈ S) (hx : ∀ x, x ∈ placementRegion p (d x))
    (hd : ∀ x y, d x = d y ∨
      Disjoint (interior (placementRegion p (d x))) (interior (placementRegion p (d y)))) :
    Tiles (fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) S := by
  let Q (x : Coordinates) : Set Plane := planeCoordinates ⁻¹' placementRegion p (d x)
  refine ⟨range Q, ?_, ?_, ?_⟩
  · apply eq_univ_of_forall
    intro x
    exact mem_iUnion₂.mpr ⟨Q (planeCoordinates x), mem_range_self _, hx (planeCoordinates x)⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    rcases hd x y with heq | hd'
    · exact False.elim (hxy (congrArg (fun a => planeCoordinates ⁻¹' placementRegion p a) heq))
    · dsimp [Q]
      rw [← planeCoordinates.preimage_interior, ← planeCoordinates.preimage_interior]
      exact hd'.preimage planeCoordinates
  · rintro _ ⟨x, rfl⟩
    refine ⟨(d x).1, hs x, polygonCongruent_of_affineCongruent ?_⟩
    exact ⟨(d x).2.1.val, (d x).2.2, (d x).2.1.property, rfl⟩

theorem simultaneous_tilings {n : ℕ} (code : PatchCode n)
    (edges : Finset (Finset (Fin n))) (K : Set (Parameters code))
    (hK : IsCompact K) (hmesh : ∀ p ∈ K, ∀ v, MeshEmbedding (code.mesh v) (p v))
    (hverts : ∀ p ∈ K, ∀ v i, SquaredDistance (p v i) 0 ≤ (code.radiusBound : ℝ) ^ 2)
    (hpatch : ∀ r : ℕ, 0 < r → ∃ p ∈ K, ∀ E ∈ edges, HasPatch code p E r) :
    ∃ p ∈ K, ∀ E ∈ edges,
      Tiles (fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) E := by
  classical
  let I := {E : Finset (Fin n) // E ∈ edges} × Coordinates
  let B : ℝ := code.radiusBound
  have hB : 0 ≤ B := Nat.cast_nonneg _
  let F (i : I) : Set (Placement n) := {v | v ∈ i.1.val} ×ˢ
    (univ ×ˢ {t | ∀ k, t k ∈ Icc (i.2 k - B) (i.2 k + B)})
  have hF (i : I) : IsCompact (F i) :=
    (Set.toFinite _).isCompact.prod (isCompact_univ.prod
      (isCompact_pi_infinite fun _ => isCompact_Icc))
  have hFn (i : I) : (F i).Nonempty := by
    obtain ⟨p, _, hp⟩ := hpatch 1 (by decide)
    obtain ⟨d, hd, _⟩ := patch_select (hp i.1.val i.1.property)
    let zero : {x : Coordinates // ∀ k, |x k| ≤ ((1 : ℕ) : ℝ)} :=
      ⟨0, by simp⟩
    refine ⟨((d zero).1, (d zero).2.1, i.2), (hd zero).1, mem_univ _, ?_⟩
    intro k
    exact ⟨sub_le_self _ hB, le_add_of_nonneg_right hB⟩
  let R (i j : I) : Set (K × Placement n × Placement n) := {z |
    i.2 ∈ placementRegion z.1.val z.2.1 ∧ j.2 ∈ placementRegion z.1.val z.2.2 ∧
    (i.1 = j.1 → z.2.1 = z.2.2 ∨
      Disjoint (interior (placementRegion z.1.val z.2.1))
        (interior (placementRegion z.1.val z.2.2)))}
  have hR (i j : I) : IsClosed (R i j) := by
    let T := K × Placement n × Placement n
    have hc₁ : IsClosed {z : T | i.2 ∈ placementRegion z.1.val z.2.1} :=
      (isClosed_placement_cover (code := code) i.2).preimage
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.fst)
    have hc₂ : IsClosed {z : T | j.2 ∈ placementRegion z.1.val z.2.2} :=
      (isClosed_placement_cover (code := code) j.2).preimage
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.snd)
    have hcomp : IsClosed {z : T | z.2.1 = z.2.2 ∨
        Disjoint (interior (placementRegion z.1.val z.2.1))
          (interior (placementRegion z.1.val z.2.2))} :=
      (isClosed_eq continuous_snd.fst continuous_snd.snd).union
        (isClosed_placement_disjoint (fun z : T => z.1.val)
          (continuous_subtype_val.comp continuous_fst)
          (fun z v => hmesh z.1.val z.1.property v)
          (fun z => z.2.1) (fun z => z.2.2) continuous_snd.fst continuous_snd.snd)
    by_cases h : i.1 = j.1
    · convert hc₁.inter (hc₂.inter hcomp) using 1
      ext z
      simp only [R, Set.mem_inter_iff]
      dsimp
      simp [h]
      rfl
    · convert hc₁.inter hc₂ using 1
      ext z
      simp only [R, Set.mem_inter_iff]
      dsimp
      simp [h]
      rfl
  have hfin (J : Finset I) : ∃ p ∈ (univ : Set K), ∃ d : I → Placement n,
      (∀ i ∈ J, d i ∈ F i) ∧ ∀ i ∈ J, ∀ j ∈ J, (p, d i, d j) ∈ R i j := by
    let b (i : I) := max ⌈|i.2 0|⌉₊ ⌈|i.2 1|⌉₊
    let r := J.sup b + 1
    have hpoint (i : I) (hi : i ∈ J) (k : Fin 2) : |i.2 k| ≤ (r : ℝ) := by
      have hb : b i ≤ r := (Finset.le_sup (f := b) hi).trans (Nat.le_succ _)
      have hk : ⌈|i.2 k|⌉₊ ≤ b i := by
        fin_cases k
        · exact le_max_left _ _
        · exact le_max_right _ _
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (hk.trans hb))
    obtain ⟨p, hp, hall⟩ := hpatch r (Nat.succ_pos _)
    have chooseOn (E : {E : Finset (Fin n) // E ∈ edges}) :=
      patch_select (hall E.val E.property)
    choose d hcov hpairs using chooseOn
    let e (i : I) : Placement n :=
      if hi : i ∈ J then d i.1 ⟨i.2, hpoint i hi⟩ else (hFn i).choose
    have he (i : I) (hi : i ∈ J) : e i = d i.1 ⟨i.2, hpoint i hi⟩ := dif_pos hi
    have hcov' (i : I) (hi : i ∈ J) : (e i).1 ∈ i.1.val ∧ i.2 ∈ placementRegion p (e i) := by
      rw [he i hi]
      exact hcov i.1 ⟨i.2, hpoint i hi⟩
    refine ⟨⟨p, hp⟩, mem_univ _, e, ?_, ?_⟩
    · intro i hi
      have hv := hcov' i hi
      refine ⟨hv.1, mem_univ _, fun k => ?_⟩
      have ht := translation_close hB (hverts p hp (e i).1) (e i).2.1.property hv.2 k
      exact ⟨by linarith [(abs_le.mp ht).2], by linarith [(abs_le.mp ht).1]⟩
    · intro i hi j hj
      refine ⟨(hcov' i hi).2, (hcov' j hj).2, ?_⟩
      intro hij
      rw [he i hi, he j hj]
      exact hij ▸ hpairs i.1 ⟨i.2, hpoint i hi⟩ ⟨j.2, hpoint j hj⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨p, _, d, hm, hr⟩ := compact_assignment (univ : Set K) F R
    isCompact_univ hF hFn hR hfin
  refine ⟨p.val, p.property, fun E hE => ?_⟩
  let e : {E : Finset (Fin n) // E ∈ edges} := ⟨E, hE⟩
  exact tiles_of_placements (fun x => d (e, x))
    (fun x => (hm (e, x)).1) (fun x => (hr (e, x) (e, x)).1)
    (fun x y => (hr (e, x) (e, y)).2.2 rfl)

theorem goodCode_has_common_tilings {n : ℕ} (code : PatchCode n)
    (edges : Finset (Finset (Fin n))) (hg : GoodCode code)
    (hpatch : ∀ r : ℕ, 0 < r → ∃ p, InBox code p ∧ ∀ E ∈ edges, HasPatch code p E r) :
    ∃ p, InBox code p ∧ ∀ E ∈ edges,
      Tiles (fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) E := by
  obtain ⟨_, _, _, _, _, hp⟩ := hg
  exact simultaneous_tilings code edges _ (isCompact_box code)
    (fun p hb => (hp p hb).1) (fun p hb => (hp p hb).2.1) hpatch

theorem not_hasPatch_empty {n : ℕ} (code : PatchCode n) (p : Parameters code) (r : ℕ) :
    ¬ HasPatch code p ∅ r := by
  rintro ⟨m, kind, A, t, _, hk, _, hc⟩
  obtain ⟨i, _⟩ := hc 0 (by simp)
  exact Finset.notMem_empty (kind i) (hk i).1

theorem empty_vertices (edges : Finset (Finset (Fin 0))) :
    IsRealizable edges ↔ PassesFinitePatchCriterion edges := by
  classical
  have hT (U : Finset (Fin 0)) : U = ∅ := by
    ext x
    exact Fin.elim0 x
  have eqe (h : ∅ ∉ edges) : edges = ∅ := by
    ext U
    simp [hT U, h]
  have hclutter : IsClutter (∅ : Finset (Finset (Fin 0))) := by
    simp [IsClutter]
  have isReal : IsRealizable (∅ : Finset (Finset (Fin 0))) := by
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun S => ?_⟩
    rw [hT S]
    simp only [Finset.notMem_empty, false_iff]
    exact fun h => not_tiles_empty _ h.1
  constructor
  · rintro ⟨P, _, _, hE⟩
    have he : ∅ ∉ edges := fun h => not_tiles_empty P ((hE _).mp h).1
    rw [eqe he]
    let code : PatchCode 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, 1, 1, 1⟩
    let p : Parameters code := fun i => i.elim0
    have hp (q : Parameters code) : InBox code q := fun i => i.elim0
    refine ⟨hclutter, code, ?_, ?_, ?_⟩
    · exact ⟨by decide, by decide, by decide, (fun i => i.elim0), ⟨p, hp p⟩,
        fun _ _ => ⟨(fun i => i.elim0), (fun i => i.elim0),
          (fun i => i.elim0), (fun i => i.elim0)⟩⟩
    · intro q hq F hF
      rw [hT F]
      exact not_hasPatch_empty code q _
    · exact fun _ _ => ⟨p, hp p, fun E hE => False.elim (Finset.notMem_empty E hE)⟩
  · intro h
    have hE := eqe h.1.1
    simpa [hE] using isReal

theorem isClosed_hasPatch {n : ℕ} (code : PatchCode n) {X : Type*} [TopologicalSpace X]
    (p : X → Parameters code) (hp : Continuous p)
    (hmesh : ∀ z v, MeshEmbedding (code.mesh v) (p z v))
    (harea : 0 < (code.minArea : ℝ)) (S : Finset (Fin n)) (r : ℕ) :
    IsClosed {z | HasPatch code (p z) S r} := by
  classical
  let L : ℝ := (r : ℝ) + (code.radiusBound : ℝ)
  let C : ℝ := 4 * ((r : ℝ) + 2 * (code.radiusBound : ℝ)) ^ 2
  let D : Set (Placement n) := {v | v ∈ S} ×ˢ
    (univ ×ˢ {t | ∀ k, t k ∈ Icc (-L) L})
  have hD : IsCompact D := (Set.toFinite _).isCompact.prod (isCompact_univ.prod
    (isCompact_pi_infinite fun _ => isCompact_Icc))
  let mMax := ⌈C / (code.minArea : ℝ)⌉₊
  let W (m : ℕ) : Set (X × (Fin m → D)) := {z |
    (∀ i j, i ≠ j → Disjoint (interior (placementRegion (p z.1) (z.2 i).val))
      (interior (placementRegion (p z.1) (z.2 j).val))) ∧
    ∀ x : Coordinates, (∀ k, |x k| ≤ (r : ℝ)) → ∃ i, x ∈ placementRegion (p z.1) (z.2 i).val}
  have hw (m : ℕ) : IsClosed (W m) := by
    let T := X × (Fin m → D)
    let d (i : Fin m) (z : T) : Placement n := (z.2 i).val
    have hd (i : Fin m) : Continuous (d i) :=
      continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
    let P (i j : Fin m) : Set T := {z | Disjoint (interior (placementRegion (p z.1) (d i z)))
      (interior (placementRegion (p z.1) (d j z)))}
    let Q (x : Coordinates) (i : Fin m) : Set T := {z | x ∈ placementRegion (p z.1) (d i z)}
    have hP (i j : Fin m) : IsClosed (P i j) :=
      isClosed_placement_disjoint (p ∘ Prod.fst) (hp.comp continuous_fst)
        (fun z v => hmesh z.1 v) (d i) (d j) (hd i) (hd j)
    have hQ (x : Coordinates) (i : Fin m) : IsClosed (Q x i) :=
      (isClosed_placement_cover (code := code) x).preimage ((hp.comp continuous_fst).prodMk (hd i))
    have hW : W m =
        (⋂ i, ⋂ j, ⋂ _ : i ≠ j, P i j) ∩ ⋂ x, ⋂ _ : ∀ k, |x k| ≤ (r : ℝ), ⋃ i, Q x i := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion]
      rfl
    rw [hW]
    exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => hP i j).inter
      (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_iUnion_of_finite fun i => hQ x i)
  let Allowed := {m : Fin (mMax + 1) // (m.val : ℝ) * (code.minArea : ℝ) ≤ C}
  let U (m : Allowed) : Set X := Prod.fst '' W m.val.val
  have hU (m : Allowed) : IsClosed (U m) := by
    let : CompactSpace D := isCompact_iff_compactSpace.mp hD
    exact isClosedMap_fst_of_compactSpace _ (hw m.val.val)
  have heq : {z | HasPatch code (p z) S r} = ⋃ m, U m := by
    ext z
    constructor
    · rintro ⟨m, kind, A, t, hcount, hkind, hdis, hcov⟩
      have hm : m ≤ mMax := Nat.cast_le.mp
        (((le_div_iff₀ harea).mpr hcount).trans (Nat.le_ceil _))
      let a : Allowed := ⟨⟨m, by omega⟩, hcount⟩
      let d (i : Fin m) : D :=
        ⟨(kind i, ⟨A i, (hkind i).2.1⟩, t i), (hkind i).1, mem_univ _,
          fun k => abs_le.mp ((hkind i).2.2 k)⟩
      refine mem_iUnion.mpr ⟨a, (z, d), ⟨?_, ?_⟩, rfl⟩
      · intro i j hij
        simpa only [placementRegion, d, coordinateInterior_eq] using hdis i j hij
      · exact hcov
    · intro hz
      obtain ⟨m, ⟨y, d⟩, ⟨hdis, hcov⟩, rfl⟩ := mem_iUnion.mp hz
      refine ⟨m.val.val, (fun i => (d i).val.1), (fun i => (d i).val.2.1.val),
        (fun i => (d i).val.2.2), m.property, ?_, ?_, hcov⟩
      · intro i
        exact ⟨(d i).property.1, (d i).val.2.1.property,
          fun k => abs_le.mpr ((d i).property.2.2 k)⟩
      · simpa only [coordinateInterior_eq, placementRegion] using hdis
  rw [heq]
  exact isClosed_iUnion_of_finite hU

open MeasureTheory

theorem volume_square (R : ℝ) (hR : 0 ≤ R) :
    volume {x : Coordinates | ∀ k, |x k| ≤ R} = ENNReal.ofReal (4 * R ^ 2) := by
  have heq : {x : Coordinates | ∀ k, |x k| ≤ R} = Icc (fun _ => -R) (fun _ => R) := by
    ext x
    exact ⟨fun h => ⟨fun k => (abs_le.mp (h k)).1, fun k => (abs_le.mp (h k)).2⟩,
      fun h k => abs_le.mpr ⟨h.1 k, h.2 k⟩⟩
  rw [heq, Real.volume_Icc_pi, Fin.prod_univ_two, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

theorem packing_bound {T : Set (Set Coordinates)} (a R : ℝ) (ha : 0 < a) (hR : 0 ≤ R)
    (harea : ∀ Q ∈ T, ENNReal.ofReal a ≤ volume (interior Q))
    (hsub : ∀ Q ∈ T, Q ⊆ {x : Coordinates | ∀ k, |x k| ≤ R})
    (hdis : T.Pairwise fun Q P => Disjoint (interior Q) (interior P)) :
    ∃ hT : T.Finite, (hT.toFinset.card : ℝ) * a ≤ 4 * R ^ 2 := by
  classical
  have hcard (s : Finset (Set Coordinates)) (hs : (s : Set (Set Coordinates)) ⊆ T) :
      (s.card : ℝ) * a ≤ 4 * R ^ 2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    calc
      ENNReal.ofReal ((s.card : ℝ) * a) = ∑ Q ∈ s, ENNReal.ofReal a := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, Finset.sum_const,
          nsmul_eq_mul]
      _ ≤ ∑ Q ∈ s, volume (interior Q) := Finset.sum_le_sum fun Q hQ => harea Q (hs hQ)
      _ = volume (⋃ Q ∈ s, interior Q) := (measure_biUnion_finset
        (fun _ hQ _ hP hne => hdis (hs hQ) (hs hP) hne)
        (fun _ _ => isOpen_interior.measurableSet)).symm
      _ ≤ volume {x : Coordinates | ∀ k, |x k| ≤ R} := measure_mono (by
        intro x hx
        obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.mp hx
        exact hsub Q (hs hQ) (interior_subset hxQ))
      _ = _ := volume_square R hR
  have hT : T.Finite := by
    by_contra ht
    let N := ⌈4 * R ^ 2 / a⌉₊
    obtain ⟨s, hs, hcardS⟩ := (show T.Infinite from ht).exists_subset_card_eq (N + 1)
    have h := (le_div_iff₀ ha).mpr (hcard s hs)
    rw [hcardS] at h
    have hc := Nat.le_ceil (4 * R ^ 2 / a)
    push_cast at h
    linarith
  exact ⟨hT, hcard hT.toFinset (by simp)⟩

theorem patch_of_cover {n : ℕ} {code : PatchCode n} {p : Parameters code}
    {S : Finset (Fin n)} (r : ℕ)
    (hpositive : 0 < (code.minArea : ℝ))
    (hverts : ∀ v i, SquaredDistance (p v i) 0 ≤ (code.radiusBound : ℝ) ^ 2)
    (harea : ∀ d : Placement n,
      ENNReal.ofReal (code.minArea : ℝ) ≤ volume (interior (placementRegion p d)))
    (T : Set (Set Coordinates))
    (hcover : ∀ x : Coordinates, (∀ k, |x k| ≤ (r : ℝ)) → ∃ Q ∈ T, x ∈ Q)
    (hdis : T.Pairwise fun Q P => Disjoint (interior Q) (interior P))
    (hcopy : ∀ Q ∈ T, ∃ d : Placement n, d.1 ∈ S ∧ placementRegion p d = Q) :
    HasPatch code p S r := by
  classical
  let B : ℝ := code.radiusBound
  have hB : 0 ≤ B := Nat.cast_nonneg _
  let U := {Q ∈ T | ∃ x ∈ Q, ∀ k, |x k| ≤ (r : ℝ)}
  have hcopies (Q : Set Coordinates) (hQ : Q ∈ U) :
      ∃ d : Placement n, d.1 ∈ S ∧ placementRegion p d = Q ∧
        ∀ k, |d.2.2 k| ≤ (r : ℝ) + B := by
    obtain ⟨hQT, x, hxQ, hx⟩ := hQ
    obtain ⟨d, hd, heq⟩ := hcopy Q hQT
    refine ⟨d, hd, heq, fun k => ?_⟩
    rw [← heq] at hxQ
    have hclose := translation_close hB (hverts d.1) d.2.1.property hxQ k
    have hab := abs_add_le (d.2.2 k - x k) (x k)
    rw [sub_add_cancel, abs_sub_comm] at hab
    linarith [hx k]
  have hUarea (Q : Set Coordinates) (hQ : Q ∈ U) :
      ENNReal.ofReal (code.minArea : ℝ) ≤ volume (interior Q) := by
    obtain ⟨d, _, heq, _⟩ := hcopies Q hQ
    rw [← heq]
    exact harea d
  have hUbound (Q : Set Coordinates) (hQ : Q ∈ U) :
      Q ⊆ {x : Coordinates | ∀ k, |x k| ≤ (r : ℝ) + 2 * B} := by
    obtain ⟨d, _, heq, ht⟩ := hcopies Q hQ
    intro x hx k
    rw [← heq] at hx
    have hclose := translation_close hB (hverts d.1) d.2.1.property hx k
    have hab := abs_add_le (x k - d.2.2 k) (d.2.2 k)
    rw [sub_add_cancel] at hab
    linarith [ht k]
  have hUdis : U.Pairwise fun Q P => Disjoint (interior Q) (interior P) :=
    fun _ hQ _ hP hne => hdis hQ.1 hP.1 hne
  obtain ⟨hUfin, hbound⟩ := packing_bound _ _ hpositive
    (by positivity : 0 ≤ (r : ℝ) + 2 * B) hUarea hUbound hUdis
  let s := hUfin.toFinset
  let e := s.equivFin.symm
  have hu (i : Fin s.card) : (e i).val ∈ U := hUfin.mem_toFinset.mp (e i).property
  choose d hd heq ht using (fun i => hcopies (e i).val (hu i))
  refine ⟨s.card, (fun i => (d i).1), (fun i => (d i).2.1.val), (fun i => (d i).2.2),
    hbound, (fun i => ⟨hd i, (d i).2.1.property, ht i⟩), ?_, ?_⟩
  · intro i j hij
    change Disjoint (CoordinateInterior (placementRegion p (d i)))
      (CoordinateInterior (placementRegion p (d j)))
    rw [coordinateInterior_eq, coordinateInterior_eq, heq i, heq j]
    exact hUdis (hu i) (hu j) (fun h => hij (e.injective (Subtype.ext h)))
  · intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := hcover x hx
    let q : s := ⟨Q, hUfin.mem_toFinset.mpr ⟨hQ, x, hxQ, hx⟩⟩
    refine ⟨e.symm q, ?_⟩
    change x ∈ placementRegion p (d (e.symm q))
    rw [heq, Equiv.apply_symm_apply]
    exact hxQ

theorem patch_of_tiling {n : ℕ} {code : PatchCode n} {p : Parameters code}
    {S : Finset (Fin n)} (r : ℕ)
    (hpositive : 0 < (code.minArea : ℝ))
    (hverts : ∀ v i, SquaredDistance (p v i) 0 ≤ (code.radiusBound : ℝ) ^ 2)
    (harea : ∀ d : Placement n,
      ENNReal.ofReal (code.minArea : ℝ) ≤ volume (interior (placementRegion p d)))
    (h : Tiles (fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) S) :
    HasPatch code p S r := by
  obtain ⟨T, hcov, hdis, hkind⟩ := h
  let f (Q : Set Plane) : Set Coordinates := planeCoordinates.symm ⁻¹' Q
  apply patch_of_cover r hpositive hverts harea (f '' T)
  · intro x _
    have hx : planeCoordinates.symm x ∈ ⋃ Q ∈ T, Q := by rw [hcov]; trivial
    obtain ⟨Q, hQ, hmem⟩ := mem_iUnion₂.mp hx
    exact ⟨f Q, mem_image_of_mem f hQ, hmem⟩
  · rintro _ ⟨Q, hQ, rfl⟩ _ ⟨P, hP, rfl⟩ hne
    have h' := hdis hQ hP (fun heq => hne (congrArg f heq))
    simpa only [f, ← planeCoordinates.symm.preimage_interior] using h'.preimage planeCoordinates.symm
  · rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨i, hi, hcong⟩ := hkind Q hQ
    have hQeq : planeCoordinates ⁻¹' f Q = Q := by
      ext x
      simp [f]
    rw [← hQeq] at hcong
    obtain ⟨A, t, hA, ht⟩ := affineCongruent_of_polygonCongruent hcong
    exact ⟨(i, ⟨A, hA⟩, t), hi, ht⟩

theorem patch_mono_radius {n : ℕ} {code : PatchCode n} {p : Parameters code}
    {S : Finset (Fin n)} {r R : ℕ}
    (hpositive : 0 < (code.minArea : ℝ))
    (hverts : ∀ v i, SquaredDistance (p v i) 0 ≤ (code.radiusBound : ℝ) ^ 2)
    (harea : ∀ d : Placement n,
      ENNReal.ofReal (code.minArea : ℝ) ≤ volume (interior (placementRegion p d)))
    (hr : r ≤ R) (h : HasPatch code p S R) : HasPatch code p S r := by
  obtain ⟨m, kind, A, t, _, hk, hd, hc⟩ := h
  let d (i : Fin m) : Placement n := (kind i, ⟨A i, (hk i).2.1⟩, t i)
  let f (i : Fin m) := placementRegion p (d i)
  apply patch_of_cover r hpositive hverts harea (range f)
  · intro x hx
    obtain ⟨i, hi⟩ := hc x (fun k => (hx k).trans (Nat.cast_le.mpr hr))
    exact ⟨f i, mem_range_self i, hi⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    simpa only [placementRegion, d, f, coordinateInterior_eq] using
      hd i j (fun h => hne (congrArg f h))
  · rintro _ ⟨i, rfl⟩
    exact ⟨d i, (hk i).1, rfl⟩

theorem finite_obstruction {n : ℕ} {code : PatchCode n} {p : Parameters code}
    {S : Finset (Fin n)} (hmesh : ∀ v, MeshEmbedding (code.mesh v) (p v))
    (hverts : ∀ v i, SquaredDistance (p v i) 0 ≤ (code.radiusBound : ℝ) ^ 2)
    (h : ¬ Tiles (fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) S) :
    ∃ r : ℕ, 0 < r ∧ ¬ HasPatch code p S r := by
  classical
  by_contra! hpatch
  have hex (r : ℕ) (hr : 0 < r) : ∃ q ∈ ({p} : Set (Parameters code)),
      ∀ E ∈ ({S} : Finset (Finset (Fin n))), HasPatch code q E r := by
    refine ⟨p, mem_singleton p, ?_⟩
    intro E hE
    rw [Finset.mem_singleton.mp hE]
    exact hpatch r hr
  obtain ⟨q, hq, ht⟩ := simultaneous_tilings code {S} {p} isCompact_singleton
    (by rintro _ rfl; exact hmesh) (by rintro _ rfl; exact hverts) hex
  have htS := ht S (Finset.mem_singleton_self S)
  rw [mem_singleton_iff.mp hq] at htS
  exact h htS

theorem realizable_of_criterion_of_geometry {n : ℕ} {edges : Finset (Finset (Fin n))}
    (h : PassesFinitePatchCriterion edges)
    (polygon : ∀ (code : PatchCode n) (p : Parameters code), GoodCode code → InBox code p →
      ∀ v, IsPolygon (planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)))
    (area : ∀ (code : PatchCode n) (p : Parameters code), GoodCode code → InBox code p →
      ∀ d : Placement n, ENNReal.ofReal (code.minArea : ℝ) ≤ volume (interior (placementRegion p d))) :
    IsRealizable edges := by
  obtain ⟨hclutter, code, hg, hno, hpatch⟩ := h
  obtain ⟨p, hp, hall⟩ := goodCode_has_common_tilings code edges hg hpatch
  have H := hg.2.2.2.2.2 p hp
  refine ⟨fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v),
    polygon code p hg hp, ?_, ?_⟩
  · intro v w hne hc
    exact H.2.2.2 v w hne (affineCongruent_of_polygonCongruent hc)
  · apply minimal_of_edges hclutter hall
    intro F hF ht
    exact hno p hp F hF
      (patch_of_tiling code.forbiddenRadius (by exact_mod_cast hg.2.1)
        H.2.1 (area code p hg hp) ht)

theorem standard_triangle_area_lower :
    ENNReal.ofReal (1 / 2 : ℝ) ≤ volume (interior triangleUV) := by
  let U := interior triangleUV
  let D : Set (ℝ × ℝ) := {z | z.1 + z.2 = 1}
  let f (z : ℝ × ℝ) := (1, 1) + -z
  let S : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1
  have hf : MeasurePreserving f := (measurePreserving_add_left volume (1, 1)).comp
    (Measure.measurePreserving_neg volume)
  have hD : volume D = 0 := by
    rw [Measure.volume_eq_prod]
    apply Measure.measure_prod_null_of_ae_null
    · exact (isClosed_eq (by fun_prop) continuous_const : IsClosed D).measurableSet
    · filter_upwards with x
      have hsub : Prod.mk x ⁻¹' D ⊆ {1 - x} := by
        intro y hy
        change x + y = 1 at hy
        exact mem_singleton_iff.mpr (by linarith)
      exact measure_mono_null hsub (measure_singleton _)
  have hS : volume S = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    norm_num
  have hcov : S ⊆ (U ∪ f ⁻¹' U) ∪ D := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    change 0 < x ∧ x < 1 at hx
    change 0 < y ∧ y < 1 at hy
    rcases lt_trichotomy (x + y) 1 with h | h | h
    · left; left
      simp only [U, interior_triangleUV, mem_ofPred_eq]
      exact ⟨hx.1, hy.1, h⟩
    · right
      exact h
    · left; right
      simp only [mem_preimage, U, interior_triangleUV, mem_ofPred_eq, f, Prod.fst_add,
        Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
      exact ⟨by linarith [hx.2], by linarith [hy.2], by linarith⟩
  have hm : (1 : ℝ≥0∞) ≤ volume U + volume U := by
    calc
      1 = volume S := hS.symm
      _ ≤ volume ((U ∪ f ⁻¹' U) ∪ D) := measure_mono hcov
      _ ≤ volume (U ∪ f ⁻¹' U) + volume D := measure_union_le _ _
      _ ≤ volume U + volume U := by
        rw [hD, add_zero]
        exact (measure_union_le _ _).trans_eq (congrArg (volume U + ·)
          (hf.measure_preimage (isOpen_interior : IsOpen (interior triangleUV)).measurableSet.nullMeasurableSet))
  by_cases htop : volume U = ∞
  · simp [htop, U]
  · have H := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨htop, htop⟩) hm
    rw [ENNReal.toReal_add htop htop, ENNReal.toReal_one] at H
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal (by linarith)

theorem triangle_area_lower (a b c : Coordinates) (hd : doubledSignedArea a b c ≠ 0) :
    ENNReal.ofReal (|doubledSignedArea a b c| / 2) ≤
      volume (triangleMap a b c '' interior triangleUV) := by
  let E : Coordinates ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  let U : Set Coordinates := E ⁻¹' interior triangleUV
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![b 0 - a 0, c 0 - a 0; b 1 - a 1, c 1 - a 1]
  let f (z : Coordinates) := Matrix.toLin' M z + a
  let V := triangleMap a b c '' interior triangleUV
  have hdet : M.det = doubledSignedArea a b c := by
    simp [M, Matrix.det_fin_two, doubledSignedArea, mul_comm]
  have hM : M.det ≠ 0 := hdet ▸ hd
  have hf (z : Coordinates) : f z = triangleMap a b c (E z) := by
    funext k
    fin_cases k <;>
      simp [f, E, M, triangleMap, Matrix.toLin'_apply, Matrix.vecHead, Matrix.vecTail, dotProduct, Fin.sum_univ_two] <;> ring
  have hpre : f ⁻¹' V = U := by
    ext z
    have hi := (triangleHomeomorph a b c hd).injective
    change Function.Injective (triangleMap a b c) at hi
    simp only [mem_preimage, V, U, hf, hi.mem_set_image]
  have hmap : Measure.map f volume = ENNReal.ofReal |M.det⁻¹| • (volume : Measure Coordinates) := by
    have hf' : f = (· + a) ∘ Matrix.toLin' M := rfl
    have hlin : Measurable (Matrix.toLin' M) := (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
    rw [hf', ← Measure.map_map (by fun_prop) hlin, Real.map_matrix_volume_pi_eq_smul_volume_pi hM,
      Measure.map_smul, map_add_right_eq_self]
  have hvol : ENNReal.ofReal |M.det⁻¹| * volume V = volume U := by
    change (ENNReal.ofReal |M.det⁻¹| • (volume : Measure Coordinates)) V = volume U
    rw [← hmap, Measure.map_apply, hpre]
    · exact ((Matrix.toLin' M).continuous_of_finiteDimensional.add continuous_const).measurable
    · exact ((triangleHomeomorph a b c hd).isOpenMap _ isOpen_interior).measurableSet
  have hunit : ENNReal.ofReal |M.det| * ENNReal.ofReal |M.det⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hM]
    norm_num
  have hV : volume V = ENNReal.ofReal |M.det| * volume U := by
    rw [← hvol, ← mul_assoc, hunit, one_mul]
  have hU : volume U = volume (interior triangleUV) :=
    (volume_preserving_finTwoArrow ℝ).measure_preimage (isOpen_interior : IsOpen (interior triangleUV)).measurableSet.nullMeasurableSet
  rw [show |doubledSignedArea a b c| / 2 = |M.det| * (1 / 2) by rw [hdet]; ring,
    ENNReal.ofReal_mul (abs_nonneg _)]
  rw [hV, hU]
  gcongr
  exact standard_triangle_area_lower

theorem goodCode_area {n : ℕ} (code : PatchCode n) (p : Parameters code)
    (hg : GoodCode code) (hp : InBox code p) (d : Placement n) :
    ENNReal.ofReal (code.minArea : ℝ) ≤ volume (interior (placementRegion p d)) := by
  obtain ⟨i, j, k, hf, ha⟩ := (hg.2.2.2.2.2 p hp).2.2.1 d.1
  let q (l : Fin (code.mesh d.1).vertexCount) := placePoint d.2.1.val d.2.2 (p d.1 l)
  have hpos : 0 < (code.minArea : ℝ) := by exact_mod_cast hg.2.1
  have hA := congrArg Matrix.det (orthogonal_transpose_mul d.2.1.val d.2.1.property)
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hA
  have hdet : |d.2.1.val.det| = 1 := by
    nlinarith [sq_abs d.2.1.val.det, abs_nonneg d.2.1.val.det]
  have harea : 2 * (code.minArea : ℝ) ≤ |doubledSignedArea (q i) (q j) (q k)| := by
    dsimp [q]
    rw [doubledSignedArea_placePoint, abs_mul, hdet, one_mul]
    exact ha
  have hd : doubledSignedArea (q i) (q j) (q k) ≠ 0 := by
    intro hz
    simp [hz] at harea
    linarith
  have hij : i ≠ j := by rintro rfl; exact hd (by simp [doubledSignedArea])
  have hik : i ≠ k := by rintro rfl; exact hd (by simp [doubledSignedArea])
  have hjk : j ≠ k := by rintro rfl; exact hd (by simp [doubledSignedArea]; ring)
  have hsub : FaceHull q {i, j, k} ⊆ MeshRegion (code.mesh d.1) q :=
    fun x hx => mem_iUnion₂.mpr ⟨_, hf, hx⟩
  unfold placementRegion
  rw [image_meshRegion]
  change _ ≤ volume (interior (MeshRegion (code.mesh d.1) q))
  refine le_trans ?_ (measure_mono (interior_mono hsub))
  rw [faceHull_eq_triangle q hij hik hjk]
  have HH := (triangleHomeomorph (q i) (q j) (q k) hd).image_interior triangleUV
  change triangleMap (q i) (q j) (q k) '' interior triangleUV =
    interior (triangleMap (q i) (q j) (q k) '' triangleUV) at HH
  rw [← HH]
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (triangle_area_lower _ _ _ hd)

theorem common_obstruction_radius {n : ℕ} (code : PatchCode n) (p : Parameters code)
    (edges : Finset (Finset (Fin n))) (hg : GoodCode code) (hp : InBox code p)
    (hforbidden : ∀ F, IsMaximalForbidden edges F →
      ¬ Tiles (fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) F) :
    ∃ r : ℕ, 0 < r ∧ ∀ F, IsMaximalForbidden edges F → ¬ HasPatch code p F r := by
  classical
  have H := hg.2.2.2.2.2 p hp
  have hpos : 0 < (code.minArea : ℝ) := by exact_mod_cast hg.2.1
  have Hf (F : {F // IsMaximalForbidden edges F}) :=
    finite_obstruction H.1 H.2.1 (hforbidden F.val F.property)
  choose rF _ hn using Hf
  let r := Finset.univ.sup rF + 1
  refine ⟨r, Nat.succ_pos _, ?_⟩
  intro F hF ht
  let f : {F // IsMaximalForbidden edges F} := ⟨F, hF⟩
  have hle : rF f ≤ r :=
    (Finset.le_sup (f := rF) (Finset.mem_univ f)).trans (Nat.le_succ _)
  exact hn f (patch_mono_radius hpos H.2.1 (goodCode_area code p hg hp) hle ht)

theorem open_obstruction_region {n : ℕ} (code : PatchCode n)
    (edges : Finset (Finset (Fin n))) (hg : GoodCode code) (r : ℕ) :
    IsOpen {p : {p : Parameters code // InBox code p} |
      ∀ F, IsMaximalForbidden edges F → ¬ HasPatch code p.val F r} := by
  classical
  let K := {p : Parameters code // InBox code p}
  have hpos : 0 < (code.minArea : ℝ) := by exact_mod_cast hg.2.1
  let U (F : {F // IsMaximalForbidden edges F}) : Set K :=
    {p : K | HasPatch code p.val F.val r}ᶜ
  have hU (F : {F // IsMaximalForbidden edges F}) : IsOpen (U F) :=
    (isClosed_hasPatch code Subtype.val continuous_subtype_val
      (fun p v => (hg.2.2.2.2.2 p.val p.property).1 v) hpos F.val r).isOpen_compl
  convert isOpen_iInter_of_finite hU using 1
  ext p
  simp [U, K, Set.mem_ofPred_eq]

open Filter Topology

theorem product_neighborhood {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]
    (p : ∀ i, A i) (U : Set (∀ i, A i)) (hp : U ∈ 𝓝 p) :
    ∃ V : ∀ i, Set (A i), (∀ i, V i ∈ 𝓝 (p i)) ∧
      ∀ q : ∀ i, A i, (∀ i, q i ∈ V i) → q ∈ U := by
  rw [nhds_pi, Filter.mem_pi'] at hp
  obtain ⟨I, V, hV, hsub⟩ := hp
  exact ⟨V, hV, fun q hq => hsub (fun i _ => hq i)⟩

theorem rational_box_in_neighborhood {n : ℕ} (code : PatchCode n)
    (p : Parameters code) (U : Set (Parameters code)) (hp : U ∈ 𝓝 p) :
    ∃ (lo hi : (v : Fin n) → Fin (code.mesh v).vertexCount → Fin 2 → ℚ),
      (∀ v i k, (lo v i k : ℝ) < p v i k ∧ p v i k < (hi v i k : ℝ)) ∧
      ∀ q : Parameters code, InBox { code with lo := lo, hi := hi } q → q ∈ U := by
  obtain ⟨V, hV, hsub⟩ := product_neighborhood p U hp
  choose W hW hw using (fun v => product_neighborhood (p v) (V v) (hV v))
  choose Z hZ hz using (fun v i => product_neighborhood (p v i) (W v i) (hW v i))
  have small (v : Fin n) (i : Fin (code.mesh v).vertexCount) (k : Fin 2) :
      ∃ lo hi : ℚ, (lo : ℝ) < p v i k ∧ p v i k < (hi : ℝ) ∧
        Icc (lo : ℝ) (hi : ℝ) ⊆ Z v i k := by
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := (nhds_basis_Ioo (p v i k)).mem_iff.mp (hZ v i k)
    obtain ⟨l, hl, hl'⟩ := exists_rat_btwn ha
    obtain ⟨u, hu, hu'⟩ := exists_rat_btwn hb
    exact ⟨l, u, hl', hu, fun y hy => hab ⟨hl.trans_le hy.1, hy.2.trans_lt hu'⟩⟩
  choose lo hi hlow hhigh hsm using small
  exact ⟨lo, hi, fun v i k => ⟨hlow v i k, hhigh v i k⟩,
    fun q hq => hsub q (fun v => hw v (q v) (fun i => hz v i (q v i) (fun k => hsm v i k (hq v i k))))⟩

theorem criterion_of_realizable_of_geometry {n : ℕ} {edges : Finset (Finset (Fin n))}
    (h : IsRealizable edges)
    (geometry : ∀ P : Fin n → Set Plane, (∀ v, IsPolygon (P v)) →
      (∀ v w, v ≠ w → ¬ PolygonCongruent (P v) (P w)) →
      ∃ (code : PatchCode n) (p : Parameters code), GoodCode code ∧
        p ∈ interior {q | InBox code q} ∧
        ∀ v, P v = planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v)) :
    PassesFinitePatchCriterion edges := by
  classical
  obtain ⟨P, hP, hcong, hE⟩ := h
  obtain ⟨code, p, hg, hpInt, hpEq⟩ := geometry P hP hcong
  have hp := interior_subset hpInt
  have hP' : P = fun v => planeCoordinates ⁻¹' MeshRegion (code.mesh v) (p v) := funext hpEq
  have hpos : ∀ E ∈ edges, Tiles P E := fun E h => ((hE E).mp h).1
  have hneg : ∀ F, IsMaximalForbidden edges F → ¬ Tiles P F := by
    intro F hF ht
    obtain ⟨E, hEF, hmin⟩ := minimal_subset ht
    exact hF.1 ⟨E, (hE E).mpr hmin, hEF⟩
  rw [hP'] at hpos hneg
  obtain ⟨r, hr, hR⟩ := common_obstruction_radius code p edges hg hp hneg
  let D : Set (Parameters code) := {q | InBox code q}
  let O : Set D := {q | ∀ F, IsMaximalForbidden edges F → ¬ HasPatch code q.val F r}
  have openO : IsOpen O := open_obstruction_region code edges hg r
  obtain ⟨G, hG, hGO⟩ := isOpen_induced_iff.mp openO
  have hpG : p ∈ G := by
    have H : (⟨p, hp⟩ : D) ∈ O := hR
    rw [← hGO] at H
    exact H
  have hG' : G ∩ D ∈ 𝓝 p := inter_mem (hG.mem_nhds hpG) (mem_interior_iff_mem_nhds.mp hpInt)
  obtain ⟨lo, hi, hb', hsub⟩ := rational_box_in_neighborhood code p (G ∩ D) hG'
  let c := { code with lo := lo, hi := hi, forbiddenRadius := r }
  have hb : InBox c p := fun v i k => ⟨(hb' v i k).1.le, (hb' v i k).2.le⟩
  have hc : GoodCode c :=
    ⟨hg.1, hg.2.1, hr, hg.2.2.2.1, ⟨p, hb⟩,
      fun q hq => hg.2.2.2.2.2 q (hsub q hq).2⟩
  refine ⟨clutter_of_minimal hE, c, hc, ?_, ?_⟩
  · intro q hq F hF hpatch
    have H := hsub q hq
    have hqO : (⟨q, H.2⟩ : D) ∈ O := by
      rw [← hGO]
      exact H.1
    exact hqO F hF hpatch
  · intro R _
    refine ⟨p, hb, fun E hE' => ?_⟩
    exact patch_of_tiling R (by exact_mod_cast hg.2.1) (hg.2.2.2.2.2 p hp).2.1
      (goodCode_area code p hg hp) (hpos E hE')

theorem triangleUV_regular : IsCompact triangleUV ∧
    (interior triangleUV).Nonempty ∧ closure (interior triangleUV) = triangleUV := by
  have hc : IsClosed triangleUV := by
    have H₁ : IsClosed {z : ℝ × ℝ | 0 ≤ z.1} := isClosed_le continuous_const continuous_fst
    have H₂ : IsClosed {z : ℝ × ℝ | 0 ≤ z.2} := isClosed_le continuous_const continuous_snd
    have H₃ : IsClosed {z : ℝ × ℝ | z.1 + z.2 ≤ 1} :=
      isClosed_le (continuous_fst.add continuous_snd) continuous_const
    exact H₁.inter (H₂.inter H₃)
  have hn : (interior triangleUV).Nonempty := by
    rw [interior_triangleUV]
    refine ⟨(1 / 4, 1 / 4), ?_⟩
    norm_num
  have conv : Convex ℝ triangleUV := by
    intro x hx y hy a b ha hb hab
    obtain ⟨hx₁, hx₂, hx₃⟩ := hx
    obtain ⟨hy₁, hy₂, hy₃⟩ := hy
    refine ⟨?_, ?_, ?_⟩
    · exact add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hy₁)
    · exact add_nonneg (mul_nonneg ha hx₂) (mul_nonneg hb hy₂)
    change a * x.1 + b * y.1 + (a * x.2 + b * y.2) ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left hx₃ ha, mul_le_mul_of_nonneg_left hy₃ hb]
  refine ⟨?_, hn, (conv.closure_interior_eq_closure_of_nonempty_interior hn).trans hc.closure_eq⟩
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).of_isClosed_subset hc
  rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
  exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩

theorem regular_meshRegion {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (hmesh : MeshEmbedding mesh p) (hfaces : mesh.faces.Nonempty) :
    IsCompact (MeshRegion mesh p) ∧ (interior (MeshRegion mesh p)).Nonempty ∧
      closure (interior (MeshRegion mesh p)) = MeshRegion mesh p := by
  classical
  have hface (f : Finset (Fin mesh.vertexCount)) (hf : f ∈ mesh.faces) :
      IsCompact (FaceHull p f) ∧ (interior (FaceHull p f)).Nonempty ∧
        closure (interior (FaceHull p f)) = FaceHull p f := by
    obtain ⟨i, j, k, rfl, hd⟩ := hmesh.2.1 f hf
    have hij : i ≠ j := by rintro rfl; exact hd (by simp [doubledSignedArea])
    have hik : i ≠ k := by rintro rfl; exact hd (by simp [doubledSignedArea])
    have hjk : j ≠ k := by rintro rfl; exact hd (by simp [doubledSignedArea]; ring)
    rw [faceHull_eq_triangle p hij hik hjk]
    let e := triangleHomeomorph (p i) (p j) (p k) hd
    change IsCompact (e '' triangleUV) ∧ (interior (e '' triangleUV)).Nonempty ∧
      closure (interior (e '' triangleUV)) = e '' triangleUV
    rw [← e.image_interior, ← e.image_closure, triangleUV_regular.2.2]
    exact ⟨triangleUV_regular.1.image e.continuous, triangleUV_regular.2.1.image e, rfl⟩
  have hc : IsCompact (MeshRegion mesh p) :=
    mesh.faces.isCompact_biUnion fun f hf => (hface f hf).1
  have hsub (f : Finset (Fin mesh.vertexCount)) (hf : f ∈ mesh.faces) :
      FaceHull p f ⊆ MeshRegion mesh p := fun x hx => mem_iUnion₂.mpr ⟨f, hf, hx⟩
  refine ⟨hc, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hfaces
    exact (hface f hf).2.1.mono (interior_mono (hsub f hf))
  · apply Subset.antisymm (closure_minimal interior_subset hc.isClosed)
    intro x hx
    obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
    have hx' : x ∈ closure (interior (FaceHull p f)) := by rwa [(hface f hf).2.2]
    exact closure_mono (interior_mono (hsub f hf)) hx'

theorem mesh_polygon_of_boundary {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (hmesh : MeshEmbedding mesh p) (hfaces : mesh.faces.Nonempty)
    (hboundary : ∃ (boundary : Metric.sphere (0 : Plane) 1 → Plane)
      (m : ℕ) (a b : Fin m → Plane), Continuous boundary ∧ Function.Injective boundary ∧
        range boundary = frontier (planeCoordinates ⁻¹' MeshRegion mesh p) ∧
        frontier (planeCoordinates ⁻¹' MeshRegion mesh p) = ⋃ i, segment ℝ (a i) (b i)) :
    IsPolygon (planeCoordinates ⁻¹' MeshRegion mesh p) := by
  obtain ⟨hc, hn, hr⟩ := regular_meshRegion hmesh hfaces
  let e := planeCoordinates.symm
  have he : e '' MeshRegion mesh p = planeCoordinates ⁻¹' MeshRegion mesh p :=
    congrFun (Homeomorph.image_symm planeCoordinates) _
  refine ⟨?_, ?_, ?_, hboundary⟩
  · rw [← he]
    exact hc.image e.continuous
  · rw [← he, ← e.image_interior]
    exact hn.image e
  · rw [← he, ← e.image_interior, ← e.image_closure, hr]

/-! ## Stability of triangulations and the rational parameter box -/

def faceWeights {m : ℕ} (f : Finset (Fin m)) : Set (Fin m → ℝ) :=
  {w | w ∈ stdSimplex ℝ (Fin m) ∧ ∀ i, i ∉ f → w i = 0}

def barycenter {m : ℕ} (p : Fin m → Coordinates) (w : Fin m → ℝ) : Coordinates :=
  fun k => ∑ i, w i * p i k

theorem mem_faceHull_iff_weights {m : ℕ} {p : Fin m → Coordinates}
    {f : Finset (Fin m)} {x : Coordinates} :
    x ∈ FaceHull p f ↔ ∃ w ∈ faceWeights f, barycenter p w = x := by
  constructor
  · rintro ⟨w, hn, hz, hs, h⟩
    exact ⟨w, ⟨⟨hn, hs⟩, hz⟩, funext fun k => (h k).symm⟩
  · rintro ⟨w, ⟨⟨hn, hs⟩, hz⟩, rfl⟩
    exact ⟨w, hn, hz, hs, fun _ => rfl⟩

theorem faceWeights_mono {m : ℕ} {f g : Finset (Fin m)} (h : f ⊆ g) :
    faceWeights f ⊆ faceWeights g :=
  fun _ hw => ⟨hw.1, fun i hi => hw.2 i (fun hf => hi (h hf))⟩

theorem isCompact_faceWeights {m : ℕ} (f : Finset (Fin m)) : IsCompact (faceWeights f) := by
  have he : faceWeights f = stdSimplex ℝ (Fin m) ∩ ⋂ i, ⋂ _ : i ∉ f, {w | w i = 0} := by
    ext w
    simp [faceWeights]
  rw [he]
  exact (isCompact_stdSimplex ℝ (Fin m)).inter_right
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const)

theorem barycenter_triangleMap {m : ℕ} {p : Fin m → Coordinates} {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {w : Fin m → ℝ}
    (hw : w ∈ faceWeights {i, j, k}) :
    barycenter p w = triangleMap (p i) (p j) (p k) (w j, w k) := by
  have sum3 (z : Fin m → ℝ) (hz : ∀ l, l ∉ ({i, j, k} : Finset (Fin m)) → z l = 0) :
      ∑ l, z l = z i + z j + z k := by
    rw [← Finset.sum_subset (Finset.subset_univ {i, j, k}) (fun l _ hl => hz l hl)]
    simp [hij, hik, hjk, add_assoc]
  have hs := hw.1.2
  rw [sum3 w hw.2] at hs
  funext l
  unfold barycenter
  rw [sum3 _ (fun a ha => by simp [hw.2 a ha])]
  rw [show w i = 1 - w j - w k by linarith]
  dsimp [triangleMap]
  ring

theorem barycenter_injOn_triangle {m : ℕ} (p : Fin m → Coordinates) {i j k : Fin m}
    (h : doubledSignedArea (p i) (p j) (p k) ≠ 0) :
    Set.InjOn (barycenter p) (faceWeights {i, j, k}) := by
  intro u hu v hv huv
  have hij : i ≠ j := by rintro rfl; exact h (by simp [doubledSignedArea])
  have hik : i ≠ k := by rintro rfl; exact h (by simp [doubledSignedArea])
  have hjk : j ≠ k := by rintro rfl; exact h (by simp [doubledSignedArea]; ring)
  have sum3 (w : Fin m → ℝ) (hw : ∀ l, l ∉ ({i, j, k} : Finset (Fin m)) → w l = 0) :
      ∑ l, w l = w i + w j + w k := by
    rw [← Finset.sum_subset (Finset.subset_univ {i, j, k}) (fun l _ hl => hw l hl)]
    simp [hij, hik, hjk, add_assoc]
  rw [barycenter_triangleMap hij hik hjk hu, barycenter_triangleMap hij hik hjk hv] at huv
  have he := (triangleHomeomorph (p i) (p j) (p k) h).injective huv
  have hj := congrArg Prod.fst he
  have hk := congrArg Prod.snd he
  have hsu := hu.1.2
  have hsv := hv.1.2
  rw [sum3 u hu.2] at hsu
  rw [sum3 v hv.2] at hsv
  funext l
  by_cases hli : l = i
  · subst l
    linarith
  by_cases hlj : l = j
  · subst l
    exact hj
  by_cases hlk : l = k
  · subst l
    exact hk
  have hm : l ∉ ({i, j, k} : Finset (Fin m)) := by simp [hli, hlj, hlk]
  rw [hu.2 l hm, hv.2 l hm]

theorem mesh_weights_unique {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (hp : MeshEmbedding mesh p) {f g : Finset (Fin mesh.vertexCount)}
    (hf : f ∈ mesh.faces) (hg : g ∈ mesh.faces)
    {u v : Fin mesh.vertexCount → ℝ} (hu : u ∈ faceWeights f) (hv : v ∈ faceWeights g)
    (he : barycenter p u = barycenter p v) : u = v := by
  have hx : barycenter p u ∈ FaceHull p f ∩ FaceHull p g :=
    ⟨mem_faceHull_iff_weights.mpr ⟨u, hu, rfl⟩, mem_faceHull_iff_weights.mpr ⟨v, hv, he.symm⟩⟩
  rw [hp.2.2 f hf g hg] at hx
  obtain ⟨w, hw, hwx⟩ := mem_faceHull_iff_weights.mp hx
  have unique (a : Finset (Fin mesh.vertexCount)) (ha : a ∈ mesh.faces)
      (z : Fin mesh.vertexCount → ℝ) (hz : z ∈ faceWeights a)
      (hwa : w ∈ faceWeights a) (hez : barycenter p z = barycenter p w) : z = w := by
    obtain ⟨i, j, k, rfl, hn⟩ := hp.2.1 a ha
    exact barycenter_injOn_triangle p hn hz hwa hez
  exact (unique f hf u hu (faceWeights_mono Finset.inter_subset_left hw) hwx.symm).trans
    (unique g hg v hv (faceWeights_mono Finset.inter_subset_right hw) (he.symm.trans hwx.symm)).symm

theorem isClosed_barycenter_collision {m : ℕ} (f g : Finset (Fin m)) :
    IsClosed {p : Fin m → Coordinates | ∃ u ∈ faceWeights f, ∃ v ∈ faceWeights g,
      (∀ i, u i = 0 ∨ v i = 0) ∧ barycenter p u = barycenter p v} := by
  let D := faceWeights f ×ˢ faceWeights g
  let W := {z : (Fin m → Coordinates) × D |
    (∀ i, z.2.val.1 i = 0 ∨ z.2.val.2 i = 0) ∧
      barycenter z.1 z.2.val.1 = barycenter z.1 z.2.val.2}
  let : CompactSpace D := isCompact_iff_compactSpace.mp
    ((isCompact_faceWeights f).prod (isCompact_faceWeights g))
  have hfst : Continuous (fun z : (Fin m → Coordinates) × D => z.2.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have hsnd : Continuous (fun z : (Fin m → Coordinates) × D => z.2.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  have hc : IsClosed W := by
    have he : W = (⋂ i, {z : (Fin m → Coordinates) × D |
        z.2.val.1 i = 0} ∪ {z | z.2.val.2 i = 0}) ∩
        {z | barycenter z.1 z.2.val.1 = barycenter z.1 z.2.val.2} := by
      ext z
      simp [W]
    rw [he]
    refine (isClosed_iInter fun i =>
      (isClosed_eq ((continuous_apply i).comp hfst) continuous_const).union
        (isClosed_eq ((continuous_apply i).comp hsnd) continuous_const)).inter ?_
    apply isClosed_eq
    · unfold barycenter
      fun_prop
    · unfold barycenter
      fun_prop
  convert isClosedMap_fst_of_compactSpace W hc using 1
  ext p
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    exact ⟨(p, ⟨(u, v), hu, hv⟩), h, rfl⟩
  · rintro ⟨⟨p, ⟨⟨u, v⟩, hu, hv⟩⟩, h, rfl⟩
    exact ⟨u, hu, v, hv, h⟩

theorem exists_disjoint_weight_collision {m : ℕ} {p : Fin m → Coordinates}
    {f g : Finset (Fin m)} {u v : Fin m → ℝ}
    (hu : u ∈ faceWeights f) (hv : v ∈ faceWeights g)
    (he : barycenter p u = barycenter p v) (hne : u ≠ v) :
    ∃ a ∈ faceWeights f, ∃ b ∈ faceWeights g,
      (∀ i, a i = 0 ∨ b i = 0) ∧ barycenter p a = barycenter p b := by
  let a₀ (i : Fin m) := u i - min (u i) (v i)
  let b₀ (i : Fin m) := v i - min (u i) (v i)
  let totalWeight := ∑ i, a₀ i
  have ha (i : Fin m) : 0 ≤ a₀ i := sub_nonneg.mpr (min_le_left _ _)
  have hb (i : Fin m) : 0 ≤ b₀ i := sub_nonneg.mpr (min_le_right _ _)
  have hs : ∑ i, b₀ i = totalWeight := by
    dsimp [b₀, totalWeight, a₀]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hu.1.2, hv.1.2]
  have hp : 0 < totalWeight := by
    by_contra! h
    have hz : totalWeight = 0 := le_antisymm h (Finset.sum_nonneg fun i _ => ha i)
    apply hne
    funext i
    have ha' : a₀ i ≤ totalWeight := Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
    have hb' : b₀ i ≤ totalWeight := hs ▸
      Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)
    simp only [hz] at ha' hb'
    change u i - min (u i) (v i) ≤ 0 at ha'
    change v i - min (u i) (v i) ≤ 0 at hb'
    exact le_antisymm (le_trans (sub_nonpos.mp ha') (min_le_right _ _))
      (le_trans (sub_nonpos.mp hb') (min_le_left _ _))
  refine ⟨fun i => a₀ i / totalWeight, ⟨⟨fun i => div_nonneg (ha i) hp.le, ?_⟩, ?_⟩,
    fun i => b₀ i / totalWeight, ⟨⟨fun i => div_nonneg (hb i) hp.le, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hp.ne']
  · intro i hi
    simp [a₀, hu.2 i hi, min_eq_left (hv.1.1 i)]
  · rw [← Finset.sum_div, hs, div_self hp.ne']
  · intro i hi
    simp [b₀, hv.2 i hi, min_eq_right (hu.1.1 i)]
  · intro i
    rcases le_total (u i) (v i) with h | h
    · exact Or.inl (by simp [a₀, min_eq_left h])
    · exact Or.inr (by simp [b₀, min_eq_right h])
  · funext k
    unfold barycenter
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    dsimp [a₀, b₀]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [show ∑ i, u i * p i k = ∑ i, v i * p i k from congrFun he k]

set_option maxHeartbeats 800000 in
theorem isOpen_meshEmbedding (mesh : Mesh) :
    IsOpen {p : Fin mesh.vertexCount → Coordinates | MeshEmbedding mesh p} := by
  classical
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  change MeshEmbedding mesh p at hp
  let V := Fin mesh.vertexCount
  let F := {f // f ∈ mesh.faces}
  choose i j k hface using (fun f : F => hp.2.1 f.val f.property)
  let N (a b : V) : Set (V → Coordinates) := {q | q a ≠ q b}
  let T (f : F) : Set (V → Coordinates) :=
    {q | doubledSignedArea (q (i f)) (q (j f)) (q (k f)) ≠ 0}
  let C (f g : F) : Set (V → Coordinates) :=
    {q | ∃ u ∈ faceWeights f.val, ∃ v ∈ faceWeights g.val,
      (∀ a, u a = 0 ∨ v a = 0) ∧ barycenter q u = barycenter q v}ᶜ
  have hn (a b : V) : IsOpen (N a b) :=
    (isClosed_eq (continuous_apply a) (continuous_apply b)).isOpen_compl
  have ht (f : F) : IsOpen (T f) :=
    (isClosed_eq (doubledSignedArea_continuous (fun q : V → Coordinates => q (i f))
      (fun q => q (j f)) (fun q => q (k f))
      (continuous_apply _) (continuous_apply _) (continuous_apply _))
      continuous_const).isOpen_compl
  have hc (f g : F) : IsOpen (C f g) :=
    (isClosed_barycenter_collision f.val g.val).isOpen_compl
  have hN : (⋂ a : V, ⋂ b : V, ⋂ _ : a ≠ b, N a b) ∈ 𝓝 p := by
    refine (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      isOpen_iInter_of_finite fun _ => hn a b).mem_nhds ?_
    simp only [mem_iInter]
    exact fun a b hab he => hab (hp.1 he)
  have hT : (⋂ f : F, T f) ∈ 𝓝 p :=
    (isOpen_iInter_of_finite ht).mem_nhds (mem_iInter.mpr fun f => (hface f).2)
  have hC : (⋂ f : F, ⋂ g : F, C f g) ∈ 𝓝 p := by
    refine (isOpen_iInter_of_finite fun f => isOpen_iInter_of_finite (hc f)).mem_nhds ?_
    simp only [C, mem_iInter, mem_compl_iff, mem_ofPred_eq]
    rintro f g ⟨u, hu, v, hv, hz, he⟩
    have h := mesh_weights_unique hp f.property g.property hu hv he
    subst v
    have hzero : ∀ a, u a = 0 := fun a => (hz a).elim id id
    simpa [hzero] using hu.1.2
  filter_upwards [hN, hT, hC] with q hq htri hnoc
  refine ⟨?_, ?_, ?_⟩
  · intro a b he
    by_contra hn
    exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hq a) b) hn he
  · intro f hf
    let x : F := ⟨f, hf⟩
    exact ⟨i x, j x, k x, (hface x).1, mem_iInter.mp htri x⟩
  ·
    intro f hf g hg
    apply Subset.antisymm
    · intro x hx
      obtain ⟨u, hu, hux⟩ := mem_faceHull_iff_weights.mp hx.1
      obtain ⟨v, hv, hvx⟩ := mem_faceHull_iff_weights.mp hx.2
      have he : u = v := by
        by_contra hn
        exact mem_iInter.mp (mem_iInter.mp hnoc ⟨f, hf⟩) ⟨g, hg⟩
          (exists_disjoint_weight_collision hu hv (hux.trans hvx.symm) hn)
      subst v
      refine mem_faceHull_iff_weights.mpr ⟨u, ⟨hu.1, ?_⟩, hux⟩
      intro a ha
      by_cases h : a ∈ f
      · exact hv.2 a (fun hg => ha (Finset.mem_inter.mpr ⟨h, hg⟩))
      · exact hu.2 a h
    · intro x hx
      obtain ⟨u, hu, hux⟩ := mem_faceHull_iff_weights.mp hx
      exact ⟨mem_faceHull_iff_weights.mpr ⟨u, faceWeights_mono Finset.inter_subset_left hu, hux⟩,
        mem_faceHull_iff_weights.mpr ⟨u, faceWeights_mono Finset.inter_subset_right hu, hux⟩⟩

theorem vertex_mem_faceHull {m : ℕ} (p : Fin m → Coordinates)
    {f : Finset (Fin m)} {i : Fin m} (hi : i ∈ f) : p i ∈ FaceHull p f := by
  refine ⟨fun j => if j = i then 1 else 0, fun j => by dsimp; split_ifs <;> norm_num, ?_, ?_, ?_⟩
  · intro j hj
    have hne : j ≠ i := fun h => hj (h.symm ▸ hi)
    simp [hne]
  · simp
  · intro k
    simp [ite_mul]

theorem reference_faces_nonempty {mesh : Mesh} (href : IsReferenceTriangulation mesh) :
    mesh.faces.Nonempty := by
  have hm : 0 < mesh.vertexCount := by have := href.1; omega
  let i : Fin mesh.vertexCount := ⟨0, hm⟩
  have hi := vertex_mem_faceHull (ReferencePoints mesh.vertexCount) (Finset.mem_univ i)
  rw [← href.2.2] at hi
  obtain ⟨f, hf, _⟩ := mem_iUnion₂.mp hi
  exact ⟨f, hf⟩

theorem isClosed_affineCongruent_mesh {X : Type*} [TopologicalSpace X] {m₁ m₂ : Mesh}
    (p : X → Fin m₁.vertexCount → Coordinates) (q : X → Fin m₂.vertexCount → Coordinates)
    (hp : Continuous p) (hq : Continuous q)
    {f : Finset (Fin m₁.vertexCount)} (hf : f ∈ m₁.faces)
    {i : Fin m₁.vertexCount} (hi : i ∈ f) :
    IsClosed {z | AffineCongruent (MeshRegion m₁ (p z)) (MeshRegion m₂ (q z))} := by
  let D := {A : Matrix (Fin 2) (Fin 2) ℝ | IsOrthogonalMatrix A} ×ˢ
    stdSimplex ℝ (Fin m₂.vertexCount)
  let : CompactSpace D := isCompact_iff_compactSpace.mp
    (isCompact_orthogonal.prod (isCompact_stdSimplex ℝ (Fin m₂.vertexCount)))
  let A (w : X × D) := w.2.val.1
  let t (w : X × D) : Coordinates :=
    barycenter (q w.1) w.2.val.2 - placePoint (A w) 0 (p w.1 i)
  let p' (w : X × D) (j : Fin m₁.vertexCount) := placePoint (A w) (t w) (p w.1 j)
  let q' (w : X × D) := q w.1
  have hA : Continuous A :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous t := by
    refine Continuous.sub ?_ (placePoint_continuous A (fun _ => 0) (fun w => p w.1 i) hA continuous_const ?_)
    · unfold barycenter
      fun_prop
    · exact (continuous_apply i).comp (hp.comp continuous_fst)
  have hp' : Continuous p' := continuous_pi fun j =>
    placePoint_continuous A t (fun w => p w.1 j) hA ht
      ((continuous_apply j).comp (hp.comp continuous_fst))
  have hq' : Continuous q' := hq.comp continuous_fst
  have hclosed {m₁ m₂ : Mesh} (p₁ : X × D → Fin m₁.vertexCount → Coordinates)
      (p₂ : X × D → Fin m₂.vertexCount → Coordinates)
      (h₁ : Continuous p₁) (h₂ : Continuous p₂) :
      IsClosed {w | MeshRegion m₁ (p₁ w) ⊆ MeshRegion m₂ (p₂ w)} := by
    have he : {w | MeshRegion m₁ (p₁ w) ⊆ MeshRegion m₂ (p₂ w)} =
        ⋂ f : {f // f ∈ m₁.faces}, ⋂ a : faceWeights f.val,
          {w | barycenter (p₁ w) a.val ∈ MeshRegion m₂ (p₂ w)} := by
      ext w
      simp only [mem_ofPred_eq, mem_iInter]
      constructor
      · intro h f a
        exact h (mem_iUnion₂.mpr ⟨f.val, f.property,
          mem_faceHull_iff_weights.mpr ⟨a.val, a.property, rfl⟩⟩)
      · intro h x hx
        obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
        obtain ⟨a, ha, rfl⟩ := mem_faceHull_iff_weights.mp hxf
        exact h ⟨f, hf⟩ ⟨a, ha⟩
    rw [he]
    refine isClosed_iInter fun f => isClosed_iInter fun a =>
      isClosed_mem_meshRegion p₂ _ h₂ ?_
    unfold barycenter
    fun_prop
  let W := {w | MeshRegion m₁ (p' w) ⊆ MeshRegion m₂ (q' w)} ∩
    {w | MeshRegion m₂ (q' w) ⊆ MeshRegion m₁ (p' w)}
  have hW : IsClosed W := (hclosed p' q' hp' hq').inter (hclosed q' p' hq' hp')
  convert isClosedMap_fst_of_compactSpace W hW using 1
  ext z
  constructor
  · rintro ⟨B, s, hB, he⟩
    have hy : placePoint B s (p z i) ∈ MeshRegion m₂ (q z) := by
      rw [← he]
      exact ⟨p z i, mem_iUnion₂.mpr ⟨f, hf, vertex_mem_faceHull _ hi⟩, rfl⟩
    obtain ⟨g, _, hyg⟩ := mem_iUnion₂.mp hy
    obtain ⟨u, hu, hue⟩ := mem_faceHull_iff_weights.mp hyg
    let w : X × D := (z, ⟨(B, u), hB, hu.1⟩)
    have htw : t w = s := by
      change barycenter (q z) u - placePoint B 0 (p z i) = s
      rw [hue]
      funext k
      simp [placePoint]
    have h : MeshRegion m₁ (p' w) = MeshRegion m₂ (q' w) := by
      rw [← he, image_meshRegion]
      simp only [p', htw, A, w]
      rfl
    exact ⟨w, ⟨h.le, h.ge⟩, rfl⟩
  · rintro ⟨w, ⟨h₁, h₂⟩, rfl⟩
    refine ⟨A w, t w, w.2.property.1, ?_⟩
    rw [image_meshRegion]
    exact Subset.antisymm h₁ h₂

theorem goodCode_of_triangulations {n : ℕ} (mesh : Fin n → Mesh)
    (p : (v : Fin n) → Fin (mesh v).vertexCount → Coordinates)
    (href : ∀ v, IsReferenceTriangulation (mesh v))
    (hemb : ∀ v, MeshEmbedding (mesh v) (p v))
    (hne : ∀ v w, v ≠ w → ¬ AffineCongruent
      (MeshRegion (mesh v) (p v)) (MeshRegion (mesh w) (p w))) :
    ∃ (code : PatchCode n) (_ : code.mesh = mesh) (q : Parameters code),
      GoodCode code ∧ q ∈ interior {r | InBox code r} ∧
        ∀ v, MeshRegion (code.mesh v) (q v) = MeshRegion (mesh v) (p v) := by
  classical
  choose f hf using fun v => reference_faces_nonempty (href v)
  choose i j k htriangle using fun v => (hemb v).2.1 (f v) (hf v)
  let area (v : Fin n) := |doubledSignedArea (p v (i v)) (p v (j v)) (p v (k v))|
  have harea (v : Fin n) : 0 < area v := abs_pos.mpr (htriangle v).2
  have hmin : ∃ a : ℚ, 0 < a ∧ ∀ v, 2 * (a : ℝ) < area v := by
    let s := (Finset.univ : Finset (Fin n)).image area ∪ {1}
    have hs : s.Nonempty := ⟨1, by simp [s]⟩
    have hspos : 0 < s.min' hs := by
      have h := s.min'_mem hs
      simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_singleton] at h
      rcases h with ⟨v, h⟩ | h
      · rw [← h]
        exact harea v
      · rw [h]
        norm_num
    obtain ⟨a, ha, halt⟩ := exists_rat_btwn (show (0 : ℝ) < s.min' hs / 2 by positivity)
    refine ⟨a, by exact_mod_cast ha, ?_⟩
    intro v
    have hm : area v ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
    have hle : s.min' hs ≤ area v := Finset.min'_le s (area v) hm
    exact (show 2 * (a : ℝ) < s.min' hs by linarith).trans_le hle
  obtain ⟨a, ha, ha'⟩ := hmin
  let sq (vi : Σ v : Fin n, Fin (mesh v).vertexCount) := SquaredDistance (p vi.1 vi.2) 0
  let sqs := (Finset.univ.image sq : Finset ℝ) ∪ {1}
  obtain ⟨R, hR⟩ := exists_nat_gt (sqs.max' (⟨1, by simp [sqs]⟩ : sqs.Nonempty))
  have hsR (v : Fin n) (l : Fin (mesh v).vertexCount) :
      SquaredDistance (p v l) 0 < (R : ℝ) ^ 2 := by
    have h := Finset.le_max' sqs (sq (⟨v, l⟩ : Σ v : Fin n, Fin (mesh v).vertexCount))
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨v, l⟩ : Σ v : Fin n, Fin (mesh v).vertexCount))))
    have h1 := Finset.le_max' sqs 1 (by simp [sqs])
    change sq (⟨v, l⟩ : Σ v : Fin n, Fin (mesh v).vertexCount) < _
    nlinarith
  have hRpos : 0 < R := by
    have h1 := Finset.le_max' sqs 1 (by simp [sqs])
    exact_mod_cast (show (0 : ℝ) < (R : ℝ) by linarith)
  let c : PatchCode n := ⟨mesh, fun _ _ _ => 0, fun _ _ _ => 0, R, a, 1⟩
  let U₁ : Set (Parameters c) := ⋂ v, {q | MeshEmbedding (mesh v) (q v)}
  let U₂ : Set (Parameters c) := ⋂ v, ⋂ l, {q | SquaredDistance (q v l) 0 < (R : ℝ) ^ 2}
  let U₃ : Set (Parameters c) := ⋂ v, {q |
    2 * (a : ℝ) < |doubledSignedArea (q v (i v)) (q v (j v)) (q v (k v))|}
  let U₄ : Set (Parameters c) := ⋂ v, ⋂ w, ⋂ _ : v ≠ w,
    {q | AffineCongruent (MeshRegion (mesh v) (q v)) (MeshRegion (mesh w) (q w))}ᶜ
  have hU₁ : IsOpen U₁ := by
    refine isOpen_iInter_of_finite fun v => ?_
    change IsOpen ((fun q : Parameters c => q v) ⁻¹' {r | MeshEmbedding (mesh v) r})
    exact (isOpen_meshEmbedding (mesh v)).preimage (continuous_apply v)
  have hU₂ : IsOpen U₂ := by
    refine isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun l =>
      isOpen_lt ?_ continuous_const
    unfold SquaredDistance
    fun_prop
  have hU₃ : IsOpen U₃ :=
    isOpen_iInter_of_finite fun v => isOpen_lt continuous_const
      ((doubledSignedArea_continuous (fun q : Parameters c => q v (i v))
        (fun q => q v (j v)) (fun q => q v (k v))
        ((continuous_apply (i v)).comp (continuous_apply v))
        ((continuous_apply (j v)).comp (continuous_apply v))
        ((continuous_apply (k v)).comp (continuous_apply v))).abs)
  have hU₄ : IsOpen U₄ := by
    refine isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun w =>
      isOpen_iInter_of_finite fun _ => ?_
    exact (isClosed_affineCongruent_mesh (fun q : Parameters c => q v) (fun q => q w)
      (continuous_apply v) (continuous_apply w) (hf v)
      ((htriangle v).1.symm ▸ Finset.mem_insert_self _ _ : i v ∈ f v)).isOpen_compl
  let U := U₁ ∩ (U₂ ∩ (U₃ ∩ U₄))
  have hU : IsOpen U := hU₁.inter (hU₂.inter (hU₃.inter hU₄))
  have hpU : p ∈ U := by
    simp only [U, U₁, U₂, U₃, U₄, mem_inter_iff, mem_iInter, mem_compl_iff]
    exact ⟨hemb, hsR, ha', hne⟩
  obtain ⟨low, high, hstrict, hsmall⟩ := rational_box_in_neighborhood c p U (hU.mem_nhds hpU)
  let code := {c with lo := low, hi := high}
  have hid : p ∈ interior {q | InBox code q} := by
    let O : Set (Parameters code) := ⋂ v, ⋂ j, ⋂ k, {q |
      (low v j k : ℝ) < q v j k ∧ q v j k < (high v j k : ℝ)}
    have he : IsOpen O := by
      refine isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun k => ?_
      have hc : Continuous (fun q : Parameters code => q v j k) :=
        (continuous_apply k).comp ((continuous_apply j).comp (continuous_apply v))
      exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
    have hsub : O ⊆ {q | InBox code q} := by
      intro q hq v j k
      have h := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hq v) j) k
      exact ⟨h.1.le, h.2.le⟩
    exact interior_maximal hsub he (by simpa only [O, mem_iInter, mem_ofPred_eq] using hstrict)
  refine ⟨code, rfl, p, ⟨hRpos, ha, Nat.zero_lt_one, href, ⟨p, interior_subset hid⟩, ?_⟩,
    hid, fun _ => rfl⟩
  intro q hq
  have h := hsmall q hq
  simp only [U, U₁, U₂, U₃, U₄, mem_inter_iff, mem_iInter, mem_compl_iff] at h
  exact ⟨h.1, fun v j => (h.2.1 v j).le, fun v =>
    ⟨i v, j v, k v, (htriangle v).1 ▸ hf v, (h.2.2.1 v).le⟩, h.2.2.2⟩

theorem criterion_of_realizable_of_triangulations {n : ℕ} {edges : Finset (Finset (Fin n))}
    (h : IsRealizable edges)
    (triangulate : ∀ P : Set Plane, IsPolygon P →
      ∃ (mesh : Mesh) (p : Fin mesh.vertexCount → Coordinates),
        IsReferenceTriangulation mesh ∧ MeshEmbedding mesh p ∧
          P = planeCoordinates ⁻¹' MeshRegion mesh p) :
    PassesFinitePatchCriterion edges := by
  apply criterion_of_realizable_of_geometry h
  intro P hP hdistinct
  choose mesh p hm hp he using fun v => triangulate (P v) (hP v)
  have hc v w (hne : v ≠ w) : ¬ AffineCongruent
      (MeshRegion (mesh v) (p v)) (MeshRegion (mesh w) (p w)) := by
    intro ht
    apply hdistinct v w hne
    rw [he v, he w]
    exact polygonCongruent_of_affineCongruent ht
  obtain ⟨code, _, q, hcode, hq, hregions⟩ := goodCode_of_triangulations mesh p hm hp hc
  exact ⟨code, q, hcode, hq, fun v => by rw [hregions v, ← he v]⟩

/-! ## The frontier of an embedded triangulated polygon -/

theorem faceHull_eq_convexHull {m : ℕ} (p : Fin m → Coordinates) (f : Finset (Fin m)) :
    FaceHull p f = convexHull ℝ (p '' (f : Set (Fin m))) := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨w, hn, hz, hs, he⟩ := hx
    have hs' : ∑ i ∈ f, w i = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ f) (fun i _ hi => hz i hi)]
      exact hs
    have h := f.centerMass_mem_convexHull (w := w) (fun i _ => hn i)
      (hs'.symm ▸ zero_lt_one) (z := p) (fun i hi => mem_image_of_mem _ hi)
    convert h using 1
    ext k
    simp only [Finset.centerMass, hs', inv_one, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, he k, one_mul]
    exact (Finset.sum_subset (f := fun i => w i * p i k) (Finset.subset_univ f)
      (fun i _ hi => by rw [hz i hi, zero_mul])).symm
  · apply convexHull_min
    · rintro _ ⟨i, hi, rfl⟩
      exact vertex_mem_faceHull p hi
    · intro x hx y hy a b ha hb hab
      obtain ⟨u, hun, huz, hus, hux⟩ := hx
      obtain ⟨v, hvn, hvz, hvs, hvy⟩ := hy
      refine ⟨fun i => a * u i + b * v i, fun i => add_nonneg
        (mul_nonneg ha (hun i)) (mul_nonneg hb (hvn i)), ?_, ?_, ?_⟩
      · intro i hi
        simp [huz i hi, hvz i hi]
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hus, hvs, hab]
      · intro k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hux, hvy, add_mul,
          Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

theorem meshRegion_isClosed {mesh : Mesh} (p : Fin mesh.vertexCount → Coordinates) :
    IsClosed (MeshRegion mesh p) := by
  exact (isClosed_mem_meshRegion (fun _ : Coordinates => p) id
    continuous_const continuous_id)

theorem eventually_triangle_iff_side (a b c : Coordinates)
    (hd : doubledSignedArea a b c ≠ 0) (u : ℝ) (hu : 0 < u) (hu' : u < 1) :
    ∀ᶠ y in 𝓝 (triangleMap a b c (u, 0)),
      y ∈ triangleMap a b c '' triangleUV ↔
        0 ≤ doubledSignedArea a b y / doubledSignedArea a b c := by
  let e := triangleHomeomorph a b c hd
  have h₁ : Continuous (fun y => (e.symm y).1) := continuous_fst.comp e.symm.continuous
  have h₂ : Continuous (fun y => (e.symm y).1 + (e.symm y).2) :=
    h₁.add (continuous_snd.comp e.symm.continuous)
  have he : e.symm (triangleMap a b c (u, 0)) = (u, 0) := e.symm_apply_apply _
  have hx₁ : ∀ᶠ y in 𝓝 (triangleMap a b c (u, 0)), 0 < (e.symm y).1 :=
    (isOpen_lt continuous_const h₁).mem_nhds (by simpa only [mem_ofPred_eq, he] using hu)
  have hx₂ : ∀ᶠ y in 𝓝 (triangleMap a b c (u, 0)), (e.symm y).1 + (e.symm y).2 < 1 :=
    (isOpen_lt h₂ continuous_const).mem_nhds (by simpa only [mem_ofPred_eq, he, add_zero] using hu')
  filter_upwards [hx₁, hx₂] with y hy₁ hy₂
  change (y ∈ e '' triangleUV) ↔ _
  rw [e.image_eq_preimage_symm]
  change ((0 ≤ (e.symm y).1 ∧ 0 ≤ (e.symm y).2 ∧ (e.symm y).1 + (e.symm y).2 ≤ 1) ↔ _)
  have hsecond : (e.symm y).2 = doubledSignedArea a b y / doubledSignedArea a b c := rfl
  simp only [hy₁.le, hy₂.le, true_and, and_true]
  rw [hsecond]

theorem signedArea_triangleMap (a b c : Coordinates) (z : ℝ × ℝ) :
    doubledSignedArea a b (triangleMap a b c z) = z.2 * doubledSignedArea a b c := by
  simp only [doubledSignedArea, triangleMap]
  ring

theorem halfspace_not_nhds_edge (a b c : Coordinates) (h : doubledSignedArea a b c ≠ 0) (u : ℝ) :
    {y | 0 ≤ doubledSignedArea a b y / doubledSignedArea a b c} ∉
      𝓝 (triangleMap a b c (u, 0)) := by
  intro hn
  have hc : Continuous (fun v : ℝ => triangleMap a b c (u, v)) :=
    (triangleMap_continuous _ _ _).comp (continuous_const.prodMk continuous_id)
  have H := hc.continuousAt.preimage_mem_nhds (x := (0 : ℝ)) hn
  have he : (fun v : ℝ => triangleMap a b c (u, v)) ⁻¹'
      {y | 0 ≤ doubledSignedArea a b y / doubledSignedArea a b c} = Ici 0 := by
    ext v
    change (0 ≤ doubledSignedArea a b (triangleMap a b c (u, v)) / doubledSignedArea a b c) ↔ 0 ≤ v
    rw [signedArea_triangleMap, mul_div_cancel_right₀ _ h]
  rw [he, ← mem_interior_iff_mem_nhds, interior_Ici] at H
  exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < 0 from H)

theorem punctured_ball_preconnected (x : Coordinates) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball x r \ {x}) := by
  let e := OpenPartialHomeomorph.univBall x r
  have heS : e.source = univ := OpenPartialHomeomorph.univBall_source x r
  have heT : e.target = Metric.ball x r := OpenPartialHomeomorph.univBall_target x hr
  have e0 : e 0 = x := OpenPartialHomeomorph.univBall_apply_zero x r
  have he : e '' ({0}ᶜ : Set Coordinates) = Metric.ball x r \ {x} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzS : z ∈ e.source := by rw [heS]; trivial
      refine ⟨heT ▸ e.mapsTo hzS, ?_⟩
      intro h
      have heq : e z = e 0 := h.trans e0.symm
      exact hz (e.injOn hzS (by rw [heS]; trivial) heq)
    · rintro ⟨hy, hne⟩
      obtain ⟨z, _, rfl⟩ := e.surjOn (heT.symm ▸ hy)
      exact ⟨z, fun hz => hne (by rw [show z = 0 from hz, e0]; rfl), rfl⟩
  rw [← he]
  exact ((isPathConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by norm_num [Coordinates, Module.finrank_fin_fun]))
    (0 : Coordinates)).isConnected.isPreconnected).image e
      (OpenPartialHomeomorph.continuous_univBall x r).continuousOn

theorem frontier_subset_closed_of_off_finite {K C : Set Coordinates}
    (hK : IsClosed K) (hreg : closure (interior K) = K) (hC : IsClosed C)
    (V : Finset Coordinates) (h : frontier K ⊆ C ∪ (V : Set Coordinates)) :
    frontier K ⊆ C := by
  classical
  intro x hx
  by_contra hxc
  have hxV : x ∈ V := (h hx).resolve_left hxc
  let U := (C ∪ ((V.erase x : Finset Coordinates) : Set Coordinates))ᶜ
  have hU : IsOpen U := (hC.union (V.erase x).finite_toSet.isClosed).isOpen_compl
  have hxU : x ∈ U := by simp [U, hxc]
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  let W := Metric.ball x r \ {x}
  have hw : W ⊆ interior K ∪ Kᶜ := by
    intro y hy
    by_cases hky : y ∈ K
    · left
      by_contra hyi
      have hyf : y ∈ frontier K := ⟨hK.closure_eq.symm ▸ hky, hyi⟩
      have hyU := hB hy.1
      rcases h hyf with hyC | hyV
      · exact hyU (Or.inl hyC)
      · exact hyU (Or.inr (Finset.mem_erase.mpr ⟨hy.2, hyV⟩))
    · exact Or.inr hky
  have hP := punctured_ball_preconnected x hr
  have hxK := hK.closure_eq ▸ hx.1
  have hin : (W ∩ interior K).Nonempty := by
    rw [← hreg] at hxK
    obtain ⟨y, ⟨hy, hy'⟩⟩ : (Metric.ball x r ∩ _).Nonempty := mem_closure_iff_nhds.mp hxK _ (Metric.ball_mem_nhds _ hr)
    exact ⟨y, ⟨hy, fun he => hx.2 (he ▸ hy')⟩, hy'⟩
  have hout : (W ∩ Kᶜ).Nonempty := by
    have H : x ∈ closure Kᶜ := by rw [closure_compl]; exact hx.2
    obtain ⟨y, ⟨hy, hy'⟩⟩ : (Metric.ball x r ∩ _).Nonempty := mem_closure_iff_nhds.mp H _ (Metric.ball_mem_nhds _ hr)
    exact ⟨y, ⟨hy, fun he => hy' (he.symm ▸ hxK)⟩, hy'⟩
  have hdis : W ∩ (interior K ∩ Kᶜ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun y hy => hy.2.2 (interior_subset hy.2.1)
  exact (hP (interior K) Kᶜ isOpen_interior hK.isOpen_compl hw hin hout).ne_empty hdis

theorem faceHull_pair {m : ℕ} (p : Fin m → Coordinates) (i j : Fin m) :
    FaceHull p {i, j} = segment ℝ (p i) (p j) := by
  rw [faceHull_eq_convexHull]
  rw [Finset.coe_insert, Finset.coe_singleton, image_pair, convexHull_pair]

theorem triangleMap_on_edge (a b c : Coordinates) (u : ℝ) :
    triangleMap a b c (u, 0) = AffineMap.lineMap a b u := by
  ext l
  simp [triangleMap, AffineMap.lineMap_apply_module]
  ring

theorem doubledSignedArea_cycle (a b c : Coordinates) :
    doubledSignedArea a b c = doubledSignedArea b c a := by
  unfold doubledSignedArea
  ring

theorem doubledSignedArea_swap (a b c : Coordinates) :
    doubledSignedArea a b c = -doubledSignedArea b a c := by
  unfold doubledSignedArea
  ring

theorem triangle_face_with_edge {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (hp : MeshEmbedding mesh p) {f : Finset (Fin mesh.vertexCount)} (hf : f ∈ mesh.faces)
    {i j : Fin mesh.vertexCount} (hi : i ∈ f) (hj : j ∈ f) (hne : i ≠ j) :
    ∃ k, f = {i, j, k} ∧ i ≠ k ∧ j ≠ k ∧ doubledSignedArea (p i) (p j) (p k) ≠ 0 := by
  obtain ⟨a, b, c, rfl, hd⟩ := hp.2.1 f hf
  have hab : a ≠ b := by rintro rfl; exact hd (by simp [doubledSignedArea])
  have hac : a ≠ c := by rintro rfl; exact hd (by simp [doubledSignedArea])
  have hbc : b ≠ c := by rintro rfl; exact hd (by simp [doubledSignedArea]; ring)
  have hc : doubledSignedArea (p b) (p c) (p a) ≠ 0 := by
    rwa [← doubledSignedArea_cycle]
  have hc' : doubledSignedArea (p c) (p a) (p b) ≠ 0 := by
    rwa [← doubledSignedArea_cycle]
  have hs {i j k : Fin mesh.vertexCount}
      (h : doubledSignedArea (p i) (p j) (p k) ≠ 0) :
      doubledSignedArea (p j) (p i) (p k) ≠ 0 := by
    rwa [doubledSignedArea_swap, neg_ne_zero] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl
  · rcases hj with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨c, rfl, hac, hbc, hd⟩
    · exact ⟨b, by ext; simp [or_comm], hab, hbc.symm, hs hc'⟩
  · rcases hj with rfl | rfl | rfl
    · exact ⟨c, by ext; simp [or_left_comm], hbc, hac, hs hd⟩
    · exact (hne rfl).elim
    · exact ⟨a, by ext; simp [or_comm, or_left_comm], hab.symm, hac.symm, hc⟩
  · rcases hj with rfl | rfl | rfl
    · exact ⟨b, by ext; simp [or_comm, or_left_comm], hbc.symm, hab, hc'⟩
    · exact ⟨a, by ext; simp [or_comm, or_left_comm], hac.symm, hab.symm, hs hc⟩
    · exact (hne rfl).elim

theorem areas_opposite_at_common_edge {a b c d : Coordinates}
    (hc : doubledSignedArea a b c ≠ 0) (hd : doubledSignedArea a b d ≠ 0)
    (h : triangleMap a b c '' triangleUV ∩ triangleMap a b d '' triangleUV ⊆ segment ℝ a b)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    doubledSignedArea a b c * doubledSignedArea a b d < 0 := by
  by_contra! hsign
  have hpos : 0 < doubledSignedArea a b c / doubledSignedArea a b d := by
    apply (div_pos_iff).mpr
    rcases lt_or_gt_of_ne hc with hn | hp
    · right
      exact ⟨hn, lt_of_le_of_ne (nonpos_of_mul_nonneg_right hsign hn) hd⟩
    · left
      exact ⟨hp, lt_of_le_of_ne (nonneg_of_mul_nonneg_right hsign hp) hd.symm⟩
  have E := eventually_triangle_iff_side a b d hd u hu hu'
  rw [triangleMap_on_edge] at E
  have H := (triangleMap_continuous a b c).comp
    (continuous_const.prodMk continuous_id : Continuous (fun v : ℝ => (u, v)))
  have H0 : ContinuousAt (fun v : ℝ => triangleMap a b c (u, v)) 0 := H.continuousAt
  have E' := H0.eventually (by simpa only [triangleMap_on_edge] using E)
  have Ex : ∀ᶠ v : ℝ in 𝓝 0, v < 1 - u :=
    Iio_mem_nhds (sub_pos.mpr hu')
  have E'' : ∀ᶠ v : ℝ in 𝓝[>] 0,
      (triangleMap a b c (u, v) ∈ triangleMap a b d '' triangleUV ↔
        0 ≤ doubledSignedArea a b (triangleMap a b c (u, v)) / doubledSignedArea a b d) ∧
        v < 1 - u := (E'.and Ex).filter_mono nhdsWithin_le_nhds
  obtain ⟨v, ⟨hside, hv⟩, hvpos⟩ := (E''.and self_mem_nhdsWithin).exists
  have hvp : 0 < v := hvpos
  have Htri : (u, v) ∈ triangleUV := ⟨hu.le, hvp.le, by linarith⟩
  have Hside : 0 < doubledSignedArea a b (triangleMap a b c (u, v)) /
      doubledSignedArea a b d := by
    rw [signedArea_triangleMap, mul_div_assoc]
    exact mul_pos hvp hpos
  have Hseg := h ⟨mem_image_of_mem _ Htri, hside.mpr Hside.le⟩
  rw [segment_eq_image_lineMap] at Hseg
  obtain ⟨w, _, he⟩ := Hseg
  have hz : (u, v) = (w, 0) := (triangleHomeomorph a b c hc).injective
    (he.symm.trans (triangleMap_on_edge a b c w).symm)
  exact hvp.ne' (congrArg Prod.snd hz)

theorem two_triangles_nhds_at_common_edge {a b c d : Coordinates}
    (hc : doubledSignedArea a b c ≠ 0) (hd : doubledSignedArea a b d ≠ 0)
    (h : triangleMap a b c '' triangleUV ∩ triangleMap a b d '' triangleUV ⊆ segment ℝ a b)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    triangleMap a b c '' triangleUV ∪ triangleMap a b d '' triangleUV ∈
      𝓝 (AffineMap.lineMap a b u) := by
  have H := areas_opposite_at_common_edge hc hd h hu hu'
  have Hc := eventually_triangle_iff_side a b c hc u hu hu'
  have Hd := eventually_triangle_iff_side a b d hd u hu hu'
  rw [triangleMap_on_edge] at Hc Hd
  filter_upwards [Hc, Hd] with y hyc hyd
  rcases le_total (0 : ℝ) (doubledSignedArea a b y) with hy | hy
  · rcases lt_or_gt_of_ne hc with hc' | hc'
    · have hd' := pos_of_mul_neg_right H hc'.le
      exact Or.inr (hyd.mpr (div_nonneg hy hd'.le))
    · exact Or.inl (hyc.mpr (div_nonneg hy hc'.le))
  · rcases lt_or_gt_of_ne hc with hc' | hc'
    · exact Or.inl (hyc.mpr (div_nonneg_of_nonpos hy hc'.le))
    · have hd' := neg_of_mul_neg_right H hc'.le
      exact Or.inr (hyd.mpr (div_nonneg_of_nonpos hy hd'.le))

def IsExposedEdge (mesh : Mesh) (i j : Fin mesh.vertexCount) : Prop :=
  i ≠ j ∧ ∃ f ∈ mesh.faces, {i, j} ⊆ f ∧
    ∀ g ∈ mesh.faces, {i, j} ⊆ g → g = f

theorem lineMap_weights {m : ℕ} (p : Fin m → Coordinates) {i j : Fin m}
    (hne : i ≠ j) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ w ∈ faceWeights {i, j}, w i = 1 - u ∧ w j = u ∧ barycenter p w = AffineMap.lineMap (p i) (p j) u := by
  let w (a : Fin m) := (if a = i then 1 - u else 0) + (if a = j then u else 0)
  have hn (a : Fin m) : 0 ≤ w a := add_nonneg
    (by split_ifs <;> linarith) (by split_ifs <;> linarith)
  have hsum : ∑ a, w a = 1 := by simp [w, Finset.sum_add_distrib]
  have hz (a : Fin m) (ha : a ∉ ({i, j} : Finset (Fin m))) : w a = 0 := by
    simp_all [w]
  refine ⟨w, ⟨⟨hn, hsum⟩, hz⟩, by simp [w, hne], by simp [w, hne.symm], ?_⟩
  ext l
  simp [barycenter, w, AffineMap.lineMap_apply_module, add_mul, ite_mul, Finset.sum_add_distrib]

theorem lineMap_mem_frontier_of_exposed {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (hp : MeshEmbedding mesh p) {i j : Fin mesh.vertexCount} (hedge : IsExposedEdge mesh i j)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    AffineMap.lineMap (p i) (p j) u ∈ frontier (MeshRegion mesh p) := by
  obtain ⟨hne, f, hf, hij, huq⟩ := hedge
  have hi := hij (Finset.mem_insert_self i {j})
  have hj := hij (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
  obtain ⟨k, hfk, hik, hjk, hd⟩ := triangle_face_with_edge hp hf hi hj hne
  let x := AffineMap.lineMap (p i) (p j) u
  obtain ⟨w, hw, hwi, hwj, hwx⟩ := lineMap_weights p hne hu.le hu'.le
  have hxf : x ∈ FaceHull p f :=
    mem_faceHull_iff_weights.mpr ⟨w, faceWeights_mono hij hw, hwx⟩
  have huniq (g : Finset (Fin mesh.vertexCount)) (hg : g ∈ mesh.faces)
      (hxg : x ∈ FaceHull p g) : g = f := by
    obtain ⟨v, hv, hvx⟩ := mem_faceHull_iff_weights.mp hxg
    have he := mesh_weights_unique hp hf hg (faceWeights_mono hij hw) hv (hwx.trans hvx.symm)
    subst v
    apply huq g hg
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha
    · rw [ha]
      by_contra hn
      have hh := hv.2 i hn
      linarith
    · rw [ha]
      by_contra hn
      have hh := hv.2 j hn
      linarith
  have hx : x ∈ MeshRegion mesh p := mem_iUnion₂.mpr ⟨f, hf, hxf⟩
  refine ⟨subset_closure hx, ?_⟩
  intro hin
  have H (g : {g // g ∈ mesh.faces ∧ g ≠ f}) :
      (FaceHull p g.val)ᶜ ∈ 𝓝 x :=
    (isClosed_faceHull p _).isOpen_compl.mem_nhds (fun hxg =>
      g.property.2 (huniq g.val g.property.1 hxg))
  have HH : (⋂ g : {g // g ∈ mesh.faces ∧ g ≠ f}, (FaceHull p g.val)ᶜ) ∈ 𝓝 x :=
    (Filter.iInter_mem).mpr H
  have Hnhds : FaceHull p f ∈ 𝓝 x := by
    filter_upwards [HH, mem_interior_iff_mem_nhds.mp hin] with y hy hY
    obtain ⟨g, hg, hyg⟩ := mem_iUnion₂.mp hY
    by_cases h : g = f
    · rwa [h] at hyg
    · exact (mem_iInter.mp hy ⟨g, hg, h⟩ hyg).elim
  rw [hfk, faceHull_eq_triangle p hne hik hjk] at Hnhds
  have Hside := eventually_triangle_iff_side (p i) (p j) (p k) hd u hu hu'
  rw [triangleMap_on_edge] at Hside
  have HHside : {y | 0 ≤ doubledSignedArea (p i) (p j) y / doubledSignedArea (p i) (p j) (p k)} ∈ 𝓝 x := by
    filter_upwards [Hside, Hnhds] with y hy hy'
    exact hy.mp hy'
  exact halfspace_not_nhds_edge (p i) (p j) (p k) hd u
    (by rwa [triangleMap_on_edge])

theorem exposed_faceHull_subset_frontier {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (hp : MeshEmbedding mesh p) {i j : Fin mesh.vertexCount} (hedge : IsExposedEdge mesh i j) :
    FaceHull p {i, j} ⊆ frontier (MeshRegion mesh p) := by
  rw [faceHull_pair, segment_eq_image_lineMap]
  rintro x ⟨u, hu, rfl⟩
  have H := closure_minimal
    (s := Ioo (0 : ℝ) 1) (t := (AffineMap.lineMap (p i) (p j)) ⁻¹' frontier (MeshRegion mesh p))
    (fun u hu => lineMap_mem_frontier_of_exposed hp hedge hu.1 hu.2)
    (isClosed_frontier.preimage (by fun_prop))
  rw [closure_Ioo zero_ne_one] at H
  exact H hu

theorem frontier_off_vertices_has_exposed_edge {mesh : Mesh}
    {p : Fin mesh.vertexCount → Coordinates} (hp : MeshEmbedding mesh p)
    {x : Coordinates} (hx : x ∈ frontier (MeshRegion mesh p)) (hxv : x ∉ range p) :
    ∃ i j, IsExposedEdge mesh i j ∧ x ∈ FaceHull p {i, j} := by
  have hx' : x ∈ MeshRegion mesh p := (meshRegion_isClosed p).closure_eq ▸ hx.1
  obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx'
  obtain ⟨w, hw, hwx⟩ := mem_faceHull_iff_weights.mp hxf
  have hex (i j k : Fin mesh.vertexCount) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (hfk : f = {i, j, k}) (hd : doubledSignedArea (p i) (p j) (p k) ≠ 0) (hwk : w k = 0) :
      ∃ i j, IsExposedEdge mesh i j ∧ x ∈ FaceHull p {i, j} := by
    have hw' : w ∈ faceWeights {i, j, k} := hfk ▸ hw
    have he := barycenter_triangleMap (p := p) hij hik hjk hw'
    rw [hwk, hwx, triangleMap_on_edge] at he
    have hsum : w i + w j = 1 := by
      have H := hw'.1.2
      rw [← Finset.sum_subset (Finset.subset_univ {i, j, k})
        (fun l _ hl => hw'.2 l hl)] at H
      simpa [hij, hik, hjk, hwk] using H
    have hpos : 0 < w j := by
      by_contra! h
      have H : w j = 0 := le_antisymm h (hw.1.1 j)
      exact hxv ⟨i, by simpa [H] using he.symm⟩
    have hlt : w j < 1 := by
      by_contra! h
      have H : w j = 1 := by linarith [hw.1.1 i]
      exact hxv ⟨j, by simpa [H] using he.symm⟩
    have hsub : {i, j} ⊆ f := by
      rw [hfk]
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton, true_or, or_true, true_and]
    refine ⟨i, j, ⟨hij, f, hf, hsub, ?_⟩, ?_⟩
    · intro g hg hgsub
      by_contra hne
      obtain ⟨l, hgl, hil, hjl, hdl⟩ := triangle_face_with_edge hp hg
        (hgsub (Finset.mem_insert_self _ _))
        (hgsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hij
      have hkl : k ≠ l := fun h => hne (hgl.trans (h ▸ hfk.symm))
      have hfg : f ∩ g = {i, j} := by
        rw [hfk, hgl]
        ext a
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨ha | ha | ha, hb | hb | hb⟩
          all_goals first | exact Or.inl (by assumption) | exact Or.inr (by assumption) |
            exact (hkl (ha.symm.trans hb)).elim
        · rintro (rfl | rfl) <;> simp
      have hre := hp.2.2 f hf g hg
      rw [hfg, faceHull_pair p, hfk, hgl, faceHull_eq_triangle p hij hik hjk,
        faceHull_eq_triangle p hij hil hjl] at hre
      have hnhds := two_triangles_nhds_at_common_edge hd hdl hre.le hpos hlt
      apply hx.2
      apply mem_interior_iff_mem_nhds.mpr
      rw [he]
      apply Filter.mem_of_superset hnhds
      rw [← faceHull_eq_triangle p hij hik hjk, ← faceHull_eq_triangle p hij hil hjl, ← hfk, ← hgl]
      exact union_subset (fun y hy => mem_iUnion₂.mpr ⟨f, hf, hy⟩)
        (fun y hy => mem_iUnion₂.mpr ⟨g, hg, hy⟩)
    · rw [he, faceHull_pair, segment_eq_image_lineMap]
      exact mem_image_of_mem _ ⟨hpos.le, hlt.le⟩
  obtain ⟨i, j, k, hk, hd⟩ := hp.2.1 f hf
  have hij : i ≠ j := by rintro rfl; exact hd (by simp [doubledSignedArea])
  have hik : i ≠ k := by rintro rfl; exact hd (by simp [doubledSignedArea])
  have hjk : j ≠ k := by rintro rfl; exact hd (by simp [doubledSignedArea]; ring)
  by_cases hwk : w k = 0
  · exact hex i j k hij hik hjk hk hd hwk
  by_cases hwi : w i = 0
  · exact hex j k i hjk hij.symm hik.symm (hk.trans (by ext; simp [or_comm, or_left_comm]))
      (by rwa [← doubledSignedArea_cycle]) hwi
  by_cases hwj : w j = 0
  · exact hex k i j hik.symm hjk.symm hij
      (hk.trans (by ext; simp [or_comm, or_left_comm]))
      (by rw [doubledSignedArea_cycle]; exact hd) hwj
  have hw' : w ∈ faceWeights {i, j, k} := hk ▸ hw
  have hsum : w i + w j + w k = 1 := by
    have H := hw'.1.2
    rw [← Finset.sum_subset (Finset.subset_univ {i, j, k})
      (fun l _ hl => hw'.2 l hl)] at H
    simpa [hij, hik, hjk, add_assoc] using H
  have hpt : (w j, w k) ∈ interior triangleUV := by
    rw [interior_triangleUV]
    refine ⟨lt_of_le_of_ne (hw.1.1 j) (Ne.symm hwj),
      lt_of_le_of_ne (hw.1.1 k) (Ne.symm hwk), ?_⟩
    have H := lt_of_le_of_ne (hw.1.1 i) (Ne.symm hwi)
    change w j + w k < 1
    linarith
  have Hint : x ∈ interior (FaceHull p f) := by
    rw [hk, faceHull_eq_triangle p hij hik hjk]
    let e := triangleHomeomorph (p i) (p j) (p k) hd
    change x ∈ interior (e '' triangleUV)
    rw [← e.image_interior]
    exact ⟨(w j, w k), hpt, (barycenter_triangleMap hij hik hjk hw').symm.trans hwx⟩
  exact (hx.2 (interior_mono (fun _ hy => mem_iUnion₂.mpr ⟨f, hf, hy⟩) Hint)).elim

theorem frontier_meshRegion {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (hp : MeshEmbedding mesh p) (hfaces : mesh.faces.Nonempty) :
    frontier (MeshRegion mesh p) = ⋃ ij : {ij : Fin mesh.vertexCount × Fin mesh.vertexCount //
      IsExposedEdge mesh ij.1 ij.2}, FaceHull p {ij.val.1, ij.val.2} := by
  classical
  let F := {ij : Fin mesh.vertexCount × Fin mesh.vertexCount // IsExposedEdge mesh ij.1 ij.2}
  let C := ⋃ ij : F, FaceHull p {ij.val.1, ij.val.2}
  change frontier (MeshRegion mesh p) = C
  have hC : IsClosed C := isClosed_iUnion_of_finite fun ij => isClosed_faceHull p _
  apply Subset.antisymm
  · apply frontier_subset_closed_of_off_finite (meshRegion_isClosed p)
      (regular_meshRegion hp hfaces).2.2 hC (Finset.univ.image p)
    intro x hx
    by_cases hxv : x ∈ range p
    · obtain ⟨i, rfl⟩ := hxv
      exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · obtain ⟨i, j, hedge, h⟩ := frontier_off_vertices_has_exposed_edge hp hx hxv
      exact Or.inl (mem_iUnion.mpr ⟨⟨(i, j), hedge⟩, h⟩)
  · exact iUnion_subset fun ij => exposed_faceHull_subset_frontier hp ij.property

def exposedWeights (mesh : Mesh) : Set (Fin mesh.vertexCount → ℝ) :=
  ⋃ ij : {ij : Fin mesh.vertexCount × Fin mesh.vertexCount // IsExposedEdge mesh ij.1 ij.2},
    faceWeights {ij.val.1, ij.val.2}

noncomputable def exposedWeightsHomeomorph {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (hp : MeshEmbedding mesh p) (hfaces : mesh.faces.Nonempty) :
    exposedWeights mesh ≃ₜ frontier (MeshRegion mesh p) := by
  let W := exposedWeights mesh
  have hc : IsCompact W := isCompact_iUnion fun ij => isCompact_faceWeights _
  let : CompactSpace W := isCompact_iff_compactSpace.mp hc
  let f : W → frontier (MeshRegion mesh p) := fun w => ⟨barycenter p w.val, by
    obtain ⟨ij, hj⟩ := mem_iUnion.mp w.property
    exact exposed_faceHull_subset_frontier hp ij.property
      (mem_faceHull_iff_weights.mpr ⟨w.val, hj, rfl⟩)⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    unfold barycenter
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const
  have hi : Function.Injective f := by
    intro u v he
    obtain ⟨ij, hj⟩ := mem_iUnion.mp u.property
    obtain ⟨kl, hk⟩ := mem_iUnion.mp v.property
    obtain ⟨_, a, ha, hsa, _⟩ := ij.property
    obtain ⟨_, b, hb, hsb, _⟩ := kl.property
    apply Subtype.ext
    exact mesh_weights_unique hp ha hb (faceWeights_mono hsa hj) (faceWeights_mono hsb hk)
      (congrArg Subtype.val he)
  have hs : Function.Surjective f := by
    intro x
    have H := Eq.mp (congrArg (fun s : Set Coordinates => x.val ∈ s)
      (frontier_meshRegion hp hfaces)) x.property
    obtain ⟨ij, hij⟩ := mem_iUnion.mp H
    obtain ⟨w, hw, hwe⟩ := mem_faceHull_iff_weights.mp hij
    exact ⟨⟨w, mem_iUnion.mpr ⟨ij, hw⟩⟩, Subtype.ext hwe⟩
  exact (Equiv.ofBijective f ⟨hi, hs⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap

theorem mesh_polygon {mesh : Mesh} {p : Fin mesh.vertexCount → Coordinates}
    (href : IsReferenceTriangulation mesh) (hp : MeshEmbedding mesh p) :
    IsPolygon (planeCoordinates ⁻¹' MeshRegion mesh p) := by
  classical
  let q := ReferencePoints mesh.vertexCount
  let ref : Set Plane := planeCoordinates ⁻¹' MeshRegion mesh q
  have hfaces := reference_faces_nonempty href
  let c := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  have hrefc : Convex ℝ ref := by
    change Convex ℝ (c ⁻¹' MeshRegion mesh q)
    rw [href.2.2, faceHull_eq_convexHull]
    exact (convex_convexHull ℝ _).linear_preimage c.toLinearMap
  have hpref := regular_meshRegion href.2.1 hfaces
  have hrefi : (interior ref).Nonempty := by
    rw [← planeCoordinates.preimage_interior]
    exact hpref.2.1.preimage planeCoordinates.surjective
  have hrefb : Bornology.IsBounded ref :=
    (planeCoordinates.isCompact_preimage.mpr hpref.1).isBounded
  obtain ⟨e, _, _, he⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hrefc hrefi hrefb
  let fromSphere (x : Metric.sphere (0 : Plane) 1) : frontier (MeshRegion mesh q) :=
    ⟨planeCoordinates (e.symm x.val), by
      have H : e.symm x.val ∈ frontier ref := by
        have hx := Eq.mpr (congrArg (fun s : Set Plane => x.val ∈ s) he) x.property
        obtain ⟨y, hy, hyx⟩ := hx
        rw [← hyx, e.symm_apply_apply]
        exact hy
      rwa [← planeCoordinates.preimage_frontier] at H⟩
  have hfrom : Continuous fromSphere :=
    (planeCoordinates.continuous.comp (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _
  have hfrominj : Function.Injective fromSphere := by
    intro u v h
    exact Subtype.ext (e.symm.injective (planeCoordinates.injective (congrArg Subtype.val h)))
  have hfromsurj : Function.Surjective fromSphere := by
    intro y
    have h : planeCoordinates.symm y.val ∈ frontier ref := by
      rw [← planeCoordinates.preimage_frontier]
      exact planeCoordinates.apply_symm_apply y.val ▸ y.property
    let x : Metric.sphere (0 : Plane) 1 :=
      ⟨e (planeCoordinates.symm y.val), he ▸ mem_image_of_mem e h⟩
    exact ⟨x, Subtype.ext (by simp [fromSphere, x])⟩
  let E := (exposedWeightsHomeomorph href.2.1 hfaces).symm.trans (exposedWeightsHomeomorph hp hfaces)
  let boundary (x : Metric.sphere (0 : Plane) 1) : Plane :=
    planeCoordinates.symm (E (fromSphere x)).val
  have hboundary : range boundary = frontier (planeCoordinates ⁻¹' MeshRegion mesh p) := by
    rw [← planeCoordinates.preimage_frontier]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      simpa only [mem_preimage, boundary, Homeomorph.apply_symm_apply] using (E (fromSphere y)).property
    · intro hx
      obtain ⟨y, hy⟩ := E.surjective ⟨planeCoordinates x, hx⟩
      obtain ⟨z, rfl⟩ := hfromsurj y
      exact ⟨z, by simp [boundary, hy]⟩
  let F := {ij : Fin mesh.vertexCount × Fin mesh.vertexCount // IsExposedEdge mesh ij.1 ij.2}
  let idx := (Fintype.equivFin F).symm
  let a (j : Fin (Fintype.card F)) := planeCoordinates.symm (p (idx j).val.1)
  let b (j : Fin (Fintype.card F)) := planeCoordinates.symm (p (idx j).val.2)
  apply mesh_polygon_of_boundary hp hfaces
  refine ⟨boundary, Fintype.card F, a, b, ?_, ?_, hboundary, ?_⟩
  · exact planeCoordinates.symm.continuous.comp
      (continuous_subtype_val.comp (E.continuous.comp hfrom))
  · intro x y heq
    exact hfrominj (E.injective (Subtype.ext (planeCoordinates.symm.injective heq)))
  · rw [← planeCoordinates.preimage_frontier, frontier_meshRegion hp hfaces]
    simp only [faceHull_pair, preimage_iUnion]
    have hseg (i j : Fin mesh.vertexCount) :
        planeCoordinates ⁻¹' segment ℝ (p i) (p j) =
          segment ℝ (planeCoordinates.symm (p i)) (planeCoordinates.symm (p j)) := by
      rw [← congrFun (Homeomorph.image_symm planeCoordinates)]
      exact image_segment ℝ c.symm.toLinearMap.toAffineMap (p i) (p j)
    simp_rw [hseg]
    exact (idx.surjective.iUnion_comp fun ij => segment ℝ
      (planeCoordinates.symm (p ij.val.1)) (planeCoordinates.symm (p ij.val.2))).symm

theorem realizable_of_criterion {n : ℕ} {edges : Finset (Finset (Fin n))}
    (h : PassesFinitePatchCriterion edges) : IsRealizable edges := by
  apply realizable_of_criterion_of_geometry h _ goodCode_area
  intro code p hg hp v
  exact mesh_polygon (hg.2.2.2.1 v) ((hg.2.2.2.2.2 p hp).1 v)

theorem equivalence_of_polygon_triangulation
    (triangulate : ∀ P : Set Plane, IsPolygon P →
      ∃ (mesh : Mesh) (p : Fin mesh.vertexCount → Coordinates),
        IsReferenceTriangulation mesh ∧ MeshEmbedding mesh p ∧
          P = planeCoordinates ⁻¹' MeshRegion mesh p) :
    type_of% @OMA.S_mo_100554.main := by
  intro n edges
  exact ⟨fun h => criterion_of_realizable_of_triangulations h triangulate,
    realizable_of_criterion⟩

end Mo100554
private lemma preimage_planeCoordinates_eq_image_toLp (S : Set Coordinates) :
    Mo100554.planeCoordinates ⁻¹' S = WithLp.toLp 2 '' S := by
  ext x
  constructor
  · intro hx
    exact ⟨Mo100554.planeCoordinates x, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

theorem OMA.solution : OMA.R_mo_100554_R1.H1 := by
  intro n code p hg hp
  have hEq : ∀ i, WithLp.toLp 2 '' MeshRegion (code.mesh i) (p i) =
      Mo100554.planeCoordinates ⁻¹' MeshRegion (code.mesh i) (p i) :=
    fun i => (preimage_planeCoordinates_eq_image_toLp _).symm
  refine ⟨fun i => ?_, fun i j hij hc => ?_⟩
  · dsimp only; rw [hEq i]
    exact Mo100554.mesh_polygon (hg.2.2.2.1 i) ((hg.2.2.2.2.2 p hp).1 i)
  · dsimp only at hc; rw [hEq i, hEq j] at hc
    exact (hg.2.2.2.2.2 p hp).2.2.2 i j hij (Mo100554.affineCongruent_of_polygonCongruent hc)
