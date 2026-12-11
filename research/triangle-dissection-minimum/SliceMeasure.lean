import Slice
import LevelFace

open Set MeasureTheory OMA.S_oeis_a290653
namespace TriLower

theorem slice_image (b : AffineBasis (Fin 3) ℝ Plane) (i j : Fin 3) (h : ℝ) (T : Set Plane) :
    slice b i j h T = b.coord j '' (T ∩ (b.coord i) ⁻¹' {h}) := by
  ext y
  constructor
  · rintro ⟨p,hp,hi,hj⟩
    exact ⟨p,⟨hp,hi⟩,hj⟩
  · rintro ⟨p,⟨hp,hi⟩,hj⟩
    exact ⟨p,hp,hi,hj⟩

theorem isCompact_slice {s : ℝ} {T : Set Plane} (shape : IsEquilateralTriangle s T)
    (b : AffineBasis (Fin 3) ℝ Plane) (i j : Fin 3) (h : ℝ) : IsCompact (slice b i j h T) := by
  obtain ⟨_,A,B,C,_,_,_,rfl⟩ := shape
  rw [slice_image]
  exact ((((finite_singleton C).insert B |>.insert A).isCompact_convexHull ℝ).inter_right
    (isClosed_singleton.preimage (continuous_barycentric_coord b i))).image (continuous_barycentric_coord b j)

private theorem coords_unique (b : AffineBasis (Fin 3) ℝ Plane) {i j : Fin 3} (ij : i ≠ j)
    {p q : Plane} (hi : b.coord i p=b.coord i q) (hj : b.coord j p=b.coord j q) : p=q := by
  apply b.ext_elem
  intro k
  have s := b.sum_coord_apply_eq_one p
  have t := b.sum_coord_apply_eq_one q
  rw [Fin.sum_univ_three] at s t
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> linarith

theorem regular_slice_total {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) {i j : Fin 3} (ij : i≠j)
    {T : Fin n → Set Plane} {s : Fin n → ℝ} (shape : ∀ v, IsEquilateralTriangle (s v) (T v))
    (cov : (⋃ v,T v) = convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v))) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ h, h ∉ E →
      ∑ v, volume.real (slice b i j h (T v)) = volume.real (slice b i j h (convexHull ℝ (range b))) := by
  classical
  have hs (u : Fin n) : ∃ f : AffineBasis (Fin 3) ℝ Plane, T u = convexHull ℝ (range f) := by
    obtain ⟨h,A,B,C,ab,bc,ca,ht⟩ := shape u
    exact ⟨triangleBasis (equilateral_independent h ab bc ca), by rwa [triangleBasis_range]⟩
  choose f hf using hs
  let E := ⋃ u, range (fun k => b.coord i (f u k))
  refine ⟨E,finite_iUnion (fun _ => finite_range _),?_⟩
  intro h hn
  have faces (u : Fin n) : ((T u \ interior (T u)) ∩ {p | b.coord i p=h}).Finite := by
    rw [hf]
    apply triangle_level_finite
    rintro l k hl ⟨he,_⟩
    exact hn (mem_iUnion.mpr ⟨u,l,he⟩)
  have regular (v : Fin n) : T v ⊆ closure (interior (T v)) := by
    have cv : Convex ℝ (T v) := hf v ▸ convex_convexHull ℝ _
    rw [cv.closure_interior_eq_closure_of_nonempty_interior (equilateral_interior_nonempty (shape v))]
    exact subset_closure
  let S (v : Fin n) := slice b i j h (T v)
  have finite (u v : Fin n) (ne : u≠v) : (S u ∩ S v).Finite := by
    apply ((faces u).image (b.coord j)).subset
    rintro x ⟨⟨p,hp,cpi,cpj⟩,⟨q,hq,cqi,cqj⟩⟩
    have pq := coords_unique b ij (cpi.trans cqi.symm) (cpj.trans cqj.symm)
    subst q
    have hd := ((dis u v ne).closure_right isOpen_interior).mono_right (regular v)
    exact ⟨p,⟨⟨hp,fun inz => disjoint_left.mp hd inz hq⟩,cpi⟩,cpj⟩
  have eq : (⋃ u, S u) = slice b i j h (convexHull ℝ (range b)) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨u,p,hp,ci,cj⟩ := mem_iUnion.mp hx
      exact ⟨p,cov ▸ mem_iUnion.mpr ⟨u,hp⟩,ci,cj⟩
    · rintro ⟨p,hp,ci,cj⟩
      obtain ⟨u,hu⟩ := mem_iUnion.mp (cov ▸ hp)
      exact mem_iUnion.mpr ⟨u,p,hu,ci,cj⟩
  have add := measureReal_biUnion_finset₀ (μ := (volume : Measure ℝ)) (s := Finset.univ) (f := S)
    (fun u _ v _ ne => (finite u v ne).measure_zero _) (fun u _ => (isCompact_slice (shape u) b i j h).measurableSet.nullMeasurableSet)
    (fun u _ => (isCompact_slice (shape u) b i j h).measure_lt_top.ne)
  simpa only [Finset.mem_univ,iUnion_true,eq,S] using add.symm

end TriLower
