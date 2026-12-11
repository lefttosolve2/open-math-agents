import FiveContact
import Residual
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem gap_owner {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane)
    (h0 : ∀ i, 0 < t i) (small : ∀ i, t i < 1) (pair : ∀ i j, i≠j → t i+t j ≤ 1)
    (hc : clipped b t = ⋃ j : {j : Fin n // j ∉ range f}, T j.val)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (gap : t j+t k < 1) :
    ∃ z : {z : Fin n // z ∉ range f}, FaceContact b (T z.val) i := by
  let p := cutPoint b t j k
  let q := cutPoint b t k j
  have cp : b.coord i p = 0 := by simp [p,cut_coord,hij,hik]
  have cq : b.coord i q = 0 := by simp [q,cut_coord,hij,hik]
  have hpq : p ≠ q := by
    intro e
    have eq := congrArg (b.coord j) e
    simp [p,q,cut_coord,hjk] at eq
    linarith
  let E := openSegment ℝ p q
  have hinf : E.Infinite := by
    rw [show E = openSegment ℝ p q from rfl,openSegment_eq_image_lineMap]
    exact (Ioo_infinite (show (0:ℝ)<1 by norm_num)).image (lineMap_injective ℝ hpq).injOn
  have sub : E ⊆ clipped b t := (clipped_convex b t).openSegment_subset
    (extremePoints_subset (cut_extreme b t h0 small pair hjk))
    (extremePoints_subset (cut_extreme b t h0 small pair (Ne.symm hjk)))
  have zero {x : Plane} (hx : x ∈ E) : b.coord i x = 0 := by
    rw [show E=openSegment ℝ p q from rfl,openSegment_eq_image_lineMap] at hx
    obtain ⟨s,_,rfl⟩ := hx
    simp [apply_lineMap,lineMap_apply_ring,cp,cq]
  let F (z : {z : Fin n // z ∉ range f}) := E ∩ T z.val
  have cov : E ⊆ ⋃ z, F z := by
    intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hc ▸ sub hx)
    exact mem_iUnion.mpr ⟨z,hx,hz⟩
  by_contra! hn
  apply hinf
  apply (finite_iUnion (f := F) ?_).subset cov
  intro z
  apply Subsingleton.finite
  intro x hx y hy
  by_contra e
  exact hn z ⟨x,hx.2,y,hy.2,zero hx.1,zero hy.1,e⟩

theorem two_gap_owners {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane)
    (h0 : ∀ i, 0 < t i) (small : ∀ i, t i < 1) (pair : ∀ i j, i≠j → t i+t j ≤ 1)
    (hinj : Function.Injective t)
    (hc : clipped b t = ⋃ j : {j : Fin n // j ∉ range f}, T j.val)
    (sep : ∀ z : {z : Fin n // z ∉ range f}, ∀ i j : Fin 3, i ≠ j →
      FaceContact b (T z.val) i → ¬ FaceTouch b (T z.val) j) :
    ∃ e d : {j : Fin n // j ∉ range f}, e ≠ d ∧
      (∃ i, FaceContact b (T e.val) i) ∧ (∃ j, FaceContact b (T d.val) j) := by
  let own (i : Fin 3) := ∃ z : {z : Fin n // z ∉ range f}, FaceContact b (T z.val) i
  have g0 (g : t 1+t 2 < 1) : own 0 := gap_owner b t f T h0 small pair hc (by decide) (by decide) (by decide) g
  have g1 (g : t 2+t 0 < 1) : own 1 := gap_owner b t f T h0 small pair hc (by decide) (by decide) (by decide) g
  have g2 (g : t 0+t 1 < 1) : own 2 := gap_owner b t f T h0 small pair hc (by decide) (by decide) (by decide) g
  have ex : ∃ i j, i ≠ j ∧ own i ∧ own j := by
    have a := pair 0 1 (by decide)
    have b := pair 1 2 (by decide)
    have c := pair 2 0 (by decide)
    by_cases x : t 0+t 1 < 1
    · by_cases y : t 1+t 2 < 1
      · exact ⟨2,0,by decide,g2 x,g0 y⟩
      · refine ⟨2,1,by decide,g2 x,g1 ?_⟩
        by_contra! h
        exact hinj.ne (show (0:Fin 3) ≠ 1 by decide) (by linarith)
    · refine ⟨0,1,by decide,g0 ?_,g1 ?_⟩
      · by_contra! h; exact hinj.ne (show (0:Fin 3) ≠ 2 by decide) (by linarith)
      · by_contra! h; exact hinj.ne (show (1:Fin 3) ≠ 2 by decide) (by linarith)
  obtain ⟨i,j,hij,⟨e,he⟩,⟨d,hd⟩⟩ := ex
  refine ⟨e,d,?_,⟨i,he⟩,⟨j,hd⟩⟩
  rintro rfl
  obtain ⟨x,hx,_,_,hz,_,_⟩ := hd
  exact sep e i j hij he ⟨x,hx,hz⟩

end TriLower
