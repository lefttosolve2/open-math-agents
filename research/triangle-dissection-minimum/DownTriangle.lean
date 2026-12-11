import Aligned
import SixUpBasic
open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

/-- An inverted triangle with one upper bound on each of the three barycentric coordinates. -/
structure DownTriangle (b : AffineBasis (Fin 3) ℝ Plane) (T : Set Plane) where
  v : Fin 3 → Plane
  a : Fin 3 → ℝ
  g : ℝ
  pos : 0 < g
  hull : T = convexHull ℝ (range v)
  coords : ∀ i j, b.coord i (v j) = a i + if i=j then -g else 0

theorem orientations_of_aligned (b : AffineBasis (Fin 3) ℝ Plane) {T : Set Plane}
    (h : IsAligned (convexHull ℝ (range b)) T) :
    Nonempty (UpTriangle b T) ∨ Nonempty (DownTriangle b T) := by
  obtain ⟨r,w,hr,he⟩ := h
  let F := scaleAt r w
  let a (i : Fin 3) := b.coord i w - r*b.coord i 0
  let v (i : Fin 3) := F (b i)
  have hull : T = convexHull ℝ (range v) := by
    calc
      T = F '' convexHull ℝ (range b) := he
      _ = _ := by rw [image_convexHull,←Set.range_comp]; rfl
  have c (i j : Fin 3) : b.coord i (v j) = a i + if i=j then r else 0 := by
    have hv := (b.coord i).map_vadd w (r • (b j -ᵥ (0:Plane)))
    rw [LinearMap.map_smul, (b.coord i).linearMap_vsub] at hv
    change b.coord i (r • (b j-0)+w) = r*(b.coord i (b j)-b.coord i 0)+b.coord i w at hv
    change b.coord i (r • b j+w) = _
    rw [sub_zero,b.coord_apply] at hv
    rw [hv]
    dsimp [a]
    split_ifs <;> ring
  rcases lt_or_gt_of_ne hr with neg|pos
  · right
    exact ⟨⟨v,a,-r,neg_pos.mpr neg,hull,fun i j => by simpa using c i j⟩⟩
  · left
    exact ⟨⟨v,a,r,pos,hull,c⟩⟩

theorem orientations_of_tiling {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    {T : Fin n → Set Plane} {s : Fin n → ℝ} (shape : ∀ i, IsEquilateralTriangle (s i) (T i))
    (cov : (⋃ j, T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    {e : Fin n} {h : ℝ} {p : Plane} (hh : h ≠ 0)
    (corner : T e = homothety p h '' convexHull ℝ (range b)) (j : Fin n) :
    Nonempty (UpTriangle b (T j)) ∨ Nonempty (DownTriangle b (T j)) := by
  have hal : IsAligned (convexHull ℝ (range b)) (T e) := by
    refine ⟨h,p-h • p,hh,corner.trans ?_⟩
    apply Set.image_congr
    intro x _
    simp only [homothety_apply,vsub_eq_sub,vadd_eq_add,smul_sub]
    abel
  exact orientations_of_aligned b ((alignment_propagates shape (cov ▸ convex_convexHull _ _)
    dis ⟨e,hal⟩) j)

namespace DownTriangle
variable {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane} (D : DownTriangle b T)

theorem sum_upper : ∑ i, D.a i = 1+D.g := by
  have s := b.sum_coord_apply_eq_one (D.v 0)
  simp [D.coords,Finset.sum_add_distrib] at s
  linarith

theorem mem_iff (p : Plane) : p ∈ T ↔ ∀ i, b.coord i p ≤ D.a i := by
  conv_lhs => rw [D.hull]
  constructor
  · intro hp i
    apply convexHull_min _ (Convex.affine_preimage (b.coord i) (convex_Iic (D.a i))) hp
    rintro _ ⟨j,rfl⟩
    change b.coord i (D.v j) ≤ D.a i
    rw [D.coords]
    split_ifs <;> linarith [D.pos]
  · intro hp
    let w (i : Fin 3) := (D.a i-b.coord i p)/D.g
    have hw : ∑ i,w i=1 := by
      simp only [w,←Finset.sum_div, Finset.sum_sub_distrib,b.sum_coord_apply_eq_one,D.sum_upper]
      field_simp [D.pos.ne']
      ring
    have h := affineCombination_mem_convexHull (v:=D.v) (fun i _ => div_nonneg (sub_nonneg.mpr (hp i)) D.pos.le) hw
    let q := Finset.univ.affineCombination ℝ D.v w
    have he : q = p := by
      apply b.ext_elem
      intro i
      change b.coord i (Finset.univ.affineCombination ℝ D.v w) = _
      rw [Finset.univ.map_affineCombination D.v w hw, Finset.univ.affineCombination_eq_linear_combination _ _ hw]
      simp only [Function.comp_apply,D.coords,smul_eq_mul,mul_add,Finset.sum_add_distrib,
        ←Finset.sum_mul,hw,one_mul,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      dsimp [w]
      field_simp [D.pos.ne']
      ring
    exact he ▸ h

theorem interior_of_lt {p : Plane} (hp : ∀ i, b.coord i p < D.a i) : p ∈ interior T := by
  let O := ⋂ i : Fin 3, (b.coord i) ⁻¹' Iio (D.a i)
  have hopen : IsOpen O := isOpen_iInter_of_finite fun i =>
    isOpen_Iio.preimage (continuous_barycentric_coord b i)
  exact interior_maximal (fun x hx => (D.mem_iff x).2 fun i => (mem_iInter.mp hx i).le)
    hopen (mem_iInter.mpr hp)

end DownTriangle
end TriLower
