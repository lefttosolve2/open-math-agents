import FiveContact

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- All three corners are obtained by increasing one of three lower barycentric bounds. -/
structure UpTriangle (b : AffineBasis (Fin 3) ℝ Plane) (T : Set Plane) where
  v : Fin 3 → Plane
  a : Fin 3 → ℝ
  g : ℝ
  pos : 0 < g
  hull : T = convexHull ℝ (range v)
  coords : ∀ i j, b.coord i (v j) = a i + if i=j then g else 0

namespace UpTriangle
variable {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane} (U : UpTriangle b T)

theorem sum_lower : ∑ i, U.a i = 1-U.g := by
  have s := b.sum_coord_apply_eq_one (U.v 0)
  simp [U.coords,Finset.sum_add_distrib] at s
  linarith

theorem mem_iff (p : Plane) : p ∈ T ↔ ∀ i, U.a i ≤ b.coord i p := by
  conv_lhs => rw [U.hull]
  constructor
  · intro hp i
    apply convexHull_min _ (Convex.affine_preimage (b.coord i) (convex_Ici (U.a i))) hp
    rintro _ ⟨j,rfl⟩
    change U.a i ≤ b.coord i (U.v j)
    rw [U.coords]
    split_ifs <;> linarith [U.pos]
  · intro hp
    let w (i : Fin 3) := (b.coord i p-U.a i)/U.g
    have hw : ∑ i, w i = 1 := by
      simp only [w,←Finset.sum_div, Finset.sum_sub_distrib, b.sum_coord_apply_eq_one, U.sum_lower]
      field_simp [U.pos.ne']
      ring
    have h := affineCombination_mem_convexHull (v:=U.v) (fun i _ => div_nonneg (sub_nonneg.mpr (hp i)) U.pos.le) hw
    let q := Finset.univ.affineCombination ℝ U.v w
    have he : q = p := by
      apply b.ext_elem
      intro i
      change b.coord i (Finset.univ.affineCombination ℝ U.v w) = _
      rw [Finset.univ.map_affineCombination U.v w hw, Finset.univ.affineCombination_eq_linear_combination _ _ hw]
      simp only [Function.comp_apply, U.coords,smul_eq_mul,mul_add,Finset.sum_add_distrib,
        ←Finset.sum_mul,hw,one_mul,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      dsimp [w]
      field_simp [U.pos.ne']
      ring
    exact he ▸ h

theorem interior_of_lt {p : Plane} (hp : ∀ i, U.a i < b.coord i p) : p ∈ interior T := by
  let D := ⋂ i : Fin 3, (b.coord i) ⁻¹' Ioi (U.a i)
  have hopen : IsOpen D := isOpen_iInter_of_finite fun i =>
    isOpen_Ioi.preimage (b.coord i).continuous_of_finiteDimensional
  exact interior_maximal (fun x hx => (U.mem_iff x).2 fun i => (mem_iInter.mp hx i).le)
    hopen (mem_iInter.mpr hp)

include U in
theorem inter_subsingleton {S : Set Plane} (V : UpTriangle b S)
    (hd : Disjoint (interior T) (interior S)) : (T ∩ S).Subsingleton := by
  let m i := max (U.a i) (V.a i)
  have hle (x : Plane) (hx : x ∈ T ∩ S) (i : Fin 3) : m i ≤ b.coord i x :=
    max_le ((U.mem_iff x).1 hx.1 i) ((V.mem_iff x).1 hx.2 i)
  intro x hx y hy
  by_contra ne
  have hlt : ∑ i, m i < 1 := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hle x hx i)
    rw [b.sum_coord_apply_eq_one] at h
    apply lt_of_le_of_ne h
    intro he
    apply ne
    apply b.ext_elem
    have mcoord (p) (hp : p ∈ T ∩ S) (i) : m i = b.coord i p := by
      have sm : ∑ i, m i = ∑ i, b.coord i p := he.trans (b.sum_coord_apply_eq_one p).symm
      exact (Finset.sum_eq_sum_iff_of_le (fun n _ => hle p hp n)).mp sm _ (Finset.mem_univ i)
    exact fun i => (mcoord x hx i).symm.trans (mcoord y hy i)
  let w i := m i + (1 - ∑ j, m j)/3
  have hw : ∑ i, w i = 1 := by simp [w,Finset.sum_add_distrib]; ring
  let p := Finset.univ.affineCombination ℝ b w
  have lower (i) : m i < b.coord i p := by
    rw [show b.coord i p = w i from b.coord_apply_combination_of_mem (Finset.mem_univ _) hw]
    dsimp [w]; linarith only [hlt]
  exact Set.disjoint_left.mp hd (U.interior_of_lt (fun i => lt_of_le_of_lt (le_max_left _ _) (lower i)))
    (V.interior_of_lt fun i => lt_of_le_of_lt (le_max_right _ _) (lower i))

noncomputable def corner (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3) (s : ℝ) (hs : 0 < s) :
    UpTriangle b (homothety (b i) s '' convexHull ℝ (range b)) where
  v j := homothety (b i) s (b j)
  a k := (1-s) * (if k=i then 1 else 0)
  g := s
  pos := hs
  hull := by rw [AffineMap.image_convexHull,←Set.range_comp]; rfl
  coords k j := by
    simp only [homothety_eq_lineMap,apply_lineMap,lineMap_apply_ring,b.coord_apply]
    split_ifs <;> ring

end UpTriangle
end TriLower
