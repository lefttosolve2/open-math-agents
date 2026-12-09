import DissectionMinimum
import PhysicalProfile
import RationalProfile

/-! Every finite perfect equilateral dissection with real tile lengths can be scaled to
integer lengths. Consequently the least nontrivial number of tiles is still 15. -/

open Set AffineMap OMA.S_oeis_a290653
open scoped Pointwise

namespace TriLower

def HasRealPerfectDissection (n : ℕ) : Prop :=
  ∃ (L : ℝ) (S : Set Plane) (side : Fin n → ℝ) (T : Fin n → Set Plane),
    IsEquilateralTriangle L S ∧ (∀ i, IsEquilateralTriangle (side i) (T i)) ∧
    (⋃ i, T i) = S ∧
    (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
    (∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x + v) '' T i)

/-- A real-sided tiling realizes a partition profile giving each side as a ratio to the outer side. -/
theorem real_dissection_profile {n : ℕ} {L : ℝ} {S : Set Plane}
    {side : Fin n → ℝ} {T : Fin n → Set Plane}
    (outer : IsEquilateralTriangle L S) (shape : ∀ i, IsEquilateralTriangle (side i) (T i))
    (cover : (⋃ i,T i)=S) (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ v : Plane, T j≠(fun x=>x+v) '' T i) :
    ∃ P : PartitionProfile n, ∀ i, |P.p i| * L = side i := by
  classical
  obtain ⟨hL,A,B,C,hAB,hBC,hCA,rfl⟩ := outer
  let b := triangleBasis (equilateral_independent hL hAB hBC hCA)
  have hr : range b = {A,B,C} := triangleBasis_range _
  have cov : (⋃ i,T i) = convexHull ℝ (range b) := cover.trans (by rw [hr])
  have dist_eq (i j : Fin 3) (hij : i≠j) : dist (b i) (b j) = L := by
    fin_cases i <;> fin_cases j <;> simp_all [b,dist_comm] <;> exact (dist_comm _ _).trans hCA
  have corner_mem : A ∈ ⋃ i,T i := by
    rw [cover]
    exact subset_convexHull ℝ _ (by simp)
  obtain ⟨j,hj⟩ := mem_iUnion.mp corner_mem
  obtain ⟨t,ht,_,eq⟩ := corner_shape hL hAB hBC hCA (shape j) (cover ▸ subset_iUnion T j) hj
  rw [←hr] at eq
  have orient := orientations_of_tiling b shape cov dis ht.ne' eq
  let tile (i : Fin n) : OrientedTile b (T i) :=
    if h : Nonempty (UpTriangle b (T i)) then Sum.inl h.some else Sum.inr ((orient i).resolve_left h).some
  obtain ⟨P,_,hw⟩ := partition_profile_realizes b shape cov dis per tile
  refine ⟨P,fun i => ?_⟩
  rw [hw]
  exact (tile i).metric_width hL dist_eq (shape i)

/-- A single denominator depending only on the tile count clears every normalized side length. -/
theorem uniform_real_side_denominator (n : ℕ) :
    ∃ D : ℕ, 0<D ∧ ∀ {L : ℝ} {S : Set Plane} {side : Fin n → ℝ} {T : Fin n → Set Plane},
      IsEquilateralTriangle L S → (∀ i, IsEquilateralTriangle (side i) (T i)) →
      (⋃ i,T i)=S → (∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j))) →
      (∀ i j, i≠j → ∀ v : Plane, T j≠(fun x=>x+v) '' T i) →
      ∃ z : Fin n → ℕ, ∀ i, (z i : ℝ)=(D:ℝ)/L*side i := by
  obtain ⟨D,hd,grid⟩ := PartitionProfile.uniform_integer_grid n
  refine ⟨D,hd,?_⟩
  intro L S side T outer shape cover dis per
  obtain ⟨P,width⟩ := real_dissection_profile outer shape cover dis per
  choose k hk using grid P
  refine ⟨fun i => (k i).natAbs,fun i => ?_⟩
  have hL := outer.1
  calc
    (((k i).natAbs : ℕ) : ℝ) = |(k i : ℝ)| := by simp
    _ = |(D:ℝ)*P.p i| := by rw [hk i]
    _ = (D:ℝ)/L*side i := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg D), ←width i]
      field_simp

private theorem equilateral_rescale {s c : ℝ} {T : Set Plane} (hc : 0<c)
    (shape : IsEquilateralTriangle s T) : IsEquilateralTriangle (c*s) (c • T) := by
  obtain ⟨hs,p,q,r,hpq,hqr,hrp,rfl⟩ := shape
  refine ⟨mul_pos hc hs, c • p, c • q, c • r, ?_, ?_, ?_, ?_⟩
  · simp [dist_smul₀,Real.norm_eq_abs,abs_of_pos hc,hpq]
  · simp [dist_smul₀,Real.norm_eq_abs,abs_of_pos hc,hqr]
  · simp [dist_smul₀,Real.norm_eq_abs,abs_of_pos hc,hrp]
  · rw [←convexHull_smul]
    simp [Set.smul_set_insert]

/-- A positive change of scale preserves perfection, including the condition on translates. -/
theorem integer_dissection_of_rescale {n : ℕ} {L c : ℝ} {S : Set Plane}
    {side : Fin n → ℝ} {T : Fin n → Set Plane} (hc : 0<c)
    (outer : IsEquilateralTriangle L S) (shape : ∀ i, IsEquilateralTriangle (side i) (T i))
    (cover : (⋃ i,T i)=S) (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ v : Plane, T j≠(fun x=>x+v) '' T i)
    {z : Fin n → ℕ} (hz : ∀ i, (z i : ℝ)=c*side i) : HasPerfectDissection n := by
  let f : Plane → Plane := fun x => c • x
  have inj : Function.Injective f := smul_right_injective _ hc.ne'
  refine ⟨c*L,c • S,z,fun i => c • T i,equilateral_rescale hc outer,?_,?_,?_,?_⟩
  · intro i
    rw [hz i]
    exact equilateral_rescale hc (shape i)
  · rw [←Set.smul_set_iUnion,cover]
  · intro i j hij
    rw [interior_smul₀ hc.ne', interior_smul₀ hc.ne']
    exact Set.disjoint_image_of_injective inj (dis i j hij)
  · intro i j hij v h
    apply per i j hij (c⁻¹ • v)
    apply Set.image_injective.mpr inj
    change f '' T j = (fun x => x+v) '' (f '' T i) at h
    rw [h, Set.image_image,Set.image_image]
    apply Set.image_congr
    intro x _
    simp [f,smul_add,smul_smul,hc.ne']

theorem real_iff_integer_dissection (n : ℕ) : HasRealPerfectDissection n ↔ HasPerfectDissection n := by
  constructor
  · rintro ⟨L,S,side,T,outer,shape,cover,dis,per⟩
    obtain ⟨D,hD,all⟩ := uniform_real_side_denominator n
    obtain ⟨z,hz⟩ := all outer shape cover dis per
    exact integer_dissection_of_rescale (div_pos (by exact_mod_cast hD) outer.1)
      outer shape cover dis per hz
  · rintro ⟨L,S,side,T,outer,shape,cover,dis,per⟩
    exact ⟨L,S,fun i => (side i : ℝ),T,outer,shape,cover,dis,per⟩

theorem least_real_perfect_dissection :
    IsLeast {n : ℕ | 2≤n ∧ HasRealPerfectDissection n} 15 := by
  simpa only [real_iff_integer_dissection] using least_perfect_dissection

end TriLower
