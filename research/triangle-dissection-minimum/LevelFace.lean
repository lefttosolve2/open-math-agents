import EarFace
import Adjacency

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

def LevelContact (f : Plane →ᵃ[ℝ] ℝ) (h : ℝ) (T : Set Plane) : Prop :=
  ∃ p ∈ T, ∃ q ∈ T, f p = h ∧ f q = h ∧ p ≠ q

private theorem segment_level_finite (f : Plane →ᵃ[ℝ] ℝ) (h : ℝ) (A B : Plane)
    (hne : ¬ (f A=h ∧ f B=h)) : (segment ℝ A B ∩ {x | f x=h}).Finite := by
  apply Subsingleton.finite
  rintro p ⟨hp,fhp⟩ q ⟨hq,fhq⟩
  rw [segment_eq_image_lineMap] at hp hq
  obtain ⟨a,_,rfl⟩ := hp
  obtain ⟨c,_,rfl⟩ := hq
  change f (lineMap A B a) = h at fhp
  change f (lineMap A B c) = h at fhq
  rw [apply_lineMap,lineMap_apply_ring] at fhp fhq
  by_contra! hzz
  have ne : a ≠ c := fun H => hzz (H ▸ rfl)
  have zero : (a-c)*(f B-f A) = 0 := by linarith only [fhp,fhq]
  have eq : f B = f A := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr ne))
  rw [eq] at fhp
  exact hne ⟨by linarith,by linarith⟩

/-- A triangle without a supporting side at the given height has only finitely many
boundary points at that height. -/
theorem triangle_level_finite (b : AffineBasis (Fin 3) ℝ Plane) (f : Plane →ᵃ[ℝ] ℝ) (h : ℝ)
    (none : ∀ i j, i ≠ j → ¬ (f (b i) = h ∧ f (b j) = h)) :
    (((convexHull ℝ (range b)) \ interior (convexHull ℝ (range b))) ∩ {x | f x=h}).Finite := by
  let G (i : Fin 3) := convexHull ℝ (range b) ∩ {x | b.coord i x=0}
  have finite (i : Fin 3) : (G i ∩ {x | f x=h}).Finite := by
    obtain ⟨j,k,hij,hik,hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by fin_cases i <;> decide
    dsimp [G]
    rw [triangle_coordinate_face b hij hik hjk]
    exact segment_level_finite f h _ _ (none j k hjk)
  apply (finite_iUnion finite).subset
  rintro p ⟨⟨hp,nh⟩,eq⟩
  rw [b.interior_convexHull] at nh
  have ex : ∃ i, ¬ 0 < b.coord i p := not_forall.mp nh
  obtain ⟨i,hi⟩ := ex
  have hp2 := hp
  rw [b.convexHull_eq_nonneg_coord] at hp2
  exact mem_iUnion.mpr ⟨i,⟨hp,by exact le_antisymm (le_of_not_gt hi) (hp2 i)⟩,eq⟩

theorem boundary_level_finite_of_no_side {s : ℝ} {T : Set Plane} (shape : IsEquilateralTriangle s T)
    (f : Plane →ᵃ[ℝ] ℝ) (h : ℝ)
    (hn : LevelContact f h T → ¬((∀ p ∈ T, f p ≤ h) ∨ (∀ p ∈ T, h ≤ f p))) :
    ((T \ interior T) ∩ {x | f x=h}).Finite := by
  obtain ⟨hs,A,B,C,hAB,hBC,hCA,hT⟩ := shape
  let b := triangleBasis (equilateral_independent hs hAB hBC hCA)
  have eqT : T = convexHull ℝ (range b) := hT.trans (congrArg (convexHull ℝ) (triangleBasis_range _)).symm
  rw [eqT]
  apply triangle_level_finite
  intro i j hij hh
  have mem (i : Fin 3) : b i ∈ T := eqT ▸ subset_convexHull ℝ _ (mem_range_self i)
  have neq : b i ≠ b j := by
    intro he
    have v := congrArg (b.coord i) he
    simp [b.coord_apply,hij] at v
  have bad := hn ⟨b i,mem i,b j,mem j,hh.1,hh.2,neq⟩
  obtain ⟨k,hki,hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by fin_cases i <;> fin_cases j <;> decide
  apply bad
  rcases le_total (f (b k)) h with hk|hk
  · left
    rw [eqT]
    apply convexHull_min _ ((convex_Iic h).affine_preimage f)
    rintro _ ⟨m,rfl⟩
    have all : m=i ∨ m=j ∨ m=k := by omega
    rcases all with rfl|rfl|rfl <;> first | exact hh.1.le | exact hh.2.le | exact hk
  · right
    rw [eqT]
    apply convexHull_min _ ((convex_Ici h).affine_preimage f)
    rintro _ ⟨m,rfl⟩
    have all : m=i ∨ m=j ∨ m=k := by omega
    rcases all with rfl|rfl|rfl <;> first | exact hh.1.ge | exact hh.2.ge | exact hk

end TriLower
