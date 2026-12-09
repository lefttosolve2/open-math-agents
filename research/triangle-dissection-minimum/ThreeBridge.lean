import ThreeCore

open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

def triangleBasis {A B C : Plane} (h : AffineIndependent ℝ ![A,B,C]) : AffineBasis (Fin 3) ℝ Plane :=
  ⟨![A,B,C], h, h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Plane])⟩

@[simp] theorem triangleBasis_apply {A B C : Plane} (h : AffineIndependent ℝ ![A,B,C]) (i : Fin 3) :
    triangleBasis h i = ![A,B,C] i := rfl

@[simp] theorem triangleBasis_range {A B C : Plane} (h : AffineIndependent ℝ ![A,B,C]) :
    range (triangleBasis h) = {A,B,C} := by
  change range ![A,B,C] = _
  simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]

theorem corner_image (A B C : Plane) (t : ℝ) :
    homothety A t '' convexHull ℝ {A,B,C} = convexHull ℝ {A,A+t • (B-A),A+t • (C-A)} := by
  rw [AffineMap.image_convexHull]
  simp only [Set.image_insert_eq, Set.image_singleton, AffineMap.homothety_apply_same]
  congr 1
  change {A, t • (B-A) + A, t • (C-A) + A} = _
  simp only [add_comm A]

end TriLower
