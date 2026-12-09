import NonseparatedTables
import LatticeDissectionEdges

/-! Two explicit examples under the definition of separated dissection in section 1 of
Drápal and Hämäläinen, "An enumeration of equilateral triangle dissections"
(https://arxiv.org/abs/0910.5199). One line carries two disjoint edge segments;
in a second construction six distinct tiles have a common extreme point. -/

open Fig8 Set OMA.S_oeis_a290653 TriLower.DissectionEdges TriLower.LatticeTable

namespace NS

/-- The two components of the tile edges lying along the U=60 line. -/
theorem split_line_exact :
    verticalSides table31 60 = Icc (42:ℝ) 54 ∪ Icc 74 81 := by
  have cases : ∀ i : Fin 31, (table31 i).a=60 →
      ((table31 i).b=42 ∧ (table31 i).d=12) ∨ ((table31 i).b=54 ∧ (table31 i).d= -12) ∨
      ((table31 i).b=81 ∧ (table31 i).d= -7) ∨ ((table31 i).b=74 ∧ (table31 i).d=7) := by decide +kernel
  ext y
  constructor
  · rintro ⟨i,hi,lo,up⟩
    rcases cases i hi with ⟨b,d⟩ | ⟨b,d⟩ | ⟨b,d⟩ | ⟨b,d⟩ <;>
      norm_num [b,d] at lo up <;> first | exact Or.inl ⟨lo,up⟩ | exact Or.inr ⟨lo,up⟩
  · rintro (h | h)
    · refine ⟨0,by decide,?_⟩
      change (42:ℝ) ≤ y ∧ y ≤ 54
      exact h
    · refine ⟨24,by decide,?_⟩
      change (74:ℝ) ≤ y ∧ y ≤ 81
      exact h

theorem disconnected_line : ¬ IsPreconnected (verticalSides table31 60) := by
  rw [split_line_exact]
  intro connected
  have left : (54:ℝ) ∈ Icc (42:ℝ) 54 ∪ Icc 74 81 := Or.inl ⟨by norm_num,le_rfl⟩
  have right : (74:ℝ) ∈ Icc (42:ℝ) 54 ∪ Icc 74 81 := Or.inr ⟨le_rfl,by norm_num⟩
  have inside := connected.ordConnected.out' left right (show (64:ℝ) ∈ Icc (54:ℝ) 74 by constructor <;> norm_num)
  norm_num at inside

theorem exists_perfect_disconnected_line :
    ∃ T : Fin 31 → Tile, CertifiedTable 234 T ∧ ¬ IsPreconnected (verticalSides T 60) :=
  ⟨table31, certificate31, disconnected_line⟩

def cornerIndices : Fin 6 → Fin 36 := ![2,3,11,19,25,27]

/-- The six indices specify six distinct tiles meeting at the displayed point. -/
theorem six_common_corners : Function.Injective cornerIndices ∧
    ∀ j, Pt 155 372 ∈ (tileRegion (table36 (cornerIndices j))).extremePoints ℝ := by
  have vertices : ∀ j, atVertex (table36 (cornerIndices j)) 155 372 := by decide +kernel
  exact ⟨by decide +kernel,fun j => vertex_extreme _ (certificate36.nonzero _) 155 372 (vertices j)⟩

/-- A perfect Euclidean equilateral dissection has a sixfold vertex. The common point,
the vertex condition and the perfect-dissection conditions refer to the same 36 tiles. -/
theorem exists_perfect_sixfold_vertex :
    ∃ (S : Set Plane) (side : Fin 36 → ℕ) (T : Fin 36 → Set Plane),
      IsEquilateralTriangle 1209 S ∧ (∀ i, IsEquilateralTriangle (side i : ℝ) (T i)) ∧
      (⋃ i, T i) = S ∧ (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
      (∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i) ∧
      ∃ (p : Plane) (J : Fin 6 ↪ Fin 36), ∀ j, p ∈ (T (J j)).extremePoints ℝ := by
  obtain ⟨outer,tiles,cover,apart,perfect⟩ := TriLower.LatticeTable.CertifiedTable.physical certificate36 (by decide)
  exact ⟨_,_,_,outer,tiles,cover,apart,perfect,Pt 155 372,⟨cornerIndices,six_common_corners.1⟩,
    six_common_corners.2⟩

end NS
#print axioms NS.exists_perfect_disconnected_line
#print axioms NS.exists_perfect_sixfold_vertex
