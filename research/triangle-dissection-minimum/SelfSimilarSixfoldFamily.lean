import RepeatedSeam
import ShortSixfoldBoards

open Fig8 TriLower.DissectionEdges
namespace TriLower.Shell17

private def singleSite : Fin 1 ↪ ℤ × ℤ := ⟨fun _ => (84,108),fun _ _ _ => Subsingleton.elim _ _⟩
private def sixAt : Fin 6 ↪ Fin 30 := ⟨![5,6,10,14,24,25],by decide⟩
private def atRim : Fin 3 ↪ Fin 30 := ⟨![1,2,4],by decide⟩

/-- The 30-tile seed already has its first mark and the required boundary subdivision. -/
def seed30 : Primed 30 1 where
  scale := 432
  pos := by decide
  tiles := ShortCross.table30
  valid := ShortCross.certificate30
  small := by decide +kernel
  points := singleSite
  nonnegative := by decide +kernel
  six j := ⟨sixAt,(by decide +kernel : ∀ j i,atVertex (ShortCross.table30 (sixAt i)) (singleSite j).1 (singleSite j).2) j⟩
  narrow := by decide +kernel
  height := 144
  third := by decide
  rim := atRim
  rim_hit := by decide +kernel

/-- Traversing the same shell k times preserves the boundary pattern at each stage. -/
def Primed.iterate {n s : ℕ} (B : Primed n s) (k : ℕ) : Primed (n+17*k) (s+k) := by
  induction k with
  | zero => simpa using B
  | succ k ih => exact (show 17+(n+17*k)=n+17*(k+1) by omega) ▸ step ih

/-- In particular 47 tiles suffice for two marks, 64 for three, and 81 for four. -/
theorem seventeen_tile_progression (k : ℕ) : HasManySixfoldVertices (30+17*k) (1+k) :=
  (seed30.iterate k).toMarkedTable.geometric

end TriLower.Shell17
#print axioms TriLower.Shell17.seventeen_tile_progression
