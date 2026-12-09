import UnpairedCornerOrder
import DoubleMoronConstruction

open Fig8 TriLower.LatticeTable
namespace TriLower.TwoUnmatched

/-- The smallest integral perfect dissection with exactly two unpaired tiles and
an unpaired tile missing all three outer corners has 38 tiles. -/
theorem least_noncorner_unpaired_order : IsLeast
    {n : ℕ | ∃ D : ℕ, ∃ T : Fin n → Tile, CertifiedTable D T ∧
      2*(FullMatch.touchingPairs T).card+2=n ∧
      ∃ i, Unpaired T i ∧ ¬TouchesOuterCorner D (T i)} 38 := by
  constructor
  · obtain ⟨D,T,i,C,two,x,y,noOpposite,pos⟩ := DoubleMoron.unpaired_witness
    refine ⟨D,T,C,two,i,?_,?_⟩
    · intro e he
      obtain ⟨up,eq⟩ := FullMatch.mem_pairs.mp (FullMatch.mem_touchingPairs.mp he).1
      constructor
      · intro same
        rw [←same] at eq
        exact noOpposite e.2 (by omega)
      · intro same
        rw [←same] at eq
        omega
    · unfold TouchesOuterCorner
      omega
  · rintro n ⟨D,T,C,two,i,alone,misses⟩
    exact thirty_eight_le_of_noncorner C two alone misses

end TriLower.TwoUnmatched
#print axioms TriLower.TwoUnmatched.least_noncorner_unpaired_order
