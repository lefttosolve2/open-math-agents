import NarrowBaseTables
import SelfSimilarSixfoldFamily

namespace TriLower

/-- At every order n≥17k+32 one perfect integral dissection has k different
sixfold vertices. The first shell fixes its boundary subdivision; each further
shell contributes a new sixfold point at the common seam. -/
theorem seventeen_tile_lower {n k : ℕ} (room : 17*k+32 ≤ n) : HasManySixfoldVertices n k := by
  let m := n-17*k-17
  have base : 15 ≤ m := by dsimp [m]; omega
  obtain ⟨B,small⟩ := narrow_base_table base
  let P := (Shell17.prime B small).iterate k
  have eq : 17+m+17*k=n := by dsimp [m]; omega
  simpa only [eq, Nat.zero_add] using P.toMarkedTable.geometric

theorem seventeen_tile_density {n : ℕ} (hn : 15≤n) : HasManySixfoldVertices n ((n-32)/17) := by
  by_cases large : 32 ≤ n
  · exact seventeen_tile_lower (by omega)
  · have eq : (n-32)/17=0 := by omega
    obtain ⟨B⟩ := empty_marked_table hn
    exact eq ▸ B.geometric

end TriLower
#print axioms TriLower.seventeen_tile_lower
#print axioms TriLower.seventeen_tile_density
