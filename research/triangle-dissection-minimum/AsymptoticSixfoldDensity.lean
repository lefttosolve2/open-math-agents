import LeastSixfoldOrder
import MarkedTableGluing

open Filter Topology
namespace TriLower

/-- Gluing two optimal dissections at a smallest tile retains every marked
sixfold point of both and saves the replaced tile. -/
theorem maxSixfold_superadditive (m n : ℕ) (hm : 14 ≤ m) (hn : 15 ≤ n) :
    maxSixfold (m+1)+maxSixfold n ≤ maxSixfold (m+n) := by
  obtain ⟨A⟩ := (maxSixfold_attained (show 15 ≤ m+1 by omega)).table (by omega)
  obtain ⟨B⟩ := (maxSixfold_attained hn).table (by omega)
  obtain ⟨T⟩ := marked_table_glue (by omega : 2 ≤ n) A B
  exact le_maxSixfold (by omega) T.geometric

/-- The maximum proportion of sixfold vertices converges over all tile counts. -/
theorem max_sixfold_density_limit :
    Tendsto (fun n : ℕ => (maxSixfold n:ℝ)/n) atTop (𝓝 sixfoldDensity) :=
  sixfold_density_limit_of_gluing maxSixfold_superadditive

/-- The least number of tiles per required sixfold vertex tends to the
reciprocal of the same positive constant. -/
theorem least_order_per_vertex_limit :
    Tendsto (fun k : ℕ => (minSixfoldOrder k:ℝ)/k) atTop (𝓝 sixfoldDensity⁻¹) :=
  min_order_limit_of_density max_sixfold_density_limit

end TriLower
#print axioms TriLower.maxSixfold_superadditive
#print axioms TriLower.max_sixfold_density_limit
#print axioms TriLower.least_order_per_vertex_limit
