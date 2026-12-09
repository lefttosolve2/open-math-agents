import RepeatedDoubleSeam
import NarrowBaseTables
import SelfSimilarSixfoldFamily

namespace TriLower

/-- Each copy preserves the boundary subdivision and adds two distinct vertices. -/
def Shell17.Primed.iteratePairs {n k : ℕ} (B : Shell17.Primed n k) (j : ℕ) :
    Shell17.Primed (n+32*j) (k+2*j) := by
  induction j with
  | zero => simpa using B
  | succ j ih =>
    have size : 32+(n+32*j) = n+32*(j+1) := by omega
    have marks : (k+2*j)+2 = k+2*(j+1) := by omega
    exact size ▸ marks ▸ Shell32.step32 ih

/-- The paired shell creates a mark on its first application and two thereafter.
For even targets the smaller shell supplies the initial boundary subdivision. -/
theorem paired_sixfold_lower {n k : ℕ} (hn : 15 ≤ n) (room : 16*k+32 ≤ n+k%2) :
    HasManySixfoldVertices n k := by
  by_cases h0 : k=0
  · subst k
    obtain ⟨B⟩ := empty_marked_table hn
    exact B.geometric
  let j := k/2
  by_cases odd : k%2=1
  · let m := n-32*j-32
    have base : 15 ≤ m := by dsimp [m,j]; omega
    obtain ⟨B,small⟩ := narrow_base_table base
    let P := (Shell32.prime32 B small).iteratePairs j
    have en : 32+m+32*j=n := by dsimp [m,j]; omega
    have ek : 1+2*j=k := by dsimp [j]; omega
    simpa only [en,ek] using P.toMarkedTable.geometric
  · let m := n-32*j-17
    have base : 15 ≤ m := by dsimp [m,j]; omega
    obtain ⟨B,small⟩ := narrow_base_table base
    let P := (Shell17.prime B small).iteratePairs j
    have en : 17+m+32*j=n := by dsimp [m,j]; omega
    have ek : 0+2*j=k := by dsimp [j]; omega
    simpa only [en,ek] using P.toMarkedTable.geometric

theorem paired_sixfold_density {n : ℕ} (hn : 15 ≤ n) :
    HasManySixfoldVertices n ((n-32)/16) := by
  by_cases h : 32 ≤ n
  · exact paired_sixfold_lower hn (by omega)
  · have eq : (n-32)/16=0 := by omega
    obtain ⟨B⟩ := empty_marked_table hn
    exact eq ▸ B.geometric

/-- Orders 30, 62, 94, ... have at least 1, 3, 5, ... sixfold points. -/
theorem paired_odd_progression (j : ℕ) : HasManySixfoldVertices (30+32*j) (1+2*j) :=
  (Shell17.seed30.iteratePairs j).toMarkedTable.geometric

end TriLower
#print axioms TriLower.paired_sixfold_lower
#print axioms TriLower.paired_sixfold_density
#print axioms TriLower.paired_odd_progression
