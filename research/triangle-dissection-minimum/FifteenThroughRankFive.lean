import SixRankGraphBridge
import TriangleLowerComplete
open OMA.S_oeis_a290653
namespace TriLower

/-- At orders below fifteen, graph certificates with at most five interior levels
suffice. A six-level axis forces two globally unmatched widths and contradicts
either a lower-level catalog row or the shared barycentric coordinates. -/
theorem fifteen_le_of_checked_five
    (checked : ∀ n, n=12 ∨ n=13 ∨ n=14 → ∀ r, 2≤r → 2*r+2≤n → r≤5 → ∀ inside,
      AdmittedRows n r inside →
      ∃ q,axisCertOK n r (inferredSource r inside :: (inside++[[]])) q=true)
    {n : ℕ} (two : 2≤n) (d : HasPerfectDissection n) : 15≤n := by
  have twelve := twelve_le_of_dissection two d
  by_contra! small
  have cases : n=12 ∨ n=13 ∨ n=14 := by omega
  obtain ⟨P⟩ := compatible_rows_of_perfect two d
  exact no_compatible_rows_of_checked_five checked cases P

end TriLower
