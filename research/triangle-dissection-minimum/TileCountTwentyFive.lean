import TenElevenTileExtensions
import FigureTenConstruction
import AndersonCatalogueConstructions

open OMA.S_oeis_a290653
namespace TriLower

/-- Ten consecutive examples start at 25, and the ten-tile extension repeats that interval. -/
theorem perfect_dissection_of_ge_25 {n : ℕ} (h : 25 ≤ n) : HasPerfectDissection n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases big : 35 ≤ n
    · have r := add_ten_tiles (m:=n-10) (by omega) (ih (n-10) (by omega) (by omega))
      rwa [Nat.add_sub_of_le (by omega : 10 ≤ n)] at r
    have small : n ≤ 34 := by omega
    interval_cases n
    · exact add_ten_tiles (by decide) Fig8.fifteen
    · exact add_ten_tiles (by decide) Fig9.sixteen_first
    · exact add_ten_tiles (by decide) Fig10.seventeen
    · exact add_ten_tiles (by decide) AndersonCatalogues.eighteen
    · exact add_ten_tiles (by decide) AndersonCatalogues.nineteen
    · exact add_ten_tiles (by decide) AndersonCatalogues.twenty
    · exact add_eleven_tiles (by decide) AndersonCatalogues.twenty
    · exact refine_integer_dissection (n:=14) (m:=18) (by decide) Fig8.fifteen AndersonCatalogues.eighteen
    · exact refine_integer_dissection (n:=15) (m:=18) (by decide) Fig9.sixteen_first AndersonCatalogues.eighteen
    · exact refine_integer_dissection (n:=16) (m:=18) (by decide) Fig10.seventeen AndersonCatalogues.eighteen

end TriLower
#print axioms TriLower.perfect_dissection_of_ge_25
