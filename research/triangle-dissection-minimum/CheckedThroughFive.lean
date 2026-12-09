import VerifyRowTree
import Checked12R2
import Checked12R3
import Checked12R4
import Checked12R5
import Checked13R2
import Checked13R3
import Checked13R4
import Checked13R5
import Checked14R2
import Checked14R3
import Checked14R4
import Sharded14R5
namespace TriLower

theorem checked_row_certificate_five (n : ℕ) (hn : n=12 ∨ n=13 ∨ n=14) (r : ℕ)
    (lo : 2≤r) (hi : 2*r+2≤n) (low : r≤5) (inside : List (List ℕ)) (admitted : AdmittedRows n r inside) :
    ∃ q, axisCertOK n r (inferredSource r inside :: (inside++[[]])) q=true := by
  rcases hn with rfl|rfl|rfl
  · refine ⟨_, rowTest_sound (lookup:=rowHeights12) admitted ?_⟩
    rcases (show r=2 ∨ r=3 ∨ r=4 ∨ r=5 by omega) with rfl|rfl|rfl|rfl
    · exact check_12_2
    · exact check_12_3
    · exact check_12_4
    · exact check_12_5
  · refine ⟨_, rowTest_sound (lookup:=rowHeights13) admitted ?_⟩
    rcases (show r=2 ∨ r=3 ∨ r=4 ∨ r=5 by omega) with rfl|rfl|rfl|rfl
    · exact check_13_2
    · exact check_13_3
    · exact check_13_4
    · exact check_13_5
  · rcases (show r=2 ∨ r=3 ∨ r=4 ∨ r=5 by omega) with rfl|rfl|rfl|rfl
    · exact ⟨_, rowTest_sound (lookup:=rowHeights14) admitted check_14_2⟩
    · exact ⟨_, rowTest_sound (lookup:=rowHeights14) admitted check_14_3⟩
    · exact ⟨_, rowTest_sound (lookup:=rowHeights14) admitted check_14_4⟩
    · exact ⟨_, codedRowTest_sound (lookup:=rowHeights14) admitted shardMask5 sharded14r5⟩
end TriLower
