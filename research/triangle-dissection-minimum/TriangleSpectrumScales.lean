import TwoTileExtension
import ParityBaseBoards

open Fig8
namespace TriLower.TwoTile

/-- The two differences between successive corner sizes obey the Fibonacci recurrence. -/
def cornerGaps (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | k+2 => cornerGaps a b k + cornerGaps a b (k+1)

private theorem iterate_board_scales {a b c m : ℕ} (hc : c ≤ b)
    (seed : ∃ rest, rest.length+2 = m ∧
      Board (cornerGaps a b 3-c) (b-c) (cornerGaps a b 2-c) rest) (k : ℕ) :
    ∃ rest, rest.length+2 = m+2*k ∧ Board
      (cornerGaps a b (k+3)-c) (cornerGaps a b (k+1)-c) (cornerGaps a b (k+2)-c) rest := by
  have lower (i : ℕ) : c ≤ cornerGaps a b (i+1) := by
    induction i with
    | zero => exact hc
    | succ i ih =>
      change c ≤ cornerGaps a b i + cornerGaps a b (i+1)
      omega
  induction k with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,Nat.zero_add,show cornerGaps a b 1 = b from rfl] using seed
  | succ k ih =>
    obtain ⟨rest,len,board⟩ := ih
    have third : cornerGaps a b (k+3) = cornerGaps a b (k+1) + cornerGaps a b (k+2) := rfl
    have fourth : cornerGaps a b (k+4) = cornerGaps a b (k+2) + cornerGaps a b (k+3) := rfl
    have size : 2*(cornerGaps a b (k+3)-c) - (cornerGaps a b (k+1)-c) =
        cornerGaps a b (k+4)-c := by
      have h := lower k
      omega
    have next := board.step
    rw [size] at next
    refine ⟨_,?_,next⟩
    simp only [List.length_cons,List.length_map]
    omega

/-- At order 15+2k the constructed integral board has outer side given by the
Fibonacci recurrence with initial values 47 and 74, followed by subtraction of eight. -/
theorem odd_order_board_scales (k : ℕ) :
    ∃ rest, rest.length+2 = 15+2*k ∧
      Board (cornerGaps 7 20 (k+3)-8) (cornerGaps 7 20 (k+1)-8)
        (cornerGaps 7 20 (k+2)-8) rest :=
  iterate_board_scales (a:=7) (b:=20) (c:=8) (by decide) fifteen_board k

/-- At order 16+2k the analogous initial values are 64 and 100, and the offset is sixteen. -/
theorem even_order_board_scales (k : ℕ) :
    ∃ rest, rest.length+2 = 16+2*k ∧
      Board (cornerGaps 8 28 (k+3)-16) (cornerGaps 8 28 (k+1)-16)
        (cornerGaps 8 28 (k+2)-16) rest :=
  iterate_board_scales (a:=8) (b:=28) (c:=16) (by decide) sixteen_board k

end TriLower.TwoTile
#print axioms TriLower.TwoTile.odd_order_board_scales
#print axioms TriLower.TwoTile.even_order_board_scales
