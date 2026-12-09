import PrimitiveBoardSeeds
import TriangleSpectrumScales

/-! The explicit odd and even board sequences have primitive physical side lengths
and their outer sides are the least common denominators of the normalized lengths. -/

open Fig8
namespace TriLower.TwoTile

/-- Physical lengths two and five occur on the board. Its only common length divisor
is one, and its common normalized-side denominators are exactly the multiples of D. -/
def PrimitiveBoardWidths (D t u : ℕ) (rest : List Tile) : Prop :=
  HasWidth 2 rest ∧ HasWidth 5 rest ∧
  (∀ k : ℕ, (∀ z ∈ rows D t u rest, k ∣ z.d.natAbs) → k=1) ∧
    ∀ E : ℕ, ClearsWidths D E (rows D t u rest) ↔ D ∣ E

private theorem certify_widths {D t u : ℕ} {rest : List Tile} (b : Board D t u rest)
    (h2 : HasWidth 2 rest) (h5 : HasWidth 5 rest) : PrimitiveBoardWidths D t u rest := by
  have lift {s : ℕ} (h : HasWidth s rest) : HasWidth s (rows D t u rest) := by
    obtain ⟨z,hz,hd⟩ := h
    exact ⟨z,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz),hd⟩
  have g := b.gap (rootTile t) (by simp [rows])
  exact ⟨h2,h5,primitive_widths (by omega) (lift h2) (lift h5)⟩

private theorem iterate_widths {a b c m : ℕ} (hc : c ≤ b)
    (seed : ∃ rest, rest.length+2 = m ∧
      Board (cornerGaps a b 3-c) (b-c) (cornerGaps a b 2-c) rest ∧
      HasWidth 2 rest ∧ HasWidth 5 rest) (k : ℕ) :
    ∃ rest, rest.length+2 = m+2*k ∧
      Board (cornerGaps a b (k+3)-c) (cornerGaps a b (k+1)-c) (cornerGaps a b (k+2)-c) rest ∧
      HasWidth 2 rest ∧ HasWidth 5 rest := by
  have lower (i : ℕ) : c ≤ cornerGaps a b (i+1) := by
    induction i with
    | zero => exact hc
    | succ i ih =>
      change c ≤ cornerGaps a b i + cornerGaps a b (i+1)
      omega
  induction k with
  | zero => simpa [cornerGaps] using seed
  | succ k ih =>
    obtain ⟨rest,len,board,h2,h5⟩ := ih
    have third : cornerGaps a b (k+3) = cornerGaps a b (k+1) + cornerGaps a b (k+2) := rfl
    have fourth : cornerGaps a b (k+4) = cornerGaps a b (k+2) + cornerGaps a b (k+3) := rfl
    have size : 2*(cornerGaps a b (k+3)-c) - (cornerGaps a b (k+1)-c) =
        cornerGaps a b (k+4)-c := by have h := lower k; omega
    have next := board.step
    rw [size] at next
    refine ⟨_,?_,next,h2.step,h5.step⟩
    simp only [List.length_cons,List.length_map]
    omega

/-- In the 15+2k construction the exact common denominator is its stated outer side. -/
theorem odd_order_primitive_scales (k : ℕ) :
    ∃ rest, rest.length+2 = 15+2*k ∧
      Board (cornerGaps 7 20 (k+3)-8) (cornerGaps 7 20 (k+1)-8) (cornerGaps 7 20 (k+2)-8) rest ∧
      PrimitiveBoardWidths (cornerGaps 7 20 (k+3)-8) (cornerGaps 7 20 (k+1)-8)
        (cornerGaps 7 20 (k+2)-8) rest := by
  obtain ⟨rest,len,b,h2,h5⟩ := iterate_widths (a:=7) (b:=20) (c:=8) (by decide) fifteen_board_widths k
  exact ⟨rest,len,b,certify_widths b h2 h5⟩

/-- In the 16+2k construction the exact common denominator is its stated outer side. -/
theorem even_order_primitive_scales (k : ℕ) :
    ∃ rest, rest.length+2 = 16+2*k ∧
      Board (cornerGaps 8 28 (k+3)-16) (cornerGaps 8 28 (k+1)-16) (cornerGaps 8 28 (k+2)-16) rest ∧
      PrimitiveBoardWidths (cornerGaps 8 28 (k+3)-16) (cornerGaps 8 28 (k+1)-16)
        (cornerGaps 8 28 (k+2)-16) rest := by
  obtain ⟨rest,len,b,h2,h5⟩ := iterate_widths (a:=8) (b:=28) (c:=16) (by decide) sixteen_board_widths k
  exact ⟨rest,len,b,certify_widths b h2 h5⟩

end TriLower.TwoTile
