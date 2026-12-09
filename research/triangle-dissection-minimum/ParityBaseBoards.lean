import TwoTileBoard
import FigureNineConstruction

/-! The fifteen- and sixteen-tile geometric tables supply the odd and even base
cases for two-tile extensions. Reflecting the fifteen-tile table exchanges its
second and third barycentric coordinates and preserves all signed widths. -/

open Fig8 OMA.S_oeis_a290653 TriLower.LatticeTable
namespace TriLower.TwoTile

private def reflect (D : ℕ) (z : Tile) : Tile := ⟨z.a, (D : ℤ)-z.a-z.b-z.d, z.d⟩

private theorem reflect_inside (D : ℕ) (z : Tile) (x y : ℝ) :
    inside (reflect D z) x y ↔ inside z x (D-x-y) := by
  by_cases h : 0 ≤ z.d
  · simp only [reflect, inside, if_pos h, Int.cast_sub, Int.cast_natCast]
    constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨h1,by linarith,by linarith⟩
  · simp only [reflect, inside, if_neg h, Int.cast_sub, Int.cast_natCast]
    constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨h1,by linarith,by linarith⟩

private def tail15 : List Tile :=
  [⟨10,7,2⟩, ⟨12,7,-7⟩, ⟨0,12,8⟩, ⟨5,12,-5⟩, ⟨8,12,-3⟩, ⟨8,20,-8⟩, ⟨10,9,-2⟩, ⟨8,9,11⟩, ⟨19,9,-9⟩, ⟨12,0,7⟩, ⟨5,7,5⟩, ⟨19,0,20⟩, ⟨19,20,-11⟩]

/-- The reflected Fig8 table has the two required corners and a strict gap to the largest tile. -/
theorem fifteen_board : ∃ rest : List Tile, rest.length+2 = 15 ∧ Board 39 12 19 rest := by
  refine ⟨tail15,rfl,?_⟩
  refine ⟨by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro x y hx hy hs
  norm_num at hs
  obtain ⟨i,hi⟩ := Fig8.cover x (39-x-y) hx (by linarith) (by linarith)
  have mem : ∀ i : Fin 15, reflect 39 (Fig8.catalogue i) ∈ rows 39 12 19 tail15 := by decide +kernel
  exact ⟨_,mem i,(reflect_inside 39 _ x y).mpr hi⟩

private def tail16 : List Tile :=
  [⟨12,8,-3⟩, ⟨20,8,-8⟩, ⟨7,5,5⟩, ⟨20,28,-20⟩, ⟨20,0,28⟩, ⟨0,19,9⟩, ⟨12,0,8⟩, ⟨7,10,2⟩, ⟨7,12,-7⟩, ⟨12,5,-5⟩, ⟨9,8,11⟩, ⟨0,12,7⟩, ⟨9,10,-2⟩, ⟨9,19,-9⟩]

/-- The first Fig9 table has the two required corners and a strict gap to the largest tile. -/
theorem sixteen_board : ∃ rest : List Tile, rest.length+2 = 16 ∧ Board 48 12 20 rest := by
  refine ⟨tail16,rfl,?_⟩
  refine ⟨by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro x y hx hy hs
  have outer : Pt x y ∈ reg 0 0 48 := by simpa [reg] using And.intro hx (And.intro hy hs)
  rw [← Fig9.first_perfect_table.cover] at outer
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp outer
  have mem : ∀ i : Fin 16, Fig9.first_catalogue i ∈ rows 48 12 20 tail16 := by decide +kernel
  exact ⟨_,mem i,by simpa [Fig9.region,reg,inside] using hi⟩

theorem fifteen_admissible : Admissible 15 := ⟨39,12,19,fifteen_board⟩

theorem sixteen_admissible : Admissible 16 := ⟨48,12,20,sixteen_board⟩

end TriLower.TwoTile
