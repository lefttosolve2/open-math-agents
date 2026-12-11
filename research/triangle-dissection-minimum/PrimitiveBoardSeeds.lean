import TwoTileArithmetic
import FigureNineConstruction

open Fig8
namespace TriLower.TwoTile

/-- A tile in the retained list has physical side length s. -/
def HasWidth (s : ℕ) (rest : List Tile) : Prop := ∃ z ∈ rest, z.d.natAbs = s

instance (s : ℕ) (rest : List Tile) : Decidable (HasWidth s rest) := by
  unfold HasWidth; infer_instance

private def retained (D t u : ℕ) {n : ℕ} (f : Fin n → Tile) : List Tile :=
  (List.ofFn f).filter (fun z => z ≠ rootTile t ∧ z ≠ apexTile D u)

private def oddSeed : List Tile := retained 39 12 19 (fun i => reflect 39 (Fig8.catalogue i))
private def evenSeed : List Tile := retained 48 12 20 Fig9.first_catalogue

private theorem reflected_inside (D : ℕ) (z : Tile) (x y : ℝ) :
    inside (reflect D z) x y ↔ inside z x (D-x-y) := by
  by_cases h : 0 ≤ z.d <;> simp only [reflect, inside, h, if_true, if_false, Int.cast_sub, Int.cast_natCast]
  all_goals constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨h1,by linarith,by linarith⟩

/-- Strengthen the two base cases by naming tile lengths that survive every reflection. -/
theorem fifteen_board_widths : ∃ rest : List Tile, rest.length+2 = 15 ∧ Board 39 12 19 rest ∧
    HasWidth 2 rest ∧ HasWidth 5 rest := by
  refine ⟨oddSeed,by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  refine ⟨by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro x y hx hy hs
  norm_num at hs
  obtain ⟨i,hi⟩ := Fig8.cover x (39-x-y) hx (by linarith) (by linarith)
  have mem : ∀ i : Fin 15, reflect 39 (Fig8.catalogue i) ∈ rows 39 12 19 oddSeed := by decide +kernel
  exact ⟨_,mem i,(reflected_inside 39 _ x y).mpr hi⟩

theorem sixteen_board_widths : ∃ rest : List Tile, rest.length+2 = 16 ∧ Board 48 12 20 rest ∧
    HasWidth 2 rest ∧ HasWidth 5 rest := by
  refine ⟨evenSeed,by decide +kernel,?_,by decide +kernel,by decide +kernel⟩
  refine ⟨by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro x y hx hy hs
  have h : Pt x y ∈ reg 0 0 48 := by simpa [reg] using And.intro hx (And.intro hy hs)
  rw [← Fig9.first_perfect_table.cover] at h
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
  have mem : ∀ i : Fin 16, Fig9.first_catalogue i ∈ rows 48 12 20 evenSeed := by decide +kernel
  exact ⟨_,mem i,by simpa [Fig9.region,reg,inside] using hi⟩

theorem HasWidth.step {D t s : ℕ} {rest : List Tile} (h : HasWidth s rest) :
    HasWidth s (rightTile D t :: downTile D t :: rest.map (reflect D)) := by
  obtain ⟨z,hz,hd⟩ := h
  exact ⟨reflect D z,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,hz,rfl⟩)),hd⟩

/-- E clears normalized widths when E times every physical length divided by D is integral. -/
def ClearsWidths (D E : ℕ) (xs : List Tile) : Prop :=
  ∀ z ∈ xs, ∃ k : ℕ, (E : ℝ) * z.d.natAbs / D = k

/-- Widths two and five have gcd one and force the full outer side as denominator. -/
theorem primitive_widths {D : ℕ} {xs : List Tile} (hd : 0 < D) (h2 : HasWidth 2 xs) (h5 : HasWidth 5 xs) :
    (∀ k : ℕ, (∀ z ∈ xs, k ∣ z.d.natAbs) → k=1) ∧
      ∀ E : ℕ, ClearsWidths D E xs ↔ D ∣ E := by
  obtain ⟨z2,hz2,w2⟩ := h2
  obtain ⟨z5,hz5,w5⟩ := h5
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  constructor
  · intro k hk
    have a : k ∣ 2 := w2 ▸ hk z2 hz2
    have b : k ∣ 5 := w5 ▸ hk z5 hz5
    exact Nat.dvd_one.mp (Nat.dvd_gcd a b)
  · intro E
    constructor
    · intro clears
      have divides (z : Tile) (hz : z ∈ xs) : D ∣ E*z.d.natAbs := by
        obtain ⟨k,hk⟩ := clears z hz
        obtain eq := (div_eq_iff hD).mp hk
        use k
        exact_mod_cast eq.trans (mul_comm _ _)
      have all2 := divides z2 hz2
      have all5 := divides z5 hz5
      rw [w2] at all2
      rw [w5] at all5
      have sub := Nat.dvd_sub all5 (dvd_mul_of_dvd_left all2 2)
      rwa [show E*5 - E*2*2 = E by omega] at sub
    · rintro ⟨k,rfl⟩ z _
      refine ⟨k*z.d.natAbs,?_⟩
      push_cast
      field_simp

end TriLower.TwoTile
