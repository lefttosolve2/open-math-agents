import AlternatingShellTable
import MarkedDissection

open Fig8 TriLower.LatticeTable TriLower.DissectionEdges
namespace TriLower.Shell31

abbrev slot : Fin 32 := 26

def turn (q : Tile) : Tile := ⟨q.b,q.a,q.d⟩

private theorem turn_inside (q : Tile) (x y : ℝ) : inside (turn q) x y ↔ inside q y x := by
  by_cases h : 0≤q.d <;> simp [turn,inside,h] <;> constructor <;> rintro ⟨a,b,c⟩ <;>
    exact ⟨b,a,by linarith⟩

theorem turned {D n : ℕ} {U : Fin n → Tile} (C : CertifiedTable D U) :
    CertifiedTable D (fun j => turn (U j)) := by
  refine ⟨C.nonzero,C.unique,?_,?_,?_⟩
  · intro i
    obtain ⟨a,b,c⟩ := C.bounded i
    exact ⟨b,a,by dsimp [turn]; omega⟩
  · intro i j ne
    have h := C.separated i j ne
    simp only [Separated,turn] at *
    omega
  · intro x y x0 y0 bound
    obtain ⟨i,hit⟩ := C.cover y x y0 x0 (by linarith)
    exact ⟨i,(turn_inside _ _ _).mpr hit⟩

theorem vertex_turn {q : Tile} {x y : ℤ} (h : atVertex q x y) : atVertex (turn q) y x := by
  simp only [atVertex,turn] at *
  tauto

/-- The only cross-scale conflicts possible in the next filling are explicitly excluded. -/
def Avoids {n : ℕ} (V : ℕ) (U : Fin n → Tile) : Prop :=
  ∀ (i : Fin 31) (j : Fin n), (V:ℤ)*(tiles (slot.succAbove i)).d ≠ 8*(U j).d

def result {n : ℕ} (V : ℕ) (U : Fin n → Tile) :=
  unitPatch V tiles slot (fun j => tileScale 8 (turn (U j)))

theorem hole : (tiles slot).a=76 ∧ (tiles slot).b=252 ∧ (tiles slot).d=8 := by decide

theorem filled {n V : ℕ} {U : Fin n → Tile} (C : CertifiedTable V U)
    (pos : 0<V) (safe : Avoids V U) : CertifiedTable (768*V) (result V U) := by
  apply shell_table.filled ((turned C).scaled (by decide : 0<8)) hole.2.2 pos
  intro i j
  exact safe i j

theorem result_small {n V : ℕ} {U : Fin n → Tile} (pos : 0<V)
    (small : ∀ j,(U j).d.natAbs < V) :
    ∀ i, (result V U i).d.natAbs < 768*V := by
  rw [Fin.forall_fin_add]
  constructor
  · intro i
    have cap : ∀ a, (tiles (slot.succAbove a)).d.natAbs<768 := by decide +kernel
    have h := Nat.mul_lt_mul_of_pos_left (cap i) pos
    simpa [result,tileScale,Int.natAbs_mul,Nat.mul_comm] using h
  · intro j
    simp [result,tileShift,tileScale,turn,Int.natAbs_mul]
    have h := small j
    omega

/-- After one filling the shell avoids all conflicts with the next copy. -/
theorem result_avoids {n V : ℕ} {U : Fin n → Tile} (pos : 0<V)
    (small : ∀ j,(U j).d.natAbs<V) : Avoids (768*V) (result V U) := by
  intro i
  rw [Fin.forall_fin_add]
  constructor
  · intro a eq
    have check : ∀ i j : Fin 31, 768*(tiles (slot.succAbove i)).d ≠
        8*(tiles (slot.succAbove j)).d := by decide +kernel
    have e := eq
    simp only [result,unitPatch_outer,tileScale,Nat.cast_mul,Nat.cast_ofNat] at e
    apply check i a
    apply mul_left_cancel₀ (by exact_mod_cast pos.ne' : (V:ℤ)≠0)
    linear_combination e
  · intro j eq
    have nz : 1≤(tiles (slot.succAbove i)).d.natAbs := by
      have all : ∀ a, 1≤(tiles (slot.succAbove a)).d.natAbs := by decide +kernel
      exact all i
    have a := congrArg Int.natAbs eq
    simp [result,tileShift,tileScale,turn,Int.natAbs_mul] at a
    have bound := Nat.mul_le_mul_left (768*V) nz
    have b := small j
    omega

end TriLower.Shell31
