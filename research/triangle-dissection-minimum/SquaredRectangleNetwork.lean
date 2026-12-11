import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The horizontal levels of a perfect squared rectangle form an electrical network:
a square is an edge and its height is the drop between its endpoints. At an internal
level the widths directly above and below agree. The finite classification below
works for abstract networks and does not require planarity. -/
namespace TriLower.SquareNetwork

/-- The pairs of different levels in a fixed order, starting at the lowest level. -/
def possible (v : ℕ) : List (ℕ × ℕ) :=
  (List.range v).flatMap fun b => (List.range b).map fun a => (a,b)

def edges (v g : ℕ) : List (ℕ × ℕ) :=
  (((possible v).zipIdx).filter fun e => g.testBit e.2).map Prod.fst

def neighbors (v g k : ℕ) : List ℕ :=
  (edges v g).filterMap fun (a,b) =>
    if a = k then some b else if b = k then some a else none

def harmonic (v g : ℕ) (h : ℕ → ℝ) : Prop :=
  ∀ k, 0 < k → k+1 < v →
    ((neighbors v g k).length : ℝ) * h k = ((neighbors v g k).map h).sum

def collision (v g : ℕ) (h : ℕ → ℝ) : Prop :=
  ∃ e ∈ edges v g, ∃ f ∈ edges v g, e ≠ f ∧ h e.2-h e.1 = h f.2-h f.1

def admissible (v g : ℕ) : Bool :=
  let E := edges v g
  2 ≤ E.length && E.length ≤ 8 && E.any (fun e => e.1 == 0) &&
    E.any (fun e => e.2 + 1 == v) &&
    (List.range (v-2)).all fun j =>
      let k := j+1
      E.any (fun e => e.2 == k) && E.any (fun e => e.1 == k) &&
        3 ≤ (neighbors v g k).length


/-- Elaborate a concrete vertex equation in linear form. Definitional equality
checks the supplied neighbor list against the encoded graph. -/
local macro "vertex_eq " h:ident H:ident k:num "[" nbrs:num,* "]" : term => do
  let ns := nbrs.getElems
  let degree := Lean.Syntax.mkNumLit (toString ns.size)
  let mut rhs ← `((0 : ℝ))
  for n in ns.reverse do
    rhs ← `($h $n + $rhs)
  `((show ($degree : ℝ) * $h $k = $rhs from $H $k (by decide) (by decide)))

/-- Give two actual edges and the balanced equations which force their drops
to coincide. The kernel checks membership, distinctness, and the linear proof. -/
local macro "force_drop " h:ident a:num b:num c:num d:num " via " facts:term,+ : tactic =>
  `(tactic| (
    refine ⟨($a,$b), by decide, ($c,$d), by decide, by decide, ?_⟩
    change $h $b - $h $a = $h $d - $h $c
    linarith only [$facts,*]))

def catalog : ℕ → List ℕ
  | 2 => []
  | 3 => []
  | 4 => [55, 63]
  | 5 => [567, 575, 631, 639, 687, 695, 703, 751, 759, 799, 821, 823, 829, 831, 863, 885, 887, 893, 927, 941, 943, 947, 949, 951, 955, 957, 1005, 1011, 1013]
  | 6 => [17015, 17071, 17079, 17183, 17205, 17207, 17213, 17269, 17325, 17331, 17333, 18229, 19245, 19251, 19253, 21109, 21165, 21171, 21173, 21277, 21301, 24949, 25005, 25011, 25013, 25255, 25367, 25397, 25509, 27429, 29349, 29461]
  | _ => []

/-- Any harmonic height assignment on a listed graph has two equal edge drops. -/
theorem catalog_collision {v g : ℕ} (hv : 2 ≤ v ∧ v ≤ 6)
    (hg : g ∈ catalog v) {h : ℕ → ℝ} (H : harmonic v g h) : collision v g h := by
  rcases hv with ⟨lo,hi⟩
  have cases : v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · simp [catalog] at hg
  · simp [catalog] at hg
  · simp only [catalog, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · force_drop h 0 1 0 2 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [0,1,3]
    · force_drop h 0 1 0 2 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [0,1,3]
  · simp only [catalog, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · force_drop h 0 1 0 2 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [0,1,3], vertex_eq h H 3 [1,2,4]
    · force_drop h 0 1 0 2 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [0,1,3], vertex_eq h H 3 [0,1,2,4]
    · force_drop h 0 1 0 2 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [0,1,3], vertex_eq h H 3 [1,2,4]
    · force_drop h 0 1 0 2 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [0,1,3], vertex_eq h H 3 [0,1,2,4]
    · force_drop h 0 1 0 3 via vertex_eq h H 1 [0,2,4], vertex_eq h H 2 [0,1,3], vertex_eq h H 3 [0,2,4]
    · force_drop h 0 1 1 4 via vertex_eq h H 1 [0,2,3,4], vertex_eq h H 2 [0,1,3], vertex_eq h H 3 [1,2,4]
    · force_drop h 0 1 0 3 via vertex_eq h H 1 [0,2,3,4], vertex_eq h H 2 [0,1,3], vertex_eq h H 3 [0,1,2,4]
    · force_drop h 0 1 0 3 via vertex_eq h H 1 [0,2,4], vertex_eq h H 2 [0,1,3], vertex_eq h H 3 [0,2,4]
    · force_drop h 0 1 1 4 via vertex_eq h H 1 [0,2,3,4], vertex_eq h H 2 [0,1,3], vertex_eq h H 3 [1,2,4]
    · force_drop h 0 2 0 3 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [0,1,4], vertex_eq h H 3 [0,1,4]
    · force_drop h 1 2 1 3 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [1,2,4]
    · force_drop h 0 1 3 4 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [0,1,3,4], vertex_eq h H 3 [1,2,4]
    · force_drop h 0 1 2 4 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [0,1,2,4]
    · force_drop h 0 2 0 3 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [0,1,3,4], vertex_eq h H 3 [0,1,2,4]
    · force_drop h 0 2 0 3 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [0,1,4], vertex_eq h H 3 [0,1,4]
    · force_drop h 1 2 1 3 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [1,2,4]
    · force_drop h 0 1 3 4 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [0,1,3,4], vertex_eq h H 3 [1,2,4]
    · force_drop h 0 1 2 4 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [0,1,2,4]
    · force_drop h 0 1 0 2 via vertex_eq h H 1 [0,2,3,4], vertex_eq h H 2 [0,1,4], vertex_eq h H 3 [0,1,4]
    · force_drop h 0 1 0 3 via vertex_eq h H 1 [0,2,4], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [0,2,4]
    · force_drop h 0 1 0 2 via vertex_eq h H 1 [0,2,4], vertex_eq h H 2 [0,1,3,4], vertex_eq h H 3 [0,2,4]
    · force_drop h 0 1 0 2 via vertex_eq h H 1 [0,3,4], vertex_eq h H 2 [0,3,4], vertex_eq h H 3 [1,2,4]
    · force_drop h 1 2 1 3 via vertex_eq h H 1 [0,2,3,4], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [1,2,4]
    · force_drop h 0 1 0 2 via vertex_eq h H 1 [0,2,3,4], vertex_eq h H 2 [0,1,3,4], vertex_eq h H 3 [1,2,4]
    · force_drop h 0 1 0 2 via vertex_eq h H 1 [0,3,4], vertex_eq h H 2 [0,3,4], vertex_eq h H 3 [0,1,2,4]
    · force_drop h 0 1 0 3 via vertex_eq h H 1 [0,2,3,4], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [0,1,2,4]
    · force_drop h 0 1 0 3 via vertex_eq h H 1 [0,2,4], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [0,2,4]
    · force_drop h 0 1 0 2 via vertex_eq h H 1 [0,3,4], vertex_eq h H 2 [0,3,4], vertex_eq h H 3 [1,2,4]
    · force_drop h 1 2 1 3 via vertex_eq h H 1 [0,2,3,4], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [1,2,4]
  · simp only [catalog, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · force_drop h 0 1 0 2 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [0,1,3], vertex_eq h H 3 [1,2,4], vertex_eq h H 4 [0,3,5]
    · force_drop h 0 1 0 3 via vertex_eq h H 1 [0,2,4], vertex_eq h H 2 [0,1,3], vertex_eq h H 3 [0,2,4], vertex_eq h H 4 [1,3,5]
    · force_drop h 0 1 1 4 via vertex_eq h H 1 [0,2,3,4], vertex_eq h H 2 [0,1,3], vertex_eq h H 3 [1,2,4], vertex_eq h H 4 [1,3,5]
    · force_drop h 0 2 0 3 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [0,1,4], vertex_eq h H 3 [0,1,4], vertex_eq h H 4 [2,3,5]
    · force_drop h 0 1 4 5 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [1,2,4], vertex_eq h H 4 [2,3,5]
    · force_drop h 0 1 3 4 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [0,1,3,4], vertex_eq h H 3 [1,2,4], vertex_eq h H 4 [2,3,5]
    · force_drop h 0 1 2 4 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [0,1,2,4], vertex_eq h H 4 [2,3,5]
    · force_drop h 1 2 1 3 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [1,2,4], vertex_eq h H 4 [0,2,3,5]
    · force_drop h 0 1 0 3 via vertex_eq h H 1 [0,2,4], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [0,2,4], vertex_eq h H 4 [1,2,3,5]
    · force_drop h 0 1 0 2 via vertex_eq h H 1 [0,3,4], vertex_eq h H 2 [0,3,4], vertex_eq h H 3 [1,2,4], vertex_eq h H 4 [1,2,3,5]
    · force_drop h 0 1 4 5 via vertex_eq h H 1 [0,2,3,4], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [1,2,4], vertex_eq h H 4 [1,2,3,5]
    · force_drop h 0 1 4 5 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [1,2,4], vertex_eq h H 4 [2,3,5]
    · force_drop h 0 1 1 5 via vertex_eq h H 1 [0,2,5], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [0,2,4], vertex_eq h H 4 [2,3,5]
    · force_drop h 0 1 1 5 via vertex_eq h H 1 [0,3,5], vertex_eq h H 2 [0,3,4], vertex_eq h H 3 [1,2,4], vertex_eq h H 4 [2,3,5]
    · force_drop h 1 2 1 3 via vertex_eq h H 1 [0,2,3,5], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [1,2,4], vertex_eq h H 4 [2,3,5]
    · force_drop h 0 1 2 5 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [1,3,5], vertex_eq h H 3 [1,2,4], vertex_eq h H 4 [0,3,5]
    · force_drop h 0 1 0 3 via vertex_eq h H 1 [0,2,4], vertex_eq h H 2 [1,3,5], vertex_eq h H 3 [0,2,4], vertex_eq h H 4 [1,3,5]
    · force_drop h 0 1 4 5 via vertex_eq h H 1 [0,3,4], vertex_eq h H 2 [0,3,5], vertex_eq h H 3 [1,2,4], vertex_eq h H 4 [1,3,5]
    · force_drop h 1 2 1 4 via vertex_eq h H 1 [0,2,3,4], vertex_eq h H 2 [1,3,5], vertex_eq h H 3 [1,2,4], vertex_eq h H 4 [1,3,5]
    · force_drop h 0 1 0 3 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [1,4,5], vertex_eq h H 3 [0,1,4], vertex_eq h H 4 [2,3,5]
    · force_drop h 1 2 2 5 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [1,3,4,5], vertex_eq h H 3 [1,2,4], vertex_eq h H 4 [2,3,5]
    · force_drop h 0 1 3 5 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [1,2,5], vertex_eq h H 4 [0,2,5]
    · force_drop h 0 1 4 5 via vertex_eq h H 1 [0,2,4], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [0,2,5], vertex_eq h H 4 [1,2,5]
    · force_drop h 0 1 0 2 via vertex_eq h H 1 [0,3,4], vertex_eq h H 2 [0,3,4], vertex_eq h H 3 [1,2,5], vertex_eq h H 4 [1,2,5]
    · force_drop h 1 3 1 4 via vertex_eq h H 1 [0,2,3,4], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [1,2,5], vertex_eq h H 4 [1,2,5]
    · force_drop h 0 1 0 2 via vertex_eq h H 1 [0,2,4], vertex_eq h H 2 [0,1,3], vertex_eq h H 3 [2,4,5], vertex_eq h H 4 [1,3,5]
    · force_drop h 0 1 0 2 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [0,1,4], vertex_eq h H 3 [1,4,5], vertex_eq h H 4 [2,3,5]
    · force_drop h 1 2 4 5 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [1,2,4,5], vertex_eq h H 4 [2,3,5]
    · force_drop h 1 2 3 5 via vertex_eq h H 1 [0,2,4], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [2,4,5], vertex_eq h H 4 [1,2,3,5]
    · force_drop h 2 3 2 4 via vertex_eq h H 1 [0,2,5], vertex_eq h H 2 [1,3,4], vertex_eq h H 3 [2,4,5], vertex_eq h H 4 [2,3,5]
    · force_drop h 1 2 1 4 via vertex_eq h H 1 [0,2,4], vertex_eq h H 2 [1,3,5], vertex_eq h H 3 [2,4,5], vertex_eq h H 4 [1,3,5]
    · force_drop h 1 2 1 3 via vertex_eq h H 1 [0,2,3], vertex_eq h H 2 [1,4,5], vertex_eq h H 3 [1,4,5], vertex_eq h H 4 [2,3,5]

end TriLower.SquareNetwork
