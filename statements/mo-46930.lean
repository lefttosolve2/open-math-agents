import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Zorn

/-!
# Graph lines and parallels on a planar tiling

Source: https://mathoverflow.net/questions/46930
Credit: question by Hans-Peter Stricker, solution by @siddsg7.

Take the square grid. In every unit square join its centre to its two
lower corners, retaining the grid edges. The two new segments have
interiors strictly inside that square. Thus the faces in each square are
a triangle and the complementary concave pentagon, giving a periodic
tiling. The vertex (x,y,e) is at (x+e/2, y+e/2), with e = 0 or 1.
The last coordinate records whether it is a centre.

We use the exact unique-shortest-path relation, so the lines are the
infinite maximal cliques of that relation. A walk records all vertices
after the starting point, including the last one. Shortest walks are
necessarily paths. The decorated horizontal rows are lines and are
both weakly and strongly parallel to each other.

Even the incidence requirements on the vertices alone are impossible.
For any proposed drawing pull each geometric line back to a set of
vertices. It contains the original graph line. Two such sets sharing
two distinct vertices must coincide, and parallel geometric lines
must have disjoint pullbacks. This avoids any assumptions about how
edges are drawn.
-/

namespace OMA.S_mo_46930

structure V where
  x : ℤ
  y : ℤ
  e : ℤ
  lo : 0 ≤ e
  hi : e ≤ 1
  deriving DecidableEq

def grid (i j : ℤ) : V := ⟨i,j,0,by decide,by decide⟩
def ear (i j : ℤ) : V := ⟨i,j,1,by decide,by decide⟩

def Edge (a b : V) : Prop :=
  (a.e = 0 ∧ b.e = 0 ∧
    ((a.y = b.y ∧ (a.x = b.x+1 ∨ b.x = a.x+1)) ∨
     (a.x = b.x ∧ (a.y = b.y+1 ∨ b.y = a.y+1)))) ∨
  (a.y = b.y ∧ a.e + b.e = 1 ∧ (a.x = b.x ∨ a.x + a.e = b.x + b.e))

def Walk (b : V) : V → List V → Prop
  | a, [] => a = b
  | a, c :: cs => Edge a c ∧ Walk b c cs

def Distance (a b : V) (n : ℕ) : Prop :=
  (∃ l, Walk b a l ∧ l.length = n) ∧ ∀ l, Walk b a l → n ≤ l.length

def Straight (a b : V) : Prop :=
  ∃! l, Walk b a l ∧ ∀ m, Walk b a m → l.length ≤ m.length

def Clique (s : Set V) := ∀ a ∈ s, ∀ b ∈ s, Straight a b
def Line (s : Set V) := s.Infinite ∧ Maximal Clique s
def row (j : ℤ) : Set V := {a | a.y = j}

def Weak (s t : Set V) := Disjoint s t
def Strong (s t : Set V) :=
  ∃ n : ℕ, ∃ f : s ≃ t, ∀ a, Distance a.val (f a).val n

def Drawable (R : Set V → Set V → Prop) : Prop :=
  ∃ L : Set V → Set V,
    (∀ s, Line s → s ⊆ L s) ∧
    (∀ s t, Line s → Line t → ∀ a b : V, a ≠ b →
      a ∈ L s → a ∈ L t → b ∈ L s → b ∈ L t → L s = L t) ∧
    (∀ s t, Line s → Line t → s ≠ t → R s t → Disjoint (L s) (L t))

def d (a b : V) : ℕ :=
  if a = b then 0 else (a.y - b.y).natAbs +
    (a.e + b.e + (b.x-a.x-a.e).toNat + (a.x-b.x-b.e).toNat).toNat

def Claim : Prop :=
  (∀ a b, Distance a b (d a b)) ∧ (∀ j, Line (row j)) ∧
  (∀ i j, i ≠ j → Weak (row i) (row j) ∧ Strong (row i) (row j)) ∧
  ¬Drawable Weak ∧ ¬Drawable Strong

theorem main : Claim := by
  sorry
end OMA.S_mo_46930
