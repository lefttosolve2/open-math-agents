import Mathlib

/-!
# A194696: a(n) = 2*A194693(n).

Source: https://oeis.org/A194696
Credit: @SirMacke

OEIS comment (Omar E. Pol, 2011): "Conjecture: number of toothpicks or D-toothpicks added to the
structure of A194440 at stage 2^k+n, if k tends to infinity. It appears that rows of A194441 when
written as a triangle converge to this sequence."

Here A194696(n) = 2*A194693(n) (n ≥ 1), A194693(n) is the number of elements added at stage n to
the D-toothpick corner structure of A194692, and A194441(n) is the number of elements added at
stage n to the D-toothpick wide triangle of the second kind (A194440). Row k of A194441 written
as a triangle is A194441(2^k+1), ..., A194441(2^(k+1)), so the conjecture says that for each
fixed n ≥ 1 the integer sequence k ↦ A194441(2^k+n) converges to (is eventually equal to)
2*A194693(n).

Conventions (stated in A194270, whose growth rule both structures use):
* elements live on the square grid ℤ × ℤ: a toothpick is a unit segment parallel to an axis, a
  D-toothpick is a diagonal of a unit cell; they are represented by their pairs of endpoints;
* "Each exposed endpoint of the elements of the old generation must be touched by the two
  endpoints of two elements of the new generation such that the angle between the old element
  and each new element is equal to 135 degrees. Intersections and overlapping are prohibited."
  An endpoint is exposed when it lies on exactly one element of the structure. A new element is
  not placed if it would coincide with an existing element or cross one (two diagonals of the
  same cell), or cross another candidate of the same stage; two candidates of the same stage
  that coincide give one element (they touch only at endpoints).

The OEIS defines the two structures only by illustrations (A194440: poltp062.jpg, poltp063.jpg)
and by their terms. The reading used here:
* wide triangle: start with the toothpick (0,0)-(0,1) and grow inside the wedge
  2*|x| ≤ y + 2 (the triangle drawn in the illustration);
* corner: the structure growing at a bottom corner of the wide triangle after a stage 2^k,
  namely: the infinite zigzag row of D-toothpicks (0,0)-(1,-1)-(2,0)-(3,-1)-... is already
  present, stage 1 consists of the two toothpicks (0,0)-(-1,0) and (0,0)-(0,1), and growth is
  confined to the half-plane 0 ≤ 2*x + y + 2 (the side of the wedge).
With these definitions a direct simulation reproduces all published terms of A194270 (with the
whole plane and one initial D-toothpick), of A194440/A194441 and of A194692/A194693.
-/

namespace OMA.S_oeis_a194696

/-- Grid points. -/
abbrev Pt : Type := ℤ × ℤ

/-- Twice the midpoint of an element (sum of its two endpoints). -/
def mid2 : Sym2 Pt → Pt := Sym2.lift ⟨fun a b => a + b, fun a b => add_comm a b⟩

/-- `p` is an exposed endpoint in the structure `S`: it lies on exactly one element. -/
def Exposed (S : Set (Sym2 Pt)) (p : Pt) : Prop := ∃! s, s ∈ S ∧ p ∈ s

/-- The oriented element `e` (from `e.1` to `e.2`) continues the oriented element `o` at its
endpoint `o.2`, making an angle of 135 degrees with it: its direction is one of the eight grid
directions, at 45 degrees from the direction of `o`. -/
def Turn (o e : Pt × Pt) : Prop :=
  e.1 = o.2 ∧ |e.2.1 - e.1.1| ≤ 1 ∧ |e.2.2 - e.1.2| ≤ 1 ∧
    (o.2.1 - o.1.1) * (e.2.1 - e.1.1) + (o.2.2 - o.1.2) * (e.2.2 - e.1.2) = 1 ∧
    e.2 - e.1 ≠ o.2 - o.1

/-- Candidates for the next stage: continuations of the newest elements at their exposed
endpoints, staying in the region `R`, not coinciding with and not crossing an existing element. -/
def cand (R : Set Pt) (st : Set (Sym2 Pt) × Set (Pt × Pt)) : Set (Pt × Pt) :=
  {e | ∃ o ∈ st.2, Exposed st.1 o.2 ∧ Turn o e ∧ e.2 ∈ R ∧
    ∀ t ∈ st.1, mid2 t ≠ mid2 s(e.1, e.2)}

/-- One stage of growth. A state is (all elements so far, oriented elements of the newest
generation, each pointing to its new endpoint). -/
def step (R : Set Pt) (st : Set (Sym2 Pt) × Set (Pt × Pt)) :
    Set (Sym2 Pt) × Set (Pt × Pt) :=
  let placed : Set (Pt × Pt) := {e | e ∈ cand R st ∧
    ∀ f ∈ cand R st, mid2 s(f.1, f.2) = mid2 s(e.1, e.2) → s(f.1, f.2) = s(e.1, e.2)}
  (st.1 ∪ (fun e : Pt × Pt => s(e.1, e.2)) '' placed, placed)

/-- Number of elements added at stage `n` (stage 0 adds nothing), for the structure growing in
the region `R` from pre-existing elements `B` and stage-1 oriented elements `I`. -/
noncomputable def added (R : Set Pt) (B : Set (Sym2 Pt)) (I : Set (Pt × Pt)) (n : ℕ) : ℕ :=
  if n = 0 then 0 else
    ((fun e : Pt × Pt => s(e.1, e.2)) ''
      ((step R)^[n - 1] (B ∪ (fun e : Pt × Pt => s(e.1, e.2)) '' I, I)).2).ncard

/-- A194441: elements added at stage `n` to the D-toothpick wide triangle of the second kind
(A194440). Stage 1 is the toothpick (0,0)-(0,1), both of whose endpoints are new. -/
noncomputable def a194441 (n : ℕ) : ℕ :=
  added {p | 2 * |p.1| ≤ p.2 + 2} ∅ {((0, 0), (0, 1)), ((0, 1), (0, 0))} n

/-- A194693: elements added at stage `n` to the D-toothpick corner structure (A194692). -/
noncomputable def a194693 (n : ℕ) : ℕ :=
  added {p | 0 ≤ 2 * p.1 + p.2 + 2}
    {t | ∃ i : ℤ, 0 ≤ i ∧ (t = s((2 * i, 0), (2 * i + 1, -1)) ∨
      t = s((2 * i + 1, -1), (2 * i + 2, 0)))}
    {((0, 0), (-1, 0)), ((0, 0), (0, 1))} n

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∀ᶠ k : ℕ in Filter.atTop, a194441 (2 ^ k + n) = 2 * a194693 n := by
  sorry

end OMA.S_oeis_a194696
