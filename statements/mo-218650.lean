import Mathlib

/-!
# Maximum relator length and hyperbolicity constant of a Dehn presentation

Source: https://mathoverflow.net/questions/218650

Given a group `G` with generating map `gen : S → G` and a finite Dehn presentation `R` whose
relators `u v⁻¹` have maximum length `|u| + |v| ≤ m`, we formalize both:
1. An explicit universal upper bound (independent of `G` and `S`): the Cayley graph of `(G, S)` is
   `15 m²`-hyperbolic (every vertex on any side of any geodesic triangle lies within word-metric
   distance `15 m²` of the union of the other two sides).
2. A refutation of the optimistic linear bound `δ ≤ m / 8` suggested in the question: there exists
   a finitely generated group with a finite Dehn presentation of maximum relator length `m` whose
   Cayley graph is not `(m / 8)`-hyperbolic.
-/

namespace OMA.S_mo_218650

/-- A signed generator letter over an alphabet `S`: `true` for `s`, `false` for `s⁻¹`. -/
abbrev Letter (S : Type*) := S × Bool

/-- Formal inverse of a signed letter. -/
def invLetter {S : Type*} (l : Letter S) : Letter S :=
  (l.1, !l.2)

/-- A word in the signed generators `S ⊔ S⁻¹`. -/
abbrev Word (S : Type*) := List (Letter S)

/-- Evaluation of a signed letter in a group `G` via `gen : S → G`. -/
def evalLetter {G S : Type*} [Group G] (gen : S → G) (l : Letter S) : G :=
  if l.2 then gen l.1 else (gen l.1)⁻¹

/-- Evaluation of a word in a group `G` via `gen : S → G`. -/
def evalWord {G S : Type*} [Group G] (gen : S → G) (w : Word S) : G :=
  (w.map (evalLetter gen)).prod

/-- A word is freely reduced if it contains no adjacent inverse pair `[l, invLetter l]`. -/
def IsFreelyReduced {S : Type*} (w : Word S) : Prop :=
  ∀ (p s : Word S) (l : Letter S), w ≠ p ++ [l, invLetter l] ++ s

/-- A finite Dehn presentation of `(G, gen)` with maximum relator length at most `m`:
`gen` generates `G`, every pair `(u, v) ∈ R` satisfies `u =_G v`, `|v| < |u|`, and
`|u| + |v| ≤ m`, and every nonempty freely reduced word evaluating to `1` in `G` contains
some `u` with `(u, v) ∈ R` as a contiguous subword. -/
def IsDehnPresentation {G S : Type*} [Group G] (gen : S → G)
    (R : Finset (Word S × Word S)) (m : ℕ) : Prop :=
  Subgroup.closure (Set.range gen) = ⊤ ∧
  (∀ uv ∈ R, evalWord gen uv.1 = evalWord gen uv.2 ∧
    uv.2.length < uv.1.length ∧
    uv.1.length + uv.2.length ≤ m) ∧
  (∀ w : Word S, w ≠ [] → IsFreelyReduced w → evalWord gen w = 1 →
    ∃ uv ∈ R, uv.1 <:+: w)

/-- Word-metric distance in the Cayley graph of `(G, gen)`. -/
noncomputable def wordDist {G S : Type*} [Group G] (gen : S → G) (x y : G) : ℕ :=
  sInf { n : ℕ | ∃ w : Word S, w.length = n ∧ x * evalWord gen w = y }

/-- The list of vertices visited by the walk starting at `x` along word `w`. -/
def walkVertices {G S : Type*} [Group G] (gen : S → G) (x : G) : Word S → List G
  | [] => [x]
  | l :: ls => x :: walkVertices gen (x * evalLetter gen l) ls

/-- A word `w` is a geodesic from `x` to `y` in the Cayley graph of `(G, gen)`. -/
def IsGeodesic {G S : Type*} [Group G] (gen : S → G) (x y : G) (w : Word S) : Prop :=
  x * evalWord gen w = y ∧ w.length = wordDist gen x y

/-- The Cayley graph of `(G, gen)` is `δ`-hyperbolic (in the slim-triangles sense:
every vertex on any side of any geodesic triangle lies within distance `δ` of the union of the
other two sides). -/
def IsDeltaHyperbolic {G S : Type*} [Group G] (gen : S → G) (δ : ℝ) : Prop :=
  ∀ (a b c : G) (α β γ : Word S),
    IsGeodesic gen b c α → IsGeodesic gen c a β → IsGeodesic gen a b γ →
    ∀ p ∈ walkVertices gen b α,
      ∃ q, (q ∈ walkVertices gen c β ∨ q ∈ walkVertices gen a γ) ∧
        (wordDist gen p q : ℝ) ≤ δ

theorem main :
    (∀ (G : Type) [Group G] (S : Type) (gen : S → G)
        (R : Finset (Word S × Word S)) (m : ℕ),
      IsDehnPresentation gen R m →
      IsDeltaHyperbolic gen (15 * (m : ℝ) ^ 2)) ∧
    (∃ (G : Type) (_ : Group G) (S : Type) (_ : Fintype S) (gen : S → G)
        (R : Finset (Word S × Word S)) (m : ℕ),
      IsDehnPresentation gen R m ∧
      ¬ IsDeltaHyperbolic gen ((m : ℝ) / 8)) := by
  sorry

end OMA.S_mo_218650
