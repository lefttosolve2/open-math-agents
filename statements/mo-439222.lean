import Mathlib.Topology.MetricSpace.Basic

/-!
# Is the face poset of a compact intersection of cylinders and half-spaces shellable?

Source: https://mathoverflow.net/questions/439222

Let the unit `n`-disk `D^n` carry its standard hemispherical stratification, inducing a product
stratification on each cylinder `D^n × [-1, 1]^(N - n)`. For a compact subset `X ⊆ [-1, 1]^N`
equal to the intersection of finitely many rectilinear unit cylinders centered at the origin (each
with `D^n` aligned with `n` distinct coordinate axes) and finitely many coordinate-order
half-spaces `{x | x_i ≥ x_j}` (cutting out chains `x_{i_1} ≥ x_{i_2} ≥ ...`), its nonempty faces
are the nonempty intersections of `X` with strata from the cylinders and dividing hyperplanes or
open complements from the half-spaces, ordered via `F₁ ≤ F₂` iff `F₁ ⊆ closure F₂`. Is the
resulting face poset always shellable?
-/

namespace OMA.S_mo_439222

/-- The open strata of the standard hemispherical stratification of the closed unit `n`-disk
`D^n ⊆ ℝ^n`: the open unit `n`-disk together with, for each `0 ≤ k < n`, two opposite open
`k`-dimensional hemispheres. -/
def diskStrata (n : ℕ) : Set (Set (Fin n → ℝ)) :=
  {{y : Fin n → ℝ | (∑ j : Fin n, y j ^ 2) < 1}} ∪
    {S | ∃ (k : Fin n) (pos : Bool),
      S = {y : Fin n → ℝ |
        (∑ j : Fin n, if j.val ≤ k.val then y j ^ 2 else 0) = 1 ∧
        (∀ j : Fin n, k.val < j.val → y j = 0) ∧
        (if pos then 0 < y k else y k < 0)}}

/-- The open strata of the closed interval `[-1, 1]`: its two endpoints and its open interior. -/
def intervalStrata : Set (Set ℝ) :=
  {{-1}, Set.Ioo (-1 : ℝ) 1, {1}}

/-- A rectilinear cylinder `D^n × [-1, 1]^(N - n)` in `[-1, 1]^N` of radius `1` centered at the
origin, with the disk factor `D^n` aligned with `n` distinct coordinate axes. -/
structure RectilinearCylinder (N : ℕ) where
  n : ℕ
  axes : Fin n ↪ Fin N

/-- The underlying subset of `ℝ^N` of a rectilinear unit cylinder. -/
def RectilinearCylinder.toSet {N : ℕ} (c : RectilinearCylinder N) : Set (Fin N → ℝ) :=
  {x | (∑ j : Fin c.n, x (c.axes j) ^ 2) ≤ 1 ∧
    ∀ i : Fin N, i ∉ Set.range c.axes → x i ∈ Set.Icc (-1 : ℝ) 1}

/-- The product stratification of a rectilinear cylinder `D^n × [-1, 1]^(N - n)` from the
hemispherical stratification of `D^n` and the standard stratification of `[-1, 1]`. -/
def RectilinearCylinder.strata {N : ℕ} (c : RectilinearCylinder N) : Set (Set (Fin N → ℝ)) :=
  {T | ∃ (S : Set (Fin c.n → ℝ)) (τ : Fin N → Set ℝ),
    S ∈ diskStrata c.n ∧
    (∀ i : Fin N, i ∉ Set.range c.axes → τ i ∈ intervalStrata) ∧
    T = {x | (fun j => x (c.axes j)) ∈ S ∧
      ∀ i : Fin N, i ∉ Set.range c.axes → x i ∈ τ i}}

/-- The dividing hyperplane `{x | x i = x j}` and strict open half-space `{x | x j < x i}` of a
coordinate-order half-space `{x | x j ≤ x i}`. -/
def halfSpaceStrata {N : ℕ} (i j : Fin N) : Set (Set (Fin N → ℝ)) :=
  {{x | x i = x j}, {x | x j < x i}}

/-- The compact convex subset `X ⊆ [-1, 1]^N` cut out from finitely many rectilinear unit cylinders
and finitely many coordinate-order half-spaces `{x | x p.2 ≤ x p.1}`. -/
def region (N : ℕ) (cyls : List (RectilinearCylinder N)) (hs : List (Fin N × Fin N)) :
    Set (Fin N → ℝ) :=
  {x | (∀ i : Fin N, x i ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ c ∈ cyls, x ∈ c.toSet) ∧
    (∀ p ∈ hs, x p.2 ≤ x p.1)}

/-- The set of nonempty faces (cells) of `X`: nonempty intersections of `X` with a choice of
stratum from each cylinder and either the dividing hyperplane or its open complement for each
half-space. -/
def faces (N : ℕ) (cyls : List (RectilinearCylinder N)) (hs : List (Fin N × Fin N)) :
    Set (Set (Fin N → ℝ)) :=
  {F | F.Nonempty ∧
    ∃ (sc : Fin cyls.length → Set (Fin N → ℝ)) (sh : Fin hs.length → Set (Fin N → ℝ)),
      (∀ a : Fin cyls.length, sc a ∈ (cyls.get a).strata) ∧
      (∀ b : Fin hs.length, sh b ∈ halfSpaceStrata (hs.get b).1 (hs.get b).2) ∧
      F = {x ∈ region N cyls hs |
        (∀ a : Fin cyls.length, x ∈ sc a) ∧ (∀ b : Fin hs.length, x ∈ sh b)}}

/-- Incidence order on faces: `F₁ ≤ F₂` iff `F₁ ⊆ closure F₂`. -/
def faceLE {N : ℕ} (F₁ F₂ : Set (Fin N → ℝ)) : Prop :=
  F₁ ⊆ closure F₂

/-- A nonempty finite chain in a collection of faces `P` under `faceLE`. -/
def IsFaceChain {N : ℕ} (P : Set (Set (Fin N → ℝ))) (C : Finset (Set (Fin N → ℝ))) : Prop :=
  C.Nonempty ∧ (↑C : Set (Set (Fin N → ℝ))) ⊆ P ∧
    ∀ F₁ ∈ C, ∀ F₂ ∈ C, faceLE F₁ F₂ ∨ faceLE F₂ F₁

/-- An inclusion-maximal finite chain in `P` (a facet of the order complex of `P`). -/
def IsMaxFaceChain {N : ℕ} (P : Set (Set (Fin N → ℝ))) (C : Finset (Set (Fin N → ℝ))) : Prop :=
  IsFaceChain P C ∧
    ∀ D : Finset (Set (Fin N → ℝ)), IsFaceChain P D → C ⊆ D → C = D

/-- Shellability of the face poset `P` (shellability of its order complex): the maximal chains of
`P` have a linear ordering in which each maximal chain after the first meets the union of the
preceding maximal chains in a pure subcomplex of codimension `1`. -/
def IsShellableFacePoset {N : ℕ} (P : Set (Set (Fin N → ℝ))) : Prop :=
  ∃ (m : ℕ) (order : Fin m → Finset (Set (Fin N → ℝ))),
    (∀ k : Fin m, IsMaxFaceChain P (order k)) ∧
    Function.Injective order ∧
    (∀ C : Finset (Set (Fin N → ℝ)), IsMaxFaceChain P C → ∃ k : Fin m, order k = C) ∧
    ∀ j k : Fin m, j < k →
      ∃ i : Fin m, i < k ∧
        order j ∩ order k ⊆ order i ∩ order k ∧
        (order i ∩ order k).card + 1 = (order k).card

/-- Is the face poset of every nonempty compact intersection `X ⊆ [-1, 1]^N` of finitely many
hemispherically stratified rectilinear unit cylinders and coordinate-order half-spaces
shellable? -/
theorem main :
    ∀ (N : ℕ) (cyls : List (RectilinearCylinder N)) (hs : List (Fin N × Fin N)),
      (∀ p ∈ hs, p.1 ≠ p.2) →
      (region N cyls hs).Nonempty →
      IsShellableFacePoset (faces N cyls hs) := by
  sorry

end OMA.S_mo_439222
