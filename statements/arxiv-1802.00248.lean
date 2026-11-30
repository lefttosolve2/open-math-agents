import Mathlib

/-!
# Decomposable (4, 7) solutions in eleven-dimensional supergravity

Source: https://arxiv.org/abs/1802.00248v1
Credit: @marcusbuffett

The existence question for Type IIIβ in Sections 4 and 5 is expressed in
invariant coordinates on the compact homogeneous space `Sp(2) / Sp(1)`
from Table 2. Here `Sp(2)` is the quaternionic unitary group and the
isotropy subgroup is the lower-right copy of `Sp(1)`. The isotropy fixes
the upper-left imaginary quaternion and acts on the off-diagonal
quaternion by right multiplication. Thus infinitesimal invariance is
sufficient, since the isotropy group is connected.

The Maxwell, closure and Einstein equations are (2.4), (2.5) and (2.8).
The remaining Lorentzian factor can have any specified negative Einstein
constant by rescaling anti-de Sitter space. Its Einstein constant here
is the one determined by Proposition 2.8.
-/

open scoped BigOperators Quaternion Matrix

namespace OMA.S_arxiv_1802_00248

abbrev Tangent := Fin 7
abbrev Isotropy := Fin 3
abbrev Basis := Tangent ⊕ Isotropy

def unitQuaternion (a : Fin 4) : ℍ[ℤ] :=
  ⟨if a = 0 then 1 else 0, if a = 1 then 1 else 0,
    if a = 2 then 1 else 0, if a = 3 then 1 else 0⟩

def quaternionComponent (a : Fin 4) (q : ℍ[ℤ]) : ℤ :=
  ![q.re, q.imI, q.imJ, q.imK] a

/-- Basis of skew-Hermitian quaternionic matrices, with the isotropy summand last. -/
def basisMatrix : Basis → Matrix (Fin 2) (Fin 2) ℍ[ℤ]
  | .inl i =>
    if h : i.val < 3 then
      !![unitQuaternion ⟨i.val + 1, by omega⟩, 0; 0, 0]
    else
      let q := unitQuaternion ⟨i.val - 3, by omega⟩
      !![0, q; -(star q), 0]
  | .inr i => !![0, 0; 0, unitQuaternion ⟨i.val + 1, by omega⟩]

def basisComponent (A : Matrix (Fin 2) (Fin 2) ℍ[ℤ]) : Basis → ℤ
  | .inl i =>
    if h : i.val < 3 then quaternionComponent ⟨i.val + 1, by omega⟩ (A 0 0)
    else quaternionComponent ⟨i.val - 3, by omega⟩ (A 0 1)
  | .inr i => quaternionComponent ⟨i.val + 1, by omega⟩ (A 1 1)

def bracket (a b c : Basis) : ℤ :=
  basisComponent (basisMatrix a * basisMatrix b - basisMatrix b * basisMatrix a) c

def tangentBracket (i j k : Tangent) : ℤ := bracket (.inl i) (.inl j) (.inl k)

def isotropyAction (h : Isotropy) (i j : Tangent) : ℤ :=
  bracket (.inr h) (.inl i) (.inl j)

def metricMatrix {K : Type*} [Zero K] (g : Tangent → K) (i j : Tangent) : K :=
  if i = j then g i else 0

/-- The invariant Levi-Civita connection from the reductive Koszul formula. -/
def connection {K : Type*} [Field K] (g : Tangent → K) (i j k : Tangent) : K :=
  ((tangentBracket i j k : K) * g k - (tangentBracket j k i : K) * g i +
    (tangentBracket k i j : K) * g j) / (2 * g k)

/-- Trace of the homogeneous curvature operator. The last sum is the isotropy term. -/
def ricci {K : Type*} [Field K] (g : Tangent → K) (i j : Tangent) : K :=
  ∑ k, ((∑ l, (connection g i j l * connection g k l k -
      connection g k j l * connection g i l k -
      (tangentBracket k i l : K) * connection g l j k)) -
    ∑ h : Isotropy, (bracket (.inl k) (.inl i) (.inr h) : K) *
      (isotropyAction h j k : K))

/-- The increasing basis tuples, in correspondence with subsets of the coframe. -/
def tupleSet (n : ℕ) : Finset (Fin n → Tangent) :=
  (((List.finRange 7).sublistsLen n).map fun u i => u[i.val]?.getD 0).toFinset

def sign {K : Type*} [Ring K] (u : List Tangent) : K :=
  if u.Nodup then (-1 : K) ^ (u.flatMap fun a => (u.takeWhile (· != a)).filter (a < ·)).length
  else 0

abbrev Form (K : Type*) (n : ℕ) := (Fin n → Tangent) → K

def insertIndex (i : Tangent) : List Tangent → List Tangent
  | [] => [i]
  | j :: js => if i ≤ j then i :: j :: js else j :: insertIndex i js

/-- Extend the coefficients in the increasing basis by alternation. -/
def alternating {K : Type*} [Ring K] {n : ℕ} (p : Form K n) : Form K n :=
  fun u =>
    let sorted := (List.ofFn u).foldr insertIndex []
    sign (List.ofFn u) * p (fun i => sorted[i.val]?.getD 0)

/-- Exterior derivative of an invariant form on the reductive tangent summand. -/
def exterior {K : Type*} [Field K] {n : ℕ} (p : Form K n) : Form K (n + 1) :=
  fun u =>
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      if i < j then
        ∑ k : Tangent, (-1 : K) ^ (i.val + j.val) * (tangentBracket (u i) (u j) k : K) *
          p (fun l => ((k :: ((List.finRange (n + 1)).filter
            (fun m => m != i && m != j)).map u)[l.val]?).getD 0)
      else 0

/-- The Hodge star in an orthogonal coframe uses the complementary indices. -/
def hodge {K : Type*} [Field K] (g : Tangent → K) (volume : K) (p : Form K 3) : Form K 4 :=
  fun u =>
    let remaining := (List.finRange 7).filter (fun i => i ∉ List.ofFn u)
    let v : Fin 3 → Tangent := fun i => remaining[i.val]?.getD 0
    volume * (sign (List.ofFn v ++ List.ofFn u) * p v / (∏ i, g (v i)))

def formNormSq {K : Type*} [Field K] (g : Tangent → K) (p : Form K 3) : K :=
  ∑ u ∈ tupleSet 3, p u ^ 2 / (∏ l, g (u l))

def contractionPairing {K : Type*} [Field K] (g : Tangent → K) (p : Form K 3)
    (i j : Tangent) : K :=
  ∑ u ∈ tupleSet 2, p ![i, u 0, u 1] * p ![j, u 0, u 1] / (g (u 0) * g (u 1))

def preservesMetric {K : Type*} [Field K] (g : Tangent → K)
    (h : Isotropy) (i j : Tangent) : K :=
  (isotropyAction h i j : K) * g j + (isotropyAction h j i : K) * g i

def preservesForm {K : Type*} [Field K] (p : Form K 3)
    (h : Isotropy) (u : Fin 3 → Tangent) : K :=
  ∑ k, ((isotropyAction h (u 0) k : K) * p ![k, u 1, u 2] +
    (isotropyAction h (u 1) k : K) * p ![u 0, k, u 2] +
    (isotropyAction h (u 2) k : K) * p ![u 0, u 1, k])

/-- Formula (3.1), expressed in the zero-based coframe. -/
def genericModel : Form ℝ 3 := alternating fun u =>
  if u = ![0, 1, 6] ∨ u = ![2, 3, 6] ∨ u = ![4, 5, 6] ∨ u = ![0, 2, 4] then 1
  else if u = ![1, 3, 4] ∨ u = ![0, 3, 5] ∨ u = ![1, 2, 5] then -1 else 0

/-- The compact G₂ orbit in Definition 3.1, using change of coframe. -/
def IsGeneric (p : Form ℝ 3) : Prop :=
  ∃ A : (Tangent → ℝ) ≃ₗ[ℝ] (Tangent → ℝ),
    ∀ (u v w : Tangent → ℝ),
      (∑ i, ∑ j, ∑ k, p ![i, j, k] * u i * v j * w k) =
        ∑ i, ∑ j, ∑ k, genericModel ![i, j, k] * (A u) i * (A v) j * (A w) k

/-- Existence of a compact homogeneous Type IIIβ background, with the
seven-dimensional factor realized by the quaternionic Hopf sphere. -/
theorem main :
    ∃ (g : Tangent → ℝ) (volume f : ℝ) (p : Form ℝ 3),
      (∀ i, 0 < g i) ∧ 0 < volume ∧ volume ^ 2 = ∏ i, g i ∧ f ≠ 0 ∧
      p ≠ 0 ∧ alternating p = p ∧ ¬ IsGeneric p ∧
      (∀ h i j, preservesMetric g h i j = 0) ∧
      (∀ h u, u ∈ tupleSet 3 → preservesForm p h u = 0) ∧
      (∀ u, u ∈ tupleSet 4 → exterior p u = f * hodge g volume p u) ∧
      (∀ u, u ∈ tupleSet 5 → exterior (hodge g volume p) u = 0) ∧
      (∀ i j, ricci g i j =
        (f ^ 2 + 2 * formNormSq g p) / 6 * metricMatrix g i j -
          contractionPairing g p i j / 2) := by
  sorry

end OMA.S_arxiv_1802_00248
