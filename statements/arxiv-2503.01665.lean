import Mathlib

/-!
# The matching characterization of bases for volume rigidity

Source: https://arxiv.org/abs/2503.01665
Authors: Alan Lew, Eran Nevo, Yuval Peled, and Orit E. Raz
Credit: @marcusbuffett

Conjecture 10, in the equivalent matching formulation immediately preceding it
in §4. At the stated number of facets, k-volume rigidity is equivalent to a
matching to an independent set of edges of the generic d-rigidity matroid.
Faces are listed once each, with their vertices in increasing order. The
downward closure of the listed faces, along with the vertices, is the complex.

The volume derivative is that of the Gram determinant, omitting the nonzero
constant 1/(k!)². The entries of the derivative of the Gram matrix use
polarization of the squared lengths. The ordinary rigidity rows omit a factor
of 2. Generic ranks of these polynomial matrices equal their maximal ranks.
For the motion criterion we can take the realization in affine general
position, since this is a nonempty Zariski-open restriction and the only
trivial infinitesimal motions are the infinitesimal Euclidean isometries.
-/

open scoped BigOperators Matrix

namespace OMA.S_arxiv_2503_01665

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev Placement (n d : ℕ) := Fin n → Point d
abbrev Face (n k : ℕ) := Fin (k + 1) → Fin n
abbrev Row (n d : ℕ) := Placement n d →ₗ[ℝ] ℝ

def coordinateRow {n d : ℕ} (i : Fin n) (c : Fin d) : Row n d where
  toFun w := w i c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def barRow {n d : ℕ} (p : Placement n d) (i j : Fin n) : Row n d :=
  ∑ c, (p i c - p j c) • (coordinateRow i c - coordinateRow j c)

noncomputable def gram {n d k : ℕ} (p : Placement n d) (f : Face n k) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun i j => ∑ c, (p (f i.succ) c - p (f 0) c) * (p (f j.succ) c - p (f 0) c)

noncomputable def volumeRow {n d k : ℕ} (p : Placement n d) (f : Face n k) : Row n d :=
  ∑ i, ∑ j, (gram p f).adjugate j i •
    (barRow p (f 0) (f i.succ) + barRow p (f 0) (f j.succ) -
      barRow p (f i.succ) (f j.succ))

def generalPosition {n d : ℕ} (p : Placement n d) : Prop :=
  Function.Injective p ∧
    ∀ (s : Fin (d + 1) ↪ Fin n) (a : Point d) (M : Matrix (Fin d) (Fin d) ℝ),
      (∀ i, a + M *ᵥ p (s i) = 0) → a = 0 ∧ M = 0

def isRigidMotion {n d : ℕ} (p w : Placement n d) : Prop :=
  ∃ (a : Point d) (M : Matrix (Fin d) (Fin d) ℝ),
    M.transpose = -M ∧ ∀ i, w i = a + M *ᵥ p i

def volumeRigid {n d k m : ℕ} (faces : Fin m → Face n k) : Prop :=
  ∃ p : Placement n d, generalPosition p ∧
    ∀ w : Placement n d, (∀ i, volumeRow p (faces i) w = 0) → isRigidMotion p w

def matchedBasis {n d k m : ℕ} (faces : Fin m → Face n k) : Prop :=
  ∃ (e : Fin m → Fin n × Fin n) (p : Placement n d),
    Function.Injective e ∧
    (∀ i, (e i).1 < (e i).2 ∧ (∃ u, faces i u = (e i).1) ∧
      (∃ v, faces i v = (e i).2)) ∧
    LinearIndependent ℝ (fun i => barRow p (e i).1 (e i).2)

theorem main : ∀ (n d k m : ℕ) (faces : Fin m → Face n k),
    3 ≤ d → 1 ≤ k → k ≤ d - 1 → d + 2 ≤ n →
    (∀ i, StrictMono (faces i)) → Function.Injective faces →
    m = d * n - (d + 1).choose 2 →
    (volumeRigid (d := d) faces ↔ matchedBasis (d := d) faces) := by sorry

end OMA.S_arxiv_2503_01665
