import Mathlib

/-!
# Recognizing secondary fans from their cones

Source: https://mathoverflow.net/questions/199579 (Camilo Sarmiento)
Credit: @asternberg

The question asks for a characterization of secondary fans when the input
is given by inequalities. We give two criteria. The first is in the given
height coordinates. The second, for the pointed part, permits a linear
identification of the quotient with the input space. Here k is the dimension
of the polytope (d−1 in the question) and n is the number of vertices.

Supply the closed cones of the input fan, each by a finite set of homogeneous
weak linear inequalities. Two vectors are in the same relatively open cone
iff they lie in the same closed cones. Thus the incidence relation determines
the fan. The secondary fan is specified by its defining equivalence of heights
giving the same regular subdivision. Its cells are projected lower faces,
encoded by the vertex labels where an affine minorant attains the heights.
The empty cell is harmless. We use the dual of real k-space as the point
space, so an affine form evaluates as c + pᵢ(z). The conditions on the
points say they affinely span and all n labels are distinct exposed vertices.

In height coordinates take the simultaneous kernel of the input inequalities.
The test uses this single space. For a pointed fan take one representative
per ray, add zero, and try the finitely many assignments of these vectors
to the n labels. For each assignment test rank, positive dependences and
whether the relatively open positive spans on complementary labels induce
the input partition. These comparisons involve just polyhedral cones. No
point configuration or unknown change of basis appears in the tests.
-/

namespace OMA.S_mo_199579

abbrev V (n : ℕ) := Fin n → ℝ
abbrev Points (n k : ℕ) := Fin n → Module.Dual ℝ (V k)
abbrev Fan (m : ℕ) := Finset (Finset (Module.Dual ℝ (V m)))

noncomputable def evalForm {n k : ℕ} (p : Points n k) (a : ℝ × V k) :
    V n := fun i => a.1 + p i a.2

def supportOff {n : ℕ} (A : Finset (Fin n)) (x : V n) : Prop :=
  ∀ i, (i ∈ A → x i = 0) ∧ (i ∉ A → 0 < x i)

def vertices {n k : ℕ} (p : Points n k) : Prop :=
  Function.Injective (evalForm p) ∧
  ∀ i, ∃ a, supportOff {i} (evalForm p a)

def lower {n k : ℕ} (p : Points n k) (h : V n) (A : Finset (Fin n)) : Prop :=
  ∃ a, supportOff A (h - evalForm p a)

def same {m : ℕ} (F : Fan m) (x y : V m) : Prop :=
  ∀ C ∈ F, (∀ l ∈ C, 0 ≤ l x) ↔ (∀ l ∈ C, 0 ≤ l y)

def secondary {m n : ℕ} (k : ℕ) (F : Fan m) (q : V n →ₗ[ℝ] V m) : Prop :=
  ∃ p : Points n k, vertices p ∧ ∀ h g : V n,
    same F (q h) (q g) ↔ ∀ A, lower p h A ↔ lower p g A

noncomputable def common {n : ℕ} (F : Fan n) : Submodule ℝ (V n) :=
  ⨅ C ∈ F, ⨅ l ∈ C, LinearMap.ker l

def translate {n : ℕ} (W : Submodule ℝ (V n)) (h : V n) (A : Finset (Fin n)) : Prop :=
  ∃ x ∈ W, supportOff A (h - x)

def heightTest {n : ℕ} (k : ℕ) (F : Fan n) : Prop :=
  let W := common F
  Module.finrank ℝ W = k + 1 ∧ (fun _ => (1 : ℝ)) ∈ W ∧
  (∀ i, ∃ x ∈ W, supportOff {i} x) ∧
  ∀ h g, same F h g ↔ ∀ A, translate W h A ↔ translate W g A

def pointed {m : ℕ} (F : Fan m) : Prop := ∀ x, same F x 0 → x = 0

def ray {m : ℕ} (F : Fan m) (x : V m) : Prop :=
  x ≠ 0 ∧ ∀ y, same F x y → ∃ c : ℝ, 0 < c ∧ y = c • x

def representsRays {m : ℕ} (F : Fan m) (S : Finset (V m)) : Prop :=
  (∀ x ∈ S, ray F x) ∧ ∀ x, ray F x → ∃ y ∈ S, same F x y

noncomputable def columns {m n : ℕ} (c : Fin n → V m) : V n →ₗ[ℝ] V m where
  toFun w := ∑ i, w i • c i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' t x := by simp [Finset.smul_sum,smul_smul]

def cone {m n : ℕ} (q : V n →ₗ[ℝ] V m) (A : Finset (Fin n)) (y : V m) : Prop :=
  ∃ w, supportOff A w ∧ q w = y

def passes {m n : ℕ} (F : Fan m) (q : V n →ₗ[ℝ] V m) : Prop :=
  Function.Surjective q ∧ cone q ∅ 0 ∧ (∀ i, cone q {i} 0) ∧
    ∀ y z, same F y z ↔ ∀ A, cone q A y ↔ cone q A z

def fromList {m : ℕ} (n : ℕ) (F : Fan m) (S : Finset (V m)) : Prop :=
  ∃ c : Fin n → V m, (∀ i, c i = 0 ∨ c i ∈ S) ∧ passes F (columns c)

theorem main :
    ∀ n k : ℕ, 0 < n →
    (∀ F : Fan n, secondary k F (LinearMap.id : V n →ₗ[ℝ] V n) ↔ heightTest k F) ∧
    ∀ (m : ℕ) (F : Fan m), pointed F →
      (∃ S, representsRays F S) ∧
      ∀ S, representsRays F S →
        ((∃ q : V n →ₗ[ℝ] V m, Function.Surjective q ∧ secondary k F q) ↔
          n = m + k + 1 ∧ fromList n F S) := by
  sorry

end OMA.S_mo_199579
