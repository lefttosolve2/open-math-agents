import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Logic.Relation
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Bimodule Ext for Dynkin path algebras
Source: https://mathoverflow.net/questions/372270
Credit: @titxue

The source asks two questions about the same orbit, for a connected Dynkin
quiver. A right module over the source's opposite enveloping algebra is a
left module over the enveloping algebra used below. The diagonal action of
a tensor on x is left multiplication by its first factor and right
multiplication by the unop of its second factor.
-/

namespace OMA.S_mo_372270

/-- The unoriented graph, up to vertex relabelling. In types D and E the last vertex
is the extra leaf on the indicated chain vertex. -/
inductive Diagram where
  | A (n : ℕ) (hn : 1 ≤ n)
  | D (n : ℕ) (hn : 4 ≤ n)
  | E (n : ℕ) (hn : n = 6 ∨ n = 7 ∨ n = 8)

def size : Diagram → ℕ
  | .A n _ | .D n _ | .E n _ => n

def listedEdge (d : Diagram) (i j : ℕ) : Prop :=
  match d with
  | .A _ _ => j = i+1
  | .D n _ => (j = i+1 ∧ j < n-1) ∨ (i = n-3 ∧ j = n-1)
  | .E n _ => (j = i+1 ∧ j < n-1) ∨ (i = 2 ∧ j = n-1)

abbrev Vertex (d : Diagram) := Fin (size d)

def Orients (d : Diagram) (ar : Vertex d → Vertex d → Prop) : Prop :=
  (∀ i j, (ar i j ∨ ar j i) ↔ listedEdge d i.val j.val ∨ listedEdge d j.val i.val) ∧
    ∀ i j, ar i j → ¬ ar j i

/-- There is at most one directed path between two vertices in any orientation of
an ADE tree. Its matrix unit has row the source and column the target. Multiplying
two such units concatenates paths when the endpoints match and gives zero otherwise. -/
def pathAlgebra (k : Type) [Field k] (d : Diagram) (ar : Vertex d → Vertex d → Prop) :
    Subalgebra k (Matrix (Vertex d) (Vertex d) k) where
  carrier := {m | ∀ i j, ¬ Relation.ReflTransGen ar i j → m i j = 0}
  add_mem' := by
    intro x y hx hy i j h
    simp [Matrix.add_apply, hx i j h, hy i j h]
  mul_mem' := by
    intro x y hx hy i j h
    classical
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : Relation.ReflTransGen ar i t
    · rw [hy t j (fun hj ↦ h (ht.trans hj)), mul_zero]
    · rw [hx i t ht, zero_mul]
  algebraMap_mem' := by
    intro c i j h
    have hne : i ≠ j := fun e ↦ h (e ▸ Relation.ReflTransGen.refl)
    simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal, hne]



open CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct ModuleCat.Algebra

noncomputable section

abbrev Enveloping (k A : Type) [Field k] [Ring A] [Algebra k A] :=
  A ⊗[k] Aᵐᵒᵖ

section ExtDual

variable {C : Type} [Ring C]

local instance : HasExt.{0} (ModuleCat.{0} C) := hasExt_of_enoughProjectives.{0} _

/-- Ext into the regular left module, in universe zero. -/
abbrev RegularExt (M : ModuleCat.{0} C) (n : ℕ) :=
  Ext.{0} M (ModuleCat.of C C) n

/-- Least nonzero Ext degree. The natural-number infimum of the empty set is zero. -/
def grade (M : ModuleCat.{0} C) : ℕ :=
  sInf {n : ℕ | Nontrivial (RegularExt M n)}

/-- Right multiplication on the regular left module. -/
def rightMul (c : C) : ModuleCat.of C C ⟶ ModuleCat.of C C :=
  ModuleCat.ofHom (RingEquiv.moduleEndSelf C (MulOpposite.op c))

variable (k : Type) [Field k] [Algebra k C] (M : ModuleCat.{0} C) (n : ℕ)

/-- The right action of c on Ext, by covariant postcomposition. -/
def extRightMul (c : C) : Module.End k (RegularExt M n) :=
  (Ext.mk₀ (rightMul c)).postcompOfLinear k M (add_zero n)

/-- The left action on the dual is given by (c • φ)(x) = φ(x · c). -/
abbrev dualExtModule : Module C (Module.Dual k (RegularExt M n)) := by
  have eval (c : C) (x : RegularExt M n) :
      extRightMul k M n c x = x.comp (Ext.mk₀ (rightMul c)) (add_zero n) := rfl
  exact
    { smul c φ := φ.comp (extRightMul k M n c)
      one_smul φ := by
        ext x
        change φ (extRightMul k M n 1 x) = φ x
        have h : rightMul (1 : C) = 𝟙 _ := ModuleCat.hom_ext (LinearMap.ext mul_one)
        simp [eval, h]
      mul_smul a b φ := by
        ext x
        change φ (extRightMul k M n (a * b) x) = φ (extRightMul k M n b (extRightMul k M n a x))
        have h : rightMul (a * b) = rightMul a ≫ rightMul b :=
          ModuleCat.hom_ext (LinearMap.ext fun y ↦ (mul_assoc y a b).symm)
        simp only [eval, Ext.comp_assoc_of_third_deg_zero,
          Ext.mk₀_comp_mk₀, h]
      smul_zero _ := rfl
      smul_add _ _ _ := rfl
      add_smul a b φ := by
        ext x
        change φ (extRightMul k M n (a + b) x) = φ (extRightMul k M n a x) + φ (extRightMul k M n b x)
        have h : rightMul (a + b) = rightMul a + rightMul b :=
          ModuleCat.hom_ext (LinearMap.ext fun y ↦ mul_add y a b)
        simp [eval, h, Ext.mk₀_add]
      zero_smul φ := by
        ext x
        change φ (extRightMul k M n 0 x) = 0
        have h : rightMul (0 : C) = 0 := ModuleCat.hom_ext (LinearMap.ext mul_zero)
        simp [eval, h] }

/-- The bundled field dual of Ext in a specified degree, with its left C-action. -/
def dualExt (M : ModuleCat.{0} C) (n : ℕ) : ModuleCat.{0} C :=
  letI := dualExtModule k M n
  ModuleCat.of C (Module.Dual k (RegularExt M n))

end ExtDual

/-- The object operator W on bimodules, evaluated at the grade of its input. -/
def W (k A : Type) [Field k] [Ring A] [Algebra k A] :
    ModuleCat.{0} (Enveloping k A) → ModuleCat.{0} (Enveloping k A) :=
  fun M ↦ dualExt k M (grade M)

end

noncomputable def diagonal (k A : Type) [Field k] [Ring A] [Algebra k A] :
    ModuleCat.{0} (Enveloping k A) :=
  letI := instModuleTensorProductMop k A
  ModuleCat.of (Enveloping k A) A

noncomputable def orbit (k A : Type) [Field k] [Ring A] [Algebra k A] (i : ℕ) :
    ModuleCat.{0} (Enveloping k A) :=
  (W k A)^[i] (diagonal k A)

/-- Eventual periodicity, and the stronger return of the first iterate. -/
theorem main : ∀ (k : Type) [Field k] (d : Diagram) (ar : Vertex d → Vertex d → Prop),
    Orients d ar →
    let A := ↥(pathAlgebra k d ar)
    (∃ l m : ℕ, 1 ≤ m ∧ Nonempty (orbit k A l ≅ orbit k A (l + m))) ∧
    (∃ m : ℕ, 2 ≤ m ∧ Nonempty (orbit k A 1 ≅ orbit k A m)) := by
  sorry

end OMA.S_mo_372270
