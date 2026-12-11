import Mathlib

/-!
# A nonmaximal stabilizer in a complex special orthogonal group

Source: https://mathoverflow.net/questions/370088

Use the split nondegenerate symmetric form in dimension four. Its quadratic
form is half its diagonal evaluation, so preserving the two forms is
equivalent by polarization over the complex numbers. The stabilizer of a
linear subspace is expressed by setwise preservation, which for an
invertible linear map in finite dimension is equivalent to preservation by
inclusion. The group topology is the subspace topology of the affine
Zariski topology on matrix entries.

For the question about the adjoint representation, use the first-order
matrix equations for the Lie algebras. The stabilizer of the radical line
gives an intermediate Lie algebra and hence a proper nonzero invariant
subspace in the adjoint quotient. This also tests any invariant complement
when one exists.
-/

namespace OMA.S_mo_370088

open Matrix

abbrev V := Fin 4 → ℂ
abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ
abbrev SL := Matrix.SpecialLinearGroup (Fin 4) ℂ

def form (x y : V) : ℂ :=
  x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0

def act (g : SL) (v : V) : V := (g : Mat) *ᵥ v

def specialOrthogonal : Subgroup SL where
  carrier := {g | ∀ x y, form (act g x) (act g y) = form x y}
  one_mem' := by simp [act]
  mul_mem' := by
    intro g h hg hh x y
    change (∀ x y, form (act g x) (act g y) = form x y) at hg
    change (∀ x y, form (act h x) (act h y) = form x y) at hh
    simpa only [act, ← Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul] using
      (hg (act h x) (act h y)).trans (hh x y)
  inv_mem' := by
    intro g hg x y
    change (∀ x y, form (act g x) (act g y) = form x y) at hg
    have cancel (v : V) : act g (act g⁻¹ v) = v := by
      simp only [act, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
        mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    simpa only [cancel] using (hg (act g⁻¹ x) (act g⁻¹ y)).symm

def stabilizer (L : Submodule ℂ V) : Subgroup SL where
  carrier := {g | g ∈ specialOrthogonal ∧ ∀ v, act g v ∈ L ↔ v ∈ L}
  one_mem' := ⟨specialOrthogonal.one_mem, by simp [act]⟩
  mul_mem' := by
    intro g h hg hh
    exact ⟨specialOrthogonal.mul_mem hg.1 hh.1, fun v => by
      simpa only [act, ← Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul] using
        (hg.2 (act h v)).trans (hh.2 v)⟩
  inv_mem' := by
    intro g hg
    exact ⟨specialOrthogonal.inv_mem hg.1, fun v => by
      have cancel : act g (act g⁻¹ v) = v := by
        simp only [act, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
        mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
      simpa only [cancel] using (hg.2 (act g⁻¹ v)).symm⟩

abbrev zariski : TopologicalSpace Mat :=
  TopologicalSpace.generateFrom
    {U | ∃ p : MvPolynomial (Fin 4 × Fin 4) ℂ,
      U = {A | MvPolynomial.eval (fun ij => A ij.1 ij.2) p ≠ 0}}

/-- The orthogonal Lie algebra in its matrix realization. Evaluating
preservation of the form at `1 + ε X`, with `ε² = 0`, gives the skew condition.
For a nondegenerate symmetric form in characteristic zero this also forces
trace zero, the first-order determinant-one condition. -/
def orthogonalLie : Submodule ℂ Mat where
  carrier := {X | ∀ x y, form (X *ᵥ x) y + form x (X *ᵥ y) = 0}
  zero_mem' := by
    intro x y
    simp [form]
  add_mem' := by
    intro X Y hX hY x y
    rw [Matrix.add_mulVec, Matrix.add_mulVec]
    simp only [form, Pi.add_apply, add_mul, mul_add] at hX hY ⊢
    linear_combination hX x y + hY x y
  smul_mem' := by
    intro a X hX x y
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec]
    simp only [form, Pi.smul_apply, smul_eq_mul] at hX ⊢
    linear_combination a * hX x y

/-- The Lie algebra of a subspace stabilizer, viewed inside the orthogonal
Lie algebra. Preservation of the subspace by `1 + ε X` is equivalent to
preservation by the coefficient `X`. -/
def stabilizerLie (L : Submodule ℂ V) : Submodule ℂ orthogonalLie where
  carrier := {X | ∀ x ∈ L, (X : Mat) *ᵥ x ∈ L}
  zero_mem' := by
    intro x _
    simp
  add_mem' := by
    intro X Y hX hY x hx
    change ((X : Mat) + (Y : Mat)) *ᵥ x ∈ L
    rw [Matrix.add_mulVec]
    exact L.add_mem (hX x hx) (hY x hx)
  smul_mem' := by
    intro a X hX x hx
    change (a • (X : Mat)) *ᵥ x ∈ L
    rw [Matrix.smul_mulVec]
    exact L.smul_mem a (hX x hx)

/-- Conjugation by a special orthogonal matrix, restricted to its Lie algebra. -/
def orthogonalAdjoint (g : specialOrthogonal) : Module.End ℂ orthogonalLie where
  toFun X := ⟨(g.val : Mat) * (X : Mat) * ((g.val⁻¹ : SL) : Mat), by
    intro x y
    have cancel (v : V) : act g.val (act g.val⁻¹ v) = v := by
      simp only [act, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul,
        mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    have hx := g.property ((X : Mat) *ᵥ act g.val⁻¹ x) (act g.val⁻¹ y)
    have hy := g.property (act g.val⁻¹ x) ((X : Mat) *ᵥ act g.val⁻¹ y)
    rw [cancel] at hx hy
    simp only [← Matrix.mulVec_mulVec]
    change form (act g.val ((X : Mat) *ᵥ act g.val⁻¹ x)) y +
      form x (act g.val ((X : Mat) *ᵥ act g.val⁻¹ y)) = 0
    rw [hx, hy]
    exact X.property (act g.val⁻¹ x) (act g.val⁻¹ y)⟩
  map_add' := by
    intro X Y
    apply Subtype.ext
    change (g.val : Mat) * ((X : Mat) + (Y : Mat)) * ((g.val⁻¹ : SL) : Mat) =
      (g.val : Mat) * (X : Mat) * ((g.val⁻¹ : SL) : Mat) +
        (g.val : Mat) * (Y : Mat) * ((g.val⁻¹ : SL) : Mat)
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by
    intro a X
    apply Subtype.ext
    change (g.val : Mat) * (a • (X : Mat)) * ((g.val⁻¹ : SL) : Mat) =
      a • ((g.val : Mat) * (X : Mat) * ((g.val⁻¹ : SL) : Mat))
    rw [Matrix.mul_smul, Matrix.smul_mul]

def stabilizerAdjoint (L : Submodule ℂ V) (g : stabilizer L) : Module.End ℂ orthogonalLie :=
  orthogonalAdjoint ⟨g.val, g.property.1⟩

/-- The induced adjoint representation on the vector-space quotient by the stabilizer
Lie algebra. The construction uses invariance under the entire stabilizer. -/
def quotientAdjoint (L : Submodule ℂ V) :
    stabilizer L →* Module.End ℂ (orthogonalLie ⧸ stabilizerLie L) where
  toFun g := (stabilizerLie L).mapQ (stabilizerLie L) (stabilizerAdjoint L g) (by
    intro X hX x hx
    change (((g.val : Mat) * (X : Mat)) * ((g.val⁻¹ : SL) : Mat)) *ᵥ x ∈ L
    simp only [← Matrix.mulVec_mulVec]
    have hpre := (((stabilizer L).inv_mem g.property).2 x).2 hx
    exact (g.property.2 ((X : Mat) *ᵥ act g.val⁻¹ x)).2 (hX _ hpre))
  map_one' := by
    apply LinearMap.ext
    intro q
    obtain ⟨X, rfl⟩ := (stabilizerLie L).mkQ_surjective q
    change (stabilizerLie L).mkQ (stabilizerAdjoint L 1 X) = (stabilizerLie L).mkQ X
    congr 1
    apply Subtype.ext
    change ((1 : SL) : Mat) * (X : Mat) * (((1 : SL)⁻¹ : SL) : Mat) = (X : Mat)
    simp [Matrix.SpecialLinearGroup.coe_one]
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro q
    obtain ⟨X, rfl⟩ := (stabilizerLie L).mkQ_surjective q
    change (stabilizerLie L).mkQ (stabilizerAdjoint L (g * h) X) =
      (stabilizerLie L).mkQ (stabilizerAdjoint L g (stabilizerAdjoint L h X))
    congr 1
    apply Subtype.ext
    change (((g.val * h.val : SL) : Mat) * (X : Mat) *
      (((g.val * h.val : SL)⁻¹ : SL) : Mat)) =
        (g.val : Mat) * ((h.val : Mat) * (X : Mat) * ((h.val⁻¹ : SL) : Mat)) *
          ((g.val⁻¹ : SL) : Mat)
    simp only [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, mul_assoc]

theorem main :
    (∀ x : V, (∀ y : V, form x y = 0) → x = 0) ∧
    (∀ X : orthogonalLie, (X : Mat).trace = 0) ∧
    ∃ L R : Submodule ℂ V, L ≠ ⊥ ∧ L ≠ ⊤ ∧
      stabilizer L < stabilizer R ∧ stabilizer R < specialOrthogonal ∧
      @IsConnected Mat zariski ((fun g : SL => (g : Mat)) '' (stabilizer R : Set SL)) ∧
      stabilizerLie L < stabilizerLie R ∧ stabilizerLie R < ⊤ ∧
      (∃ W : Submodule ℂ (orthogonalLie ⧸ stabilizerLie L),
        ⊥ < W ∧ W < ⊤ ∧ ∀ (g : stabilizer L) (q : orthogonalLie ⧸ stabilizerLie L),
          q ∈ W → quotientAdjoint L g q ∈ W) ∧
      (∀ C : Submodule ℂ orthogonalLie, IsCompl (stabilizerLie L) C →
        (∀ (g : stabilizer L) (X : orthogonalLie), X ∈ C → stabilizerAdjoint L g X ∈ C) →
        ∃ U : Submodule ℂ orthogonalLie, ⊥ < U ∧ U < C ∧
          ∀ (g : stabilizer L) (X : orthogonalLie), X ∈ U → stabilizerAdjoint L g X ∈ U) := by
  sorry

end OMA.S_mo_370088
