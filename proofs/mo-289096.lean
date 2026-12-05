import OMAStatements.S_mo_289096

open scoped OMA.S_mo_289096

open scoped BigOperators

namespace MO289096

abbrev G := Matrix (Fin 5) (Fin 5) ℝ

private def Supported (a : G) : Prop :=
  ∀ i j, ¬ ((i = 0 ∨ i = 1) ∧ j = 2) → a i j = 0

private theorem supported_mul_apply {a : G} (ha : Supported a) (b : G) (i j : Fin 5) :
    (a * b) i j = a i 2 * b 2 j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (2 : Fin 5)]
  · intro k _ hk
    exact mul_eq_zero.mpr (Or.inl (ha i k (fun h => hk h.2)))
  · simp

private theorem supported_product_zero {a b : G} (ha : Supported a) (hb : Supported b) :
    a * b = 0 := by
  ext i j
  rw [supported_mul_apply ha]
  have hrow : ¬ ((2 : Fin 5) = 0 ∨ (2 : Fin 5) = 1) := by decide
  have hb' : b 2 j = 0 := hb 2 j (fun h => hrow h.1)
  simp [hb']

def Halg : LieSubalgebra ℝ G where
  carrier := {a | Supported a}
  zero_mem' := by
    intro i j hij
    rfl
  add_mem' := by
    intro a b ha hb i j hij
    change a i j + b i j = 0
    rw [ha i j hij, hb i j hij, add_zero]
  smul_mem' := by
    intro c a ha i j hij
    change c * a i j = 0
    rw [ha i j hij, mul_zero]
  lie_mem' := by
    intro a b ha hb
    rw [Ring.lie_def, supported_product_zero ha hb, supported_product_zero hb ha, sub_self]
    intro i j hij
    rfl

theorem Halg_mul_zero {a b : G} (ha : a ∈ Halg) (hb : b ∈ Halg) : a * b = 0 :=
  supported_product_zero ha hb

def R (x y : G) : Prop := ∃ a : Halg, ∃ z : G, x - y = ⁅(a : G), z⁆

private theorem bracket_apply {a : G} (ha : Supported a) (z : G) (i j : Fin 5)
    (hj : j ≠ 2) : ⁅a, z⁆ i j = a i 2 * z 2 j := by
  have hz : (z * a) i j = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero.mpr (Or.inr (ha k j fun h => hj h.2))
  rw [Ring.lie_def, Matrix.sub_apply, supported_mul_apply ha, hz, sub_zero]

private def blockDet (a : G) : ℝ :=
  a 0 3 * a 1 4 - a 0 4 * a 1 3

private theorem bracket_blockDet (a : Halg) (z : G) :
    blockDet ⁅(a : G), z⁆ = 0 := by
  unfold blockDet
  rw [bracket_apply a.property z 0 3 (by decide),
    bracket_apply a.property z 1 4 (by decide),
    bracket_apply a.property z 0 4 (by decide),
    bracket_apply a.property z 1 3 (by decide)]
  ring

private abbrev E (i j : Fin 5) : G := Matrix.single i j 1

private theorem basis_mem (i : Fin 5) (hi : i = 0 ∨ i = 1) : E i 2 ∈ Halg := by
  change Supported (E i 2)
  intro j k h
  exact Matrix.single_apply_of_ne i 2 1 j k fun ⟨rfl, rfl⟩ => h ⟨hi, rfl⟩

private theorem basis_bracket (i j : Fin 5) (h : j ≠ i) :
    ⁅E i 2, E 2 j⁆ = E i j := by
  rw [Ring.lie_def]
  change Matrix.single i 2 (1 : ℝ) * Matrix.single 2 j 1 -
    Matrix.single 2 j 1 * Matrix.single i 2 1 = Matrix.single i j 1
  have hz : E 2 j * E i 2 = 0 := by
    apply Matrix.single_mul_single_of_ne
    exact h
  rw [Matrix.single_mul_single_same, hz, one_mul, sub_zero]

theorem not_transitive_R : ¬ IsTrans G R := by
  intro h
  have h₁ : R (E 0 3 + E 1 4) (E 1 4) := by
    refine ⟨⟨E 0 2, basis_mem 0 (Or.inl rfl)⟩, E 2 3, ?_⟩
    rw [add_sub_cancel_right]
    exact (basis_bracket 0 3 (by decide)).symm
  have h₂ : R (E 1 4) 0 := by
    refine ⟨⟨E 1 2, basis_mem 1 (Or.inr rfl)⟩, E 2 4, ?_⟩
    rw [sub_zero]
    exact (basis_bracket 1 4 (by decide)).symm
  obtain ⟨a, z, heq⟩ := h.trans _ _ _ h₁ h₂
  rw [sub_zero] at heq
  have hdet := bracket_blockDet a z
  rw [← heq] at hdet
  have h43 : (4 : Fin 5) ≠ 3 := by decide
  norm_num [blockDet, E, Matrix.add_apply, Matrix.single_apply, h43] at hdet

end MO289096

open scoped Manifold Matrix.Norms.Operator

namespace MO289096

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def constantVectorField (v : E) (x : E) : TangentSpace 𝓘(ℝ, E) x :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v

private theorem additiveInvariantField_const (v : AddGroupLieAlgebra 𝓘(ℝ, E) E) :
    addInvariantVectorField v =
      constantVectorField (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E) v) := by
  funext x
  rw [addInvariantVectorField, mfderiv_eq_fderiv]
  change (fderiv ℝ (fun t : E => x + id t) (0 : E)) (show E from v) = (show E from v)
  simp only [fderiv_const_add, fderiv_id]
  rfl

/-- Translating a tangent vector on a vector group gives the constant field, so
the intrinsic Lie bracket at its identity vanishes. -/
theorem addGroupLieAlgebra_bracket_zero (v w : AddGroupLieAlgebra 𝓘(ℝ, E) E) :
    ⁅v, w⁆ = 0 := by
  rw [AddGroupLieAlgebra.bracket_def, additiveInvariantField_const, additiveInvariantField_const,
    ← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
  let vE : E := NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E) v
  let wE : E := NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : E) w
  change VectorField.lieBracketWithin ℝ (fun _ : E => vE) (fun _ : E => wE) Set.univ 0 = (0 : E)
  rw [VectorField.lieBracketWithin,
    fderivWithin_const_apply (𝕜 := ℝ) (s := Set.univ) (x := (0 : E)) wE,
    fderivWithin_const_apply (𝕜 := ℝ) (s := Set.univ) (x := (0 : E)) vE]
  simp

/-- The canonical tangent-space identification, promoted to a Lie equivalence
for the abelian matrix subalgebra. -/
def addGroupLieAlgebraEquiv (hzero : ∀ x y : Halg, ⁅x, y⁆ = 0) :
    AddGroupLieAlgebra 𝓘(ℝ, ↥Halg) ↥Halg ≃ₗ⁅ℝ⁆ ↥Halg :=
  { (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : Halg)).toLinearEquiv with
    map_lie' := by
      intro x y
      rw [addGroupLieAlgebra_bracket_zero, hzero]
      rfl }

end

end MO289096

open scoped Matrix.Norms.Operator Manifold
open scoped RightActions

namespace MO289096

noncomputable section

private abbrev inclL : Halg →L[ℝ] G := Halg.toSubmodule.subtypeL

private def conj (a : Halg) (x : G) : G :=
  (1 + (a : G)) * x * (1 - (a : G))

private theorem inv_unit (a : Halg) : (1 - (a : G)) * (1 + (a : G)) = 1 := by
  have hz := Halg_mul_zero a.property a.property
  noncomm_ring [hz]

private theorem conj_add_param (a b : Halg) (x : G) : conj (a + b) x = conj a (conj b x) := by
  have hab := Halg_mul_zero a.property b.property
  have hba := Halg_mul_zero b.property a.property
  have hl : (1 + (a : G)) * (1 + (b : G)) = 1 + (↑a + ↑b : G) := by
    noncomm_ring [hab]
  have hr : (1 - (b : G)) * (1 - (a : G)) = 1 - (↑a + ↑b : G) := by
    noncomm_ring [hba, add_comm (a : G) (b : G)]
  change (1 + (↑a + ↑b : G)) * x * (1 - (↑a + ↑b : G)) =
    (1 + (a : G)) * ((1 + (b : G)) * x * (1 - (b : G))) * (1 - (a : G))
  rw [← hl, ← hr]
  simp only [mul_assoc]

private theorem conj_zero (x : G) : conj 0 x = x := by
  simp [conj]

private def action (a : Halg) : G ≃ₗ⁅ℝ⁆ G where
  toFun := conj a
  invFun := conj (-a)
  left_inv x := by
    rw [← conj_add_param, neg_add_cancel, conj_zero]
  right_inv x := by
    rw [← conj_add_param, add_neg_cancel, conj_zero]
  map_add' x y := by simp [conj, mul_add, add_mul]
  map_smul' r x := by simp [conj]
  map_lie' {x y} := by
    have hmult (u v : G) : conj a u * conj a v = conj a (u * v) := by
      unfold conj
      calc
        _ = (1 + (a : G)) * u * ((1 - (a : G)) * (1 + (a : G))) * v * (1 - (a : G)) := by
          simp only [mul_assoc]
        _ = _ := by rw [inv_unit, mul_one]; simp only [mul_assoc]
    change conj a (x * y - y * x) = conj a x * conj a y - conj a y * conj a x
    rw [hmult, hmult]
    simp [conj, mul_sub, sub_mul]
    abel

private theorem action_fixes (a b : Halg) : action a (b : G) = (b : G) := by
  have hab := Halg_mul_zero a.property b.property
  have hba := Halg_mul_zero b.property a.property
  change (1 + (a : G)) * (b : G) * (1 - (a : G)) = (b : G)
  rw [add_mul, one_mul, hab, add_zero, mul_sub, mul_one, hba, sub_zero]

private theorem action_smooth : ContDiff ℝ ⊤ (fun p : Halg × G => action p.1 p.2) := by
  change ContDiff ℝ ⊤ (fun p : Halg × G => (1 + inclL p.1) * p.2 * (1 - inclL p.1))
  fun_prop

private theorem action_fderiv (x : G) (a : Halg) :
    fderiv ℝ (fun b : Halg => action b x) 0 a = ⁅(a : G), x⁆ := by
  change fderiv ℝ (fun b : Halg => (1 + inclL b) * x * (1 - inclL b)) 0 a =
    (a : G) * x - x * (a : G)
  have hi := inclL.hasFDerivAt (x := (0 : Halg))
  have hp := (hasFDerivAt_const (𝕜 := ℝ) (1 : G) (0 : Halg)).add hi
  have hm := (hasFDerivAt_const (𝕜 := ℝ) (1 : G) (0 : Halg)).sub hi
  have hp' := hp.mul_const' x
  have hh := hp'.mul' hm
  have hderiv := congrArg (fun D : Halg →L[ℝ] G => D a) hh.fderiv
  change fderiv ℝ (fun b : Halg => (1 + inclL b) * x * (1 - inclL b)) 0 a = _ at hderiv
  rw [hderiv]
  simp [inclL, sub_eq_add_neg, add_comm]
  rfl

end

end MO289096

open scoped Matrix.Norms.Operator Manifold

namespace MO289096

private theorem Halg_bracket_zero (a b : Halg) : ⁅a, b⁆ = 0 := by
  apply Subtype.ext
  change ⁅(a : G), (b : G)⁆ = 0
  rw [Ring.lie_def, Halg_mul_zero a.property b.property, Halg_mul_zero b.property a.property, sub_zero]

end MO289096

open MO289096 in
theorem OMA.solution : type_of% @OMA.S_mo_289096.main := by
  refine ⟨?_, ?_⟩
  · intro L _ _ k x y
    exact Submodule.Quotient.eq k.toSubmodule
  · refine ⟨Halg, action, addGroupLieAlgebraEquiv Halg_bracket_zero,
      inferInstance, ?_, conj_zero, conj_add_param, action_fixes, action_smooth,
      ?_, not_transitive_R⟩
    · intro v
      rfl
    · intro x v
      rw [mfderiv_eq_fderiv]
      exact action_fderiv x v
