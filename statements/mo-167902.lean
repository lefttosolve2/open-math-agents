import Mathlib

/-!
# How many ideals are there in `B(H)**`?

Source: https://mathoverflow.net/questions/167902

For the separable complex Hilbert space `ℓ²(ℕ, ℂ)`, the only norm-closed two-sided ideals of
`B(ℓ₂)` are `{0}`, `K(ℓ₂)`, and `B(ℓ₂)`. The question asks about the cardinality and lattice of
norm-closed two-sided ideals of the bidual `B(ℓ₂)**`.

Conventions:
* `Ell2` is `lp (fun _ : ℕ => ℂ) 2`, the separable Hilbert space `ℓ²(ℕ, ℂ)`.
* `Op := Ell2 →L[ℂ] Ell2` is `B(ℓ₂)`, `Dual := StrongDual ℂ Op` is `B(ℓ₂)*`, and
  `Bidual := StrongDual ℂ Dual` is the normed bidual `B(ℓ₂)**`.
* `arensMul` is the first Arens multiplication on `B(ℓ₂)**` (since every `C*`-algebra is Arens
  regular, the first and second Arens products coincide and give the enveloping von Neumann
  algebra multiplication on `B(ℓ₂)**`).
* `IsNormClosed` expresses closedness in the operator-norm topology on `Bidual`.
* `IsClosedTwoSidedIdeal` characterizes norm-closed two-sided ideals of `(B(ℓ₂)**, arensMul)`,
  ordered by inclusion on the subtype `{I : Set Bidual // IsClosedTwoSidedIdeal I}`.
* `main` determines the exact cardinality of all norm-closed two-sided ideals and of all maximal
  proper norm-closed two-sided ideals (`2^(2^(2^𝔠))`), and establishes an order-embedding of the
  power-set lattice `Set (Set (Ultrafilter ℕ))` (of cardinality `2^(2^(2^𝔠))`) into the ideal
  lattice of `B(ℓ₂)**`.
-/

namespace OMA.S_mo_167902

/-- The separable complex Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev Ell2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- The Banach algebra `B(ℓ₂)` of bounded linear operators on `ℓ²(ℕ, ℂ)`. -/
abbrev Op : Type := Ell2 →L[ℂ] Ell2

/-- The continuous dual `B(ℓ₂)*`. -/
abbrev Dual : Type := StrongDual ℂ Op

/-- The normed bidual `B(ℓ₂)**`. -/
abbrev Bidual : Type := StrongDual ℂ Dual

/-- Canonical normed group structure on the double dual of a complex normed space. -/
noncomputable abbrev doubleDualNormed (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    NormedAddCommGroup (StrongDual ℂ (StrongDual ℂ E)) := inferInstance

/-- Canonical complex normed space structure on the double dual of a complex normed space. -/
noncomputable abbrev doubleDualSpace (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    NormedSpace ℂ (StrongDual ℂ (StrongDual ℂ E)) := inferInstance

/-- Canonical completeness of the double dual of a complex normed space. -/
noncomputable abbrev doubleDualComplete (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    CompleteSpace (StrongDual ℂ (StrongDual ℂ E)) := inferInstance

noncomputable instance : NormedAddCommGroup Bidual := doubleDualNormed Op
noncomputable instance : NormedSpace ℂ Bidual := doubleDualSpace Op
noncomputable instance : CompleteSpace Bidual := doubleDualComplete Op

/-- Constructor for continuous linear functionals on a dual space. -/
noncomputable def doubleDualMk {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : StrongDual ℂ E →ₗ[ℂ] ℂ) (C : ℝ) (hC : ∀ f, ‖L f‖ ≤ C * ‖f‖) :
    StrongDual ℂ (StrongDual ℂ E) :=
  LinearMap.mkContinuous L C hC

/-- The right-module action of `Op` on `Dual`: `(leftActionDual f a) b = f (a ∘ b)`. -/
noncomputable def leftActionDual (f : Dual) (a : Op) : Dual :=
  f.comp (ContinuousLinearMap.compL ℂ Ell2 Ell2 Ell2 a)

/-- The induced action of `Bidual` on `Dual`: `(leftActionBidual Ψ f) a = Ψ (leftActionDual f a)`.
-/
noncomputable def leftActionBidual (Ψ : Bidual) (f : Dual) : Dual :=
  Ψ.comp ((ContinuousLinearMap.compL ℂ Op Op ℂ f).comp
    (ContinuousLinearMap.compL ℂ Ell2 Ell2 Ell2))

/-- The first Arens multiplication on the bidual `B(ℓ₂)**`. -/
noncomputable def arensMul (Φ Ψ : Bidual) : Bidual :=
  doubleDualMk
    { toFun := fun f => Φ (leftActionBidual Ψ f)
      map_add' := fun f g =>
        (congrArg Φ (ContinuousLinearMap.ext fun a =>
          (congrArg Ψ (ContinuousLinearMap.ext fun _ => rfl :
            leftActionDual (f + g) a = leftActionDual f a + leftActionDual g a)).trans
            (Ψ.map_add _ _))).trans
          (Φ.map_add _ _)
      map_smul' := fun r f =>
        (congrArg Φ (ContinuousLinearMap.ext fun a =>
          (congrArg Ψ (ContinuousLinearMap.ext fun _ => rfl :
            leftActionDual (r • f) a = r • leftActionDual f a)).trans
            (Ψ.map_smul r _))).trans
          (Φ.map_smul r _) }
    (‖Φ‖ * ‖Ψ‖)
    (fun f =>
      let leOp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
          (Θ : StrongDual ℂ (StrongDual ℂ E)) (g : StrongDual ℂ E) : ‖Θ g‖ ≤ ‖Θ‖ * ‖g‖ :=
        Θ.le_opNorm g
      ((leOp Φ _).trans
        (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg Ψ) (norm_nonneg f))
            (fun (a : Op) =>
              ((leOp Ψ _).trans
                (mul_le_mul_of_nonneg_left
                  (ContinuousLinearMap.opNorm_le_bound _
                    (mul_nonneg (norm_nonneg f) (norm_nonneg a))
                    (fun (b : Op) =>
                      ((f.le_opNorm _).trans
                        (mul_le_mul_of_nonneg_left (a.opNorm_comp_le b) (norm_nonneg f))).trans_eq
                        (mul_assoc _ _ _).symm))
                  (norm_nonneg Ψ))).trans_eq (mul_assoc _ _ _).symm))
          (norm_nonneg Φ))).trans_eq (mul_assoc _ _ _).symm)

/-- Closedness of a subset of `B(ℓ₂)**` in the operator-norm topology. -/
def IsNormClosed (I : Set Bidual) : Prop :=
  ∀ x : Bidual, (∀ ε : ℝ, 0 < ε → ∃ y ∈ I, ‖x - y‖ < ε) → x ∈ I

/-- A norm-closed two-sided ideal of `B(ℓ₂)**` under the Arens product. -/
def IsClosedTwoSidedIdeal (I : Set Bidual) : Prop :=
  IsNormClosed I ∧
  (0 : Bidual) ∈ I ∧
  (∀ ⦃x y : Bidual⦄, x ∈ I → y ∈ I → x + y ∈ I) ∧
  (∀ (c : ℂ) ⦃x : Bidual⦄, x ∈ I → c • x ∈ I) ∧
  (∀ (a : Bidual) ⦃x : Bidual⦄, x ∈ I → arensMul a x ∈ I) ∧
  (∀ ⦃x : Bidual⦄, x ∈ I → ∀ (a : Bidual), arensMul x a ∈ I)

/-- A maximal proper norm-closed two-sided ideal of `B(ℓ₂)**`. -/
def IsMaximalClosedIdeal (I : Set Bidual) : Prop :=
  IsClosedTwoSidedIdeal I ∧
  I ≠ Set.univ ∧
  ∀ J : Set Bidual, IsClosedTwoSidedIdeal J → I ⊆ J → J = I ∨ J = Set.univ

/-- The cardinality of all norm-closed two-sided ideals and of all maximal proper norm-closed
two-sided ideals of `B(ℓ₂)**` equals `2^(2^(2^𝔠))`, and the power-set lattice
`Set (Set (Ultrafilter ℕ))` order-embeds into the ideal lattice of `B(ℓ₂)**`. -/
theorem main :
    Cardinal.mk {I : Set Bidual // IsClosedTwoSidedIdeal I} =
      (2 : Cardinal) ^ ((2 : Cardinal) ^ ((2 : Cardinal) ^ Cardinal.continuum)) ∧
    Cardinal.mk {I : Set Bidual // IsMaximalClosedIdeal I} =
      (2 : Cardinal) ^ ((2 : Cardinal) ^ ((2 : Cardinal) ^ Cardinal.continuum)) ∧
    Nonempty ((Set (Set (Ultrafilter ℕ))) ↪o {I : Set Bidual // IsClosedTwoSidedIdeal I}) := by
  sorry

end OMA.S_mo_167902
