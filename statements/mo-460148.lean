import Mathlib

/-!
# A matrix-algebra counterexample to the proposed degree-one comparison

Source: https://mathoverflow.net/questions/460148

This is the displayed question with coefficients `A/[A,A]`. The counterexample
is the rational two-by-two matrix algebra. The degree-zero Karoubi cohomology
uses the universal one-forms `ker (A ⊗ A → A)` and their bimodule commutator
quotient. The first Lie cohomology uses associative derivations and their
induced action on `A/[A,A]`. Its underlying space has no rational line even as
a summand with an arbitrary complementary vector space. In particular the
proposed comparison fails for the degree-one Karoubi cohomology as complement.
-/

noncomputable section

open scoped TensorProduct

namespace OMA.S_mo_460148

abbrev A := Matrix (Fin 2) (Fin 2) ℚ

abbrev algebraCommutators : Submodule ℚ A :=
  Submodule.span ℚ {x | ∃ a b : A, x = a * b - b * a}

abbrev TraceSpace := A ⧸ algebraCommutators

def tensorMul : A ⊗[ℚ] A →ₗ[ℚ] A := TensorProduct.lift (LinearMap.mul ℚ A)

abbrev OneForms := ↥(LinearMap.ker tensorMul)

def tensorLeft (a : A) : A ⊗[ℚ] A →ₗ[ℚ] A ⊗[ℚ] A :=
  TensorProduct.map (LinearMap.mul ℚ A a) LinearMap.id

def tensorRight (a : A) : A ⊗[ℚ] A →ₗ[ℚ] A ⊗[ℚ] A :=
  TensorProduct.map LinearMap.id ((LinearMap.mul ℚ A).flip a)

def formsLeft (a : A) (w : OneForms) : OneForms :=
  ⟨tensorLeft a w, LinearMap.mem_ker.mpr <| by
    have tensorMul_left (a : A) (t : A ⊗[ℚ] A) :
        tensorMul (tensorLeft a t) = a * tensorMul t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [tensorMul, tensorLeft, mul_assoc]
      | add x y hx hy => simp [map_add, hx, hy, mul_add]
    rw [tensorMul_left, LinearMap.mem_ker.mp w.2, mul_zero]⟩

def formsRight (w : OneForms) (a : A) : OneForms :=
  ⟨tensorRight a w, LinearMap.mem_ker.mpr <| by
    have tensorMul_right (a : A) (t : A ⊗[ℚ] A) :
        tensorMul (tensorRight a t) = tensorMul t * a := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [tensorMul, tensorRight, mul_assoc]
      | add x y hx hy => simp [map_add, hx, hy, add_mul]
    rw [tensorMul_right, LinearMap.mem_ker.mp w.2, zero_mul]⟩

def universalD : A →ₗ[ℚ] OneForms :=
  (((TensorProduct.mk ℚ A A) 1) - ((TensorProduct.mk ℚ A A).flip 1)).codRestrict
    tensorMul.ker (fun x => LinearMap.mem_ker.mpr <| by simp [tensorMul])

def formsCommutators : Submodule ℚ OneForms :=
  Submodule.span ℚ {t | ∃ (a : A) (w : OneForms), t = formsLeft a w - formsRight w a}

abbrev subquotient {V : Type} [AddCommGroup V] [Module ℚ V]
    {U : Submodule ℚ V} (W : Submodule ℚ U) := ↥U ⧸ W

def subquotientMk {V : Type} [AddCommGroup V] [Module ℚ V]
    {U : Submodule ℚ V} (W : Submodule ℚ U) : U →ₗ[ℚ] subquotient W := W.mkQ

abbrev KaroubiOneForms := subquotient (U := tensorMul.ker) formsCommutators

def formClass : OneForms →ₗ[ℚ] KaroubiOneForms :=
  subquotientMk (U := tensorMul.ker) formsCommutators

def karoubiD : TraceSpace →ₗ[ℚ] KaroubiOneForms :=
  algebraCommutators.liftQ (formClass.comp universalD) <| by
    have multiplication_apply (a b : A) : LinearMap.mul ℚ A a b = a * b := rfl

    have universalD_leibniz (x y : A) :
        universalD (x * y) = formsLeft x (universalD y) + formsRight (universalD x) y := by
      apply Subtype.ext
      change ((1 : A) ⊗ₜ[ℚ] (x * y)) - (x * y) ⊗ₜ[ℚ] (1 : A) =
        tensorLeft x ((1 : A) ⊗ₜ[ℚ] y - y ⊗ₜ[ℚ] (1 : A)) +
          tensorRight y ((1 : A) ⊗ₜ[ℚ] x - x ⊗ₜ[ℚ] (1 : A))
      simp only [map_sub, tensorLeft, tensorRight, TensorProduct.map_tmul,
        multiplication_apply, LinearMap.id_apply, LinearMap.flip_apply, mul_one, one_mul]
      abel

    have subquotientMk_eq_zero {V : Type} [AddCommGroup V] [Module ℚ V]
        {U : Submodule ℚ V} (W : Submodule ℚ U) (x : U) : subquotientMk W x = 0 ↔ x ∈ W :=
      Submodule.Quotient.mk_eq_zero W
    have sub_mem_submodule {V : Type} [AddCommGroup V] [Module ℚ V]
        {U : Submodule ℚ V} (W : Submodule ℚ U) (x y : U) (hx : x ∈ W) (hy : y ∈ W) : x - y ∈ W :=
      W.sub_mem hx hy
    apply Submodule.span_le.mpr
    rintro _ ⟨a, b, rfl⟩
    apply LinearMap.mem_ker.mpr
    change formClass (universalD (a * b - b * a)) = 0
    apply (subquotientMk_eq_zero (U := tensorMul.ker) formsCommutators _).mpr
    rw [map_sub, universalD_leibniz, universalD_leibniz]
    have h₁ : formsLeft a (universalD b) - formsRight (universalD b) a ∈ formsCommutators :=
      Submodule.subset_span ⟨a, universalD b, rfl⟩
    have h₂ : formsLeft b (universalD a) - formsRight (universalD a) b ∈ formsCommutators :=
      Submodule.subset_span ⟨b, universalD a, rfl⟩
    convert sub_mem_submodule (U := tensorMul.ker) formsCommutators _ _ h₁ h₂ using 1
    abel

abbrev KaroubiH0 := LinearMap.ker karoubiD

def associativeDerivations : Submodule ℚ (A →ₗ[ℚ] A) where
  carrier := {D | ∀ x y, D (x * y) = D x * y + x * D y}
  zero_mem' := by simp
  add_mem' := by
    intro D E hD hE x y
    change D (x * y) + E (x * y) = (D x + E x) * y + x * (D y + E y)
    rw [hD x y, hE x y, add_mul, mul_add]
    abel
  smul_mem' := by
    intro r D hD x y
    change r • D (x * y) = (r • D x) * y + x * (r • D y)
    rw [hD x y, smul_add, smul_mul_assoc, mul_smul_comm]

abbrev Der := ↥associativeDerivations

def derivationBracket (D E : Der) : Der :=
  ⟨D.1.comp E.1 - E.1.comp D.1, by
    intro x y
    change D.1 (E.1 (x * y)) - E.1 (D.1 (x * y)) =
      (D.1 (E.1 x) - E.1 (D.1 x)) * y + x * (D.1 (E.1 y) - E.1 (D.1 y))
    have hD : ∀ u v, D.1 (u * v) = D.1 u * v + u * D.1 v := D.2
    have hE : ∀ u v, E.1 (u * v) = E.1 u * v + u * E.1 v := E.2
    simp only [hD, hE, map_add, sub_mul, mul_sub]
    abel⟩

def traceAction (D : Der) : TraceSpace →ₗ[ℚ] TraceSpace :=
  algebraCommutators.liftQ (algebraCommutators.mkQ.comp D.1) <| by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    apply LinearMap.mem_ker.mpr
    change algebraCommutators.mkQ (D.1 (x * y - y * x)) = 0
    apply (Submodule.Quotient.mk_eq_zero algebraCommutators).mpr
    rw [map_sub, D.2 x y, D.2 y x]
    have h₁ : D.1 x * y - y * D.1 x ∈ algebraCommutators :=
      Submodule.subset_span ⟨D.1 x, y, rfl⟩
    have h₂ : x * D.1 y - D.1 y * x ∈ algebraCommutators :=
      Submodule.subset_span ⟨x, D.1 y, rfl⟩
    convert algebraCommutators.add_mem h₁ h₂ using 1
    abel

def oneCocycles : Submodule ℚ (Der →ₗ[ℚ] TraceSpace) where
  carrier := {c | ∀ D E, c (derivationBracket D E) =
    traceAction D (c E) - traceAction E (c D)}
  zero_mem' := by simp
  add_mem' := by
    intro c e hc he D E
    change c (derivationBracket D E) + e (derivationBracket D E) =
      traceAction D (c E + e E) - traceAction E (c D + e D)
    rw [hc D E, he D E, map_add, map_add]
    abel
  smul_mem' := by
    intro r c hc D E
    change r • c (derivationBracket D E) =
      traceAction D (r • c E) - traceAction E (r • c D)
    rw [hc D E, map_smul, map_smul, smul_sub]

def zeroCochainDifferential : TraceSpace →ₗ[ℚ] oneCocycles := by
  have traceAction_mkQ (D : Der) (x : A) :
      traceAction D (algebraCommutators.mkQ x) = algebraCommutators.mkQ (D.1 x) := rfl

  have traceAction_bracket (D E : Der) (v : TraceSpace) :
      traceAction (derivationBracket D E) v = traceAction D (traceAction E v) -
        traceAction E (traceAction D v) := by
    obtain ⟨x, rfl⟩ := algebraCommutators.mkQ_surjective v
    simp only [traceAction_mkQ, derivationBracket, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]

  have traceAction_add (D E : Der) (v : TraceSpace) :
      traceAction (D + E) v = traceAction D v + traceAction E v := by
    obtain ⟨x, rfl⟩ := algebraCommutators.mkQ_surjective v
    simp only [traceAction_mkQ, Submodule.coe_add, LinearMap.add_apply, map_add]

  have traceAction_smul (r : ℚ) (D : Der) (v : TraceSpace) :
      traceAction (r • D) v = r • traceAction D v := by
    obtain ⟨x, rfl⟩ := algebraCommutators.mkQ_surjective v
    simp only [traceAction_mkQ, Submodule.coe_smul, LinearMap.smul_apply, map_smul]
  exact {
    toFun v := ⟨{
      toFun := fun D => traceAction D v
      map_add' := fun D E => traceAction_add D E v
      map_smul' := fun r D => traceAction_smul r D v
      }, fun D E => traceAction_bracket D E v⟩
    map_add' v w := by
      apply Subtype.ext
      ext D
      exact map_add (traceAction D) v w
    map_smul' r v := by
      apply Subtype.ext
      ext D
      exact map_smul (traceAction D) r v
  }

abbrev LieH1 := subquotient (U := oneCocycles) (LinearMap.range zeroCochainDifferential)

theorem main : Nonempty (KaroubiH0 ≃ₗ[ℚ] ℚ) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℚ V], ¬ Nonempty (LieH1 ≃ₗ[ℚ] V × ℚ) := by
  sorry

end OMA.S_mo_460148
