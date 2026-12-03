import OMAStatements.S_mo_386638

open scoped TensorProduct
open OMA.S_mo_386638

namespace OMA.S_mo_386638.Proof

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V]

@[simp] private theorem eval_tmul (p : ScalarPoly n) (v : V) (x : Input n) :
    evalTensor n V (p ⊗ₜ[ℝ] v) x = MvPolynomial.eval x p • v := rfl

private theorem eval_injective : Function.Injective (evalTensor n V) := by
  classical
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro t ht
  have ht' : evalTensor n V t = 0 := ht
  let b := Module.Basis.ofVectorSpace ℝ V
  let e := TensorProduct.congr (LinearEquiv.refl ℝ (ScalarPoly n)) b.repr ≪≫ₗ
    TensorProduct.finsuppScalarRight ℝ ℝ (ScalarPoly n) _
  have component (x : Input n) (i : Module.Basis.ofVectorSpaceIndex ℝ V)
      (s : ScalarPoly n ⊗[ℝ] V) :
      MvPolynomial.eval x (e s i) = b.repr (evalTensor n V s x) i := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul p v =>
      simp [e, Algebra.smul_def, mul_comm, TensorProduct.congr_tmul]
    | add a c ha hc => simp [ha, hc]
  apply e.injective
  apply Finsupp.ext
  intro i
  rw [map_zero, Finsupp.zero_apply]
  apply MvPolynomial.funext
  intro x
  simp [component, ht']

private theorem range_eval :
    LinearMap.range (evalTensor n V) = polynomialMaps n V := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p v =>
      apply Submodule.subset_span
      exact ⟨p, v, rfl⟩
    | add a b ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, v, rfl⟩
    exact ⟨p ⊗ₜ[ℝ] v, rfl⟩

private theorem eval_pullback (T : Input n →ₗ[ℝ] Input n) (x : Input n) (p : ScalarPoly n) :
    MvPolynomial.eval x (pullback n T p) = MvPolynomial.eval (T x) p := by
  classical
  have hx : (∑ i : Fin n, x i • Pi.single i (1 : ℝ)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hcoord (j : Fin n) :
      (∑ i : Fin n, T (Pi.single i 1) j * x i) = T x j := by
    conv_rhs => rw [← hx]
    simp [map_sum, Finset.sum_apply, mul_comm]
  unfold pullback
  change (MvPolynomial.aeval x : ScalarPoly n →ₐ[ℝ] ℝ) (_ ) =
    (MvPolynomial.aeval (T x) : ScalarPoly n →ₐ[ℝ] ℝ) p
  rw [MvPolynomial.aeval_bind₁]
  have ha : (fun j : Fin n => (MvPolynomial.aeval x : ScalarPoly n →ₐ[ℝ] ℝ)
      (∑ i, MvPolynomial.C (T (Pi.single i 1) j) * MvPolynomial.X i)) = T x := by
    funext j
    simpa using hcoord j
  rw [ha]

variable {G : Type} [Group G] (U : G →* (Input n ≃ₗ[ℝ] Input n))
  (A : G →* (V ≃ₗ[ℝ] V))

private theorem action_eval (g : G) (t : ScalarPoly n ⊗[ℝ] V) (x : Input n) :
    evalTensor n V (tensorAction n V U A g t) x =
      A g (evalTensor n V t (U g⁻¹ x)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul p v =>
    simp [tensorAction, TensorProduct.map_tmul, eval_pullback]
  | add a b ha hb => simp [ha, hb]

private theorem fixed_iff (t : ScalarPoly n ⊗[ℝ] V) :
    t ∈ invariantTensors n V U A ↔ evalTensor n V t ∈ equivariantPolynomialMaps n V U A := by
  have inv_apply (g : G) (x : Input n) : U g⁻¹ (U g x) = x := by
    change (U g⁻¹ * U g) x = x
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  constructor
  · intro ht
    have hm : evalTensor n V t ∈ LinearMap.range (evalTensor n V) := ⟨t, rfl⟩
    rw [range_eval] at hm
    refine ⟨hm, fun g x => ?_⟩
    have h := action_eval U A g t (U g x)
    change ∀ g, tensorAction n V U A g t = t at ht
    simpa [ht g, inv_apply g x] using h
  · rintro ⟨_, h⟩
    intro g
    apply eval_injective
    ext x
    rw [action_eval]
    simpa [inv_apply g⁻¹ x] using (h g (U g⁻¹ x)).symm

end OMA.S_mo_386638.Proof

open OMA.S_mo_386638.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_386638.main := by
  intro n V _ _ G _ U A
  let F : invariantTensors n V U A →ₗ[ℝ] equivariantPolynomialMaps n V U A :=
    ((evalTensor n V).comp (invariantTensors n V U A).subtype).codRestrict
      (equivariantPolynomialMaps n V U A) (fun t => (fixed_iff U A t.val).mp t.property)
  have hF : Function.Bijective F := by
    constructor
    · intro a b h
      exact Subtype.ext (eval_injective (congrArg Subtype.val h))
    · intro f
      have hf : f.val ∈ polynomialMaps n V := f.property.1
      rw [← range_eval] at hf
      obtain ⟨t, ht⟩ := hf
      have ht' : evalTensor n V t ∈ equivariantPolynomialMaps n V U A := ht ▸ f.property
      exact ⟨⟨t, (fixed_iff U A t).mpr ht'⟩, Subtype.ext ht⟩
  exact ⟨LinearEquiv.ofBijective F hF, fun _ => rfl⟩
