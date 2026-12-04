import OMAStatements.S_mo_168909
import Mathlib

/-!
Disproof: for the infinite-dimensional C*-algebra `A = the bounded continuous functions on [0,1]` and `M = ℝ`, the map
`C^∞(ℝ) ⊗ A → C^∞(ℝ, A)` is not surjective. Every element of the algebraic tensor product is sent
to a function with values in a finite-dimensional subspace, while `t ↦ exp (t • a)`, with `a` the
identity function of `[0,1]`, has all powers `a ^ n` in the closed span of its values (they are
its derivatives at `0`), and these powers are linearly independent.
-/

namespace OMA.S_mo_168909.Disproof

open scoped Manifold ContDiff TensorProduct BoundedContinuousFunction

abbrev A := unitInterval →ᵇ ℂ

/-- The identity function of `[0,1]`, as an element of `A`. -/
noncomputable def a : A :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => ((x : ℝ) : ℂ), by fun_prop⟩

noncomputable def g : ℝ → A := fun t => NormedSpace.exp (t • a)

lemma hasDerivAt_g (t : ℝ) : HasDerivAt g (g t * a) t := by
  exact hasDerivAt_exp_smul_const (𝕂 := ℝ) a t

lemma deriv_g : deriv g = fun t => g t * a := funext fun t => (hasDerivAt_g t).deriv

lemma contDiff_g_nat (n : ℕ) : ContDiff ℝ n g := by
  induction n with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hasDerivAt_g t).continuousAt)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_g t).differentiableAt, by simp, ?_⟩
    rw [deriv_g]
    exact ih.mul contDiff_const

lemma contDiff_g : ContDiff ℝ ∞ g := contDiff_infty.2 contDiff_g_nat

/-- The smooth map `t ↦ exp (t • a)`. -/
noncomputable def G : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, A), A⟯ := ⟨g, contDiff_g.contMDiff⟩

lemma mem_of_hasDerivAt (W : Submodule ℝ A) (hW : IsClosed (W : Set A)) (f : ℝ → A)
    (hf : ∀ t, f t ∈ W) (f' : A) (t : ℝ) (h : HasDerivAt f f' t) : f' ∈ W := by
  have hs := hasDerivAt_iff_tendsto_slope.mp h
  refine hW.mem_of_tendsto hs (Filter.Eventually.of_forall fun y => ?_)
  simp only [slope, vsub_eq_sub, SetLike.mem_coe]
  exact W.smul_mem _ (W.sub_mem (hf y) (hf t))

lemma pow_mem (W : Submodule ℝ A) (hW : IsClosed (W : Set A)) (hg : ∀ t, g t ∈ W) (n : ℕ) :
    a ^ n ∈ W := by
  have key : ∀ n : ℕ, ∀ t, g t * a ^ n ∈ W := by
    intro n
    induction n with
    | zero => simpa using hg
    | succ n ih =>
      intro t
      have hd : HasDerivAt (fun s => g s * a ^ n) (g t * a * a ^ n) t :=
        (hasDerivAt_g t).mul_const (a ^ n)
      have := mem_of_hasDerivAt W hW _ ih _ t hd
      rwa [mul_assoc, ← pow_succ'] at this
  have := key n 0
  simp only [g] at this
  rwa [zero_smul, NormedSpace.exp_zero, one_mul] at this

lemma linearIndependent_pow (m : ℕ) :
    LinearIndependent ℝ (fun i : Fin m => a ^ (i : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  set p : Polynomial ℝ := ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) with hp
  have hroot : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → p.IsRoot x := by
    intro x hx
    have h1 := congrArg (fun f : A => f ⟨x, hx⟩) hc
    simp only [BoundedContinuousFunction.coe_sum, Finset.sum_apply,
      BoundedContinuousFunction.coe_smul, BoundedContinuousFunction.coe_pow, Pi.pow_apply,
      BoundedContinuousFunction.coe_zero, Pi.zero_apply] at h1
    simp only [Polynomial.IsRoot, hp, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have h2 : ((∑ i : Fin m, c i * x ^ (i : ℕ) : ℝ) : ℂ) = 0 := by
      rw [← h1]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [a, Complex.real_smul]
    exact_mod_cast h2
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    exact Set.Infinite.mono (fun x hx => hroot x hx) (Set.Icc_infinite zero_lt_one)
  intro i
  have hc' := congrArg (fun q : Polynomial ℝ => q.coeff (i : ℕ)) hp0
  simp only [hp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc'
  rw [Finset.sum_eq_single i] at hc'
  · simpa using hc'
  · intro j _ hj
    rw [if_neg]
    intro h
    exact hj (Fin.ext h.symm)
  · simp

/-- Every element of the algebraic tensor product goes to a smooth function with values in a
finite-dimensional subspace. -/
lemma range_finite (T : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ), ℝ⟯ ⊗[ℝ] A) :
    ∃ W : Submodule ℝ A, FiniteDimensional ℝ W ∧
      ∀ x, (OMA.S_mo_168909.canonical 𝓘(ℝ, ℝ) ℝ A T) x ∈ W := by
  induction T using TensorProduct.induction_on with
  | zero => exact ⟨⊥, inferInstance, fun x => by simp⟩
  | tmul f b =>
    refine ⟨Submodule.span ℝ {b}, inferInstance, fun x => ?_⟩
    have : (OMA.S_mo_168909.canonical 𝓘(ℝ, ℝ) ℝ A (f ⊗ₜ b)) x = f x • b := by
      simp [OMA.S_mo_168909.canonical]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self b)
  | add T₁ T₂ h₁ h₂ =>
    obtain ⟨W₁, hW₁, hx₁⟩ := h₁
    obtain ⟨W₂, hW₂, hx₂⟩ := h₂
    refine ⟨W₁ ⊔ W₂, inferInstance, fun x => ?_⟩
    rw [map_add]
    exact Submodule.add_mem_sup (hx₁ x) (hx₂ x)

end OMA.S_mo_168909.Disproof

open scoped Manifold in
open OMA.S_mo_168909.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168909.main) := by
  intro h
  have hb := h ℝ ℝ 𝓘(ℝ, ℝ) ℝ A
  obtain ⟨T, hT⟩ := hb.2 G
  obtain ⟨W, hWfin, hW⟩ := range_finite T
  have hgW : ∀ t, g t ∈ W := fun t => by
    have := hW t
    rwa [hT] at this
  have hclosed : IsClosed (W : Set A) := Submodule.closed_of_finiteDimensional W
  set k := Module.finrank ℝ W
  have hli : LinearIndependent ℝ (fun i : Fin (k + 1) =>
      (⟨a ^ (i : ℕ), pow_mem W hclosed hgW i⟩ : W)) := by
    apply LinearIndependent.of_comp W.subtype
    exact linearIndependent_pow (k + 1)
  have := hli.fintype_card_le_finrank
  simp [k] at this
