import OMAStatements.S_mo_344563
import Mathlib

/-!
Witnesses: the arc (t, t, t), whose image ring is all of ℂ[t] (delta 0), and the arc (t², t⁴, t³),
whose image ring ℂ[t², t³] is the set of polynomials with zero coefficient of t, so that the
quotient ℂ[t] / ℂ[t², t³] is one-dimensional (via the coefficient of t). In both cases t is
integral over the image ring and t² is a common denominator.
-/

theorem OMA.solution : type_of% @OMA.S_mo_344563.main := by
  have hic : IsIntegrallyClosed OMA.S_mo_344563.P := inferInstance
  have arc1 : OMA.S_mo_344563.arc Polynomial.X Polynomial.X Polynomial.X := by
    simp only [OMA.S_mo_344563.arc]
    refine ⟨by rw [Polynomial.coe_X]; ring, by simp, by simp, by simp, by simp⟩
  have arc2 : OMA.S_mo_344563.arc (Polynomial.X ^ 2) (Polynomial.X ^ 4) (Polynomial.X ^ 3) := by
    simp only [OMA.S_mo_344563.arc]
    refine ⟨by simp only [Polynomial.coe_pow, Polynomial.coe_X]; ring, by simp, by simp, by simp,
      by simp⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A, OMA.S_mo_344563.imageRing Polynomial.X Polynomial.X Polynomial.X = A :=
    ⟨_, rfl⟩
  have hA₀top : A₀ = ⊤ := by
    rw [← hA₀, OMA.S_mo_344563.imageRing, Set.pair_eq_singleton, Set.pair_eq_singleton,
      Polynomial.adjoin_X]
  have hmem0 : ∀ p : OMA.S_mo_344563.P, p ∈ A₀ := fun p => hA₀top ▸ Algebra.mem_top
  obtain ⟨A₁, hA₁⟩ : ∃ A, OMA.S_mo_344563.imageRing (Polynomial.X ^ 2) (Polynomial.X ^ 4)
      (Polynomial.X ^ 3) = A := ⟨_, rfl⟩
  have hX2 : (Polynomial.X ^ 2 : OMA.S_mo_344563.P) ∈ A₁ := by
    rw [← hA₁, OMA.S_mo_344563.imageRing]
    exact Algebra.subset_adjoin (by simp)
  have hX3 : (Polynomial.X ^ 3 : OMA.S_mo_344563.P) ∈ A₁ := by
    rw [← hA₁, OMA.S_mo_344563.imageRing]
    exact Algebra.subset_adjoin (by simp)
  have M : ∀ q : OMA.S_mo_344563.P, q ∈ A₁ ↔ q.coeff 1 = 0 := by
    intro q
    constructor
    · intro hq
      rw [← hA₁, OMA.S_mo_344563.imageRing] at hq
      induction hq using Algebra.adjoin_induction with
      | mem x hx =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> simp
      | algebraMap r =>
        rw [Polynomial.algebraMap_eq, Polynomial.coeff_C, if_neg one_ne_zero]
      | add x y _ _ hx hy => rw [Polynomial.coeff_add, hx, hy, add_zero]
      | mul x y _ _ hx hy =>
        rw [Polynomial.mul_coeff_one, hx, hy, mul_zero, zero_mul, add_zero]
    · intro h
      rw [q.as_sum_support_C_mul_X_pow]
      refine Subalgebra.sum_mem _ fun n hn => ?_
      rw [Polynomial.C_mul']
      refine Subalgebra.smul_mem _ ?_ _
      have hn1 : n ≠ 1 := by
        rintro rfl
        exact (Polynomial.mem_support_iff.mp hn) h
      obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 3 := by
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · exact ⟨k, Or.inl rfl⟩
        · exact ⟨k - 1, Or.inr (by omega)⟩
      · rw [pow_mul]
        exact Subalgebra.pow_mem _ hX2 _
      · rw [pow_add, pow_mul]
        exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hX2 _) hX3
  have hCmem : ∀ a : ℂ, Polynomial.C a ∈ A₁ := fun a => A₁.algebraMap_mem a
  have hX : IsIntegral A₁ (Polynomial.X : OMA.S_mo_344563.P) := by
    refine ⟨(Polynomial.X ^ 2 - Polynomial.C (⟨Polynomial.X ^ 2, hX2⟩ : A₁) : Polynomial A₁),
      Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    exact sub_self _
  have hint : ∀ p : OMA.S_mo_344563.P, IsIntegral A₁ p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact hp.add hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact (isIntegral_algebraMap (x := (⟨Polynomial.C a, hCmem a⟩ : A₁))).mul (hX.pow n)
  have hsurj : Function.Surjective (Polynomial.lcoeff ℂ 1 : OMA.S_mo_344563.P →ₗ[ℂ] ℂ) :=
    fun c => ⟨Polynomial.C c * Polynomial.X, by rw [Polynomial.lcoeff_apply]; simp⟩
  have hker : LinearMap.ker (Polynomial.lcoeff ℂ 1 : OMA.S_mo_344563.P →ₗ[ℂ] ℂ) =
      Subalgebra.toSubmodule A₁ := Submodule.ext fun q => by
    rw [LinearMap.mem_ker, Subalgebra.mem_toSubmodule, M q, Polynomial.lcoeff_apply]
  refine ⟨Polynomial.X, Polynomial.X, Polynomial.X, Polynomial.X ^ 2, Polynomial.X ^ 4,
    Polynomial.X ^ 3, arc1, arc2, ?_, ?_, ?_, ?_⟩
  · rw [hA₀]
    unfold OMA.S_mo_344563.normalized
    exact ⟨hic, fun p => isIntegral_algebraMap (x := (⟨p, hmem0 p⟩ : A₀)),
      fun _ => ⟨1, one_mem _, one_ne_zero, hmem0 _⟩⟩
  · rw [hA₁]
    unfold OMA.S_mo_344563.normalized
    refine ⟨hic, hint, fun p => ⟨_, hX2, pow_ne_zero 2 Polynomial.X_ne_zero, ?_⟩⟩
    rw [M, Polynomial.coeff_X_pow_mul', if_neg (by norm_num)]
  · rw [hA₀, hA₀top]
    unfold OMA.S_mo_344563.delta
    rw [Algebra.top_toSubmodule]
    have : Subsingleton (OMA.S_mo_344563.P ⧸ (⊤ : Submodule ℂ OMA.S_mo_344563.P)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    exact Module.finrank_zero_of_subsingleton
  · rw [hA₁]
    unfold OMA.S_mo_344563.delta
    exact (LinearEquiv.finrank_eq ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      ((Polynomial.lcoeff ℂ 1).quotKerEquivOfSurjective hsurj))).trans (Module.finrank_self ℂ)
