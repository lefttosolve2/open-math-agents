import OMAStatements.S_mo_332227
import Mathlib

-- Problem: mo-332227
-- Upstream: https://mathoverflow.net/questions/332227
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_332227

open OMA.S_mo_332227 MvPolynomial
open scoped BigOperators

theorem dual_surjective {K A B : Type} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (T : A →ₗ[K] B) (hT : Function.Injective T) :
    Function.Surjective (fun α : B →ₗ[K] K => α.comp T) := by
  obtain ⟨R, hR⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT)
  intro α
  refine ⟨α.comp R, ?_⟩
  change (α.comp R).comp T = α
  rw [LinearMap.comp_assoc, hR, LinearMap.comp_id]

variable {K : Type} [Field K] {I J : ℕ → Type}

noncomputable def formMap (d : ℕ) : (I d →₀ K) →ₗ[K] MvPolynomial (Σ d, I d) K :=
  Finsupp.linearCombination K (fun i => X ⟨d, i⟩)

theorem formMap_apply (d : ℕ) (v : I d →₀ K) : formMap d v = linearForm d v := by
  simp only [formMap, Finsupp.linearCombination_apply, linearForm, Algebra.smul_def, algebraMap_eq]

theorem formMap_single (d : ℕ) (i : I d) :
    formMap d (Finsupp.single i (1 : K)) = X ⟨d, i⟩ := by
  simp [formMap, Finsupp.linearCombination_single]

theorem symMap_X (f : ∀ d, (I d →₀ K) →ₗ[K] (J d →₀ K)) (x : Σ d, I d) :
    symMap f (X x) = linearForm x.1 (f x.1 (Finsupp.single x.2 1)) :=
  aeval_X _ _

theorem symMap_linearForm (f : ∀ d, (I d →₀ K) →ₗ[K] (J d →₀ K)) (d : ℕ)
    (v : I d →₀ K) : symMap f (linearForm d v) = linearForm d (f d v) := by
  rw [← formMap_apply, ← formMap_apply]
  change ((symMap f).toLinearMap.comp (formMap d)) v = ((formMap d).comp (f d)) v
  congr 1
  apply (Finsupp.basisSingleOne (R := K)).ext
  intro i
  simp only [Finsupp.coe_basisSingleOne, LinearMap.comp_apply, formMap_single,
    AlgHom.toLinearMap_apply, symMap_X]
  rw [formMap_apply]

theorem linearForm_homogeneous (d : ℕ) (v : J d →₀ K) :
    (linearForm d v).IsWeightedHomogeneous (fun x : Σ d, J d => x.1) d := by
  unfold linearForm Finsupp.sum
  apply IsWeightedHomogeneous.sum
  intro j _
  exact (isWeightedHomogeneous_X K (fun x : Σ d, J d => x.1) ⟨d, j⟩).C_mul (v j)

theorem homogeneous_iff (n : ℕ) (p : MvPolynomial (Σ d, I d) K) :
    IsWeightedHomog n p ↔ p.IsWeightedHomogeneous (fun x : Σ d, I d => x.1) n := by
  simp only [IsWeightedHomog, IsWeightedHomogeneous, mem_support_iff,
    Finsupp.weight_apply, Nat.nsmul_eq_mul]

theorem symMap_homogeneous (f : ∀ d, (I d →₀ K) →ₗ[K] (J d →₀ K))
    (n : ℕ) (p : weightedHomogSubmodule K I n) :
    symMap f p.1 ∈ weightedHomogSubmodule K J n := by
  classical
  change IsWeightedHomog n (symMap f p.1)
  rw [homogeneous_iff]
  have hp := (homogeneous_iff n p.1).mp p.2
  rw [p.1.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro m hm
  rw [symMap, aeval_monomial, algebraMap_eq]
  apply IsWeightedHomogeneous.C_mul
  have hw := hp (mem_support_iff.mp hm)
  rw [← hw, Finsupp.weight_apply]
  unfold Finsupp.prod Finsupp.sum
  apply IsWeightedHomogeneous.prod
  intro x _
  exact (linearForm_homogeneous x.1 (f x.1 (Finsupp.single x.2 1))).pow (m x)

theorem symmetric_retraction (f : ∀ d, (I d →₀ K) →ₗ[K] (J d →₀ K))
    (hf : ∀ d, Function.Injective (f d)) :
    ∃ Ψ : MvPolynomial (Σ d, J d) K →ₐ[K] MvPolynomial (Σ d, I d) K,
      Ψ.comp (symMap f) = AlgHom.id K _ := by
  choose r hr using fun d =>
    (f d).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hf d))
  refine ⟨symMap r, ?_⟩
  apply algHom_ext
  intro x
  have hx : r x.1 (f x.1 (Finsupp.single x.2 1)) = Finsupp.single x.2 1 :=
    LinearMap.congr_fun (hr x.1) _
  change symMap r (symMap f (X x)) = X x
  rw [symMap_X, symMap_linearForm, hx, ← formMap_apply, formMap_single]

theorem homogeneous_restriction (f : ∀ d, (I d →₀ K) →ₗ[K] (J d →₀ K))
    (hf : Function.Injective (symMap f)) (n : ℕ) :
    ∃ Φ : weightedHomogSubmodule K I n →ₗ[K] weightedHomogSubmodule K J n,
      (∀ p : weightedHomogSubmodule K I n, (Φ p).1 = symMap f p.1) ∧
      Function.Injective Φ ∧
      Function.Surjective (fun α : weightedHomogSubmodule K J n →ₗ[K] K => α.comp Φ) := by
  let Φ := ((symMap f).toLinearMap.domRestrict (weightedHomogSubmodule K I n)).codRestrict
    (weightedHomogSubmodule K J n) (symMap_homogeneous f n)
  have hΦ : Function.Injective Φ := fun _ _ h =>
    Subtype.ext (hf (congrArg Subtype.val h))
  exact ⟨Φ, fun _ => rfl, hΦ, dual_surjective Φ hΦ⟩

theorem symMap_injective (f : ∀ d, (I d →₀ K) →ₗ[K] (J d →₀ K))
    (Ψ : MvPolynomial (Σ d, J d) K →ₐ[K] MvPolynomial (Σ d, I d) K)
    (hΨ : Ψ.comp (symMap f) = AlgHom.id K _) : Function.Injective (symMap f) :=
  Function.LeftInverse.injective (fun p => DFunLike.congr_fun hΨ p :
    Function.LeftInverse Ψ (symMap f))

end OMA.Aux_mo_332227

theorem OMA.solution : type_of% @OMA.S_mo_332227.main := by
  open OMA.Aux_mo_332227 in
  refine ⟨?_, ?_, ?_⟩
  · intro K A B _ _ _ _ _ T hT
    exact ⟨T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT), dual_surjective T hT⟩
  · intro K _ I J f hf
    obtain ⟨Ψ, hΨ⟩ := symmetric_retraction f hf
    have hinj := symMap_injective f Ψ hΨ
    exact ⟨⟨Ψ, hΨ⟩, hinj, homogeneous_restriction f hinj⟩
  · intro K _ J f hf
    obtain ⟨Ψ, hΨ⟩ := symmetric_retraction f hf
    exact homogeneous_restriction f (symMap_injective f Ψ hΨ)
