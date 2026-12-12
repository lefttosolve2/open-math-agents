import OMAStatements.S_mo_332227
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_332227

theorem part_one {K A B : Type} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (T : A →ₗ[K] B) (hT : Function.Injective T) :
    (∃ R : B →ₗ[K] A, R.comp T = LinearMap.id) ∧
      Function.Surjective (fun α : B →ₗ[K] K => α.comp T) := by
  obtain ⟨R, hR⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT)
  refine ⟨⟨R, hR⟩, fun α => ⟨α.comp R, ?_⟩⟩
  show (α.comp R).comp T = α
  rw [LinearMap.comp_assoc, hR, LinearMap.comp_id]

theorem linearForm_add {K : Type} [CommSemiring K] {J : ℕ → Type} (d : ℕ)
    (v w : J d →₀ K) : linearForm d (v + w) = linearForm d v + linearForm d w := by
  unfold linearForm
  rw [Finsupp.sum_add_index']
  · intro j; simp
  · intro j a b; simp [add_mul]

theorem linearForm_smul {K : Type} [CommSemiring K] {J : ℕ → Type} (d : ℕ)
    (c : K) (v : J d →₀ K) : linearForm d (c • v) = MvPolynomial.C c * linearForm d v := by
  unfold linearForm
  rw [Finsupp.sum_smul_index']
  · rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_assoc]
  · intro j; simp

theorem linearForm_single {K : Type} [CommSemiring K] {J : ℕ → Type} (d : ℕ)
    (j : J d) (c : K) : linearForm d (Finsupp.single j c) =
      MvPolynomial.C c * MvPolynomial.X ⟨d, j⟩ := by
  unfold linearForm
  rw [Finsupp.sum_single_index]
  simp

theorem symMap_linearForm {K : Type} [CommSemiring K] {I J : ℕ → Type}
    (f : ∀ d : ℕ, (I d →₀ K) →ₗ[K] (J d →₀ K)) (d : ℕ) (v : I d →₀ K) :
    symMap f (linearForm d v) = linearForm d (f d v) := by
  induction v using Finsupp.induction_linear with
  | zero =>
    have h0 : linearForm (K := K) (J := I) d 0 = 0 := by simp [linearForm]
    have h1 : linearForm (K := K) (J := J) d 0 = 0 := by simp [linearForm]
    rw [h0, map_zero, map_zero, h1]
  | add v w hv hw =>
    rw [linearForm_add, map_add, hv, hw, map_add, linearForm_add]
  | single j c =>
    rw [linearForm_single, map_mul, MvPolynomial.algHom_C]
    have hs : Finsupp.single j c = c • Finsupp.single j (1 : K) := by simp
    rw [hs, map_smul, linearForm_smul]
    simp [symMap, MvPolynomial.algebraMap_eq]

theorem symMap_comp {K : Type} [CommSemiring K] {I J : ℕ → Type}
    (f : ∀ d : ℕ, (I d →₀ K) →ₗ[K] (J d →₀ K)) (g : ∀ d : ℕ, (J d →₀ K) →ₗ[K] (I d →₀ K))
    (hg : ∀ d, (g d).comp (f d) = LinearMap.id) :
    (symMap g).comp (symMap f) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro x
  rw [AlgHom.comp_apply, AlgHom.id_apply]
  have hx : symMap f (MvPolynomial.X x) = linearForm x.1 (f x.1 (Finsupp.single x.2 1)) := by
    simp [symMap]
  rw [hx, symMap_linearForm]
  have h2 : g x.1 (f x.1 (Finsupp.single x.2 1)) = Finsupp.single x.2 1 := by
    rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]
  rw [h2, linearForm_single]
  simp

theorem homog_iff {K : Type} [CommSemiring K] {I : ℕ → Type} (n : ℕ)
    (p : MvPolynomial (Σ d : ℕ, I d) K) :
    IsWeightedHomog n p ↔ MvPolynomial.IsWeightedHomogeneous (fun v : (Σ d : ℕ, I d) => v.1) p n := by
  constructor
  · intro h m hm
    rw [Finsupp.weight_apply]
    have := h m (MvPolynomial.mem_support_iff.mpr hm)
    simpa [smul_eq_mul] using this
  · intro h m hm
    have := h (MvPolynomial.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply] at this
    simpa [smul_eq_mul] using this

theorem linearForm_homog {K : Type} [CommSemiring K] {J : ℕ → Type} (d : ℕ) (v : J d →₀ K) :
    MvPolynomial.IsWeightedHomogeneous (fun x : (Σ d : ℕ, J d) => x.1) (linearForm d v) d := by
  unfold linearForm
  rw [Finsupp.sum]
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro j _
  exact (MvPolynomial.isWeightedHomogeneous_X K (fun x : (Σ d : ℕ, J d) => x.1) ⟨d, j⟩).C_mul _

theorem symMap_homog {K : Type} [CommSemiring K] {I J : ℕ → Type}
    (f : ∀ d : ℕ, (I d →₀ K) →ₗ[K] (J d →₀ K)) (n : ℕ) (p : MvPolynomial (Σ d : ℕ, I d) K)
    (hp : MvPolynomial.IsWeightedHomogeneous (fun v : (Σ d : ℕ, I d) => v.1) p n) :
    MvPolynomial.IsWeightedHomogeneous (fun v : (Σ d : ℕ, J d) => v.1) (symMap f p) n := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro m hm
  have hw := hp (MvPolynomial.mem_support_iff.mp hm)
  rw [Finsupp.weight_apply] at hw
  rw [symMap, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  apply MvPolynomial.IsWeightedHomogeneous.C_mul
  rw [← hw, Finsupp.sum]
  apply MvPolynomial.IsWeightedHomogeneous.prod
  intro i _
  exact (linearForm_homog i.1 _).pow _

theorem part_two {K : Type} [Field K] {I J : ℕ → Type}
    (f : ∀ d : ℕ, (I d →₀ K) →ₗ[K] (J d →₀ K)) (hf : ∀ d : ℕ, Function.Injective (f d)) :
    (∃ Ψ : MvPolynomial (Σ d : ℕ, J d) K →ₐ[K] MvPolynomial (Σ d : ℕ, I d) K,
        Ψ.comp (symMap f) = AlgHom.id K _) ∧
      Function.Injective (symMap f) ∧
      (∀ n : ℕ, ∃ Φ : weightedHomogSubmodule K I n →ₗ[K] weightedHomogSubmodule K J n,
        (∀ p : weightedHomogSubmodule K I n, (Φ p).1 = symMap f p.1) ∧
        Function.Injective Φ ∧
        Function.Surjective (fun α : weightedHomogSubmodule K J n →ₗ[K] K => α.comp Φ)) := by
  have hg : ∀ d, ∃ g : (J d →₀ K) →ₗ[K] (I d →₀ K), g.comp (f d) = LinearMap.id := fun d =>
    (f d).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hf d))
  choose g hg using hg
  have hc := symMap_comp f g hg
  have hinj : Function.Injective (symMap f) := by
    intro p q hpq
    have := congrArg (symMap g) hpq
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, hc] at this
    simpa using this
  refine ⟨⟨symMap g, hc⟩, hinj, fun n => ?_⟩
  let Φ : weightedHomogSubmodule K I n →ₗ[K] weightedHomogSubmodule K J n :=
    (symMap f).toLinearMap.restrict (fun p hp => by
      show IsWeightedHomog n (symMap f p)
      rw [homog_iff]
      exact symMap_homog f n p ((homog_iff n p).mp hp))
  have hΦ : ∀ p : weightedHomogSubmodule K I n, (Φ p).1 = symMap f p.1 := fun p => rfl
  have hΦi : Function.Injective Φ := by
    intro p q hpq
    apply Subtype.ext
    apply hinj
    rw [← hΦ, ← hΦ, hpq]
  exact ⟨Φ, hΦ, hΦi, (part_one Φ hΦi).2⟩

theorem solution' : type_of% @OMA.S_mo_332227.main := by
  refine ⟨fun T hT => part_one T hT, fun f hf => part_two f hf, fun f hf => (part_two f hf).2.2⟩

end OMA.S_mo_332227

theorem OMA.solution : type_of% @OMA.S_mo_332227.main := OMA.S_mo_332227.solution'
