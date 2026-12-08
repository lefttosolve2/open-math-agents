import OMAStatements.S_mo_288833

open TensorProduct
namespace PrimeOrbits

private noncomputable def embed (R S : Type) [Field R] [Field S] [Algebra R S]
    [Algebra.IsAlgebraic R S] : S →ₐ[R] AlgebraicClosure R := IsAlgClosed.lift

-- Compare the two maps in one field, even if the base is imperfect.
private theorem realize {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] (p : Ideal A) [p.IsPrime] (P : Ideal B) [P.IsPrime]
    [P.LiesOver p] :
    ∃ f : B →+* AlgebraicClosure p.ResidueField,
      (∀ x, f x = 0 ↔ x ∈ P) ∧ ∀ a, f (algebraMap A B a) =
        algebraMap p.ResidueField (AlgebraicClosure p.ResidueField) (algebraMap A p.ResidueField a) := by
  let := Localization.AtPrime.algebraOfLiesOver p P
  let j : P.ResidueField →ₐ[p.ResidueField] AlgebraicClosure p.ResidueField := embed _ _
  refine ⟨j.toRingHom.comp (algebraMap B P.ResidueField), ?_, ?_⟩
  · intro x
    change j (algebraMap B P.ResidueField x) = 0 ↔ _
    rw [map_eq_zero_iff j j.injective, Ideal.algebraMap_residueField_eq_zero]
  · intro a
    change j (algebraMap B P.ResidueField (algebraMap A B a)) = _
    rw [← IsScalarTower.algebraMap_apply A B P.ResidueField,
      IsScalarTower.algebraMap_apply A p.ResidueField P.ResidueField, j.commutes]

private theorem conjugate {k K L : Type} [Field k] [Field K] [Field L]
    [Algebra k K] [Normal k K] (i j : K →+* L)
    (h : ∀ a, i (algebraMap k K a) = j (algebraMap k K a)) :
    ∃ σ : K ≃ₐ[k] K, ∀ x, i (σ x) = j x := by
  let := i.toAlgebra
  let := (i.comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g : K →ₐ[k] L := { j with commutes' := fun x => (h x).symm }
  exact ⟨g.restrictNormal' K, fun x => g.restrictNormal_commutes K x⟩

end PrimeOrbits

open Algebra.TensorProduct PrimeOrbits

theorem OMA.solution : type_of% @OMA.S_mo_288833.main := by
  intro k _ A _ _
  let K := AlgebraicClosure k
  let B := A ⊗[k] K
  constructor
  · intro p hp
    have inj : Function.Injective (algebraMap A B) :=
      includeLeft_injective (S := A) (algebraMap k K).injective
    obtain ⟨P, -, hP, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal B)
      (by rw [← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).mp inj]; exact bot_le)
    exact ⟨P, hP, he⟩
  intro P Q hP hQ
  constructor
  · intro h
    let p := P.comap (algebraMap A B)
    have hp : p.IsPrime := Ideal.comap_isPrime _ _
    have hpP : P.LiesOver p := (Ideal.liesOver_iff _ _).mpr rfl
    have hpQ : Q.LiesOver p := (Ideal.liesOver_iff _ _).mpr h
    obtain ⟨f, hf, fa⟩ := realize p P
    obtain ⟨g, hg, ga⟩ := realize p Q
    have eq (a : A) : f (a ⊗ₜ[k] (1 : K)) = g (a ⊗ₜ[k] (1 : K)) :=
      (fa a).trans (ga a).symm
    let r : K →+* B := includeRight.toRingHom
    obtain ⟨σ, hσ⟩ := conjugate (k := k) (f.comp r) (g.comp r) (by
      intro a
      change f ((1 : A) ⊗ₜ[k] algebraMap k K a) = g ((1 : A) ⊗ₜ[k] algebraMap k K a)
      simpa only [Algebra.algebraMap_eq_smul_one, smul_tmul] using eq (algebraMap k A a))
    refine ⟨σ, ?_⟩
    let T := Algebra.TensorProduct.map (AlgHom.id k A) σ.toAlgHom
    have comp (x : B) : f (T x) = g x := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b =>
        change f (a ⊗ₜ[k] σ b) = g (a ⊗ₜ[k] b)
        have mul (c : K) : a ⊗ₜ[k] c = (a ⊗ₜ[k] (1 : K)) * (1 ⊗ₜ[k] c) := by simp
        rw [mul (σ b), mul b, map_mul, map_mul, eq]
        exact congrArg (g (a ⊗ₜ[k] (1 : K)) * ·) (hσ b)
    ext x
    change x ∈ Q ↔ T x ∈ P
    rw [← hf, ← hg, comp]
  · rintro ⟨σ, rfl⟩
    ext a
    simp [Ideal.mem_comap]
