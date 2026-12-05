import OMAStatements.S_mo_410290

open scoped TensorProduct

namespace OMA.P_mo_410290

open OMA.S_mo_410290

universe u

private lemma finiteType_tensor_self {B A : Type u} [CommRing B] [CommRing A]
    [Algebra ℂ B] [Algebra ℂ A] [Algebra B A] [IsScalarTower ℂ B A]
    [Algebra.FiniteType ℂ A] : Algebra.FiniteType ℂ (A ⊗[B] A) := by
  have _ : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType ℂ B A
  have _ : Algebra.FiniteType A (A ⊗[B] A) := inferInstance
  exact Algebra.FiniteType.trans (R := ℂ) (S := A) (A := A ⊗[B] A) inferInstance inferInstance

private lemma maximal_mem_diff_aux {B A F : Type u} [CommRing B] [CommRing A] [Field F]
    [Algebra ℂ B] [Algebra ℂ A] [Algebra B A] [IsScalarTower ℂ B A]
    [Algebra ℂ F] [Algebra.FiniteType ℂ F]
    (hinj : Function.Injective (PrimeSpectrum.comap (algebraMap B A)))
    (mkM : A ⊗[B] A →ₐ[ℂ] F) (a : A) :
    mkM (a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a) = 0 := by
  have _ : Module.Finite ℂ F := finite_of_finite_type_of_isJacobsonRing ℂ F
  have _ : Algebra.IsIntegral ℂ F := Algebra.IsIntegral.of_finite ℂ F
  have hsurj : Function.Surjective (algebraMap ℂ F) :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ)).2
  let φ₁ : A →ₐ[ℂ] F :=
    mkM.comp ((Algebra.TensorProduct.includeLeft (R := B) (S := B) (A := A) (B := A)).restrictScalars ℂ)
  let φ₂ : A →ₐ[ℂ] F :=
    mkM.comp ((Algebra.TensorProduct.includeRight (R := B) (A := A) (B := A)).restrictScalars ℂ)
  let p₁ : PrimeSpectrum A := ⟨RingHom.ker φ₁.toRingHom, RingHom.ker_isPrime _⟩
  let p₂ : PrimeSpectrum A := ⟨RingHom.ker φ₂.toRingHom, RingHom.ker_isPrime _⟩
  have hcomap : PrimeSpectrum.comap (algebraMap B A) p₁ =
      PrimeSpectrum.comap (algebraMap B A) p₂ := by
    apply PrimeSpectrum.ext
    ext b
    change φ₁ (algebraMap B A b) = 0 ↔ φ₂ (algebraMap B A b) = 0
    have hEq : φ₁ (algebraMap B A b) = φ₂ (algebraMap B A b) := by
      change mkM (algebraMap B A b ⊗ₜ[B] (1 : A)) =
        mkM ((1 : A) ⊗ₜ[B] algebraMap B A b)
      have htmul : algebraMap B A b ⊗ₜ[B] (1 : A) = (1 : A) ⊗ₜ[B] algebraMap B A b := by
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      rw [htmul]
    rw [hEq]
  have hp_eq : p₁ = p₂ := hinj hcomap
  obtain ⟨c, hc⟩ := hsurj (φ₁ a)
  have hmem1 : a - algebraMap ℂ A c ∈ p₁.asIdeal := by
    change φ₁ (a - algebraMap ℂ A c) = 0
    rw [map_sub, AlgHom.commutes, hc, sub_self]
  have hmem2 : a - algebraMap ℂ A c ∈ p₂.asIdeal := hp_eq ▸ hmem1
  have hφ2 : φ₂ a = φ₁ a := by
    have h0 : φ₂ (a - algebraMap ℂ A c) = 0 := hmem2
    rw [map_sub, AlgHom.commutes, hc, sub_eq_zero] at h0
    exact h0
  rw [map_sub]
  change φ₁ a - φ₂ a = 0
  rw [hφ2, sub_self]

private lemma maximal_mem_diff_of_injective {B A : Type u} [CommRing B] [CommRing A]
    [Algebra ℂ B] [Algebra ℂ A] [Algebra B A] [IsScalarTower ℂ B A]
    [Algebra.FiniteType ℂ A]
    (hinj : Function.Injective (PrimeSpectrum.comap (algebraMap B A)))
    (M : Ideal (A ⊗[B] A)) [M.IsMaximal] (a : A) :
    a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a ∈ M := by
  have _ : Algebra.FiniteType ℂ (A ⊗[B] A) := finiteType_tensor_self
  let mkM : A ⊗[B] A →ₐ[ℂ] ((A ⊗[B] A) ⧸ M) := Ideal.Quotient.mkₐ ℂ M
  have hft_quot : Algebra.FiniteType ℂ ((A ⊗[B] A) ⧸ M) :=
    Algebra.FiniteType.of_surjective mkM Ideal.Quotient.mk_surjective
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact @maximal_mem_diff_aux B A ((A ⊗[B] A) ⧸ M) _ _ (Ideal.Quotient.field M)
    _ _ _ _ _ hft_quot hinj mkM a

private lemma nontrivial_tensor_fields {k₀ k₁ k₂ : Type u} [Field k₀] [Field k₁] [Field k₂]
    [Algebra k₀ k₁] [Algebra k₀ k₂] : Nontrivial (k₁ ⊗[k₀] k₂) := by
  have b₁ := Module.Free.chooseBasis k₀ k₁
  have b₂ := Module.Free.chooseBasis k₀ k₂
  let b := b₁.tensorProduct b₂
  have h1 : Nonempty (Module.Free.ChooseBasisIndex k₀ k₁) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact one_ne_zero (b₁.ext_elem fun i => (IsEmpty.false i).elim)
  have h2 : Nonempty (Module.Free.ChooseBasisIndex k₀ k₂) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact one_ne_zero (b₂.ext_elem fun i => (IsEmpty.false i).elim)
  refine ⟨⟨b (Classical.choice h1, Classical.choice h2), 0, ?_⟩⟩
  exact b.ne_zero _

private lemma eq_of_comap_eq_with_alg {B A k₀ k₁ k₂ : Type u}
    [CommRing B] [CommRing A] [Algebra B A]
    [Field k₀] [Field k₁] [Field k₂]
    [Algebra B k₀] [Algebra B k₁] [Algebra B k₂]
    [Algebra A k₁] [Algebra A k₂]
    [IsScalarTower B A k₁] [IsScalarTower B A k₂]
    [Algebra k₀ k₁] [Algebra k₀ k₂]
    [IsScalarTower B k₀ k₁] [IsScalarTower B k₀ k₂]
    (p₁ p₂ : PrimeSpectrum A)
    (hker_alg1 : ∀ a : A, algebraMap A k₁ a = 0 ↔ a ∈ p₁.asIdeal)
    (hker_alg2 : ∀ a : A, algebraMap A k₂ a = 0 ↔ a ∈ p₂.asIdeal)
    (hnil : ∀ a : A, IsNilpotent (a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a)) :
    p₁ = p₂ := by
  have _ : Nontrivial (k₁ ⊗[k₀] k₂) := nontrivial_tensor_fields
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (k₁ ⊗[k₀] k₂)
  let g₁ : A →ₐ[B] (k₁ ⊗[k₀] k₂) :=
    ((Algebra.TensorProduct.includeLeft (R := k₀) (S := k₀) (A := k₁) (B := k₂)).restrictScalars B).comp
      (IsScalarTower.toAlgHom B A k₁)
  let g₂ : A →ₐ[B] (k₁ ⊗[k₀] k₂) :=
    ((Algebra.TensorProduct.includeRight (R := k₀) (A := k₁) (B := k₂)).restrictScalars B).comp
      (IsScalarTower.toAlgHom B A k₂)
  let ψ : A ⊗[B] A →ₐ[B] (k₁ ⊗[k₀] k₂) :=
    Algebra.TensorProduct.lift g₁ g₂ (fun _ _ => Commute.all _ _)
  let P : Ideal (A ⊗[B] A) := m.comap ψ.toRingHom
  have hP_prime : P.IsPrime := Ideal.IsPrime.comap ψ.toRingHom
  have hker1 : ∀ a : A, a ⊗ₜ[B] (1 : A) ∈ P ↔ a ∈ p₁.asIdeal := by
    intro a
    change ψ (a ⊗ₜ[B] (1 : A)) ∈ m ↔ a ∈ p₁.asIdeal
    have hψ1 : ψ (a ⊗ₜ[B] (1 : A)) = g₁ a := by
      simp [ψ]
    rw [hψ1]
    have hbot : m.comap (Algebra.TensorProduct.includeLeft (R := k₀) (S := k₀) (A := k₁) (B := k₂)).toRingHom = ⊥ :=
      Ideal.eq_bot_of_prime _
    change algebraMap A k₁ a ∈ m.comap
        (Algebra.TensorProduct.includeLeft (R := k₀) (S := k₀) (A := k₁) (B := k₂)).toRingHom ↔ _
    rw [hbot, Ideal.mem_bot]
    exact hker_alg1 a
  have hker2 : ∀ a : A, (1 : A) ⊗ₜ[B] a ∈ P ↔ a ∈ p₂.asIdeal := by
    intro a
    change ψ ((1 : A) ⊗ₜ[B] a) ∈ m ↔ a ∈ p₂.asIdeal
    have hψ2 : ψ ((1 : A) ⊗ₜ[B] a) = g₂ a := by
      simp [ψ]
    rw [hψ2]
    have hbot : m.comap (Algebra.TensorProduct.includeRight (R := k₀) (A := k₁) (B := k₂)).toRingHom = ⊥ :=
      Ideal.eq_bot_of_prime _
    change algebraMap A k₂ a ∈ m.comap
        (Algebra.TensorProduct.includeRight (R := k₀) (A := k₁) (B := k₂)).toRingHom ↔ _
    rw [hbot, Ideal.mem_bot]
    exact hker_alg2 a
  apply PrimeSpectrum.ext
  ext a
  have hdiff : a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a ∈ P := by
    obtain ⟨k, hk⟩ := hnil a
    exact hP_prime.mem_of_pow_mem k (by rw [hk]; exact P.zero_mem)
  rw [← hker1 a, ← hker2 a]
  constructor
  · intro ha
    have := P.sub_mem ha hdiff
    simpa only [sub_sub_cancel] using this
  · intro ha
    have := P.add_mem hdiff ha
    simpa only [sub_add_cancel] using this

private lemma eq_of_comap_eq_aux {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
    (hnil : ∀ a : A, IsNilpotent (a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a))
    (p₁ p₂ : PrimeSpectrum A)
    (hEq : PrimeSpectrum.comap (algebraMap B A) p₁ = PrimeSpectrum.comap (algebraMap B A) p₂) :
    p₁ = p₂ := by
  let q : PrimeSpectrum B := PrimeSpectrum.comap (algebraMap B A) p₁
  let k₀ := q.asIdeal.ResidueField
  let k₁ := p₁.asIdeal.ResidueField
  let k₂ := p₂.asIdeal.ResidueField
  have h1 : q.asIdeal = p₁.asIdeal.comap (algebraMap B A) := rfl
  have h2 : q.asIdeal = p₂.asIdeal.comap (algebraMap B A) := congrArg PrimeSpectrum.asIdeal hEq
  let f₁ : k₀ →+* k₁ := Ideal.ResidueField.map q.asIdeal p₁.asIdeal (algebraMap B A) h1
  let f₂ : k₀ →+* k₂ := Ideal.ResidueField.map q.asIdeal p₂.asIdeal (algebraMap B A) h2
  let alg1 : Algebra k₀ k₁ := f₁.toAlgebra
  let alg2 : Algebra k₀ k₂ := f₂.toAlgebra
  have htower1 : @IsScalarTower B k₀ k₁ _ alg1.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq B k₀ k₁ _ _ _ _ alg1 _ fun b => by
      change algebraMap B k₁ b = f₁ (algebraMap B k₀ b)
      rw [IsScalarTower.algebraMap_apply B A k₁ b]
      exact (Ideal.ResidueField.map_algebraMap q.asIdeal p₁.asIdeal (algebraMap B A) h1 b).symm
  have htower2 : @IsScalarTower B k₀ k₂ _ alg2.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq B k₀ k₂ _ _ _ _ alg2 _ fun b => by
      change algebraMap B k₂ b = f₂ (algebraMap B k₀ b)
      rw [IsScalarTower.algebraMap_apply B A k₂ b]
      exact (Ideal.ResidueField.map_algebraMap q.asIdeal p₂.asIdeal (algebraMap B A) h2 b).symm
  exact @eq_of_comap_eq_with_alg B A k₀ k₁ k₂ _ _ _ _ _ _ _ _ _ _ _ _ _
    alg1 alg2 htower1 htower2 p₁ p₂
    (fun _ => Ideal.algebraMap_residueField_eq_zero)
    (fun _ => Ideal.algebraMap_residueField_eq_zero) hnil

theorem solution :
    ∀ (B A : Type u) [CommRing B] [CommRing A] [Algebra ℂ B] [Algebra ℂ A]
      [Algebra B A] [IsScalarTower ℂ B A]
      [Algebra.FiniteType ℂ B] [Algebra.FiniteType ℂ A] [IsReduced A] [IsReduced B],
      Function.Injective (PrimeSpectrum.comap (algebraMap B A)) ↔
        ∀ a : A, IsNilpotent (a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a) := by
  intro B A _ _ _ _ _ _ _ _ _ _
  constructor
  · intro hinj a
    have _ : Algebra.FiniteType ℂ (A ⊗[B] A) := finiteType_tensor_self
    have hjac : IsJacobsonRing (A ⊗[B] A) := isJacobsonRing_of_finiteType (A := ℂ)
    have hmem_jac : a ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] a ∈ Ideal.jacobson (⊥ : Ideal (A ⊗[B] A)) := by
      rw [Ideal.jacobson, Submodule.mem_sInf]
      rintro M ⟨_, hM⟩
      exact @maximal_mem_diff_of_injective B A _ _ _ _ _ _ _ hinj M hM a
    have hrad : (⊥ : Ideal (A ⊗[B] A)).radical = Ideal.jacobson (⊥ : Ideal (A ⊗[B] A)) := by
      rw [← Ideal.jacobson_radical_eq_jacobson]
      exact ((isJacobsonRing_iff.mp hjac) (⊥ : Ideal (A ⊗[B] A)).radical
        (Ideal.radical_isRadical _)).symm
    rw [← hrad] at hmem_jac
    obtain ⟨n, hn⟩ := hmem_jac
    exact ⟨n, Ideal.mem_bot.mp hn⟩
  · intro hnil p₁ p₂ hEq
    exact eq_of_comap_eq_aux hnil p₁ p₂ hEq

end OMA.P_mo_410290

theorem OMA.solution : type_of% @OMA.S_mo_410290.main := OMA.P_mo_410290.solution
