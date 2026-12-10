import OMAStatements.S_mo_209739

-- Crux: For every field k, commutative k-algebras B and C, index types ι and κ,
-- and families p : ι → (B →ₐ[k] k) and q : κ → (C →ₐ[k] k), assume
-- (∀ b b′ : B, (∀ i : ι, p i b = p i b′) → b = b′) and
-- (∀ c c′ : C, (∀ j : κ, q j c = q j c′) → c = c′).
-- Then ∀ u v : B ⊗[k] C,
-- (∀ i : ι, ∀ j : κ, Algebra.TensorProduct.productMap (p i) (q j) u =
--   Algebra.TensorProduct.productMap (p i) (q j) v) → u = v.

open scoped TensorProduct

private theorem point_ext {k B : Type*} [Field k] [IsAlgClosed k]
    [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B] {u v : B}
    (h : ∀ x : B →ₐ[k] k, x u = x v) : u = v := by
  letI : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  have hnil : u - v ∈ nilradical B := by
    change u - v ∈ (⊥ : Ideal B).radical
    rw [Ideal.radical_eq_jacobson, Ideal.jacobson_bot, Ring.jacobson_eq_sInf_isMaximal]
    apply Ideal.mem_sInf.mpr
    intro I hI
    letI : I.IsMaximal := hI
    letI : Field (B ⧸ I) := Ideal.Quotient.field I
    letI : Module.Finite k (B ⧸ I) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ I)
    let e : (B ⧸ I) →ₐ[k] k := IsAlgClosed.lift
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    apply e.injective
    rw [map_zero]
    simpa using sub_eq_zero.mpr (h (e.comp (Ideal.Quotient.mkₐ k I)))
  apply sub_eq_zero.mp
  simpa [nilradical_eq_zero] using hnil

private theorem tensor_point_ext {k B C ι κ : Type*} [Field k]
    [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
    (p : ι → B →ₐ[k] k) (q : κ → C →ₐ[k] k)
    (hp : ∀ {b b' : B}, (∀ i, p i b = p i b') → b = b')
    (hq : ∀ {c c' : C}, (∀ j, q j c = q j c') → c = c')
    {u v : B ⊗[k] C}
    (h : ∀ i j, Algebra.TensorProduct.productMap (p i) (q j) u =
      Algebra.TensorProduct.productMap (p i) (q j) v) : u = v := by
  classical
  let basis := Module.Free.chooseBasis k B
  let coords := TensorProduct.equivFinsuppOfBasisLeft (N := C) basis
  let specialize (j : κ) : B ⊗[k] C →ₐ[k] B :=
    Algebra.TensorProduct.productMap (AlgHom.id k B) ((Algebra.ofId k B).comp (q j))
  have hspec (j : κ) : specialize j u = specialize j v := by
    apply hp
    intro i
    have heval : (p i).comp (specialize j) = Algebra.TensorProduct.productMap (p i) (q j) := by
      apply Algebra.TensorProduct.ext'
      intro b c
      simp [specialize]
    simpa only [← AlgHom.comp_apply, heval] using h i j
  have hcoord (j : κ) (t : B ⊗[k] C) (i : Module.Free.ChooseBasisIndex k B) :
      q j (coords t i) = basis.coord i (specialize j t) := by
    induction t with
    | zero => simp
    | tmul b c =>
        dsimp only [coords, specialize]
        rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply,
          Algebra.TensorProduct.productMap_apply_tmul]
        change q j (basis.repr b i • c) =
          basis.coord i (b * algebraMap k B (q j c))
        rw [mul_comm b, ← Algebra.smul_def, map_smul, map_smul]
        simp [smul_eq_mul, mul_comm]
    | add t t' ht ht' => simp [ht, ht']
  apply coords.injective
  ext i
  apply hq
  intro j
  rw [hcoord, hcoord, hspec]

open OMA.S_mo_209739
open Algebra.TensorProduct (productMap)

theorem OMA.solution : type_of% @OMA.S_mo_209739.main := by
  intro k H A _ _ _ _ _ _ _ _ _ _ _ _ _ m h_unit h_assoc h_regular
  classical
  choose f hf using h_regular
  have sepH {u v : H} (he : ∀ g : H →ₐ[k] k, g u = g v) : u = v := point_ext he
  have sepA {u v : A} (he : ∀ x : A →ₐ[k] k, x u = x v) : u = v := point_ext he
  have sepHA {u v : H ⊗[k] A}
      (he : ∀ g x, productMap g x u = productMap g x v) : u = v :=
    tensor_point_ext (fun g => g) (fun x => x) (@sepH) (@sepA) he
  let ρ : A →ₐ[k] H ⊗[k] A :=
    { toFun := f
      map_one' := by
        apply sepHA
        intro g x
        simp only [hf, map_one]
      map_mul' a b := by
        apply sepHA
        intro g x
        simp only [hf, map_mul]
      map_zero' := by
        apply sepHA
        intro g x
        simp only [hf, map_zero]
      map_add' a b := by
        apply sepHA
        intro g x
        simp only [hf, map_add]
      commutes' c := by
        apply sepHA
        intro g x
        simp only [hf, AlgHom.commutes] }
  have hρ (g : H →ₐ[k] k) (x : A →ₐ[k] k) :
      (productMap g x).comp ρ = m g x := AlgHom.ext fun a => hf a g x
  refine ⟨ρ, ⟨?_, ?_⟩, hρ⟩
  · let ε := Bialgebra.counitAlgHom k H
    let unitMap := (Algebra.TensorProduct.lid k A).toAlgHom.comp
      (Algebra.TensorProduct.map ε (AlgHom.id k A))
    apply AlgHom.ext
    intro a
    apply sepA
    intro x
    have heval : x.comp unitMap = productMap ε x := by
      apply Algebra.TensorProduct.ext'
      intro b c
      simp [unitMap, smul_eq_mul]
    change (x.comp unitMap) (ρ a) = x a
    rw [heval]
    exact (hf a ε x).trans (AlgHom.congr_fun (h_unit x) a)
  · let α := (Algebra.TensorProduct.assoc k k k H H A).toAlgHom
    let Δ := Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k A)
    let actionMap := Algebra.TensorProduct.map (AlgHom.id k H) ρ
    apply AlgHom.ext
    intro a
    apply (tensor_point_ext (fun g : H →ₐ[k] k => g)
      (fun p : (H →ₐ[k] k) × (A →ₐ[k] k) => productMap p.1 p.2) (@sepH)
      (fun he => sepHA fun h x => he (h, x)))
    rintro g ⟨h, x⟩
    let evaluate := productMap g (productMap h x)
    have hassoc : evaluate.comp α = productMap (productMap g h) x := by
      apply AlgHom.toLinearMap_injective
      apply TensorProduct.ext_threefold
      intro b c d
      simp [evaluate, α, mul_assoc]
    have hleft : evaluate.comp (α.comp Δ) = productMap (mulPoint g h) x := by
      rw [← AlgHom.comp_assoc, hassoc]
      apply Algebra.TensorProduct.ext'
      intro b c
      simp [Δ, mulPoint]
    have hright : evaluate.comp actionMap = productMap g (m h x) := by
      apply Algebra.TensorProduct.ext'
      intro b c
      simp [evaluate, actionMap, ← AlgHom.comp_apply, hρ]
    change (evaluate.comp (α.comp Δ)) (ρ a) = (evaluate.comp actionMap) (ρ a)
    rw [hleft, hright]
    exact (hf a (mulPoint g h) x).trans
      ((AlgHom.congr_fun (h_assoc g h x) a).trans (hf a g (m h x)).symm)
