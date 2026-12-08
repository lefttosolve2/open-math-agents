import OMAStatements.S_mo_288833

open OMA.S_mo_288833

open TensorProduct

namespace OMA.Aux288833

theorem mem_range_of_isAlgebraic (k : Type) [Field k] {Ω : Type} [Field Ω] [Algebra k Ω]
    (h : AlgebraicClosure k →ₐ[k] Ω) (x : Ω) (hx : IsAlgebraic k x) :
    x ∈ h.range := by
  let : Algebra (AlgebraicClosure k) Ω := h.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) Ω :=
    IsScalarTower.of_algebraMap_eq (fun c => (h.commutes c).symm)
  have hint : IsIntegral (AlgebraicClosure k) x := (hx.isIntegral).tower_top
  have hq : (minpoly (AlgebraicClosure k) x).leadingCoeff = 1 := minpoly.monic hint
  have hd : (minpoly (AlgebraicClosure k) x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible hint)
  have h0 : Polynomial.aeval x (minpoly (AlgebraicClosure k) x) = 0 := minpoly.aeval _ x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one hd, hq, Polynomial.C_1, one_mul, map_add,
    Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at h0
  refine ⟨-(minpoly (AlgebraicClosure k) x).coeff 0, ?_⟩
  show algebraMap (AlgebraicClosure k) Ω (-(minpoly (AlgebraicClosure k) x).coeff 0) = x
  rw [map_neg]
  exact h0.symm

theorem exists_target (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A]
    (p : Ideal A) [p.IsPrime] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (g : A →ₐ[k] Ω),
      RingHom.ker g.toRingHom = p := by
  let f : A →+* AlgebraicClosure (FractionRing (A ⧸ p)) :=
    (algebraMap (FractionRing (A ⧸ p)) (AlgebraicClosure (FractionRing (A ⧸ p)))).comp
      ((algebraMap (A ⧸ p) (FractionRing (A ⧸ p))).comp (Ideal.Quotient.mk p))
  let : Algebra k (AlgebraicClosure (FractionRing (A ⧸ p))) :=
    (f.comp (algebraMap k A)).toAlgebra
  refine ⟨AlgebraicClosure (FractionRing (A ⧸ p)), inferInstance, inferInstance, inferInstance,
    { f with commutes' := fun c => rfl }, ?_⟩
  ext a
  simp only [RingHom.mem_ker]
  change f a = 0 ↔ a ∈ p
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h
    have h1 : algebraMap (A ⧸ p) (FractionRing (A ⧸ p)) (Ideal.Quotient.mk p a) = 0 :=
      (algebraMap (FractionRing (A ⧸ p)) (AlgebraicClosure (FractionRing (A ⧸ p)))).injective
        (by simpa [f] using h)
    exact (IsFractionRing.injective (A ⧸ p) (FractionRing (A ⧸ p))) (by simpa using h1)
  · intro h
    simp [f, h]

theorem exists_hom (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (g : A →ₐ[k] Ω)
    (P : Ideal (A ⊗[k] AlgebraicClosure k)) [P.IsPrime]
    (hP : P.comap (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A)
      (B := AlgebraicClosure k)) = RingHom.ker g.toRingHom) :
    ∃ h : AlgebraicClosure k →ₐ[k] Ω,
      P = RingHom.ker (Algebra.TensorProduct.lift g h (fun _ _ => Commute.all _ _)).toRingHom := by
  set p : Ideal A := RingHom.ker g.toRingHom with hp
  have hpp : p.IsPrime := RingHom.ker_isPrime _
  have hle : p ≤ P.comap (algebraMap A (A ⊗[k] AlgebraicClosure k)) := hP.ge
  let : Algebra (A ⧸ p) ((A ⊗[k] AlgebraicClosure k) ⧸ P) :=
    Ideal.Quotient.algebraQuotientOfLEComap hle
  have : IsScalarTower A (A ⧸ p) ((A ⊗[k] AlgebraicClosure k) ⧸ P) :=
    IsScalarTower.of_algebraMap_eq (fun a => rfl)
  let : Algebra (A ⧸ p) Ω := (Ideal.Quotient.lift p g.toRingHom (fun a ha => ha)).toAlgebra
  have hinj : Function.Injective (algebraMap (A ⧸ p) Ω) := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hab : g a = g b := hxy
    rw [Ideal.Quotient.eq, hp, RingHom.mem_ker]
    change g (a - b) = 0
    rw [map_sub, hab, sub_self]
  have hsinj : Function.Injective
      (algebraMap (A ⧸ p) ((A ⊗[k] AlgebraicClosure k) ⧸ P)) := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hab : Ideal.Quotient.mk P (algebraMap A (A ⊗[k] AlgebraicClosure k) a) =
        Ideal.Quotient.mk P (algebraMap A (A ⊗[k] AlgebraicClosure k) b) := hxy
    rw [Ideal.Quotient.eq, ← map_sub, ← Ideal.mem_comap] at hab
    rw [Ideal.Quotient.eq]
    exact hP.le hab
  have : Module.IsTorsionFree (A ⧸ p) ((A ⊗[k] AlgebraicClosure k) ⧸ P) :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 hsinj
  have : Module.IsTorsionFree (A ⧸ p) Ω := (Module.isTorsionFree_iff_algebraMap_injective).2 hinj
  have hI : Algebra.IsIntegral A ((A ⊗[k] AlgebraicClosure k) ⧸ P) := inferInstance
  have : Algebra.IsIntegral (A ⧸ p) ((A ⊗[k] AlgebraicClosure k) ⧸ P) :=
    ⟨fun x => (hI.isIntegral x).tower_top⟩
  let ψ : ((A ⊗[k] AlgebraicClosure k) ⧸ P) →ₐ[A ⧸ p] Ω := IsAlgClosed.lift
  have hψ : Function.Injective ψ := by
    have hk : RingHom.ker ψ.toRingHom = ⊥ := by
      apply Ideal.eq_bot_of_comap_eq_bot (R := A ⧸ p)
      rw [eq_bot_iff]
      intro r hr
      rw [Ideal.mem_comap] at hr
      have : algebraMap (A ⧸ p) Ω r = 0 := by
        have := hr
        rw [RingHom.mem_ker] at this
        simpa using this
      have := hinj (this.trans (map_zero _).symm)
      simp [this]
    exact (RingHom.injective_iff_ker_eq_bot _).2 hk
  let φ : (A ⊗[k] AlgebraicClosure k) →+* Ω := ψ.toRingHom.comp (Ideal.Quotient.mk P)
  have hφA : ∀ a : A, φ (algebraMap A (A ⊗[k] AlgebraicClosure k) a) = g a := by
    intro a
    have h1 : Ideal.Quotient.mk P (algebraMap A (A ⊗[k] AlgebraicClosure k) a) =
        algebraMap (A ⧸ p) ((A ⊗[k] AlgebraicClosure k) ⧸ P) (Ideal.Quotient.mk p a) := rfl
    show ψ (Ideal.Quotient.mk P _) = g a
    rw [h1, ψ.commutes]
    rfl
  let φk : (A ⊗[k] AlgebraicClosure k) →ₐ[k] Ω :=
    { φ with
      commutes' := fun c => by
        have h2 : algebraMap k (A ⊗[k] AlgebraicClosure k) c =
            algebraMap A (A ⊗[k] AlgebraicClosure k) (algebraMap k A c) :=
          IsScalarTower.algebraMap_apply k A _ c
        show φ (algebraMap k _ c) = algebraMap k Ω c
        rw [h2, hφA, g.commutes] }
  refine ⟨φk.comp Algebra.TensorProduct.includeRight, ?_⟩
  have hL : Algebra.TensorProduct.lift g (φk.comp Algebra.TensorProduct.includeRight)
      (fun _ _ => Commute.all _ _) = φk := by
    apply Algebra.TensorProduct.ext
    · ext a
      simp [φk]
      exact (hφA a).symm
    · ext x
      simp
  rw [hL]
  ext x
  rw [RingHom.mem_ker]
  show x ∈ P ↔ ψ (Ideal.Quotient.mk P x) = 0
  rw [map_eq_zero_iff ψ hψ, Ideal.Quotient.eq_zero_iff_mem]

theorem exists_prime_over (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A]
    (p : Ideal A) [p.IsPrime] :
    ∃ P : Ideal (A ⊗[k] AlgebraicClosure k), P.IsPrime ∧
      P.comap (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A)
        (B := AlgebraicClosure k)) = p := by
  obtain ⟨Ω, _, _, _, g, hg⟩ := exists_target k A p
  let h : AlgebraicClosure k →ₐ[k] Ω := IsAlgClosed.lift
  refine ⟨RingHom.ker (Algebra.TensorProduct.lift g h (fun _ _ => Commute.all _ _)).toRingHom,
    RingHom.ker_isPrime _, ?_⟩
  rw [← hg]
  ext a
  simp [RingHom.mem_ker, Ideal.mem_comap]

theorem exists_aut (k : Type) [Field k] {Ω : Type} [Field Ω] [Algebra k Ω]
    (h1 h2 : AlgebraicClosure k →ₐ[k] Ω) :
    ∃ σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k, h1.comp σ.toAlgHom = h2 := by
  have hmem : ∀ y, h2 y ∈ h1.range := fun y =>
    mem_range_of_isAlgebraic k h1 _ (IsAlgebraic.algHom h2 (Algebra.IsAlgebraic.isAlgebraic y))
  have hinj1 : Function.Injective h1 := h1.toRingHom.injective
  let f : AlgebraicClosure k →ₐ[k] AlgebraicClosure k :=
    ((AlgEquiv.ofInjective h1 hinj1).symm : h1.range →ₐ[k] AlgebraicClosure k).comp
      (h2.codRestrict h1.range hmem)
  have hf : ∀ y, h1 (f y) = h2 y := by
    intro y
    have key : ((AlgEquiv.ofInjective h1 hinj1
        ((AlgEquiv.ofInjective h1 hinj1).symm ⟨h2 y, hmem y⟩) : h1.range) : Ω) = h2 y := by
      rw [AlgEquiv.apply_symm_apply]
    rw [AlgEquiv.ofInjective_apply] at key
    exact key
  have hb : Function.Bijective f := Algebra.IsAlgebraic.algHom_bijective f
  refine ⟨AlgEquiv.ofBijective f hb, ?_⟩
  ext y
  simpa using hf y

end OMA.Aux288833


theorem OMA.solution : type_of% @OMA.S_mo_288833.main := by
  intro k _ A _ _
  refine ⟨fun p hp => OMA.Aux288833.exists_prime_over k A p, ?_⟩
  intro P Q hP hQ
  constructor
  · intro hPQ
    have hpp : (P.comap (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A)
        (B := AlgebraicClosure k))).IsPrime := Ideal.comap_isPrime _ _
    obtain ⟨Ω, _, _, _, g, hg⟩ := OMA.Aux288833.exists_target k A
      (P.comap (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := A)
        (B := AlgebraicClosure k)))
    obtain ⟨h1, hP1⟩ := OMA.Aux288833.exists_hom k A Ω g P hg.symm
    obtain ⟨h2, hQ2⟩ := OMA.Aux288833.exists_hom k A Ω g Q (hPQ.symm.trans hg.symm)
    obtain ⟨σ, hσ⟩ := OMA.Aux288833.exists_aut k h1 h2
    refine ⟨σ, ?_⟩
    have hL : (Algebra.TensorProduct.lift g h1 (fun _ _ => Commute.all _ _)).comp
        (Algebra.TensorProduct.map (AlgHom.id k A) σ.toAlgHom) =
        Algebra.TensorProduct.lift g h2 (fun _ _ => Commute.all _ _) := by
      apply Algebra.TensorProduct.ext
      · ext a
        simp
      · ext x
        simp [← hσ]
    rw [hP1, hQ2]
    ext x
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
    show Algebra.TensorProduct.lift g h2 (fun _ _ => Commute.all _ _) x = 0 ↔
      Algebra.TensorProduct.lift g h1 (fun _ _ => Commute.all _ _)
        (Algebra.TensorProduct.map (AlgHom.id k A) σ.toAlgHom x) = 0
    rw [← DFunLike.congr_fun hL x]
    rfl
  · rintro ⟨σ, hσ⟩
    ext x
    rw [Ideal.mem_comap, Ideal.mem_comap, hσ, Ideal.mem_comap]
    simp
