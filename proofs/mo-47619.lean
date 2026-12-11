import OMAStatements.S_mo_47619

open OMA.S_mo_47619

namespace OMA.P_mo_47619

open scoped Pointwise TensorProduct nonZeroDivisors
open IsLocalRing

section AdicMap

variable {A : Type*} {B : Type*} {C : Type*}
  [CommRing A] [CommRing B] [CommRing C]

private lemma adicMap_pow_le {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} (f : A →+* B)
    (hIJ : I.map f ≤ J) (n : ℕ) : I ^ n ≤ Ideal.comap f (J ^ n) :=
  Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact pow_le_pow_left' hIJ n)

private lemma adicMap_compat {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} (f : A →+* B) (hIJ : I.map f ≤ J)
    {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow J hmn).comp
        ((Ideal.quotientMap (J ^ n) f (adicMap_pow_le f hIJ n)).comp
          (AdicCompletion.evalₐ I n).toRingHom) =
      (Ideal.quotientMap (J ^ m) f (adicMap_pow_le f hIJ m)).comp
        (AdicCompletion.evalₐ I m).toRingHom := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  let b := AdicCompletion.of I A a
  have hn : x.val n = b.val n := by
    apply (Ideal.quotientEquivAlgOfEq A (Ideal.mul_top (I ^ n))).injective
    change AdicCompletion.evalₐ I n x = AdicCompletion.evalₐ I n b
    simpa [b] using ha.symm
  have hm : x.val m = b.val m := by
    rw [← x.property hmn, ← b.property hmn, hn]
  have hma : AdicCompletion.evalₐ I m x = Ideal.Quotient.mk (I ^ m) a := by
    have he : AdicCompletion.evalₐ I m x = AdicCompletion.evalₐ I m b :=
      congrArg (Ideal.quotientEquivAlgOfEq A (Ideal.mul_top (I ^ m))) hm
    simpa [b] using he
  change Ideal.Quotient.factorPow J hmn
    (Ideal.quotientMap (J ^ n) f (adicMap_pow_le f hIJ n) (AdicCompletion.evalₐ I n x)) =
    Ideal.quotientMap (J ^ m) f (adicMap_pow_le f hIJ m) (AdicCompletion.evalₐ I m x)
  rw [← ha, hma]
  simp [Ideal.Quotient.factorPow]

noncomputable def adicMap {I : Ideal A} {J : Ideal B} (f : A →+* B)
    (hIJ : I.map f ≤ J) : AdicCompletion I A →+* AdicCompletion J B :=
  AdicCompletion.liftRingHom J
    (fun n ↦ (Ideal.quotientMap (J ^ n) f (adicMap_pow_le f hIJ n)).comp
      (AdicCompletion.evalₐ I n).toRingHom)
    (fun hmn ↦ adicMap_compat f hIJ hmn)

@[simp]
lemma evalₐ_adicMap {I : Ideal A} {J : Ideal B} (f : A →+* B) (hIJ : I.map f ≤ J)
    (n : ℕ) (x : AdicCompletion I A) :
    AdicCompletion.evalₐ J n (adicMap f hIJ x) =
      Ideal.quotientMap (J ^ n) f (adicMap_pow_le f hIJ n) (AdicCompletion.evalₐ I n x) :=
  AdicCompletion.evalₐ_liftRingHom J
    (fun n ↦ (Ideal.quotientMap (J ^ n) f (adicMap_pow_le f hIJ n)).comp
      (AdicCompletion.evalₐ I n).toRingHom)
    (fun hmn ↦ adicMap_compat f hIJ hmn) n x

@[simp]
lemma adicMap_of {I : Ideal A} {J : Ideal B} (f : A →+* B) (hIJ : I.map f ≤ J) (a : A) :
    adicMap f hIJ (AdicCompletion.of I A a) = AdicCompletion.of J B (f a) := by
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  simp

private lemma adicMap_congr {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} {f g : A →+* B}
    (hf : I.map f ≤ J) (hg : I.map g ≤ J) (h : f = g) :
    adicMap f hf = adicMap g hg := by
  subst h; rfl

lemma adicMap_id (I : Ideal A) :
    adicMap (RingHom.id A) (le_of_eq (Ideal.map_id I)) = RingHom.id (AdicCompletion I A) := by
  refine RingHom.ext fun x ↦ ?_
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  simp only [RingHom.id_apply, evalₐ_adicMap]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [← ha, Ideal.quotientMap_mk, RingHom.id_apply]

lemma adicMap_comp {I : Ideal A} {J : Ideal B} {K : Ideal C}
    (f : A →+* B) (g : B →+* C) (hIJ : I.map f ≤ J) (hJK : J.map g ≤ K) :
    adicMap (g.comp f) (by rw [← Ideal.map_map]; exact (Ideal.map_mono hIJ).trans hJK) =
      (adicMap g hJK).comp (adicMap f hIJ) := by
  refine RingHom.ext fun x ↦ ?_
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  simp only [RingHom.coe_comp, Function.comp_apply, evalₐ_adicMap]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  rw [← ha]
  simp

end AdicMap

section CompletionMapLemmas

variable {A : Type*} {B : Type*} {C : Type*}
  [CommRing A] [CommRing B] [CommRing C]
  [IsLocalRing A] [IsLocalRing B] [IsLocalRing C]

lemma completionMap_eq_adicMap (f : A →+* B) [IsLocalHom f] :
    completionMap f = adicMap f (IsLocalRing.map_maximalIdeal_le f) := by
  refine RingHom.ext fun x ↦ ?_
  refine AdicCompletion.ext_evalₐ fun n ↦ ?_
  rw [evalₐ_adicMap]
  unfold completionMap
  dsimp only
  exact AdicCompletion.evalₐ_liftRingHom (maximalIdeal B) _
    (fun hmn ↦ adicMap_compat f (IsLocalRing.map_maximalIdeal_le f) hmn) n x

@[simp]
lemma completionMap_of (f : A →+* B) [IsLocalHom f] (a : A) :
    completionMap f (AdicCompletion.of (maximalIdeal A) A a) =
      AdicCompletion.of (maximalIdeal B) B (f a) := by
  rw [completionMap_eq_adicMap, adicMap_of]

lemma completionMap_id :
    completionMap (RingHom.id A) = RingHom.id (LocalCompletion A) := by
  rw [completionMap_eq_adicMap]
  exact adicMap_id (maximalIdeal A)

lemma completionMap_comp (f : A →+* B) (g : B →+* C) [IsLocalHom f] [IsLocalHom g] :
    completionMap (g.comp f) = (completionMap g).comp (completionMap f) := by
  rw [completionMap_eq_adicMap, completionMap_eq_adicMap, completionMap_eq_adicMap]
  exact adicMap_comp f g (IsLocalRing.map_maximalIdeal_le f) (IsLocalRing.map_maximalIdeal_le g)

noncomputable def completionRingEquiv (e : A ≃+* B)
    [IsLocalHom e.toRingHom] [IsLocalHom e.symm.toRingHom] :
    LocalCompletion A ≃+* LocalCompletion B :=
  RingEquiv.ofRingHom (completionMap e.toRingHom) (completionMap e.symm.toRingHom)
    (by rw [← completionMap_comp]; convert completionMap_id; ext; simp)
    (by rw [← completionMap_comp]; convert completionMap_id; ext; simp)

private lemma completionMap_congr {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] {f g : A →+* B} [IsLocalHom f] [IsLocalHom g]
    (h : f = g) : completionMap f = completionMap g := by
  subst h; rfl

end CompletionMapLemmas

section QuotientLocalization

variable {T : Type*} [CommRing T] (M : Ideal T) [M.IsMaximal]

private lemma quotient_pow_isUnit_of_notMem (n : ℕ) {s : T} (hs : s ∉ M) :
    IsUnit (Ideal.Quotient.mk (M ^ n) s) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (T ⧸ (⊤ : Ideal T)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    exact isUnit_of_subsingleton _
  have htop : Ideal.span {s} ⊔ M = ⊤ := by
    by_contra hne
    have hle := ((inferInstance : M.IsMaximal).eq_of_le hne le_sup_right).symm
    exact hs (hle ▸ Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton s)))
  have h1 : (1 : T) ∈ Ideal.span {s} ⊔ M := htop ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at h1
  obtain ⟨u, hu, b, hb, hub⟩ := h1
  rw [Ideal.mem_span_singleton] at hu
  obtain ⟨a, rfl⟩ := hu
  have hb_eq : b = 1 - s * a := eq_sub_of_add_eq' hub
  have hbn : b ^ n ∈ M ^ n := Ideal.pow_mem_pow hb n
  have hsum : (1 - b) * (∑ i ∈ Finset.range n, b ^ i) = 1 - b ^ n := by
    linear_combination -mul_geom_sum b n
  have hsa : 1 - b = s * a := by rw [hb_eq]; ring
  rw [hsa] at hsum
  refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (M ^ n) (a * ∑ i ∈ Finset.range n, b ^ i), ?_⟩
  rw [← map_mul, ← mul_assoc, hsum, ← sub_eq_zero]
  change Ideal.Quotient.mk (M ^ n) (1 - b ^ n) - Ideal.Quotient.mk (M ^ n) 1 = 0
  rw [← map_sub, sub_sub_cancel_left, map_neg, neg_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact hbn

noncomputable def quotientPowLocalizationEquiv (n : ℕ) :
    T ⧸ M ^ n ≃+* Localization.AtPrime M ⧸ (maximalIdeal (Localization.AtPrime M)) ^ n := by
  let T_M := Localization.AtPrime M
  let M_loc := maximalIdeal T_M
  have hmap : M.map (algebraMap T T_M) = M_loc :=
    IsLocalization.AtPrime.map_eq_maximalIdeal M T_M
  have hpow : (M ^ n).map (algebraMap T T_M) = M_loc ^ n := by
    rw [Ideal.map_pow, hmap]
  let fwd : T ⧸ M ^ n →+* T_M ⧸ M_loc ^ n :=
    Ideal.quotientMap (M_loc ^ n) (algebraMap T T_M)
      (Ideal.map_le_iff_le_comap.mp (le_of_eq hpow))
  let g_lift : T_M →+* T ⧸ M ^ n :=
    IsLocalization.lift (M := M.primeCompl) (g := Ideal.Quotient.mk (M ^ n))
      (fun s ↦ quotient_pow_isUnit_of_notMem M n (show s.1 ∉ M from s.prop))
  have hker : M_loc ^ n ≤ RingHom.ker g_lift := by
    rw [← hpow, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, IsLocalization.lift_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hx
  let bwd : T_M ⧸ M_loc ^ n →+* T ⧸ M ^ n :=
    Ideal.Quotient.lift (M_loc ^ n) g_lift (fun _ hx ↦ RingHom.mem_ker.mp (hker hx))
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext M.primeCompl
    refine RingHom.ext fun x ↦ ?_
    change fwd (bwd (Ideal.Quotient.mk (M_loc ^ n) (algebraMap T T_M x))) =
      Ideal.Quotient.mk (M_loc ^ n) (algebraMap T T_M x)
    dsimp only [fwd, bwd]
    rw [Ideal.Quotient.lift_mk, IsLocalization.lift_eq, Ideal.quotientMap_mk]
  · apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun x ↦ ?_
    change bwd (fwd (Ideal.Quotient.mk (M ^ n) x)) = Ideal.Quotient.mk (M ^ n) x
    dsimp only [fwd, bwd]
    rw [Ideal.quotientMap_mk, Ideal.Quotient.lift_mk, IsLocalization.lift_eq]

@[simp]
lemma quotientPowLocalizationEquiv_mk (n : ℕ) (x : T) :
    quotientPowLocalizationEquiv M n (Ideal.Quotient.mk (M ^ n) x) =
      Ideal.Quotient.mk ((maximalIdeal (Localization.AtPrime M)) ^ n) (algebraMap T _ x) :=
  rfl

end QuotientLocalization

section CompletionProduct

private lemma ofTensorProduct_bijective_univ {R₀ : Type*} [CommRing R₀] [IsNoetherianRing R₀]
    (I₀ : Ideal R₀) (M₀ : Type*) [AddCommGroup M₀] [Module R₀ M₀] [Module.Finite R₀ M₀] :
    Function.Bijective (AdicCompletion.ofTensorProduct I₀ M₀) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R₀ M₀
  let M₁ := (Fin n → R₀) ⧸ LinearMap.ker f
  let e : M₁ ≃ₗ[R₀] M₀ := f.quotKerEquivOfSurjective hf
  have : Module.Finite R₀ M₁ := Module.Finite.equiv e.symm
  have h1 : Function.Bijective (AdicCompletion.ofTensorProduct I₀ M₁) :=
    AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I₀ M₁
  have hnat : AdicCompletion.map I₀ e.toLinearMap ∘ₗ AdicCompletion.ofTensorProduct I₀ M₁ =
      AdicCompletion.ofTensorProduct I₀ M₀ ∘ₗ
        TensorProduct.AlgebraTensorModule.map LinearMap.id e.toLinearMap :=
    AdicCompletion.ofTensorProduct_naturality I₀ e.toLinearMap
  let e_comp : AdicCompletion I₀ M₁ ≃ₗ[AdicCompletion I₀ R₀] AdicCompletion I₀ M₀ :=
    LinearEquiv.ofLinearMap (AdicCompletion.map I₀ e.toLinearMap)
      (AdicCompletion.map I₀ e.symm.toLinearMap)
      (by rw [AdicCompletion.map_comp, LinearEquiv.comp_coe,
        LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, AdicCompletion.map_id])
      (by rw [AdicCompletion.map_comp, LinearEquiv.comp_coe,
        LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, AdicCompletion.map_id])
  let e_tens : AdicCompletion I₀ R₀ ⊗[R₀] M₁ ≃ₗ[AdicCompletion I₀ R₀]
      AdicCompletion I₀ R₀ ⊗[R₀] M₀ :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (AdicCompletion I₀ R₀) _) e
  have hcomp : Function.Bijective
      (AdicCompletion.ofTensorProduct I₀ M₀ ∘ₗ e_tens.toLinearMap) := by
    have : e_tens.toLinearMap =
        TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := AdicCompletion I₀ R₀))
          e.toLinearMap := rfl
    rw [this, ← hnat]
    exact e_comp.bijective.comp h1
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x', rfl⟩ := e_tens.surjective x
    obtain ⟨y', rfl⟩ := e_tens.surjective y
    exact congrArg e_tens (hcomp.1 hxy)
  · obtain ⟨x', hx'⟩ := hcomp.2 y
    exact ⟨e_tens x', hx'⟩

section

variable {R : Type*} {S : Type*} [CommRing R] [IsNoetherianRing R]
  [CommRing S] [Algebra R S] [Module.Finite R S]
  (p : Ideal R) [p.IsPrime]

noncomputable def locBelow (Q : p.primesOver S) :
    Localization (Algebra.algebraMapSubmonoid S p.primeCompl) →+* Localization.AtPrime Q.1 :=
  IsLocalization.lift (S := Localization (Algebra.algebraMapSubmonoid S p.primeCompl))
    (M := Algebra.algebraMapSubmonoid S p.primeCompl)
    (g := algebraMap S (Localization.AtPrime Q.1)) (by
      rintro ⟨_, s, hs, rfl⟩
      have hdisj : Disjoint (Algebra.algebraMapSubmonoid S p.primeCompl : Set S) (Q.1 : Set S) :=
        Ideal.disjoint_primeCompl_of_liesOver Q.1 p
      exact IsLocalization.map_units (M := Q.1.primeCompl) (Localization.AtPrime Q.1)
        ⟨algebraMap R S s, (Set.disjoint_left.mp hdisj)
          (Algebra.mem_algebraMapSubmonoid_of_mem ⟨s, hs⟩)⟩)

omit [IsNoetherianRing R] [Module.Finite R S] in
lemma locBelow_algebraMap (Q : p.primesOver S) (s : S) :
    locBelow p Q (algebraMap S _ s) = algebraMap S (Localization.AtPrime Q.1) s :=
  IsLocalization.lift_eq _ s

omit [IsNoetherianRing R] [Module.Finite R S] in
lemma locBelow_comp_algebraMap (Q : p.primesOver S) :
    (locBelow p Q).comp (algebraMap (Localization.AtPrime p) _) =
      Localization.localRingHom p Q.1 (algebraMap R S) Q.2.2.over := by
  apply IsLocalization.ringHom_ext p.primeCompl
  ext r
  simp only [RingHom.coe_comp, Function.comp_apply, Localization.localRingHom_to_map]
  rw [← IsScalarTower.algebraMap_apply R (Localization.AtPrime p) _,
    IsScalarTower.algebraMap_apply R S _, locBelow_algebraMap,
    ← IsScalarTower.algebraMap_apply R S (Localization.AtPrime Q.1)]

omit [IsNoetherianRing R] [Module.Finite R S] in
lemma locBelow_map_maximalIdeal_le (Q : p.primesOver S) :
    ((maximalIdeal (Localization.AtPrime p)).map
      (algebraMap (Localization.AtPrime p)
        (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)))).map (locBelow p Q) ≤
      maximalIdeal (Localization.AtPrime Q.1) := by
  rw [Ideal.map_map, locBelow_comp_algebraMap]
  let := Localization.isLocalHom_localRingHom p Q.1 (algebraMap R S) Q.2.2.over
  exact IsLocalRing.map_maximalIdeal_le _

omit [IsNoetherianRing R] [Module.Finite R S] in
lemma isLocalization_atPrime_of_locBelow (Q : p.primesOver S) :
    letI : Algebra (Localization (Algebra.algebraMapSubmonoid S p.primeCompl))
      (Localization.AtPrime Q.1) := (locBelow p Q).toAlgebra
    haveI : (Q.1.map (algebraMap S (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)))).IsPrime :=
      IsLocalization.AtPrime.isPrime_map_of_liesOver S p _ Q.1
    IsLocalization.AtPrime (Localization.AtPrime Q.1)
      (Q.1.map (algebraMap S (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)))) := by
  let S_p := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  let : Algebra S_p (Localization.AtPrime Q.1) := (locBelow p Q).toAlgebra
  have : (Q.1.map (algebraMap S S_p)).IsPrime :=
    IsLocalization.AtPrime.isPrime_map_of_liesOver S p S_p Q.1
  have hQ_disj : Disjoint (Algebra.algebraMapSubmonoid S p.primeCompl : Set S) (Q.1 : Set S) :=
    Ideal.disjoint_primeCompl_of_liesOver Q.1 p
  have hunder : (Q.1.map (algebraMap S S_p)).under S = Q.1 :=
    IsLocalization.under_map_of_isPrime_disjoint (Algebra.algebraMapSubmonoid S p.primeCompl) S_p
      Q.2.1 hQ_disj
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨s, t, rfl⟩ := IsLocalization.exists_mk'_eq (Algebra.algebraMapSubmonoid S p.primeCompl) x
    have hs : s ∉ Q.1 := by
      intro hsQ
      apply hx
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hsQ)
    change IsUnit (locBelow p Q (IsLocalization.mk' S_p s t))
    have ht_unit : IsUnit (locBelow p Q (algebraMap S S_p t.1)) := by
      rw [locBelow_algebraMap]
      exact IsLocalization.map_units (M := Q.1.primeCompl) (Localization.AtPrime Q.1)
        ⟨t.1, (Set.disjoint_left.mp hQ_disj) t.prop⟩
    have hmul := congrArg (locBelow p Q) (IsLocalization.mk'_spec' S_p s t)
    rw [map_mul, locBelow_algebraMap, locBelow_algebraMap] at hmul
    have hs_unit : IsUnit (algebraMap S (Localization.AtPrime Q.1) s) :=
      IsLocalization.map_units (M := Q.1.primeCompl) (Localization.AtPrime Q.1) ⟨s, hs⟩
    exact (IsUnit.mul_iff.mp (hmul ▸ hs_unit)).2
  · intro z
    obtain ⟨s, u, rfl⟩ := IsLocalization.exists_mk'_eq Q.1.primeCompl z
    refine ⟨⟨algebraMap S S_p s, ⟨algebraMap S S_p u.1, ?_⟩⟩, ?_⟩
    · intro hmem
      have hmem' : u.1 ∈ (Q.1.map (algebraMap S S_p)).under S := hmem
      rw [hunder] at hmem'
      exact u.prop hmem'
    · change IsLocalization.mk' (Localization.AtPrime Q.1) s u *
          locBelow p Q (algebraMap S S_p u.1) =
        locBelow p Q (algebraMap S S_p s)
      rw [locBelow_algebraMap, locBelow_algebraMap, mul_comm, IsLocalization.mk'_spec']
  · intro x y hxy
    obtain ⟨s₁, t₁, rfl⟩ := IsLocalization.exists_mk'_eq (Algebra.algebraMapSubmonoid S p.primeCompl) x
    obtain ⟨s₂, t₂, rfl⟩ := IsLocalization.exists_mk'_eq (Algebra.algebraMapSubmonoid S p.primeCompl) y
    change locBelow p Q (IsLocalization.mk' S_p s₁ t₁) =
      locBelow p Q (IsLocalization.mk' S_p s₂ t₂) at hxy
    have h1 : algebraMap S (Localization.AtPrime Q.1) (s₁ * t₂.1) =
        algebraMap S (Localization.AtPrime Q.1) (s₂ * t₁.1) := by
      have e1 := congrArg (locBelow p Q) (IsLocalization.mk'_spec' S_p s₁ t₁)
      have e2 := congrArg (locBelow p Q) (IsLocalization.mk'_spec' S_p s₂ t₂)
      rw [map_mul, locBelow_algebraMap p Q, locBelow_algebraMap p Q] at e1
      rw [map_mul, locBelow_algebraMap p Q, locBelow_algebraMap p Q] at e2
      calc algebraMap S (Localization.AtPrime Q.1) (s₁ * t₂.1)
          = algebraMap S _ s₁ * algebraMap S _ t₂.1 := map_mul _ _ _
        _ = (algebraMap S _ t₁.1 * locBelow p Q (IsLocalization.mk' S_p s₁ t₁)) *
              algebraMap S _ t₂.1 := by rw [e1]
        _ = algebraMap S _ t₁.1 *
              (algebraMap S _ t₂.1 * locBelow p Q (IsLocalization.mk' S_p s₂ t₂)) := by
            rw [hxy]; ring
        _ = algebraMap S (Localization.AtPrime Q.1) (s₂ * t₁.1) := by
            rw [e2, map_mul]; ring
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists Q.1.primeCompl (Localization.AtPrime Q.1)).mp h1
    refine ⟨⟨algebraMap S S_p c.1, ?_⟩, ?_⟩
    · intro hmem
      have hmem' : c.1 ∈ (Q.1.map (algebraMap S S_p)).under S := hmem
      rw [hunder] at hmem'
      exact c.prop hmem'
    · have hc' : algebraMap S S_p c.1 * (algebraMap S S_p s₁ * algebraMap S S_p t₂.1) =
          algebraMap S S_p c.1 * (algebraMap S S_p s₂ * algebraMap S S_p t₁.1) := by
        simpa only [← map_mul] using congrArg (algebraMap S S_p) hc
      have hu₁ : IsUnit (algebraMap S S_p t₁.1) := IsLocalization.map_units S_p t₁
      have hu₂ : IsUnit (algebraMap S S_p t₂.1) := IsLocalization.map_units S_p t₂
      apply hu₂.mul_left_cancel
      apply hu₁.mul_left_cancel
      change algebraMap S S_p t₁.1 * (algebraMap S S_p t₂.1 *
            (algebraMap S S_p c.1 * IsLocalization.mk' S_p s₁ t₁)) =
          algebraMap S S_p t₁.1 * (algebraMap S S_p t₂.1 *
            (algebraMap S S_p c.1 * IsLocalization.mk' S_p s₂ t₂))
      calc
        algebraMap S S_p t₁.1 * (algebraMap S S_p t₂.1 *
            (algebraMap S S_p c.1 * IsLocalization.mk' S_p s₁ t₁))
          = algebraMap S S_p t₂.1 * algebraMap S S_p c.1 *
              (algebraMap S S_p t₁.1 * IsLocalization.mk' S_p s₁ t₁) := by ring
        _ = algebraMap S S_p t₂.1 * algebraMap S S_p c.1 * algebraMap S S_p s₁ := by
            rw [IsLocalization.mk'_spec']
        _ = algebraMap S S_p c.1 * (algebraMap S S_p s₁ * algebraMap S S_p t₂.1) := by ring
        _ = algebraMap S S_p c.1 * (algebraMap S S_p s₂ * algebraMap S S_p t₁.1) := hc'
        _ = algebraMap S S_p t₁.1 * algebraMap S S_p c.1 * algebraMap S S_p s₂ := by ring
        _ = algebraMap S S_p t₁.1 * algebraMap S S_p c.1 *
              (algebraMap S S_p t₂.1 * IsLocalization.mk' S_p s₂ t₂) := by
            rw [IsLocalization.mk'_spec']
        _ = algebraMap S S_p t₁.1 * (algebraMap S S_p t₂.1 *
              (algebraMap S S_p c.1 * IsLocalization.mk' S_p s₂ t₂)) := by ring

omit [IsNoetherianRing R] [Module.Finite R S] in
private noncomputable def locBelowEquiv (Q : p.primesOver S) :
    haveI : (Q.1.map (algebraMap S (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)))).IsPrime :=
      IsLocalization.AtPrime.isPrime_map_of_liesOver S p _ Q.1
    Localization.AtPrime
      (Q.1.map (algebraMap S (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)))) ≃+*
      Localization.AtPrime Q.1 :=
  let S_p := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  haveI : (Q.1.map (algebraMap S S_p)).IsPrime :=
    IsLocalization.AtPrime.isPrime_map_of_liesOver S p S_p Q.1
  letI : Algebra S_p (Localization.AtPrime Q.1) := (locBelow p Q).toAlgebra
  haveI := isLocalization_atPrime_of_locBelow p Q
  (IsLocalization.algEquiv (Q.1.map (algebraMap S S_p)).primeCompl
    (Localization.AtPrime (Q.1.map (algebraMap S S_p)))
    (Localization.AtPrime Q.1)).toRingEquiv

omit [IsNoetherianRing R] [Module.Finite R S] in
private lemma locBelowEquiv_algebraMap (Q : p.primesOver S)
    (r : Localization (Algebra.algebraMapSubmonoid S p.primeCompl)) :
    haveI : (Q.1.map (algebraMap S (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)))).IsPrime :=
      IsLocalization.AtPrime.isPrime_map_of_liesOver S p _ Q.1
    locBelowEquiv p Q (algebraMap _ _ r) = locBelow p Q r := by
  let S_p := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  have : (Q.1.map (algebraMap S S_p)).IsPrime :=
    IsLocalization.AtPrime.isPrime_map_of_liesOver S p S_p Q.1
  let : Algebra S_p (Localization.AtPrime Q.1) := (locBelow p Q).toAlgebra
  have : IsLocalization.AtPrime (Localization.AtPrime Q.1) (Q.1.map (algebraMap S S_p)) :=
    isLocalization_atPrime_of_locBelow p Q
  change (IsLocalization.algEquiv (Q.1.map (algebraMap S S_p)).primeCompl
    (Localization.AtPrime (Q.1.map (algebraMap S S_p)))
    (Localization.AtPrime Q.1)) (algebraMap S_p _ r) = locBelow p Q r
  exact (IsLocalization.algEquiv (Q.1.map (algebraMap S S_p)).primeCompl
    (Localization.AtPrime (Q.1.map (algebraMap S S_p)))
    (Localization.AtPrime Q.1)).commutes r

noncomputable def completionFactorMap (Q : p.primesOver S) :
    AdicCompletion
      ((maximalIdeal (Localization.AtPrime p)).map
        (algebraMap (Localization.AtPrime p)
          (Localization (Algebra.algebraMapSubmonoid S p.primeCompl))))
      (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)) →+*
      LocalCompletion (Localization.AtPrime Q.1) :=
  adicMap (locBelow p Q) (locBelow_map_maximalIdeal_le p Q)

lemma completionProduct_bijective :
    Function.Bijective
      (RingHom.pi (fun Q : p.primesOver S ↦ completionFactorMap p Q)) := by
  let R_p := Localization.AtPrime p
  let I_p := maximalIdeal R_p
  let S_p := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  let I_0 : Ideal S_p := I_p.map (algebraMap R_p S_p)
  have : Fintype (p.primesOver S) := (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  have : IsNoetherianRing R_p := IsLocalization.isNoetherianRing p.primeCompl R_p inferInstance
  have : Module.Finite R_p (R_p ⊗[R] S) := inferInstance
  have : Module.Finite R_p S_p :=
    Module.Finite.equiv (Localization.tensorRightAlgEquiv p.primeCompl S).toLinearEquiv
  have : IsNoetherian R_p S_p := isNoetherian_of_isNoetherianRing_of_finite R_p S_p
  have : IsNoetherianRing S_p := isNoetherianRing_iff.mpr (isNoetherian_of_tower R_p inferInstance)
  have : Algebra.IsIntegral R_p S_p := Algebra.IsIntegral.of_finite R_p S_p
  let Q_p (Q : p.primesOver S) : Ideal S_p := Q.1.map (algebraMap S S_p)
  have hQ_prime (Q : p.primesOver S) : (Q_p Q).IsPrime :=
    IsLocalization.AtPrime.isPrime_map_of_liesOver S p S_p Q.1
  have hQ_lies (Q : p.primesOver S) : (Q_p Q).LiesOver I_p :=
    IsLocalization.AtPrime.liesOver_map_of_liesOver (Rₚ := R_p) p S_p Q.1
  have hQ_max (Q : p.primesOver S) : (Q_p Q).IsMaximal := by
    have := hQ_prime Q
    have := hQ_lies Q
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := R_p) (Q_p Q) (by
      rw [← Ideal.under_def, ← (Q_p Q).over_def I_p]
      exact maximalIdeal.isMaximal R_p)
  have hQ_inj : Function.Injective Q_p := by
    intro Q₁ Q₂ h
    ext1
    have h₁ := IsLocalization.under_map_of_isPrime_disjoint
      (Algebra.algebraMapSubmonoid S p.primeCompl) S_p Q₁.2.1
      (Ideal.disjoint_primeCompl_of_liesOver Q₁.1 p)
    have h₂ := IsLocalization.under_map_of_isPrime_disjoint
      (Algebra.algebraMapSubmonoid S p.primeCompl) S_p Q₂.2.1
      (Ideal.disjoint_primeCompl_of_liesOver Q₂.1 p)
    rw [← h₁, ← h₂]
    exact congrArg (Ideal.under S) h
  have hIQ (Q : p.primesOver S) : I_0 ≤ Q_p Q := by
    have := hQ_lies Q
    rw [Ideal.map_le_iff_le_comap, ← Ideal.under_def, ← (Q_p Q).over_def I_p]
  let J : Ideal S_p := ⨅ Q : p.primesOver S, Q_p Q
  have hIJ : I_0 ≤ J := le_iInf hIQ
  have hJrad : J ≤ I_0.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun M ⟨hIM, hMp⟩ ↦ ?_
    have : M.IsPrime := hMp
    have hM_under : M.under R_p = I_p :=
      ((maximalIdeal.isMaximal R_p).eq_of_le Ideal.IsPrime.ne_top' (by
        rw [Ideal.under_def, ← Ideal.map_le_iff_le_comap]
        exact hIM)).symm
    have hM_lies : M.LiesOver I_p := ⟨hM_under.symm⟩
    have hQ0_lies : (M.under S).LiesOver p :=
      IsLocalization.AtPrime.liesOver_comap_of_liesOver (Rₚ := R_p) p M
    let Q : p.primesOver S := ⟨M.under S, Ideal.IsPrime.under S M, hQ0_lies⟩
    have hQM : Q_p Q = M :=
      IsLocalization.map_under (Algebra.algebraMapSubmonoid S p.primeCompl) S_p M
    exact hQM ▸ iInf_le Q_p Q
  obtain ⟨k0, hk0⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hJrad (IsNoetherian.noetherian J)
  let k := k0 + 1
  have hk_pos : 0 < k := Nat.succ_pos k0
  have hk : J ^ k ≤ I_0 := (Ideal.pow_le_pow_right (Nat.le_succ k0)).trans hk0
  have hJk_pow (n : ℕ) : J ^ (k * n) ≤ I_0 ^ n := by
    rw [pow_mul]
    exact Ideal.pow_right_mono hk n
  have hJpow (m : ℕ) : J ^ m = ⨅ Q : p.primesOver S, (Q_p Q) ^ m := by
    have hcop : Pairwise fun Q₁ Q₂ ↦ IsCoprime (Q_p Q₁) (Q_p Q₂) := fun Q₁ Q₂ hne ↦
      Ideal.isCoprime_iff_sup_eq.mpr
        ((hQ_max Q₁).coprime_of_ne (hQ_max Q₂) (fun heq ↦ hne (hQ_inj heq)))
    have hcop_pow : Pairwise fun Q₁ Q₂ ↦ IsCoprime ((Q_p Q₁) ^ m) ((Q_p Q₂) ^ m) :=
      fun Q₁ Q₂ hne ↦ (hcop hne).pow
    have h1_aux : (∏ Q ∈ Finset.univ, Q_p Q) = ⨅ Q ∈ Finset.univ, Q_p Q :=
      Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun Q₁ _ Q₂ _ hne ↦ hcop hne)
    have h2_aux : (∏ Q ∈ Finset.univ, (Q_p Q) ^ m) = ⨅ Q ∈ Finset.univ, (Q_p Q) ^ m :=
      Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun Q₁ _ Q₂ _ hne ↦ hcop_pow hne)
    have h_pow := congrArg (· ^ m) h1_aux
    rw [← Finset.prod_pow, h2_aux] at h_pow
    simpa [J] using h_pow.symm
  let crtEquiv (m : ℕ) : S_p ⧸ J ^ m ≃+* Π Q : p.primesOver S, S_p ⧸ (Q_p Q) ^ m :=
    (Ideal.quotEquivOfEq (hJpow m)).trans <|
      Ideal.quotientInfRingEquivPiQuotient (fun Q : p.primesOver S ↦ (Q_p Q) ^ m)
        (fun Q₁ Q₂ hne ↦ ((Ideal.isCoprime_iff_sup_eq.mpr
          ((hQ_max Q₁).coprime_of_ne (hQ_max Q₂) (fun heq ↦ hne (hQ_inj heq)))).pow))
  let locEquiv (Q : p.primesOver S) :
      Localization.AtPrime (Q_p Q) ≃+* Localization.AtPrime Q.1 :=
    locBelowEquiv p Q
  have hloc_pow (Q : p.primesOver S) (m : ℕ) :
      (maximalIdeal (Localization.AtPrime Q.1)) ^ m =
        ((maximalIdeal (Localization.AtPrime (Q_p Q))) ^ m).map (locEquiv Q).toRingHom := by
    have : IsLocalHom (locEquiv Q).toRingHom :=
      ⟨fun _ ha ↦ by simpa using ha.map (locEquiv Q).symm.toRingHom⟩
    have : IsLocalHom (locEquiv Q).symm.toRingHom :=
      ⟨fun _ ha ↦ by simpa using ha.map (locEquiv Q).toRingHom⟩
    have hmax : (maximalIdeal (Localization.AtPrime (Q_p Q))).map (locEquiv Q).toRingHom =
        maximalIdeal (Localization.AtPrime Q.1) := by
      refine le_antisymm (IsLocalRing.map_maximalIdeal_le _) fun x hx ↦ ?_
      have hmem : (locEquiv Q).symm x ∈ maximalIdeal (Localization.AtPrime (Q_p Q)) :=
        IsLocalRing.map_maximalIdeal_le (locEquiv Q).symm.toRingHom (Ideal.mem_map_of_mem _ hx)
      have hx' : (locEquiv Q).toRingHom ((locEquiv Q).symm x) = x :=
        (locEquiv Q).apply_symm_apply x
      exact hx' ▸ Ideal.mem_map_of_mem (locEquiv Q).toRingHom hmem
    rw [Ideal.map_pow, hmax]
  let qEquiv (Q : p.primesOver S) (m : ℕ) :
      S_p ⧸ (Q_p Q) ^ m ≃+*
        Localization.AtPrime Q.1 ⧸ (maximalIdeal (Localization.AtPrime Q.1)) ^ m :=
    (quotientPowLocalizationEquiv (Q_p Q) m).trans
      (Ideal.quotientEquiv _ _ (locEquiv Q) (hloc_pow Q m))
  have qEquiv_mk (Q : p.primesOver S) (m : ℕ) (r : S_p) :
      qEquiv Q m (Ideal.Quotient.mk ((Q_p Q) ^ m) r) =
        Ideal.Quotient.mk ((maximalIdeal (Localization.AtPrime Q.1)) ^ m) (locBelow p Q r) := by
    dsimp only [qEquiv]
    rw [RingEquiv.trans_apply, quotientPowLocalizationEquiv_mk]
    change Ideal.Quotient.mk ((maximalIdeal (Localization.AtPrime Q.1)) ^ m)
      (locEquiv Q (algebraMap S_p _ r)) = _
    exact congrArg (Ideal.Quotient.mk _) (locBelowEquiv_algebraMap p Q r)
  let compEquiv (m : ℕ) : S_p ⧸ J ^ m ≃+*
      Π Q : p.primesOver S,
        Localization.AtPrime Q.1 ⧸ (maximalIdeal (Localization.AtPrime Q.1)) ^ m :=
    (crtEquiv m).trans (RingEquiv.piCongrRight fun Q ↦ qEquiv Q m)
  have compEquiv_mk (m : ℕ) (r : S_p) (Q : p.primesOver S) :
      compEquiv m (Ideal.Quotient.mk (J ^ m) r) Q =
        Ideal.Quotient.mk ((maximalIdeal (Localization.AtPrime Q.1)) ^ m) (locBelow p Q r) := by
    change qEquiv Q m ((crtEquiv m (Ideal.Quotient.mk (J ^ m) r)) Q) = _
    have hcrt : (crtEquiv m (Ideal.Quotient.mk (J ^ m) r)) Q =
        Ideal.Quotient.mk ((Q_p Q) ^ m) r := rfl
    rw [hcrt, qEquiv_mk]
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine AdicCompletion.ext_evalₐ fun n ↦ ?_
    rw [map_zero]
    let m := k * n
    have hnm : n ≤ m := Nat.le_mul_of_pos_left n hk_pos
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I_0 m x)
    have hrQ (Q : p.primesOver S) :
        Ideal.Quotient.mk ((maximalIdeal (Localization.AtPrime Q.1)) ^ m) (locBelow p Q r) = 0 := by
      have h0 : completionFactorMap p Q x = 0 := congrFun hx Q
      have h1 := congrArg (AdicCompletion.evalₐ (maximalIdeal (Localization.AtPrime Q.1)) m) h0
      rw [map_zero, completionFactorMap, evalₐ_adicMap, ← hr, Ideal.quotientMap_mk] at h1
      exact h1
    have hJ0 : Ideal.Quotient.mk (J ^ m) r = 0 := by
      apply (compEquiv m).injective
      rw [map_zero]
      ext Q
      exact (compEquiv_mk m r Q).trans (hrQ Q)
    have hr_mem : r ∈ J ^ m := Ideal.Quotient.eq_zero_iff_mem.mp hJ0
    have hr_I : r ∈ I_0 ^ n := hJk_pow n hr_mem
    have hx_n : AdicCompletion.evalₐ I_0 n x =
        Ideal.Quotient.factorPow I_0 hnm (AdicCompletion.evalₐ I_0 m x) := by
      have hval : AdicCompletion.eval I_0 S_p n x =
          AdicCompletion.transitionMap I_0 S_p hnm (AdicCompletion.eval I_0 S_p m x) :=
        (x.property hnm).symm
      rw [← AdicCompletion.factor_eval_eq_evalₐ I_0 x (le_of_eq (Ideal.mul_top _)), hval]
      have hm_val : AdicCompletion.eval I_0 S_p m x =
          Submodule.Quotient.mk (p := (I_0 ^ m • ⊤ : Submodule S_p S_p)) r := by
        apply (Ideal.quotientEquivAlgOfEq S_p (Ideal.mul_top (I_0 ^ m))).injective
        change AdicCompletion.evalₐ I_0 m x = Ideal.Quotient.mk (I_0 ^ m) r
        exact hr.symm
      rw [← hr, hm_val]
      rfl
    have hmk_n : Ideal.Quotient.mk (I_0 ^ n) r = AdicCompletion.evalₐ I_0 n x := by
      rw [hx_n, ← hr]
      rfl
    rw [← hmk_n, Ideal.Quotient.eq_zero_iff_mem]
    exact hr_I
  · intro y
    let z (n : ℕ) : S_p ⧸ J ^ (k * n) :=
      (compEquiv (k * n)).symm (fun Q ↦ AdicCompletion.evalₐ _ (k * n) (y Q))
    let w (n : ℕ) : S_p ⧸ I_0 ^ n :=
      Ideal.Quotient.factor (hJk_pow n) (z n)
    have hw_compat {m n : ℕ} (hmn : m ≤ n) :
        Ideal.Quotient.factorPow I_0 hmn (w n) = w m := by
      have hkm : k * m ≤ k * n := Nat.mul_le_mul_left k hmn
      have hz_compat : Ideal.Quotient.factorPow J hkm (z n) = z m := by
        apply (compEquiv (k * m)).injective
        ext Q
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (z n)
        rw [← hr]
        change compEquiv (k * m) (Ideal.Quotient.mk (J ^ (k * m)) r) Q = compEquiv (k * m) (z m) Q
        rw [compEquiv_mk]
        have hcomp_n : compEquiv (k * n) (z n) Q = AdicCompletion.evalₐ _ (k * n) (y Q) := by
          simp [z]
        rw [← hr, compEquiv_mk] at hcomp_n
        have heval : AdicCompletion.evalₐ (maximalIdeal (Localization.AtPrime Q.1)) (k * m)
            (y Q) = Ideal.Quotient.factorPow _ hkm
              (AdicCompletion.evalₐ (maximalIdeal (Localization.AtPrime Q.1)) (k * n) (y Q)) := by
          have hval : AdicCompletion.eval (maximalIdeal (Localization.AtPrime Q.1)) _ (k * m) (y Q) =
              AdicCompletion.transitionMap _ _ hkm
                (AdicCompletion.eval (maximalIdeal (Localization.AtPrime Q.1)) _ (k * n) (y Q)) :=
            ((y Q).property hkm).symm
          rw [← AdicCompletion.factor_eval_eq_evalₐ _ (y Q) (le_of_eq (Ideal.mul_top _)), hval]
          obtain ⟨r₀, hr₀⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (k * n) (y Q))
          have hm_val : AdicCompletion.eval (maximalIdeal (Localization.AtPrime Q.1)) _ (k * n) (y Q) =
              Submodule.Quotient.mk (p := (maximalIdeal (Localization.AtPrime Q.1) ^ (k * n) • ⊤ :
                Submodule (Localization.AtPrime Q.1) (Localization.AtPrime Q.1))) r₀ := by
            apply (Ideal.quotientEquivAlgOfEq (Localization.AtPrime Q.1)
              (Ideal.mul_top (maximalIdeal (Localization.AtPrime Q.1) ^ (k * n)))).injective
            change AdicCompletion.evalₐ (maximalIdeal (Localization.AtPrime Q.1)) (k * n) (y Q) =
              Ideal.Quotient.mk _ r₀
            exact hr₀.symm
          rw [← hr₀, hm_val]
          rfl
        have hcomp_m : compEquiv (k * m) (z m) Q = AdicCompletion.evalₐ _ (k * m) (y Q) := by
          simp [z]
        rw [hcomp_m, heval, ← hcomp_n]
        rfl
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (z n)
      dsimp only [w]
      rw [← hz_compat, ← hr]
      rfl
    let iso (n : ℕ) := Ideal.quotientEquivAlgOfEq S_p (Ideal.mul_top (I_0 ^ n))
    let x : AdicCompletion I_0 S_p :=
      ⟨fun n ↦ (iso n).symm (w n), fun {m n} hmn ↦ by
        dsimp only
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (z n)
        have hwn : w n = Ideal.Quotient.mk (I_0 ^ n) r := by simp [w, ← hr]
        have hwm : w m = Ideal.Quotient.mk (I_0 ^ m) r := by
          rw [← hw_compat hmn, hwn]
          rfl
        rw [hwn, hwm]
        rfl⟩
    have hx_eval (n : ℕ) : AdicCompletion.evalₐ I_0 n x = w n := by
      change (iso n) ((iso n).symm (w n)) = w n
      simp
    refine ⟨x, ?_⟩
    refine funext fun Q ↦ ?_
    refine AdicCompletion.ext_evalₐ fun m ↦ ?_
    rw [RingHom.pi_apply]
    dsimp only [completionFactorMap]
    rw [evalₐ_adicMap, hx_eval m]
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (z m)
    have hwm : w m = Ideal.Quotient.mk (I_0 ^ m) r := by simp [w, ← hr]
    rw [hwm, Ideal.quotientMap_mk]
    have hcomp_m : compEquiv (k * m) (z m) Q = AdicCompletion.evalₐ _ (k * m) (y Q) := by
      simp [z]
    rw [← hr, compEquiv_mk] at hcomp_m
    have hle : m ≤ k * m := Nat.le_mul_of_pos_left m hk_pos
    have heval : AdicCompletion.evalₐ (maximalIdeal (Localization.AtPrime Q.1)) m (y Q) =
        Ideal.Quotient.factorPow _ hle
          (AdicCompletion.evalₐ (maximalIdeal (Localization.AtPrime Q.1)) (k * m) (y Q)) := by
      have hval : AdicCompletion.eval (maximalIdeal (Localization.AtPrime Q.1)) _ m (y Q) =
          AdicCompletion.transitionMap _ _ hle
            (AdicCompletion.eval (maximalIdeal (Localization.AtPrime Q.1)) _ (k * m) (y Q)) :=
        ((y Q).property hle).symm
      rw [← AdicCompletion.factor_eval_eq_evalₐ _ (y Q) (le_of_eq (Ideal.mul_top _)), hval]
      obtain ⟨r₀, hr₀⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (k * m) (y Q))
      have hm_val : AdicCompletion.eval (maximalIdeal (Localization.AtPrime Q.1)) _ (k * m) (y Q) =
          Submodule.Quotient.mk (p := (maximalIdeal (Localization.AtPrime Q.1) ^ (k * m) • ⊤ :
            Submodule (Localization.AtPrime Q.1) (Localization.AtPrime Q.1))) r₀ := by
        apply (Ideal.quotientEquivAlgOfEq (Localization.AtPrime Q.1)
          (Ideal.mul_top (maximalIdeal (Localization.AtPrime Q.1) ^ (k * m)))).injective
        change AdicCompletion.evalₐ (maximalIdeal (Localization.AtPrime Q.1)) (k * m) (y Q) =
          Ideal.Quotient.mk _ r₀
        exact hr₀.symm
      rw [← hr₀, hm_val]
      rfl
    rw [heval, ← hcomp_m]
    rfl

private noncomputable def completionThetaEquiv :
    let R_p := Localization.AtPrime p
    let A := LocalCompletion R_p
    let S_p := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
    let I_0 : Ideal S_p := (maximalIdeal R_p).map (algebraMap R_p S_p)
    letI : Algebra A (AdicCompletion I_0 S_p) := (adicMap (algebraMap R_p S_p) le_rfl).toAlgebra
    A ⊗[R_p] S_p ≃ₐ[A] AdicCompletion I_0 S_p := by
  let R_p := Localization.AtPrime p
  let I_p := maximalIdeal R_p
  let A := LocalCompletion R_p
  let S_p := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  let I_0 : Ideal S_p := I_p.map (algebraMap R_p S_p)
  haveI : IsNoetherianRing R_p := IsLocalization.isNoetherianRing p.primeCompl R_p inferInstance
  haveI : Module.Finite R_p (R_p ⊗[R] S) := inferInstance
  haveI : Module.Finite R_p S_p :=
    Module.Finite.equiv (Localization.tensorRightAlgEquiv p.primeCompl S).toLinearEquiv
  let toComp : A →+* AdicCompletion I_0 S_p := adicMap (algebraMap R_p S_p) le_rfl
  letI : Algebra A (AdicCompletion I_0 S_p) := toComp.toAlgebra
  haveI : IsScalarTower R_p A (AdicCompletion I_0 S_p) := IsScalarTower.of_algebraMap_eq' (by
    refine RingHom.ext fun r ↦ ?_
    change AdicCompletion.of I_0 S_p (algebraMap R_p S_p r) =
      toComp (AdicCompletion.of I_p R_p r)
    exact (adicMap_of (algebraMap R_p S_p) le_rfl r).symm)
  let thetaR : A ⊗[R_p] S_p →ₐ[R_p] AdicCompletion I_0 S_p :=
    Algebra.TensorProduct.lift ((Algebra.ofId A (AdicCompletion I_0 S_p)).restrictScalars R_p)
      ((Algebra.ofId S_p (AdicCompletion I_0 S_p)).restrictScalars R_p) (fun _ _ ↦ Commute.all _ _)
  let theta : A ⊗[R_p] S_p →ₐ[A] AdicCompletion I_0 S_p :=
    { __ := thetaR
      commutes' := fun a ↦ by
        change thetaR (a ⊗ₜ[R_p] 1) = algebraMap A (AdicCompletion I_0 S_p) a
        dsimp only [thetaR]
        rw [Algebra.TensorProduct.lift_tmul, AlgHom.restrictScalars_apply,
          AlgHom.restrictScalars_apply, Algebra.ofId_apply, Algebra.ofId_apply, map_one, mul_one] }
  have htheta_bij : Function.Bijective theta := by
    have hsub (n : ℕ) :
        Submodule.restrictScalars R_p (I_0 ^ n • ⊤ : Submodule S_p S_p) =
          (I_p ^ n • ⊤ : Submodule R_p S_p) := by
      have h1 : I_0 ^ n = (I_p ^ n).map (algebraMap R_p S_p) := by rw [Ideal.map_pow]
      rw [h1, Submodule.restrictScalars_map_smul_eq, Submodule.restrictScalars_top]
    let qIso (n : ℕ) :
        S_p ⧸ (I_0 ^ n • ⊤ : Submodule S_p S_p) ≃+
          S_p ⧸ (I_p ^ n • ⊤ : Submodule R_p S_p) :=
      { toFun := QuotientAddGroup.lift _
          (Submodule.mkQ (I_p ^ n • ⊤ : Submodule R_p S_p)).toAddMonoidHom
          (fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr
            ((hsub n) ▸ (show x ∈ Submodule.restrictScalars R_p (I_0 ^ n • ⊤ : Submodule S_p S_p) from hx)))
        invFun := QuotientAddGroup.lift _
          (Submodule.mkQ (I_0 ^ n • ⊤ : Submodule S_p S_p)).toAddMonoidHom
          (fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr
            (show x ∈ Submodule.restrictScalars R_p (I_0 ^ n • ⊤ : Submodule S_p S_p) from
              (hsub n).symm ▸ hx))
        left_inv := fun q ↦ by
          obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
        right_inv := fun q ↦ by
          obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q; rfl
        map_add' := fun x y ↦ map_add _ x y }
    let e0 : AdicCompletion I_0 S_p ≃ AdicCompletion I_p S_p :=
      { toFun := fun x ↦ ⟨fun n ↦ qIso n (x.val n), fun {m n} hmn ↦ by
          dsimp only
          obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
          have hval : x.val m = AdicCompletion.transitionMap I_0 S_p hmn (x.val n) :=
            (x.property hmn).symm
          rw [hval, ← hr]
          rfl⟩
        invFun := fun x ↦ ⟨fun n ↦ (qIso n).symm (x.val n), fun {m n} hmn ↦ by
          dsimp only
          obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
          have hval : x.val m = AdicCompletion.transitionMap I_p S_p hmn (x.val n) :=
            (x.property hmn).symm
          rw [hval, ← hr]
          rfl⟩
        left_inv := fun x ↦ by ext n; exact (qIso n).symm_apply_apply _
        right_inv := fun x ↦ by ext n; exact (qIso n).apply_symm_apply _ }
    have hcomp_eq : e0 ∘ theta = AdicCompletion.ofTensorProduct I_p S_p := by
      have hadd : ({ toFun := e0 ∘ theta
                     map_zero' := by
                       dsimp only [Function.comp_apply]
                       rw [map_zero]
                       ext n
                       exact map_zero (qIso n)
                     map_add' := fun x y ↦ by
                       dsimp only [Function.comp_apply]
                       rw [map_add]
                       ext n
                       exact map_add (qIso n) _ _ } :
            A ⊗[R_p] S_p →+ AdicCompletion I_p S_p) =
          (AdicCompletion.ofTensorProduct I_p S_p).toAddMonoidHom := by
        apply AddMonoidHom.ext
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy =>
          simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.comp_apply, map_add] at hx hy ⊢
          rw [hx, hy]
        | tmul a s =>
          ext n
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I_p n a)
          have ha_val : a.val n = Ideal.Quotient.mk (I_p ^ n • ⊤) r := by
            apply (Ideal.quotientEquivAlgOfEq R_p (Ideal.mul_top (I_p ^ n))).injective
            change AdicCompletion.evalₐ I_p n a = Ideal.Quotient.mk (I_p ^ n) r
            exact hr.symm
          have htheta_n : AdicCompletion.evalₐ I_0 n (theta (a ⊗ₜ s)) =
              Ideal.Quotient.mk (I_0 ^ n) (r • s) := by
            change AdicCompletion.evalₐ I_0 n
              (toComp a * AdicCompletion.of I_0 S_p s) = _
            rw [map_mul, evalₐ_adicMap, AdicCompletion.evalₐ_of, ← hr, Ideal.quotientMap_mk,
              ← map_mul, Algebra.smul_def]
          have htheta_val : (theta (a ⊗ₜ s)).val n =
              Submodule.Quotient.mk (p := (I_0 ^ n • ⊤ : Submodule S_p S_p)) (r • s) := by
            apply (Ideal.quotientEquivAlgOfEq S_p (Ideal.mul_top (I_0 ^ n))).injective
            exact htheta_n
          change qIso n ((theta (a ⊗ₜ s)).val n) =
            a.val n • Submodule.Quotient.mk (p := (I_p ^ n • ⊤ : Submodule R_p S_p)) s
          rw [htheta_val, ha_val]
          rfl
      exact congrArg DFunLike.coe hadd
    have hbij : Function.Bijective (e0 ∘ theta) := by
      rw [hcomp_eq]
      exact ofTensorProduct_bijective_univ I_p S_p
    exact ⟨fun x y h ↦ hbij.1 (congrArg e0 h), fun y ↦ by
      obtain ⟨x, hx⟩ := hbij.2 (e0 y)
      exact ⟨x, e0.injective hx⟩⟩
  exact AlgEquiv.ofBijective theta htheta_bij

private lemma completionThetaEquiv_tmul (a : LocalCompletion (Localization.AtPrime p))
    (s : Localization (Algebra.algebraMapSubmonoid S p.primeCompl)) :
    completionThetaEquiv p (a ⊗ₜ[Localization.AtPrime p] s) =
      adicMap (algebraMap (Localization.AtPrime p) _) le_rfl a *
        AdicCompletion.of _ _ s :=
  rfl

noncomputable def completionTensorEquiv :
    let A := LocalCompletion (Localization.AtPrime p)
    letI : ∀ Q : p.primesOver S, Algebra A (LocalCompletion (Localization.AtPrime Q.1)) :=
      fun Q ↦ (completedInclusion p Q.1 Q.2.2.over).toAlgebra
    haveI : ∀ Q : p.primesOver S, IsScalarTower R A (LocalCompletion (Localization.AtPrime Q.1)) :=
      fun Q ↦ IsScalarTower.of_algebraMap_eq' (by
        refine RingHom.ext fun r ↦ ?_
        change algebraMap R (LocalCompletion (Localization.AtPrime Q.1)) r =
          completedInclusion p Q.1 Q.2.2.over (algebraMap R _ r)
        simp only [completedInclusion, AdicCompletion.algebraMap_apply,
          completionMap_of, Localization.localRingHom_to_map]
        rw [← IsScalarTower.algebraMap_apply R S (Localization.AtPrime Q.1)])
    A ⊗[R] S ≃ₐ[A] Π Q : p.primesOver S, LocalCompletion (Localization.AtPrime Q.1) := by
  let R_p := Localization.AtPrime p
  let I_p := maximalIdeal R_p
  let A := LocalCompletion R_p
  let S_p := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  let I_0 : Ideal S_p := I_p.map (algebraMap R_p S_p)
  letI : ∀ Q : p.primesOver S, Algebra A (LocalCompletion (Localization.AtPrime Q.1)) :=
    fun Q ↦ (completedInclusion p Q.1 Q.2.2.over).toAlgebra
  haveI : ∀ Q : p.primesOver S, IsScalarTower R A (LocalCompletion (Localization.AtPrime Q.1)) :=
    fun Q ↦ IsScalarTower.of_algebraMap_eq' (by
      refine RingHom.ext fun r ↦ ?_
      change algebraMap R (LocalCompletion (Localization.AtPrime Q.1)) r =
        completedInclusion p Q.1 Q.2.2.over (algebraMap R _ r)
      simp only [completedInclusion, AdicCompletion.algebraMap_apply,
        completionMap_of, Localization.localRingHom_to_map]
      rw [← IsScalarTower.algebraMap_apply R S (Localization.AtPrime Q.1)])
  haveI : IsNoetherianRing R_p := IsLocalization.isNoetherianRing p.primeCompl R_p inferInstance
  haveI : IsScalarTower R R_p A := IsScalarTower.of_algebraMap_eq' (by
    refine RingHom.ext fun r ↦ ?_
    simp [IsScalarTower.algebraMap_apply R R_p A])
  let toComp : A →+* AdicCompletion I_0 S_p := adicMap (algebraMap R_p S_p) le_rfl
  letI : Algebra A (AdicCompletion I_0 S_p) := toComp.toAlgebra
  let thetaEquiv : A ⊗[R_p] S_p ≃ₐ[A] AdicCompletion I_0 S_p := completionThetaEquiv p
  let psiRing : AdicCompletion I_0 S_p →+*
      Π Q : p.primesOver S, LocalCompletion (Localization.AtPrime Q.1) :=
    RingHom.pi (fun Q ↦ completionFactorMap p Q)
  let psi : AdicCompletion I_0 S_p →ₐ[A]
      Π Q : p.primesOver S, LocalCompletion (Localization.AtPrime Q.1) :=
    { __ := psiRing
      commutes' := fun a ↦ by
        refine funext fun Q ↦ ?_
        change completionFactorMap p Q (toComp a) = completedInclusion p Q.1 Q.2.2.over a
        rw [completionFactorMap, ← RingHom.comp_apply (adicMap (locBelow p Q) _),
          ← adicMap_comp, completedInclusion, completionMap_eq_adicMap]
        exact congrArg (fun φ ↦ φ a) (adicMap_congr
          (by rw [← Ideal.map_map]; exact (Ideal.map_mono le_rfl).trans (locBelow_map_maximalIdeal_le p Q))
          (IsLocalRing.map_maximalIdeal_le _) (locBelow_comp_algebraMap p Q)) }
  let psiEquiv : AdicCompletion I_0 S_p ≃ₐ[A]
      Π Q : p.primesOver S, LocalCompletion (Localization.AtPrime Q.1) :=
    AlgEquiv.ofBijective psi (completionProduct_bijective p)
  exact (Algebra.TensorProduct.cancelBaseChange R R_p A A S).symm.trans <|
    (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[A] A)
      (Localization.tensorRightAlgEquiv p.primeCompl S)).trans <|
    thetaEquiv.trans psiEquiv

lemma completionTensorEquiv_apply_tmul (a : LocalCompletion (Localization.AtPrime p)) (s : S)
    (Q : p.primesOver S) :
    completionTensorEquiv p (a ⊗ₜ[R] s) Q =
      completedInclusion p Q.1 Q.2.2.over a *
        AdicCompletion.of (maximalIdeal (Localization.AtPrime Q.1)) _
          (algebraMap S (Localization.AtPrime Q.1) s) := by
  simp only [completionTensorEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.cancelBaseChange_symm_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq,
    Localization.tensorRightAlgEquiv_apply_one_tmul,
    AlgEquiv.ofBijective_apply, AlgHom.coe_mk,
    RingHom.pi_apply]
  rw [completionThetaEquiv_tmul]
  rw [map_mul, completionFactorMap, adicMap_of, locBelow_algebraMap]
  have ha_eq : adicMap (locBelow p Q) (locBelow_map_maximalIdeal_le p Q)
      (adicMap (algebraMap (Localization.AtPrime p) _) le_rfl a) =
      completedInclusion p Q.1 Q.2.2.over a := by
    rw [← RingHom.comp_apply (adicMap (locBelow p Q) _), ← adicMap_comp,
      completedInclusion, completionMap_eq_adicMap]
    exact congrArg (fun φ ↦ φ a) (adicMap_congr
      (by rw [← Ideal.map_map]; exact (Ideal.map_mono le_rfl).trans (locBelow_map_maximalIdeal_le p Q))
      (IsLocalRing.map_maximalIdeal_le _) (locBelow_comp_algebraMap p Q))
  rw [ha_eq]

end

end CompletionProduct

section MainProof

private lemma fixed_of_tensor_galois
    (F L K : Type*) [Field F] [Field L] [Field K]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [Algebra F K]
    (z : K ⊗[F] L)
    (hz : ∀ σ : L ≃ₐ[F] L,
      Algebra.TensorProduct.map (AlgHom.id F K) σ.toAlgHom z = z) :
    z ∈ Set.range (algebraMap K (K ⊗[F] L)) := by
  let b := Module.Free.chooseBasis F K
  let e : K ⊗[F] L ≃ₗ[F] (Module.Free.ChooseBasisIndex F K →₀ L) :=
    (TensorProduct.congr b.repr (LinearEquiv.refl F L)).trans
      (TensorProduct.finsuppScalarLeft F L (Module.Free.ChooseBasisIndex F K))
  have he_tmul (k : K) (l : L) (i : Module.Free.ChooseBasisIndex F K) :
      e (k ⊗ₜ[F] l) i = b.repr k i • l := by
    simp [e]
  have he_map (σ : L ≃ₐ[F] L) (w : K ⊗[F] L) (i : Module.Free.ChooseBasisIndex F K) :
      e (Algebra.TensorProduct.map (AlgHom.id F K) σ.toAlgHom w) i = σ (e w i) := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Finsupp.coe_add, Pi.add_apply] at hx hy ⊢; rw [hx, hy]
    | tmul k l =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, AlgEquiv.coe_toAlgHom,
        he_tmul, map_smul]
  have hfixed (i : Module.Free.ChooseBasisIndex F K) :
      e z i ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[F] L)) := by
    rintro ⟨σ, -⟩
    change σ (e z i) = e z i
    rw [← he_map σ z i, hz σ]
  have hbot : IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[F] L)) = ⊥ :=
    (IsGalois.tfae.out 0 1).mp (by infer_instance)
  have hrange (i : Module.Free.ChooseBasisIndex F K) :
      ∃ c : F, algebraMap F L c = e z i := by
    have := hfixed i
    rwa [hbot, IntermediateField.mem_bot] at this
  choose c hc using hrange
  let k : K := ∑ i ∈ (e z).support, c i • b i
  refine ⟨k, ?_⟩
  apply e.injective
  ext i
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    he_tmul]
  dsimp only [k]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff, ne_eq]
  split_ifs with hi
  · rw [Algebra.smul_def, mul_one, hc i]
  · exact (zero_smul F (1 : L)).trans (Finsupp.notMem_support_iff.mp hi).symm

private lemma exists_mul_eq_algebraMap_of_isIntegral
    {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] (d : B) (hd0 : d ≠ 0) :
    ∃ y : B, ∃ a0 : A⁰, d * y = algebraMap A B a0.1 := by
  have hd_int : IsIntegral A d := Algebra.IsIntegral.isIntegral d
  set p_min := minpoly A d
  have hp_ne : p_min ≠ 0 := minpoly.ne_zero hd_int
  have hconst_ne : p_min.coeff 0 ≠ 0 := by
    intro h0
    have hX : Polynomial.X ∣ p_min := Polynomial.X_dvd_iff.mpr h0
    rcases hX with ⟨q, hq⟩
    have hq_deg : q.natDegree < p_min.natDegree := by
      have hqn : q ≠ 0 := fun hq0 ↦ hp_ne (by simp [hq, hq0])
      rw [hq, Polynomial.natDegree_X_mul hqn]
      exact Nat.lt_succ_self _
    have hq_eval : Polynomial.aeval d q = 0 := by
      have hpe : Polynomial.aeval d p_min = 0 := minpoly.aeval A d
      rw [hq, map_mul, Polynomial.aeval_X, mul_eq_zero] at hpe
      exact hpe.resolve_left hd0
    have hq_monic : q.Monic := by
      have hpm : p_min.Monic := minpoly.monic hd_int
      rw [hq] at hpm
      exact (Polynomial.monic_X (R := A)).of_mul_monic_left hpm
    exact absurd (minpoly.min A d hq_monic hq_eval)
      (not_le_of_gt (Polynomial.degree_lt_degree hq_deg))
  let y : B := -(∑ i ∈ Finset.range p_min.natDegree,
    p_min.coeff (i + 1) • d ^ i)
  have hdy : d * y = algebraMap A B (p_min.coeff 0) := by
    have hpe : Polynomial.aeval d p_min = 0 := minpoly.aeval A d
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ'] at hpe
    rw [pow_zero, Algebra.smul_def, mul_one] at hpe
    have hfac : ∑ i ∈ Finset.range p_min.natDegree, p_min.coeff (i + 1) • d ^ (i + 1) =
        d * (-y) := by
      simp only [y, neg_neg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def, pow_succ']
      ring
    rw [hfac] at hpe
    linear_combination -hpe
  exact ⟨y, ⟨p_min.coeff 0, mem_nonZeroDivisors_iff_ne_zero.mpr hconst_ne⟩, hdy⟩

private lemma isLocalization_fractionRing_of_isIntegral
    {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra A B] [FaithfulSMul A B] [Algebra.IsIntegral A B]
    (K M : Type*) [Field K] [Field M] [Algebra A K] [IsFractionRing A K]
    [Algebra B M] [IsFractionRing B M] [Algebra K M] [Algebra A M]
    [IsScalarTower A K M] [IsScalarTower A B M] :
    IsLocalization (Algebra.algebraMapSubmonoid B A⁰) M := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, a, ha, rfl⟩
    rw [← IsScalarTower.algebraMap_apply A B M, IsScalarTower.algebraMap_apply A K M]
    exact (IsLocalization.map_units K ⟨a, ha⟩).map (algebraMap K M)
  · intro z
    obtain ⟨b, d, rfl⟩ := IsLocalization.exists_mk'_eq B⁰ z
    obtain ⟨y, a0, hdy⟩ := exists_mul_eq_algebraMap_of_isIntegral (A := A) d.1
      (mem_nonZeroDivisors_iff_ne_zero.mp d.prop)
    refine ⟨⟨b * y, ⟨algebraMap A B a0.1, Algebra.mem_algebraMapSubmonoid_of_mem a0⟩⟩, ?_⟩
    have hz_mul : IsLocalization.mk' M b d * algebraMap B M (algebraMap A B a0.1) =
        algebraMap B M (b * y) := by
      rw [← hdy, map_mul, map_mul, mul_left_comm, ← mul_assoc, IsLocalization.mk'_spec',
        ← map_mul]
    exact hz_mul
  · intro x y hxy
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists B⁰ M).mp hxy
    obtain ⟨y0, a0, hcy⟩ := exists_mul_eq_algebraMap_of_isIntegral (A := A) c.1
      (mem_nonZeroDivisors_iff_ne_zero.mp c.prop)
    refine ⟨⟨algebraMap A B a0.1, Algebra.mem_algebraMapSubmonoid_of_mem a0⟩, ?_⟩
    calc (algebraMap A B a0.1 : B) * x = (c.1 * y0) * x := by rw [hcy]
      _ = y0 * (c.1 * x) := by ring
      _ = y0 * (c.1 * y) := by rw [hc]
      _ = (c.1 * y0) * y := by ring
      _ = (algebraMap A B a0.1 : B) * y := by rw [hcy]

private lemma tensor_torsion_free
    (R S F L : Type*)
    [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S] [FaithfulSMul R S]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
    [Algebra F L] [FiniteDimensional F L] [Algebra R L]
    [IsScalarTower R F L] [IsScalarTower R S L]
    (p : Ideal R) [p.IsPrime]
    [IsDomain (LocalCompletion (Localization.AtPrime p))] :
    let A := LocalCompletion (Localization.AtPrime p)
    ∀ (a : A), a ≠ 0 → ∀ (x : A ⊗[R] S), a • x = 0 → x = 0 := by
  let R_p := Localization.AtPrime p
  let A := LocalCompletion R_p
  let bL := Module.Free.chooseBasis F L
  let ι := Module.Free.ChooseBasisIndex F L
  have : Fintype ι := Module.Free.ChooseBasisIndex.fintype F L
  let := Classical.decEq ι
  obtain ⟨m, fS, hfS⟩ := Module.Finite.exists_fin' R S
  have hcoeff (j : Fin m) (i : ι) :
      ∃ n : R, ∃ d : R⁰,
        algebraMap R F d.1 * bL.repr (algebraMap S L (fS (Pi.single j 1))) i =
          algebraMap R F n := by
    obtain ⟨n, d, hnd⟩ := IsLocalization.exists_mk'_eq R⁰
      (bL.repr (algebraMap S L (fS (Pi.single j 1))) i)
    refine ⟨n, d, ?_⟩
    rw [← hnd, IsLocalization.mk'_spec']
  choose num den hnd using hcoeff
  let c : R⁰ := ∏ j : Fin m, ∏ i : ι, den j i
  have hc_mem (s : S) (i : ι) :
      ∃ r : R, algebraMap R F r =
        algebraMap R F c.1 * bL.repr (algebraMap S L s) i := by
    obtain ⟨v, rfl⟩ := hfS s
    have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : R) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.mul_sum]
    have hterm (j : Fin m) : ∃ rj : R, algebraMap R F rj =
        algebraMap R F c.1 * (algebraMap R F (v j) *
          bL.repr (algebraMap S L (fS (Pi.single j 1))) i) := by
      have hdvd : den j i ∣ c := by
        refine dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) ?_
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      rcases hdvd with ⟨q, hq⟩
      refine ⟨v j * q.1 * num j i, ?_⟩
      have hq' : c.1 = (den j i).1 * q.1 := congrArg Subtype.val hq
      rw [hq', map_mul, map_mul, map_mul]
      calc algebraMap R F (v j) * algebraMap R F q.1 * algebraMap R F (num j i)
          = algebraMap R F (v j) * algebraMap R F q.1 *
              (algebraMap R F (den j i).1 * bL.repr (algebraMap S L (fS (Pi.single j 1))) i) := by
            rw [← hnd j i]
        _ = algebraMap R F (den j i).1 * algebraMap R F q.1 *
              (algebraMap R F (v j) * bL.repr (algebraMap S L (fS (Pi.single j 1))) i) := by ring
    choose rj hrj using hterm
    refine ⟨∑ j : Fin m, rj j, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hrj j, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R S L,
      IsScalarTower.algebraMap_apply R F L, ← Algebra.smul_def (R := F),
      bL.repr.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  let g_fun (s : S) (i : ι) : R := (hc_mem s i).choose
  have hg_spec (s : S) (i : ι) :
      algebraMap R F (g_fun s i) = algebraMap R F c.1 * bL.repr (algebraMap S L s) i :=
    (hc_mem s i).choose_spec
  let embedS : S →ₗ[R] (ι → R) :=
    { toFun := g_fun
      map_add' := fun s₁ s₂ ↦ by
        ext i
        apply IsFractionRing.injective R F
        rw [Pi.add_apply, map_add, hg_spec, hg_spec, hg_spec, map_add,
          bL.repr.map_add, Finsupp.coe_add, Pi.add_apply, mul_add]
      map_smul' := fun r s ↦ by
        ext i
        apply IsFractionRing.injective R F
        rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul, hg_spec, hg_spec,
          Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R S L,
          IsScalarTower.algebraMap_apply R F L, ← Algebra.smul_def (R := F),
          bL.repr.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring }
  have hinj_embed : Function.Injective embedS := by
    rw [injective_iff_map_eq_zero]
    intro s hs
    have hs0 (i : ι) : bL.repr (algebraMap S L s) i = 0 := by
      have h1 := congrArg (algebraMap R F) (congrFun hs i)
      change algebraMap R F (g_fun s i) = algebraMap R F 0 at h1
      rw [hg_spec, map_zero] at h1
      have hc0 : algebraMap R F c.1 ≠ 0 := by
        rw [ne_eq, FaithfulSMul.algebraMap_eq_zero_iff]
        exact mem_nonZeroDivisors_iff_ne_zero.mp c.prop
      exact (mul_eq_zero.mp h1).resolve_left hc0
    have hb0 : bL.repr (algebraMap S L s) = 0 := by ext i; exact hs0 i
    have hL0 : algebraMap S L s = 0 := bL.repr.injective (by simpa using hb0)
    exact (FaithfulSMul.algebraMap_injective S L) (by simpa using hL0)
  have : Module.Flat R R_p := IsLocalization.flat R_p p.primeCompl
  have : IsNoetherianRing R_p := IsLocalization.isNoetherianRing p.primeCompl R_p inferInstance
  have : Module.Flat R_p A := AdicCompletion.flat_of_isNoetherian (maximalIdeal R_p)
  have : IsScalarTower R R_p A := IsScalarTower.of_algebraMap_eq' (by
    ext r
    simp [IsScalarTower.algebraMap_apply R R_p A])
  have : Module.Flat R A := Module.Flat.trans R R_p A
  have hinj_l : Function.Injective (embedS.lTensor A) :=
    Module.Flat.lTensor_preserves_injective_linearMap embedS hinj_embed
  have hl_smul (a : A) (z : A ⊗[R] S) :
      embedS.lTensor A (a • z) = a • embedS.lTensor A z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b s => simp [TensorProduct.smul_tmul']
    | add x y hx hy => simp [smul_add, hx, hy]
  let ePi : A ⊗[R] (ι → R) ≃ₗ[A] (ι → A) := TensorProduct.piScalarRight R A A ι
  change ∀ (a : A), a ≠ 0 → ∀ (x : A ⊗[R] S), a • x = 0 → x = 0
  intro a ha x hax
  have h1 : ePi (embedS.lTensor A x) = 0 := by
    refine funext fun i ↦ ?_
    have h2 := congrArg (fun z ↦ (ePi z) i) (congrArg (embedS.lTensor A) hax)
    rw [hl_smul, map_smul, map_zero, map_zero, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, mul_eq_zero] at h2
    exact h2.resolve_left ha
  exact hinj_l ((ePi.injective (h1.trans ePi.map_zero.symm)).trans (embedS.lTensor A).map_zero.symm)

private lemma isDomain_completion_of_primesOver
    (R S F L : Type*)
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [Algebra R L]
    [IsScalarTower R F L] [IsScalarTower R S L] [IsIntegralClosure S R L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
    (hp : p = P.comap (algebraMap R S))
    [IsDomain (LocalCompletion (Localization.AtPrime p))]
    [IsDomain (LocalCompletion (Localization.AtPrime P))]
    (Q : p.primesOver S) :
    IsDomain (LocalCompletion (Localization.AtPrime Q.1)) := by
  let : MulSemiringAction (L ≃ₐ[F] L) S := IsIntegralClosure.MulSemiringAction R F L S
  have : SMulCommClass (L ≃ₐ[F] L) R S := ⟨fun g r s ↦ by
    change galRestrict R F L S g (r • s) = r • galRestrict R F L S g s
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes]⟩
  have hInv : Algebra.IsInvariant R S (L ≃ₐ[F] L) :=
    Algebra.isInvariant_of_isGalois R F L S
  have : Q.1.IsPrime := Q.2.1
  have : Q.1.LiesOver p := Q.2.2
  have : P.LiesOver p := ⟨hp⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq R S (L ≃ₐ[F] L) P Q.1
    ((P.over_def p).symm.trans (Q.1.over_def p))
  let g : S ≃ₐ[R] S := galRestrict R F L S σ
  have hg_comap : P = Q.1.comap g.toRingEquiv.toRingHom := by
    have h1 : g⁻¹ • Q.1 = P := by
      rw [hσ]
      change (galRestrict R F L S σ)⁻¹ • ((galRestrict R F L S σ) • P) = P
      rw [inv_smul_smul]
    rw [Ideal.pointwise_smul_eq_comap] at h1
    exact h1.symm
  have hg_comap_symm : Q.1 = P.comap g.symm.toRingEquiv.toRingHom := by
    have h1 : g • P = Q.1 := hσ.symm
    rw [← inv_inv g, Ideal.pointwise_smul_eq_comap] at h1
    exact h1.symm
  let : IsLocalHom (Localization.localRingHom P Q.1 g.toRingEquiv.toRingHom hg_comap) :=
    Localization.isLocalHom_localRingHom P Q.1 g.toRingEquiv.toRingHom hg_comap
  let : IsLocalHom (Localization.localRingHom Q.1 P g.symm.toRingEquiv.toRingHom hg_comap_symm) :=
    Localization.isLocalHom_localRingHom Q.1 P g.symm.toRingEquiv.toRingHom hg_comap_symm
  let locEquiv : Localization.AtPrime P ≃+* Localization.AtPrime Q.1 :=
    RingEquiv.ofRingHom
      (Localization.localRingHom P Q.1 g.toRingEquiv.toRingHom hg_comap)
      (Localization.localRingHom Q.1 P g.symm.toRingEquiv.toRingHom hg_comap_symm)
      (by
        rw [← Localization.localRingHom_comp]
        convert Localization.localRingHom_id Q.1
        ext s; simp [g])
      (by
        rw [← Localization.localRingHom_comp]
        convert Localization.localRingHom_id P
        ext s; simp [g])
  have : IsLocalHom locEquiv.toRingHom :=
    ⟨fun _ ha ↦ by simpa using ha.map locEquiv.symm.toRingHom⟩
  have : IsLocalHom locEquiv.symm.toRingHom :=
    ⟨fun _ ha ↦ by simpa using ha.map locEquiv.toRingHom⟩
  let compEquiv : LocalCompletion (Localization.AtPrime P) ≃+*
      LocalCompletion (Localization.AtPrime Q.1) := completionRingEquiv locEquiv
  exact compEquiv.isDomain_iff.mp inferInstance

private noncomputable def fracBaseTensorEquiv
    (R S F L : Type*) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
    [Algebra F L] [Algebra R L] [IsScalarTower R F L] [IsScalarTower R S L]
    [IsIntegralClosure S R L] [Algebra.IsAlgebraic F L] :
    F ⊗[R] S ≃ₐ[F] L := by
  letI : Algebra S (F ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  haveI : IsLocalization (Algebra.algebraMapSubmonoid S R⁰) (F ⊗[R] S) :=
    IsLocalization.tensorRight (S := S) F R⁰
  haveI : IsLocalization (Algebra.algebraMapSubmonoid S R⁰) L :=
    IsIntegralClosure.isLocalization R F L S
  let e := IsLocalization.algEquiv (Algebra.algebraMapSubmonoid S R⁰) (F ⊗[R] S) L
  refine { __ := e.toRingEquiv, commutes' := fun f0 ↦ ?_ }
  obtain ⟨r, d, rfl⟩ := IsLocalization.exists_mk'_eq R⁰ f0
  have hd_unit : IsUnit (algebraMap R F d.1) := IsLocalization.map_units F d
  have hF_eq (x : R) : e (algebraMap R F x ⊗ₜ[R] 1) = algebraMap F L (algebraMap R F x) := by
    have h1 : (algebraMap R F x ⊗ₜ[R] (1 : S)) =
        algebraMap S (F ⊗[R] S) (algebraMap R S x) := by
      change algebraMap R F x ⊗ₜ[R] 1 = 1 ⊗ₜ[R] algebraMap R S x
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    rw [h1, e.commutes, ← IsScalarTower.algebraMap_apply R S L,
      IsScalarTower.algebraMap_apply R F L]
  apply (IsUnit.map (algebraMap F L) hd_unit).mul_right_cancel
  calc
    e (algebraMap F (F ⊗[R] S) (IsLocalization.mk' F r d)) *
        algebraMap F L (algebraMap R F d.1)
      = e (IsLocalization.mk' F r d ⊗ₜ[R] 1) * e (algebraMap R F d.1 ⊗ₜ[R] 1) := by
          rw [hF_eq]; rfl
    _ = e (algebraMap R F r ⊗ₜ[R] 1) := by
          rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
            IsLocalization.mk'_spec]
    _ = algebraMap F L (algebraMap R F r) := hF_eq r
    _ = algebraMap F L (IsLocalization.mk' F r d * algebraMap R F d.1) := by
          rw [IsLocalization.mk'_spec]
    _ = algebraMap F L (IsLocalization.mk' F r d) * algebraMap F L (algebraMap R F d.1) :=
          map_mul _ _ _

private lemma fracBaseTensorEquiv_symm_algebraMap
    (R S F L : Type*) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
    [Algebra F L] [Algebra R L] [IsScalarTower R F L] [IsScalarTower R S L]
    [IsIntegralClosure S R L] [Algebra.IsAlgebraic F L] (s : S) :
    (fracBaseTensorEquiv R S F L).symm (algebraMap S L s) = 1 ⊗ₜ[R] s := by
  apply (fracBaseTensorEquiv R S F L).injective
  rw [(fracBaseTensorEquiv R S F L).apply_symm_apply]
  let : Algebra S (F ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization (Algebra.algebraMapSubmonoid S R⁰) (F ⊗[R] S) :=
    IsLocalization.tensorRight (S := S) F R⁰
  have : IsLocalization (Algebra.algebraMapSubmonoid S R⁰) L :=
    IsIntegralClosure.isLocalization R F L S
  change algebraMap S L s =
    IsLocalization.algEquiv (Algebra.algebraMapSubmonoid S R⁰) (F ⊗[R] S) L
      (algebraMap S (F ⊗[R] S) s)
  exact ((IsLocalization.algEquiv (Algebra.algebraMapSubmonoid S R⁰) (F ⊗[R] S) L).commutes s).symm

private noncomputable def fracCompletionEquiv
    {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra A B] [FaithfulSMul A B] [Algebra.IsIntegral A B]
    (K M : Type*) [Field K] [Field M] [Algebra A K] [IsFractionRing A K]
    [Algebra B M] [IsFractionRing B M] [Algebra K M] [Algebra A M]
    [IsScalarTower A K M] [IsScalarTower A B M] :
    K ⊗[A] B ≃ₐ[K] M := by
  have hM_loc : IsLocalization (Algebra.algebraMapSubmonoid B A⁰) M :=
    isLocalization_fractionRing_of_isIntegral K M
  letI := hM_loc
  letI : Algebra B (K ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  haveI : IsLocalization (Algebra.algebraMapSubmonoid B A⁰) (K ⊗[A] B) :=
    IsLocalization.tensorRight (S := B) K A⁰
  let e := IsLocalization.algEquiv (Algebra.algebraMapSubmonoid B A⁰) (K ⊗[A] B) M
  refine { __ := e.toRingEquiv, commutes' := fun k ↦ ?_ }
  obtain ⟨a, d, rfl⟩ := IsLocalization.exists_mk'_eq A⁰ k
  have hd_unit : IsUnit (algebraMap A K d.1) := IsLocalization.map_units K d
  have hK_eq (x : A) : e (algebraMap A K x ⊗ₜ[A] 1) = algebraMap K M (algebraMap A K x) := by
    have h1 : (algebraMap A K x ⊗ₜ[A] (1 : B)) =
        algebraMap B (K ⊗[A] B) (algebraMap A B x) := by
      change algebraMap A K x ⊗ₜ[A] 1 = 1 ⊗ₜ[A] algebraMap A B x
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    rw [h1, e.commutes, ← IsScalarTower.algebraMap_apply A B M,
      IsScalarTower.algebraMap_apply A K M]
  apply (IsUnit.map (algebraMap K M) hd_unit).mul_right_cancel
  calc
    e (algebraMap K (K ⊗[A] B) (IsLocalization.mk' K a d)) *
        algebraMap K M (algebraMap A K d.1)
      = e (IsLocalization.mk' K a d ⊗ₜ[A] 1) * e (algebraMap A K d.1 ⊗ₜ[A] 1) := by
          rw [hK_eq]; rfl
    _ = e (algebraMap A K a ⊗ₜ[A] 1) := by
          rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
            IsLocalization.mk'_spec]
    _ = algebraMap K M (algebraMap A K a) := hK_eq a
    _ = algebraMap K M (IsLocalization.mk' K a d * algebraMap A K d.1) := by
          rw [IsLocalization.mk'_spec]
    _ = algebraMap K M (IsLocalization.mk' K a d) *
          algebraMap K M (algebraMap A K d.1) := map_mul _ _ _

private lemma fracCompletionEquiv_tmul
    {A B : Type*} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra A B] [FaithfulSMul A B] [Algebra.IsIntegral A B]
    (K M : Type*) [Field K] [Field M] [Algebra A K] [IsFractionRing A K]
    [Algebra B M] [IsFractionRing B M] [Algebra K M] [Algebra A M]
    [IsScalarTower A K M] [IsScalarTower A B M] (k : K) (b : B) :
    fracCompletionEquiv K M (k ⊗ₜ[A] b) = algebraMap K M k * algebraMap B M b := by
  have h1 : k ⊗ₜ[A] b = (k • (1 : K ⊗[A] B)) * (1 ⊗ₜ[A] b) := by
    simp [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply]
  rw [h1, map_mul, Algebra.smul_def, map_mul, map_one, mul_one, AlgEquiv.commutes]
  congr 1
  have hM_loc : IsLocalization (Algebra.algebraMapSubmonoid B A⁰) M :=
    isLocalization_fractionRing_of_isIntegral K M
  let : IsLocalization (Algebra.algebraMapSubmonoid B A⁰) M := hM_loc
  let : Algebra B (K ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization (Algebra.algebraMapSubmonoid B A⁰) (K ⊗[A] B) :=
    IsLocalization.tensorRight (S := B) K A⁰
  change IsLocalization.algEquiv (Algebra.algebraMapSubmonoid B A⁰) (K ⊗[A] B) M
      (algebraMap B (K ⊗[A] B) b) = algebraMap B M b
  exact (IsLocalization.algEquiv (Algebra.algebraMapSubmonoid B A⁰) (K ⊗[A] B) M).commutes b

private noncomputable def smulQ
    (R S F L : Type*) [CommRing R] [CommRing S] [Field F] [Field L]
    [Algebra R S] [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L]
    [Algebra S L] [IsScalarTower R S L] [IsScalarTower R F L]
    [IsIntegralClosure S R L] [Algebra.IsAlgebraic F L]
    (p : Ideal R) (σ : L ≃ₐ[F] L) (Q : p.primesOver S) : p.primesOver S := by
  letI : MulSemiringAction (L ≃ₐ[F] L) S := IsIntegralClosure.MulSemiringAction R F L S
  haveI : SMulCommClass (L ≃ₐ[F] L) R S := ⟨fun g r s ↦ by
    change galRestrict R F L S g (r • s) = r • galRestrict R F L S g s
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes]⟩
  haveI := Q.2.1
  haveI := Q.2.2
  exact ⟨σ • Q.1, Q.2.1.smul σ, inferInstance⟩

private lemma smulQ_one
    (R S F L : Type*) [CommRing R] [CommRing S] [Field F] [Field L]
    [Algebra R S] [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L]
    [Algebra S L] [IsScalarTower R S L] [IsScalarTower R F L]
    [IsIntegralClosure S R L] [Algebra.IsAlgebraic F L]
    (p : Ideal R) (Q : p.primesOver S) : smulQ R S F L p 1 Q = Q := by
  let : MulSemiringAction (L ≃ₐ[F] L) S := IsIntegralClosure.MulSemiringAction R F L S
  ext1
  exact one_smul _ _

private lemma smulQ_mul
    (R S F L : Type*) [CommRing R] [CommRing S] [Field F] [Field L]
    [Algebra R S] [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L]
    [Algebra S L] [IsScalarTower R S L] [IsScalarTower R F L]
    [IsIntegralClosure S R L] [Algebra.IsAlgebraic F L]
    (p : Ideal R) (τ σ : L ≃ₐ[F] L) (Q : p.primesOver S) :
    smulQ R S F L p (τ * σ) Q = smulQ R S F L p τ (smulQ R S F L p σ Q) := by
  let : MulSemiringAction (L ≃ₐ[F] L) S := IsIntegralClosure.MulSemiringAction R F L S
  ext1
  exact mul_smul τ σ Q.1

private lemma hcomap_smul
    (R S F L : Type*) [CommRing R] [CommRing S] [Field F] [Field L]
    [Algebra R S] [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L]
    [Algebra S L] [IsScalarTower R S L] [IsScalarTower R F L]
    [IsIntegralClosure S R L] [Algebra.IsAlgebraic F L]
    (p : Ideal R) (σ : L ≃ₐ[F] L) {Q Q' : p.primesOver S} (hQ : Q' = smulQ R S F L p σ Q) :
    Q.1 = Q'.1.comap (galRestrict R F L S σ).toRingEquiv.toRingHom := by
  let : MulSemiringAction (L ≃ₐ[F] L) S := IsIntegralClosure.MulSemiringAction R F L S
  have h1 : (galRestrict R F L S σ)⁻¹ • ((galRestrict R F L S σ) • Q.1) = Q.1 :=
    inv_smul_smul _ _
  have h2 : Q'.1 = (galRestrict R F L S σ) • Q.1 := congrArg Subtype.val hQ
  rw [← h2, Ideal.pointwise_smul_eq_comap] at h1
  exact h1.symm

private lemma hcomap_smul_inv
    (R S F L : Type*) [CommRing R] [CommRing S] [Field F] [Field L]
    [Algebra R S] [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L]
    [Algebra S L] [IsScalarTower R S L] [IsScalarTower R F L]
    [IsIntegralClosure S R L] [Algebra.IsAlgebraic F L]
    (p : Ideal R) (σ : L ≃ₐ[F] L) {Q Q' : p.primesOver S} (hQ : Q' = smulQ R S F L p σ Q) :
    Q'.1 = Q.1.comap (galRestrict R F L S σ⁻¹).toRingEquiv.toRingHom := by
  let : MulSemiringAction (L ≃ₐ[F] L) S := IsIntegralClosure.MulSemiringAction R F L S
  have h1 : (galRestrict R F L S σ) • Q.1 = Q'.1 := (congrArg Subtype.val hQ).symm
  rw [Ideal.pointwise_smul_eq_comap] at h1
  change Q.1.comap (galRestrict R F L S σ)⁻¹.toRingEquiv.toRingHom = Q'.1 at h1
  rw [← map_inv (galRestrict R F L S)] at h1
  exact h1.symm

private noncomputable def actionB
    (R S F L : Type*) [CommRing R] [CommRing S] [Field F] [Field L]
    [Algebra R S] [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L]
    [Algebra S L] [IsScalarTower R S L] [IsScalarTower R F L]
    [IsIntegralClosure S R L] [Algebra.IsAlgebraic F L]
    (p : Ideal R) [p.IsPrime]
    (σ : L ≃ₐ[F] L) {Q Q' : p.primesOver S} (hQ : Q' = smulQ R S F L p σ Q) :
    letI : Algebra (LocalCompletion (Localization.AtPrime p))
        (LocalCompletion (Localization.AtPrime Q.1)) :=
      letI := Q.2.1
      (completedInclusion p Q.1 Q.2.2.over).toAlgebra
    letI : Algebra (LocalCompletion (Localization.AtPrime p))
        (LocalCompletion (Localization.AtPrime Q'.1)) :=
      letI := Q'.2.1
      (completedInclusion p Q'.1 Q'.2.2.over).toAlgebra
    LocalCompletion (Localization.AtPrime Q.1) ≃ₐ[LocalCompletion (Localization.AtPrime p)]
      LocalCompletion (Localization.AtPrime Q'.1) := by
  letI := Q.2.1
  letI := Q'.2.1
  let g := galRestrict R F L S σ
  let g_inv := galRestrict R F L S σ⁻¹
  let h1 := hcomap_smul R S F L p σ hQ
  let h2 := hcomap_smul_inv R S F L p σ hQ
  letI := Localization.isLocalHom_localRingHom Q.1 Q'.1 g.toRingEquiv.toRingHom h1
  letI := Localization.isLocalHom_localRingHom Q'.1 Q.1 g_inv.toRingEquiv.toRingHom h2
  let f1 := Localization.localRingHom Q.1 Q'.1 g.toRingEquiv.toRingHom h1
  let f2 := Localization.localRingHom Q'.1 Q.1 g_inv.toRingEquiv.toRingHom h2
  have hf21 : f2.comp f1 = RingHom.id _ := by
    apply IsLocalization.ringHom_ext Q.1.primeCompl
    ext s
    simp [f1, f2, g, g_inv]
  have hf12 : f1.comp f2 = RingHom.id _ := by
    apply IsLocalization.ringHom_ext Q'.1.primeCompl
    ext s
    simp [f1, f2, g, g_inv]
  let compEq : LocalCompletion (Localization.AtPrime Q.1) ≃+*
      LocalCompletion (Localization.AtPrime Q'.1) :=
    RingEquiv.ofRingHom (completionMap f1) (completionMap f2)
      (by rw [← completionMap_comp, completionMap_congr hf12, completionMap_id])
      (by rw [← completionMap_comp, completionMap_congr hf21, completionMap_id])
  letI : Algebra (LocalCompletion (Localization.AtPrime p))
      (LocalCompletion (Localization.AtPrime Q.1)) :=
    (completedInclusion p Q.1 Q.2.2.over).toAlgebra
  letI : Algebra (LocalCompletion (Localization.AtPrime p))
      (LocalCompletion (Localization.AtPrime Q'.1)) :=
    (completedInclusion p Q'.1 Q'.2.2.over).toAlgebra
  refine { __ := compEq, commutes' := fun a ↦ ?_ }
  change completionMap f1 (completedInclusion p Q.1 Q.2.2.over a) =
    completedInclusion p Q'.1 Q'.2.2.over a
  let : IsLocalHom (Localization.localRingHom p Q.1 (algebraMap R S) Q.2.2.over) :=
    Localization.isLocalHom_localRingHom p Q.1 (algebraMap R S) Q.2.2.over
  let : IsLocalHom (Localization.localRingHom p Q'.1 (algebraMap R S) Q'.2.2.over) :=
    Localization.isLocalHom_localRingHom p Q'.1 (algebraMap R S) Q'.2.2.over
  rw [completedInclusion, completedInclusion, ← RingHom.comp_apply, ← completionMap_comp]
  have hcomp_loc : f1.comp (Localization.localRingHom p Q.1 (algebraMap R S) Q.2.2.over) =
      Localization.localRingHom p Q'.1 (algebraMap R S) Q'.2.2.over := by
    apply IsLocalization.ringHom_ext p.primeCompl
    ext r
    simp [f1, g]
  exact congrArg (fun φ ↦ φ a) (completionMap_congr hcomp_loc)

private lemma actionB_apply
    (R S F L : Type*) [CommRing R] [CommRing S] [Field F] [Field L]
    [Algebra R S] [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L]
    [Algebra S L] [IsScalarTower R S L] [IsScalarTower R F L]
    [IsIntegralClosure S R L] [Algebra.IsAlgebraic F L]
    (p : Ideal R) [p.IsPrime]
    (σ : L ≃ₐ[F] L) {Q Q' : p.primesOver S} (hQ : Q' = smulQ R S F L p σ Q)
    (x : LocalCompletion (Localization.AtPrime Q.1)) :
    letI := Q.2.1
    letI := Q'.2.1
    letI := Localization.isLocalHom_localRingHom Q.1 Q'.1
      (galRestrict R F L S σ).toRingEquiv.toRingHom (hcomap_smul R S F L p σ hQ)
    actionB R S F L p σ hQ x =
      completionMap (Localization.localRingHom Q.1 Q'.1
        (galRestrict R F L S σ).toRingEquiv.toRingHom (hcomap_smul R S F L p σ hQ)) x :=
  rfl

private lemma actionB_of
    (R S F L : Type*) [CommRing R] [CommRing S] [Field F] [Field L]
    [Algebra R S] [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L]
    [Algebra S L] [IsScalarTower R S L] [IsScalarTower R F L]
    [IsIntegralClosure S R L] [Algebra.IsAlgebraic F L]
    (p : Ideal R) [p.IsPrime]
    (σ : L ≃ₐ[F] L) {Q Q' : p.primesOver S} (hQ : Q' = smulQ R S F L p σ Q) (s : S) :
    actionB R S F L p σ hQ
      (AdicCompletion.of (maximalIdeal (Localization.AtPrime Q.1)) _
        (algebraMap S (Localization.AtPrime Q.1) s)) =
    AdicCompletion.of (maximalIdeal (Localization.AtPrime Q'.1)) _
      (algebraMap S (Localization.AtPrime Q'.1) (galRestrict R F L S σ s)) := by
  have : Q.1.IsPrime := Q.2.1
  have : Q'.1.IsPrime := Q'.2.1
  let : IsLocalHom (Localization.localRingHom Q.1 Q'.1
      (galRestrict R F L S σ).toRingEquiv.toRingHom (hcomap_smul R S F L p σ hQ)) :=
    Localization.isLocalHom_localRingHom Q.1 Q'.1
      (galRestrict R F L S σ).toRingEquiv.toRingHom (hcomap_smul R S F L p σ hQ)
  rw [actionB_apply, completionMap_of, Localization.localRingHom_to_map]
  rfl

private lemma actionB_one
    (R S F L : Type*) [CommRing R] [CommRing S] [Field F] [Field L]
    [Algebra R S] [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L]
    [Algebra S L] [IsScalarTower R S L] [IsScalarTower R F L]
    [IsIntegralClosure S R L] [Algebra.IsAlgebraic F L]
    (p : Ideal R) [p.IsPrime]
    {Q : p.primesOver S} (x : LocalCompletion (Localization.AtPrime Q.1)) :
    actionB R S F L p 1 (smulQ_one R S F L p Q).symm x = x := by
  have : Q.1.IsPrime := Q.2.1
  let : IsLocalHom (Localization.localRingHom Q.1 Q.1
      (galRestrict R F L S 1).toRingEquiv.toRingHom
      (hcomap_smul R S F L p 1 (smulQ_one R S F L p Q).symm)) :=
    Localization.isLocalHom_localRingHom Q.1 Q.1
      (galRestrict R F L S 1).toRingEquiv.toRingHom
      (hcomap_smul R S F L p 1 (smulQ_one R S F L p Q).symm)
  rw [actionB_apply]
  have hid : Localization.localRingHom Q.1 Q.1
      (galRestrict R F L S 1).toRingEquiv.toRingHom
      (hcomap_smul R S F L p 1 (smulQ_one R S F L p Q).symm) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext Q.1.primeCompl
    ext s
    simp
  rw [completionMap_congr hid, completionMap_id, RingHom.id_apply]

private lemma actionB_comp
    (R S F L : Type*) [CommRing R] [CommRing S] [Field F] [Field L]
    [Algebra R S] [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L]
    [Algebra S L] [IsScalarTower R S L] [IsScalarTower R F L]
    [IsIntegralClosure S R L] [Algebra.IsAlgebraic F L]
    (p : Ideal R) [p.IsPrime]
    (τ σ : L ≃ₐ[F] L) {Q Q' Q'' : p.primesOver S}
    (h1 : Q' = smulQ R S F L p σ Q) (h2 : Q'' = smulQ R S F L p τ Q')
    (x : LocalCompletion (Localization.AtPrime Q.1)) :
    actionB R S F L p τ h2 (actionB R S F L p σ h1 x) =
      actionB R S F L p (τ * σ)
        (h2.trans ((congrArg (smulQ R S F L p τ) h1).trans (smulQ_mul R S F L p τ σ Q).symm)) x := by
  have : Q.1.IsPrime := Q.2.1
  have : Q'.1.IsPrime := Q'.2.1
  have : Q''.1.IsPrime := Q''.2.1
  let h12 := h2.trans ((congrArg (smulQ R S F L p τ) h1).trans (smulQ_mul R S F L p τ σ Q).symm)
  let : IsLocalHom (Localization.localRingHom Q.1 Q'.1
      (galRestrict R F L S σ).toRingEquiv.toRingHom (hcomap_smul R S F L p σ h1)) :=
    Localization.isLocalHom_localRingHom Q.1 Q'.1
      (galRestrict R F L S σ).toRingEquiv.toRingHom (hcomap_smul R S F L p σ h1)
  let : IsLocalHom (Localization.localRingHom Q'.1 Q''.1
      (galRestrict R F L S τ).toRingEquiv.toRingHom (hcomap_smul R S F L p τ h2)) :=
    Localization.isLocalHom_localRingHom Q'.1 Q''.1
      (galRestrict R F L S τ).toRingEquiv.toRingHom (hcomap_smul R S F L p τ h2)
  let : IsLocalHom (Localization.localRingHom Q.1 Q''.1
      (galRestrict R F L S (τ * σ)).toRingEquiv.toRingHom (hcomap_smul R S F L p (τ * σ) h12)) :=
    Localization.isLocalHom_localRingHom Q.1 Q''.1
      (galRestrict R F L S (τ * σ)).toRingEquiv.toRingHom (hcomap_smul R S F L p (τ * σ) h12)
  rw [actionB_apply, actionB_apply, actionB_apply, ← RingHom.comp_apply, ← completionMap_comp]
  have hloc : (Localization.localRingHom Q'.1 Q''.1
      (galRestrict R F L S τ).toRingEquiv.toRingHom (hcomap_smul R S F L p τ h2)).comp
      (Localization.localRingHom Q.1 Q'.1
      (galRestrict R F L S σ).toRingEquiv.toRingHom (hcomap_smul R S F L p σ h1)) =
      Localization.localRingHom Q.1 Q''.1
      (galRestrict R F L S (τ * σ)).toRingEquiv.toRingHom (hcomap_smul R S F L p (τ * σ) h12) := by
    apply IsLocalization.ringHom_ext Q.1.primeCompl
    ext s
    simp [map_mul]
  exact congrArg (fun φ ↦ φ x) (completionMap_congr hloc)

private noncomputable def actionM
    (R S F L : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S] [Module.Finite R S]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [Algebra R L]
    [IsScalarTower R F L] [IsScalarTower R S L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
    (_hp : p = P.comap (algebraMap R S))
    [IsDomain (LocalCompletion (Localization.AtPrime p))]
    [IsDomain (LocalCompletion (Localization.AtPrime P))]
    (hfQ : ∀ Q : p.primesOver S, Function.Injective (completedInclusion p Q.1 Q.2.2.over))
    (hQ_dom : ∀ Q : p.primesOver S, IsDomain (LocalCompletion (Localization.AtPrime Q.1)))
    (σ : L ≃ₐ[F] L) {Q Q' : p.primesOver S} (hQ : Q' = smulQ R S F L p σ Q) :
    letI : IsDomain (LocalCompletion (Localization.AtPrime Q.1)) := hQ_dom Q
    letI : IsDomain (LocalCompletion (Localization.AtPrime Q'.1)) := hQ_dom Q'
    letI : Algebra (FractionRing (LocalCompletion (Localization.AtPrime p)))
        (FractionRing (LocalCompletion (Localization.AtPrime Q.1))) :=
      (IsFractionRing.map (hfQ Q)).toAlgebra
    letI : Algebra (FractionRing (LocalCompletion (Localization.AtPrime p)))
        (FractionRing (LocalCompletion (Localization.AtPrime Q'.1))) :=
      (IsFractionRing.map (hfQ Q')).toAlgebra
    FractionRing (LocalCompletion (Localization.AtPrime Q.1))
      ≃ₐ[FractionRing (LocalCompletion (Localization.AtPrime p))]
      FractionRing (LocalCompletion (Localization.AtPrime Q'.1)) := by
  let A := LocalCompletion (Localization.AtPrime p)
  let K := FractionRing A
  let B_Q (Q0 : p.primesOver S) := LocalCompletion (Localization.AtPrime Q0.1)
  let M_Q (Q0 : p.primesOver S) := FractionRing (B_Q Q0)
  letI : Algebra A (B_Q Q) := (completedInclusion p Q.1 Q.2.2.over).toAlgebra
  letI : Algebra A (B_Q Q') := (completedInclusion p Q'.1 Q'.2.2.over).toAlgebra
  letI : IsDomain (B_Q Q) := hQ_dom Q
  letI : IsDomain (B_Q Q') := hQ_dom Q'
  letI : Algebra K (M_Q Q) := (IsFractionRing.map (hfQ Q)).toAlgebra
  letI : Algebra K (M_Q Q') := (IsFractionRing.map (hfQ Q')).toAlgebra
  let aB : B_Q Q ≃ₐ[A] B_Q Q' := actionB R S F L p σ hQ
  let e := IsFractionRing.ringEquivOfRingEquiv (K := M_Q Q) (L := M_Q Q') aB.toRingEquiv
  refine { __ := e, commutes' := fun k ↦ ?_ }
  obtain ⟨a, d, rfl⟩ := IsLocalization.exists_mk'_eq A⁰ k
  have hd_unit : IsUnit (algebraMap A K d.1) := IsLocalization.map_units K d
  apply (IsUnit.map (algebraMap K (M_Q Q')) hd_unit).mul_right_cancel
  have he_alg (x : A) : e (algebraMap K (M_Q Q) (algebraMap A K x)) =
      algebraMap K (M_Q Q') (algebraMap A K x) := by
    have h1 : algebraMap K (M_Q Q) (algebraMap A K x) =
        algebraMap (B_Q Q) (M_Q Q) (algebraMap A (B_Q Q) x) := by
      change IsFractionRing.map (hfQ Q) (algebraMap A K x) =
        algebraMap (B_Q Q) (M_Q Q) (completedInclusion p Q.1 Q.2.2.over x)
      exact IsLocalization.map_eq _ x
    have h2 : algebraMap K (M_Q Q') (algebraMap A K x) =
        algebraMap (B_Q Q') (M_Q Q') (algebraMap A (B_Q Q') x) := by
      change IsFractionRing.map (hfQ Q') (algebraMap A K x) =
        algebraMap (B_Q Q') (M_Q Q') (completedInclusion p Q'.1 Q'.2.2.over x)
      exact IsLocalization.map_eq _ x
    rw [h1, h2, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    change algebraMap (B_Q Q') (M_Q Q') (aB (algebraMap A (B_Q Q) x)) = _
    rw [aB.commutes]
  calc
    e (algebraMap K (M_Q Q) (IsLocalization.mk' K a d)) *
        algebraMap K (M_Q Q') (algebraMap A K d.1)
      = e (algebraMap K (M_Q Q) (IsLocalization.mk' K a d)) *
          e (algebraMap K (M_Q Q) (algebraMap A K d.1)) := by rw [he_alg]
    _ = e (algebraMap K (M_Q Q) (IsLocalization.mk' K a d * algebraMap A K d.1)) := by
          rw [← map_mul, ← map_mul]
    _ = e (algebraMap K (M_Q Q) (algebraMap A K a)) := by
          rw [IsLocalization.mk'_spec]
    _ = algebraMap K (M_Q Q') (algebraMap A K a) := he_alg a
    _ = algebraMap K (M_Q Q') (IsLocalization.mk' K a d * algebraMap A K d.1) := by
          rw [IsLocalization.mk'_spec]
    _ = algebraMap K (M_Q Q') (IsLocalization.mk' K a d) *
          algebraMap K (M_Q Q') (algebraMap A K d.1) := map_mul _ _ _

private lemma actionM_algebraMap
    (R S F L : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S] [Module.Finite R S]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [Algebra R L]
    [IsScalarTower R F L] [IsScalarTower R S L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
    (hp : p = P.comap (algebraMap R S))
    [IsDomain (LocalCompletion (Localization.AtPrime p))]
    [IsDomain (LocalCompletion (Localization.AtPrime P))]
    (hfQ : ∀ Q : p.primesOver S, Function.Injective (completedInclusion p Q.1 Q.2.2.over))
    (hQ_dom : ∀ Q : p.primesOver S, IsDomain (LocalCompletion (Localization.AtPrime Q.1)))
    (σ : L ≃ₐ[F] L) {Q Q' : p.primesOver S} (hQ : Q' = smulQ R S F L p σ Q)
    (b : LocalCompletion (Localization.AtPrime Q.1)) :
    letI := hQ_dom Q
    letI := hQ_dom Q'
    actionM R S F L p P hp hfQ hQ_dom σ hQ
      (algebraMap (LocalCompletion (Localization.AtPrime Q.1)) _ b) =
    algebraMap (LocalCompletion (Localization.AtPrime Q'.1)) _ (actionB R S F L p σ hQ b) := by
  let : IsDomain (LocalCompletion (Localization.AtPrime Q.1)) := hQ_dom Q
  let : IsDomain (LocalCompletion (Localization.AtPrime Q'.1)) := hQ_dom Q'
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap _ b

private lemma actionM_one
    (R S F L : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S] [Module.Finite R S]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [Algebra R L]
    [IsScalarTower R F L] [IsScalarTower R S L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
    (hp : p = P.comap (algebraMap R S))
    [IsDomain (LocalCompletion (Localization.AtPrime p))]
    [IsDomain (LocalCompletion (Localization.AtPrime P))]
    (hfQ : ∀ Q : p.primesOver S, Function.Injective (completedInclusion p Q.1 Q.2.2.over))
    (hQ_dom : ∀ Q : p.primesOver S, IsDomain (LocalCompletion (Localization.AtPrime Q.1)))
    {Q : p.primesOver S} (x : FractionRing (LocalCompletion (Localization.AtPrime Q.1))) :
    letI := hQ_dom Q
    actionM R S F L p P hp hfQ hQ_dom 1 (smulQ_one R S F L p Q).symm x = x := by
  let : IsDomain (LocalCompletion (Localization.AtPrime Q.1)) := hQ_dom Q
  have h_ring :
      (actionM R S F L p P hp hfQ hQ_dom 1 (smulQ_one R S F L p Q).symm).toRingHom =
      RingHom.id (FractionRing (LocalCompletion (Localization.AtPrime Q.1))) := by
    refine IsLocalization.ringHom_ext (LocalCompletion (Localization.AtPrime Q.1))⁰
      (RingHom.ext fun b ↦ ?_)
    change actionM R S F L p P hp hfQ hQ_dom 1 (smulQ_one R S F L p Q).symm
        (algebraMap (LocalCompletion (Localization.AtPrime Q.1)) _ b) =
      algebraMap (LocalCompletion (Localization.AtPrime Q.1)) _ b
    have hb := actionM_algebraMap R S F L p P hp hfQ hQ_dom 1 (smulQ_one R S F L p Q).symm b
    rw [hb]
    exact congrArg (algebraMap (LocalCompletion (Localization.AtPrime Q.1)) _)
      (actionB_one R S F L p b)
  exact congrArg (fun φ ↦ φ x) h_ring

private lemma actionM_comp
    (R S F L : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S] [Module.Finite R S]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [Algebra R L]
    [IsScalarTower R F L] [IsScalarTower R S L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
    (hp : p = P.comap (algebraMap R S))
    [IsDomain (LocalCompletion (Localization.AtPrime p))]
    [IsDomain (LocalCompletion (Localization.AtPrime P))]
    (hfQ : ∀ Q : p.primesOver S, Function.Injective (completedInclusion p Q.1 Q.2.2.over))
    (hQ_dom : ∀ Q : p.primesOver S, IsDomain (LocalCompletion (Localization.AtPrime Q.1)))
    (τ σ : L ≃ₐ[F] L) {Q Q' Q'' : p.primesOver S}
    (h1 : Q' = smulQ R S F L p σ Q) (h2 : Q'' = smulQ R S F L p τ Q')
    (x : FractionRing (LocalCompletion (Localization.AtPrime Q.1))) :
    letI := hQ_dom Q
    letI := hQ_dom Q'
    letI := hQ_dom Q''
    actionM R S F L p P hp hfQ hQ_dom τ h2 (actionM R S F L p P hp hfQ hQ_dom σ h1 x) =
      actionM R S F L p P hp hfQ hQ_dom (τ * σ)
        (h2.trans ((congrArg (smulQ R S F L p τ) h1).trans (smulQ_mul R S F L p τ σ Q).symm)) x := by
  let : IsDomain (LocalCompletion (Localization.AtPrime Q.1)) := hQ_dom Q
  let : IsDomain (LocalCompletion (Localization.AtPrime Q'.1)) := hQ_dom Q'
  let : IsDomain (LocalCompletion (Localization.AtPrime Q''.1)) := hQ_dom Q''
  let B_Q0 := LocalCompletion (Localization.AtPrime Q.1)
  let h12 := h2.trans ((congrArg (smulQ R S F L p τ) h1).trans (smulQ_mul R S F L p τ σ Q).symm)
  have h_ring :
      ((actionM R S F L p P hp hfQ hQ_dom τ h2).toRingHom.comp
        (actionM R S F L p P hp hfQ hQ_dom σ h1).toRingHom) =
      (actionM R S F L p P hp hfQ hQ_dom (τ * σ) h12).toRingHom := by
    refine IsLocalization.ringHom_ext (LocalCompletion (Localization.AtPrime Q.1))⁰
      (RingHom.ext fun b ↦ ?_)
    change actionM R S F L p P hp hfQ hQ_dom τ h2
        (actionM R S F L p P hp hfQ hQ_dom σ h1
          (algebraMap (LocalCompletion (Localization.AtPrime Q.1)) _ b)) =
      actionM R S F L p P hp hfQ hQ_dom (τ * σ) h12
        (algebraMap (LocalCompletion (Localization.AtPrime Q.1)) _ b)
    have h_s := actionM_algebraMap R S F L p P hp hfQ hQ_dom σ h1 b
    have h_t := actionM_algebraMap R S F L p P hp hfQ hQ_dom τ h2 (actionB R S F L p σ h1 b)
    have h_ts := actionM_algebraMap R S F L p P hp hfQ hQ_dom (τ * σ) h12 b
    rw [h_s, h_t, h_ts]
    exact congrArg (algebraMap (LocalCompletion (Localization.AtPrime Q''.1)) _)
      (actionB_comp R S F L p τ σ h1 h2 b)
  exact congrArg (fun φ ↦ φ x) h_ring

private lemma completedInclusion_injective_of_primesOver
    (R S F L : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S] [Module.Finite R S]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [Algebra R L]
    [IsScalarTower R F L] [IsScalarTower R S L]
    (p : Ideal R) [p.IsPrime]
    [IsDomain (LocalCompletion (Localization.AtPrime p))] (Q : p.primesOver S) :
    Function.Injective (completedInclusion p Q.1 Q.2.2.over) := by
  have hinj_RS : Function.Injective (algebraMap R S) := by
    have hinj_RL : Function.Injective (algebraMap R L) := by
      rw [IsScalarTower.algebraMap_eq R F L]
      exact (RingHom.injective (algebraMap F L)).comp (IsFractionRing.injective R F)
    rw [IsScalarTower.algebraMap_eq R S L] at hinj_RL
    exact Function.Injective.of_comp hinj_RL
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj_RS
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  let R_p := Localization.AtPrime p
  let A := LocalCompletion R_p
  let B_Q (Q0 : p.primesOver S) := LocalCompletion (Localization.AtPrime Q0.1)
  let : ∀ Q0 : p.primesOver S, Algebra A (B_Q Q0) :=
    fun Q0 ↦ (completedInclusion p Q0.1 Q0.2.2.over).toAlgebra
  have : ∀ Q0 : p.primesOver S, IsScalarTower R A (B_Q Q0) :=
    fun Q0 ↦ IsScalarTower.of_algebraMap_eq' (by
      refine RingHom.ext fun r ↦ ?_
      change algebraMap R (B_Q Q0) r =
        completedInclusion p Q0.1 Q0.2.2.over (algebraMap R _ r)
      simp only [completedInclusion, AdicCompletion.algebraMap_apply,
        completionMap_of, Localization.localRingHom_to_map]
      rw [← IsScalarTower.algebraMap_apply R S (Localization.AtPrime Q0.1)]
      rfl)
  let Ψ : A ⊗[R] S ≃ₐ[A] Π Q0 : p.primesOver S, B_Q Q0 := completionTensorEquiv p
  have hAS_tf : ∀ (a : A), a ≠ 0 → ∀ (x : A ⊗[R] S), a • x = 0 → x = 0 :=
    tensor_torsion_free R S F L p
  have : IsNoetherian R S := isNoetherian_of_isNoetherianRing_of_finite R S
  have : IsNoetherianRing S := isNoetherianRing_iff.mpr (isNoetherian_of_tower R inferInstance)
  have : Q.1.IsPrime := Q.2.1
  have : IsNoetherianRing (Localization.AtPrime Q.1) :=
    IsLocalization.isNoetherianRing Q.1.primeCompl _ inferInstance
  have : IsLocalRing (B_Q Q) := inferInstance
  have : Nontrivial (B_Q Q) := inferInstance
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  let eQ : Π Q' : p.primesOver S, B_Q Q' := Pi.single Q 1
  have heQ_smul : a • eQ = 0 := by
    refine funext fun Q' ↦ ?_
    rw [Pi.smul_apply, Pi.zero_apply, Algebra.smul_def, mul_comm]
    by_cases hQ : Q' = Q
    · subst hQ; simp only [eQ, Pi.single_eq_same, one_mul]; exact ha
    · simp [eQ, Pi.single_eq_of_ne hQ]
  have hx0 : Ψ.symm eQ = 0 := hAS_tf a ha0 (Ψ.symm eQ) (by rw [← map_smul, heQ_smul, map_zero])
  have heQ0 : eQ = 0 := by simpa using congrArg Ψ hx0
  have h10 : (1 : B_Q Q) = 0 := by
    have := congrFun heQ0 Q
    simp [eQ] at this
  exact one_ne_zero h10

private noncomputable def galTensorEquiv
    (R S F L : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S] [Module.Finite R S]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [Algebra R L]
    [IsScalarTower R F L] [IsScalarTower R S L]
    [FaithfulSMul R S] [Algebra.IsIntegral R S] [IsIntegralClosure S R L]
    (p : Ideal R) [p.IsPrime]
    [IsDomain (LocalCompletion (Localization.AtPrime p))]
    (hfQ : ∀ Q : p.primesOver S, Function.Injective (completedInclusion p Q.1 Q.2.2.over))
    (hQ_dom : ∀ Q : p.primesOver S, IsDomain (LocalCompletion (Localization.AtPrime Q.1)))
    [Algebra F (FractionRing (LocalCompletion (Localization.AtPrime p)))]
    [IsScalarTower R F (FractionRing (LocalCompletion (Localization.AtPrime p)))] :
    letI (Q : p.primesOver S) : IsDomain (LocalCompletion (Localization.AtPrime Q.1)) := hQ_dom Q
    letI (Q : p.primesOver S) :
        Algebra (FractionRing (LocalCompletion (Localization.AtPrime p)))
          (FractionRing (LocalCompletion (Localization.AtPrime Q.1))) :=
      (IsFractionRing.map (hfQ Q)).toAlgebra
    FractionRing (LocalCompletion (Localization.AtPrime p)) ⊗[F] L ≃ₐ[
        FractionRing (LocalCompletion (Localization.AtPrime p))]
      Π Q : p.primesOver S, FractionRing (LocalCompletion (Localization.AtPrime Q.1)) := by
  let A := LocalCompletion (Localization.AtPrime p)
  let K := FractionRing A
  let B_Q (Q : p.primesOver S) := LocalCompletion (Localization.AtPrime Q.1)
  let M_Q (Q : p.primesOver S) := FractionRing (B_Q Q)
  letI : ∀ Q : p.primesOver S, Algebra A (B_Q Q) :=
    fun Q ↦ (completedInclusion p Q.1 Q.2.2.over).toAlgebra
  haveI : ∀ Q : p.primesOver S, IsScalarTower R A (B_Q Q) :=
    fun Q ↦ IsScalarTower.of_algebraMap_eq' (by
      refine RingHom.ext fun r ↦ ?_
      change algebraMap R (B_Q Q) r =
        completedInclusion p Q.1 Q.2.2.over (algebraMap R _ r)
      simp only [completedInclusion, AdicCompletion.algebraMap_apply,
        completionMap_of, Localization.localRingHom_to_map]
      rw [← IsScalarTower.algebraMap_apply R S (Localization.AtPrime Q.1)]
      rfl)
  let Ψ : A ⊗[R] S ≃ₐ[A] Π Q : p.primesOver S, B_Q Q := completionTensorEquiv p
  letI (Q : p.primesOver S) : IsDomain (B_Q Q) := hQ_dom Q
  letI (Q : p.primesOver S) : Algebra K (M_Q Q) := (IsFractionRing.map (hfQ Q)).toAlgebra
  haveI (Q : p.primesOver S) : IsScalarTower A K (M_Q Q) := ⟨fun a k m ↦ by
    rw [Algebra.smul_def (R := K) (a • k) m, Algebra.smul_def (R := A) a k, map_mul, mul_assoc,
      Algebra.smul_def (R := K) k m, Algebra.smul_def (R := A) a (algebraMap K (M_Q Q) k * m)]
    congr 1
    rw [IsScalarTower.algebraMap_apply A (B_Q Q) (M_Q Q)]
    change IsFractionRing.map (hfQ Q) (algebraMap A K a) =
      algebraMap (B_Q Q) (M_Q Q) (completedInclusion p Q.1 Q.2.2.over a)
    exact IsLocalization.map_eq _ a⟩
  haveI (Q : p.primesOver S) : FaithfulSMul A (B_Q Q) :=
    (faithfulSMul_iff_algebraMap_injective A (B_Q Q)).mpr (hfQ Q)
  haveI : Fintype (p.primesOver S) := (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  haveI : Module.Finite A (A ⊗[R] S) := inferInstance
  haveI : Module.Finite A (Π Q : p.primesOver S, B_Q Q) := Module.Finite.equiv Ψ.toLinearEquiv
  haveI : ∀ Q0 : p.primesOver S, Nonempty (B_Q Q0) := fun Q0 ↦ ⟨0⟩
  have hBQ_fin (Q : p.primesOver S) : Module.Finite A (B_Q Q) :=
    Module.Finite.of_surjective (Pi.evalAlgHom A _ Q).toLinearMap (Function.surjective_eval Q)
  have hBQ_int (Q : p.primesOver S) : Algebra.IsIntegral A (B_Q Q) :=
    letI := hBQ_fin Q
    Algebra.IsIntegral.of_finite A (B_Q Q)
  let fracEquiv (Q : p.primesOver S) : K ⊗[A] B_Q Q ≃ₐ[K] M_Q Q :=
    letI := hBQ_int Q
    fracCompletionEquiv K (M_Q Q)
  haveI : IsScalarTower R A K := inferInstance
  let eFS_L : F ⊗[R] S ≃ₐ[F] L := fracBaseTensorEquiv R S F L
  let ePiK : K ⊗[A] (Π Q : p.primesOver S, B_Q Q) ≃ₐ[K] Π Q : p.primesOver S, K ⊗[A] B_Q Q :=
    Algebra.TensorProduct.piRight A K K B_Q
  let ePiFrac : (Π Q : p.primesOver S, K ⊗[A] B_Q Q) ≃ₐ[K] Π Q : p.primesOver S, M_Q Q :=
    { __ := RingEquiv.piCongrRight (fun Q ↦ (fracEquiv Q).toRingEquiv)
      commutes' := fun k ↦ by ext Q; exact (fracEquiv Q).commutes k }
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eFS_L.symm).trans <|
    (Algebra.TensorProduct.cancelBaseChange R F K K S).trans <|
    (Algebra.TensorProduct.cancelBaseChange R A K K S).symm.trans <|
    (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) Ψ).trans <|
    ePiK.trans ePiFrac

private lemma galTensorEquiv_tmul_algebraMap
    (R S F L : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S] [Module.Finite R S]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [Algebra R L]
    [IsScalarTower R F L] [IsScalarTower R S L]
    [FaithfulSMul R S] [Algebra.IsIntegral R S] [IsIntegralClosure S R L]
    (p : Ideal R) [p.IsPrime]
    [IsDomain (LocalCompletion (Localization.AtPrime p))]
    (hfQ : ∀ Q : p.primesOver S, Function.Injective (completedInclusion p Q.1 Q.2.2.over))
    (hQ_dom : ∀ Q : p.primesOver S, IsDomain (LocalCompletion (Localization.AtPrime Q.1)))
    [Algebra F (FractionRing (LocalCompletion (Localization.AtPrime p)))]
    [IsScalarTower R F (FractionRing (LocalCompletion (Localization.AtPrime p)))]
    (s : S) (Q : p.primesOver S) :
    letI (Q0 : p.primesOver S) : IsDomain (LocalCompletion (Localization.AtPrime Q0.1)) := hQ_dom Q0
    galTensorEquiv R S F L p hfQ hQ_dom (1 ⊗ₜ[F] algebraMap S L s) Q =
      algebraMap (LocalCompletion (Localization.AtPrime Q.1))
        (FractionRing (LocalCompletion (Localization.AtPrime Q.1)))
        (AdicCompletion.of (maximalIdeal (Localization.AtPrime Q.1)) _
          (algebraMap S (Localization.AtPrime Q.1) s)) := by
  let A := LocalCompletion (Localization.AtPrime p)
  let K := FractionRing A
  let B_Q (Q0 : p.primesOver S) := LocalCompletion (Localization.AtPrime Q0.1)
  let M_Q (Q0 : p.primesOver S) := FractionRing (B_Q Q0)
  let : ∀ Q0 : p.primesOver S, Algebra A (B_Q Q0) :=
    fun Q0 ↦ (completedInclusion p Q0.1 Q0.2.2.over).toAlgebra
  have : ∀ Q0 : p.primesOver S, IsScalarTower R A (B_Q Q0) :=
    fun Q0 ↦ IsScalarTower.of_algebraMap_eq' (by
      refine RingHom.ext fun r ↦ ?_
      change algebraMap R (B_Q Q0) r =
        completedInclusion p Q0.1 Q0.2.2.over (algebraMap R _ r)
      simp only [completedInclusion, AdicCompletion.algebraMap_apply,
        completionMap_of, Localization.localRingHom_to_map]
      rw [← IsScalarTower.algebraMap_apply R S (Localization.AtPrime Q0.1)]
      rfl)
  let Ψ : A ⊗[R] S ≃ₐ[A] Π Q0 : p.primesOver S, B_Q Q0 := completionTensorEquiv p
  let : ∀ Q0 : p.primesOver S, IsDomain (B_Q Q0) := hQ_dom
  let : ∀ Q0 : p.primesOver S, Algebra K (M_Q Q0) := fun Q0 ↦ (IsFractionRing.map (hfQ Q0)).toAlgebra
  have : ∀ Q0 : p.primesOver S, IsScalarTower A K (M_Q Q0) := fun Q0 ↦ ⟨fun a k m ↦ by
    rw [Algebra.smul_def (R := K) (a • k) m, Algebra.smul_def (R := A) a k, map_mul, mul_assoc,
      Algebra.smul_def (R := K) k m, Algebra.smul_def (R := A) a (algebraMap K (M_Q Q0) k * m)]
    congr 1
    rw [IsScalarTower.algebraMap_apply A (B_Q Q0) (M_Q Q0)]
    change IsFractionRing.map (hfQ Q0) (algebraMap A K a) =
      algebraMap (B_Q Q0) (M_Q Q0) (completedInclusion p Q0.1 Q0.2.2.over a)
    exact IsLocalization.map_eq _ a⟩
  have : ∀ Q0 : p.primesOver S, FaithfulSMul A (B_Q Q0) :=
    fun Q0 ↦ (faithfulSMul_iff_algebraMap_injective A (B_Q Q0)).mpr (hfQ Q0)
  have : Fintype (p.primesOver S) := (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  have : Module.Finite A (A ⊗[R] S) := inferInstance
  have : Module.Finite A (Π Q0 : p.primesOver S, B_Q Q0) := Module.Finite.equiv Ψ.toLinearEquiv
  have : ∀ Q0 : p.primesOver S, Nonempty (B_Q Q0) := fun Q0 ↦ ⟨0⟩
  have hBQ_fin : Module.Finite A (B_Q Q) :=
    Module.Finite.of_surjective (Pi.evalAlgHom A _ Q).toLinearMap (Function.surjective_eval Q)
  have : Algebra.IsIntegral A (B_Q Q) :=
    letI := hBQ_fin
    Algebra.IsIntegral.of_finite A (B_Q Q)
  have : IsScalarTower R A K := inferInstance
  dsimp only [galTensorEquiv]
  simp only [AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq,
    fracBaseTensorEquiv_symm_algebraMap, Algebra.TensorProduct.cancelBaseChange_tmul, one_smul,
    Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.piRight_tmul]
  change (fracCompletionEquiv K (M_Q Q)) (1 ⊗ₜ[A] Ψ (1 ⊗ₜ[R] s) Q) = _
  rw [fracCompletionEquiv_tmul, map_one, one_mul, completionTensorEquiv_apply_tmul, map_one, one_mul]

private lemma actionM_galTensorEquiv
    (R S F L : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S] [Module.Finite R S]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [Algebra R L]
    [IsScalarTower R F L] [IsScalarTower R S L]
    [FaithfulSMul R S] [Algebra.IsIntegral R S] [IsIntegralClosure S R L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
    (hp : p = P.comap (algebraMap R S))
    [IsDomain (LocalCompletion (Localization.AtPrime p))]
    [IsDomain (LocalCompletion (Localization.AtPrime P))]
    (hfQ : ∀ Q : p.primesOver S, Function.Injective (completedInclusion p Q.1 Q.2.2.over))
    (hQ_dom : ∀ Q : p.primesOver S, IsDomain (LocalCompletion (Localization.AtPrime Q.1)))
    [Algebra F (FractionRing (LocalCompletion (Localization.AtPrime p)))]
    [IsScalarTower R F (FractionRing (LocalCompletion (Localization.AtPrime p)))]
    (σ : L ≃ₐ[F] L) {Q Q' : p.primesOver S} (hQ : Q' = smulQ R S F L p σ Q)
    (z : FractionRing (LocalCompletion (Localization.AtPrime p)) ⊗[F] L) :
    letI (Q0 : p.primesOver S) : IsDomain (LocalCompletion (Localization.AtPrime Q0.1)) := hQ_dom Q0
    letI (Q0 : p.primesOver S) :
        Algebra (FractionRing (LocalCompletion (Localization.AtPrime p)))
          (FractionRing (LocalCompletion (Localization.AtPrime Q0.1))) :=
      (IsFractionRing.map (hfQ Q0)).toAlgebra
    actionM R S F L p P hp hfQ hQ_dom σ hQ (galTensorEquiv R S F L p hfQ hQ_dom z Q) =
      galTensorEquiv R S F L p hfQ hQ_dom
        (Algebra.TensorProduct.map (AlgHom.id F _) σ.toAlgHom z) Q' := by
  let A := LocalCompletion (Localization.AtPrime p)
  let K := FractionRing A
  let B_Q (Q0 : p.primesOver S) := LocalCompletion (Localization.AtPrime Q0.1)
  let M_Q (Q0 : p.primesOver S) := FractionRing (B_Q Q0)
  let : ∀ Q0 : p.primesOver S, IsDomain (B_Q Q0) := hQ_dom
  let : ∀ Q0 : p.primesOver S, Algebra K (M_Q Q0) := fun Q0 ↦ (IsFractionRing.map (hfQ Q0)).toAlgebra
  let galEquiv := galTensorEquiv R S F L p hfQ hQ_dom
  let lhsHom : K ⊗[F] L →ₐ[K] M_Q Q' :=
    (actionM R S F L p P hp hfQ hQ_dom σ hQ).toAlgHom.comp
      ((Pi.evalAlgHom K M_Q Q).comp galEquiv.toAlgHom)
  let rhsHom : K ⊗[F] L →ₐ[K] M_Q Q' :=
    { toRingHom := ((Pi.evalAlgHom K M_Q Q').comp galEquiv.toAlgHom).toRingHom.comp
        (Algebra.TensorProduct.map (AlgHom.id F K) σ.toAlgHom).toRingHom
      commutes' := fun k ↦ by
        have hk : Algebra.TensorProduct.map (AlgHom.id F K) σ.toAlgHom
            (algebraMap K (K ⊗[F] L) k) = algebraMap K (K ⊗[F] L) k := by
          simp [Algebra.TensorProduct.algebraMap_apply]
        change (galEquiv (Algebra.TensorProduct.map (AlgHom.id F K) σ.toAlgHom
          (algebraMap K (K ⊗[F] L) k))) Q' = algebraMap K (M_Q Q') k
        exact (congrArg (fun z ↦ galEquiv z Q') hk).trans
          (congrFun (galEquiv.commutes k) Q') }
  suffices h : ∀ w : K ⊗[F] L, lhsHom w = rhsHom w from h z
  intro w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul k l =>
    have hkl : k ⊗ₜ[F] l = (algebraMap K (K ⊗[F] L) k) * (1 ⊗ₜ[F] l) := by
      simp [Algebra.TensorProduct.algebraMap_apply]
    rw [hkl, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
    congr 1
    have hg_eq :
        lhsHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom =
        rhsHom.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom := by
      have : IsLocalization (Algebra.algebraMapSubmonoid S R⁰) L :=
        IsIntegralClosure.isLocalization R F L S
      apply IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid S R⁰)
      ext s
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply, lhsHom, rhsHom,
        AlgHom.coe_comp, Pi.evalAlgHom_apply, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
      rw [galTensorEquiv_tmul_algebraMap R S F L p hfQ hQ_dom s Q]
      have hm_eq : (actionM R S F L p P hp hfQ hQ_dom σ hQ) (algebraMap (B_Q Q) (M_Q Q)
          (AdicCompletion.of (maximalIdeal (Localization.AtPrime Q.1)) _
            (algebraMap S (Localization.AtPrime Q.1) s))) =
          algebraMap (B_Q Q') (M_Q Q')
            (actionB R S F L p σ hQ (AdicCompletion.of (maximalIdeal (Localization.AtPrime Q.1)) _
              (algebraMap S (Localization.AtPrime Q.1) s))) :=
        actionM_algebraMap R S F L p P hp hfQ hQ_dom σ hQ _
      rw [hm_eq, actionB_of R S F L p σ hQ s, ← algebraMap_galRestrict_apply R σ s,
        galTensorEquiv_tmul_algebraMap R S F L p hfQ hQ_dom (galRestrict R F L S σ s) Q']
    exact congrArg (fun φ ↦ φ l) hg_eq

private noncomputable def phiHom
    (R S F L : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S] [Module.Finite R S]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [Algebra R L]
    [IsScalarTower R F L] [IsScalarTower R S L]
    [IsIntegralClosure S R L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
    (hp : p = P.comap (algebraMap R S))
    [IsDomain (LocalCompletion (Localization.AtPrime p))]
    [IsDomain (LocalCompletion (Localization.AtPrime P))]
    (hfQ : ∀ Q : p.primesOver S, Function.Injective (completedInclusion p Q.1 Q.2.2.over))
    (hQ_dom : ∀ Q : p.primesOver S, IsDomain (LocalCompletion (Localization.AtPrime Q.1))) :
    letI : Algebra (FractionRing (LocalCompletion (Localization.AtPrime p)))
        (FractionRing (LocalCompletion (Localization.AtPrime P))) :=
      (IsFractionRing.map
        (K := FractionRing (LocalCompletion (Localization.AtPrime p)))
        (L := FractionRing (LocalCompletion (Localization.AtPrime P)))
        (hfQ ⟨P, inferInstance, ⟨hp⟩⟩)).toAlgebra
    decompositionGroup R S F L P →*
      (FractionRing (LocalCompletion (Localization.AtPrime P))
        ≃ₐ[FractionRing (LocalCompletion (Localization.AtPrime p))]
        FractionRing (LocalCompletion (Localization.AtPrime P))) := by
  let : MulSemiringAction (L ≃ₐ[F] L) S := IsIntegralClosure.MulSemiringAction R F L S
  letI : Algebra (FractionRing (LocalCompletion (Localization.AtPrime p)))
      (FractionRing (LocalCompletion (Localization.AtPrime P))) :=
    (IsFractionRing.map
      (K := FractionRing (LocalCompletion (Localization.AtPrime p)))
      (L := FractionRing (LocalCompletion (Localization.AtPrime P)))
      (hfQ ⟨P, inferInstance, ⟨hp⟩⟩)).toAlgebra
  have hP_stab (σ : decompositionGroup R S F L P) :
      (⟨P, inferInstance, ⟨hp⟩⟩ : p.primesOver S) =
        smulQ R S F L p σ.1 ⟨P, inferInstance, ⟨hp⟩⟩ := by
    ext1
    exact (σ.property : (galRestrict R F L S σ.1) • P = P).symm
  exact
    { toFun := fun σ ↦
        { __ := (actionM R S F L p P hp hfQ hQ_dom (Q := ⟨P, inferInstance, ⟨hp⟩⟩)
            (Q' := ⟨P, inferInstance, ⟨hp⟩⟩) σ.1 (hP_stab σ)).toRingEquiv
          commutes' := fun k ↦
            (actionM R S F L p P hp hfQ hQ_dom (Q := ⟨P, inferInstance, ⟨hp⟩⟩)
              (Q' := ⟨P, inferInstance, ⟨hp⟩⟩) σ.1 (hP_stab σ)).commutes k }
      map_one' := by
        apply AlgEquiv.ext
        intro x
        exact actionM_one R S F L p P hp hfQ hQ_dom (Q := ⟨P, inferInstance, ⟨hp⟩⟩) x
      map_mul' := fun τ σ ↦ by
        apply AlgEquiv.ext
        intro x
        exact (actionM_comp R S F L p P hp hfQ hQ_dom
          (Q := ⟨P, inferInstance, ⟨hp⟩⟩) (Q' := ⟨P, inferInstance, ⟨hp⟩⟩)
          (Q'' := ⟨P, inferInstance, ⟨hp⟩⟩) τ.1 σ.1 (hP_stab σ) (hP_stab τ) x).symm }

private lemma phiHom_apply
    (R S F L : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S] [Module.Finite R S]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [Algebra R L]
    [IsScalarTower R F L] [IsScalarTower R S L]
    [IsIntegralClosure S R L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
    (hp : p = P.comap (algebraMap R S))
    [IsDomain (LocalCompletion (Localization.AtPrime p))]
    [IsDomain (LocalCompletion (Localization.AtPrime P))]
    (hfQ : ∀ Q : p.primesOver S, Function.Injective (completedInclusion p Q.1 Q.2.2.over))
    (hQ_dom : ∀ Q : p.primesOver S, IsDomain (LocalCompletion (Localization.AtPrime Q.1)))
    (σ : decompositionGroup R S F L P)
    (x : FractionRing (LocalCompletion (Localization.AtPrime P))) :
    letI : Algebra (FractionRing (LocalCompletion (Localization.AtPrime p)))
        (FractionRing (LocalCompletion (Localization.AtPrime P))) :=
      (IsFractionRing.map
        (K := FractionRing (LocalCompletion (Localization.AtPrime p)))
        (L := FractionRing (LocalCompletion (Localization.AtPrime P)))
        (hfQ ⟨P, inferInstance, ⟨hp⟩⟩)).toAlgebra
    phiHom R S F L p P hp hfQ hQ_dom σ x =
      actionM R S F L p P hp hfQ hQ_dom (Q := ⟨P, inferInstance, ⟨hp⟩⟩)
        (Q' := ⟨P, inferInstance, ⟨hp⟩⟩) σ.1
        (by ext1; exact (σ.property : (galRestrict R F L S σ.1) • P = P).symm) x := by
  dsimp only [phiHom]
  rfl

private lemma phiHom_action
    (R S F L : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S] [Module.Finite R S]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [Algebra R L]
    [IsScalarTower R F L] [IsScalarTower R S L]
    [IsIntegralClosure S R L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
    (hp : p = P.comap (algebraMap R S))
    [IsDomain (LocalCompletion (Localization.AtPrime p))]
    [IsDomain (LocalCompletion (Localization.AtPrime P))]
    (hfQ : ∀ Q : p.primesOver S, Function.Injective (completedInclusion p Q.1 Q.2.2.over))
    (hQ_dom : ∀ Q : p.primesOver S, IsDomain (LocalCompletion (Localization.AtPrime Q.1)))
    (σ : decompositionGroup R S F L P)
    (x : LocalCompletion (Localization.AtPrime P)) :
    letI : Algebra (FractionRing (LocalCompletion (Localization.AtPrime p)))
        (FractionRing (LocalCompletion (Localization.AtPrime P))) :=
      (IsFractionRing.map
        (K := FractionRing (LocalCompletion (Localization.AtPrime p)))
        (L := FractionRing (LocalCompletion (Localization.AtPrime P)))
        (hfQ ⟨P, inferInstance, ⟨hp⟩⟩)).toAlgebra
    phiHom R S F L p P hp hfQ hQ_dom σ
      (algebraMap (LocalCompletion (Localization.AtPrime P))
        (FractionRing (LocalCompletion (Localization.AtPrime P))) x) =
      algebraMap (LocalCompletion (Localization.AtPrime P))
        (FractionRing (LocalCompletion (Localization.AtPrime P)))
        (completedAction R S F L P σ x) := by
  let : MulSemiringAction (L ≃ₐ[F] L) S := IsIntegralClosure.MulSemiringAction R F L S
  let P₀ : p.primesOver S := ⟨P, inferInstance, ⟨hp⟩⟩
  have hP_stab : P₀ = smulQ R S F L p σ.1 P₀ := by
    ext1
    exact (σ.property : (galRestrict R F L S σ.1) • P = P).symm
  have h1 :
      phiHom R S F L p P hp hfQ hQ_dom σ
        (algebraMap (LocalCompletion (Localization.AtPrime P))
          (FractionRing (LocalCompletion (Localization.AtPrime P))) x) =
      actionM R S F L p P hp hfQ hQ_dom σ.1 hP_stab
        (algebraMap (LocalCompletion (Localization.AtPrime P))
          (FractionRing (LocalCompletion (Localization.AtPrime P))) x) := by
    dsimp only [phiHom]
    rfl
  rw [h1, actionM_algebraMap R S F L p P hp hfQ hQ_dom σ.1 hP_stab x]
  rfl

private lemma phiHom_injective
    (R S F L : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S] [Module.Finite R S]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [Algebra R L]
    [IsScalarTower R F L] [IsScalarTower R S L]
    [FaithfulSMul R S] [Algebra.IsIntegral R S] [IsIntegralClosure S R L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
    (hp : p = P.comap (algebraMap R S))
    [IsDomain (LocalCompletion (Localization.AtPrime p))]
    [IsDomain (LocalCompletion (Localization.AtPrime P))]
    (hfQ : ∀ Q : p.primesOver S, Function.Injective (completedInclusion p Q.1 Q.2.2.over))
    (hQ_dom : ∀ Q : p.primesOver S, IsDomain (LocalCompletion (Localization.AtPrime Q.1)))
    [Algebra F (FractionRing (LocalCompletion (Localization.AtPrime p)))]
    [IsScalarTower R F (FractionRing (LocalCompletion (Localization.AtPrime p)))] :
    Function.Injective (phiHom R S F L p P hp hfQ hQ_dom) := by
  let : MulSemiringAction (L ≃ₐ[F] L) S := IsIntegralClosure.MulSemiringAction R F L S
  let A := LocalCompletion (Localization.AtPrime p)
  let K := FractionRing A
  let B_Q (Q : p.primesOver S) := LocalCompletion (Localization.AtPrime Q.1)
  let M_Q (Q : p.primesOver S) := FractionRing (B_Q Q)
  let P₀ : p.primesOver S := ⟨P, inferInstance, ⟨hp⟩⟩
  let : ∀ Q : p.primesOver S, IsDomain (B_Q Q) := hQ_dom
  let : ∀ Q : p.primesOver S, Algebra K (M_Q Q) := fun Q ↦ (IsFractionRing.map (hfQ Q)).toAlgebra
  let : Algebra (FractionRing (LocalCompletion (Localization.AtPrime p)))
      (FractionRing (LocalCompletion (Localization.AtPrime P))) :=
    (IsFractionRing.map
      (K := FractionRing (LocalCompletion (Localization.AtPrime p)))
      (L := FractionRing (LocalCompletion (Localization.AtPrime P)))
      (hfQ ⟨P, inferInstance, ⟨hp⟩⟩)).toAlgebra
  let galEquiv := galTensorEquiv R S F L p hfQ hQ_dom
  have hP_stab (σ : decompositionGroup R S F L P) : P₀ = smulQ R S F L p σ.1 P₀ := by
    ext1
    exact (σ.property : (galRestrict R F L S σ.1) • P = P).symm
  rw [injective_iff_map_eq_one]
  intro σ hσ
  apply Subtype.ext
  ext l
  let ιL : L →+* M_Q P₀ :=
    ((Pi.evalAlgHom K M_Q P₀).comp galEquiv.toAlgHom).toRingHom.comp
      Algebra.TensorProduct.includeRight.toRingHom
  have hιL_inj : Function.Injective ιL := RingHom.injective ιL
  apply hιL_inj
  have h1 : ιL (σ.1 l) =
      galEquiv (Algebra.TensorProduct.map (AlgHom.id F K) σ.1.toAlgHom (1 ⊗ₜ[F] l)) P₀ := by
    simp only [ιL, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, AlgHom.coe_comp, Pi.evalAlgHom_apply, AlgEquiv.coe_toAlgHom,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, AlgHom.coe_id,
      id_eq]
  have h2 : galEquiv (Algebra.TensorProduct.map (AlgHom.id F K) σ.1.toAlgHom (1 ⊗ₜ[F] l)) P₀ =
      actionM R S F L p P hp hfQ hQ_dom σ.1 (hP_stab σ) (galEquiv (1 ⊗ₜ[F] l) P₀) :=
    (actionM_galTensorEquiv R S F L p P hp hfQ hQ_dom σ.1 (hP_stab σ) (1 ⊗ₜ[F] l)).symm
  have h3 : actionM R S F L p P hp hfQ hQ_dom σ.1 (hP_stab σ) (galEquiv (1 ⊗ₜ[F] l) P₀) =
      phiHom R S F L p P hp hfQ hQ_dom σ (galEquiv (1 ⊗ₜ[F] l) P₀) :=
    (phiHom_apply R S F L p P hp hfQ hQ_dom σ (galEquiv (1 ⊗ₜ[F] l) P₀)).symm
  rw [h1, h2, h3, hσ, AlgEquiv.one_apply]
  rfl

private lemma fixedField_phiHom_eq_bot
    (R S F L : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [Algebra R S] [Module.Finite R S]
    [Field F] [Field L] [Algebra R F] [IsFractionRing R F] [Algebra S L] [IsFractionRing S L]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L] [Algebra R L]
    [IsScalarTower R F L] [IsScalarTower R S L]
    [FaithfulSMul R S] [Algebra.IsIntegral R S] [IsIntegralClosure S R L]
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
    (hp : p = P.comap (algebraMap R S))
    [IsDomain (LocalCompletion (Localization.AtPrime p))]
    [IsDomain (LocalCompletion (Localization.AtPrime P))]
    (hfQ : ∀ Q : p.primesOver S, Function.Injective (completedInclusion p Q.1 Q.2.2.over))
    (hQ_dom : ∀ Q : p.primesOver S, IsDomain (LocalCompletion (Localization.AtPrime Q.1)))
    [Algebra F (FractionRing (LocalCompletion (Localization.AtPrime p)))]
    [IsScalarTower R F (FractionRing (LocalCompletion (Localization.AtPrime p)))] :
    letI : Algebra (FractionRing (LocalCompletion (Localization.AtPrime p)))
        (FractionRing (LocalCompletion (Localization.AtPrime P))) :=
      (IsFractionRing.map
        (K := FractionRing (LocalCompletion (Localization.AtPrime p)))
        (L := FractionRing (LocalCompletion (Localization.AtPrime P)))
        (hfQ ⟨P, inferInstance, ⟨hp⟩⟩)).toAlgebra
    IntermediateField.fixedField (phiHom R S F L p P hp hfQ hQ_dom).range = ⊥ := by
  let : MulSemiringAction (L ≃ₐ[F] L) S := IsIntegralClosure.MulSemiringAction R F L S
  have : SMulCommClass (L ≃ₐ[F] L) R S := ⟨fun g r s ↦ by
    change galRestrict R F L S g (r • s) = r • galRestrict R F L S g s
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes]⟩
  let A := LocalCompletion (Localization.AtPrime p)
  let K := FractionRing A
  let B_Q (Q : p.primesOver S) := LocalCompletion (Localization.AtPrime Q.1)
  let M_Q (Q : p.primesOver S) := FractionRing (B_Q Q)
  let P₀ : p.primesOver S := ⟨P, inferInstance, ⟨hp⟩⟩
  let : ∀ Q : p.primesOver S, IsDomain (B_Q Q) := hQ_dom
  let : ∀ Q : p.primesOver S, Algebra K (M_Q Q) := fun Q ↦ (IsFractionRing.map (hfQ Q)).toAlgebra
  let : Algebra (FractionRing (LocalCompletion (Localization.AtPrime p)))
      (FractionRing (LocalCompletion (Localization.AtPrime P))) :=
    (IsFractionRing.map
      (K := FractionRing (LocalCompletion (Localization.AtPrime p)))
      (L := FractionRing (LocalCompletion (Localization.AtPrime P)))
      (hfQ ⟨P, inferInstance, ⟨hp⟩⟩)).toAlgebra
  let galEquiv := galTensorEquiv R S F L p hfQ hQ_dom
  let Φ := phiHom R S F L p P hp hfQ hQ_dom
  have hP_stab (σ : decompositionGroup R S F L P) : P₀ = smulQ R S F L p σ.1 P₀ := by
    ext1
    exact (σ.property : (galRestrict R F L S σ.1) • P = P).symm
  have actionM_congr {σ₁ σ₂ : L ≃ₐ[F] L} (hs : σ₁ = σ₂) {Q Q' : p.primesOver S}
      (h1 : Q' = smulQ R S F L p σ₁ Q) (h2 : Q' = smulQ R S F L p σ₂ Q) (x : M_Q Q) :
      actionM R S F L p P hp hfQ hQ_dom σ₁ h1 x =
        actionM R S F L p P hp hfQ hQ_dom σ₂ h2 x := by
    subst hs; rfl
  rw [eq_bot_iff]
  intro x hx
  have : Algebra.IsInvariant R S (L ≃ₐ[F] L) :=
    Algebra.isInvariant_of_isGalois R F L S
  have htrans (Q : p.primesOver S) : ∃ g : L ≃ₐ[F] L, Q = smulQ R S F L p g P₀ := by
    have : Q.1.IsPrime := Q.2.1
    have : Q.1.LiesOver p := Q.2.2
    have : P.LiesOver p := ⟨hp⟩
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq R S (L ≃ₐ[F] L) P Q.1
      ((P.over_def p).symm.trans (Q.1.over_def p))
    exact ⟨g, by ext1; exact hg⟩
  choose gQ hgQ using htrans
  let y : Π Q : p.primesOver S, M_Q Q := fun Q ↦ actionM R S F L p P hp hfQ hQ_dom (gQ Q) (hgQ Q) x
  let z : K ⊗[F] L := galEquiv.symm y
  have hz_gal (τ : L ≃ₐ[F] L) :
      Algebra.TensorProduct.map (AlgHom.id F K) τ.toAlgHom z = z := by
    apply galEquiv.injective
    ext Q'
    let Q := smulQ R S F L p τ⁻¹ Q'
    have hQ' : Q' = smulQ R S F L p τ Q := by
      rw [← smulQ_mul, mul_inv_cancel, smulQ_one]
    rw [← actionM_galTensorEquiv R S F L p P hp hfQ hQ_dom τ hQ' z, galEquiv.apply_symm_apply]
    change actionM R S F L p P hp hfQ hQ_dom τ hQ'
      (actionM R S F L p P hp hfQ hQ_dom (gQ Q) (hgQ Q) x) =
      actionM R S F L p P hp hfQ hQ_dom (gQ Q') (hgQ Q') x
    let h_comp1 := hQ'.trans
      ((congrArg (smulQ R S F L p τ) (hgQ Q)).trans (smulQ_mul R S F L p τ (gQ Q) P₀).symm)
    let σ0 : L ≃ₐ[F] L := (gQ Q')⁻¹ * (τ * gQ Q)
    have hσ0_mem : σ0 ∈ decompositionGroup R S F L P := by
      have h1 : smulQ R S F L p σ0 P₀ = P₀ := by
        change smulQ R S F L p ((gQ Q')⁻¹ * (τ * gQ Q)) P₀ = P₀
        rw [smulQ_mul, smulQ_mul, ← hgQ Q, ← hQ']
        nth_rw 2 [hgQ Q']
        rw [← smulQ_mul, inv_mul_cancel, smulQ_one]
      exact congrArg Subtype.val h1
    let σ : decompositionGroup R S F L P := ⟨σ0, hσ0_mem⟩
    have hxσ : Φ σ x = x := hx ⟨Φ σ, ⟨σ, rfl⟩⟩
    have h_eq_σ : τ * gQ Q = gQ Q' * σ.1 := by simp [σ, σ0]
    let h_comp2 := (hgQ Q').trans
      ((congrArg (smulQ R S F L p (gQ Q')) (hP_stab σ)).trans
        (smulQ_mul R S F L p (gQ Q') σ.1 P₀).symm)
    rw [actionM_comp R S F L p P hp hfQ hQ_dom τ (gQ Q) (hgQ Q) hQ' x,
      actionM_congr h_eq_σ h_comp1 h_comp2 x,
      ← actionM_comp R S F L p P hp hfQ hQ_dom (gQ Q') σ.1 (hP_stab σ) (hgQ Q') x]
    have hact_σ : actionM R S F L p P hp hfQ hQ_dom σ.1 (hP_stab σ) x = Φ σ x :=
      (phiHom_apply R S F L p P hp hfQ hQ_dom σ x).symm
    rw [hact_σ, hxσ]
  obtain ⟨k, hk⟩ := fixed_of_tensor_galois F L K z hz_gal
  have hk_eq : galEquiv z P₀ = algebraMap K (M_Q P₀) k := by
    rw [← hk, galEquiv.commutes]
    rfl
  have hz_P0 : galEquiv z P₀ = y P₀ := congrFun (galEquiv.apply_symm_apply y) P₀
  have hx_P0 : y P₀ = x := by
    let σP : decompositionGroup R S F L P := ⟨gQ P₀, congrArg Subtype.val (hgQ P₀).symm⟩
    have hxσ : actionM R S F L p P hp hfQ hQ_dom σP.1 (hP_stab σP) x = x := by
      have h1 : Φ σP x = x := hx ⟨Φ σP, ⟨σP, rfl⟩⟩
      rw [phiHom_apply R S F L p P hp hfQ hQ_dom σP x] at h1
      exact h1
    exact (actionM_congr rfl (hgQ P₀) (hP_stab σP) x).trans hxσ
  rw [← hx_P0, ← hz_P0, hk_eq]
  change algebraMap (FractionRing (LocalCompletion (Localization.AtPrime p)))
    (FractionRing (LocalCompletion (Localization.AtPrime P))) k ∈ _
  exact IntermediateField.algebraMap_mem _ k

theorem prove_main : type_of% @OMA.S_mo_47619.main := by
  intro R S F L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hR p _ P _ hp _ _
  have hinj_RS : Function.Injective (algebraMap R S) := by
    have hinj_RL : Function.Injective (algebraMap R L) := by
      rw [IsScalarTower.algebraMap_eq R F L]
      exact (RingHom.injective (algebraMap F L)).comp (IsFractionRing.injective R F)
    rw [IsScalarTower.algebraMap_eq R S L] at hinj_RL
    exact Function.Injective.of_comp hinj_RL
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj_RS
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  have : IsIntegralClosure S R L := IsIntegralClosure.of_isIntegrallyClosed S R L
  let : MulSemiringAction (L ≃ₐ[F] L) S := IsIntegralClosure.MulSemiringAction R F L S
  have : SMulCommClass (L ≃ₐ[F] L) R S := ⟨fun g r s ↦ by
    change galRestrict R F L S g (r • s) = r • galRestrict R F L S g s
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes]⟩
  let R_p := Localization.AtPrime p
  let A := LocalCompletion R_p
  let B := LocalCompletion (Localization.AtPrime P)
  let f := completedInclusion p P hp
  let B_Q (Q : p.primesOver S) := LocalCompletion (Localization.AtPrime Q.1)
  have hfQ (Q : p.primesOver S) : Function.Injective (completedInclusion p Q.1 Q.2.2.over) :=
    completedInclusion_injective_of_primesOver R S F L p Q
  let P₀ : p.primesOver S := ⟨P, inferInstance, ⟨hp⟩⟩
  have hf : Function.Injective f := hfQ P₀
  refine ⟨hf, ?_⟩
  let : Algebra (FractionRing A) (FractionRing B) :=
    (IsFractionRing.map (K := FractionRing A) (L := FractionRing B) hf).toAlgebra
  have hQ_domain (Q : p.primesOver S) : IsDomain (B_Q Q) :=
    isDomain_completion_of_primesOver R S F L p P hp Q
  let K := FractionRing A
  let M_Q (Q : p.primesOver S) := FractionRing (B_Q Q)
  let : ∀ Q : p.primesOver S, IsDomain (B_Q Q) := hQ_domain
  let : ∀ Q : p.primesOver S, Algebra K (M_Q Q) :=
    fun Q ↦ (IsFractionRing.map (K := K) (L := M_Q Q) (hfQ Q)).toAlgebra
  have hinj_RA : Function.Injective (algebraMap R A) := by
    have : IsNoetherianRing R_p := IsLocalization.isNoetherianRing p.primeCompl R_p inferInstance
    have : IsHausdorff (maximalIdeal R_p) R_p :=
      IsHausdorff.of_isLocalRing (maximalIdeal R_p) R_p Ideal.IsPrime.ne_top'
    have hinj1 : Function.Injective (algebraMap R R_p) :=
      IsLocalization.injective R_p (le_nonZeroDivisors_of_noZeroDivisors (S := p.primeCompl)
        (fun h0 ↦ h0 p.zero_mem))
    have hinj2 : Function.Injective (algebraMap R_p A) := by
      change Function.Injective (AdicCompletion.of (maximalIdeal R_p) R_p)
      exact AdicCompletion.of_injective (maximalIdeal R_p) R_p
    have : IsScalarTower R R_p A := IsScalarTower.of_algebraMap_eq' (by
      ext r; simp [IsScalarTower.algebraMap_apply R R_p A])
    rw [IsScalarTower.algebraMap_eq R R_p A]
    exact hinj2.comp hinj1
  have hinj_RK : Function.Injective (algebraMap R K) :=
    (IsFractionRing.injective A K).comp hinj_RA
  let : Algebra F K := (IsFractionRing.lift hinj_RK).toAlgebra
  have : IsScalarTower R F K := ⟨fun r f k ↦ by
    rw [Algebra.smul_def (R := F) (r • f) k, Algebra.smul_def (R := R) r f, map_mul, mul_assoc,
      Algebra.smul_def (R := F) f k, Algebra.smul_def (R := R) r (algebraMap F K f * k)]
    congr 1
    change IsFractionRing.lift hinj_RK (algebraMap R F r) = algebraMap R K r
    simp⟩
  let galEquiv := galTensorEquiv R S F L p hfQ hQ_domain
  let Φ : decompositionGroup R S F L P →* (FractionRing B ≃ₐ[FractionRing A] FractionRing B) :=
    phiHom R S F L p P hp hfQ hQ_domain
  have hΦ_action (σ : decompositionGroup R S F L P) (x : B) :
      Φ σ (algebraMap B (FractionRing B) x) =
        algebraMap B (FractionRing B) (completedAction R S F L P σ x) :=
    phiHom_action R S F L p P hp hfQ hQ_domain σ x
  have hΦ_inj : Function.Injective Φ := phiHom_injective R S F L p P hp hfQ hQ_domain
  have : FiniteDimensional K (FractionRing B) := by
    have : Module.Finite K (K ⊗[F] L) := inferInstance
    have : Module.Finite K (Π Q : p.primesOver S, M_Q Q) :=
      Module.Finite.equiv galEquiv.toLinearEquiv
    exact Module.Finite.of_surjective (Pi.evalAlgHom K M_Q P₀).toLinearMap
      (Function.surjective_eval P₀)
  have hΦ_fixed : IntermediateField.fixedField Φ.range = ⊥ :=
    fixedField_phiHom_eq_bot R S F L p P hp hfQ hQ_domain
  have hΦ_range : Φ.range = ⊤ := by
    have hfix := IntermediateField.fixingSubgroup_fixedField Φ.range
    rw [hΦ_fixed, IntermediateField.fixingSubgroup_bot] at hfix
    exact hfix.symm
  have hΦ_surj : Function.Surjective Φ := by
    rw [← MonoidHom.range_eq_top]
    exact hΦ_range
  exact ⟨MulEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩, hΦ_action⟩

end MainProof

end OMA.P_mo_47619

theorem OMA.solution : type_of% @OMA.S_mo_47619.main :=
  OMA.P_mo_47619.prove_main
