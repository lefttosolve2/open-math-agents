import OMAStatements.S_mo_361417

open AlgebraicGeometry CategoryTheory Opposite OMA.S_mo_361417

namespace OMA.P_mo_361417

abbrev P := Polynomial ℂ

structure C0 where
  val : ℂ

private lemma C0_ext {a b : C0} (h : a.val = b.val) : a = b := by cases a; cases b; congr

instance : AddCommGroup C0 where
  add a b := ⟨a.val + b.val⟩
  zero := ⟨0⟩
  neg a := ⟨-a.val⟩
  nsmul n a := ⟨(n : ℂ) * a.val⟩
  zsmul n a := ⟨(n : ℂ) * a.val⟩
  add_assoc a b c := C0_ext (add_assoc a.val b.val c.val)
  zero_add a := C0_ext (zero_add a.val)
  add_zero a := C0_ext (add_zero a.val)
  neg_add_cancel a := C0_ext (neg_add_cancel a.val)
  add_comm a b := C0_ext (add_comm a.val b.val)
  nsmul_zero a := C0_ext (by change ((0 : ℕ) : ℂ) * a.val = 0; simp)
  nsmul_succ n a := C0_ext (by change ((n + 1 : ℕ) : ℂ) * a.val = (n : ℂ) * a.val + a.val; push_cast; ring)
  zsmul_zero' a := C0_ext (by change ((0 : ℤ) : ℂ) * a.val = 0; simp)
  zsmul_succ' n a := C0_ext (by change ((n.succ : ℤ) : ℂ) * a.val = (n : ℂ) * a.val + a.val; push_cast; ring)
  zsmul_neg' n a := C0_ext (by
    change ((Int.negSucc n : ℤ) : ℂ) * a.val = -((n.succ : ℕ) * a.val)
    rw [Int.cast_negSucc]; push_cast; ring)

instance : Module ℂ C0 where
  smul c a := ⟨c * a.val⟩
  one_smul a := C0_ext (one_mul a.val)
  mul_smul c₁ c₂ a := C0_ext (mul_assoc c₁ c₂ a.val)
  smul_zero c := C0_ext (mul_zero c)
  smul_add c a b := C0_ext (mul_add c a.val b.val)
  add_smul c₁ c₂ a := C0_ext (add_mul c₁ c₂ a.val)
  zero_smul a := C0_ext (zero_mul a.val)

instance : Module P C0 where
  smul p a := ⟨p.eval 0 * a.val⟩
  one_smul a := C0_ext (by change (1 : P).eval 0 * a.val = a.val; simp)
  mul_smul p q a := C0_ext (by change (p * q).eval 0 * a.val = p.eval 0 * (q.eval 0 * a.val); simp [mul_assoc])
  smul_zero p := C0_ext (mul_zero _)
  smul_add p a b := C0_ext (mul_add _ _ _)
  add_smul p q a := C0_ext (by change (p + q).eval 0 * a.val = p.eval 0 * a.val + q.eval 0 * a.val; simp [add_mul])
  zero_smul a := C0_ext (by change (0 : P).eval 0 * a.val = 0; simp)

instance : Module Pᵐᵒᵖ C0 where
  smul p a := ⟨p.unop.eval 0 * a.val⟩
  one_smul a := C0_ext (by change (1 : Pᵐᵒᵖ).unop.eval 0 * a.val = a.val; simp)
  mul_smul p q a := C0_ext (by
    change (p * q).unop.eval 0 * a.val = p.unop.eval 0 * (q.unop.eval 0 * a.val); simp [mul_comm, mul_left_comm])
  smul_zero p := C0_ext (mul_zero _)
  smul_add p a b := C0_ext (mul_add _ _ _)
  add_smul p q a := C0_ext (by
    change (p + q).unop.eval 0 * a.val = p.unop.eval 0 * a.val + q.unop.eval 0 * a.val; simp [add_mul])
  zero_smul a := C0_ext (by change (0 : Pᵐᵒᵖ).unop.eval 0 * a.val = 0; simp)

instance : IsCentralScalar P C0 := ⟨fun _ _ => rfl⟩

instance : IsScalarTower ℂ P C0 :=
  ⟨fun c p a => C0_ext (by
    change (c • p).eval 0 * a.val = c * (p.eval 0 * a.val)
    simp [Polynomial.smul_eq_C_mul, mul_assoc])⟩

instance : IsScalarTower ℂ Pᵐᵒᵖ C0 :=
  ⟨fun c p a => C0_ext (by
    change (c • p).unop.eval 0 * a.val = c * (p.unop.eval 0 * a.val)
    simp [MulOpposite.unop_smul, Polynomial.smul_eq_C_mul, mul_assoc])⟩

abbrev A0 := TrivSqZeroExt P C0
noncomputable def fstAlg : A0 →ₐ[ℂ] P := TrivSqZeroExt.fstHom ℂ P C0

lemma nil_A0_eq : nilradical A0 = RingHom.ker fstAlg.toRingHom := by
  apply le_antisymm
  · rintro x ⟨n, hn⟩
    change fstAlg x = 0
    exact eq_zero_of_pow_eq_zero (by rw [← map_pow, hn, map_zero])
  · intro x hx
    have hfst : x.fst = 0 := RingHom.mem_ker.mp hx
    exact ⟨2, by rw [sq]; exact TrivSqZeroExt.ext (by simp [hfst]) (C0_ext <| by simp [hfst])⟩

lemma finiteType_A0 : Algebra.FiniteType ℂ A0 := by
  let φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] A0 :=
    MvPolynomial.aeval ![TrivSqZeroExt.inl Polynomial.X, TrivSqZeroExt.inr ⟨1⟩]
  refine Algebra.FiniteType.of_surjective φ fun x => ?_
  have hC : ∀ c : ℂ, TrivSqZeroExt.inl (Polynomial.C c) ∈ φ.range := fun c =>
    ⟨MvPolynomial.C c, by change φ (MvPolynomial.C c) = _; rw [MvPolynomial.aeval_C]; rfl⟩
  have hinl : ∀ p : P, TrivSqZeroExt.inl p ∈ φ.range := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [TrivSqZeroExt.inl_add]; exact φ.range.add_mem hp hq
    | monomial n a =>
      have hX : TrivSqZeroExt.inl Polynomial.X ∈ φ.range := ⟨MvPolynomial.X 0, by simp [φ]⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial, TrivSqZeroExt.inl_mul]
      exact φ.range.mul_mem (hC a) (by simpa [TrivSqZeroExt.inl_pow] using φ.range.pow_mem hX n)
  have hinr : TrivSqZeroExt.inr x.snd ∈ φ.range := by
    have h1 : TrivSqZeroExt.inr (⟨1⟩ : C0) ∈ φ.range := ⟨MvPolynomial.X 1, by simp [φ]⟩
    have hmul : TrivSqZeroExt.inl (Polynomial.C x.snd.val) * TrivSqZeroExt.inr (⟨1⟩ : C0) =
        TrivSqZeroExt.inr x.snd := by
      refine TrivSqZeroExt.ext (by simp) (C0_ext ?_)
      simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, MulOpposite.op_zero, zero_smul, add_zero]
      change (Polynomial.C x.snd.val).eval 0 * 1 = x.snd.val
      simp
    rw [← hmul]
    exact φ.range.mul_mem (hC x.snd.val) h1
  obtain ⟨u, hu⟩ := hinl x.fst
  obtain ⟨v, hv⟩ := hinr
  refine ⟨u + v, ?_⟩
  rw [map_add]
  change φ.toRingHom u + φ.toRingHom v = x
  rw [hu, hv]
  exact TrivSqZeroExt.ext (by simp) (C0_ext <| by simp)

noncomputable def qEquiv : (A0 ⧸ nilradical A0) ≃ₐ[ℂ] P where
  toFun := Ideal.Quotient.lift (nilradical A0) fstAlg.toRingHom fun _ hx => RingHom.mem_ker.mp (nil_A0_eq ▸ hx)
  invFun p := Ideal.Quotient.mk (nilradical A0) (TrivSqZeroExt.inl p)
  left_inv q := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk (nilradical A0) (TrivSqZeroExt.inl (fstAlg a)) = Ideal.Quotient.mk _ a
    rw [Ideal.Quotient.eq]
    change TrivSqZeroExt.inl (fstAlg a) - a ∈ nilradical A0
    rw [nil_A0_eq]; simp [fstAlg]
  right_inv p := by simp [fstAlg]
  map_mul' := map_mul _
  map_add' := map_add _
  commutes' c := by
    change Ideal.Quotient.lift (nilradical A0) fstAlg.toRingHom _
      (Ideal.Quotient.mk (nilradical A0) (algebraMap ℂ A0 c)) = _
    rw [Ideal.Quotient.lift_mk]; exact AlgHom.commutes fstAlg c

lemma isValid_A0 : IsValidAffineScheme A0 := by
  have hft : Algebra.FiniteType ℂ A0 := finiteType_A0
  haveI : IsNoetherianRing A0 := Algebra.FiniteType.isNoetherianRing ℂ A0
  have hnil_prime : (nilradical A0).IsPrime := by rw [nil_A0_eq]; exact RingHom.ker_isPrime fstAlg.toRingHom
  let p0 : PrimeSpectrum A0 := ⟨nilradical A0, hnil_prime⟩
  let p1 : PrimeSpectrum A0 := ⟨RingHom.ker ((Polynomial.evalRingHom 0).comp fstAlg.toRingHom), RingHom.ker_isPrime _⟩
  have hlt : p0 < p1 := by
    rw [lt_iff_le_not_ge]
    refine ⟨fun x hx => ?_, fun hle => ?_⟩
    · change x ∈ nilradical A0 at hx; rw [nil_A0_eq] at hx
      change Polynomial.eval 0 (fstAlg x) = 0
      rw [show fstAlg x = fstAlg.toRingHom x from rfl, RingHom.mem_ker.mp hx, Polynomial.eval_zero]
    · have hX : TrivSqZeroExt.inl Polynomial.X ∈ p1.asIdeal := by
        change Polynomial.eval 0 (fstAlg (TrivSqZeroExt.inl Polynomial.X)) = 0; simp [fstAlg]
      have hX0 : TrivSqZeroExt.inl Polynomial.X ∉ p0.asIdeal := by
        intro h; change _ ∈ nilradical A0 at h; rw [nil_A0_eq] at h
        have hxf : (Polynomial.X : P) = 0 := by simpa [fstAlg] using RingHom.mem_ker.mp h
        exact Polynomial.X_ne_zero hxf
      exact hX0 (hle hX)
  have hirr : IsIrreducible (Set.univ : Set (PrimeSpectrum A0)) :=
    PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.2 (by rw [PrimeSpectrum.vanishingIdeal_univ]; exact hnil_prime)
  have hirrSp : IrreducibleSpace (PrimeSpectrum A0) :=
    { isPreirreducible_univ := hirr.isPreirreducible, toNonempty := ⟨p0⟩ }
  refine ⟨hft, inferInstance, hirrSp, ?_, fun p hp => ?_, ?_, ?_⟩
  · change 1 ≤ Order.krullDim (PrimeSpectrum A0); exact Order.one_le_krullDim_iff.mpr ⟨p0, p1, hlt⟩
  · have hpeq : p.asIdeal = nilradical A0 := le_antisymm (hp.2 ⟨hnil_prime, bot_le⟩ (nilradical_le_prime p.asIdeal)) (nilradical_le_prime p.asIdeal)
    have hloc_red : IsReduced (Localization.AtPrime (nilradical A0)) := by
      rw [isReduced_iff]
      intro z ⟨n, hn⟩
      obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (nilradical A0).primeCompl z
      have hpow : IsLocalization.mk' (Localization.AtPrime (nilradical A0)) (a ^ n) (s ^ n) = 0 := by
        simpa [IsLocalization.mk'_pow] using hn
      obtain ⟨t, ht⟩ := (IsLocalization.mk'_eq_zero_iff (a ^ n) (s ^ n)).mp hpow
      have htfst : fstAlg t.1 ≠ 0 := by simpa [nil_A0_eq] using t.2
      have hafst : fstAlg a = 0 := by
        have h0 := congrArg fstAlg ht; simp only [map_mul, map_pow, map_zero] at h0
        exact (mul_eq_zero.mp h0).elim (fun h => absurd h htfst) eq_zero_of_pow_eq_zero
      have ha_nil : a = TrivSqZeroExt.inr a.snd := by
        have hfst : a.fst = 0 := by simpa [fstAlg] using hafst
        exact TrivSqZeroExt.ext (by simp [hfst]) (C0_ext <| by simp)
      have hXa : TrivSqZeroExt.inl Polynomial.X * a = 0 := by
        rw [ha_nil]; refine TrivSqZeroExt.ext (by simp) (C0_ext ?_)
        simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, smul_zero]
        change (Polynomial.X • a.snd + 0).val = (0 : C0).val
        rw [add_zero]; change Polynomial.eval 0 Polynomial.X * a.snd.val = 0; simp
      have hXnin : TrivSqZeroExt.inl Polynomial.X ∉ nilradical A0 := by
        intro h; rw [nil_A0_eq] at h
        exact @Polynomial.X_ne_zero ℂ _ _ (by simpa [fstAlg] using RingHom.mem_ker.mp h)
      exact (IsLocalization.mk'_eq_zero_iff a s).mpr ⟨⟨TrivSqZeroExt.inl Polynomial.X, hXnin⟩, hXa⟩
    have hm : p.asIdeal.primeCompl.map (RingEquiv.refl A0).toMonoidHom = (nilradical A0).primeCompl := by
      ext x; simp [hpeq]
    let e : Localization.AtPrime p.asIdeal ≃+* Localization.AtPrime (nilradical A0) :=
      IsLocalization.ringEquivOfRingEquiv _ _ (RingEquiv.refl A0) hm
    rw [isReduced_iff]
    intro z ⟨n, hn⟩
    have hez : e z = 0 := eq_zero_of_pow_eq_zero (by rw [← map_pow, hn, map_zero])
    exact e.injective (hez.trans (map_zero e).symm)
  · have hcol : p1.asIdeal = (⊥ : Ideal A0).colon {TrivSqZeroExt.inr (⟨1⟩ : C0)} := by
      ext x
      rw [Submodule.mem_colon_singleton, Ideal.mem_bot, smul_eq_mul]
      change Polynomial.eval 0 (fstAlg x) = 0 ↔ x * TrivSqZeroExt.inr (⟨1⟩ : C0) = 0
      refine ⟨fun h => TrivSqZeroExt.ext (by simp) (C0_ext ?_), fun h => ?_⟩
      · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
          MulOpposite.op_zero, zero_smul, add_zero]
        change x.fst.eval 0 * 1 = 0; simpa [fstAlg] using h
      · have hm := congrArg (fun u : A0 => u.snd.val) h
        simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
          MulOpposite.op_zero, zero_smul, add_zero] at hm
        change x.fst.eval 0 * 1 = 0 at hm; simpa [fstAlg] using hm
    refine ⟨p1.asIdeal, ⟨p1.isPrime, TrivSqZeroExt.inr ⟨1⟩, ?_⟩, fun hmin => ?_⟩
    · rw [← hcol, p1.isPrime.radical]
    · exact hlt.not_ge (hmin.2 ⟨hnil_prime, bot_le⟩ (@nilradical_le_prime _ _ _ p1.isPrime))
  · intro q
    let qP : Ideal P := Ideal.map qEquiv.toRingEquiv q.asIdeal
    haveI : qP.IsPrime := Ideal.map_isPrime_of_equiv qEquiv.toRingEquiv
    have hmem : ∀ z, z ∈ qP ↔ qEquiv.symm z ∈ q.asIdeal := fun z => by
      have hsub : qP = Ideal.comap (qEquiv.symm.toRingHom : P →+* A0 ⧸ nilradical A0) q.asIdeal := by
        apply le_antisymm
        · rw [Ideal.map_le_iff_le_comap]; intro x hx; simpa using hx
        · intro w hw; exact qEquiv.apply_symm_apply w ▸ Ideal.mem_map_of_mem _ hw
      rw [hsub, Ideal.mem_comap]; rfl
    have hmap : q.asIdeal.primeCompl.map qEquiv.toRingEquiv.toMonoidHom = qP.primeCompl := by
      ext y; simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
      refine ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ fun hm => hx (by simpa using (hmem (qEquiv x)).mp hm),
        fun hy => ⟨qEquiv.symm y, fun hx => hy ((hmem y).mpr hx), qEquiv.apply_symm_apply y⟩⟩
    exact @IsRegularLocalRing.of_ringEquiv (Localization.AtPrime qP) _ _ _ _
      (IsLocalization.ringEquivOfRingEquiv _ _ qEquiv.toRingEquiv hmap).symm

lemma part1 :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A),
      IsValidAffineScheme A ∧
      ∃ (r : Scheme.Spec.obj (op (CommRingCat.of A)) ⟶
        Scheme.Spec.obj (op (CommRingCat.of (A ⧸ nilradical A)))),
        canonRed A ≫ r = 𝟙 _ ∧ r ≫ structMor (A ⧸ nilradical A) = structMor A := by
  refine ⟨A0, inferInstance, inferInstance, isValid_A0, ?_⟩
  let sAlg : (A0 ⧸ nilradical A0) →ₐ[ℂ] A0 := (TrivSqZeroExt.inlAlgHom ℂ P C0).comp qEquiv.toAlgHom
  let r : Scheme.Spec.obj (op (CommRingCat.of A0)) ⟶ Scheme.Spec.obj (op (CommRingCat.of (A0 ⧸ nilradical A0))) :=
    Scheme.Spec.map (CommRingCat.ofHom sAlg.toRingHom).op
  refine ⟨r, ?_, ?_⟩
  · have hc : CommRingCat.ofHom sAlg.toRingHom ≫ CommRingCat.ofHom (Ideal.Quotient.mk (nilradical A0)) = 𝟙 _ := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro q
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      change Ideal.Quotient.mk (nilradical A0) (sAlg (Ideal.Quotient.mk (nilradical A0) a)) = Ideal.Quotient.mk (nilradical A0) a
      rw [Ideal.Quotient.eq]
      have hs : sAlg (Ideal.Quotient.mk (nilradical A0) a) = TrivSqZeroExt.inl (fstAlg a) := by simp [sAlg, qEquiv]
      rw [hs]; change TrivSqZeroExt.inl (fstAlg a) - a ∈ nilradical A0; rw [nil_A0_eq]; simp [fstAlg]
    rw [canonRed, ← Scheme.Spec.map_comp, ← op_comp, hc, op_id, Scheme.Spec.map_id]
  · have hs : CommRingCat.ofHom (algebraMap ℂ (A0 ⧸ nilradical A0)) ≫ CommRingCat.ofHom sAlg.toRingHom =
        CommRingCat.ofHom (algebraMap ℂ A0) := by
      apply CommRingCat.hom_ext; apply RingHom.ext; intro c; exact AlgHom.commutes sAlg c
    rw [structMor, structMor, ← Scheme.Spec.map_comp, ← op_comp, hs]

lemma ringHom_split_equiv {C D : Type*} [CommRing C] [CommRing D]
    (ρ : C →+* D) (σ : D →+* C) (h : σ.comp ρ = RingHom.id C) :
    letI : Algebra C D := ρ.toAlgebra
    letI : Module C (RingHom.ker σ) := Module.compHom (RingHom.ker σ) ρ
    Nonempty (D ≃ₗ[C] C × RingHom.ker σ) := by
  letI : Algebra C D := ρ.toAlgebra
  letI : Module C (RingHom.ker σ) := Module.compHom (RingHom.ker σ) ρ
  have hsr : ∀ c, σ (ρ c) = c := RingHom.congr_fun h
  refine ⟨{ toFun := fun d => (σ d, ⟨d - ρ (σ d), by simp [RingHom.mem_ker, hsr]⟩)
            invFun := fun p => ρ p.1 + p.2.1
            map_add' := fun x y => by ext <;> simp [map_add, sub_add_sub_comm]
            map_smul' := fun c d => by
              ext
              · simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, hsr]
              · simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, hsr, mul_sub]
            left_inv := fun d => by simp [add_sub_cancel]
            right_inv := fun ⟨c, ⟨x, hx⟩⟩ => by ext <;> simp [RingHom.mem_ker.mp hx, hsr] }⟩

private lemma appLE_eq_id {Z : Scheme} {f : Z ⟶ Z} (hf : f = 𝟙 Z) (U : Z.Opens)
    (hle : U ≤ f ⁻¹ᵁ U) : f.appLE U U hle = 𝟙 Γ(Z, U) := by
  subst hf
  rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
  ext x
  change (Z.presheaf.map (homOfLE hle).op) x = x
  erw [Subsingleton.elim (homOfLE hle) (𝟙 U), op_id, Z.presheaf.map_id]
  rfl

lemma part2 :
    ∀ (A : Type) [CommRing A] [Algebra ℂ A],
      IsValidAffineScheme A →
      ∀ (r : Scheme.Spec.obj (op (CommRingCat.of A)) ⟶
        Scheme.Spec.obj (op (CommRingCat.of (A ⧸ nilradical A)))),
        canonRed A ≫ r = 𝟙 _ →
        ∃ (k : ℕ)
          (J : ∀ U : (Scheme.Spec.obj (op (CommRingCat.of (A ⧸ nilradical A)))).Opens,
            Ideal Γ(Scheme.Spec.obj (op (CommRingCat.of A)), r ⁻¹ᵁ U)),
          (∀ U, (J U) ^ k = ⊥) ∧
          (∀ U,
            letI : Algebra Γ(Scheme.Spec.obj (op (CommRingCat.of (A ⧸ nilradical A))), U)
              Γ(Scheme.Spec.obj (op (CommRingCat.of A)), r ⁻¹ᵁ U) := (r.app U).hom.toAlgebra
            letI : Module Γ(Scheme.Spec.obj (op (CommRingCat.of (A ⧸ nilradical A))), U) (J U) :=
              Module.compHom (J U) (r.app U).hom
            Nonempty (Γ(Scheme.Spec.obj (op (CommRingCat.of A)), r ⁻¹ᵁ U) ≃ₗ[
              Γ(Scheme.Spec.obj (op (CommRingCat.of (A ⧸ nilradical A))), U)]
              Γ(Scheme.Spec.obj (op (CommRingCat.of (A ⧸ nilradical A))), U) × J U)) := by
  intro A _ _ hval r hr
  haveI : IsNoetherianRing A := hval.2.1
  obtain ⟨k, hk⟩ := IsNoetherianRing.isNilpotent_nilradical A
  rw [Ideal.zero_eq_bot] at hk
  let X := Scheme.Spec.obj (op (CommRingCat.of A))
  let Xred := Scheme.Spec.obj (op (CommRingCat.of (A ⧸ nilradical A)))
  have hUeq : ∀ U : Xred.Opens, U ≤ (canonRed A) ⁻¹ᵁ (r ⁻¹ᵁ U) := fun U q hq => by
    change r ((canonRed A) q) ∈ U; rw [← Scheme.Hom.comp_apply, hr]; exact hq
  let σ : ∀ U : Xred.Opens, Γ(X, r ⁻¹ᵁ U) →+* Γ(Xred, U) :=
    fun U => ((canonRed A).appLE (r ⁻¹ᵁ U) U (hUeq U)).hom
  let J : ∀ U : Xred.Opens, Ideal Γ(X, r ⁻¹ᵁ U) := fun U => RingHom.ker (σ U)
  refine ⟨k, J, fun U => ?_, fun U => ?_⟩
  · rw [eq_bot_iff]
    intro y hy
    have hgerm : ∀ p : PrimeSpectrum A, ∀ hp : p ∈ r ⁻¹ᵁ U, X.presheaf.germ (r ⁻¹ᵁ U) p hp y = 0 := by
      intro p hp
      haveI : p.asIdeal.IsPrime := p.isPrime
      have hker_le : RingHom.ker (Ideal.Quotient.mk (nilradical A)) ≤ p.asIdeal := by
        rw [Ideal.mk_ker]; exact nilradical_le_prime p.asIdeal
      have hcr : (canonRed A) (r p) = p := by
        let q0 : Xred := ⟨Ideal.map (Ideal.Quotient.mk (nilradical A)) p.asIdeal,
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker_le⟩
        have hq0 : (canonRed A) q0 = p := PrimeSpectrum.ext <| by
          change Ideal.comap (Ideal.Quotient.mk (nilradical A)) (Ideal.map _ p.asIdeal) = p.asIdeal
          rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]; exact sup_eq_left.mpr hker_le
        have hrp : r p = q0 := by calc r p = r ((canonRed A) q0) := by rw [hq0]
          _ = (canonRed A ≫ r) q0 := by rw [← Scheme.Hom.comp_apply]
          _ = q0 := by rw [hr]; rfl
        rw [hrp, hq0]
      let q : PrimeSpectrum (A ⧸ nilradical A) := r p
      have hqU : q ∈ U := hp
      let φ : Γ(X, r ⁻¹ᵁ U) →+* Localization.AtPrime p.asIdeal :=
        ((X.presheaf.germ (r ⁻¹ᵁ U) p hp) ≫ (Spec.stalkIso (.of A) p).hom).hom
      have hJ_le : Ideal.map φ (J U) ≤ Ideal.map (algebraMap A (Localization.AtPrime p.asIdeal)) (nilradical A) := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        have hσx : σ U x = 0 := RingHom.mem_ker.mp hx
        let p' : PrimeSpectrum A := q.comap (Ideal.Quotient.mk (nilradical A))
        have hp' : p' = p := hcr
        have hp'_eq : p'.asIdeal = Ideal.comap (Ideal.Quotient.mk (nilradical A)) q.asIdeal := rfl
        have hp'U : p' ∈ r ⁻¹ᵁ U := by rw [hp']; exact hp
        have h1 : (canonRed A).appLE (r ⁻¹ᵁ U) U (hUeq U) ≫ Xred.presheaf.germ U q hqU =
            X.presheaf.germ (r ⁻¹ᵁ U) p' hp'U ≫ (canonRed A).stalkMap q := by
          rw [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
          exact (Scheme.Hom.germ_stalkMap (canonRed A) (r ⁻¹ᵁ U) q hp'U).symm
        have hstalk0 : (canonRed A).stalkMap q (X.presheaf.germ (r ⁻¹ᵁ U) p' hp'U x) = 0 := by
          have hcomp := ConcreteCategory.congr_hom h1 x
          have hg0 : Xred.presheaf.germ U q hqU (σ U x) = 0 := by rw [hσx, map_zero]
          change (Xred.presheaf.germ U q hqU ((canonRed A).appLE (r ⁻¹ᵁ U) U (hUeq U) x)) =
            (canonRed A).stalkMap q (X.presheaf.germ (r ⁻¹ᵁ U) p' hp'U x) at hcomp
          exact hcomp.symm.trans hg0
        have hloc_map : Localization.localRingHom p'.asIdeal q.asIdeal (Ideal.Quotient.mk (nilradical A)) hp'_eq
            ((Spec.stalkIso (.of A) p').hom (X.presheaf.germ (r ⁻¹ᵁ U) p' hp'U x)) = 0 := by
          have hcomm := ConcreteCategory.congr_hom
            (Scheme.localRingHom_comp_stalkIso (CommRingCat.ofHom (Ideal.Quotient.mk (nilradical A))) q)
            (X.presheaf.germ (r ⁻¹ᵁ U) p' hp'U x)
          change (Spec.stalkIso (.of (A ⧸ nilradical A)) q).inv
              (CommRingCat.ofHom (Localization.localRingHom p'.asIdeal q.asIdeal (Ideal.Quotient.mk (nilradical A)) hp'_eq)
                ((Spec.stalkIso (.of A) p').hom (X.presheaf.germ (r ⁻¹ᵁ U) p' hp'U x))) =
              (canonRed A).stalkMap q (X.presheaf.germ (r ⁻¹ᵁ U) p' hp'U x) at hcomm
          rw [hstalk0] at hcomm
          exact (ConcreteCategory.isIso_iff_bijective (Spec.stalkIso (.of (A ⧸ nilradical A)) q).inv).mp inferInstance |>.1
            (by simpa using hcomm)
        let z' := (Spec.stalkIso (.of A) p').hom (X.presheaf.germ (r ⁻¹ᵁ U) p' hp'U x)
        obtain ⟨a, s, hzs⟩ := IsLocalization.exists_mk'_eq p'.asIdeal.primeCompl z'
        have hzs' : IsLocalization.mk' (Localization.AtPrime p'.asIdeal) a s = z' := hzs
        have hs' : Ideal.Quotient.mk (nilradical A) s.1 ∈ q.asIdeal.primeCompl := s.2
        have hz_loc : IsLocalization.mk' (Localization.AtPrime q.asIdeal) (Ideal.Quotient.mk (nilradical A) a)
            ⟨Ideal.Quotient.mk (nilradical A) s.1, hs'⟩ = 0 := by
          change Localization.localRingHom p'.asIdeal q.asIdeal (Ideal.Quotient.mk (nilradical A)) hp'_eq z' = 0 at hloc_map
          rw [← hzs', Localization.localRingHom_mk'] at hloc_map; exact hloc_map
        obtain ⟨⟨u', hu'⟩, hu'eq⟩ := (IsLocalization.mk'_eq_zero_iff (Ideal.Quotient.mk (nilradical A) a) _).mp hz_loc
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u'
        have hu_mem : u ∈ p'.asIdeal.primeCompl := hu'
        have hua_nil : u * a ∈ nilradical A := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact hu'eq
        have hz_eq : z' = algebraMap A (Localization.AtPrime p'.asIdeal) (u * a) *
            IsLocalization.mk' (Localization.AtPrime p'.asIdeal) 1 ⟨u * s.1, p'.asIdeal.primeCompl.mul_mem hu_mem s.2⟩ := by
          rw [← hzs', ← IsLocalization.mk'_one (M := p'.asIdeal.primeCompl) (S := Localization.AtPrime p'.asIdeal) (u * a),
            ← IsLocalization.mk'_mul, mul_one, one_mul]
          exact IsLocalization.mk'_eq_of_eq (M := p'.asIdeal.primeCompl) (S := Localization.AtPrime p'.asIdeal)
            (by dsimp; ring)
        have hz_in : z' ∈ Ideal.map (algebraMap A (Localization.AtPrime p'.asIdeal)) (nilradical A) := by
          rw [hz_eq]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hua_nil)
        have hmem_p : ∀ {r0 : PrimeSpectrum A} (h0 : r0 = p) (hrU : r0 ∈ r ⁻¹ᵁ U),
            ((Spec.stalkIso (.of A) r0).hom (X.presheaf.germ (r ⁻¹ᵁ U) r0 hrU x) ∈
              Ideal.map (algebraMap A (Localization.AtPrime r0.asIdeal)) (nilradical A)) →
            φ x ∈ Ideal.map (algebraMap A (Localization.AtPrime p.asIdeal)) (nilradical A) := by
          rintro r0 rfl hrU h; exact h
        exact hmem_p hp' hp'U hz_in
      have hy0 : φ y = 0 := by
        have hpow_le : (Ideal.map φ (J U)) ^ k ≤
            (Ideal.map (algebraMap A (Localization.AtPrime p.asIdeal)) (nilradical A)) ^ k :=
          pow_le_pow_left' hJ_le k
        have hmem0 : φ y ∈ Ideal.map φ (J U ^ k) := Ideal.mem_map_of_mem φ hy
        rw [Ideal.map_pow] at hmem0
        have hmem := hpow_le hmem0
        rwa [← Ideal.map_pow, hk, Ideal.map_bot, Ideal.mem_bot] at hmem
      exact (ConcreteCategory.isIso_iff_bijective (Spec.stalkIso (.of A) p).hom).mp inferInstance |>.1
        (by simpa [φ] using hy0)
    have hcov : ∀ p : ↥(r ⁻¹ᵁ U), ∃ (V : X.Opens) (hpV : p.1 ∈ V) (iV : V ≤ r ⁻¹ᵁ U),
        X.presheaf.map (homOfLE iV).op y = 0 := fun p => by
      obtain ⟨W, hpW, iWU, _, heq⟩ := X.presheaf.germ_eq p.1 p.2 p.2 y 0 (by simpa using hgerm p.1 p.2)
      exact ⟨W, hpW, iWU.le, by simpa [show (homOfLE iWU.le : W ⟶ r ⁻¹ᵁ U) = iWU from rfl] using heq⟩
    choose V hpV iV hVy using hcov
    refine X.sheaf.eq_of_locally_eq' V (r ⁻¹ᵁ U) (fun p => homOfLE (iV p)) (fun x hx => ?_) y 0 fun p => ?_
    · rw [TopologicalSpace.Opens.mem_iSup]; exact ⟨⟨x, hx⟩, hpV ⟨x, hx⟩⟩
    · exact hVy p
  · have hcomp : (σ U).comp (r.app U).hom = RingHom.id _ := by
      have hcat : r.app U ≫ (canonRed A).appLE (r ⁻¹ᵁ U) U (hUeq U) = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appLE (canonRed A) r U U (hUeq U)]
        exact appLE_eq_id hr U (hUeq U)
      ext c; exact ConcreteCategory.congr_hom hcat c
    exact ringHom_split_equiv (r.app U).hom (σ U) hcomp

end OMA.P_mo_361417

open OMA.P_mo_361417

theorem OMA.solution : type_of% @OMA.S_mo_361417.main := ⟨part1, part2⟩
