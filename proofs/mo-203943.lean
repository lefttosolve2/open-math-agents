import OMAStatements.S_mo_203943

namespace OMA.P_mo_203943

open CategoryTheory CategoryTheory.Abelian Limits OMA.S_mo_203943

/-! ### Part 1: Degree 0 end equals the center -/

private def rmulLinear {R : Type} [Ring R] (r : R) : R →ₗ[R] R where
  toFun x := x * r
  map_add' x y := add_mul x y r
  map_smul' a x := mul_assoc a x r

private def centerSmulLinear {R : Type} [Ring R] (z : Subring.center R)
    (M : ModuleCat.{0} R) : M →ₗ[R] M where
  toFun m := z.1 • m
  map_add' x y := smul_add z.1 x y
  map_smul' r m :=
    smul_comm_of_comm (Subring.mem_center_iff.mp z.2 r).symm m
  where
    smul_comm_of_comm {a b : R} (h : a * b = b * a) (m : M) : a • b • m = b • a • m :=
      (mul_smul a b m).symm.trans ((congrArg (· • m) h).trans (mul_smul b a m))

private lemma addEquiv₀_mk₀ {R : Type} [Ring R] {M N : ModuleCat.{0} R} (f : M ⟶ N) :
    Ext.addEquiv₀ (Ext.mk₀ f) = f :=
  (Ext.mk₀_bijective M N).injective (Ext.mk₀_addEquiv₀_apply (Ext.mk₀ f))

private lemma extEnd0_dinat_hom {R : Type} [Ring R] (α : ExtEnd R 0)
    {M N : ModuleCat.{0} R} (φ : M ⟶ N) :
    φ ≫ Ext.addEquiv₀ (α.1 N) = Ext.addEquiv₀ (α.1 M) ≫ φ := by
  apply (Ext.mk₀_bijective M N).injective
  rw [← Ext.mk₀_comp_mk₀, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply, Ext.mk₀_addEquiv₀_apply]
  exact α.2 φ

private lemma extEnd0_eval_mem_center {R : Type} [Ring R] (α : ExtEnd R 0) :
    (Ext.addEquiv₀ (α.1 (ModuleCat.of R R))).hom 1 ∈ Subring.center R := by
  rw [Subring.mem_center_iff]
  intro r
  have h := extEnd0_dinat_hom α (ModuleCat.ofHom (rmulLinear r))
  have h1 : (Ext.addEquiv₀ (α.1 (ModuleCat.of R R))).hom (1 * r) =
      (Ext.addEquiv₀ (α.1 (ModuleCat.of R R))).hom 1 * r := by
    have := congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R => f.hom 1) h
    simpa [rmulLinear] using this
  have h2 : (Ext.addEquiv₀ (α.1 (ModuleCat.of R R))).hom (r • (1 : R)) =
      r • (Ext.addEquiv₀ (α.1 (ModuleCat.of R R))).hom 1 :=
    (Ext.addEquiv₀ (α.1 (ModuleCat.of R R))).hom.map_smul r 1
  simp only [one_mul, smul_eq_mul, mul_one] at h1 h2
  rw [← h2, h1]

private lemma extEnd0_apply_eq_smul {R : Type} [Ring R] (α : ExtEnd R 0)
    (M : ModuleCat.{0} R) (m : M) :
    (Ext.addEquiv₀ (α.1 M)).hom m =
      (Ext.addEquiv₀ (α.1 (ModuleCat.of R R))).hom 1 • m := by
  let φ : R →ₗ[R] M :=
    { toFun := fun r => r • m
      map_add' := fun a b => add_smul a b m
      map_smul' := fun a b => mul_smul a b m }
  have h := extEnd0_dinat_hom α (ModuleCat.ofHom φ)
  have := congrArg (fun f : ModuleCat.of R R ⟶ M => f.hom 1) h
  simpa [φ] using this

private lemma center_mem_extEnd0 {R : Type} [Ring R] (z : Subring.center R) :
    (fun M : ModuleCat.{0} R => Ext.mk₀ (ModuleCat.ofHom (centerSmulLinear z M))) ∈
      ExtEnd R 0 := by
  intro M N φ
  rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  congr 1
  ext m
  change z.1 • φ.hom m = φ.hom (z.1 • m)
  exact (φ.hom.map_smul z.1 m).symm

private noncomputable def extEnd0EquivCenter (R : Type) [Ring R] :
    ExtEnd R 0 ≃+ Subring.center R where
  toFun α := ⟨(Ext.addEquiv₀ (α.1 (ModuleCat.of R R))).hom 1, extEnd0_eval_mem_center α⟩
  invFun z := ⟨fun M => Ext.mk₀ (ModuleCat.ofHom (centerSmulLinear z M)), center_mem_extEnd0 z⟩
  left_inv α := by
    apply Subtype.ext
    funext M
    apply Ext.addEquiv₀.injective
    rw [addEquiv₀_mk₀]
    ext m
    exact (extEnd0_apply_eq_smul α M m).symm
  right_inv z := by
    apply Subtype.ext
    change (Ext.addEquiv₀ (Ext.mk₀ (ModuleCat.ofHom (centerSmulLinear z (ModuleCat.of R R))))).hom 1
      = z.1
    rw [addEquiv₀_mk₀]
    change z.1 • (1 : R) = z.1
    simp
  map_add' α β := by
    apply Subtype.ext
    change (Ext.addEquiv₀ (α.1 (ModuleCat.of R R) + β.1 (ModuleCat.of R R))).hom 1 =
      (Ext.addEquiv₀ (α.1 (ModuleCat.of R R))).hom 1 +
      (Ext.addEquiv₀ (β.1 (ModuleCat.of R R))).hom 1
    rw [map_add]
    rfl

private theorem part1_deg0 (R : Type) [Ring R] :
    Nonempty (ExtEnd R 0 ≃+ Subring.center R) :=
  ⟨extEnd0EquivCenter R⟩

/-! ### Part 2: Vanishing of `ExtEnd ℤ n` for `n ≥ 2` -/

private lemma baer_quotient_int {I : Type} [AddCommGroup I] [instM : Module ℤ I]
    (hI : Module.Baer ℤ I) (S : Submodule ℤ I) : Module.Baer ℤ (I ⧸ S) := by
  obtain rfl : instM = AddCommGroup.toIntModule I := Subsingleton.elim _ _
  intro J g
  let d : ℤ := Submodule.IsPrincipal.generator J
  have hd_span : J = Ideal.span {d} := (Submodule.IsPrincipal.span_singleton_generator J).symm
  by_cases hd0 : d = 0
  · refine ⟨0, fun x hx => ?_⟩
    have hx0 : x = 0 := by
      rw [hd_span, hd0, Ideal.span_singleton_zero] at hx
      exact hx
    subst hx0
    show (0 : I ⧸ S) = g ⟨0, hx⟩
    exact (map_zero g).symm
  · have hd_mem : d ∈ J := by
      rw [hd_span]
      exact Ideal.subset_span (Set.mem_singleton d)
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective S (g ⟨d, hd_mem⟩)
    let gI : J →ₗ[ℤ] I :=
      { toFun := fun x => (x.1 / d) • y
        map_add' := fun a b => by
          have ha : d ∣ a.1 := Ideal.mem_span_singleton.mp (hd_span ▸ a.2)
          have hb : d ∣ b.1 := Ideal.mem_span_singleton.mp (hd_span ▸ b.2)
          obtain ⟨ka, hka⟩ := ha
          obtain ⟨kb, hkb⟩ := hb
          have h1 : a.1 / d = ka := by rw [hka, Int.mul_ediv_cancel_left _ hd0]
          have h2 : b.1 / d = kb := by rw [hkb, Int.mul_ediv_cancel_left _ hd0]
          have h3 : (a.1 + b.1) / d = ka + kb := by
            rw [hka, hkb, ← mul_add, Int.mul_ediv_cancel_left _ hd0]
          change ((a.1 + b.1) / d) • y = (a.1 / d) • y + (b.1 / d) • y
          rw [h1, h2, h3, add_zsmul]
        map_smul' := fun r a => by
          have ha : d ∣ a.1 := Ideal.mem_span_singleton.mp (hd_span ▸ a.2)
          obtain ⟨ka, hka⟩ := ha
          have h1 : a.1 / d = ka := by rw [hka, Int.mul_ediv_cancel_left _ hd0]
          have h2 : (r * a.1) / d = r * ka := by
            rw [hka, ← mul_assoc, mul_comm r d, mul_assoc, Int.mul_ediv_cancel_left _ hd0]
          change ((r * a.1) / d) • y = r • ((a.1 / d) • y)
          rw [h1, h2, mul_zsmul] }
    obtain ⟨h, hh⟩ := hI J gI
    refine ⟨S.mkQ.comp h, fun x hx => ?_⟩
    have hdx : d ∣ x := Ideal.mem_span_singleton.mp (hd_span ▸ hx)
    obtain ⟨k, rfl⟩ := hdx
    have hk : (⟨d * k, hx⟩ : J) = k • (⟨d, hd_mem⟩ : J) := by
      apply Subtype.ext
      change d * k = k * d
      ring
    rw [hk, map_zsmul]
    change S.mkQ (h (d * k)) = k • g ⟨d, hd_mem⟩
    rw [hh (d * k) hx]
    change S.mkQ (((d * k) / d) • y) = k • g ⟨d, hd_mem⟩
    rw [Int.mul_ediv_cancel_left _ hd0, map_zsmul, hy]

private lemma ext_int_eq_zero_of_ge_two (M N : ModuleCat.{0} ℤ) {n : ℕ} (hn : 2 ≤ n)
    (x : Ext M N n) : x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨P⟩ := EnoughInjectives.presentation N
  let I : ModuleCat.{0} ℤ := P.J
  have : Injective I := P.injective
  let i : N ⟶ I := P.f
  have : Mono i := P.mono
  let Ssub : Submodule ℤ I := LinearMap.range i.hom
  let Q : ModuleCat.{0} ℤ := ModuleCat.of ℤ (I ⧸ Ssub)
  let mkQInt : I →ₗ[ℤ] (I ⧸ Ssub) :=
    { toFun := Ssub.mkQ
      map_add' := fun x y => Ssub.mkQ.toAddMonoidHom.map_add x y
      map_smul' := fun r v => by
        have hv : @HSMul.hSMul ℤ I I (@instHSMul ℤ I I.isModule.toSMul) r v =
            @HSMul.hSMul ℤ I I (@instHSMul ℤ I (AddCommGroup.toIntModule I).toSMul) r v :=
          congrFun (congrFun (congrArg
            (fun (m : Module ℤ I) => @HSMul.hSMul ℤ I I (@instHSMul ℤ I m.toSMul))
            (Subsingleton.elim I.isModule (AddCommGroup.toIntModule I))) r) v
        change Ssub.mkQ (@HSMul.hSMul ℤ I I (@instHSMul ℤ I I.isModule.toSMul) r v) =
          r • Ssub.mkQ v
        rw [hv]
        exact Ssub.mkQ.toAddMonoidHom.map_zsmul r v }
  let p : I ⟶ Q := ModuleCat.ofHom mkQInt
  have hcomp : i ≫ p = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change Ssub.mkQ (i.hom v) = 0
    exact (Submodule.Quotient.mk_eq_zero Ssub).mpr ⟨v, rfl⟩
  let sc : ShortComplex (ModuleCat.{0} ℤ) := ShortComplex.mk i p hcomp
  have hsc : sc.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro y
      change Ssub.mkQ y = 0 ↔ y ∈ Set.range i.hom
      exact Submodule.Quotient.mk_eq_zero Ssub
    · exact (ModuleCat.mono_iff_injective i).mp P.mono
    · exact Submodule.mkQ_surjective Ssub
  have hBaerI : Module.Baer ℤ I :=
    Module.Baer.of_injective (Module.injective_module_of_injective_object ℤ I)
  have : Module.Injective ℤ (I ⧸ Ssub) := (baer_quotient_int hBaerI Ssub).injective
  have : Injective Q := Module.injective_object_of_injective_module ℤ (I ⧸ Ssub)
  have hxI : x.comp (Ext.mk₀ i) (add_zero (m + 2)) = 0 :=
    Ext.eq_zero_of_injective _
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ M hsc x hxI (by omega : (m + 1) + 1 = m + 2)
  have hy0 : y = 0 := Ext.eq_zero_of_injective _
  rw [← hy, hy0, Ext.zero_comp]

private theorem part2_int_higher (n : ℕ) (hn : 2 ≤ n) : Subsingleton (ExtEnd ℤ n) := by
  refine ⟨fun α β => ?_⟩
  apply Subtype.ext
  funext M
  rw [ext_int_eq_zero_of_ge_two M M hn (α.1 M), ext_int_eq_zero_of_ge_two M M hn (β.1 M)]

/-! ### Part 5: Exact computation of `ExtEnd (DualNumber k) n` for `n ≥ 1` -/

section DualNumbers

variable (k : Type) [Field k]

private abbrev DMod (k : Type) [Field k] : Type := k

private instance instDualNumberModuleK : Module (DualNumber k) (DMod k) :=
  Module.compHom k (TrivSqZeroExt.fstHom k k k).toRingHom

private lemma dmod_smul (r : DualNumber k) (x : DMod k) :
    r • x = TrivSqZeroExt.fst r * x := rfl

private lemma dmod_eps_smul (x : DMod k) :
    (DualNumber.eps : DualNumber k) • x = 0 := by
  change TrivSqZeroExt.fst (DualNumber.eps : DualNumber k) * x = 0
  rw [DualNumber.fst_eps, zero_mul]

private def kModObj : ModuleCat.{0} (DualNumber k) :=
  ModuleCat.of (DualNumber k) (DMod k)

private noncomputable def dualInjMap (J : Type) :
    (J →₀ DMod k) →ₗ[DualNumber k] (J →₀ DualNumber k) where
  toFun f := Finsupp.mapRange (fun c : k => TrivSqZeroExt.inr c) (TrivSqZeroExt.inr_zero k) f
  map_add' f g := by
    refine Finsupp.ext fun j => ?_
    simp only [Finsupp.mapRange_apply, Finsupp.add_apply, TrivSqZeroExt.inr_add]
  map_smul' r f := by
    refine Finsupp.ext fun j => ?_
    simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, RingHom.id_apply]
    change TrivSqZeroExt.inr (TrivSqZeroExt.fst r * f j) = r * TrivSqZeroExt.inr (f j)
    rw [DualNumber.inr_eq_smul_eps, DualNumber.inr_eq_smul_eps]
    apply TrivSqZeroExt.ext
    · simp [DualNumber.fst_eps]
    · simp [DualNumber.fst_eps, DualNumber.snd_eps, mul_comm]

private noncomputable def dualProjMap (J : Type) :
    (J →₀ DualNumber k) →ₗ[DualNumber k] (J →₀ DMod k) where
  toFun f := Finsupp.mapRange (fun r : DualNumber k => TrivSqZeroExt.fst r) TrivSqZeroExt.fst_zero f
  map_add' f g := by
    refine Finsupp.ext fun j => ?_
    simp only [Finsupp.mapRange_apply, Finsupp.add_apply, TrivSqZeroExt.fst_add]
  map_smul' r f := by
    refine Finsupp.ext fun j => ?_
    simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, RingHom.id_apply, dmod_smul,
      smul_eq_mul, TrivSqZeroExt.fst_mul]

private noncomputable def dualSC (J : Type) : ShortComplex (ModuleCat.{0} (DualNumber k)) :=
  ShortComplex.mk
    (ModuleCat.ofHom (dualInjMap k J))
    (ModuleCat.ofHom (dualProjMap k J))
    (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      refine Finsupp.ext fun j => ?_
      change TrivSqZeroExt.fst (TrivSqZeroExt.inr (f j)) = 0
      exact TrivSqZeroExt.fst_inr k (f j))

private lemma dualSC_shortExact (J : Type) : (dualSC k J).ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro (f : J →₀ DualNumber k)
    constructor
    · intro hf
      refine ⟨Finsupp.mapRange (fun r : DualNumber k => TrivSqZeroExt.snd r)
        TrivSqZeroExt.snd_zero f, ?_⟩
      refine Finsupp.ext fun j => ?_
      have hj : TrivSqZeroExt.fst (f j) = 0 :=
        congrArg (fun u : J →₀ DMod k => u j) hf
      apply TrivSqZeroExt.ext
      · change TrivSqZeroExt.fst (TrivSqZeroExt.inr (TrivSqZeroExt.snd (f j))) =
          TrivSqZeroExt.fst (f j)
        rw [TrivSqZeroExt.fst_inr, hj]
      · change TrivSqZeroExt.snd (TrivSqZeroExt.inr (TrivSqZeroExt.snd (f j))) =
          TrivSqZeroExt.snd (f j)
        exact TrivSqZeroExt.snd_inr k (TrivSqZeroExt.snd (f j))
    · rintro ⟨(g : J →₀ DMod k), rfl⟩
      refine Finsupp.ext fun j => ?_
      change TrivSqZeroExt.fst (TrivSqZeroExt.inr (g j)) = 0
      exact TrivSqZeroExt.fst_inr k (g j)
  · intro (f : J →₀ DMod k) (g : J →₀ DMod k) h
    refine Finsupp.ext fun j => ?_
    have hj : TrivSqZeroExt.snd (TrivSqZeroExt.inr (f j)) =
        TrivSqZeroExt.snd (TrivSqZeroExt.inr (g j)) :=
      congrArg (fun u : J →₀ DualNumber k => TrivSqZeroExt.snd (u j)) h
    simpa only [TrivSqZeroExt.snd_inr] using hj
  · intro (f : J →₀ DMod k)
    refine ⟨Finsupp.mapRange (fun c : k => TrivSqZeroExt.inl c) (TrivSqZeroExt.inl_zero k) f, ?_⟩
    refine Finsupp.ext fun j => ?_
    change TrivSqZeroExt.fst (TrivSqZeroExt.inl (f j) : DualNumber k) = f j
    exact TrivSqZeroExt.fst_inl k (f j)

private noncomputable def dualXi1 (J : Type) :
    Ext (ModuleCat.of (DualNumber k) (J →₀ DMod k))
      (ModuleCat.of (DualNumber k) (J →₀ DMod k)) 1 :=
  (dualSC_shortExact k J).extClass

private noncomputable def dualXi (J : Type) :
    (n : ℕ) → Ext (ModuleCat.of (DualNumber k) (J →₀ DMod k))
      (ModuleCat.of (DualNumber k) (J →₀ DMod k)) n
  | 0 => Ext.mk₀ (𝟙 _)
  | n + 1 => (dualXi J n).comp (dualXi1 k J) rfl

private lemma dualXi1_naturality {J₁ J₂ : Type}
    (ψ : ModuleCat.of (DualNumber k) (J₁ →₀ DMod k) ⟶
      ModuleCat.of (DualNumber k) (J₂ →₀ DMod k)) :
    (dualXi1 k J₁).comp (Ext.mk₀ ψ) (add_zero 1) =
      (Ext.mk₀ ψ).comp (dualXi1 k J₂) (zero_add 1) := by
  let ψK : (J₁ →₀ k) →ₗ[k] (J₂ →₀ k) :=
    { toFun := ψ.hom
      map_add' := ψ.hom.map_add
      map_smul' := fun c x => by
        have hsmul : ∀ {J : Type} (y : J →₀ DMod k),
            (TrivSqZeroExt.inl c : DualNumber k) • y = (c • y : J →₀ k) := fun y => by
          refine Finsupp.ext fun j => ?_
          simp only [Finsupp.smul_apply, dmod_smul, TrivSqZeroExt.fst_inl, smul_eq_mul]
        have := ψ.hom.map_smul (TrivSqZeroExt.inl c) x
        rw [hsmul x, hsmul (ψ.hom x)] at this
        exact this }
  let liftMid : (J₁ →₀ DualNumber k) →ₗ[DualNumber k] (J₂ →₀ DualNumber k) :=
    { toFun := fun f =>
        Finsupp.mapRange (fun c : k => TrivSqZeroExt.inl c) (TrivSqZeroExt.inl_zero k)
          (ψK (Finsupp.mapRange (fun r : DualNumber k => TrivSqZeroExt.fst r)
            TrivSqZeroExt.fst_zero f)) +
        Finsupp.mapRange (fun c : k => TrivSqZeroExt.inr c) (TrivSqZeroExt.inr_zero k)
          (ψK (Finsupp.mapRange (fun r : DualNumber k => TrivSqZeroExt.snd r)
            TrivSqZeroExt.snd_zero f))
      map_add' := fun f g => by
        have h1 : Finsupp.mapRange (fun r : DualNumber k => TrivSqZeroExt.fst r)
              TrivSqZeroExt.fst_zero (f + g) =
            Finsupp.mapRange (fun r : DualNumber k => TrivSqZeroExt.fst r)
              TrivSqZeroExt.fst_zero f +
            Finsupp.mapRange (fun r : DualNumber k => TrivSqZeroExt.fst r)
              TrivSqZeroExt.fst_zero g :=
          Finsupp.ext fun j => by
            simp only [Finsupp.mapRange_apply, Finsupp.add_apply, TrivSqZeroExt.fst_add]
        have h2 : Finsupp.mapRange (fun r : DualNumber k => TrivSqZeroExt.snd r)
              TrivSqZeroExt.snd_zero (f + g) =
            Finsupp.mapRange (fun r : DualNumber k => TrivSqZeroExt.snd r)
              TrivSqZeroExt.snd_zero f +
            Finsupp.mapRange (fun r : DualNumber k => TrivSqZeroExt.snd r)
              TrivSqZeroExt.snd_zero g :=
          Finsupp.ext fun j => by
            simp only [Finsupp.mapRange_apply, Finsupp.add_apply, TrivSqZeroExt.snd_add]
        rw [h1, h2, map_add, map_add]
        refine Finsupp.ext fun j => ?_
        apply TrivSqZeroExt.ext <;> simp only [Finsupp.add_apply, Finsupp.mapRange_apply,
          TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
          add_zero, zero_add]
      map_smul' := fun r f => by
        have h1 : Finsupp.mapRange (fun s : DualNumber k => TrivSqZeroExt.fst s)
              TrivSqZeroExt.fst_zero (r • f) =
            TrivSqZeroExt.fst r •
              Finsupp.mapRange (fun s : DualNumber k => TrivSqZeroExt.fst s)
                TrivSqZeroExt.fst_zero f :=
          Finsupp.ext fun j => by
            simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul,
              TrivSqZeroExt.fst_mul]
        have h2 : Finsupp.mapRange (fun s : DualNumber k => TrivSqZeroExt.snd s)
              TrivSqZeroExt.snd_zero (r • f) =
            TrivSqZeroExt.fst r •
              Finsupp.mapRange (fun s : DualNumber k => TrivSqZeroExt.snd s)
                TrivSqZeroExt.snd_zero f +
            TrivSqZeroExt.snd r •
              Finsupp.mapRange (fun s : DualNumber k => TrivSqZeroExt.fst s)
                TrivSqZeroExt.fst_zero f :=
          Finsupp.ext fun j => by
            simp only [Finsupp.mapRange_apply, Finsupp.smul_apply, Finsupp.add_apply,
              smul_eq_mul, DualNumber.snd_mul]
        rw [h1, h2, map_add, map_smul, map_smul, map_smul]
        refine Finsupp.ext fun j => ?_
        apply TrivSqZeroExt.ext
        · simp only [Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.smul_apply,
            RingHom.id_apply, smul_eq_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
            TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
        · simp only [Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.smul_apply,
            RingHom.id_apply, smul_eq_mul, TrivSqZeroExt.snd_add, DualNumber.snd_mul,
            TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, add_zero, zero_add] }
  let mor : dualSC k J₁ ⟶ dualSC k J₂ :=
    { τ₁ := ψ
      τ₂ := ModuleCat.ofHom liftMid
      τ₃ := ψ
      comm₁₂ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro (f : J₁ →₀ DMod k)
        refine Finsupp.ext fun j => ?_
        have hf1 : Finsupp.mapRange (fun r : DualNumber k => TrivSqZeroExt.fst r)
            TrivSqZeroExt.fst_zero (dualInjMap k J₁ f) = 0 :=
          Finsupp.ext fun i => by
            change TrivSqZeroExt.fst (TrivSqZeroExt.inr (f i) : DualNumber k) = 0
            exact TrivSqZeroExt.fst_inr k (f i)
        have hf2 : Finsupp.mapRange (fun r : DualNumber k => TrivSqZeroExt.snd r)
            TrivSqZeroExt.snd_zero (dualInjMap k J₁ f) = f :=
          Finsupp.ext fun i => by
            change TrivSqZeroExt.snd (TrivSqZeroExt.inr (f i) : DualNumber k) = f i
            exact TrivSqZeroExt.snd_inr k (f i)
        change dualInjMap k J₂ (ψ.hom f) j = liftMid (dualInjMap k J₁ f) j
        simp only [liftMid, LinearMap.coe_mk, AddHom.coe_mk, hf1, hf2, map_zero,
          Finsupp.mapRange_zero, zero_add]
        rfl
      comm₂₃ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        refine Finsupp.ext fun j => ?_
        change TrivSqZeroExt.fst (liftMid f j) = ψ.hom (dualProjMap k J₁ f) j
        simp only [liftMid, dualProjMap, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.add_apply,
          Finsupp.mapRange_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero]
        rfl }
  exact ShortComplex.ShortExact.extClass_naturality
    (dualSC_shortExact k J₁) (dualSC_shortExact k J₂) mor

private lemma dualXi_naturality {J₁ J₂ : Type}
    (ψ : ModuleCat.of (DualNumber k) (J₁ →₀ DMod k) ⟶
      ModuleCat.of (DualNumber k) (J₂ →₀ DMod k)) (n : ℕ) :
    (dualXi k J₁ n).comp (Ext.mk₀ ψ) (add_zero n) =
      (Ext.mk₀ ψ).comp (dualXi k J₂ n) (zero_add n) := by
  induction n with
  | zero =>
    simp [dualXi]
  | succ m ih =>
    change ((dualXi k J₁ m).comp (dualXi1 k J₁) rfl).comp (Ext.mk₀ ψ) (add_zero (m + 1)) =
      (Ext.mk₀ ψ).comp ((dualXi k J₂ m).comp (dualXi1 k J₂) rfl) (zero_add (m + 1))
    rw [Ext.comp_assoc (dualXi k J₁ m) (dualXi1 k J₁) (Ext.mk₀ ψ) rfl (add_zero 1) (add_zero _),
      dualXi1_naturality k ψ,
      ← Ext.comp_assoc (dualXi k J₁ m) (Ext.mk₀ ψ) (dualXi1 k J₂) (add_zero m) (zero_add 1) rfl,
      ih,
      Ext.comp_assoc (Ext.mk₀ ψ) (dualXi k J₂ m) (dualXi1 k J₂) (zero_add m) rfl (by omega)]

private lemma dualXi_comm (J : Type) (m : ℕ) :
    (dualXi k J m).comp (dualXi1 k J) rfl =
      (dualXi1 k J).comp (dualXi k J m) (by omega : 1 + m = m + 1) := by
  induction m with
  | zero =>
    change (Ext.mk₀ (𝟙 _)).comp (dualXi1 k J) (zero_add 1) =
      (dualXi1 k J).comp (Ext.mk₀ (𝟙 _)) (add_zero 1)
    rw [Ext.mk₀_id_comp, Ext.comp_mk₀_id]
  | succ r ihr =>
    exact (congrArg (fun z => z.comp (dualXi1 k J) rfl) ihr).trans
      (Ext.comp_assoc (dualXi1 k J) (dualXi k J r) (dualXi1 k J) (by omega) rfl (by omega))

private lemma dualXi_comp_hom_bijective (J : Type) (N : ModuleCat.{0} (DualNumber k))
    (hN : ∀ y : N, (DualNumber.eps : DualNumber k) • y = 0) (n : ℕ) :
    Function.Bijective (fun f : ModuleCat.of (DualNumber k) (J →₀ DMod k) ⟶ N =>
      (dualXi k J n).comp (Ext.mk₀ f) (add_zero n)) := by
  induction n with
  | zero =>
    refine ⟨fun f g h => (Ext.mk₀_bijective _ _).injective ?_, fun x => ?_⟩
    · simpa [dualXi] using h
    · exact ⟨Ext.addEquiv₀ x, by simp [dualXi]⟩
  | succ m ih =>
    have hProj : Projective (dualSC k J).X₂ := by
      change Projective (ModuleCat.of (DualNumber k) (J →₀ DualNumber k))
      infer_instance
    have step : Function.Bijective
        (fun x : Ext (ModuleCat.of (DualNumber k) (J →₀ DMod k)) N m =>
          (dualXi1 k J).comp x (by omega : 1 + m = m + 1)) := by
      constructor
      · intro x₁ x₂ hx
        dsimp only at hx
        have hsub : (dualXi1 k J).comp (x₁ - x₂) (by omega : 1 + m = m + 1) = 0 := by
          rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, hx, add_neg_cancel]
        obtain ⟨y, hy⟩ :=
          Ext.contravariant_sequence_exact₁ (dualSC_shortExact k J) N (x₁ - x₂)
            (by omega : 1 + m = m + 1) hsub
        cases m with
        | zero =>
          have hy0 : (Ext.mk₀ (dualSC k J).f).comp y (zero_add 0) = 0 := by
            have := Ext.mk₀_addEquiv₀_apply y
            rw [← this, Ext.mk₀_comp_mk₀]
            have hzero : (dualSC k J).f ≫ Ext.addEquiv₀ y = 0 := by
              apply ModuleCat.hom_ext
              apply LinearMap.ext
              intro (u : J →₀ DMod k)
              change (Ext.addEquiv₀ y).hom (dualInjMap k J u) = 0
              let uInl : (dualSC k J).X₂ :=
                Finsupp.mapRange (fun c : k => TrivSqZeroExt.inl c) (TrivSqZeroExt.inl_zero k) u
              have hu : (dualSC k J).f.hom u = (DualNumber.eps : DualNumber k) • uInl := by
                refine Finsupp.ext fun j => ?_
                apply TrivSqZeroExt.ext
                · change TrivSqZeroExt.fst (TrivSqZeroExt.inr (u j)) =
                    TrivSqZeroExt.fst (DualNumber.eps * TrivSqZeroExt.inl (u j))
                  rw [TrivSqZeroExt.fst_inr, TrivSqZeroExt.fst_mul, DualNumber.fst_eps, zero_mul]
                · change TrivSqZeroExt.snd (TrivSqZeroExt.inr (u j)) =
                    TrivSqZeroExt.snd (DualNumber.eps * TrivSqZeroExt.inl (u j))
                  rw [TrivSqZeroExt.snd_inr, DualNumber.snd_mul, DualNumber.fst_eps,
                    DualNumber.snd_eps, TrivSqZeroExt.fst_inl, zero_mul, one_mul, zero_add]
              change (Ext.addEquiv₀ y).hom ((dualSC k J).f.hom u) = 0
              rw [hu, (Ext.addEquiv₀ y).hom.map_smul, hN]
            rw [hzero, Ext.mk₀_zero]
          rw [hy0] at hy
          exact sub_eq_zero.mp hy.symm
        | succ m' =>
          have hy0 : y = 0 := Ext.eq_zero_of_projective _
          rw [hy0, Ext.comp_zero] at hy
          exact sub_eq_zero.mp hy.symm
      · intro z
        have hz : (Ext.mk₀ (dualSC k J).g).comp z (zero_add (m + 1)) = 0 :=
          Ext.eq_zero_of_projective _
        exact Ext.contravariant_sequence_exact₃ (dualSC_shortExact k J) N z hz
          (by omega : 1 + m = m + 1)
    have hcomp_eq : (fun f : ModuleCat.of (DualNumber k) (J →₀ DMod k) ⟶ N =>
        (dualXi k J (m + 1)).comp (Ext.mk₀ f) (add_zero (m + 1))) =
        (fun x => (dualXi1 k J).comp x (by omega : 1 + m = m + 1)) ∘
        (fun f => (dualXi k J m).comp (Ext.mk₀ f) (add_zero m)) := by
      funext f
      change ((dualXi k J m).comp (dualXi1 k J) rfl).comp (Ext.mk₀ f) (add_zero (m + 1)) =
        (dualXi1 k J).comp ((dualXi k J m).comp (Ext.mk₀ f) (add_zero m)) (by omega)
      rw [dualXi_comm k J m]
      exact Ext.comp_assoc (dualXi1 k J) (dualXi k J m) (Ext.mk₀ f)
        (by omega) (add_zero m) (by omega)
    rw [hcomp_eq]
    exact step.comp ih

private lemma baer_dualNumber_free (I : Type) :
    Module.Baer (DualNumber k) (I →₀ DualNumber k) := by
  intro L g
  by_cases h1 : ∃ r ∈ L, TrivSqZeroExt.fst r ≠ 0
  · obtain ⟨r, hrL, hrfst⟩ := h1
    let rinv : DualNumber k :=
      TrivSqZeroExt.inl (TrivSqZeroExt.fst r)⁻¹ -
        TrivSqZeroExt.inr ((TrivSqZeroExt.fst r)⁻¹ ^ 2 * TrivSqZeroExt.snd r)
    have hrinv : rinv * r = 1 := by
      apply TrivSqZeroExt.ext
      · simp [rinv, hrfst]
      · simp only [rinv, DualNumber.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr,
          TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_one, sub_zero, zero_sub]
        field_simp [hrfst]
        ring
    have hone : (1 : DualNumber k) ∈ L := by
      rw [← hrinv]
      exact L.mul_mem_left rinv hrL
    let w := g ⟨1, hone⟩
    refine ⟨LinearMap.toSpanSingleton (DualNumber k) _ w, fun x hx => ?_⟩
    have hx1 : (⟨x, hx⟩ : L) = x • (⟨1, hone⟩ : L) := by
      apply Subtype.ext; simp
    rw [hx1, LinearMap.map_smul]
    simp [w]
  · simp only [not_exists, not_and, not_not] at h1
    by_cases hε : (DualNumber.eps : DualNumber k) ∈ L
    · have heps0 : (DualNumber.eps : DualNumber k) • g ⟨DualNumber.eps, hε⟩ = 0 := by
        rw [← LinearMap.map_smul]
        have h0 : (DualNumber.eps : DualNumber k) • (⟨DualNumber.eps, hε⟩ : L) = 0 := by
          apply Subtype.ext
          exact DualNumber.eps_mul_eps
        rw [h0, map_zero]
      let w : I →₀ DualNumber k :=
        Finsupp.mapRange (fun s : DualNumber k => TrivSqZeroExt.inl (TrivSqZeroExt.snd s))
          (by simp) (g ⟨DualNumber.eps, hε⟩)
      have hw : (DualNumber.eps : DualNumber k) • w = g ⟨DualNumber.eps, hε⟩ := by
        refine Finsupp.ext fun i => ?_
        have hi0 : TrivSqZeroExt.fst (g ⟨DualNumber.eps, hε⟩ i) = 0 := by
          have := congrArg (fun u : I →₀ DualNumber k => TrivSqZeroExt.snd (u i)) heps0
          simpa [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps] using this
        apply TrivSqZeroExt.ext
        · simp only [w, Finsupp.smul_apply, smul_eq_mul, TrivSqZeroExt.fst_mul,
            DualNumber.fst_eps, zero_mul, hi0]
        · change TrivSqZeroExt.snd
              (DualNumber.eps * TrivSqZeroExt.inl (TrivSqZeroExt.snd (g ⟨DualNumber.eps, hε⟩ i))) =
            TrivSqZeroExt.snd (g ⟨DualNumber.eps, hε⟩ i)
          rw [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps,
            TrivSqZeroExt.fst_inl, zero_mul, one_mul, zero_add]
      refine ⟨LinearMap.toSpanSingleton (DualNumber k) _ w, fun x hx => ?_⟩
      have hxeq : x = TrivSqZeroExt.inl (TrivSqZeroExt.snd x) * DualNumber.eps := by
        apply TrivSqZeroExt.ext
        · simp [h1 x hx, DualNumber.fst_eps]
        · simp [DualNumber.fst_eps, DualNumber.snd_eps]
      have hx' : (⟨x, hx⟩ : L) =
          (TrivSqZeroExt.inl (TrivSqZeroExt.snd x) : DualNumber k) •
            (⟨DualNumber.eps, hε⟩ : L) := by
        apply Subtype.ext; exact hxeq
      rw [hx', LinearMap.map_smul]
      change x • w =
        (TrivSqZeroExt.inl (TrivSqZeroExt.snd x) : DualNumber k) • g ⟨DualNumber.eps, hε⟩
      have hmul : x • w =
          (TrivSqZeroExt.inl (TrivSqZeroExt.snd x) : DualNumber k) •
            ((DualNumber.eps : DualNumber k) • w) := by
        refine Finsupp.ext fun i => ?_
        simp only [Finsupp.smul_apply, smul_eq_mul]
        conv_lhs => rw [hxeq, mul_assoc]
      rw [hmul, hw]
    · refine ⟨0, fun x hx => ?_⟩
      have hx0 : x = 0 := by
        by_contra hne
        have hsnd : TrivSqZeroExt.snd x ≠ 0 := by
          intro hs
          apply hne
          apply TrivSqZeroExt.ext
          · exact h1 x hx
          · exact hs
        have heps_eq : (DualNumber.eps : DualNumber k) =
            TrivSqZeroExt.inl (TrivSqZeroExt.snd x)⁻¹ * x := by
          apply TrivSqZeroExt.ext
          · simp [h1 x hx, DualNumber.fst_eps]
          · simp [DualNumber.snd_eps, h1 x hx, hsnd]
        exact hε (heps_eq ▸ L.mul_mem_left _ hx)
      subst hx0
      show (0 : I →₀ DualNumber k) = g ⟨0, hx⟩
      exact (map_zero g).symm

private lemma dualNumber_module_decomp (M : ModuleCat.{0} (DualNumber k)) :
    ∃ (I J : Type), Nonempty (M ≅
      ModuleCat.of (DualNumber k) (I →₀ DualNumber k) ⊞
      ModuleCat.of (DualNumber k) (J →₀ DMod k)) := by
  let _ : Module k M := Module.compHom M (TrivSqZeroExt.inlHom k k)
  let T : M →ₗ[k] M :=
    { toFun := fun m => (DualNumber.eps : DualNumber k) • m
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun c m => by
        change (DualNumber.eps : DualNumber k) • ((TrivSqZeroExt.inl c : DualNumber k) • m) =
          (TrivSqZeroExt.inl c : DualNumber k) • ((DualNumber.eps : DualNumber k) • m)
        rw [← mul_smul, ← mul_smul, (DualNumber.commute_eps_left _).eq] }
  have hTT : ∀ m : M, T (T m) = 0 := fun m => by
    change (DualNumber.eps : DualNumber k) • ((DualNumber.eps : DualNumber k) • m) = 0
    rw [← mul_smul, DualNumber.eps_mul_eps, zero_smul]
  have hle : LinearMap.range T ≤ LinearMap.ker T := by
    rintro _ ⟨m, rfl⟩
    exact hTT m
  let B1 := Module.Basis.ofVectorSpace k (LinearMap.range T)
  let Rsub : Submodule k (LinearMap.ker T) := LinearMap.range T |>.comap (LinearMap.ker T).subtype
  obtain ⟨Csub, hC⟩ := Submodule.exists_isCompl Rsub
  let B2 := Module.Basis.ofVectorSpace k Csub
  let I : Type := Module.Basis.ofVectorSpaceIndex k (LinearMap.range T)
  let J : Type := Module.Basis.ofVectorSpaceIndex k Csub
  have hw : ∀ i : I, ∃ w : M, T w = (B1 i).1 := fun i => (B1 i).2
  let w : I → M := fun i => (hw i).choose
  have hw_spec : ∀ i : I, T (w i) = (B1 i).1 := fun i => (hw i).choose_spec
  let f1 : (I →₀ DualNumber k) →ₗ[DualNumber k] M :=
    Finsupp.linearCombination (DualNumber k) w
  let f2 : (J →₀ DMod k) →ₗ[DualNumber k] M :=
    { toFun := fun g => Finsupp.linearCombination k (fun j : J => ((B2 j).1 : M)) g
      map_add' := fun a b => map_add _ a b
      map_smul' := fun r g => by
        have hker : ∀ j : J, T ((B2 j).1 : M) = 0 := fun j => (B2 j).1.2
        have hr : r = TrivSqZeroExt.inl (TrivSqZeroExt.fst r) +
            TrivSqZeroExt.inl (TrivSqZeroExt.snd r) * DualNumber.eps := by
          apply TrivSqZeroExt.ext
          · simp [DualNumber.fst_eps]
          · simp [DualNumber.fst_eps, DualNumber.snd_eps]
        change Finsupp.linearCombination k (fun j : J => ((B2 j).1 : M)) (TrivSqZeroExt.fst r • g) =
          r • Finsupp.linearCombination k (fun j : J => ((B2 j).1 : M)) g
        rw [LinearMap.map_smul]
        conv_rhs => rw [hr, add_smul, mul_smul]
        have h0 : (DualNumber.eps : DualNumber k) •
            Finsupp.linearCombination k (fun j : J => ((B2 j).1 : M)) g = 0 := by
          change T (Finsupp.linearCombination k (fun j : J => ((B2 j).1 : M)) g) = 0
          rw [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum]
          refine Finset.sum_eq_zero (fun j _ => ?_)
          rw [LinearMap.map_smul, hker j, smul_zero]
        rw [h0, smul_zero, add_zero]
        rfl }
  let eLin : ((I →₀ DualNumber k) × (J →₀ DMod k)) →ₗ[DualNumber k] M :=
    f1.coprod f2
  have hcoeB1 : ∀ c : I →₀ k,
      (Finsupp.linearCombination k (fun i : I => (B1 i : LinearMap.range T)) c : M) =
      c.sum (fun i a => a • (B1 i).1) := fun c => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
    exact map_sum (Submodule.subtype (LinearMap.range T)) _ _
  have hcoeB2 : ∀ c : J →₀ k,
      (((Finsupp.linearCombination k (fun j : J => (B2 j : Csub)) c : Csub) :
        LinearMap.ker T) : M) =
      c.sum (fun j a => a • ((B2 j).1 : M)) := fun c => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
    have h1 := map_sum (Submodule.subtype Csub) (fun j => c j • B2 j) c.support
    have h2 := map_sum (Submodule.subtype (LinearMap.ker T))
      (fun j => ((c j • B2 j : Csub) : LinearMap.ker T)) c.support
    exact (congrArg Subtype.val h1).trans h2
  have hinj : Function.Injective eLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨p, q⟩ hpq
    change f1 p + f2 q = 0 at hpq
    have hT0 : T (f1 p + f2 q) = 0 := by rw [hpq, map_zero]
    rw [map_add] at hT0
    have hTf2 : T (f2 q) = 0 := by
      change T (Finsupp.linearCombination k (fun j : J => ((B2 j).1 : M)) q) = 0
      rw [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum]
      exact Finset.sum_eq_zero (fun j _ => by rw [LinearMap.map_smul, (B2 j).1.2, smul_zero])
    rw [hTf2, add_zero] at hT0
    let p1 : I →₀ k := Finsupp.mapRange (fun r : DualNumber k => TrivSqZeroExt.fst r)
      TrivSqZeroExt.fst_zero p
    let p2 : I →₀ k := Finsupp.mapRange (fun r : DualNumber k => TrivSqZeroExt.snd r)
      TrivSqZeroExt.snd_zero p
    let v1 : LinearMap.range T := Finsupp.linearCombination k (fun i : I => B1 i) p1
    let v2 : LinearMap.range T := Finsupp.linearCombination k (fun i : I => B1 i) p2
    have hTf1 : T (f1 p) = (v1 : M) := by
      change T (Finsupp.linearCombination (DualNumber k) w p) = _
      rw [Finsupp.linearCombination_apply, map_finsuppSum, hcoeB1 p1]
      dsimp only [p1]
      rw [Finsupp.sum_mapRange_index (h := fun i a => a • (B1 i).1)
        (fun i => zero_smul k (B1 i).1)]
      refine Finsupp.sum_congr (fun i _ => ?_)
      have hr : p i = TrivSqZeroExt.inl (TrivSqZeroExt.fst (p i)) +
          TrivSqZeroExt.inl (TrivSqZeroExt.snd (p i)) * DualNumber.eps := by
        apply TrivSqZeroExt.ext <;> simp [DualNumber.fst_eps, DualNumber.snd_eps]
      conv_lhs => rw [hr, add_smul, mul_smul, map_add]
      have h2 : T ((TrivSqZeroExt.inl (TrivSqZeroExt.snd (p i)) : DualNumber k) • T (w i)) = 0 := by
        change T (TrivSqZeroExt.snd (p i) • T (w i)) = 0
        rw [T.map_smul, hTT, smul_zero]
      change T ((TrivSqZeroExt.inl (TrivSqZeroExt.fst (p i)) : DualNumber k) • w i) +
        T ((TrivSqZeroExt.inl (TrivSqZeroExt.snd (p i)) : DualNumber k) • T (w i)) = _
      rw [h2, add_zero]
      change T (TrivSqZeroExt.fst (p i) • w i) = TrivSqZeroExt.fst (p i) • (B1 i).1
      rw [T.map_smul, hw_spec i]
    have hp1_zero : p1 = 0 := by
      have hlin : v1 = 0 := Subtype.ext (by rw [← hTf1]; exact hT0)
      have := congrArg B1.repr hlin
      simpa [v1] using this
    have hf1_eq : f1 p = (v2 : M) := by
      change Finsupp.linearCombination (DualNumber k) w p = _
      rw [Finsupp.linearCombination_apply, hcoeB1 p2]
      dsimp only [p2]
      rw [Finsupp.sum_mapRange_index (h := fun i a => a • (B1 i).1)
        (fun i => zero_smul k (B1 i).1)]
      refine Finsupp.sum_congr (fun i _ => ?_)
      have hfst : TrivSqZeroExt.fst (p i) = 0 := by
        have := congrArg (fun u : I →₀ k => u i) hp1_zero
        simpa [p1] using this
      have hr : p i = TrivSqZeroExt.inl (TrivSqZeroExt.snd (p i)) * DualNumber.eps := by
        apply TrivSqZeroExt.ext
        · simp [hfst, DualNumber.fst_eps]
        · simp [DualNumber.fst_eps, DualNumber.snd_eps]
      conv_lhs => rw [hr, mul_smul]
      change TrivSqZeroExt.snd (p i) • T (w i) = TrivSqZeroExt.snd (p i) • (B1 i).1
      rw [hw_spec i]
    have hf1_ker : T (f1 p) = 0 := by rw [hf1_eq]; exact hle v2.2
    let uR : LinearMap.ker T := ⟨f1 p, hf1_ker⟩
    let uC : LinearMap.ker T := ⟨f2 q, hTf2⟩
    have hmemR : uR ∈ Rsub := by
      change f1 p ∈ LinearMap.range T
      rw [hf1_eq]
      exact v2.2
    have hmemC : uC ∈ Csub := by
      have huC : uC = (Finsupp.linearCombination k (fun j : J => B2 j) q : Csub).1 := by
        apply Subtype.ext
        change f2 q = _
        rw [hcoeB2 q]
        rfl
      rw [huC]
      exact (Finsupp.linearCombination k (fun j : J => B2 j) q).2
    have hsum0 : uR + uC = 0 := Subtype.ext hpq
    have hneg : uR = -uC := eq_neg_of_add_eq_zero_left hsum0
    have hR0 : uR = 0 := by
      have hmem : uR ∈ Rsub ⊓ Csub := ⟨hmemR, hneg ▸ Csub.neg_mem hmemC⟩
      rwa [hC.inf_eq_bot, Submodule.mem_bot] at hmem
    have hC0 : uC = 0 := by
      rw [hR0, zero_add] at hsum0; exact hsum0
    have hp2_zero : p2 = 0 := by
      have hlin : v2 = 0 := Subtype.ext (by rw [← hf1_eq]; exact congrArg Subtype.val hR0)
      have := congrArg B1.repr hlin
      simpa [v2] using this
    have hp_zero : p = 0 := by
      refine Finsupp.ext fun i => ?_
      apply TrivSqZeroExt.ext
      · have := congrArg (fun u : I →₀ k => u i) hp1_zero; simpa [p1] using this
      · have := congrArg (fun u : I →₀ k => u i) hp2_zero; simpa [p2] using this
    have hq_zero : q = 0 := by
      have hlin : Finsupp.linearCombination k (fun j : J => B2 j) q = 0 := by
        apply Subtype.ext; apply Subtype.ext
        rw [hcoeB2 q]
        exact congrArg Subtype.val hC0
      have := congrArg B2.repr hlin
      simpa using this
    exact Prod.ext hp_zero hq_zero
  have hsurj : Function.Surjective eLin := by
    intro m
    let c1 : I →₀ k := B1.repr ⟨T m, ⟨m, rfl⟩⟩
    let p1 : I →₀ DualNumber k :=
      Finsupp.mapRange (fun a : k => TrivSqZeroExt.inl a) (TrivSqZeroExt.inl_zero k) c1
    let m' : M := m - f1 p1
    have hm'_ker : T m' = 0 := by
      change T (m - f1 p1) = 0
      rw [map_sub, sub_eq_zero]
      have hTp1 : T (f1 p1) = (Finsupp.linearCombination k (fun i : I => B1 i) c1 : M) := by
        change T (Finsupp.linearCombination (DualNumber k) w p1) = _
        rw [Finsupp.linearCombination_apply, map_finsuppSum, hcoeB1 c1]
        dsimp only [p1]
        rw [Finsupp.sum_mapRange_index (fun _ => by rw [zero_smul, map_zero])]
        refine Finsupp.sum_congr (fun i _ => ?_)
        change T (c1 i • w i) = c1 i • (B1 i).1
        rw [T.map_smul, hw_spec i]
      rw [hTp1]
      exact (congrArg Subtype.val (B1.linearCombination_repr ⟨T m, ⟨m, rfl⟩⟩)).symm
    have htop : (⟨m', hm'_ker⟩ : LinearMap.ker T) ∈ Rsub ⊔ Csub := by
      rw [hC.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at htop
    obtain ⟨u, huR, v, hvC, huv⟩ := htop
    let c2 : I →₀ k := B1.repr ⟨u.1, huR⟩
    let p2 : I →₀ DualNumber k :=
      Finsupp.mapRange (fun a : k => TrivSqZeroExt.inr a) (TrivSqZeroExt.inr_zero k) c2
    let q : J →₀ DMod k := B2.repr ⟨v, hvC⟩
    refine ⟨(p1 + p2, q), ?_⟩
    change f1 (p1 + p2) + f2 q = m
    rw [map_add]
    have hf1p2 : f1 p2 = u.1 := by
      change Finsupp.linearCombination (DualNumber k) w p2 = u.1
      rw [Finsupp.linearCombination_apply]
      have hsum : p2.sum (fun i r => r • w i) =
          c2.sum (fun i a => (TrivSqZeroExt.inr a : DualNumber k) • w i) := by
        simp only [p2]
        exact Finsupp.sum_mapRange_index (fun _ => zero_smul (DualNumber k) _)
      rw [hsum]
      have : c2.sum (fun i a => (TrivSqZeroExt.inr a : DualNumber k) • w i) =
          (Finsupp.linearCombination k (fun i : I => B1 i) c2 : M) := by
        rw [hcoeB1 c2]
        refine Finsupp.sum_congr (fun i _ => ?_)
        rw [DualNumber.inr_eq_smul_eps, Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl, mul_smul]
        change (TrivSqZeroExt.inl (c2 i) : DualNumber k) • T (w i) = c2 i • (B1 i).1
        rw [hw_spec i]
        rfl
      rw [this]
      exact congrArg Subtype.val (B1.linearCombination_repr ⟨u.1, huR⟩)
    have hf2q : f2 q = v.1 := by
      have : (((Finsupp.linearCombination k (fun j : J => B2 j) q : Csub) : LinearMap.ker T) : M) =
          f2 q := hcoeB2 q
      rw [← this]
      exact congrArg (fun z : Csub => z.1.1) (B2.linearCombination_repr ⟨v, hvC⟩)
    have huv' : u.1 + v.1 = m - f1 p1 := congrArg Subtype.val huv
    rw [hf1p2, hf2q, add_assoc, huv', add_sub_cancel]
  let eEquiv : ((I →₀ DualNumber k) × (J →₀ DMod k)) ≃ₗ[DualNumber k] M :=
    LinearEquiv.ofBijective eLin ⟨hinj, hsurj⟩
  let isoProd : ModuleCat.of (DualNumber k) ((I →₀ DualNumber k) × (J →₀ DMod k)) ≅
      ModuleCat.of (DualNumber k) (I →₀ DualNumber k) ⊞
      ModuleCat.of (DualNumber k) (J →₀ DMod k) :=
    (ModuleCat.biprodIsoProd (ModuleCat.of (DualNumber k) (I →₀ DualNumber k))
      (ModuleCat.of (DualNumber k) (J →₀ DMod k))).symm
  exact ⟨I, J, ⟨eEquiv.symm.toModuleIso ≪≫ isoProd⟩⟩

private noncomputable abbrev dualKObj : ModuleCat.{0} (DualNumber k) :=
  ModuleCat.of (DualNumber k) (PUnit →₀ DMod k)

private lemma dual_eval_injective (n : ℕ) (hn : 1 ≤ n) (α : ExtEnd (DualNumber k) n)
    (h0 : α.1 (dualKObj k) = 0) : α = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  apply Subtype.ext
  funext M
  obtain ⟨I, J, ⟨e⟩⟩ := dualNumber_module_decomp k M
  have : Projective (ModuleCat.of (DualNumber k) (I →₀ DualNumber k)) := inferInstance
  have : Module.Injective (DualNumber k) (I →₀ DualNumber k) :=
    (baer_dualNumber_free k I).injective
  have : Injective (ModuleCat.of (DualNumber k) (I →₀ DualNumber k)) :=
    Module.injective_object_of_injective_module (DualNumber k) (I →₀ DualNumber k)
  let P := ModuleCat.of (DualNumber k) (I →₀ DualNumber k)
  let K := ModuleCat.of (DualNumber k) (J →₀ DMod k)
  have hK : α.1 K = 0 := by
    have hK_eps : ∀ y : K, (DualNumber.eps : DualNumber k) • y = 0 := fun y =>
      Finsupp.ext fun j => dmod_eps_smul k (y j)
    obtain ⟨h, hh⟩ := (dualXi_comp_hom_bijective k J K hK_eps (m + 1)).surjective (α.1 K)
    dsimp only at hh
    suffices h = 0 by rw [← hh, this, Ext.mk₀_zero, Ext.comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    have hsingle : ∀ (j' : J) (c : DMod k), h.hom (Finsupp.single j' c) = 0 := by
      intro j' c
      let ιj' : dualKObj k ⟶ K :=
        ModuleCat.ofHom
          { toFun := fun f => Finsupp.single j' (f PUnit.unit)
            map_add' := fun a b => by simp [Finsupp.single_add]
            map_smul' := fun r a => by simp [Finsupp.smul_single] }
      have hdin' := α.2 ιj'
      rw [h0, Ext.zero_comp, ← hh,
        ← Ext.comp_assoc (Ext.mk₀ ιj') (dualXi k J (m + 1)) (Ext.mk₀ h) (zero_add (m + 1))
          (add_zero (m + 1)) (zero_add (m + 1)),
        ← dualXi_naturality k ιj' (m + 1),
        Ext.comp_assoc (dualXi k PUnit (m + 1)) (Ext.mk₀ ιj') (Ext.mk₀ h) (add_zero (m + 1))
          (zero_add 0) (add_zero (m + 1)),
        Ext.mk₀_comp_mk₀] at hdin'
      have hc0 : ιj' ≫ h = 0 :=
        (dualXi_comp_hom_bijective k PUnit K hK_eps (m + 1)).injective
          (hdin'.trans (by rw [Ext.mk₀_zero, Ext.comp_zero]))
      have := congrArg (fun φ : dualKObj k ⟶ K => φ.hom (Finsupp.single PUnit.unit c)) hc0
      change h.hom (Finsupp.single j' (Finsupp.single PUnit.unit c PUnit.unit)) = 0 at this
      rwa [Finsupp.single_eq_same] at this
    rw [← Finsupp.sum_single g, Finsupp.sum, map_sum]
    exact Finset.sum_eq_zero (fun j' _ => hsingle j' (g j'))
  have hBip : α.1 (P ⊞ K) = 0 := by
    apply Ext.biprodAddEquiv.injective
    rw [map_zero]
    apply Prod.ext
    · rw [Ext.biprodAddEquiv_apply_fst]
      exact Ext.eq_zero_of_projective _
    · rw [Ext.biprodAddEquiv_apply_snd, α.2 biprod.inr, hK, Ext.zero_comp]
      rfl
  have hM : (Ext.mk₀ e.hom).comp (α.1 (P ⊞ K)) (zero_add (m + 1)) =
      (α.1 M).comp (Ext.mk₀ e.hom) (add_zero (m + 1)) := α.2 e.hom
  rw [hBip, Ext.comp_zero] at hM
  have := congrArg (fun z : Ext M (P ⊞ K) (m + 1) => z.comp (Ext.mk₀ e.inv) (add_zero (m + 1))) hM
  rw [Ext.zero_comp, Ext.comp_assoc (α.1 M) (Ext.mk₀ e.hom) (Ext.mk₀ e.inv)
    (add_zero (m + 1)) (zero_add 0) (add_zero (m + 1)), Ext.mk₀_comp_mk₀, e.hom_inv_id,
    Ext.comp_mk₀_id] at this
  exact this.symm

private noncomputable def dualElemVal (n : ℕ) (c : k) (M : ModuleCat.{0} (DualNumber k)) :
    Ext M M n :=
  let h := dualNumber_module_decomp k M
  let J := h.choose_spec.choose
  let e := h.choose_spec.choose_spec.some
  let cEnd : ModuleCat.of (DualNumber k) (J →₀ DMod k) ⟶
      ModuleCat.of (DualNumber k) (J →₀ DMod k) :=
    ModuleCat.ofHom ((TrivSqZeroExt.inl c : DualNumber k) •
      (LinearMap.id : (J →₀ DMod k) →ₗ[DualNumber k] (J →₀ DMod k)))
  ((Ext.mk₀ (e.hom ≫ biprod.snd)).comp
    ((dualXi k J n).comp (Ext.mk₀ cEnd) (add_zero n)) (zero_add n)).comp
    (Ext.mk₀ (biprod.inr ≫ e.inv)) (add_zero n)

private lemma dualElemVal_mem_extEnd (n : ℕ) (hn : 1 ≤ n) (c : k) :
    dualElemVal k n c ∈ ExtEnd (DualNumber k) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro M N φ
  let hM := dualNumber_module_decomp k M
  let IM := hM.choose
  let JM := hM.choose_spec.choose
  let eM := hM.choose_spec.choose_spec.some
  let hN := dualNumber_module_decomp k N
  let IN := hN.choose
  let JN := hN.choose_spec.choose
  let eN := hN.choose_spec.choose_spec.some
  let PM := ModuleCat.of (DualNumber k) (IM →₀ DualNumber k)
  let KM := ModuleCat.of (DualNumber k) (JM →₀ DMod k)
  let PN := ModuleCat.of (DualNumber k) (IN →₀ DualNumber k)
  let KN := ModuleCat.of (DualNumber k) (JN →₀ DMod k)
  have : Projective PM := inferInstance
  have : Module.Injective (DualNumber k) (IN →₀ DualNumber k) :=
    (baer_dualNumber_free k IN).injective
  have : Injective PN :=
    Module.injective_object_of_injective_module (DualNumber k) (IN →₀ DualNumber k)
  let ψ : PM ⊞ KM ⟶ PN ⊞ KN := eM.inv ≫ φ ≫ eN.hom
  let ψKK : KM ⟶ KN := biprod.inr ≫ ψ ≫ biprod.snd
  let cM : KM ⟶ KM := ModuleCat.ofHom ((TrivSqZeroExt.inl c : DualNumber k) •
    (LinearMap.id : (JM →₀ DMod k) →ₗ[DualNumber k] (JM →₀ DMod k)))
  let cN : KN ⟶ KN := ModuleCat.ofHom ((TrivSqZeroExt.inl c : DualNumber k) •
    (LinearMap.id : (JN →₀ DMod k) →ₗ[DualNumber k] (JN →₀ DMod k)))
  have hcomm_c : cM ≫ ψKK = ψKK ≫ cN := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ψKK.hom ((TrivSqZeroExt.inl c : DualNumber k) • x) =
      (TrivSqZeroExt.inl c : DualNumber k) • ψKK.hom x
    exact ψKK.hom.map_smul (TrivSqZeroExt.inl c : DualNumber k) x
  have hEqBip : (Ext.mk₀ ψ).comp
      (((Ext.mk₀ biprod.snd).comp ((dualXi k JN (m + 1)).comp (Ext.mk₀ cN) (add_zero (m + 1)))
        (zero_add (m + 1))).comp (Ext.mk₀ biprod.inr) (add_zero (m + 1))) (zero_add (m + 1)) =
      (((Ext.mk₀ biprod.snd).comp ((dualXi k JM (m + 1)).comp (Ext.mk₀ cM) (add_zero (m + 1)))
        (zero_add (m + 1))).comp (Ext.mk₀ biprod.inr) (add_zero (m + 1))).comp
        (Ext.mk₀ ψ) (add_zero (m + 1)) := by
    apply Ext.biprodAddEquiv.injective
    apply Prod.ext
    · rw [Ext.biprodAddEquiv_apply_fst, Ext.biprodAddEquiv_apply_fst]
      exact (Ext.eq_zero_of_projective _).trans (Ext.eq_zero_of_projective _).symm
    · rw [Ext.biprodAddEquiv_apply_snd, Ext.biprodAddEquiv_apply_snd]
      apply Ext.addEquivBiprod.injective
      apply Prod.ext
      · rw [Ext.addEquivBiprod_apply_fst, Ext.addEquivBiprod_apply_fst]
        exact (Ext.eq_zero_of_injective _).trans (Ext.eq_zero_of_injective _).symm
      · rw [Ext.addEquivBiprod_apply_snd, Ext.addEquivBiprod_apply_snd]
        simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
          Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀, biprod.inr_snd, Category.comp_id,
          Category.assoc]
        rw [biprod.inr_snd, Ext.mk₀_id_comp]
        have hL : (Ext.mk₀ ψKK).comp ((dualXi k JN (m + 1)).comp (Ext.mk₀ cN) (add_zero (m + 1)))
              (zero_add (m + 1)) =
            (dualXi k JM (m + 1)).comp (Ext.mk₀ (ψKK ≫ cN)) (add_zero (m + 1)) := by
          rw [← Ext.comp_assoc (Ext.mk₀ ψKK) (dualXi k JN (m + 1)) (Ext.mk₀ cN)
            (zero_add (m + 1)) (add_zero (m + 1)) (zero_add (m + 1)),
            ← dualXi_naturality k ψKK (m + 1),
            Ext.comp_assoc (dualXi k JM (m + 1)) (Ext.mk₀ ψKK) (Ext.mk₀ cN)
              (add_zero (m + 1)) (zero_add 0) (add_zero (m + 1)), Ext.mk₀_comp_mk₀]
        change (Ext.mk₀ ψKK).comp ((dualXi k JN (m + 1)).comp (Ext.mk₀ cN) (add_zero (m + 1)))
              (zero_add (m + 1)) =
            (dualXi k JM (m + 1)).comp (Ext.mk₀ (cM ≫ ψKK)) (add_zero (m + 1))
        rw [hL, hcomm_c]
  have hConj := congrArg (fun z : Ext (PM ⊞ KM) (PN ⊞ KN) (m + 1) =>
    ((Ext.mk₀ eM.hom).comp z (zero_add (m + 1))).comp (Ext.mk₀ eN.inv) (add_zero (m + 1))) hEqBip
  have hLsimp : ((Ext.mk₀ eM.hom).comp ((Ext.mk₀ ψ).comp
      (((Ext.mk₀ biprod.snd).comp ((dualXi k JN (m + 1)).comp (Ext.mk₀ cN) (add_zero (m + 1)))
        (zero_add (m + 1))).comp (Ext.mk₀ biprod.inr) (add_zero (m + 1))) (zero_add (m + 1)))
        (zero_add (m + 1))).comp (Ext.mk₀ eN.inv) (add_zero (m + 1)) =
      (Ext.mk₀ φ).comp (dualElemVal k (m + 1) c N) (zero_add (m + 1)) := by
    simp only [dualElemVal, ψ, JN, eN, cN, Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id_assoc,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Category.assoc]
    rfl
  have hRsimp : ((Ext.mk₀ eM.hom).comp ((((Ext.mk₀ biprod.snd).comp
      ((dualXi k JM (m + 1)).comp (Ext.mk₀ cM) (add_zero (m + 1))) (zero_add (m + 1))).comp
      (Ext.mk₀ biprod.inr) (add_zero (m + 1))).comp (Ext.mk₀ ψ) (add_zero (m + 1)))
        (zero_add (m + 1))).comp (Ext.mk₀ eN.inv) (add_zero (m + 1)) =
      (dualElemVal k (m + 1) c M).comp (Ext.mk₀ φ) (add_zero (m + 1)) := by
    simp only [dualElemVal, ψ, JM, eM, cM, Ext.mk₀_comp_mk₀_assoc,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
    rfl
  rw [← hLsimp, ← hRsimp]
  exact hConj

private noncomputable def kEquivExtK (n : ℕ) :
    k ≃+ Ext (dualKObj k) (dualKObj k) n :=
  let e1 : k ≃+ (dualKObj k ⟶ dualKObj k) :=
    { toFun := fun c => ModuleCat.ofHom ((TrivSqZeroExt.inl c : DualNumber k) •
        (LinearMap.id : (PUnit →₀ DMod k) →ₗ[DualNumber k] (PUnit →₀ DMod k)))
      invFun := fun f => (f.hom (Finsupp.single PUnit.unit (1 : DMod k))) PUnit.unit
      left_inv := fun c => by
        change ((TrivSqZeroExt.inl c : DualNumber k) •
          Finsupp.single PUnit.unit (1 : DMod k)) PUnit.unit = c
        simp [dmod_smul]
      right_inv := fun f => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro g
        refine Finsupp.ext fun u => ?_
        cases u
        have hg : g = (TrivSqZeroExt.inl (g PUnit.unit) : DualNumber k) •
            Finsupp.single PUnit.unit (1 : DMod k) := by
          refine Finsupp.ext fun v => ?_
          cases v
          simp [dmod_smul]
        conv_rhs => rw [hg, f.hom.map_smul]
        change (f.hom (Finsupp.single PUnit.unit (1 : DMod k)) PUnit.unit) * g PUnit.unit =
          g PUnit.unit * (f.hom (Finsupp.single PUnit.unit (1 : DMod k)) PUnit.unit)
        exact mul_comm _ _
      map_add' := fun a b => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro g
        refine Finsupp.ext fun u => ?_
        simp only [ModuleCat.hom_add, ModuleCat.hom_ofHom, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.id_apply, Finsupp.add_apply, Finsupp.smul_apply,
          dmod_smul, TrivSqZeroExt.fst_inl, add_mul] }
  let hom2 : (dualKObj k ⟶ dualKObj k) →+ Ext (dualKObj k) (dualKObj k) n :=
    { toFun := fun f => (dualXi k PUnit n).comp (Ext.mk₀ f) (add_zero n)
      map_zero' := by rw [Ext.mk₀_zero, Ext.comp_zero]
      map_add' := fun f g => by rw [Ext.mk₀_add, Ext.comp_add] }
  let e2 : (dualKObj k ⟶ dualKObj k) ≃+ Ext (dualKObj k) (dualKObj k) n :=
    AddEquiv.ofBijective hom2
      (dualXi_comp_hom_bijective k PUnit (dualKObj k)
        (fun y => Finsupp.ext fun u => dmod_eps_smul k (y u)) n)
  e1.trans e2

private lemma dualElemVal_at_dualKObj (n : ℕ) (hn : 1 ≤ n) (c : k) :
    dualElemVal k n c (dualKObj k) = kEquivExtK k n c := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let M := dualKObj k
  let hM := dualNumber_module_decomp k M
  let IM := hM.choose
  let JM := hM.choose_spec.choose
  let eM := hM.choose_spec.choose_spec.some
  let PM := ModuleCat.of (DualNumber k) (IM →₀ DualNumber k)
  let KM := ModuleCat.of (DualNumber k) (JM →₀ DMod k)
  have : Projective PM := inferInstance
  have : Module.Injective (DualNumber k) (IM →₀ DualNumber k) :=
    (baer_dualNumber_free k IM).injective
  have : Injective PM :=
    Module.injective_object_of_injective_module (DualNumber k) (IM →₀ DualNumber k)
  let cM : KM ⟶ KM := ModuleCat.ofHom ((TrivSqZeroExt.inl c : DualNumber k) •
    (LinearMap.id : (JM →₀ DMod k) →ₗ[DualNumber k] (JM →₀ DMod k)))
  let cK : M ⟶ M := ModuleCat.ofHom ((TrivSqZeroExt.inl c : DualNumber k) •
    (LinearMap.id : (PUnit →₀ DMod k) →ₗ[DualNumber k] (PUnit →₀ DMod k)))
  let p : M ⟶ KM := eM.hom ≫ biprod.snd
  let q : KM ⟶ M := biprod.inr ≫ eM.inv
  have hcomm_c : p ≫ cM = cK ≫ p := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (TrivSqZeroExt.inl c : DualNumber k) • p.hom x =
      p.hom ((TrivSqZeroExt.inl c : DualNumber k) • x)
    exact (p.hom.map_smul (TrivSqZeroExt.inl c : DualNumber k) x).symm
  have htot : (eM.hom ≫ biprod.fst) ≫ (biprod.inl ≫ eM.inv) + p ≫ q = 𝟙 M := by
    have ht := congrArg (fun f : PM ⊞ KM ⟶ PM ⊞ KM => eM.hom ≫ f ≫ eM.inv)
      (biprod.total (X := PM) (Y := KM))
    rw [Category.id_comp, eM.hom_inv_id, Preadditive.add_comp, Preadditive.comp_add] at ht
    simpa only [p, q, Category.assoc] using ht
  have hLHS : dualElemVal k (m + 1) c M =
      (dualXi k PUnit (m + 1)).comp (Ext.mk₀ (cK ≫ p ≫ q)) (add_zero (m + 1)) := by
    change ((Ext.mk₀ p).comp ((dualXi k JM (m + 1)).comp (Ext.mk₀ cM) (add_zero (m + 1)))
      (zero_add (m + 1))).comp (Ext.mk₀ q) (add_zero (m + 1)) = _
    rw [← Ext.comp_assoc (Ext.mk₀ p) (dualXi k JM (m + 1)) (Ext.mk₀ cM)
        (zero_add (m + 1)) (add_zero (m + 1)) (zero_add (m + 1)),
      ← dualXi_naturality k p (m + 1),
      Ext.comp_assoc (dualXi k PUnit (m + 1)) (Ext.mk₀ p) (Ext.mk₀ cM)
        (add_zero (m + 1)) (zero_add 0) (add_zero (m + 1)),
      Ext.mk₀_comp_mk₀, hcomm_c,
      Ext.comp_assoc (dualXi k PUnit (m + 1)) (Ext.mk₀ (cK ≫ p)) (Ext.mk₀ q)
        (add_zero (m + 1)) (zero_add 0) (add_zero (m + 1)),
      Ext.mk₀_comp_mk₀, Category.assoc]
  have hP0 : (dualXi k PUnit (m + 1)).comp
      (Ext.mk₀ (cK ≫ (eM.hom ≫ biprod.fst) ≫ (biprod.inl ≫ eM.inv))) (add_zero (m + 1)) = 0 := by
    have hfac : (dualXi k PUnit (m + 1)).comp
        (Ext.mk₀ (cK ≫ (eM.hom ≫ biprod.fst) ≫ (biprod.inl ≫ eM.inv))) (add_zero (m + 1)) =
        ((dualXi k PUnit (m + 1)).comp (Ext.mk₀ (cK ≫ eM.hom ≫ biprod.fst)) (add_zero (m + 1))).comp
          (Ext.mk₀ (biprod.inl ≫ eM.inv)) (add_zero (m + 1)) := by
      rw [Ext.comp_assoc (dualXi k PUnit (m + 1)) (Ext.mk₀ (cK ≫ eM.hom ≫ biprod.fst))
          (Ext.mk₀ (biprod.inl ≫ eM.inv)) (add_zero (m + 1)) (zero_add 0) (add_zero (m + 1)),
        Ext.mk₀_comp_mk₀]
      simp only [Category.assoc]
    have hz : (dualXi k PUnit (m + 1)).comp
        (Ext.mk₀ (cK ≫ eM.hom ≫ biprod.fst)) (add_zero (m + 1)) = 0 :=
      Ext.eq_zero_of_injective _
    rw [hfac, hz, Ext.zero_comp]
  have hsplit : (dualXi k PUnit (m + 1)).comp (Ext.mk₀ cK) (add_zero (m + 1)) =
      (dualXi k PUnit (m + 1)).comp (Ext.mk₀ (cK ≫ p ≫ q)) (add_zero (m + 1)) := by
    calc (dualXi k PUnit (m + 1)).comp (Ext.mk₀ cK) (add_zero (m + 1))
        = (dualXi k PUnit (m + 1)).comp (Ext.mk₀ (cK ≫ 𝟙 M)) (add_zero (m + 1)) := by
            rw [Category.comp_id]
      _ = (dualXi k PUnit (m + 1)).comp
            (Ext.mk₀ (cK ≫ ((eM.hom ≫ biprod.fst) ≫ (biprod.inl ≫ eM.inv) + p ≫ q)))
            (add_zero (m + 1)) := by rw [htot]
      _ = (dualXi k PUnit (m + 1)).comp
            (Ext.mk₀ (cK ≫ (eM.hom ≫ biprod.fst) ≫ (biprod.inl ≫ eM.inv))) (add_zero (m + 1)) +
          (dualXi k PUnit (m + 1)).comp (Ext.mk₀ (cK ≫ p ≫ q)) (add_zero (m + 1)) := by
            rw [Preadditive.comp_add, Ext.mk₀_add, Ext.comp_add]
      _ = (dualXi k PUnit (m + 1)).comp (Ext.mk₀ (cK ≫ p ≫ q)) (add_zero (m + 1)) := by
            rw [hP0, zero_add]
  rw [hLHS, ← hsplit]
  rfl

private noncomputable def extEndDualEquiv (n : ℕ) (hn : 1 ≤ n) :
    ExtEnd (DualNumber k) n ≃+ k where
  toFun α := (kEquivExtK k n).symm (α.1 (dualKObj k))
  invFun c := ⟨dualElemVal k n c, dualElemVal_mem_extEnd k n hn c⟩
  left_inv α := by
    apply sub_eq_zero.mp
    apply dual_eval_injective k n hn
    change dualElemVal k n ((kEquivExtK k n).symm (α.1 (dualKObj k))) (dualKObj k) -
      α.1 (dualKObj k) = 0
    rw [dualElemVal_at_dualKObj k n hn, AddEquiv.apply_symm_apply, sub_self]
  right_inv c := by
    change (kEquivExtK k n).symm (dualElemVal k n c (dualKObj k)) = c
    rw [dualElemVal_at_dualKObj k n hn, AddEquiv.symm_apply_apply]
  map_add' α β := (kEquivExtK k n).symm.map_add (α.1 (dualKObj k)) (β.1 (dualKObj k))

private theorem part5_dual_number (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (ExtEnd (DualNumber k) n ≃+ k) :=
  ⟨extEndDualEquiv k n hn⟩

/-! ### Part 6 & 7: `derExtClass` dinaturality and vanishing on `DualNumber k` -/

private lemma mapRange_mapDomain_der {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) {M N : Type} (f : M → N) (x : M →₀ R) :
    Finsupp.mapRange D D.map_zero (Finsupp.mapDomain f x) =
      Finsupp.mapDomain f (Finsupp.mapRange D D.map_zero x) := by
  refine Finsupp.induction_linear x ?_ ?_ ?_
  · simp
  · intro a b ha hb
    rw [Finsupp.mapDomain_add, Finsupp.mapRange_add (fun x y => D.map_add x y), ha, hb,
      Finsupp.mapRange_add (fun x y => D.map_add x y), Finsupp.mapDomain_add]
  · intro m r
    simp [Finsupp.mapDomain_single, Finsupp.mapRange_single]

private theorem part6_der_dinat (k R : Type) [CommRing k] [CommRing R] [Algebra k R]
    (D : Derivation k R R) : derExtClass D ∈ ExtEnd R 1 := by
  intro M N φ
  have hSurjM : Function.Surjective (freeEval M) := fun m =>
    ⟨Finsupp.single m 1, (Finsupp.linearCombination_single R (1 : R) m).trans (one_smul R m)⟩
  have hSurjN : Function.Surjective (freeEval N) := fun n =>
    ⟨Finsupp.single n 1, (Finsupp.linearCombination_single R (1 : R) n).trans (one_smul R n)⟩
  let φF : (M →₀ R) →ₗ[R] (N →₀ R) := Finsupp.lmapDomain R R φ.hom
  have hcommF : (freeEval N).comp φF = φ.hom.comp (freeEval M) := by
    ext m
    simp [freeEval, φF]
  let φK : LinearMap.ker (freeEval M) →ₗ[R] LinearMap.ker (freeEval N) :=
    { toFun := fun x => ⟨φF x.1, by
        have := congrArg (fun l : (M →₀ R) →ₗ[R] N => l x.1) hcommF
        dsimp only [LinearMap.comp_apply] at this
        rw [LinearMap.mem_ker, this, x.2, map_zero]⟩
      map_add' := fun a b => Subtype.ext (φF.map_add a.1 b.1)
      map_smul' := fun r a => Subtype.ext (φF.map_smul r a.1) }
  let mor : (freeEval M).shortComplexKer ⟶ (freeEval N).shortComplexKer :=
    { τ₁ := ModuleCat.ofHom φK
      τ₂ := ModuleCat.ofHom φF
      τ₃ := φ
      comm₁₂ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        rfl
      comm₂₃ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact congrArg (fun l : (M →₀ R) →ₗ[R] N => l x) hcommF }
  have hnat := ShortComplex.ShortExact.extClass_naturality
    (LinearMap.shortExact_shortComplexKer hSurjM)
    (LinearMap.shortExact_shortComplexKer hSurjN) mor
  have hder : (derKerMap D N).comp φK = φ.hom.comp (derKerMap D M) := by
    apply LinearMap.ext
    intro x
    change freeEval N (Finsupp.mapRange D D.map_zero (Finsupp.mapDomain φ.hom x.1)) =
      φ.hom (freeEval M (Finsupp.mapRange D D.map_zero x.1))
    rw [mapRange_mapDomain_der D φ.hom x.1]
    exact congrArg (fun l : (M →₀ R) →ₗ[R] N => l (Finsupp.mapRange D D.map_zero x.1)) hcommF
  change (Ext.mk₀ φ).comp
      ((LinearMap.shortExact_shortComplexKer hSurjN).extClass.comp
        (Ext.mk₀ (ModuleCat.ofHom (derKerMap D N))) (add_zero 1)) (zero_add 1) =
    ((LinearMap.shortExact_shortComplexKer hSurjM).extClass.comp
      (Ext.mk₀ (ModuleCat.ofHom (derKerMap D M))) (add_zero 1)).comp
      (Ext.mk₀ φ) (add_zero 1)
  rw [← Ext.comp_assoc (Ext.mk₀ φ) (LinearMap.shortExact_shortComplexKer hSurjN).extClass
      (Ext.mk₀ (ModuleCat.ofHom (derKerMap D N))) (zero_add 1) (add_zero 1) (zero_add 1),
    ← hnat,
    Ext.comp_assoc (LinearMap.shortExact_shortComplexKer hSurjM).extClass
      (Ext.mk₀ mor.τ₁) (Ext.mk₀ (ModuleCat.ofHom (derKerMap D N)))
      (add_zero 1) (zero_add 0) (add_zero 1),
    Ext.mk₀_comp_mk₀,
    Ext.comp_assoc (LinearMap.shortExact_shortComplexKer hSurjM).extClass
      (Ext.mk₀ (ModuleCat.ofHom (derKerMap D M))) (Ext.mk₀ φ)
      (add_zero 1) (zero_add 0) (add_zero 1),
    Ext.mk₀_comp_mk₀]
  congr 2
  ext x
  exact congrArg (fun l : LinearMap.ker (freeEval M) →ₗ[R] N => l x) hder

private lemma derExtClass_eq_zero_of_derKerMap_eq_zero {k R : Type}
    [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R) (M : ModuleCat.{0} R)
    (h : derKerMap D M = 0) : derExtClass D M = 0 := by
  have hSurj : Function.Surjective (freeEval M) := fun m =>
    ⟨Finsupp.single m 1, (Finsupp.linearCombination_single R (1 : R) m).trans (one_smul R m)⟩
  have h0 : ModuleCat.ofHom (X := (freeEval M).shortComplexKer.X₁) (Y := M)
      (derKerMap D M) = 0 := by
    apply ModuleCat.hom_ext
    exact h
  change (LinearMap.shortExact_shortComplexKer hSurj).extClass.comp
    (Ext.mk₀ (ModuleCat.ofHom (X := (freeEval M).shortComplexKer.X₁) (Y := M) (derKerMap D M)))
    (add_zero 1) = 0
  rw [h0, Ext.mk₀_zero, Ext.comp_zero]

private def eulerDer (k : Type) [Field k] :
    Derivation k (DualNumber k) (DualNumber k) where
  toFun r := TrivSqZeroExt.inr (TrivSqZeroExt.snd r)
  map_add' r s := by
    rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.inr_add]
  map_smul' c r := by
    apply TrivSqZeroExt.ext <;> simp
  map_one_eq_zero' := by simp
  leibniz' r s := by
    apply TrivSqZeroExt.ext
    · simp
    · simp
      ring

private theorem part7_der_dual_zero (k : Type) [Field k] (h2 : (2 : k) ≠ 0) :
    Nontrivial (Derivation k (DualNumber k) (DualNumber k)) ∧
    ∀ (D : Derivation k (DualNumber k) (DualNumber k))
      (M : ModuleCat.{0} (DualNumber k)), derExtClass D M = 0 := by
  constructor
  · refine ⟨⟨eulerDer k, 0, fun h => ?_⟩⟩
    have hε := congrArg (fun D : Derivation k (DualNumber k) (DualNumber k) =>
      TrivSqZeroExt.snd (D DualNumber.eps)) h
    simp [eulerDer, DualNumber.snd_eps] at hε
  · intro D M
    have hDfst_eps : TrivSqZeroExt.fst (D DualNumber.eps) = 0 := by
      have h0 : D ((DualNumber.eps : DualNumber k) * DualNumber.eps) = 0 := by
        rw [DualNumber.eps_mul_eps, map_zero]
      rw [D.leibniz] at h0
      have hs := congrArg TrivSqZeroExt.snd h0
      simp only [TrivSqZeroExt.snd_add, smul_eq_mul, DualNumber.snd_mul,
        DualNumber.fst_eps, DualNumber.snd_eps, zero_mul, zero_add, one_mul,
        TrivSqZeroExt.snd_zero] at hs
      have hmul : (2 : k) * TrivSqZeroExt.fst (D DualNumber.eps) = 0 := by
        rw [two_mul]; exact hs
      exact (mul_eq_zero.mp hmul).resolve_left h2
    have hDfst : ∀ r : DualNumber k, TrivSqZeroExt.fst (D r) = 0 := by
      intro r
      have hr : r = algebraMap k (DualNumber k) (TrivSqZeroExt.fst r) +
          TrivSqZeroExt.snd r • DualNumber.eps := by
        apply TrivSqZeroExt.ext
        · simp [TrivSqZeroExt.algebraMap_eq_inl, DualNumber.fst_eps]
        · simp [TrivSqZeroExt.algebraMap_eq_inl, DualNumber.snd_eps]
      rw [hr, map_add, D.map_algebraMap, zero_add, D.map_smul]
      simp [hDfst_eps]
    have hK0 : derExtClass D (dualKObj k) = 0 := by
      have hker0 : derKerMap D (dualKObj k) = 0 := by
        apply LinearMap.ext
        intro x
        refine Finsupp.ext fun u => ?_
        change (freeEval (dualKObj k) (Finsupp.mapRange D D.map_zero x.1)) u = 0
        dsimp only [freeEval]
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply]
        refine Finset.sum_eq_zero (fun m _ => ?_)
        change TrivSqZeroExt.fst (Finsupp.mapRange D D.map_zero x.1 m) * m u = 0
        rw [Finsupp.mapRange_apply, hDfst, zero_mul]
      exact derExtClass_eq_zero_of_derKerMap_eq_zero D (dualKObj k) hker0
    have hEq := dual_eval_injective k 1 le_rfl ⟨derExtClass D, part6_der_dinat k _ D⟩ hK0
    exact congrArg (fun α : ExtEnd (DualNumber k) 1 => α.1 M) hEq

end DualNumbers

/-! ### Parts 3 & 4: `ExtEndFG ℤ 1` and `DFinsupp ↪ ExtEnd ℤ 1` -/

section IntExt1

private lemma intCat_smul_eq_zsmul (A : ModuleCat.{0} ℤ) (r : ℤ) (a : A) :
    @HSMul.hSMul ℤ A A (@instHSMul ℤ A A.isModule.toSMul) r a =
      @HSMul.hSMul ℤ A A (@instHSMul ℤ A (AddCommGroup.toIntModule A).toSMul) r a :=
  congrFun (congrFun (congrArg
    (fun (m : Module ℤ A) => @HSMul.hSMul ℤ A A (@instHSMul ℤ A m.toSMul))
    (Subsingleton.elim A.isModule (AddCommGroup.toIntModule A))) r) a

private def intCatLinearMap {A B : ModuleCat.{0} ℤ} (f : A →+ B) : A →ₗ[ℤ] B where
  toFun := f
  map_add' := f.map_add
  map_smul' r a := by
    change f (@HSMul.hSMul ℤ A A (@instHSMul ℤ A A.isModule.toSMul) r a) =
      @HSMul.hSMul ℤ B B (@instHSMul ℤ B B.isModule.toSMul) r (f a)
    rw [intCat_smul_eq_zsmul A r a, intCat_smul_eq_zsmul B r (f a)]
    exact f.map_zsmul r a

private lemma nsmul_mod_eq {m : ℕ} {A : Type*} [AddCommGroup A]
    {x : A} (hx : m • x = 0) (n : ℕ) : (n % m) • x = n • x := by
  conv_rhs => rw [← Nat.div_add_mod n m]
  rw [add_nsmul, mul_nsmul, hx, smul_zero, zero_add]

private abbrev zmodModuleOfAnn {m : ℕ} (hm : 1 < m) {A : Type} [AddCommGroup A]
    (hann : ∀ x : A, m • x = 0) : Module (ZMod m) A where
  smul a x := a.val • x
  one_smul x := by
    have : Fact (1 < m) := ⟨hm⟩
    change (1 : ZMod m).val • x = x
    rw [ZMod.val_one, one_nsmul]
  mul_smul a b x := by
    have : NeZero m := ⟨by omega⟩
    change (a * b).val • x = a.val • b.val • x
    rw [ZMod.val_mul, nsmul_mod_eq (hann x), mul_comm, mul_nsmul]
  smul_zero a := nsmul_zero a.val
  smul_add a x y := nsmul_add x y a.val
  add_smul a b x := by
    have : NeZero m := ⟨by omega⟩
    change (a + b).val • x = a.val • x + b.val • x
    rw [ZMod.val_add, nsmul_mod_eq (hann x), add_nsmul]
  zero_smul x := by
    change (0 : ZMod m).val • x = 0
    rw [ZMod.val_zero, zero_nsmul]

private abbrev ZObj : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

private abbrev ZModObj (m : ℕ) : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod m)

private def cycMul (m : ℕ) : ZObj ⟶ ZObj :=
  ModuleCat.ofHom
    { toFun := fun x => (m : ℤ) * x
      map_add' := fun x y => mul_add (m : ℤ) x y
      map_smul' := fun r x => by
        change (m : ℤ) * (r * x) = r * ((m : ℤ) * x)
        ring }

private def cycCast (m : ℕ) : ZObj ⟶ ZModObj m :=
  ModuleCat.ofHom (intCatLinearMap (A := ZObj) (B := ZModObj m) (Int.castAddHom (ZMod m)))

private abbrev cycSC (m : ℕ) : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk (cycMul m) (cycCast m) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (((m : ℤ) * x : ℤ) : ZMod m) = 0
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul])

private lemma cycSC_shortExact (m : ℕ) (hm : 0 < m) : (cycSC m).ShortExact := by
  have : NeZero m := ⟨hm.ne'⟩
  apply ModuleCat.shortComplex_shortExact
  · intro (x : ℤ)
    change (x : ZMod m) = 0 ↔ x ∈ Set.range (fun y : ℤ => (m : ℤ) * y)
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨q, rfl⟩
    · rintro ⟨q, rfl⟩; exact ⟨q, rfl⟩
  · intro (x : ℤ) (y : ℤ) h
    change (m : ℤ) * x = (m : ℤ) * y at h
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') h
  · intro (z : ZMod m)
    exact ⟨(z.val : ℤ), by change ((z.val : ℤ) : ZMod m) = z; simp⟩

private noncomputable def cycExtMap (m : ℕ) (hm : 0 < m) (N : ModuleCat.{0} ℤ) :
    N →+ Ext (ZModObj m) N 1 where
  toFun y := (cycSC_shortExact m hm).extClass.comp
    (Ext.mk₀ (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ N y))) (add_zero 1)
  map_zero' := by
    have h0 : ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ N (0 : N)) = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      simp
    rw [h0, Ext.mk₀_zero, Ext.comp_zero]
  map_add' y₁ y₂ := by
    have hadd : ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ N (y₁ + y₂)) =
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ N y₁) +
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ N y₂) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      simp [smul_add]
    rw [hadd, Ext.mk₀_add, Ext.comp_add]

private lemma cycExtMap_surjective (m : ℕ) (hm : 0 < m) (N : ModuleCat.{0} ℤ) :
    Function.Surjective (cycExtMap m hm N) := by
  intro x
  have hProj : Projective (cycSC m).X₂ := by
    change Projective ZObj
    infer_instance
  have hx0 : (Ext.mk₀ (cycSC m).g).comp x (zero_add 1) = 0 := Ext.eq_zero_of_projective _
  obtain ⟨y₀, hy₀⟩ := Ext.contravariant_sequence_exact₃ (cycSC_shortExact m hm) N x hx0 (add_zero 1)
  let f : ZObj ⟶ N := Ext.addEquiv₀ y₀
  refine ⟨f.hom 1, ?_⟩
  have hf : ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ N (f.hom 1)) = f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    rw [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, ← f.hom.map_smul]
    simp
  change (cycSC_shortExact m hm).extClass.comp
    (Ext.mk₀ (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ N (f.hom 1)))) (add_zero 1) = x
  rw [hf, Ext.mk₀_addEquiv₀_apply, hy₀]

private lemma cycExtMap_eq_zero_iff (m : ℕ) (hm : 0 < m) (N : ModuleCat.{0} ℤ) (y : N) :
    cycExtMap m hm N y = 0 ↔ ∃ z : N, (m : ℤ) • z = y := by
  constructor
  · intro h
    obtain ⟨y₀, hy₀⟩ := Ext.contravariant_sequence_exact₁ (cycSC_shortExact m hm) N
      (Ext.mk₀ (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ N y))) (add_zero 1) h
    let g : ZObj ⟶ N := Ext.addEquiv₀ y₀
    have hg : (cycSC m).f ≫ g = ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ N y) := by
      apply (Ext.mk₀_bijective _ _).injective
      rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply]
      exact hy₀
    refine ⟨g.hom 1, ?_⟩
    have h1 := congrArg (fun φ : ZObj ⟶ N => φ.hom 1) hg
    simp only [cycSC, cycMul, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.toSpanSingleton_apply, mul_one] at h1
    have hsm : g.hom ((m : ℤ) • (1 : ℤ)) =
        @HSMul.hSMul ℤ N N (@instHSMul ℤ N N.isModule.toSMul) (m : ℤ) (g.hom 1) :=
      g.hom.map_smul (m : ℤ) 1
    rw [smul_eq_mul, mul_one, intCat_smul_eq_zsmul N (m : ℤ) (g.hom 1)] at hsm
    rw [intCat_smul_eq_zsmul N 1 y, one_zsmul] at h1
    rw [← hsm, h1]
  · rintro ⟨z, rfl⟩
    let g : ZObj ⟶ N := ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ N z)
    have hfac : ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ N ((m : ℤ) • z)) =
        (cycSC m).f ≫ g := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      simp only [g, cycSC, cycMul, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.toSpanSingleton_apply]
      rw [intCat_smul_eq_zsmul N r _, intCat_smul_eq_zsmul N ((m : ℤ) * r) z, ← mul_zsmul,
        mul_comm]
    change (cycSC_shortExact m hm).extClass.comp
      (Ext.mk₀ (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ N ((m : ℤ) • z)))) (add_zero 1) = 0
    rw [hfac, ← Ext.mk₀_comp_mk₀]
    exact (cycSC_shortExact m hm).extClass_comp_assoc (Ext.mk₀ g) (h := add_zero 1)

private lemma zmod_zsmul_eq_zero {m d : ℕ} (hd : d ∣ m) (z : ZMod d) :
    (m : ℤ) • z = 0 := by
  obtain ⟨q, rfl⟩ := hd
  rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]

private noncomputable def cycExtEquiv (m : ℕ) (hm : 0 < m) :
    ZMod m ≃+ Ext (ZModObj m) (ZModObj m) 1 :=
  AddEquiv.ofBijective (cycExtMap m hm (ZModObj m))
    ⟨(injective_iff_map_eq_zero _).mpr (fun y hy => by
      obtain ⟨z, rfl⟩ := (cycExtMap_eq_zero_iff m hm (ZModObj m) y).mp hy
      exact zmod_zsmul_eq_zero dvd_rfl z),
     cycExtMap_surjective m hm (ZModObj m)⟩

private abbrev ZModFG (m : ℕ) (hm : 0 < m) : {M : ModuleCat.{0} ℤ // Module.Finite ℤ M} :=
  ⟨ZModObj m, by have : NeZero m := ⟨hm.ne'⟩; infer_instance⟩

private def zmodProj (p k : ℕ) : ZModObj (p ^ (k + 2)) ⟶ ZModObj (p ^ (k + 1)) :=
  ModuleCat.ofHom (intCatLinearMap (A := ZModObj (p ^ (k + 2))) (B := ZModObj (p ^ (k + 1)))
    (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 1))) (ZMod (p ^ (k + 1)))).toAddMonoidHom)

private lemma cycProjNat (p : ℕ) (hp : p.Prime) (k : ℕ) :
    (cycSC_shortExact (p ^ (k + 2)) (pow_pos hp.pos _)).extClass.comp
      (Ext.mk₀ (cycMul p)) (add_zero 1) =
    (Ext.mk₀ (zmodProj p k)).comp
      (cycSC_shortExact (p ^ (k + 1)) (pow_pos hp.pos _)).extClass (zero_add 1) := by
  let mor : cycSC (p ^ (k + 2)) ⟶ cycSC (p ^ (k + 1)) :=
    { τ₁ := cycMul p
      τ₂ := 𝟙 ZObj
      τ₃ := zmodProj p k
      comm₁₂ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change ((p ^ (k + 1) : ℕ) : ℤ) * ((p : ℤ) * x) = ((p ^ (k + 2) : ℕ) : ℤ) * x
        push_cast
        ring
      comm₂₃ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change (x : ZMod (p ^ (k + 1))) =
          ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 1))) (ZMod (p ^ (k + 1)))
            (x : ZMod (p ^ (k + 2)))
        simp }
  exact ShortComplex.ShortExact.extClass_naturality
    (cycSC_shortExact (p ^ (k + 2)) (pow_pos hp.pos _))
    (cycSC_shortExact (p ^ (k + 1)) (pow_pos hp.pos _)) mor

private noncomputable def cycCoord (α : ExtEndFG ℤ 1) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    ZMod (p ^ (k + 1)) :=
  (cycExtEquiv (p ^ (k + 1)) (pow_pos hp.pos _)).symm
    (α.1 (ZModFG (p ^ (k + 1)) (pow_pos hp.pos _)))

private lemma extEndFG_cyc_rel (α : ExtEndFG ℤ 1) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 1))) (ZMod (p ^ (k + 1)))
        (cycCoord α p hp (k + 1)) =
      (p : ℤ) • cycCoord α p hp k := by
  have hm1 : 0 < p ^ (k + 1) := pow_pos hp.pos _
  have hm2 : 0 < p ^ (k + 2) := pow_pos hp.pos _
  have hc1 : cycExtMap (p ^ (k + 1)) hm1 (ZModObj (p ^ (k + 1))) (cycCoord α p hp k) =
      α.1 (ZModFG (p ^ (k + 1)) hm1) :=
    (cycExtEquiv (p ^ (k + 1)) hm1).apply_symm_apply _
  have hc2 : cycExtMap (p ^ (k + 2)) hm2 (ZModObj (p ^ (k + 2))) (cycCoord α p hp (k + 1)) =
      α.1 (ZModFG (p ^ (k + 2)) hm2) :=
    (cycExtEquiv (p ^ (k + 2)) hm2).apply_symm_apply _
  have hdin := α.2 (M := ZModFG (p ^ (k + 2)) hm2) (N := ZModFG (p ^ (k + 1)) hm1) (zmodProj p k)
  rw [← hc1, ← hc2] at hdin
  have hLHS : (Ext.mk₀ (zmodProj p k)).comp
      (cycExtMap (p ^ (k + 1)) hm1 (ZModObj (p ^ (k + 1))) (cycCoord α p hp k)) (zero_add 1) =
      cycExtMap (p ^ (k + 2)) hm2 (ZModObj (p ^ (k + 1))) ((p : ℤ) • cycCoord α p hp k) := by
    dsimp only [cycExtMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← Ext.comp_assoc (Ext.mk₀ (zmodProj p k)) (cycSC_shortExact (p ^ (k + 1)) hm1).extClass
        _ (zero_add 1) (add_zero 1) (zero_add 1),
      ← cycProjNat p hp k,
      Ext.comp_assoc (cycSC_shortExact (p ^ (k + 2)) hm2).extClass (Ext.mk₀ (cycMul p)) _
        (add_zero 1) (zero_add 0) (add_zero 1),
      Ext.mk₀_comp_mk₀]
    congr 2
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change ((p : ℤ) * r) • cycCoord α p hp k = r • ((p : ℤ) • cycCoord α p hp k)
    rw [mul_comm, mul_smul]
  have hRHS : (cycExtMap (p ^ (k + 2)) hm2 (ZModObj (p ^ (k + 2))) (cycCoord α p hp (k + 1))).comp
      (Ext.mk₀ (zmodProj p k)) (add_zero 1) =
      cycExtMap (p ^ (k + 2)) hm2 (ZModObj (p ^ (k + 1)))
        (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 1))) (ZMod (p ^ (k + 1)))
          (cycCoord α p hp (k + 1))) := by
    dsimp only [cycExtMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Ext.comp_assoc (cycSC_shortExact (p ^ (k + 2)) hm2).extClass _ (Ext.mk₀ (zmodProj p k))
        (add_zero 1) (zero_add 0) (add_zero 1),
      Ext.mk₀_comp_mk₀]
    congr 2
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (zmodProj p k).hom (r • cycCoord α p hp (k + 1)) =
      r • (zmodProj p k).hom (cycCoord α p hp (k + 1))
    exact (zmodProj p k).hom.map_smul r _
  rw [hLHS, hRHS] at hdin
  have hsub : cycExtMap (p ^ (k + 2)) hm2 (ZModObj (p ^ (k + 1)))
      (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 1))) (ZMod (p ^ (k + 1)))
        (cycCoord α p hp (k + 1)) - (p : ℤ) • cycCoord α p hp k) = 0 := by
    rw [map_sub, hdin, sub_self]
  obtain ⟨z, hz⟩ := (cycExtMap_eq_zero_iff (p ^ (k + 2)) hm2 (ZModObj (p ^ (k + 1))) _).mp hsub
  have hz0 : ((p ^ (k + 2) : ℕ) : ℤ) • z = 0 :=
    zmod_zsmul_eq_zero (pow_dvd_pow p (Nat.le_succ (k + 1))) z
  rw [hz0] at hz
  exact sub_eq_zero.mp hz.symm

private lemma extEndFG_cyc_dvd (α : ExtEndFG ℤ 1) (p : ℕ) (hp : p.Prime) (k : ℕ) :
    p ^ k ∣ (cycCoord α p hp k).val := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : NeZero (p ^ (k + 1)) := ⟨(pow_pos hp.pos _).ne'⟩
    have : NeZero (p ^ (k + 2)) := ⟨(pow_pos hp.pos _).ne'⟩
    have hrel := extEndFG_cyc_rel α p hp k
    have hpk0 : (p : ℤ) • cycCoord α p hp k = 0 := by
      obtain ⟨q, hq⟩ := ih
      have hval : cycCoord α p hp k = ((p ^ k * q : ℕ) : ZMod (p ^ (k + 1))) := by
        rw [← hq, ZMod.natCast_zmod_val]
      rw [hval, zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul,
        show p * p ^ k = p ^ (k + 1) by ring, ZMod.natCast_self, zero_mul]
    rw [hpk0] at hrel
    have hcast : (((cycCoord α p hp (k + 1)).val : ℕ) : ZMod (p ^ (k + 1))) = 0 := by
      have h1 : ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 1))) (ZMod (p ^ (k + 1)))
          (((cycCoord α p hp (k + 1)).val : ℕ) : ZMod (p ^ (k + 2))) = 0 := by
        rwa [ZMod.natCast_zmod_val]
      simpa using h1
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast

private def mulPowSub (p : ℕ) (hp : p.Prime) (k : ℕ) : AddSubgroup (ZMod (p ^ (k + 1))) where
  carrier := {x : ZMod (p ^ (k + 1)) | p ^ k ∣ x.val}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    have : NeZero (p ^ (k + 1)) := ⟨(pow_pos hp.pos _).ne'⟩
    change p ^ k ∣ (a + b).val
    rw [ZMod.val_add]
    exact (Nat.dvd_mod_iff (pow_dvd_pow p (Nat.le_succ k))).mpr (dvd_add ha hb)
  neg_mem' := fun {a} ha => by
    have : NeZero (p ^ (k + 1)) := ⟨(pow_pos hp.pos _).ne'⟩
    change p ^ k ∣ (-a).val
    have hsum : (a + -a).val = 0 := by rw [add_neg_cancel, ZMod.val_zero]
    rw [ZMod.val_add] at hsum
    have hd1 : p ^ (k + 1) ∣ a.val + (-a).val := Nat.dvd_of_mod_eq_zero hsum
    have hd2 : p ^ k ∣ a.val + (-a).val := dvd_trans (pow_dvd_pow p (Nat.le_succ k)) hd1
    exact (Nat.dvd_add_right ha).mp hd2

private noncomputable def mulPowEquiv (p : ℕ) (hp : p.Prime) (k : ℕ) :
    ZMod p ≃+ mulPowSub p hp k where
  toFun a :=
    ⟨((p ^ k * a.val : ℕ) : ZMod (p ^ (k + 1))), by
      have : NeZero p := ⟨hp.ne_zero⟩
      have hlt : p ^ k * a.val < p ^ (k + 1) := by
        rw [pow_succ]
        exact Nat.mul_lt_mul_of_pos_left a.val_lt (pow_pos hp.pos k)
      change p ^ k ∣ ((p ^ k * a.val : ℕ) : ZMod (p ^ (k + 1))).val
      rw [ZMod.val_natCast_of_lt hlt]
      exact dvd_mul_right _ _⟩
  invFun x := ((x.1.val / p ^ k : ℕ) : ZMod p)
  left_inv a := by
    have : NeZero p := ⟨hp.ne_zero⟩
    have hlt : p ^ k * a.val < p ^ (k + 1) := by
      rw [pow_succ]
      exact Nat.mul_lt_mul_of_pos_left a.val_lt (pow_pos hp.pos k)
    change ((((p ^ k * a.val : ℕ) : ZMod (p ^ (k + 1))).val / p ^ k : ℕ) : ZMod p) = a
    rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ (pow_pos hp.pos k),
      ZMod.natCast_zmod_val]
  right_inv x := by
    apply Subtype.ext
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p ^ (k + 1)) := ⟨(pow_pos hp.pos _).ne'⟩
    have hlt : x.1.val / p ^ k < p := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos k), mul_comm, ← pow_succ]
      exact x.1.val_lt
    change ((p ^ k * ((x.1.val / p ^ k : ℕ) : ZMod p).val : ℕ) : ZMod (p ^ (k + 1))) = x.1
    rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' x.2, ZMod.natCast_zmod_val]
  map_add' a b := by
    apply Subtype.ext
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p ^ (k + 1)) := ⟨(pow_pos hp.pos _).ne'⟩
    change ((p ^ k * (a + b).val : ℕ) : ZMod (p ^ (k + 1))) =
      ((p ^ k * a.val : ℕ) : ZMod (p ^ (k + 1))) + ((p ^ k * b.val : ℕ) : ZMod (p ^ (k + 1)))
    rw [← Nat.cast_add, ← mul_add, ZMod.val_add]
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
    have hdiv : p ^ k * (a.val + b.val) =
        p ^ (k + 1) * ((a.val + b.val) / p) + p ^ k * ((a.val + b.val) % p) := by
      have h := (Nat.div_add_mod (a.val + b.val) p).symm
      calc p ^ k * (a.val + b.val)
          = p ^ k * (p * ((a.val + b.val) / p) + (a.val + b.val) % p) := by rw [← h]
        _ = p ^ (k + 1) * ((a.val + b.val) / p) + p ^ k * ((a.val + b.val) % p) := by
            rw [mul_add, ← mul_assoc, ← pow_succ]
    rw [hdiv, Nat.mul_add_mod]

private noncomputable def extractCoords :
    ExtEndFG ℤ 1 →+ (∀ p : {p : ℕ // p.Prime}, ℕ → ZMod p.1) where
  toFun α p k := (mulPowEquiv p.1 p.2 k).symm ⟨cycCoord α p.1 p.2 k, extEndFG_cyc_dvd α p.1 p.2 k⟩
  map_zero' := by
    funext p k
    have h0 : cycCoord 0 p.1 p.2 k = 0 := by
      unfold cycCoord
      exact map_zero _
    change (mulPowEquiv p.1 p.2 k).symm ⟨cycCoord 0 p.1 p.2 k, _⟩ = 0
    have hsub : (⟨cycCoord 0 p.1 p.2 k, extEndFG_cyc_dvd 0 p.1 p.2 k⟩ :
        mulPowSub p.1 p.2 k) = 0 := Subtype.ext h0
    rw [hsub, map_zero]
  map_add' α β := by
    funext p k
    have hadd : cycCoord (α + β) p.1 p.2 k = cycCoord α p.1 p.2 k + cycCoord β p.1 p.2 k := by
      unfold cycCoord
      exact map_add _ _ _
    change (mulPowEquiv p.1 p.2 k).symm ⟨cycCoord (α + β) p.1 p.2 k, _⟩ =
      (mulPowEquiv p.1 p.2 k).symm ⟨cycCoord α p.1 p.2 k, _⟩ +
      (mulPowEquiv p.1 p.2 k).symm ⟨cycCoord β p.1 p.2 k, _⟩
    rw [← map_add]
    congr 1
    exact Subtype.ext hadd

private lemma extEnd_iso_zero {α : ∀ M : ModuleCat.{0} ℤ, Ext M M 1}
    {M₁ M₂ : ModuleCat.{0} ℤ} (e : M₁ ≅ M₂)
    (hdin : (Ext.mk₀ e.hom).comp (α M₂) (zero_add 1) = (α M₁).comp (Ext.mk₀ e.hom) (add_zero 1))
    (h2 : α M₂ = 0) : α M₁ = 0 := by
  rw [h2, Ext.comp_zero] at hdin
  have h := congrArg (fun z : Ext M₁ M₂ 1 => z.comp (Ext.mk₀ e.inv) (add_zero 1)) hdin
  rw [Ext.zero_comp, Ext.comp_assoc (α M₁) (Ext.mk₀ e.hom) (Ext.mk₀ e.inv)
      (add_zero 1) (zero_add 0) (add_zero 1),
    Ext.mk₀_comp_mk₀, e.hom_inv_id, Ext.comp_mk₀_id] at h
  exact h.symm

private lemma ext_zero_of_subsingleton {M : ModuleCat.{0} ℤ} [Subsingleton M]
    (x : Ext M M 1) : x = 0 := by
  have hid : (𝟙 M : M ⟶ M) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro m
    exact Subsingleton.elim _ _
  rw [← Ext.comp_mk₀_id x, hid, Ext.mk₀_zero, Ext.comp_zero]

private lemma moduleFinite_int_change {X : Type} [AddCommGroup X] {m₁ m₂ : Module ℤ X}
    (h : @Module.Finite ℤ X _ _ m₁) : @Module.Finite ℤ X _ _ m₂ := by
  cases Subsingleton.elim m₁ m₂
  exact h

private def intCatIsoOfAddEquiv {A B : ModuleCat.{0} ℤ} (e : A ≃+ B) : A ≅ B where
  hom := ModuleCat.ofHom (intCatLinearMap e.toAddMonoidHom)
  inv := ModuleCat.ofHom (intCatLinearMap e.symm.toAddMonoidHom)
  hom_inv_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact e.left_inv x
  inv_hom_id := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro y; exact e.right_inv y

private lemma moduleFinite_biprod (A B : {M : ModuleCat.{0} ℤ // Module.Finite ℤ M}) :
    Module.Finite ℤ (A.1 ⊞ B.1 : ModuleCat.{0} ℤ) := by
  have : Module.Finite ℤ A.1 := A.2
  have : Module.Finite ℤ B.1 := B.2
  let PStd : ModuleCat.{0} ℤ := ModuleCat.of ℤ (A.1 × B.1)
  let PObj : ModuleCat.{0} ℤ := @ModuleCat.of ℤ _ (A.1 × B.1) _ Prod.instModule
  have : Module.Finite ℤ PStd :=
    moduleFinite_int_change (m₁ := Prod.instModule) (m₂ := PStd.isModule) inferInstance
  let e : PStd ≅ A.1 ⊞ B.1 :=
    intCatIsoOfAddEquiv (A := PStd) (B := PObj) (AddEquiv.refl (A.1 × B.1)) ≪≫
      (ModuleCat.biprodIsoProd A.1 B.1).symm
  exact Module.Finite.equiv e.toLinearEquiv

private lemma moduleFinite_pi {ι : Type} [Fintype ι]
    (A : ι → {M : ModuleCat.{0} ℤ // Module.Finite ℤ M}) :
    Module.Finite ℤ (ModuleCat.of ℤ (∀ i, (A i).1)) := by
  have : ∀ i, Module.Finite ℤ (A i).1 := fun i => (A i).2
  exact moduleFinite_int_change (m₁ := Pi.module _ _ _)
    (m₂ := (ModuleCat.of ℤ (∀ i, (A i).1)).isModule) inferInstance

private lemma extEndFG_biprod_zero (α : ExtEndFG ℤ 1)
    {A B : {M : ModuleCat.{0} ℤ // Module.Finite ℤ M}}
    (hA : α.1 A = 0) (hB : α.1 B = 0) :
    α.1 ⟨A.1 ⊞ B.1, moduleFinite_biprod A B⟩ = 0 := by
  let AB : {M : ModuleCat.{0} ℤ // Module.Finite ℤ M} := ⟨A.1 ⊞ B.1, moduleFinite_biprod A B⟩
  apply Ext.biprodAddEquiv.injective
  rw [map_zero]
  apply Prod.ext
  · rw [Ext.biprodAddEquiv_apply_fst, α.2 (M := A) (N := AB) biprod.inl, hA, Ext.zero_comp]
    rfl
  · rw [Ext.biprodAddEquiv_apply_snd, α.2 (M := B) (N := AB) biprod.inr, hB, Ext.zero_comp]
    rfl

private lemma extEndFG_fin_pi_zero (α : ExtEndFG ℤ 1) :
    ∀ (n : ℕ) (A : Fin n → {M : ModuleCat.{0} ℤ // Module.Finite ℤ M}),
      (∀ i, α.1 (A i) = 0) →
      α.1 ⟨ModuleCat.of ℤ (∀ i, (A i).1), moduleFinite_pi A⟩ = 0
  | 0, A, _ => ext_zero_of_subsingleton _
  | n + 1, A, hA => by
    let eAdd : (∀ i : Fin (n + 1), (A i).1) ≃+ (A 0).1 × (∀ j : Fin n, (A j.succ).1) :=
      { toFun := fun f => (f 0, fun j => f j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => funext fun i => by
          refine Fin.cases ?_ ?_ i
          · rfl
          · intro j; rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    let M₁ : {M : ModuleCat.{0} ℤ // Module.Finite ℤ M} :=
      ⟨ModuleCat.of ℤ (∀ i : Fin (n + 1), (A i).1), moduleFinite_pi A⟩
    let B : {M : ModuleCat.{0} ℤ // Module.Finite ℤ M} :=
      ⟨ModuleCat.of ℤ (∀ j : Fin n, (A j.succ).1), moduleFinite_pi (fun j : Fin n => A j.succ)⟩
    let PObj : ModuleCat.{0} ℤ := @ModuleCat.of ℤ _ ((A 0).1 × B.1) _ Prod.instModule
    let iso : M₁.1 ≅ (A 0).1 ⊞ B.1 :=
      intCatIsoOfAddEquiv (A := M₁.1) (B := PObj) eAdd ≪≫
        (ModuleCat.biprodIsoProd (A 0).1 B.1).symm
    let M₂ : {M : ModuleCat.{0} ℤ // Module.Finite ℤ M} :=
      ⟨(A 0).1 ⊞ B.1, moduleFinite_biprod (A 0) B⟩
    have h2 : α.1 M₂ = 0 :=
      extEndFG_biprod_zero α (hA 0)
        (extEndFG_fin_pi_zero α n (fun j => A j.succ) (fun j => hA j.succ))
    have hdin := α.2 (M := M₁) (N := M₂) iso.hom
    rw [h2, Ext.comp_zero] at hdin
    have h := congrArg (fun z : Ext M₁.1 M₂.1 1 => z.comp (Ext.mk₀ iso.inv) (add_zero 1)) hdin
    rw [Ext.zero_comp, Ext.comp_assoc (α.1 M₁) (Ext.mk₀ iso.hom) (Ext.mk₀ iso.inv)
        (add_zero 1) (zero_add 0) (add_zero 1),
      Ext.mk₀_comp_mk₀, iso.hom_inv_id, Ext.comp_mk₀_id] at h
    exact h.symm

private lemma extEndFG_pi_zero (α : ExtEndFG ℤ 1) {ι : Type} [Fintype ι]
    (A : ι → {M : ModuleCat.{0} ℤ // Module.Finite ℤ M}) (hA : ∀ i, α.1 (A i) = 0) :
    α.1 ⟨ModuleCat.of ℤ (∀ i, (A i).1), moduleFinite_pi A⟩ = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eAdd : (∀ i : ι, (A i).1) ≃+ (∀ j : Fin (Fintype.card ι), (A (e.symm j)).1) :=
    { toEquiv := Equiv.piCongrLeft' (fun i => (A i).1) e
      map_add' := fun _ _ => rfl }
  let M₁ : {M : ModuleCat.{0} ℤ // Module.Finite ℤ M} :=
    ⟨ModuleCat.of ℤ (∀ i : ι, (A i).1), moduleFinite_pi A⟩
  let M₂ : {M : ModuleCat.{0} ℤ // Module.Finite ℤ M} :=
    ⟨ModuleCat.of ℤ (∀ j : Fin (Fintype.card ι), (A (e.symm j)).1),
      moduleFinite_pi (fun j => A (e.symm j))⟩
  let iso : M₁.1 ≅ M₂.1 := intCatIsoOfAddEquiv eAdd
  have h2 : α.1 M₂ = 0 :=
    extEndFG_fin_pi_zero α (Fintype.card ι) (fun j => A (e.symm j)) (fun j => hA (e.symm j))
  have hdin := α.2 (M := M₁) (N := M₂) iso.hom
  rw [h2, Ext.comp_zero] at hdin
  have h := congrArg (fun z : Ext M₁.1 M₂.1 1 => z.comp (Ext.mk₀ iso.inv) (add_zero 1)) hdin
  rw [Ext.zero_comp, Ext.comp_assoc (α.1 M₁) (Ext.mk₀ iso.hom) (Ext.mk₀ iso.inv)
      (add_zero 1) (zero_add 0) (add_zero 1),
    Ext.mk₀_comp_mk₀, iso.hom_inv_id, Ext.comp_mk₀_id] at h
  exact h.symm

private lemma exists_intQuotEquivZMod (q : ℤ) (hq0 : q ≠ 0) (e : ℕ) :
    Nonempty ((ℤ ⧸ (Submodule.span ℤ {q ^ e} : Submodule ℤ ℤ)) ≃ₗ[ℤ] ZMod (q.natAbs ^ e)) := by
  have hdvd_iff : ∀ x : ℤ, x ∈ (Submodule.span ℤ {q ^ e} : Submodule ℤ ℤ) ↔
      ((q.natAbs ^ e : ℕ) : ℤ) ∣ x := by
    intro x
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨r, rfl⟩
      have h1 : ((q.natAbs : ℤ) ^ e) ∣ q ^ e := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
      rw [Nat.cast_pow]
      exact dvd_mul_of_dvd_right h1 r
    · intro h
      have h1 : q ^ e ∣ ((q.natAbs : ℤ) ^ e) := by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]
      rw [Nat.cast_pow] at h
      obtain ⟨r, hr⟩ := dvd_trans h1 h
      exact ⟨r, by rw [smul_eq_mul, mul_comm, ← hr]⟩
  let toZMod : (ℤ ⧸ (Submodule.span ℤ {q ^ e} : Submodule ℤ ℤ)) →+ ZMod (q.natAbs ^ e) :=
    QuotientAddGroup.lift (Submodule.span ℤ {q ^ e} : Submodule ℤ ℤ).toAddSubgroup
      (Int.castAddHom (ZMod (q.natAbs ^ e)))
      (fun x hx => (ZMod.intCast_zmod_eq_zero_iff_dvd x _).mpr ((hdvd_iff x).mp hx))
  have hbij : Function.Bijective toZMod := by
    constructor
    · refine (injective_iff_map_eq_zero toZMod).mpr fun y hy => ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have h0 : (x : ZMod (q.natAbs ^ e)) = 0 := hy
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        ((hdvd_iff x).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd x _).mp h0))
    · intro z
      have : NeZero (q.natAbs ^ e) := ⟨pow_ne_zero e (Int.natAbs_ne_zero.mpr hq0)⟩
      exact ⟨Submodule.Quotient.mk (z.val : ℤ), by
        change ((z.val : ℤ) : ZMod (q.natAbs ^ e)) = z
        simp⟩
  let ae := AddEquiv.ofBijective toZMod hbij
  exact ⟨
    { toFun := ae
      invFun := ae.symm
      left_inv := ae.left_inv
      right_inv := ae.right_inv
      map_add' := ae.map_add
      map_smul' := fun r x => by
        have hQ : Submodule.Quotient.module (Submodule.span ℤ {q ^ e} : Submodule ℤ ℤ) =
            AddCommGroup.toIntModule _ := Subsingleton.elim _ _
        have hx : @HSMul.hSMul ℤ _ _
            (@instHSMul ℤ _
              (Submodule.Quotient.module (Submodule.span ℤ {q ^ e} : Submodule ℤ ℤ)).toSMul) r x =
            @HSMul.hSMul ℤ _ _ (@instHSMul ℤ _ (AddCommGroup.toIntModule _).toSMul) r x :=
          congrFun (congrFun (congrArg
            (fun (m : Module ℤ _) => @HSMul.hSMul ℤ _ _ (@instHSMul ℤ _ m.toSMul)) hQ) r) x
        change ae (@HSMul.hSMul ℤ _ _ _ r x) = r • ae x
        rw [hx]
        exact ae.toAddMonoidHom.map_zsmul r x }⟩

private noncomputable def intQuotEquivZMod (q : ℤ) (hq0 : q ≠ 0) (e : ℕ) :
    (ℤ ⧸ (Submodule.span ℤ {q ^ e} : Submodule ℤ ℤ)) ≃ₗ[ℤ] ZMod (q.natAbs ^ e) :=
  (exists_intQuotEquivZMod q hq0 e).some

private lemma fg_decomp_cyclic (M : {M : ModuleCat.{0} ℤ // Module.Finite ℤ M}) :
    ∃ (r : ℕ) (ι : Type) (_ : Fintype ι) (p : ι → {p : ℕ // p.Prime}) (e : ι → ℕ),
      Nonempty (M.1 ≅
        ModuleCat.of ℤ (Fin r →₀ ℤ) ⊞
        ModuleCat.of ℤ (∀ i : ι, ZMod ((p i).1 ^ e i))) := by
  have : Module.Finite ℤ M.1 := M.2
  obtain ⟨r, ι, hfin, q, hq, e, ⟨eM⟩⟩ := Module.equiv_free_prod_directSum (R := ℤ) (M := M.1)
  have hp : ∀ i : ι, (q i).natAbs.Prime := fun i =>
    Int.prime_iff_natAbs_prime.mp (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hq i))
  let p : ι → {p : ℕ // p.Prime} := fun i => ⟨(q i).natAbs, hp i⟩
  let eDS : DirectSum ι (fun i => ℤ ⧸ (Submodule.span ℤ {q i ^ e i} : Submodule ℤ ℤ)) ≃ₗ[ℤ]
      (∀ i : ι, ZMod ((p i).1 ^ e i)) :=
    (DirectSum.linearEquivFunOnFintype ℤ ι _).trans
      (LinearEquiv.piCongrRight (fun i => intQuotEquivZMod (q i) (hq i).ne_zero (e i)))
  let eTot : M.1 ≃ₗ[ℤ] (Fin r →₀ ℤ) × (∀ i : ι, ZMod ((p i).1 ^ e i)) :=
    eM.trans (LinearEquiv.prodCongr (LinearEquiv.refl ℤ _) eDS)
  let PObj : ModuleCat.{0} ℤ :=
    @ModuleCat.of ℤ _ ((Fin r →₀ ℤ) × (∀ i : ι, ZMod ((p i).1 ^ e i))) _ Prod.instModule
  let iso : M.1 ≅
      ModuleCat.of ℤ (Fin r →₀ ℤ) ⊞ ModuleCat.of ℤ (∀ i : ι, ZMod ((p i).1 ^ e i)) :=
    intCatIsoOfAddEquiv (A := M.1) (B := PObj) eTot.toAddEquiv ≪≫
      (ModuleCat.biprodIsoProd (ModuleCat.of ℤ (Fin r →₀ ℤ))
        (ModuleCat.of ℤ (∀ i : ι, ZMod ((p i).1 ^ e i)))).symm
  exact ⟨r, ι, hfin, p, e, ⟨iso⟩⟩

private lemma extEndFG_zero_of_decomp (α : ExtEndFG ℤ 1)
    (M : {M : ModuleCat.{0} ℤ // Module.Finite ℤ M})
    (r : ℕ) (ι : Type) [Fintype ι] (p : ι → {p : ℕ // p.Prime}) (e : ι → ℕ)
    (iso : M.1 ≅ ModuleCat.of ℤ (Fin r →₀ ℤ) ⊞
      ModuleCat.of ℤ (∀ i : ι, ZMod ((p i).1 ^ e i)))
    (hcyc : ∀ (i : ι) (k : ℕ), e i = k + 1 →
      α.1 (ZModFG ((p i).1 ^ (k + 1)) (pow_pos (p i).2.pos _)) = 0) :
    α.1 M = 0 := by
  let F : {M : ModuleCat.{0} ℤ // Module.Finite ℤ M} :=
    ⟨ModuleCat.of ℤ (Fin r →₀ ℤ), inferInstance⟩
  let A : ι → {M : ModuleCat.{0} ℤ // Module.Finite ℤ M} := fun i =>
    ⟨ZModObj ((p i).1 ^ e i), by
      have : NeZero ((p i).1 ^ e i) := ⟨(pow_pos (p i).2.pos _).ne'⟩; infer_instance⟩
  let T : {M : ModuleCat.{0} ℤ // Module.Finite ℤ M} :=
    ⟨ModuleCat.of ℤ (∀ i : ι, (A i).1), moduleFinite_pi A⟩
  have hF : α.1 F = 0 := by
    have : Projective F.1 := by change Projective (ModuleCat.of ℤ (Fin r →₀ ℤ)); infer_instance
    exact Ext.eq_zero_of_projective _
  have hT : α.1 T = 0 := by
    refine extEndFG_pi_zero α A fun i => ?_
    cases he : e i with
    | zero =>
      have : Subsingleton (A i).1 := by
        change Subsingleton (ZMod ((p i).1 ^ e i))
        rw [he, pow_zero]
        infer_instance
      exact ext_zero_of_subsingleton _
    | succ k =>
      have h0 := hcyc i k he
      have hEq : A i = ZModFG ((p i).1 ^ (k + 1)) (pow_pos (p i).2.pos _) := by
        apply Subtype.ext
        change ZModObj ((p i).1 ^ e i) = ZModObj ((p i).1 ^ (k + 1))
        rw [he]
      rw [hEq]
      exact h0
  let FT : {M : ModuleCat.{0} ℤ // Module.Finite ℤ M} :=
    ⟨F.1 ⊞ T.1, moduleFinite_biprod F T⟩
  have hFT : α.1 FT = 0 := extEndFG_biprod_zero α hF hT
  have hdin := α.2 (M := M) (N := FT) iso.hom
  rw [hFT, Ext.comp_zero] at hdin
  have h := congrArg (fun z : Ext M.1 FT.1 1 => z.comp (Ext.mk₀ iso.inv) (add_zero 1)) hdin
  rw [Ext.zero_comp, Ext.comp_assoc (α.1 M) (Ext.mk₀ iso.hom) (Ext.mk₀ iso.inv)
      (add_zero 1) (zero_add 0) (add_zero 1),
    Ext.mk₀_comp_mk₀, iso.hom_inv_id, Ext.comp_mk₀_id] at h
  exact h.symm

private lemma extractCoords_injective : Function.Injective extractCoords := by
  refine (injective_iff_map_eq_zero extractCoords).mpr fun α hα => ?_
  apply Subtype.ext
  funext M
  obtain ⟨r, ι, _, p, e, ⟨iso⟩⟩ := fg_decomp_cyclic M
  refine extEndFG_zero_of_decomp α M r ι p e iso fun i k _ => ?_
  have h0 : extractCoords α (p i) k = 0 := congrFun (congrFun hα (p i)) k
  have h1 : (⟨cycCoord α (p i).1 (p i).2 k, extEndFG_cyc_dvd α (p i).1 (p i).2 k⟩ :
      mulPowSub (p i).1 (p i).2 k) = 0 :=
    (mulPowEquiv (p i).1 (p i).2 k).symm.injective (h0.trans (map_zero _).symm)
  have hc : cycCoord α (p i).1 (p i).2 k = 0 := congrArg Subtype.val h1
  have := (cycExtEquiv ((p i).1 ^ (k + 1)) (pow_pos (p i).2.pos _)).apply_symm_apply
    (α.1 (ZModFG ((p i).1 ^ (k + 1)) (pow_pos (p i).2.pos _)))
  rw [← this, show (cycExtEquiv _ _).symm _ = cycCoord α (p i).1 (p i).2 k from rfl, hc, map_zero]

/-! #### Baer criterion for free `ZMod (p ^ (m + 1))`-modules and global `beta` / `delta` -/

private lemma nat_pow_mul_coprime_factor (p : ℕ) (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) :
    ∃ j u : ℕ, n = p ^ j * u ∧ ¬ p ∣ u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hdiv : p ∣ n
    · obtain ⟨q, rfl⟩ := hdiv
      have hq0 : q ≠ 0 := by intro hq; simp [hq] at hn
      have hqlt : q < p * q := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hq0) hp.one_lt
      obtain ⟨j, u, hqu, hu⟩ := ih q hqlt hq0
      exact ⟨j + 1, u, by rw [hqu, pow_succ', mul_assoc], hu⟩
    · exact ⟨0, n, by simp, hdiv⟩

private lemma baer_zmod_pow_free (p : ℕ) (hp : p.Prime) (m : ℕ) (I : Type) :
    Module.Baer (ZMod (p ^ (m + 1))) (I →₀ ZMod (p ^ (m + 1))) := by
  have : NeZero (p ^ (m + 1)) := ⟨(pow_pos hp.pos _).ne'⟩
  intro L g
  have hS : ∃ j : ℕ, ((p ^ j : ℕ) : ZMod (p ^ (m + 1))) ∈ L :=
    ⟨m + 1, by rw [ZMod.natCast_self]; exact L.zero_mem⟩
  classical
  let j := Nat.find hS
  have hj_mem : ((p ^ j : ℕ) : ZMod (p ^ (m + 1))) ∈ L := Nat.find_spec hS
  have hj_le : j ≤ m + 1 := Nat.find_min' hS (by rw [ZMod.natCast_self]; exact L.zero_mem)
  have hdvd_L : ∀ x ∈ L, p ^ j ∣ x.val := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hv0 : x.val ≠ 0 := by
        intro h; apply hx0; rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero]
      obtain ⟨r, u, hru, hu⟩ := nat_pow_mul_coprime_factor p hp hv0
      have hcop : Nat.Coprime u (p ^ (m + 1)) :=
        (hp.coprime_iff_not_dvd.mpr hu).symm.pow_right (m + 1)
      let uUnit : (ZMod (p ^ (m + 1)))ˣ := ZMod.unitOfCoprime u hcop
      have hpr_mem : ((p ^ r : ℕ) : ZMod (p ^ (m + 1))) ∈ L := by
        have hxeq : x = ((p ^ r : ℕ) : ZMod (p ^ (m + 1))) * (u : ZMod (p ^ (m + 1))) := by
          rw [← Nat.cast_mul, ← hru, ZMod.natCast_zmod_val]
        have hmul : (uUnit⁻¹ : (ZMod (p ^ (m + 1)))ˣ).1 * x =
            ((p ^ r : ℕ) : ZMod (p ^ (m + 1))) := by
          rw [hxeq, mul_comm ((p ^ r : ℕ) : ZMod (p ^ (m + 1))), ← mul_assoc]
          have : (uUnit⁻¹ : (ZMod (p ^ (m + 1)))ˣ).1 * (u : ZMod (p ^ (m + 1))) = 1 :=
            Units.inv_mul uUnit
          rw [this, one_mul]
        rw [← hmul]
        exact L.mul_mem_left _ hx
      have hjr : j ≤ r := Nat.find_min' hS hpr_mem
      rw [hru]
      exact dvd_mul_of_dvd_left (pow_dvd_pow p hjr) u
  by_cases hjm : j = m + 1
  · refine ⟨0, fun x hx => ?_⟩
    have hx0 : x = 0 := by
      have hd := hdvd_L x hx
      rw [hjm] at hd
      have h0 : ((x.val : ℕ) : ZMod (p ^ (m + 1))) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rwa [ZMod.natCast_zmod_val] at h0
    subst hx0
    show (0 : I →₀ ZMod (p ^ (m + 1))) = g ⟨0, hx⟩
    exact (map_zero g).symm
  · have hjlt : j < m + 1 := lt_of_le_of_ne hj_le hjm
    let v : I →₀ ZMod (p ^ (m + 1)) := g ⟨((p ^ j : ℕ) : ZMod (p ^ (m + 1))), hj_mem⟩
    have hv_ann : ((p ^ (m + 1 - j) : ℕ) : ZMod (p ^ (m + 1))) • v = 0 := by
      change ((p ^ (m + 1 - j) : ℕ) : ZMod (p ^ (m + 1))) •
        g ⟨((p ^ j : ℕ) : ZMod (p ^ (m + 1))), hj_mem⟩ = 0
      rw [← g.map_smul]
      have h0 : ((p ^ (m + 1 - j) : ℕ) : ZMod (p ^ (m + 1))) •
          (⟨((p ^ j : ℕ) : ZMod (p ^ (m + 1))), hj_mem⟩ : L) = 0 := by
        apply Subtype.ext
        change ((p ^ (m + 1 - j) : ℕ) : ZMod (p ^ (m + 1))) *
          ((p ^ j : ℕ) : ZMod (p ^ (m + 1))) = 0
        rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel hj_le, ZMod.natCast_self]
      rw [h0, map_zero]
    have hv_dvd : ∀ i : I, p ^ j ∣ (v i).val := by
      intro i
      have hi := congrArg (fun f : I →₀ ZMod (p ^ (m + 1)) => f i) hv_ann
      change ((p ^ (m + 1 - j) : ℕ) : ZMod (p ^ (m + 1))) * v i = 0 at hi
      rw [← ZMod.natCast_zmod_val (v i), ← Nat.cast_mul] at hi
      have hd : p ^ (m + 1) ∣ p ^ (m + 1 - j) * (v i).val :=
        (ZMod.natCast_eq_zero_iff _ _).mp hi
      have hpow : p ^ (m + 1) = p ^ (m + 1 - j) * p ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hj_le]
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)).mp
        (dvd_trans (dvd_of_eq hpow.symm) hd)
    let w : I →₀ ZMod (p ^ (m + 1)) :=
      Finsupp.mapRange (fun z : ZMod (p ^ (m + 1)) =>
        ((z.val / p ^ j : ℕ) : ZMod (p ^ (m + 1)))) (by simp) v
    have hw : ((p ^ j : ℕ) : ZMod (p ^ (m + 1))) • w = v := by
      refine Finsupp.ext fun i => ?_
      change ((p ^ j : ℕ) : ZMod (p ^ (m + 1))) *
        (((v i).val / p ^ j : ℕ) : ZMod (p ^ (m + 1))) = v i
      rw [← Nat.cast_mul, Nat.mul_div_cancel' (hv_dvd i), ZMod.natCast_zmod_val]
    refine ⟨LinearMap.toSpanSingleton (ZMod (p ^ (m + 1))) _ w, fun x hx => ?_⟩
    obtain ⟨q, hq⟩ := hdvd_L x hx
    have hxeq : x = (q : ZMod (p ^ (m + 1))) * ((p ^ j : ℕ) : ZMod (p ^ (m + 1))) := by
      rw [← Nat.cast_mul, mul_comm q (p ^ j), ← hq, ZMod.natCast_zmod_val]
    have hx' : (⟨x, hx⟩ : L) = (q : ZMod (p ^ (m + 1))) •
        (⟨((p ^ j : ℕ) : ZMod (p ^ (m + 1))), hj_mem⟩ : L) := by
      apply Subtype.ext; exact hxeq
    rw [hx', g.map_smul]
    change x • w = (q : ZMod (p ^ (m + 1))) • v
    rw [hxeq, mul_smul, hw]

private def TSub (p k : ℕ) (M : ModuleCat.{0} ℤ) : AddSubgroup M where
  carrier := {m : M | p • m = 0 ∧ ∃ x : M, p ^ k • x = m}
  zero_mem' := ⟨nsmul_zero p, ⟨0, nsmul_zero _⟩⟩
  add_mem' := fun {a b} ⟨ha1, x, hx⟩ ⟨hb1, y, hy⟩ =>
    ⟨by rw [nsmul_add, ha1, hb1, add_zero], ⟨x + y, by rw [nsmul_add, hx, hy]⟩⟩
  neg_mem' := fun {a} ⟨ha1, x, hx⟩ =>
    ⟨by rw [smul_neg, ha1, neg_zero], ⟨-x, by rw [smul_neg, hx]⟩⟩

private def pKSub (p : ℕ) (M : ModuleCat.{0} ℤ) : AddSubgroup (LinearMap.ker (freeEval M)) where
  carrier := {x | ∃ y : LinearMap.ker (freeEval M), p • y = x}
  zero_mem' := ⟨0, nsmul_zero p⟩
  add_mem' := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ => ⟨y₁ + y₂, by rw [nsmul_add, hy₁, hy₂]⟩
  neg_mem' := fun ⟨y, hy⟩ => ⟨-y, by rw [smul_neg, hy]⟩

private lemma pKSub_quot_ann (p : ℕ) (M : ModuleCat.{0} ℤ)
    (w : LinearMap.ker (freeEval M) ⧸ pKSub p M) : p • w = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
  change (QuotientAddGroup.mk (p • x) : LinearMap.ker (freeEval M) ⧸ pKSub p M) = 0
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩

private lemma freeEval_surj (M : ModuleCat.{0} ℤ) : Function.Surjective (freeEval M) := fun m =>
  ⟨Finsupp.single m 1,
    (Finsupp.linearCombination_single ℤ (1 : ℤ) m).trans
      (@MulAction.one_smul ℤ M _ M.isModule.toMulAction m)⟩

private lemma exists_betaKerMap (p : ℕ) (hp : p.Prime) (k : ℕ) (M : ModuleCat.{0} ℤ) :
    ∃ f : LinearMap.ker (freeEval M) →ₗ[ℤ] M,
      (∀ x, f x ∈ TSub p k M) ∧
      (∀ (x : LinearMap.ker (freeEval M)) (y : M →₀ ℤ),
        p ^ (k + 1) • y = x.1 → f x = p ^ k • freeEval M y) := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Module (ZMod p) (LinearMap.ker (freeEval M) ⧸ pKSub p M) :=
    zmodModuleOfAnn hp.one_lt (pKSub_quot_ann p M)
  let _ : Module (ZMod p) (TSub p k M) :=
    zmodModuleOfAnn hp.one_lt (fun m => Subtype.ext m.2.1)
  let U : Submodule (ZMod p) (LinearMap.ker (freeEval M) ⧸ pKSub p M) :=
    { carrier := {w | ∃ (x : LinearMap.ker (freeEval M)) (y : M →₀ ℤ),
        (QuotientAddGroup.mk x : LinearMap.ker (freeEval M) ⧸ pKSub p M) = w ∧
        p ^ (k + 1) • y = x.1}
      zero_mem' := ⟨0, 0, rfl, nsmul_zero _⟩
      add_mem' := fun ⟨x₁, y₁, hw₁, hy₁⟩ ⟨x₂, y₂, hw₂, hy₂⟩ =>
        ⟨x₁ + x₂, y₁ + y₂, by rw [← hw₁, ← hw₂]; rfl,
          by rw [nsmul_add, hy₁, hy₂]; rfl⟩
      smul_mem' := fun a w ⟨x, y, hw, hy⟩ =>
        ⟨a.val • x, a.val • y,
          by rw [← hw]; exact (QuotientAddGroup.mk' (pKSub p M)).map_nsmul a.val x,
          by rw [smul_comm, hy]; rfl⟩ }
  have hwd : ∀ (x₁ x₂ : LinearMap.ker (freeEval M)) (y₁ y₂ : M →₀ ℤ),
      (QuotientAddGroup.mk x₁ : LinearMap.ker (freeEval M) ⧸ pKSub p M) =
        QuotientAddGroup.mk x₂ →
      p ^ (k + 1) • y₁ = x₁.1 → p ^ (k + 1) • y₂ = x₂.1 →
      p ^ k • freeEval M y₁ = p ^ k • freeEval M y₂ := by
    intro x₁ x₂ y₁ y₂ hq hy₁ hy₂
    have hdiff : x₁ - x₂ ∈ pKSub p M := by
      have : (QuotientAddGroup.mk (x₁ - x₂) : LinearMap.ker (freeEval M) ⧸ pKSub p M) = 0 := by
        change (QuotientAddGroup.mk x₁ : _ ⧸ pKSub p M) - QuotientAddGroup.mk x₂ = 0
        rw [hq, sub_self]
      exact (QuotientAddGroup.eq_zero_iff _).mp this
    obtain ⟨z, hz⟩ := hdiff
    have hpy : p • (p ^ k • (y₁ - y₂) - z.1) = 0 := by
      rw [smul_sub, ← mul_nsmul, ← pow_succ, smul_sub, hy₁, hy₂]
      have hz1 : p • z.1 = x₁.1 - x₂.1 := congrArg Subtype.val hz
      rw [hz1, sub_self]
    have hyz : p ^ k • (y₁ - y₂) = z.1 := by
      apply sub_eq_zero.mp
      refine Finsupp.ext fun m => ?_
      have hm := congrArg (fun f : M →₀ ℤ => f m) hpy
      change (p : ℤ) * ((p ^ k • (y₁ - y₂) - z.1) m) = 0 at hm
      exact (mul_eq_zero.mp hm).resolve_left (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hev := congrArg (freeEval M) hyz
    rw [z.2, map_nsmul (freeEval M), map_sub, smul_sub] at hev
    exact sub_eq_zero.mp hev
  have hmemT : ∀ (x : LinearMap.ker (freeEval M)) (y : M →₀ ℤ),
      p ^ (k + 1) • y = x.1 → p ^ k • freeEval M y ∈ TSub p k M := by
    intro x y hy
    refine ⟨?_, freeEval M y, rfl⟩
    rw [← mul_nsmul, ← pow_succ, ← map_nsmul (freeEval M), hy, x.2]
  let θ : U →ₗ[ZMod p] TSub p k M :=
    { toFun := fun u =>
        let x := u.2.choose
        let y := u.2.choose_spec.choose
        ⟨p ^ k • freeEval M y, hmemT x y u.2.choose_spec.choose_spec.2⟩
      map_add' := fun u₁ u₂ => by
        apply Subtype.ext
        let x₁ := u₁.2.choose
        let y₁ := u₁.2.choose_spec.choose
        let x₂ := u₂.2.choose
        let y₂ := u₂.2.choose_spec.choose
        let x₁₂ := (u₁ + u₂).2.choose
        let y₁₂ := (u₁ + u₂).2.choose_spec.choose
        have hq : (QuotientAddGroup.mk x₁₂ : _ ⧸ pKSub p M) =
            QuotientAddGroup.mk (x₁ + x₂) := by
          have h1 := u₁.2.choose_spec.choose_spec.1
          have h2 := u₂.2.choose_spec.choose_spec.1
          have h12 := (u₁ + u₂).2.choose_spec.choose_spec.1
          rw [h12]
          change u₁.1 + u₂.1 = QuotientAddGroup.mk x₁ + QuotientAddGroup.mk x₂
          rw [h1, h2]
        have hy : p ^ (k + 1) • (y₁ + y₂) = (x₁ + x₂).1 := by
          rw [nsmul_add, u₁.2.choose_spec.choose_spec.2, u₂.2.choose_spec.choose_spec.2]; rfl
        have hEq := hwd x₁₂ (x₁ + x₂) y₁₂ (y₁ + y₂) hq
          (u₁ + u₂).2.choose_spec.choose_spec.2 hy
        rw [map_add, nsmul_add] at hEq
        exact hEq
      map_smul' := fun a u => by
        apply Subtype.ext
        let x := u.2.choose
        let y := u.2.choose_spec.choose
        let xa := (a • u).2.choose
        let ya := (a • u).2.choose_spec.choose
        have hq : (QuotientAddGroup.mk xa : _ ⧸ pKSub p M) =
            QuotientAddGroup.mk (a.val • x) := by
          have h1 := u.2.choose_spec.choose_spec.1
          have ha := (a • u).2.choose_spec.choose_spec.1
          rw [ha]
          change a.val • u.1 = QuotientAddGroup.mk (a.val • x)
          rw [← h1]
          exact ((QuotientAddGroup.mk' (pKSub p M)).map_nsmul a.val x).symm
        have hy : p ^ (k + 1) • (a.val • y) = (a.val • x).1 := by
          rw [smul_comm, u.2.choose_spec.choose_spec.2]; rfl
        have hEq := hwd xa (a.val • x) ya (a.val • y) hq
          (a • u).2.choose_spec.choose_spec.2 hy
        rw [map_nsmul (freeEval M), smul_comm] at hEq
        exact hEq }
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl U
  let proj : (LinearMap.ker (freeEval M) ⧸ pKSub p M) →ₗ[ZMod p] U :=
    U.projectionOnto C hC
  let βbar : (LinearMap.ker (freeEval M) ⧸ pKSub p M) →ₗ[ZMod p] TSub p k M := θ.comp proj
  let fAdd : LinearMap.ker (freeEval M) →+ M :=
    (TSub p k M).subtype.comp (βbar.toAddMonoidHom.comp (QuotientAddGroup.mk' (pKSub p M)))
  let fKer : LinearMap.ker (freeEval M) →ₗ[ℤ] M :=
    { toFun := fAdd
      map_add' := fAdd.map_add
      map_smul' := fun r x => by
        have hK : (LinearMap.ker (freeEval M)).module = AddCommGroup.toIntModule _ :=
          Subsingleton.elim _ _
        have hx : @HSMul.hSMul ℤ _ _
            (@instHSMul ℤ _ (LinearMap.ker (freeEval M)).module.toSMul) r x =
            @HSMul.hSMul ℤ _ _ (@instHSMul ℤ _ (AddCommGroup.toIntModule _).toSMul) r x :=
          congrFun (congrFun (congrArg
            (fun (m : Module ℤ _) => @HSMul.hSMul ℤ _ _ (@instHSMul ℤ _ m.toSMul)) hK) r) x
        change fAdd (@HSMul.hSMul ℤ _ _ _ r x) =
          @HSMul.hSMul ℤ M M (@instHSMul ℤ M M.isModule.toSMul) r (fAdd x)
        rw [hx, intCat_smul_eq_zsmul M r (fAdd x)]
        exact fAdd.map_zsmul r x }
  refine ⟨fKer, fun x => (βbar (QuotientAddGroup.mk x)).2, fun x y hy => ?_⟩
  have hu : (QuotientAddGroup.mk x : LinearMap.ker (freeEval M) ⧸ pKSub p M) ∈ U :=
    ⟨x, y, rfl, hy⟩
  have hproj : proj (QuotientAddGroup.mk x) = ⟨QuotientAddGroup.mk x, hu⟩ :=
    Submodule.projectionOnto_apply_of_mem_left hC hu
  change (θ (proj (QuotientAddGroup.mk x))).1 = p ^ k • freeEval M y
  rw [hproj]
  exact hwd hu.choose x hu.choose_spec.choose y hu.choose_spec.choose_spec.1
    hu.choose_spec.choose_spec.2 hy

private noncomputable def betaKerMap (p : ℕ) (hp : p.Prime) (k : ℕ) (M : ModuleCat.{0} ℤ) :
    LinearMap.ker (freeEval M) →ₗ[ℤ] M :=
  (exists_betaKerMap p hp k M).choose

private lemma betaKerMap_mem_TSub (p : ℕ) (hp : p.Prime) (k : ℕ) (M : ModuleCat.{0} ℤ)
    (x : LinearMap.ker (freeEval M)) : betaKerMap p hp k M x ∈ TSub p k M :=
  (exists_betaKerMap p hp k M).choose_spec.1 x

private lemma betaKerMap_pow_apply (p : ℕ) (hp : p.Prime) (k : ℕ) (M : ModuleCat.{0} ℤ)
    (x : LinearMap.ker (freeEval M)) (y : M →₀ ℤ) (hy : p ^ (k + 1) • y = x.1) :
    betaKerMap p hp k M x = p ^ k • freeEval M y :=
  (exists_betaKerMap p hp k M).choose_spec.2 x y hy

private noncomputable def betaVal (p : ℕ) (hp : p.Prime) (k : ℕ) (M : ModuleCat.{0} ℤ) :
    Ext M M 1 :=
  (LinearMap.shortExact_shortComplexKer (freeEval_surj M)).extClass.comp
    (Ext.mk₀ (ModuleCat.ofHom (betaKerMap p hp k M))) (add_zero 1)

private lemma betaVal_mem_extEnd (p : ℕ) (hp : p.Prime) (k : ℕ) :
    betaVal p hp k ∈ ExtEnd ℤ 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have h1lt : 1 < p ^ (k + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero k)
  have : NeZero (p ^ (k + 1)) := ⟨by omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  intro M N φ
  let φF : (M →₀ ℤ) →ₗ[ℤ] (N →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ φ.hom
  have hcommF : (freeEval N).comp φF = φ.hom.comp (freeEval M) := by
    ext m
    simp [freeEval, φF]
  let φK : LinearMap.ker (freeEval M) →ₗ[ℤ] LinearMap.ker (freeEval N) :=
    { toFun := fun x => ⟨φF x.1, by
        have := congrArg (fun l : (M →₀ ℤ) →ₗ[ℤ] N => l x.1) hcommF
        dsimp only [LinearMap.comp_apply] at this
        rw [LinearMap.mem_ker, this, x.2, map_zero]⟩
      map_add' := fun a b => Subtype.ext (φF.map_add a.1 b.1)
      map_smul' := fun r a => Subtype.ext (φF.map_smul r a.1) }
  let mor : (freeEval M).shortComplexKer ⟶ (freeEval N).shortComplexKer :=
    { τ₁ := ModuleCat.ofHom φK
      τ₂ := ModuleCat.ofHom φF
      τ₃ := φ
      comm₁₂ := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
      comm₂₃ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact congrArg (fun l : (M →₀ ℤ) →ₗ[ℤ] N => l x) hcommF }
  have hnat := ShortComplex.ShortExact.extClass_naturality
    (LinearMap.shortExact_shortComplexKer (freeEval_surj M))
    (LinearMap.shortExact_shortComplexKer (freeEval_surj N)) mor
  let D : LinearMap.ker (freeEval M) →ₗ[ℤ] N :=
    (betaKerMap p hp k N).comp φK - φ.hom.comp (betaKerMap p hp k M)
  have hDT : ∀ x, D x ∈ TSub p k N := fun x => by
    have h1 : betaKerMap p hp k N (φK x) ∈ TSub p k N := betaKerMap_mem_TSub p hp k N (φK x)
    have h2 : φ.hom (betaKerMap p hp k M x) ∈ TSub p k N := by
      obtain ⟨hpa, m, hm⟩ := betaKerMap_mem_TSub p hp k M x
      refine ⟨by rw [← map_nsmul φ.hom, hpa, map_zero],
        ⟨φ.hom m, by rw [← map_nsmul φ.hom, hm]⟩⟩
    exact (TSub p k N).sub_mem h1 h2
  have hDpow : ∀ (x : LinearMap.ker (freeEval M)) (y : M →₀ ℤ),
      p ^ (k + 1) • y = x.1 → D x = 0 := fun x y hy => by
    have hyN : p ^ (k + 1) • φF y = (φK x).1 := by
      change p ^ (k + 1) • φF y = φF x.1
      rw [← hy, map_nsmul φF]
    have h1 := betaKerMap_pow_apply p hp k N (φK x) (φF y) hyN
    have h2 := betaKerMap_pow_apply p hp k M x y hy
    change betaKerMap p hp k N (φK x) - φ.hom (betaKerMap p hp k M x) = 0
    rw [h1, h2, map_nsmul φ.hom]
    have hfe : freeEval N (φF y) = φ.hom (freeEval M y) :=
      congrArg (fun l : (M →₀ ℤ) →ₗ[ℤ] N => l y) hcommF
    rw [hfe, sub_self]
  -- Extend `D` to `g : (M →₀ ℤ) →ₗ[ℤ] N` via `baer_zmod_pow_free`
  let pF : AddSubgroup (M →₀ ℤ) :=
    { carrier := {z | ∃ y : M →₀ ℤ, p ^ (k + 1) • y = z}
      zero_mem' := ⟨0, nsmul_zero _⟩
      add_mem' := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ => ⟨y₁ + y₂, by rw [nsmul_add, hy₁, hy₂]⟩
      neg_mem' := fun ⟨y, hy⟩ => ⟨-y, by rw [smul_neg, hy]⟩ }
  let QF := (M →₀ ℤ) ⧸ pF
  have hQF_ann : ∀ w : QF, p ^ (k + 1) • w = 0 := fun w => by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective w
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨y, rfl⟩
  let qKHom : LinearMap.ker (freeEval M) →+ QF :=
    (QuotientAddGroup.mk' pF).comp (LinearMap.ker (freeEval M)).toAddSubgroup.subtype
  let kerK : AddSubgroup (LinearMap.ker (freeEval M)) := qKHom.ker
  let QK := LinearMap.ker (freeEval M) ⧸ kerK
  have hQK_ann : ∀ w : QK, p ^ (k + 1) • w = 0 := fun w => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    change qKHom (p ^ (k + 1) • x) = 0
    rw [qKHom.map_nsmul]
    exact hQF_ann _
  let _ : Module (ZMod (p ^ (k + 1))) QF := zmodModuleOfAnn h1lt hQF_ann
  let _ : Module (ZMod (p ^ (k + 1))) QK := zmodModuleOfAnn h1lt hQK_ann
  let ιAdd : QK →+ QF := QuotientAddGroup.lift kerK qKHom (fun _ hx => hx)
  have hι_inj : Function.Injective ιAdd := by
    refine (injective_iff_map_eq_zero ιAdd).mpr fun w hw => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective w
    exact (QuotientAddGroup.eq_zero_iff _).mpr hw
  let ιLin : QK →ₗ[ZMod (p ^ (k + 1))] QF :=
    { toFun := ιAdd
      map_add' := ιAdd.map_add
      map_smul' := fun a w => map_nsmul ιAdd a.val w }
  -- Basis of `TSub p k N` over `ZMod p`
  let _ : Module (ZMod p) (TSub p k N) :=
    zmodModuleOfAnn hp.one_lt (fun m => Subtype.ext m.2.1)
  let B := Module.Basis.ofVectorSpace (ZMod p) (TSub p k N)
  let I : Type := Module.Basis.ofVectorSpaceIndex (ZMod p) (TSub p k N)
  let u : I → N := fun i => (B i).2.2.choose
  have hu_spec : ∀ i : I, p ^ k • u i = (B i).1 := fun i => (B i).2.2.choose_spec
  have hu_ann : ∀ i : I, p ^ (k + 1) • u i = 0 := fun i => by
    rw [pow_succ, mul_nsmul, hu_spec i, (B i).2.1]
  have hσ_add : ∀ (i : I) (a b : ZMod (p ^ (k + 1))),
      (a + b).val • u i = a.val • u i + b.val • u i := fun i a b => by
    rw [ZMod.val_add, ← add_nsmul]
    exact nsmul_mod_eq (hu_ann i) (a.val + b.val)
  let σ' : (I →₀ ZMod (p ^ (k + 1))) →+ N :=
    { toFun := fun f => f.sum (fun i a => a.val • u i)
      map_zero' := by simp
      map_add' := fun f₁ f₂ =>
        Finsupp.sum_add_index (fun _ => by simp) (fun i _ a b => hσ_add i a b) }
  let liftCoordHom : ZMod p →+ ZMod (p ^ (k + 1)) :=
    { toFun := fun a => (mulPowEquiv p hp k a).1
      map_zero' := congrArg Subtype.val (map_zero (mulPowEquiv p hp k))
      map_add' := fun a b => congrArg Subtype.val (map_add (mulPowEquiv p hp k) a b) }
  let DTildeAdd : LinearMap.ker (freeEval M) →+ (I →₀ ZMod (p ^ (k + 1))) :=
    { toFun := fun x =>
        Finsupp.mapRange liftCoordHom liftCoordHom.map_zero (B.repr ⟨D x, hDT x⟩)
      map_zero' := by
        have h0 : (⟨D 0, hDT 0⟩ : TSub p k N) = 0 := Subtype.ext (map_zero D)
        rw [h0, map_zero, Finsupp.mapRange_zero]
      map_add' := fun x₁ x₂ => by
        have ha : (⟨D (x₁ + x₂), hDT (x₁ + x₂)⟩ : TSub p k N) =
            ⟨D x₁, hDT x₁⟩ + ⟨D x₂, hDT x₂⟩ := Subtype.ext (D.map_add x₁ x₂)
        rw [ha, map_add, Finsupp.mapRange_add liftCoordHom.map_add] }
  let DTildeQ : QK →+ (I →₀ ZMod (p ^ (k + 1))) :=
    QuotientAddGroup.lift kerK DTildeAdd (fun x hx => by
      have hx' : x.1 ∈ pF := (QuotientAddGroup.eq_zero_iff _).mp hx
      obtain ⟨y, hy⟩ := hx'
      have hDx : D x = 0 := hDpow x y hy
      change Finsupp.mapRange liftCoordHom liftCoordHom.map_zero (B.repr ⟨D x, hDT x⟩) = 0
      have h0 : (⟨D x, hDT x⟩ : TSub p k N) = 0 := Subtype.ext hDx
      rw [h0, map_zero, Finsupp.mapRange_zero])
  have hFree_ann : ∀ f : I →₀ ZMod (p ^ (k + 1)), p ^ (k + 1) • f = 0 := fun f =>
    Finsupp.ext fun i => by
      change (p ^ (k + 1)) • (f i) = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  let DTildeLin : QK →ₗ[ZMod (p ^ (k + 1))] (I →₀ ZMod (p ^ (k + 1))) :=
    { toFun := DTildeQ
      map_add' := DTildeQ.map_add
      map_smul' := fun a w => by
        change DTildeQ (a.val • w) = a • DTildeQ w
        rw [DTildeQ.map_nsmul]
        refine Finsupp.ext fun i => ?_
        simp only [Finsupp.smul_apply, nsmul_eq_mul, smul_eq_mul, ZMod.natCast_zmod_val] }
  obtain ⟨H, hH⟩ := (baer_zmod_pow_free p hp k I).extension_property ιLin hι_inj DTildeLin
  let gAdd : (M →₀ ℤ) →+ N := σ'.comp (H.toAddMonoidHom.comp (QuotientAddGroup.mk' pF))
  let g : (M →₀ ℤ) →ₗ[ℤ] N :=
    intCatLinearMap (A := ModuleCat.of ℤ (M →₀ ℤ)) (B := N) gAdd
  have hg_ext : ∀ x : LinearMap.ker (freeEval M), g x.1 = D x := fun x => by
    change σ' (H (QuotientAddGroup.mk x.1)) = D x
    have hιx : ιLin (QuotientAddGroup.mk x) = QuotientAddGroup.mk x.1 := rfl
    rw [← hιx, show H (ιLin (QuotientAddGroup.mk x)) = DTildeLin (QuotientAddGroup.mk x) from
      congrArg (fun l : QK →ₗ[ZMod (p ^ (k + 1))] _ => l (QuotientAddGroup.mk x)) hH]
    change (Finsupp.mapRange liftCoordHom liftCoordHom.map_zero (B.repr ⟨D x, hDT x⟩)).sum
      (fun i a => a.val • u i) = D x
    rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
    have hsum : (B.repr ⟨D x, hDT x⟩).sum (fun i a => (liftCoordHom a).val • u i) =
        ((Finsupp.linearCombination (ZMod p) (fun i : I => B i) (B.repr ⟨D x, hDT x⟩) :
          TSub p k N) : N) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
      change _ = (TSub p k N).subtype
        (∑ a ∈ (B.repr ⟨D x, hDT x⟩).support, B.repr ⟨D x, hDT x⟩ a • B a)
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hlt : p ^ k * (B.repr ⟨D x, hDT x⟩ i).val < p ^ (k + 1) := by
        rw [pow_succ]
        exact Nat.mul_lt_mul_of_pos_left (B.repr ⟨D x, hDT x⟩ i).val_lt (pow_pos hp.pos k)
      change (((p ^ k * (B.repr ⟨D x, hDT x⟩ i).val : ℕ) : ZMod (p ^ (k + 1))).val) • u i =
        (B.repr ⟨D x, hDT x⟩ i).val • (B i).1
      rw [ZMod.val_natCast_of_lt hlt, mul_nsmul, hu_spec i]
    rw [hsum, B.linearCombination_repr]
  have hD_zero : (LinearMap.shortExact_shortComplexKer (freeEval_surj M)).extClass.comp
      (Ext.mk₀ (ModuleCat.ofHom D)) (add_zero 1) = 0 := by
    have hfac : ModuleCat.ofHom D =
        (freeEval M).shortComplexKer.f ≫ ModuleCat.ofHom g := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (hg_ext x).symm
    rw [hfac, ← Ext.mk₀_comp_mk₀]
    exact (LinearMap.shortExact_shortComplexKer (freeEval_surj M)).extClass_comp_assoc
      (Ext.mk₀ (ModuleCat.ofHom g)) (h := add_zero 1)
  -- Conclude dinaturality from `hnat` and `hD_zero`
  change (Ext.mk₀ φ).comp
      ((LinearMap.shortExact_shortComplexKer (freeEval_surj N)).extClass.comp
        (Ext.mk₀ (ModuleCat.ofHom (betaKerMap p hp k N))) (add_zero 1)) (zero_add 1) =
    ((LinearMap.shortExact_shortComplexKer (freeEval_surj M)).extClass.comp
      (Ext.mk₀ (ModuleCat.ofHom (betaKerMap p hp k M))) (add_zero 1)).comp
      (Ext.mk₀ φ) (add_zero 1)
  rw [← Ext.comp_assoc (Ext.mk₀ φ)
        (LinearMap.shortExact_shortComplexKer (freeEval_surj N)).extClass
        (Ext.mk₀ (ModuleCat.ofHom (betaKerMap p hp k N))) (zero_add 1) (add_zero 1) (zero_add 1),
    ← hnat,
    Ext.comp_assoc (LinearMap.shortExact_shortComplexKer (freeEval_surj M)).extClass
        (Ext.mk₀ mor.τ₁) (Ext.mk₀ (ModuleCat.ofHom (betaKerMap p hp k N)))
        (add_zero 1) (zero_add 0) (add_zero 1),
    Ext.mk₀_comp_mk₀,
    Ext.comp_assoc (LinearMap.shortExact_shortComplexKer (freeEval_surj M)).extClass
        (Ext.mk₀ (ModuleCat.ofHom (betaKerMap p hp k M))) (Ext.mk₀ φ)
        (add_zero 1) (zero_add 0) (add_zero 1),
    Ext.mk₀_comp_mk₀]
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg, ← Ext.comp_neg, ← Ext.comp_add, ← Ext.mk₀_neg, ← Ext.mk₀_add]
  have hsub : mor.τ₁ ≫ ModuleCat.ofHom (betaKerMap p hp k N) +
      -(ModuleCat.ofHom (betaKerMap p hp k M) ≫ φ) = ModuleCat.ofHom D := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change betaKerMap p hp k N (φK x) + -(φ.hom (betaKerMap p hp k M x)) =
      betaKerMap p hp k N (φK x) - φ.hom (betaKerMap p hp k M x)
    rw [sub_eq_add_neg]
  rw [hsub]
  exact hD_zero

private noncomputable def beta (p : ℕ) (hp : p.Prime) (k : ℕ) : ExtEnd ℤ 1 :=
  ⟨betaVal p hp k, betaVal_mem_extEnd p hp k⟩

private lemma p_nsmul_beta_eq_zero (p : ℕ) (hp : p.Prime) (k : ℕ) :
    p • beta p hp k = 0 := by
  apply Subtype.ext
  funext M
  change p • betaVal p hp k M = 0
  unfold betaVal
  have hlin : p • ((LinearMap.shortExact_shortComplexKer (freeEval_surj M)).extClass.comp
      (Ext.mk₀ (ModuleCat.ofHom (betaKerMap p hp k M))) (add_zero 1)) =
      (LinearMap.shortExact_shortComplexKer (freeEval_surj M)).extClass.comp
        (Ext.mk₀ (p • ModuleCat.ofHom (betaKerMap p hp k M))) (add_zero 1) := by
    let φ : (LinearMap.ker (freeEval M) →ₗ[ℤ] M) →+ Ext M M 1 :=
      { toFun := fun f => (LinearMap.shortExact_shortComplexKer (freeEval_surj M)).extClass.comp
          (Ext.mk₀ (ModuleCat.ofHom f)) (add_zero 1)
        map_zero' := by
          have h0 : ModuleCat.ofHom (0 : LinearMap.ker (freeEval M) →ₗ[ℤ] M) = 0 := by
            apply ModuleCat.hom_ext; rfl
          rw [h0, Ext.mk₀_zero, Ext.comp_zero]
        map_add' := fun f g => by
          have hadd : ModuleCat.ofHom (f + g) = ModuleCat.ofHom f + ModuleCat.ofHom g := by
            apply ModuleCat.hom_ext; rfl
          rw [hadd, Ext.mk₀_add, Ext.comp_add] }
    have h1 := (φ.map_nsmul p (betaKerMap p hp k M)).symm
    have h2 : ModuleCat.ofHom (p • betaKerMap p hp k M) =
        p • ModuleCat.ofHom (betaKerMap p hp k M) := by
      let ψ : (LinearMap.ker (freeEval M) →ₗ[ℤ] M) →+
          (ModuleCat.of ℤ (LinearMap.ker (freeEval M)) ⟶ M) :=
        { toFun := fun f => ModuleCat.ofHom f
          map_zero' := by apply ModuleCat.hom_ext; rfl
          map_add' := fun _ _ => by apply ModuleCat.hom_ext; rfl }
      exact ψ.map_nsmul p (betaKerMap p hp k M)
    rw [← h2]
    exact h1
  rw [hlin]
  have hp0 : p • ModuleCat.ofHom (betaKerMap p hp k M) = 0 := by
    have hker0 : p • betaKerMap p hp k M = 0 := by
      apply LinearMap.ext
      intro x
      exact (betaKerMap_mem_TSub p hp k M x).1
    let ψ : (LinearMap.ker (freeEval M) →ₗ[ℤ] M) →+
        (ModuleCat.of ℤ (LinearMap.ker (freeEval M)) ⟶ M) :=
      { toFun := fun f => ModuleCat.ofHom f
        map_zero' := by apply ModuleCat.hom_ext; rfl
        map_add' := fun _ _ => by apply ModuleCat.hom_ext; rfl }
    change p • ψ (betaKerMap p hp k M) = 0
    rw [← ψ.map_nsmul, hker0, map_zero]
  rw [hp0, Ext.mk₀_zero, Ext.comp_zero]

private lemma beta_eval_zmod_pow (p : ℕ) (hp : p.Prime) (k : ℕ)
    (q : ℕ) (hq : q.Prime) (m : ℕ) :
    (beta p hp k).1 (ZModObj (q ^ (m + 1))) =
      if q = p ∧ k ≤ m then
        cycExtMap (q ^ (m + 1)) (pow_pos hq.pos _) (ZModObj (q ^ (m + 1)))
          ((q ^ m : ℕ) : ZMod (q ^ (m + 1)))
      else 0 := by
  let M := ZModObj (q ^ (m + 1))
  have hm : 0 < q ^ (m + 1) := pow_pos hq.pos _
  have : NeZero (q ^ (m + 1)) := ⟨hm.ne'⟩
  let τ₂Lin : ℤ →ₗ[ℤ] (M →₀ ℤ) :=
    LinearMap.toSpanSingleton ℤ (M →₀ ℤ) (Finsupp.single (1 : ZMod (q ^ (m + 1))) (1 : ℤ))
  let x₀ : LinearMap.ker (freeEval M) :=
    ⟨Finsupp.single (1 : ZMod (q ^ (m + 1))) ((q ^ (m + 1) : ℕ) : ℤ), by
      change freeEval M (Finsupp.single (1 : ZMod (q ^ (m + 1))) ((q ^ (m + 1) : ℕ) : ℤ)) = 0
      dsimp only [freeEval]
      rw [Finsupp.linearCombination_single]
      exact zmod_zsmul_eq_zero dvd_rfl (1 : ZMod (q ^ (m + 1)))⟩
  let τ₁Lin : ℤ →ₗ[ℤ] LinearMap.ker (freeEval M) :=
    LinearMap.toSpanSingleton ℤ (LinearMap.ker (freeEval M)) x₀
  let mor : cycSC (q ^ (m + 1)) ⟶ (freeEval M).shortComplexKer :=
    { τ₁ := ModuleCat.ofHom τ₁Lin
      τ₂ := ModuleCat.ofHom τ₂Lin
      τ₃ := 𝟙 M
      comm₁₂ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        change (r • x₀).1 = (((q ^ (m + 1) : ℕ) : ℤ) * r) •
          Finsupp.single (1 : ZMod (q ^ (m + 1))) (1 : ℤ)
        refine Finsupp.ext fun z => ?_
        simp only [Submodule.coe_smul_of_tower, x₀, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply]
        split_ifs <;> ring
      comm₂₃ := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        change freeEval M (r • Finsupp.single (1 : ZMod (q ^ (m + 1))) (1 : ℤ)) =
          (r : ZMod (q ^ (m + 1)))
        rw [(freeEval M).map_smul]
        dsimp only [freeEval]
        rw [Finsupp.linearCombination_single, one_smul, zsmul_eq_mul, mul_one] }
  have hnat := ShortComplex.ShortExact.extClass_naturality
    (cycSC_shortExact (q ^ (m + 1)) hm)
    (LinearMap.shortExact_shortComplexKer (freeEval_surj M)) mor
  change (cycSC_shortExact (q ^ (m + 1)) hm).extClass.comp (Ext.mk₀ mor.τ₁) (add_zero 1) =
    (Ext.mk₀ (𝟙 M)).comp (LinearMap.shortExact_shortComplexKer (freeEval_surj M)).extClass
      (zero_add 1) at hnat
  rw [Ext.mk₀_id_comp] at hnat
  have heval : (beta p hp k).1 M =
      cycExtMap (q ^ (m + 1)) hm M (betaKerMap p hp k M x₀) := by
    change (LinearMap.shortExact_shortComplexKer (freeEval_surj M)).extClass.comp
        (Ext.mk₀ (ModuleCat.ofHom (betaKerMap p hp k M))) (add_zero 1) = _
    rw [← hnat, Ext.comp_assoc (cycSC_shortExact (q ^ (m + 1)) hm).extClass
        (Ext.mk₀ mor.τ₁) (Ext.mk₀ (ModuleCat.ofHom (betaKerMap p hp k M)))
        (add_zero 1) (zero_add 0) (add_zero 1),
      Ext.mk₀_comp_mk₀]
    dsimp only [cycExtMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    congr 2
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change betaKerMap p hp k M (r • x₀) = r • betaKerMap p hp k M x₀
    exact (betaKerMap p hp k M).map_smul r x₀
  rw [heval]
  split_ifs with hcond
  · rcases hcond with ⟨rfl, hkm⟩
    let y : M →₀ ℤ := Finsupp.single (1 : ZMod (q ^ (m + 1))) ((q ^ (m - k) : ℕ) : ℤ)
    have hy : q ^ (k + 1) • y = x₀.1 := by
      refine Finsupp.ext fun z => ?_
      simp only [y, x₀, Finsupp.smul_apply, nsmul_eq_mul, Finsupp.single_apply]
      split_ifs
      · norm_cast
        rw [← pow_add, show k + 1 + (m - k) = m + 1 by omega]
      · simp
    rw [betaKerMap_pow_apply q hq k M x₀ y hy]
    congr 1
    dsimp only [freeEval, y]
    rw [Finsupp.linearCombination_single, zsmul_eq_mul, mul_one, nsmul_eq_mul, Int.cast_natCast,
      ← Nat.cast_mul, ← pow_add, show k + (m - k) = m by omega]
  · have hy0 : betaKerMap p hp k M x₀ = 0 := by
      obtain ⟨hpa, w, hw⟩ := betaKerMap_mem_TSub p hp k M x₀
      by_cases hqp : q = p
      · subst hqp
        have hmk : m + 1 ≤ k := by omega
        rw [← hw, nsmul_eq_mul]
        obtain ⟨d, hd⟩ := pow_dvd_pow q hmk
        rw [hd, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_mul]
      · rw [nsmul_eq_mul] at hpa
        rw [← ZMod.natCast_zmod_val (betaKerMap p hp k M x₀), ← Nat.cast_mul] at hpa
        have hd : q ^ (m + 1) ∣ p * (betaKerMap p hp k M x₀).val :=
          (ZMod.natCast_eq_zero_iff _ _).mp hpa
        have hcop : Nat.Coprime (q ^ (m + 1)) p :=
          ((hq.coprime_iff_not_dvd.mpr (fun hdvd =>
            hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd))).pow_left (m + 1))
        have hd' : q ^ (m + 1) ∣ (betaKerMap p hp k M x₀).val := hcop.dvd_of_dvd_mul_left hd
        have h0 : (((betaKerMap p hp k M x₀).val : ℕ) : ZMod (q ^ (m + 1))) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hd'
        rwa [ZMod.natCast_zmod_val] at h0
    rw [hy0, map_zero]

private noncomputable def delta (p : ℕ) (hp : p.Prime) (k : ℕ) : ExtEnd ℤ 1 :=
  beta p hp k - beta p hp (k + 1)

private lemma p_nsmul_delta_eq_zero (p : ℕ) (hp : p.Prime) (k : ℕ) :
    p • delta p hp k = 0 := by
  unfold delta
  rw [smul_sub, p_nsmul_beta_eq_zero, p_nsmul_beta_eq_zero, sub_self]

private lemma delta_eval_zmod_pow (p : ℕ) (hp : p.Prime) (k : ℕ)
    (q : ℕ) (hq : q.Prime) (m : ℕ) :
    (delta p hp k).1 (ZModObj (q ^ (m + 1))) =
      if q = p ∧ m = k then
        cycExtMap (q ^ (m + 1)) (pow_pos hq.pos _) (ZModObj (q ^ (m + 1)))
          ((q ^ m : ℕ) : ZMod (q ^ (m + 1)))
      else 0 := by
  change (beta p hp k).1 (ZModObj (q ^ (m + 1))) -
    (beta p hp (k + 1)).1 (ZModObj (q ^ (m + 1))) = _
  rw [beta_eval_zmod_pow p hp k q hq m, beta_eval_zmod_pow p hp (k + 1) q hq m]
  by_cases hqp : q = p
  · subst hqp
    by_cases hmk : m = k
    · subst hmk
      simp
    · by_cases hkm : k ≤ m
      · have hk1 : k + 1 ≤ m := by omega
        simp [hkm, hk1, hmk]
      · have hk1 : ¬ k + 1 ≤ m := by omega
        simp [hkm, hk1, hmk]
  · simp [hqp]

/-! #### Part 4: `DFinsupp ↪ ExtEnd ℤ 1` -/

private noncomputable def deltaHom (pk : {p : ℕ // p.Prime} × ℕ) :
    ZMod pk.1.1 →+ ExtEnd ℤ 1 where
  toFun a := a.val • delta pk.1.1 pk.1.2 pk.2
  map_zero' := by rw [ZMod.val_zero, zero_nsmul]
  map_add' a b := by
    have : NeZero pk.1.1 := ⟨pk.1.2.ne_zero⟩
    rw [ZMod.val_add]
    exact (nsmul_mod_eq (p_nsmul_delta_eq_zero pk.1.1 pk.1.2 pk.2) (a.val + b.val)).trans
      (add_nsmul _ a.val b.val)

private theorem part4_int_all :
    ∃ Ψ : DFinsupp (fun pk : {p : ℕ // p.Prime} × ℕ => ZMod pk.1.1) →+ ExtEnd ℤ 1,
      Function.Injective Ψ := by
  classical
  let Ψ : DFinsupp (fun pk : {p : ℕ // p.Prime} × ℕ => ZMod pk.1.1) →+ ExtEnd ℤ 1 :=
    DFinsupp.liftAddHom deltaHom
  refine ⟨Ψ, (injective_iff_map_eq_zero Ψ).mpr fun f hf => ?_⟩
  ext pk
  rcases pk with ⟨⟨p, hp⟩, k⟩
  have hev : (Ψ f).1 (ZModObj (p ^ (k + 1))) = 0 := by rw [hf]; rfl
  have hsum : (Ψ f).1 (ZModObj (p ^ (k + 1))) =
      ∑ x ∈ f.support, (deltaHom x (f x)).1 (ZModObj (p ^ (k + 1))) := by
    let ev : ExtEnd ℤ 1 →+ Ext (ZModObj (p ^ (k + 1))) (ZModObj (p ^ (k + 1))) 1 :=
      { toFun := fun α => α.1 (ZModObj (p ^ (k + 1)))
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change ev (DFinsupp.sumAddHom deltaHom f) = _
    rw [DFinsupp.sumAddHom_apply, DFinsupp.sum, map_sum]
    rfl
  rw [hsum] at hev
  have hsingle : ∑ x ∈ f.support, (deltaHom x (f x)).1 (ZModObj (p ^ (k + 1))) =
      (f (⟨p, hp⟩, k)).val •
        cycExtMap (p ^ (k + 1)) (pow_pos hp.pos _) (ZModObj (p ^ (k + 1)))
          ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) := by
    by_cases hmem : ((⟨p, hp⟩, k) : {p : ℕ // p.Prime} × ℕ) ∈ f.support
    · rw [Finset.sum_eq_single (⟨p, hp⟩, k)]
      · change (f (⟨p, hp⟩, k)).val • (delta p hp k).1 (ZModObj (p ^ (k + 1))) = _
        rw [delta_eval_zmod_pow p hp k p hp k]
        simp
      · intro x _ hne
        change (f x).val • (delta x.1.1 x.1.2 x.2).1 (ZModObj (p ^ (k + 1))) = 0
        rw [delta_eval_zmod_pow x.1.1 x.1.2 x.2 p hp k]
        have hnot : ¬ (p = x.1.1 ∧ k = x.2) := by
          rintro ⟨h1, h2⟩
          apply hne
          rcases x with ⟨⟨q, hq⟩, m⟩
          dsimp only at h1 h2
          subst h1; subst h2; rfl
        rw [if_neg hnot, smul_zero]
      · intro hnot; exact absurd hmem hnot
    · have h0 : f (⟨p, hp⟩, k) = 0 := DFinsupp.notMem_support_iff.mp hmem
      rw [h0, ZMod.val_zero, zero_nsmul]
      refine Finset.sum_eq_zero fun x hx => ?_
      change (f x).val • (delta x.1.1 x.1.2 x.2).1 (ZModObj (p ^ (k + 1))) = 0
      rw [delta_eval_zmod_pow x.1.1 x.1.2 x.2 p hp k]
      have hnot : ¬ (p = x.1.1 ∧ k = x.2) := by
        rintro ⟨h1, h2⟩
        apply hmem
        have hxEq : x = (⟨p, hp⟩, k) := by
          rcases x with ⟨⟨q, hq⟩, m⟩
          dsimp only at h1 h2
          subst h1; subst h2; rfl
        rwa [← hxEq]
      rw [if_neg hnot, smul_zero]
  rw [hsingle, ← map_nsmul] at hev
  have hz : (f (⟨p, hp⟩, k)).val • ((p ^ k : ℕ) : ZMod (p ^ (k + 1))) = 0 :=
    (cycExtEquiv (p ^ (k + 1)) (pow_pos hp.pos _)).injective (hev.trans (map_zero _).symm)
  rw [nsmul_eq_mul, ← Nat.cast_mul] at hz
  have hd : p ^ (k + 1) ∣ (f (⟨p, hp⟩, k)).val * p ^ k :=
    (ZMod.natCast_eq_zero_iff _ _).mp hz
  rw [pow_succ, mul_comm (p ^ k) p] at hd
  have hd' : p ∣ (f (⟨p, hp⟩, k)).val :=
    (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos k)).mp hd
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcast : (((f (⟨p, hp⟩, k)).val : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd'
  rwa [ZMod.natCast_zmod_val] at hcast

/-! #### Part 3: Surjectivity of `extractCoords` and `ExtEndFG ℤ 1` equivalence -/

private noncomputable def restrictExtEndFG (α : ExtEnd ℤ 1) : ExtEndFG ℤ 1 :=
  ⟨fun M => α.1 M.1, fun φ => α.2 φ⟩

private lemma delta_fg_support_finite (M : {M : ModuleCat.{0} ℤ // Module.Finite ℤ M}) :
    Set.Finite {pk : {p : ℕ // p.Prime} × ℕ | (delta pk.1.1 pk.1.2 pk.2).1 M.1 ≠ 0} := by
  classical
  obtain ⟨r, ι, _, p, e, ⟨iso⟩⟩ := fg_decomp_cyclic M
  let S : Finset ({p : ℕ // p.Prime} × ℕ) :=
    Finset.univ.image (fun i : ι => (p i, e i - 1))
  refine S.finite_toSet.subset ?_
  intro pk hpk
  by_contra hnot
  apply hpk
  change (restrictExtEndFG (delta pk.1.1 pk.1.2 pk.2)).1 M = 0
  refine extEndFG_zero_of_decomp (restrictExtEndFG (delta pk.1.1 pk.1.2 pk.2)) M r ι p e iso ?_
  intro i k he
  change (delta pk.1.1 pk.1.2 pk.2).1 (ZModObj ((p i).1 ^ (k + 1))) = 0
  rw [delta_eval_zmod_pow pk.1.1 pk.1.2 pk.2 (p i).1 (p i).2 k]
  have hne : ¬ ((p i).1 = pk.1.1 ∧ k = pk.2) := by
    rintro ⟨hp1, hk1⟩
    apply hnot
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    rcases pk with ⟨⟨q, hq⟩, m⟩
    dsimp only at hp1 hk1
    apply Prod.ext
    · exact Subtype.ext hp1
    · omega
  rw [if_neg hne]

private lemma ext_comp_finset_sum {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]
    {X Y Z : C} {a b c : ℕ} (h : a + b = c) {ι : Type*} (s : Finset ι)
    (α : Ext X Y a) (f : ι → Ext Y Z b) :
    α.comp (∑ i ∈ s, f i) h = ∑ i ∈ s, α.comp (f i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ext.comp_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Ext.comp_add, ih]

private lemma ext_finset_sum_comp {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]
    {X Y Z : C} {a b c : ℕ} (h : a + b = c) {ι : Type*} (s : Finset ι)
    (f : ι → Ext X Y a) (β : Ext Y Z b) :
    (∑ i ∈ s, f i).comp β h = ∑ i ∈ s, (f i).comp β h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ext.zero_comp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Ext.add_comp, ih]

private lemma ext_comp_nsmul {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]
    {X Y Z : C} {a b c : ℕ} (h : a + b = c) (n : ℕ) (α : Ext X Y a) (β : Ext Y Z b) :
    α.comp (n • β) h = n • α.comp β h := by
  induction n with
  | zero => simp [Ext.comp_zero]
  | succ k ih => rw [succ_nsmul, succ_nsmul, Ext.comp_add, ih]

private lemma ext_nsmul_comp {C : Type*} [Category C] [Abelian C] [HasExt.{0} C]
    {X Y Z : C} {a b c : ℕ} (h : a + b = c) (n : ℕ) (α : Ext X Y a) (β : Ext Y Z b) :
    (n • α).comp β h = n • α.comp β h := by
  induction n with
  | zero => simp [Ext.zero_comp]
  | succ k ih => rw [succ_nsmul, succ_nsmul, Ext.add_comp, ih]

private noncomputable def fromCoordsVal (d : ∀ p : {p : ℕ // p.Prime}, ℕ → ZMod p.1)
    (M : {M : ModuleCat.{0} ℤ // Module.Finite ℤ M}) : Ext M.1 M.1 1 :=
  ∑ᶠ pk : {p : ℕ // p.Prime} × ℕ, (d pk.1 pk.2).val • (delta pk.1.1 pk.1.2 pk.2).1 M.1

private lemma fromCoordsVal_mem_extEndFG (d : ∀ p : {p : ℕ // p.Prime}, ℕ → ZMod p.1) :
    fromCoordsVal d ∈ ExtEndFG ℤ 1 := by
  classical
  intro M N φ
  have hfinM : (Function.support (fun pk : {p : ℕ // p.Prime} × ℕ =>
      (d pk.1 pk.2).val • (delta pk.1.1 pk.1.2 pk.2).1 M.1)).Finite :=
    (delta_fg_support_finite M).subset (fun pk hpk h0 => hpk (by simp [h0]))
  have hfinN : (Function.support (fun pk : {p : ℕ // p.Prime} × ℕ =>
      (d pk.1 pk.2).val • (delta pk.1.1 pk.1.2 pk.2).1 N.1)).Finite :=
    (delta_fg_support_finite N).subset (fun pk hpk h0 => hpk (by simp [h0]))
  let S : Finset ({p : ℕ // p.Prime} × ℕ) := hfinM.toFinset ∪ hfinN.toFinset
  have hMsum : fromCoordsVal d M =
      ∑ pk ∈ S, (d pk.1 pk.2).val • (delta pk.1.1 pk.1.2 pk.2).1 M.1 := by
    unfold fromCoordsVal
    rw [finsum_eq_sum_of_support_subset _ (fun pk hpk =>
      Finset.mem_coe.mpr (Finset.mem_union_left _ (hfinM.mem_toFinset.mpr hpk)))]
  have hNsum : fromCoordsVal d N =
      ∑ pk ∈ S, (d pk.1 pk.2).val • (delta pk.1.1 pk.1.2 pk.2).1 N.1 := by
    unfold fromCoordsVal
    rw [finsum_eq_sum_of_support_subset _ (fun pk hpk =>
      Finset.mem_coe.mpr (Finset.mem_union_right _ (hfinN.mem_toFinset.mpr hpk)))]
  rw [hMsum, hNsum, ext_comp_finset_sum, ext_finset_sum_comp]
  refine Finset.sum_congr rfl fun pk _ => ?_
  rw [ext_comp_nsmul, ext_nsmul_comp, (delta pk.1.1 pk.1.2 pk.2).2 φ]

private lemma extractCoords_surjective : Function.Surjective extractCoords := by
  classical
  intro d
  let α : ExtEndFG ℤ 1 := ⟨fromCoordsVal d, fromCoordsVal_mem_extEndFG d⟩
  refine ⟨α, funext fun p => funext fun k => ?_⟩
  have hval : α.1 (ZModFG (p.1 ^ (k + 1)) (pow_pos p.2.pos _)) =
      (d p k).val • cycExtMap (p.1 ^ (k + 1)) (pow_pos p.2.pos _)
        (ZModObj (p.1 ^ (k + 1))) ((p.1 ^ k : ℕ) : ZMod (p.1 ^ (k + 1))) := by
    change ∑ᶠ pk : {p : ℕ // p.Prime} × ℕ,
        (d pk.1 pk.2).val • (delta pk.1.1 pk.1.2 pk.2).1 (ZModObj (p.1 ^ (k + 1))) = _
    rw [finsum_eq_single _ (p, k)]
    · rw [delta_eval_zmod_pow p.1 p.2 k p.1 p.2 k]; simp
    · intro pk hne
      rw [delta_eval_zmod_pow pk.1.1 pk.1.2 pk.2 p.1 p.2 k]
      have hnot : ¬ (p.1 = pk.1.1 ∧ k = pk.2) := by
        rintro ⟨h1, h2⟩
        apply hne
        exact Prod.ext (Subtype.ext h1.symm) h2.symm
      rw [if_neg hnot, smul_zero]
  have hcoord : cycCoord α p.1 p.2 k = ((p.1 ^ k * (d p k).val : ℕ) : ZMod (p.1 ^ (k + 1))) := by
    apply (cycExtEquiv (p.1 ^ (k + 1)) (pow_pos p.2.pos _)).injective
    have hL : (cycExtEquiv (p.1 ^ (k + 1)) (pow_pos p.2.pos _)) (cycCoord α p.1 p.2 k) =
        α.1 (ZModFG (p.1 ^ (k + 1)) (pow_pos p.2.pos _)) :=
      (cycExtEquiv (p.1 ^ (k + 1)) (pow_pos p.2.pos _)).apply_symm_apply _
    rw [hL, hval]
    change (d p k).val • cycExtMap (p.1 ^ (k + 1)) (pow_pos p.2.pos _)
        (ZModObj (p.1 ^ (k + 1))) ((p.1 ^ k : ℕ) : ZMod (p.1 ^ (k + 1))) =
      cycExtMap (p.1 ^ (k + 1)) (pow_pos p.2.pos _) (ZModObj (p.1 ^ (k + 1)))
        ((p.1 ^ k * (d p k).val : ℕ) : ZMod (p.1 ^ (k + 1)))
    rw [← map_nsmul, nsmul_eq_mul, ← Nat.cast_mul, mul_comm]
  change (mulPowEquiv p.1 p.2 k).symm ⟨cycCoord α p.1 p.2 k, extEndFG_cyc_dvd α p.1 p.2 k⟩ = d p k
  apply (mulPowEquiv p.1 p.2 k).injective
  rw [(mulPowEquiv p.1 p.2 k).apply_symm_apply]
  exact Subtype.ext hcoord

private theorem part3_int_fg :
    Nonempty (ExtEndFG ℤ 1 ≃+ (∀ p : {p : ℕ // p.Prime}, ℕ → ZMod p.1)) :=
  ⟨AddEquiv.ofBijective extractCoords ⟨extractCoords_injective, extractCoords_surjective⟩⟩

end IntExt1

private theorem full_solution :
    (∀ (R : Type) [Ring R], Nonempty (ExtEnd R 0 ≃+ Subring.center R)) ∧
    (∀ n : ℕ, 2 ≤ n → Subsingleton (ExtEnd ℤ n)) ∧
    Nonempty (ExtEndFG ℤ 1 ≃+ (∀ p : {p : ℕ // p.Prime}, ℕ → ZMod p.1)) ∧
    (∃ Ψ : DFinsupp (fun pk : {p : ℕ // p.Prime} × ℕ => ZMod pk.1.1) →+ ExtEnd ℤ 1,
      Function.Injective Ψ) ∧
    (∀ (k : Type) [Field k] (n : ℕ), 1 ≤ n → Nonempty (ExtEnd (DualNumber k) n ≃+ k)) ∧
    (∀ (k R : Type) [CommRing k] [CommRing R] [Algebra k R] (D : Derivation k R R),
      derExtClass D ∈ ExtEnd R 1) ∧
    (∀ (k : Type) [Field k], (2 : k) ≠ 0 →
      Nontrivial (Derivation k (DualNumber k) (DualNumber k)) ∧
      ∀ (D : Derivation k (DualNumber k) (DualNumber k)) (M : ModuleCat.{0} (DualNumber k)),
        derExtClass D M = 0) :=
  ⟨part1_deg0, part2_int_higher, part3_int_fg, part4_int_all,
    fun k _ n hn => part5_dual_number k n hn,
    fun k R _ _ _ D => part6_der_dinat k R D,
    fun k _ h2 => part7_der_dual_zero k h2⟩

end OMA.P_mo_203943

theorem OMA.solution : type_of% @OMA.S_mo_203943.main :=
  OMA.P_mo_203943.full_solution
