import OMAStatements.S_mo_347126
import Mathlib.RingTheory.Filtration
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.Submodule

/- Crux. For every commutative Noetherian local ring R, every ideal I of R and
every additive homomorphism g : I →+ QModZ, if there exists n : ℕ such that
for every a ∈ (IsLocalRing.maximalIdeal R)^n and every x : I we have
g (a • x) = 0, then there exists φ : ContDual R such that for every x : I,
φ.toAddMonoidHom x = g x. -/

open OMA.S_mo_347126
open IsLocalRing

private theorem dual_ext {R : Type} [CommRing R] [IsLocalRing R]
    {φ ψ : ContDual R} (h : ∀ x, φ.toAddMonoidHom x = ψ.toAddMonoidHom x) : φ = ψ := by
  cases φ
  cases ψ
  congr 1
  exact AddMonoidHom.ext h

private def dualEval {R : Type} [CommRing R] [IsLocalRing R] : ContDual R →+ QModZ where
  toFun φ := φ.toAddMonoidHom 1
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem smul_character {R : Type} [CommRing R] [IsLocalRing R]
    (r : R) (φ : ContDual R) (x : R) : (r • φ).toAddMonoidHom x = φ.toAddMonoidHom (r * x) := rfl

private theorem killed_of_pow {R : Type} [CommRing R] [IsLocalRing R]
    {φ : ContDual R} {n : ℕ} (h : ∀ x ∈ maximalIdeal R ^ n, φ.toAddMonoidHom x = 0)
    {a : R} (ha : a ∈ maximalIdeal R ^ n) : a • φ = 0 := by
  apply dual_ext
  intro x
  exact h _ (Ideal.mul_mem_right x _ ha)

private theorem extend_continuous {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (g : I →+ QModZ)
    (hg : ∃ n : ℕ, ∀ a ∈ maximalIdeal R ^ n, ∀ x : I, g (a • x) = 0) :
    ∃ φ : ContDual R, ∀ x : I, φ.toAddMonoidHom x = g x := by
  obtain ⟨n, hn⟩ := hg
  obtain ⟨k, hk⟩ := (maximalIdeal R).exists_pow_inf_eq_pow_smul I
  let J : Ideal R := maximalIdeal R ^ (k + n)
  have hAR : J ⊓ I = maximalIdeal R ^ n • (maximalIdeal R ^ k ⊓ I) := by
    simpa only [Ideal.smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel_left] using
      hk (k + n) (Nat.le_add_right k n)
  let B := J.toAddSubgroup
  let i : I →+ R := I.subtype.toAddMonoidHom
  let A := B.comap i
  have hAg : A ≤ g.ker := by
    intro x hx
    change g x = 0
    have hx' : (x : R) ∈ J ⊓ I := ⟨hx, x.property⟩
    rw [hAR] at hx'
    have hzero := Submodule.smul_induction_on
      (p := fun y => ∃ hy : y ∈ I, g ⟨y, hy⟩ = 0) hx'
      (fun a ha y hy => ⟨I.smul_mem a hy.2, hn a ha ⟨y, hy.2⟩⟩)
      (by
        rintro y z ⟨hy, hgy⟩ ⟨hz, hgz⟩
        exact ⟨I.add_mem hy hz, (g.map_add ⟨y, hy⟩ ⟨z, hz⟩).trans
          (by rw [hgy, hgz, add_zero])⟩)
    exact hzero.choose_spec
  let inc := QuotientAddGroup.map A B i le_rfl
  have hinc : Function.Injective inc := by
    apply (injective_iff_map_eq_zero' inc).mpr
    intro x
    refine ⟨?_, fun h => h.symm ▸ map_zero inc⟩
    intro hx
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective A x
    rw [QuotientAddGroup.map_mk', QuotientAddGroup.eq_zero_iff] at hx
    exact (QuotientAddGroup.eq_zero_iff y).2 hx
  obtain ⟨F, hF⟩ := (Module.Baer.of_divisible QModZ).extension_property_addMonoidHom
    inc hinc (QuotientAddGroup.lift A g hAg)
  refine ⟨⟨F.comp (QuotientAddGroup.mk' B), k + n, ?_⟩, ?_⟩
  · intro x hx
    change F ((QuotientAddGroup.mk' B) x) = 0
    rw [show (QuotientAddGroup.mk' B) x = 0 from (QuotientAddGroup.eq_zero_iff x).2 hx, map_zero]
  · intro x
    exact DFunLike.congr_fun hF ((QuotientAddGroup.mk' A) x)

private theorem dual_injective (R : Type) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : Module.Injective R (ContDual R) := by
  classical
  apply Module.Baer.injective
  intro I f
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (⊤ : Submodule R I)
  choose e he using fun x : I => (f x).continuous
  let n := s.sup e
  have hann : ∀ a ∈ maximalIdeal R ^ n, ∀ x : I, a • f x = 0 := by
    intro a ha x
    let l : I →ₗ[R] ContDual R := a • f
    have hker : (⊤ : Submodule R I) ≤ l.ker := by
      rw [← hs]
      apply Submodule.span_le.mpr
      intro y hy
      apply killed_of_pow (he y)
      exact Ideal.pow_le_pow_right (Finset.le_sup (f := e) hy) ha
    exact hker (Submodule.mem_top : x ∈ (⊤ : Submodule R I))
  obtain ⟨φ, hφ⟩ := extend_continuous I (dualEval.comp f.toAddMonoidHom) ⟨n, by
    intro a ha x
    change (f (a • x)).toAddMonoidHom 1 = 0
    rw [map_smul, hann a ha x]
    rfl⟩
  refine ⟨(LinearMap.id : R →ₗ[R] R).smulRight φ, ?_⟩
  intro x hx
  apply dual_ext
  intro r
  change (x • φ).toAddMonoidHom r = (f ⟨x, hx⟩).toAddMonoidHom r
  rw [smul_character, mul_comm]
  change φ.toAddMonoidHom (↑(r • (⟨x, hx⟩ : I)) : R) = _
  rw [hφ]
  change (f (r • (⟨x, hx⟩ : I))).toAddMonoidHom 1 = _
  rw [map_smul, smul_character, mul_one]

private theorem dual_socle {R : Type} [CommRing R] [IsLocalRing R]
    (φ : ContDual R) (hφ : φ ≠ 0) :
    ∃ r : R, r • φ ≠ 0 ∧ ∀ m ∈ maximalIdeal R, m • (r • φ) = 0 := by
  classical
  have hn := Nat.find_spec φ.continuous
  cases h : Nat.find φ.continuous with
  | zero =>
    exfalso
    apply hφ
    apply dual_ext
    intro x
    exact hn x (by simp [h])
  | succ n =>
    have hfail : ¬ ∀ x ∈ maximalIdeal R ^ n, φ.toAddMonoidHom x = 0 := by
      intro hn'
      have hle := Nat.find_min' φ.continuous hn'
      omega
    push_neg at hfail
    obtain ⟨r, hr, hne⟩ := hfail
    refine ⟨r, ?_, ?_⟩
    · intro heq
      apply hne
      have heval := congrArg (fun ψ : ContDual R => ψ.toAddMonoidHom 1) heq
      change (r • φ).toAddMonoidHom 1 = 0 at heval
      simpa only [smul_character, mul_one] using heval
    · intro m hm
      rw [← mul_smul]
      apply killed_of_pow hn
      rw [h, pow_succ, mul_comm m r]
      exact Ideal.mul_mem_mul hr hm

private def zmodChar (n : ℕ) (z : QModZ) (hz : n • z = 0) : ZMod n →+ QModZ :=
  ZMod.lift n ⟨{ toFun := fun a : ℤ => a • z
                 map_zero' := zero_zsmul z
                 map_add' := fun a b => add_zsmul z a b }, by exact_mod_cast hz⟩

private theorem zmodChar_intCast (n : ℕ) (z : QModZ) (hz : n • z = 0) (a : ℤ) :
    zmodChar n z hz (a : ZMod n) = a • z := by
  unfold zmodChar
  rw [ZMod.lift_coe]
  rfl

private theorem zmodChar_one (n : ℕ) (z : QModZ) (hz : n • z = 0) :
    zmodChar n z hz 1 = z := by
  simpa only [Int.cast_one, one_zsmul] using zmodChar_intCast n z hz 1

private def torsionSubgroup (n : ℕ) : AddSubgroup QModZ := (nsmulAddMonoidHom n).ker

private noncomputable def zmodTorsionEquiv (n : ℕ) (hn : 0 < n) :
    ZMod n ≃+ torsionSubgroup n := by
  let w : QModZ := (↑((1 : ℚ) / n) : AddCircle (1 : ℚ))
  letI : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩
  have hw : addOrderOf w = n := AddCircle.addOrderOf_period_div hn
  have hw₀ : n • w = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (hw ▸ dvd_refl n)
  let f := zmodChar n w hw₀
  have hf (a : ZMod n) : f a ∈ torsionSubgroup n := by
    change n • f a = 0
    rw [← map_nsmul f, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  refine AddEquiv.ofBijective (f.codRestrict (torsionSubgroup n) hf) ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero' _).2
    intro a
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    refine ⟨?_, fun h => h.symm ▸ map_zero _⟩
    intro hk
    have hkw : k • w = 0 := (zmodChar_intCast n w hw₀ k).symm.trans
      (congrArg Subtype.val hk)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd k n).2 (hw ▸ addOrderOf_dvd_iff_zsmul_eq_zero.mpr hkw)
  · intro z
    have hz : n • (z : QModZ) = 0 := z.property
    obtain ⟨m, _, hm⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) hn).mp hz
    refine ⟨(m : ZMod n), Subtype.ext ?_⟩
    change f (m : ZMod n) = (z : QModZ)
    rw [← Int.cast_natCast, zmodChar_intCast, natCast_zsmul]
    change m • (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))) (1 / n) = ↑z
    rw [← map_nsmul (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))), nsmul_eq_mul]
    convert hm using 2
    rw [mul_one, div_eq_mul_inv, div_eq_mul_inv, one_mul]
    rfl

private theorem finite_field_dual (K : Type) [Field K] [Finite K] :
    ∃ ψ : K →+ QModZ, Function.Bijective (fun a : K => ψ.comp (AddMonoidHom.mulLeft a)) := by
  classical
  let p := ringChar K
  letI : NeZero p := ⟨CharP.ringChar_ne_zero_of_finite K⟩
  letI : CharP K p := ringChar.charP K
  letI : Fact p.Prime := CharP.char_is_prime_of_pos K p
  letI : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
  letI : Module.Finite (ZMod p) K := Module.Finite.of_finite
  let t := zmodTorsionEquiv p (Nat.pos_of_ne_zero (NeZero.ne p))
  let j : ZMod p →+ QModZ := (torsionSubgroup p).subtype.comp t.toAddMonoidHom
  have hj : Function.Injective j := Subtype.val_injective.comp t.injective
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one (ZMod p) (one_ne_zero : (1 : K) ≠ 0)
  let pairing (a : K) : Module.Dual (ZMod p) K := l.comp (LinearMap.mul (ZMod p) K a)
  have hinj : Function.Injective pairing := by
    intro a b hab
    by_contra hne
    have hval := DFunLike.congr_fun hab (a - b)⁻¹
    change l (a * (a - b)⁻¹) = l (b * (a - b)⁻¹) at hval
    have hh : l ((a - b) * (a - b)⁻¹) = 0 := by rw [sub_mul, map_sub, hval, sub_self]
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr hne), hl] at hh
    exact one_ne_zero hh
  let b := Module.Free.chooseBasis (ZMod p) K
  let e := b.dualBasis.equiv b (Equiv.refl _)
  have hsurj : Function.Surjective pairing := by
    intro d
    obtain ⟨a, ha⟩ := Finite.surjective_of_injective (e.injective.comp hinj) (e d)
    exact ⟨a, e.injective ha⟩
  refine ⟨j.comp l.toAddMonoidHom, ?_, ?_⟩
  · intro a b hab
    apply hinj
    ext x
    exact hj (DFunLike.congr_fun hab x)
  · intro g
    have hg (x : K) : g x ∈ torsionSubgroup p := by
      change p • g x = 0
      rw [← map_nsmul g, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul, map_zero]
    let d := (t.symm.toAddMonoidHom.comp (g.codRestrict (torsionSubgroup p) hg)).toZModLinearMap p
    obtain ⟨a, ha⟩ := hsurj d
    refine ⟨a, AddMonoidHom.ext fun x => ?_⟩
    have hx : l (a * x) = t.symm ⟨g x, hg x⟩ := DFunLike.congr_fun ha x
    change (t (l (a * x)) : QModZ) = g x
    rw [hx, AddEquiv.apply_symm_apply]

private theorem dual_essential (R : Type) [CommRing R] [IsLocalRing R]
    [Finite (ResidueField R)] :
    ∃ ι : ResidueField R →ₗ[R] ContDual R, Function.Injective ι ∧
      ∀ N : Submodule R (ContDual R), N ≠ ⊥ → (N ⊓ LinearMap.range ι) ≠ ⊥ := by
  obtain ⟨ψ, hψinj, hψsurj⟩ := finite_field_dual (ResidueField R)
  let ι : ResidueField R →ₗ[R] ContDual R :=
    { toFun := fun a => ⟨(ψ.comp (AddMonoidHom.mulLeft a)).comp (residue R).toAddMonoidHom,
        ⟨1, fun x hx => by
          change ψ (a * residue R x) = 0
          rw [(residue_eq_zero_iff x).2 (by simpa only [pow_one] using hx), mul_zero, map_zero]⟩⟩
      map_add' := by
        intro a b
        apply dual_ext
        intro x
        change ψ ((a + b) * residue R x) = ψ (a * residue R x) + ψ (b * residue R x)
        rw [add_mul, map_add]
      map_smul' := by
        intro r a
        apply dual_ext
        intro x
        change ψ ((r • a) * residue R x) = ψ (a * residue R (r * x))
        rw [Algebra.smul_def, map_mul (residue R)]
        change ψ ((residue R r * a) * residue R x) = ψ (a * (residue R r * residue R x))
        rw [mul_comm (residue R r) a, mul_assoc] }
  refine ⟨ι, ?_, ?_⟩
  · intro a b hab
    apply hψinj (a₁ := a) (a₂ := b)
    ext y
    obtain ⟨x, rfl⟩ := residue_surjective (R := R) y
    exact congrArg (fun φ : ContDual R => φ.toAddMonoidHom x) hab
  · intro N hN
    obtain ⟨φ, hφN, hφ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
    obtain ⟨r, hr, hkill⟩ := dual_socle φ hφ
    let χ₀ := (r • φ).toAddMonoidHom
    have hχ : (maximalIdeal R).toAddSubgroup ≤ χ₀.ker := by
      intro m hm
      have he := congrArg (fun f : ContDual R => f.toAddMonoidHom 1) (hkill m hm)
      change (m • (r • φ)).toAddMonoidHom 1 = 0 at he
      change (r • φ).toAddMonoidHom m = 0
      simpa only [smul_character, mul_one] using he
    let χ : ResidueField R →+ QModZ := QuotientAddGroup.lift (maximalIdeal R).toAddSubgroup χ₀ hχ
    obtain ⟨a, ha⟩ := hψsurj χ
    have hι : ι a = r • φ := dual_ext fun x => DFunLike.congr_fun ha (residue R x)
    intro heq
    have hmem : r • φ ∈ N ⊓ LinearMap.range ι := ⟨N.smul_mem r hφN, ⟨a, hι⟩⟩
    rw [heq, Submodule.mem_bot] at hmem
    exact hr hmem

section PrimeLocalization

variable (p : ℕ) [Fact p.Prime]

private theorem prime_span : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp Fact.out)

local instance : (Ideal.span {(p : ℤ)}).IsPrime := prime_span p

variable (S : Type) [CommRing S] [Algebra ℤ S] [IsLocalRing S]
  [IsLocalization.AtPrime S (Ideal.span {(p : ℤ)})]

private theorem local_max_pow (n : ℕ) : maximalIdeal S ^ n = Ideal.span {((p : S) ^ n)} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {(p : ℤ)}) S,
    Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_pow]

private theorem primeCompl_unit_zmod (n : ℕ) (y : (Ideal.span {(p : ℤ)}).primeCompl) :
    IsUnit ((Int.castRingHom (ZMod (p ^ n))) (y : ℤ)) := by
  have hy : ¬ (p : ℤ) ∣ (y : ℤ) := by
    simpa only [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton] using y.property
  have hcop := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 (mt Int.natCast_dvd.mpr hy)
  have hcop' : IsCoprime ((p ^ n : ℕ) : ℤ) (y : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
    exact hcop.pow_left n
  have ⟨a, b, hab⟩ := hcop'.map (Int.castRingHom (ZMod (p ^ n)))
  rw [map_natCast, ZMod.natCast_self, mul_zero, zero_add] at hab
  exact IsUnit.of_mul_eq_one b (by simpa only [mul_comm] using hab)

private noncomputable def local_mod (n : ℕ) : S →+* ZMod (p ^ n) :=
  IsLocalization.lift (primeCompl_unit_zmod p n)

private theorem local_mod_eq_zero (n : ℕ) (x : S) :
    local_mod p S n x = 0 ↔ x ∈ maximalIdeal S ^ n := by
  let f := local_mod p S n
  change f x = 0 ↔ x ∈ maximalIdeal S ^ n
  rw [local_max_pow p S n, Ideal.mem_span_singleton]
  constructor
  · intro hx
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (Ideal.span {(p : ℤ)}).primeCompl x
    have hab' : x * ((b : ℤ) : S) = (a : S) := by simpa only [eq_intCast] using hab
    have ha : (a : ZMod (p ^ n)) = 0 := by
      simpa only [map_mul, hx, zero_mul, map_intCast] using (congrArg f hab').symm
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd a (p ^ n)).mp ha
    have hdvdS : ((p ^ n : ℕ) : S) ∣ (a : S) := by
      have h := map_dvd (Int.castRingHom S) hdvd
      change (((p ^ n : ℕ) : ℤ) : S) ∣ (a : S) at h
      simpa only [Int.cast_natCast] using h
    rw [← hab', Nat.cast_pow] at hdvdS
    have hb : IsUnit (((b : ℤ) : S)) := by
      simpa only [eq_intCast] using IsLocalization.map_units S b
    exact hb.dvd_mul_right.mp hdvdS
  · rintro ⟨y, rfl⟩
    rw [map_mul f, ← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_mul]

private theorem local_eval (p : ℕ) [Fact p.Prime] (S : Type)
    [CommRing S] [Algebra ℤ S] [IsLocalRing S] [IsLocalization.AtPrime S (Ideal.span {(p : ℤ)})] :
    Function.Injective (dualEval (R := S)) ∧
      ∀ z : QModZ, (∃ φ : ContDual S, dualEval φ = z) ↔ ∃ n : ℕ, (p ^ n) • z = 0 := by
  constructor
  · apply (injective_iff_map_eq_zero' _).2
    intro φ
    refine ⟨?_, fun h => h.symm ▸ map_zero dualEval⟩
    intro hφ
    apply dual_ext
    intro x
    obtain ⟨n, hn⟩ := φ.continuous
    let f := local_mod p S n
    obtain ⟨a, ha⟩ := ZMod.intCast_surjective (f x)
    have hsub : x - (a : S) ∈ maximalIdeal S ^ n := by
      apply (local_mod_eq_zero p S n _).mp
      change f (x - (a : S)) = 0
      rw [map_sub, map_intCast, ha, sub_self]
    have hx := hn _ hsub
    rw [map_sub] at hx
    change φ.toAddMonoidHom 1 = 0 at hφ
    change φ.toAddMonoidHom x = 0
    calc
      _ = φ.toAddMonoidHom (a : S) := sub_eq_zero.mp hx
      _ = 0 := by
        simpa only [zsmul_one, hφ, zsmul_zero] using map_zsmul φ.toAddMonoidHom a (1 : S)
  · intro z
    constructor
    · rintro ⟨φ, rfl⟩
      obtain ⟨n, hn⟩ := φ.continuous
      have hp : (p : S) ^ n ∈ maximalIdeal S ^ n := by
        rw [local_max_pow p S n]
        exact Ideal.subset_span (Set.mem_singleton _)
      refine ⟨n, ?_⟩
      change (p ^ n) • φ.toAddMonoidHom 1 = 0
      simpa only [nsmul_one, Nat.cast_pow, hn _ hp] using
        (map_nsmul φ.toAddMonoidHom (p ^ n) (1 : S)).symm
    · rintro ⟨n, hn⟩
      let f := local_mod p S n
      refine ⟨⟨(zmodChar (p ^ n) z hn).comp f.toAddMonoidHom, ⟨n, ?_⟩⟩, ?_⟩
      · intro x hx
        change zmodChar (p ^ n) z hn (f x) = 0
        rw [(local_mod_eq_zero p S n x).mpr hx, map_zero]
      · change zmodChar (p ^ n) z hn (f 1) = z
        rw [map_one, zmodChar_one]

end PrimeLocalization

theorem OMA.solution : type_of% @OMA.S_mo_347126.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _ _
    exact ⟨dual_injective R, dual_socle⟩
  · intro R _ _ _ _
    exact ⟨dual_injective R, dual_essential R⟩
  · intro R _ _
    have hsemi : ∀ (σ : R ≃+* R) (r : R) (φ : ContDual R),
        ContDual.autAction σ (r • φ) = σ r • ContDual.autAction σ φ := by
      intro σ r φ
      apply dual_ext
      intro x
      change φ.toAddMonoidHom (r * σ.symm x) = φ.toAddMonoidHom (σ.symm (σ r * x))
      rw [map_mul σ.symm, RingEquiv.symm_apply_apply]
    refine ⟨fun φ => dual_ext (fun _ => rfl), fun σ τ φ => dual_ext (fun _ => rfl),
      fun σ φ ψ => dual_ext (fun _ => rfl), hsemi, ?_⟩
    intro σ φ hφ m hm
    have hm' : σ.symm m ∈ maximalIdeal R := by
      rw [mem_maximalIdeal] at hm ⊢
      intro hu
      have hunit : IsUnit (σ (σ.symm m)) := hu.map σ.toRingHom
      exact hm (σ.apply_symm_apply m ▸ hunit)
    have hz : ContDual.autAction σ (0 : ContDual R) = 0 := dual_ext (fun _ => rfl)
    rw [← σ.apply_symm_apply m, ← hsemi, hφ _ hm', hz]
  · intro p hp
    let I : Ideal ℤ := Ideal.span {(p : ℤ)}
    letI : I.IsPrime := prime_span p
    let S := Localization.AtPrime I
    have hM : I.primeCompl ≤ nonZeroDivisors ℤ := by
      intro x hx
      apply mem_nonZeroDivisors_iff_ne_zero.mpr
      intro h
      exact (Ideal.mem_primeCompl_iff.mp hx) (h.symm ▸ I.zero_mem)
    letI : CharZero S := charZero_of_injective_algebraMap (IsLocalization.injective S hM)
    letI : IsNoetherianRing S := IsLocalization.isNoetherianRing I.primeCompl S inferInstance
    have hp_res : (p : ResidueField S) = 0 := by
      rw [← map_natCast (residue S), residue_eq_zero_iff, ← pow_one (maximalIdeal S), local_max_pow p S 1,
        pow_one]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hnosplit : IsEmpty (ResidueField S →+* S) := ⟨fun f =>
      (Nat.cast_ne_zero.mpr hp.out.ne_zero) ((map_natCast f p).symm.trans (by rw [hp_res, map_zero]))⟩
    let f := local_mod p S 1
    let ρ : ResidueField S →+* ZMod (p ^ 1) := Ideal.Quotient.lift _ f (fun x hx =>
      (local_mod_eq_zero p S 1 x).mpr (by simpa only [pow_one] using hx))
    letI : Fact (Nat.Prime (p ^ 1)) := ⟨by simpa only [pow_one] using hp.out⟩
    letI : Finite (ResidueField S) := Finite.of_injective ρ ρ.injective
    obtain ⟨heval, himage⟩ := local_eval p S
    exact ⟨inferInstance, hnosplit, dual_injective S, dual_essential S,
      dualEval, fun _ => rfl, heval, himage⟩
