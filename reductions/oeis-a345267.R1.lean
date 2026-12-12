import OMAStatements.S_oeis_a345267

-- Reduction oeis-a345267.R1
-- Credit: @Aranduil

/-!
# A finite prime-ideal test at each irregular prime

Let K = ℚ(ζ_p), let F be its maximal real subfield, and let B be the
Minkowski bound of F. A class of order p has a representative I of norm
at most B. Extension followed by ideal norm raises the class to its square.
In particular, at odd p there can be an obstruction only if p divides the
class number of K. Factor the extension of I into prime ideals P. Pair each
factor with its complex conjugate. If every such product has a principal
power of exponent prime to p, the square of the extended ideal does too.
Taking the ideal norm contradicts order p.

For a nonprincipal factor, ζ_p retains exact order p in the residue field.
A stable factor has norm q², q ≤ B and p | q+1, because complex conjugation
must act as the middle power of Frobenius. For two distinct conjugate
factors, each has norm at most B and the residue degree is odd. This uses
generation of the residue field by ζ_p. At p = 7 a separate Minkowski
argument in K rules out all nonprincipal factors.

The rank-one argument at two is adapted from the project's
KummerVandiver.kummer_vandiver.R1 and the torsion identity uses the
KummerCriterion argument in its merged H1 proof (Apache-2.0).
-/

namespace OMA.R_oeis_a345267_R1
open NumberField NumberField.IsCMField Algebra
open scoped NumberField nonZeroDivisors
open UniqueFactorizationMonoid

section Product
variable {R : Type} [CommRing R] {p : ℕ}

lemma factors_annihilate (hp : p.Prime) {f : Ideal R →* Ideal R} {s : Multiset (Ideal R)}
    (h : ∀ P ∈ s, ∃ d : ℕ, ¬p ∣ d ∧ (f P ^ d).IsPrincipal) :
    ∃ d : ℕ, ¬p ∣ d ∧ (f s.prod ^ d).IsPrincipal := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨1, hp.not_dvd_one, ?_⟩
    rw [Multiset.prod_zero, map_one, pow_one]
    exact Ideal.mem_isPrincipalSubmonoid_iff.mp (Ideal.isPrincipalSubmonoid R).one_mem
  | @cons a s ih =>
    obtain ⟨d,hd,hda⟩ := h a (Multiset.mem_cons_self _ _)
    obtain ⟨e,he,hes⟩ := ih (fun P hP => h P (Multiset.mem_cons_of_mem hP))
    refine ⟨d * e, ?_, ?_⟩
    · exact fun hmul => (hp.dvd_mul.mp hmul).elim hd he
    rw [Multiset.prod_cons, map_mul, mul_pow, pow_mul, mul_comm d e, pow_mul]
    exact Ideal.mem_isPrincipalSubmonoid_iff.mp
      ((Ideal.isPrincipalSubmonoid R).mul_mem
        ((Ideal.isPrincipalSubmonoid R).pow_mem (Ideal.mem_isPrincipalSubmonoid_iff.mpr hda) e)
        ((Ideal.isPrincipalSubmonoid R).pow_mem (Ideal.mem_isPrincipalSubmonoid_iff.mpr hes) d))

end Product

section CM
variable (K : Type) [Field K] [NumberField K] [IsCMField K]

lemma deg_two : Module.finrank (𝓞 (maximalRealSubfield K)) (𝓞 K) = 2 := by
  rw [← IsFractionRing.finrank_eq (𝓞 (maximalRealSubfield K)) (maximalRealSubfield K) (𝓞 K) K]
  exact IsQuadraticExtension.finrank_eq_two _ _

set_option maxHeartbeats 600000 in
lemma conj_extended (I : Ideal (𝓞 (maximalRealSubfield K))) : (I.map (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K))).map (ringOfIntegersComplexConj K) = I.map (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) := by
  change (I.map (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K))).map (ringOfIntegersComplexConj K).toRingEquiv.toRingHom = _
  rw [Ideal.map_map]
  have hc : ((ringOfIntegersComplexConj K).toRingEquiv.toRingHom).comp (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) = (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) := by
    apply RingHom.ext
    intro x
    exact (ringOfIntegersComplexConj K).commutes x
  rw [hc]

lemma same_norm (P : Ideal (𝓞 K)) : Ideal.absNorm (P.map (ringOfIntegersComplexConj K)) = Ideal.absNorm P := by
  rw [← Ideal.absNorm_relNorm (𝓞 (maximalRealSubfield K)) (𝓞 K), Ideal.relNorm_map_algEquiv,
    Ideal.absNorm_relNorm]

lemma two_norm_bounds (I : (Ideal (𝓞 (maximalRealSubfield K)))⁰) (P : Ideal (𝓞 K)) (hp : P.IsPrime)
    (hi : (I : Ideal (𝓞 (maximalRealSubfield K))).map (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) ≤ P) :
    Ideal.absNorm P ≤ Ideal.absNorm I.val ^ 2 ∧
    (P.map (ringOfIntegersComplexConj K) ≠ P → Ideal.absNorm P ≤ Ideal.absNorm I.val) := by
  have hn := Ideal.absNorm_pos_of_nonZeroDivisors I
  have he := Ideal.absNorm_algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K) I.val
  rw [deg_two] at he
  have hP : P ≠ ⊥ := by
    intro hz
    rw [hz, le_bot_iff, Ideal.map_eq_bot_iff_of_injective
      (FaithfulSMul.algebraMap_injective (𝓞 (maximalRealSubfield K)) (𝓞 K))] at hi
    exact nonZeroDivisors.coe_ne_zero I hi
  refine ⟨?_, ?_⟩
  · apply Nat.le_of_dvd (pow_pos hn _)
    rw [← he]
    exact Ideal.absNorm_dvd_absNorm_of_le hi
  · intro hne
    have hc : I.val.map (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) ≤ P.map (ringOfIntegersComplexConj K) := by
      rw [← conj_extended K I.val]
      exact Ideal.map_mono hi
    have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP hp
    have hc0 : P.map (ringOfIntegersComplexConj K) ≠ ⊥ := (Ideal.map_eq_bot_iff_of_injective (ringOfIntegersComplexConj K).injective).not.mpr hP
    have : (P.map (ringOfIntegersComplexConj K)).IsMaximal :=
      Ring.DimensionLEOne.maximalOfPrime hc0 (Ideal.map_isPrime_of_equiv (ringOfIntegersComplexConj K))
    have hle : I.val.map (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)) ≤ (P.map (ringOfIntegersComplexConj K)) * P := by
      rw [Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.mp
        (Ideal.isCoprime_of_isMaximal hne))]
      exact le_inf hc hi
    have hd := Ideal.absNorm_dvd_absNorm_of_le hle
    rw [he, map_mul, same_norm K P, ← sq] at hd
    have he2 := Nat.le_of_dvd (pow_pos hn _) hd
    nlinarith

lemma transfer (I : (Ideal (𝓞 (maximalRealSubfield K)))⁰) (d : ℕ)
    (h : ((I.val.map (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K)))^d).IsPrincipal) : ClassGroup.mk0 I ^ (2*d) = 1 := by
  have hh : (I.val^(2*d)).IsPrincipal := by
    rw [pow_mul, ← deg_two K, ← Ideal.relNorm_algebraMap (𝓞 K), ← map_pow]
    obtain ⟨a,ha⟩ := h.principal
    rw [ha, Ideal.relNorm_singleton]
    infer_instance
  rw [← map_pow]
  exact (ClassGroup.mk0_eq_one_iff (I ^ (2*d)).property).mpr hh
end CM

/-- An involution inverting an element of order greater than two in a finite
field is the q-th power map, where the ambient field has q² elements. -/
lemma square_norm {p : ℕ} (hp : 2 < p) (L : Type) [Field L] [Fintype L]
    (e : L ≃+* L) (he : ∀ x, e (e x) = x)
    (u : L) (hu : orderOf u = p) (heu : e u * u = 1) :
    ∃ q : ℕ, Fintype.card L = q ^ 2 ∧ p ∣ q + 1 := by
  let l := ringChar L
  have : Fact l.Prime := ⟨CharP.char_is_prime L _⟩
  let : Algebra (ZMod l) L := ZMod.algebra _ _
  let σ : L ≃ₐ[ZMod l] L :=
    { e with commutes' := fun x =>
        DFunLike.congr_fun (RingHom.ext_zmod
          (e.toRingHom.comp (algebraMap (ZMod l) L)) (algebraMap (ZMod l) L)) x }
  have hs : σ ^ 2 = 1 := by
    rw [sq]
    ext x
    exact he x
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod l) L
  obtain ⟨s,hs'⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod l) L).2 σ
  change φ ^ (s : ℕ) = σ at hs'
  have hn : Module.finrank (ZMod l) L ∣ s.val * 2 := by
    have hdiv : orderOf φ ∣ s.val * 2 := by
      rw [orderOf_dvd_iff_pow_eq_one, pow_mul]
      exact (congrArg (· ^ 2) hs').trans hs
    rw [show orderOf φ = Module.finrank (ZMod l) L from
      FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (ZMod l) L] at hdiv
    exact hdiv
  have hs0 : s.val ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at hs'
    have hwu : u ^ 2 = 1 := by
      have hsu : e u = u := DFunLike.congr_fun hs'.symm u
      rw [sq, ← heu, hsu]
    have hduc := orderOf_dvd_iff_pow_eq_one.mpr hwu
    rw [hu] at hduc
    exact hp.not_ge (Nat.le_of_dvd (by decide) hduc)
  have heq : Module.finrank (ZMod l) L = s.val * 2 := by
    obtain ⟨t,ht⟩ := hn
    have := s.isLt
    have h1 : t = 1 := by
      by_contra ht1
      rcases lt_or_gt_of_ne ht1 with h | h
      · have : t = 0 := by omega
        rw [this, mul_zero] at ht
        omega
      · nlinarith
    rwa [h1, mul_one, eq_comm] at ht
  refine ⟨Fintype.card (ZMod l) ^ s.val, ?_, ?_⟩
  · rw [Module.card_eq_pow_finrank (K := ZMod l) (V := L), ← pow_mul]
    exact congrArg (fun n => Fintype.card (ZMod l) ^ n) heq
  · have hh : u ^ (Fintype.card (ZMod l) ^ s.val) = e u := by
      have hu' := DFunLike.congr_fun hs' u
      dsimp [φ] at hu'
      rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at hu'
      exact hu'
    rw [← hu, orderOf_dvd_iff_pow_eq_one, pow_succ, hh, heu]

/-- If the residue degree is even, the middle power of Frobenius is a
nonidentity automorphism. It either fixes the primitive root (impossible,
since that root generates the residue field) or sends it to the inverse. -/
lemma middle_frobenius {p : ℕ} (hp : p.Prime) (L : Type) [Field L] [Fintype L]
    (u : L) (hu : orderOf u = p)
    (hfix : ∀ σ : L ≃+* L, σ u = u → ∀ x, σ x = x)
    (hinv : ∀ σ : L ≃+* L, σ u * u ≠ 1) :
    ∃ l f : ℕ, l.Prime ∧ Odd f ∧ Fintype.card L = l ^ f := by
  let l := ringChar L
  have hl : Fact l.Prime := ⟨CharP.char_is_prime L _⟩
  let : Algebra (ZMod l) L := ZMod.algebra _ _
  let f := Module.finrank (ZMod l) L
  have hcard : Fintype.card L = l ^ f := by
    rw [Module.card_eq_pow_finrank (K := ZMod l) (V := L), ZMod.card]
  refine ⟨l,f,hl.out,?_,hcard⟩
  by_contra h
  obtain ⟨s,hs⟩ := Nat.not_odd_iff_even.mp h
  have hs0 : 0 < s := by
    have hf : 0 < f := Module.finrank_pos
    omega
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod l) L
  let σ := φ ^ s
  have apply_σ (x : L) : σ x = x ^ (l ^ s) := by
    dsimp [σ, φ]
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
  have hne : σ u ≠ u := by
    intro he
    have hsσ : σ = 1 := by
      ext x
      exact hfix σ.toRingEquiv he x
    have hd : orderOf φ ∣ s := orderOf_dvd_iff_pow_eq_one.mpr hsσ
    rw [show orderOf φ = f from FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic _ _] at hd
    have := Nat.le_of_dvd hs0 hd
    omega
  have hnu : u ≠ 0 := by
    intro hu0
    rw [hu0, map_zero] at hne
    exact hne rfl
  have hdiv := orderOf_dvd_iff_pow_eq_one.mpr (FiniteField.pow_card_sub_one_eq_one u hnu)
  rw [hu,hcard,hs,pow_add] at hdiv
  have hpos : 0 < l^s := pow_pos hl.out.pos _
  have heq : l^s * l^s - 1 = (l^s - 1) * (l^s + 1) := by
    generalize l^s = b at hpos ⊢
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [ha, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [heq] at hdiv
  rcases hp.dvd_mul.mp hdiv with h1 | h2
  · apply hne
    rw [apply_σ, ← Nat.sub_one_add_one hpos.ne', pow_succ,
      orderOf_dvd_iff_pow_eq_one.mp (hu.symm ▸ h1 : orderOf u ∣ l^s - 1), one_mul]
  · apply hinv σ.toRingEquiv
    change σ u * u = 1
    rw [apply_σ, ← pow_succ, ← orderOf_dvd_iff_pow_eq_one, hu]
    exact h2

lemma quotient_root {p : ℕ} [hpr : Fact p.Prime] (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (P : Ideal (𝓞 K)) (hP : P.IsPrime)
    (hprincipal : ¬P.IsPrincipal) :
    orderOf (Ideal.Quotient.mk P (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger) = p := by
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let u := Ideal.Quotient.mk P hζ.toInteger
  have hu : u^p = 1 := by
    dsimp [u]
    rw [← map_pow, hζ.toInteger_isPrimitiveRoot.pow_eq_one, map_one]
  have ho : orderOf u = p := by
    rcases (Nat.dvd_prime hpr.out).mp (orderOf_dvd_iff_pow_eq_one.mpr hu) with h | h
    · have hu1 : u = 1 := orderOf_eq_one_iff.mp h
      have hprime := Ideal.prime_span_singleton_iff.mpr hζ.zeta_sub_one_prime'
      have hmax := Ring.DimensionLEOne.maximalOfPrime hprime.ne_zero (Ideal.isPrime_of_prime hprime)
      have hle : Ideal.span {hζ.toInteger - 1} ≤ P := by
        rw [Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
          map_sub, map_one, sub_eq_zero]
        exact hu1
      apply False.elim
      apply hprincipal
      rw [← hmax.eq_of_le hP.ne_top hle]
      infer_instance
    · exact h
  exact ho

-- The torsion argument follows KummerVandiver.kummer_vandiver.R1.H1
-- (KummerCriterion, lemma rT).
lemma zeta_conj {p : ℕ} [hpr : Fact p.Prime] (K : Type) [Field K] [NumberField K]
    [IsCMField K] [IsCyclotomicExtension {p} ℚ K] :
    let a := (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger
    ringOfIntegersComplexConj K a * a = 1 := by
  let c := ringOfIntegersComplexConj K
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  have hmul : c hζ.toInteger * hζ.toInteger = 1 := by
    have hx : hζ.toInteger * hζ.toInteger^(p-1) = 1 := by
      rw [← pow_succ', Nat.sub_one_add_one hpr.out.ne_zero, hζ.toInteger_isPrimitiveRoot.pow_eq_one]
    let w : (𝓞 K)ˣ := Units.mkOfMulEqOne hζ.toInteger (hζ.toInteger^(p-1)) hx
    have hw : w ∈ NumberField.Units.torsion K :=
      (CommGroup.mem_torsion _).mpr (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨p,hpr.out.pos,by
          apply Units.ext
          rw [Units.val_pow_eq_pow_val]
          exact hζ.toInteger_isPrimitiveRoot.pow_eq_one⟩)
    have hconj := unitsComplexConj_torsion (K:=K) ⟨w,hw⟩
    have hh : c hζ.toInteger = (↑(w⁻¹) : 𝓞 K) := congrArg (fun v : (𝓞 K)ˣ => v.val) hconj
    rw [hh]
    exact w.inv_val
  exact hmul

lemma gen_ext {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {L : Type} [CommRing L]
    (f g : 𝓞 K →+* L)
    (h : f (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger =
        g (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger) : f = g := by
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  have htop : Algebra.adjoin ℤ {hζ.toInteger} = ⊤ :=
    IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ
  ext x
  have hx : x ∈ Algebra.adjoin ℤ ({hζ.toInteger} : Set (𝓞 K)) := htop ▸ trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [Set.mem_singleton_iff] at hy
    subst y
    exact h
  | algebraMap z => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | mul y z _ _ hy hz => rw [map_mul, map_mul, hy, hz]

lemma fixed_test {p : ℕ} [hpr : Fact p.Prime] (hp : 2 < p)
    (K : Type) [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {p} ℚ K]
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (h0 : P ≠ ⊥)
    (hc : P.map (ringOfIntegersComplexConj K) = P) (hprincipal : ¬P.IsPrincipal) :
    ∃ q : ℕ, Ideal.absNorm P = q ^ 2 ∧ p ∣ q + 1 := by
  classical
  have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime h0 hP
  let := Ideal.Quotient.field P
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  let c := ringOfIntegersComplexConj K
  let e := Ideal.quotientEquiv P P c.toRingEquiv hc.symm
  have he : ∀ x, e (e x) = x := by
    intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    have hcz : c (c z) = z := by
      apply RingOfIntegers.ext
      rw [show c = ringOfIntegersComplexConj K from rfl, coe_ringOfIntegersComplexConj,
        coe_ringOfIntegersComplexConj, complexConj_apply_apply]
    exact congrArg (Ideal.Quotient.mk P) hcz
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let u := Ideal.Quotient.mk P hζ.toInteger

  have ho : orderOf u = p := quotient_root (p := p) K P hP hprincipal
  have hmul : c hζ.toInteger * hζ.toInteger = 1 := zeta_conj (p := p) K
  have heu : e u * u = 1 := by
    change Ideal.Quotient.mk P (c hζ.toInteger) * Ideal.Quotient.mk P hζ.toInteger = 1
    rw [← map_mul, hmul, map_one]
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  exact square_norm hp _ e he u ho heu

lemma split_test {p : ℕ} [hpr : Fact p.Prime]
    (K : Type) [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {p} ℚ K]
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (h0 : P ≠ ⊥)
    (hc : P.map (ringOfIntegersComplexConj K) ≠ P) (hprincipal : ¬P.IsPrincipal) :
    ∃ l f : ℕ, l.Prime ∧ Odd f ∧ Ideal.absNorm P = l ^ f := by
  classical
  have hmax : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime h0 hP
  let := Ideal.Quotient.field P
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  let c := ringOfIntegersComplexConj K
  let π := Ideal.Quotient.mk P
  let z := (IsCyclotomicExtension.zeta_spec p ℚ K).toInteger
  let u := π z
  have ho : orderOf u = p := quotient_root (p := p) K P hP hprincipal
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  apply middle_frobenius hpr.out _ u ho
  · intro σ hσ x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    have hh := gen_ext (p := p) K (σ.toRingHom.comp π) π hσ
    exact DFunLike.congr_fun hh y
  · intro σ hσ
    have hu : u ≠ 0 := right_ne_zero_of_mul_eq_one hσ
    have hu' : σ u = π (c z) := by
      apply mul_right_cancel₀ hu
      rw [hσ, show u = π z from rfl, ← map_mul, zeta_conj (p := p) K, map_one]
    have hh := gen_ext (p := p) K (σ.toRingHom.comp π) (π.comp c.toRingEquiv.toRingHom) hu'
    have hle : P.map c ≤ P := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
      change (π.comp c.toRingEquiv.toRingHom) x = 0
      rw [← hh, RingHom.comp_apply, show π x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,
        map_zero]
    have hcz : P.map c ≠ ⊥ := (Ideal.map_eq_bot_iff_of_injective c.injective).not.mpr h0
    exact hc ((Ring.DimensionLEOne.maximalOfPrime hcz (Ideal.map_isPrime_of_equiv c)).eq_of_le
      hP.ne_top hle)

lemma residue_test {p : ℕ} [hp : Fact p.Prime] (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] (P : Ideal (𝓞 K)) (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    P.IsPrincipal ∨ p ∣ Ideal.absNorm P - 1 := by
  classical
  have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime h0 hP
  let := Ideal.Quotient.field P
  let : Fintype (𝓞 K ⧸ P) := Fintype.ofFinite _
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let u := Ideal.Quotient.mk P hζ.toInteger

  by_cases hprinc : P.IsPrincipal
  · exact Or.inl hprinc
  right
  have h : orderOf u = p := quotient_root (p := p) K P hP hprinc
  have hu0 : u ≠ 0 := by
    intro hz
    have huo : u^p = 1 := orderOf_dvd_iff_pow_eq_one.mp (h.symm ▸ dvd_refl p)
    rw [hz, zero_pow hp.out.ne_zero] at huo
    exact zero_ne_one huo
  have hd := orderOf_dvd_iff_pow_eq_one.mpr (FiniteField.pow_card_sub_one_eq_one u hu0)
  rw [h] at hd
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  exact hd

open Real NumberField.InfinitePlace

section Descent
variable {p : ℕ} [hp : Fact p.Prime] (K : Type) [Field K] [NumberField K]
  [IsCMField K] [IsCyclotomicExtension {p} ℚ K]

omit [IsCyclotomicExtension {p} ℚ K] in
lemma irregular (hodd : p ≠ 2) (hd : p ∣ classNumber (maximalRealSubfield K)) : p ∣ classNumber K := by
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p (G := ClassGroup (𝓞 (maximalRealSubfield K))) hd
  let y := ClassGroup.extendedHom (𝓞 (maximalRealSubfield K)) (𝓞 K) x
  have hy : y ^ p = 1 := by
    dsimp [y]
    rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one]
  have hne : y ≠ 1 := by
    intro hy1
    obtain ⟨I,hI⟩ := ClassGroup.mk0_surjective x
    dsimp [y] at hy1
    rw [← hI, ClassGroup.extendedHom_mk0] at hy1
    have hpr := (ClassGroup.mk0_eq_one_iff
      (ClassGroup.extendedIdeal (𝓞 (maximalRealSubfield K)) (𝓞 K) I).property).mp hy1
    have hh := transfer K I 1 (by rw [pow_one]; exact hpr)
    rw [hI, mul_one, ← orderOf_dvd_iff_pow_eq_one, hx] at hh
    exact hodd ((Nat.dvd_prime Nat.prime_two).mp hh |>.resolve_left hp.out.ne_one)
  have hyord : orderOf y = p := ((Nat.dvd_prime hp.out).mp
    (orderOf_dvd_iff_pow_eq_one.mpr hy)).resolve_left (orderOf_eq_one_iff.not.mpr hne)
  rw [← hyord]
  exact orderOf_dvd_card

lemma obstruction (hodd : p ≠ 2) (hd : p ∣ classNumber (maximalRealSubfield K)) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧ p ∣ Ideal.absNorm P - 1 ∧
      (Ideal.absNorm P : ℝ) ≤ (((4 / Real.pi) ^ nrComplexPlaces (maximalRealSubfield K) *
          (Nat.factorial (Module.finrank ℚ (maximalRealSubfield K)) / (Module.finrank ℚ (maximalRealSubfield K) : ℝ) ^ Module.finrank ℚ (maximalRealSubfield K) *
            Real.sqrt |(NumberField.discr (maximalRealSubfield K) : ℝ)|))) ^ 2 ∧
      (P.map (ringOfIntegersComplexConj K) ≠ P → (Ideal.absNorm P : ℝ) ≤ ((4 / Real.pi) ^ nrComplexPlaces (maximalRealSubfield K) *
          (Nat.factorial (Module.finrank ℚ (maximalRealSubfield K)) / (Module.finrank ℚ (maximalRealSubfield K) : ℝ) ^ Module.finrank ℚ (maximalRealSubfield K) *
            Real.sqrt |(NumberField.discr (maximalRealSubfield K) : ℝ)|))) ∧
      ∀ d : ℕ, ¬p ∣ d → ¬((P * P.map (ringOfIntegersComplexConj K))^d).IsPrincipal := by
  classical
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p (G := ClassGroup (𝓞 (maximalRealSubfield K))) hd
  obtain ⟨I, hI, hn⟩ := NumberField.exists_ideal_in_class_of_norm_le x
  let A := I.val.map (algebraMap (𝓞 (maximalRealSubfield K)) (𝓞 K))
  have ha : A ≠ ⊥ := (Ideal.map_eq_bot_iff_of_injective
    (FaithfulSMul.algebraMap_injective (𝓞 (maximalRealSubfield K)) (𝓞 K))).not.mpr (nonZeroDivisors.coe_ne_zero I)
  let f : Ideal (𝓞 K) →* Ideal (𝓞 K) :=
    (MonoidHom.id _) * (Ideal.mapHom (ringOfIntegersComplexConj K)).toMonoidHom
  have hf (J : Ideal (𝓞 K)) : f J = J * J.map (ringOfIntegersComplexConj K) := rfl
  by_contra ht
  have idx : ∀ P ∈ normalizedFactors A, ∃ d : ℕ, ¬p ∣ d ∧ (f P ^ d).IsPrincipal := by
    intro P hm
    obtain ⟨hpP, hle⟩ := (Ideal.mem_normalizedFactors_iff ha).mp hm
    have h0 := ne_zero_of_mem_normalizedFactors hm
    rw [hf]
    rcases residue_test (p := p) K P hpP h0 with hpr | hdv
    · refine ⟨1, hp.out.not_dvd_one, ?_⟩
      obtain ⟨w, hw⟩ := hpr.principal
      rw [pow_one, hw, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton]
      infer_instance
    obtain ⟨hs,hdist⟩ := two_norm_bounds K I P hpP hle
    have hs' : (Ideal.absNorm P : ℝ) ≤ (((4 / Real.pi) ^ nrComplexPlaces (maximalRealSubfield K) *
          (Nat.factorial (Module.finrank ℚ (maximalRealSubfield K)) / (Module.finrank ℚ (maximalRealSubfield K) : ℝ) ^ Module.finrank ℚ (maximalRealSubfield K) *
            Real.sqrt |(NumberField.discr (maximalRealSubfield K) : ℝ)|)))^2 := by
      calc
        _ ≤ (Ideal.absNorm I.val : ℝ)^2 := by exact_mod_cast hs
        _ ≤ _ := by gcongr
    have hdist' (hne : P.map (ringOfIntegersComplexConj K) ≠ P) : (Ideal.absNorm P : ℝ) ≤ ((4 / Real.pi) ^ nrComplexPlaces (maximalRealSubfield K) *
          (Nat.factorial (Module.finrank ℚ (maximalRealSubfield K)) / (Module.finrank ℚ (maximalRealSubfield K) : ℝ) ^ Module.finrank ℚ (maximalRealSubfield K) *
            Real.sqrt |(NumberField.discr (maximalRealSubfield K) : ℝ)|)) :=
      (Nat.cast_le.mpr (hdist hne)).trans hn
    by_contra! h
    exact ht ⟨P,hpP,h0,hdv,hs',hdist',h⟩
  obtain ⟨d,hpd,hprin⟩ := factors_annihilate hp.out idx
  rw [Ideal.prod_normalizedFactors_eq_self ha, hf, show A.map (ringOfIntegersComplexConj K) = A from conj_extended K I.val,
    ← sq, ← pow_mul] at hprin
  have ha' := transfer K I (2*d) hprin
  rw [hI, ← orderOf_dvd_iff_pow_eq_one, hx] at ha'
  have hn2 : ¬p ∣ 2 := fun h =>
    hodd ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.out.ne_one)
  exact (hp.out.dvd_mul.mp ha').elim hn2 fun hd' => (hp.out.dvd_mul.mp hd').elim hn2 hpd

end Descent

lemma seven_pid (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {7} ℚ K] :
    IsPrincipalIdealRing (𝓞 K) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro P hp hn
  rcases residue_test (p := 7) K P.val hp (nonZeroDivisors.coe_ne_zero P) with h | h
  · exact h
  have h2 : Ideal.absNorm P.val ≠ 1 := fun hh => hp.ne_top (Ideal.absNorm_eq_one_iff.mp hh)
  have h0 := Ideal.absNorm_pos_of_nonZeroDivisors P
  have h8 : 8 ≤ Ideal.absNorm P.val := by
    have := Nat.le_of_dvd (show 0 < Ideal.absNorm P.val - 1 by omega) h
    omega
  have hsmall : ((4 / Real.pi) ^ nrComplexPlaces K *
          (Nat.factorial (Module.finrank ℚ K) / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
            Real.sqrt |(NumberField.discr K : ℝ)|)) < 8 := by
    rw [IsCyclotomicExtension.Rat.discr_prime 7 K,
      IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 7)),
      IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 7,
      Nat.totient_prime (by decide : Nat.Prime 7)]
    norm_num [show Nat.factorial 6 = 720 by decide]
    have hs : Real.sqrt 16807 < 130 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    calc
      _ ≤ ((4:ℝ) / 3) ^ 3 * (5 / 324 * 130) := by
        gcongr
        exact Real.pi_gt_three.le
      _ < _ := by norm_num
  have bad : (Ideal.absNorm P.val : ℝ) < 8 := hn.trans_lt hsmall
  exact False.elim ((not_lt.mpr h8) (by exact_mod_cast bad))

lemma no_obstruction_pid {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2)
    (K : Type) [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {p} ℚ K]
    [IsPrincipalIdealRing (𝓞 K)] :
    ¬p ∣ classNumber (maximalRealSubfield K) := by
  intro hd
  obtain ⟨P, _, _, _, _, _, h⟩ := obstruction K hodd hd
  exact h 1 (Fact.out (p := p.Prime)).not_dvd_one (by infer_instance)

-- p = 2 follows the rank-one argument in KummerVandiver.kummer_vandiver.R1.
lemma at_two : ¬ (2 : ℕ) ∣ classNumber (maximalRealSubfield (CyclotomicField 2 ℚ)) := by
  let K := CyclotomicField 2 ℚ
  let L := maximalRealSubfield K
  have hK : Module.finrank ℚ K = 1 := by
    let : IsCyclotomicExtension {2} ℚ K := CyclotomicField.isCyclotomicExtension 2 ℚ
    exact (IsCyclotomicExtension.Rat.finrank 2 K).trans (by decide)
  have hle := Module.finrank_bot_le_finrank_of_isScalarTower ℚ L K
  have hpos : 0 < Module.finrank ℚ L := Module.finrank_pos
  have hr : Module.finrank ℚ L = 1 := by omega
  let e : ℚ ≃+* L := RingEquiv.ofBijective (algebraMap ℚ L)
    (Module.Free.bijective_algebraMap_of_finrank_eq_one hr)
  let f := Rat.ringOfIntegersEquiv.symm.trans (RingOfIntegers.mapRingEquiv e)
  have h1 : classNumber L = 1 :=
    classNumber_eq_one_iff.mpr (IsPrincipalIdealRing.of_surjective f f.surjective)
  change ¬2 ∣ classNumber L
  rw [h1]
  decide

/-- The fixed primes have square norm, with square root congruent to -1. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p →
    let K := CyclotomicField p ℚ
    p ∣ classNumber K →
    ∀ [IsCMField K] (q : ℕ), p ∣ q + 1 → (q : ℝ) ≤ ((4 / Real.pi) ^ nrComplexPlaces (maximalRealSubfield K) *
          (Nat.factorial (Module.finrank ℚ (maximalRealSubfield K)) / (Module.finrank ℚ (maximalRealSubfield K) : ℝ) ^ Module.finrank ℚ (maximalRealSubfield K) *
            Real.sqrt |(NumberField.discr (maximalRealSubfield K) : ℝ)|)) →
    ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → Ideal.absNorm P = q^2 →
      P.map (ringOfIntegersComplexConj K) = P →
      ∃ d : ℕ, ¬p ∣ d ∧ (P^d).IsPrincipal

/-- Only odd residue degrees can contribute distinct conjugate factors. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 11 ≤ p →
    let K := CyclotomicField p ℚ
    p ∣ classNumber K →
    ∀ [IsCMField K] (l f : ℕ), l.Prime → Odd f → p ∣ l^f - 1 →
      (l^f : ℕ) ≤ ((4 / Real.pi) ^ nrComplexPlaces (maximalRealSubfield K) *
          (Nat.factorial (Module.finrank ℚ (maximalRealSubfield K)) / (Module.finrank ℚ (maximalRealSubfield K) : ℝ) ^ Module.finrank ℚ (maximalRealSubfield K) *
            Real.sqrt |(NumberField.discr (maximalRealSubfield K) : ℝ)|)) →
    ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → Ideal.absNorm P = l^f →
      P.map (ringOfIntegersComplexConj K) ≠ P →
      ∃ d : ℕ, ¬p ∣ d ∧ ((P * P.map (ringOfIntegersComplexConj K))^d).IsPrincipal

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a345267.main := by
  intro h1 h2 p hp
  by_cases htwo : p = 2
  · subst p
    exact at_two
  have : Fact p.Prime := ⟨hp⟩
  let K := CyclotomicField p ℚ
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  have : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p})
    ⟨p, Set.mem_singleton p, lt_of_le_of_ne hp.two_le (Ne.symm htwo)⟩
  by_cases hsmall : p < 11
  · have hpid : IsPrincipalIdealRing (𝓞 K) := by
      have hs : ∀ q : ℕ, q < 11 → q.Prime → q ≠ 2 → q = 3 ∨ q = 5 ∨ q = 7 := by
        intro q hq
        interval_cases q <;> decide
      rcases hs p hsmall hp htwo with rfl | rfl | rfl
      · exact IsCyclotomicExtension.Rat.three_pid K
      · exact IsCyclotomicExtension.Rat.five_pid K
      · exact seven_pid K
    exact no_obstruction_pid htwo K
  intro hd
  obtain ⟨P,hP,h0,hres,hbig,hsm,hbad⟩ := obstruction K htwo hd
  have hirr := irregular K htwo hd
  have hnp : ¬P.IsPrincipal := by
    intro hprincipal
    apply hbad 1 hp.not_dvd_one
    obtain ⟨w, hw⟩ := hprincipal.principal
    rw [pow_one, hw, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_span_singleton]
    infer_instance
  by_cases hc : P.map (ringOfIntegersComplexConj K) = P
  · obtain ⟨q,hq,hqdiv⟩ := fixed_test (p := p) (by omega) K P hP h0 hc hnp
    have hqb : (q : ℝ) ≤ ((4 / Real.pi) ^ nrComplexPlaces (maximalRealSubfield K) *
          (Nat.factorial (Module.finrank ℚ (maximalRealSubfield K)) / (Module.finrank ℚ (maximalRealSubfield K) : ℝ) ^ Module.finrank ℚ (maximalRealSubfield K) *
            Real.sqrt |(NumberField.discr (maximalRealSubfield K) : ℝ)|)) := by
      rw [hq, Nat.cast_pow] at hbig
      have hmb : 0 ≤ ((4 / Real.pi) ^ nrComplexPlaces (maximalRealSubfield K) *
          (Nat.factorial (Module.finrank ℚ (maximalRealSubfield K)) / (Module.finrank ℚ (maximalRealSubfield K) : ℝ) ^ Module.finrank ℚ (maximalRealSubfield K) *
            Real.sqrt |(NumberField.discr (maximalRealSubfield K) : ℝ)|)) := by positivity
      nlinarith
    obtain ⟨d,hpd,hdp⟩ := h1 p hp (le_of_not_gt hsmall) hirr q hqdiv hqb P hP h0 hq hc
    apply hbad d hpd
    rw [hc, mul_pow]
    exact Ideal.mem_isPrincipalSubmonoid_iff.mp
      ((Ideal.isPrincipalSubmonoid (𝓞 K)).mul_mem (Ideal.mem_isPrincipalSubmonoid_iff.mpr hdp)
        (Ideal.mem_isPrincipalSubmonoid_iff.mpr hdp))
  · obtain ⟨l,f,hl,hf,hcard⟩ := split_test (p := p) K P hP h0 hc hnp
    have hsm' := hsm hc
    rw [hcard] at hres hsm'
    obtain ⟨d,hpd,hdp⟩ := h2 p hp (le_of_not_gt hsmall) hirr l f hl hf hres hsm' P hP h0 hcard hc
    exact hbad d hpd hdp

end OMA.R_oeis_a345267_R1
