import OMAStatements.S_mo_449226

open OMA.S_mo_449226

namespace OMA.P_mo_449226

/-! ### Part 1: Exact characterization of when `W(k)` is a `p`-ring -/

private theorem witt_span_p_eq_ker_iff (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] :
    (Ideal.span {(p : WittVector p k)} =
      RingHom.ker (WittVector.constantCoeff (p := p) (R := k))) ↔
    (∀ y : k, ∃ x : k, x ^ p = y) := by
  constructor
  · intro hEq y
    let w : WittVector p k := WittVector.mk p (fun n => if n = 1 then y else 0)
    have hw_ker : w ∈ RingHom.ker (WittVector.constantCoeff (p := p) (R := k)) := by
      rw [RingHom.mem_ker]
      change w.coeff 0 = 0
      simp [w]
    rw [← hEq, Ideal.mem_span_singleton] at hw_ker
    rcases hw_ker with ⟨z, hz⟩
    refine ⟨z.coeff 0, ?_⟩
    have h1 := congr_arg (fun v : WittVector p k => v.coeff 1) hz
    have hmul : ((p : WittVector p k) * z).coeff 1 = (z.coeff 0) ^ p := by
      rw [mul_comm, WittVector.mul_charP_coeff_succ]
    rw [hmul] at h1
    simpa [w] using h1.symm
  · intro hperf
    ext w
    rw [Ideal.mem_span_singleton, RingHom.mem_ker]
    constructor
    · rintro ⟨z, rfl⟩
      change ((p : WittVector p k) * z).coeff 0 = 0
      rw [mul_comm]
      exact WittVector.mul_charP_coeff_zero z
    · intro hw0
      change w.coeff 0 = 0 at hw0
      let z : WittVector p k := WittVector.mk p (fun n => (hperf (w.coeff (n + 1))).choose)
      refine ⟨z, ?_⟩
      ext n
      cases n with
      | zero =>
        rw [hw0, mul_comm, WittVector.mul_charP_coeff_zero]
      | succ n =>
        rw [mul_comm, WittVector.mul_charP_coeff_succ]
        exact ((hperf (w.coeff (n + 1))).choose_spec).symm

/-! ### Part 2: Explicit Cohen `p`-ring `CohenRing p I` -/

section CohenConstruction

variable (p : ℕ) [Fact p.Prime] (I : Type*)

private lemma primeIdealP_eq_span :
    primeIdealP p I = Ideal.span {(p : MvPolynomial I ℤ)} := by
  classical
  ext f
  rw [primeIdealP, RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hf
    have hdvd : ∀ m : I →₀ ℕ, (p : ℤ) ∣ MvPolynomial.coeff m f := by
      intro m
      have hm := congr_arg (MvPolynomial.coeff m) hf
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, eq_intCast] at hm
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hm
    let g : MvPolynomial I ℤ :=
      ∑ m ∈ f.support, MvPolynomial.monomial m (MvPolynomial.coeff m f / (p : ℤ))
    refine ⟨g, ?_⟩
    ext m
    rw [show (p : MvPolynomial I ℤ) = MvPolynomial.C (p : ℤ) by simp]
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    by_cases hm : MvPolynomial.coeff m f = 0
    · have hnot : m ∉ f.support := by
        simpa [MvPolynomial.mem_support_iff] using hm
      simp only [hnot, ↓reduceIte, mul_zero, hm]
    · have hmem : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hm
      simp only [hmem, ↓reduceIte]
      exact (Int.mul_ediv_cancel' (hdvd m)).symm
  · rintro ⟨g, rfl⟩
    rw [map_mul, map_natCast,
      show (p : MvPolynomial I (ZMod p)) = MvPolynomial.C (p : ZMod p) by simp,
      ZMod.natCast_self, map_zero, zero_mul]

private lemma maximalIdeal_localizedPoly :
    IsLocalRing.maximalIdeal (localizedPoly p I) = Ideal.span {(p : localizedPoly p I)} := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal (I := primeIdealP p I)]
  conv_lhs => arg 2; rw [primeIdealP_eq_span p I]
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

private lemma localizedPoly_isDomain : IsDomain (localizedPoly p I) :=
  IsLocalization.isDomain_localization (primeIdealP p I).primeCompl_le_nonZeroDivisors

private lemma p_ne_zero_localizedPoly : (p : localizedPoly p I) ≠ 0 := by
  have hinj : Function.Injective (algebraMap (MvPolynomial I ℤ) (localizedPoly p I)) :=
    IsLocalization.injective (localizedPoly p I) (primeIdealP p I).primeCompl_le_nonZeroDivisors
  intro h
  have h0 : algebraMap (MvPolynomial I ℤ) (localizedPoly p I) (p : MvPolynomial I ℤ) =
      algebraMap (MvPolynomial I ℤ) (localizedPoly p I) 0 := by
    simpa only [map_natCast, map_zero] using h
  have hp0 : (p : MvPolynomial I ℤ) = 0 := hinj h0
  have hcoeff := congr_arg (MvPolynomial.coeff 0) hp0
  simp only [MvPolynomial.coeff_zero] at hcoeff
  have hnat : (p : ℤ) = 0 := by
    rw [show (p : MvPolynomial I ℤ) = MvPolynomial.C (p : ℤ) by simp,
      MvPolynomial.coeff_zero_C] at hcoeff
    exact hcoeff
  exact (Fact.out : p.Prime).ne_zero (Int.natCast_eq_zero.mp hnat)

private lemma not_isUnit_p_localizedPoly : ¬ IsUnit (p : localizedPoly p I) := by
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, maximalIdeal_localizedPoly p I]
  exact Ideal.subset_span rfl

private lemma p_pow_not_mem_span_succ (n : ℕ) :
    (p : localizedPoly p I) ^ n ∉ (Ideal.span {(p : localizedPoly p I)}) ^ (n + 1) := by
  have : IsDomain (localizedPoly p I) := localizedPoly_isDomain p I
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rintro ⟨r, hr⟩
  have hne : (p : localizedPoly p I) ^ n ≠ 0 := pow_ne_zero n (p_ne_zero_localizedPoly p I)
  have h1 : (p : localizedPoly p I) ^ n * 1 =
      (p : localizedPoly p I) ^ n * ((p : localizedPoly p I) * r) := by
    rw [mul_one, ← mul_assoc, ← pow_succ, hr]
  have hunit : IsUnit (p : localizedPoly p I) :=
    isUnit_iff_exists_inv.mpr ⟨r, (mul_left_cancel₀ hne h1).symm⟩
  exact not_isUnit_p_localizedPoly p I hunit

private lemma cohenRing_isLocalRing : IsLocalRing (CohenRing p I) := by
  have hfg : (IsLocalRing.maximalIdeal (localizedPoly p I)).FG := by
    rw [maximalIdeal_localizedPoly p I]
    exact Submodule.fg_span_singleton _
  have hloc := AdicCompletion.isLocalRing_of_fg (R := localizedPoly p I) hfg
  rwa [maximalIdeal_localizedPoly p I] at hloc

private lemma cohenRing_maximalIdeal :
    letI := cohenRing_isLocalRing p I
    IsLocalRing.maximalIdeal (CohenRing p I) = Ideal.span {(p : CohenRing p I)} := by
  have := cohenRing_isLocalRing p I
  have haux : ∀ (J : Ideal (localizedPoly p I))
      (hJ : J = IsLocalRing.maximalIdeal (localizedPoly p I)) (hfg : J.FG),
      letI : IsLocalRing (AdicCompletion J (localizedPoly p I)) := by
        subst hJ; exact AdicCompletion.isLocalRing_of_fg hfg
      IsLocalRing.maximalIdeal (AdicCompletion J (localizedPoly p I)) =
        Ideal.map (algebraMap (localizedPoly p I) (AdicCompletion J (localizedPoly p I))) J := by
    rintro J rfl hfg
    exact AdicCompletion.maximalIdeal_eq_map_of_fg hfg
  have hfg : (Ideal.span {(p : localizedPoly p I)}).FG := Submodule.fg_span_singleton _
  have hres := haux (Ideal.span {(p : localizedPoly p I)}) (maximalIdeal_localizedPoly p I).symm hfg
  have hmap : Ideal.map (algebraMap (localizedPoly p I) (CohenRing p I))
      (Ideal.span {(p : localizedPoly p I)}) = Ideal.span {(p : CohenRing p I)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact hres.trans hmap

private lemma cohenRing_isAdicComplete :
    IsAdicComplete (Ideal.span {(p : CohenRing p I)}) (CohenRing p I) := by
  have hfg : (Ideal.span {(p : localizedPoly p I)}).FG := Submodule.fg_span_singleton _
  have hcomp := AdicCompletion.isAdicComplete_self (I := Ideal.span {(p : localizedPoly p I)}) hfg
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at hcomp

private lemma p_pow_ne_zero_cohenRing (n : ℕ) : (p : CohenRing p I) ^ n ≠ 0 := by
  intro h
  let J : Ideal (localizedPoly p I) := Ideal.span {(p : localizedPoly p I)}
  have hev := congr_arg (AdicCompletion.evalₐ J (n + 1)) h
  rw [map_pow, map_natCast, map_zero] at hev
  have hmk : Ideal.Quotient.mk (J ^ (n + 1)) ((p : localizedPoly p I) ^ n) = 0 := by
    simpa only [map_pow, map_natCast] using hev
  rw [Ideal.Quotient.eq_zero_iff_mem] at hmk
  exact p_pow_not_mem_span_succ p I n hmk

private lemma cohenRing_exists_pow_p_mul_unit (x : CohenRing p I) (hx : x ≠ 0) :
    ∃ (n : ℕ) (u : CohenRing p I), IsUnit u ∧ x = (p : CohenRing p I) ^ n * u := by
  classical
  have := cohenRing_isLocalRing p I
  have hcomp : IsAdicComplete (Ideal.span {(p : CohenRing p I)}) (CohenRing p I) :=
    cohenRing_isAdicComplete p I
  let P : Ideal (CohenRing p I) := Ideal.span {(p : CohenRing p I)}
  have hnotall : ∃ m : ℕ, x ∉ P ^ m := by
    by_contra hall
    push Not at hall
    apply hx
    apply hcomp.toIsHausdorff.haus
    intro n
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
    exact hall n
  let m := Nat.find hnotall
  have hm_not : x ∉ P ^ m := Nat.find_spec hnotall
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    apply hm_not
    rw [hm0, pow_zero, Ideal.one_eq_top]
    trivial
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
  have hmem : x ∈ P ^ n := by
    by_contra hnot
    exact Nat.find_min hnotall (by omega : n < m) hnot
  have hnot_succ : x ∉ P ^ (n + 1) := by
    simpa [hn] using hm_not
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  rcases hmem with ⟨u, hu⟩
  refine ⟨n, u, ?_, hu⟩
  by_contra hnu
  have humem : u ∈ P := by
    dsimp only [P]
    rw [← cohenRing_maximalIdeal p I, IsLocalRing.mem_maximalIdeal]
    exact hnu
  rw [Ideal.mem_span_singleton] at humem
  rcases humem with ⟨v, hv⟩
  apply hnot_succ
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  refine ⟨v, ?_⟩
  rw [hu, hv, ← mul_assoc, ← pow_succ]

private lemma cohenRing_isDomain : IsDomain (CohenRing p I) := by
  have := cohenRing_isLocalRing p I
  have : NoZeroDivisors (CohenRing p I) := by
    refine ⟨fun {x y} hxy => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨n, u, hu, rfl⟩ := cohenRing_exists_pow_p_mul_unit p I x hne.1
    obtain ⟨m, v, hv, rfl⟩ := cohenRing_exists_pow_p_mul_unit p I y hne.2
    have hprod : (p : CohenRing p I) ^ (n + m) * (u * v) = 0 := by
      calc (p : CohenRing p I) ^ (n + m) * (u * v)
          = (p : CohenRing p I) ^ n * u * ((p : CohenRing p I) ^ m * v) := by
            rw [pow_add]; ring
        _ = 0 := hxy
    have huv : IsUnit (u * v) := hu.mul hv
    rcases huv with ⟨w, hw⟩
    have hp0 : (p : CohenRing p I) ^ (n + m) = 0 := by
      calc (p : CohenRing p I) ^ (n + m)
          = (p : CohenRing p I) ^ (n + m) *
              ((w : CohenRing p I) * ((w⁻¹ : (CohenRing p I)ˣ) : CohenRing p I)) := by
            simp
        _ = ((p : CohenRing p I) ^ (n + m) * (u * v)) *
              ((w⁻¹ : (CohenRing p I)ˣ) : CohenRing p I) := by
            rw [hw]; ring
        _ = 0 := by rw [hprod, zero_mul]
    exact p_pow_ne_zero_cohenRing p I (n + m) hp0
  exact NoZeroDivisors.to_isDomain _

private lemma cohenRing_isDiscreteValuationRing :
    letI := cohenRing_isDomain p I
    IsDiscreteValuationRing (CohenRing p I) := by
  classical
  have := cohenRing_isDomain p I
  have := cohenRing_isLocalRing p I
  have : IsPrincipalIdealRing (CohenRing p I) := by
    refine ⟨fun K => ?_⟩
    by_cases hK : K = ⊥
    · subst hK
      exact ⟨0, by simp⟩
    · have hex : ∃ n : ℕ, (p : CohenRing p I) ^ n ∈ K := by
        have hne : ∃ x ∈ K, x ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hK
          ext x
          simp only [Ideal.mem_bot]
          exact ⟨hall x, fun h => h ▸ K.zero_mem⟩
        rcases hne with ⟨x, hxK, hx0⟩
        obtain ⟨n, u, hu, rfl⟩ := cohenRing_exists_pow_p_mul_unit p I x hx0
        rcases hu with ⟨w, hw⟩
        refine ⟨n, ?_⟩
        have hmul : (p : CohenRing p I) ^ n * (w : CohenRing p I) *
            ((w⁻¹ : (CohenRing p I)ˣ) : CohenRing p I) ∈ K :=
          K.mul_mem_right _ (hw.symm ▸ hxK)
        simpa [mul_assoc] using hmul
      let n := Nat.find hex
      have hnK : (p : CohenRing p I) ^ n ∈ K := Nat.find_spec hex
      refine ⟨(p : CohenRing p I) ^ n, ?_⟩
      ext x
      rw [Submodule.mem_span_singleton]
      constructor
      · intro hxK
        by_cases hx0 : x = 0
        · exact ⟨0, by simp [hx0]⟩
        · obtain ⟨m, u, hu, rfl⟩ := cohenRing_exists_pow_p_mul_unit p I x hx0
          have hmK : (p : CohenRing p I) ^ m ∈ K := by
            rcases hu with ⟨w, hw⟩
            have hmul := K.mul_mem_right
              ((w⁻¹ : (CohenRing p I)ˣ) : CohenRing p I) (hw.symm ▸ hxK)
            simpa [mul_assoc] using hmul
          have hnm : n ≤ m := Nat.find_min' hex hmK
          refine ⟨(p : CohenRing p I) ^ (m - n) * u, ?_⟩
          rw [smul_eq_mul, mul_right_comm, ← pow_add, Nat.sub_add_cancel hnm]
      · rintro ⟨r, rfl⟩
        exact K.mul_mem_left r hnK
  refine ⟨?_⟩
  rw [cohenRing_maximalIdeal p I]
  intro hbot
  have hp0 : (p : CohenRing p I) = 0 := by
    have hmem : (p : CohenRing p I) ∈ (⊥ : Ideal (CohenRing p I)) := by
      rw [← hbot]
      exact Ideal.subset_span rfl
    exact Ideal.mem_bot.mp hmem
  exact p_pow_ne_zero_cohenRing p I 1 (by simpa using hp0)

private noncomputable def cohenRing_residueEquiv :
    (CohenRing p I ⧸ Ideal.span {(p : CohenRing p I)}) ≃+*
      FractionRing (MvPolynomial I (ZMod p)) := by
  let J : Ideal (localizedPoly p I) := Ideal.span {(p : localizedPoly p I)}
  have hfg : J.FG := Submodule.fg_span_singleton _
  -- Step 1: CohenRing p I ⧸ (p) ≃+* localizedPoly p I ⧸ J
  have hker1 : RingHom.ker (AdicCompletion.evalOneₐ J).toRingHom =
      Ideal.span {(p : CohenRing p I)} := by
    rw [AdicCompletion.ker_evalOneₐ_eq_map J hfg, Ideal.map_span, Set.image_singleton, map_natCast]
  have hsurj1 : Function.Surjective (AdicCompletion.evalOneₐ J).toRingHom := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨AdicCompletion.of J (localizedPoly p I) r, ?_⟩
    simp [AdicCompletion.evalOneₐ, AdicCompletion.evalₐ_of]
  let e1 : (CohenRing p I ⧸ Ideal.span {(p : CohenRing p I)}) ≃+* (localizedPoly p I ⧸ J) :=
    (Ideal.quotEquivOfEq hker1.symm).trans
      (RingHom.quotientKerEquivOfSurjective hsurj1)
  -- Step 2: localizedPoly p I ⧸ J ≃+* FractionRing (MvPolynomial I (ZMod p))
  let red : MvPolynomial I ℤ →+* MvPolynomial I (ZMod p) :=
    MvPolynomial.map (Int.castRingHom (ZMod p))
  let ψ : MvPolynomial I ℤ →+* FractionRing (MvPolynomial I (ZMod p)) :=
    (algebraMap (MvPolynomial I (ZMod p)) (FractionRing (MvPolynomial I (ZMod p)))).comp red
  have hunit : ∀ s : (primeIdealP p I).primeCompl, IsUnit (ψ s.1) := by
    intro s
    have hne : red s.1 ≠ 0 := s.2
    have hne' : ψ s.1 ≠ 0 := by
      intro h0
      exact hne (IsFractionRing.injective (MvPolynomial I (ZMod p))
        (FractionRing (MvPolynomial I (ZMod p))) (by simpa [ψ] using h0))
    exact isUnit_iff_ne_zero.mpr hne'
  let φ : localizedPoly p I →+* FractionRing (MvPolynomial I (ZMod p)) :=
    IsLocalization.lift hunit
  have hred_surj : Function.Surjective red :=
    MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective
  have hsurj2 : Function.Surjective φ := by
    intro z
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective
      (nonZeroDivisors (MvPolynomial I (ZMod p))) z
    obtain ⟨a', ha'⟩ := hred_surj a
    obtain ⟨b', hb'⟩ := hred_surj b.1
    have hb'_mem : b' ∈ (primeIdealP p I).primeCompl := by
      show red b' ≠ 0
      rw [hb']
      exact nonZeroDivisors.ne_zero b.2
    refine ⟨IsLocalization.mk' (localizedPoly p I) a' ⟨b', hb'_mem⟩, ?_⟩
    rw [IsLocalization.lift_mk'_spec]
    have hmul := IsLocalization.mk'_spec' (FractionRing (MvPolynomial I (ZMod p))) a b
    simpa [ψ, ha', hb'] using hmul.symm
  have hker2 : RingHom.ker φ = J := by
    ext x
    rw [RingHom.mem_ker]
    constructor
    · intro hx
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (primeIdealP p I).primeCompl x
      rw [show φ = IsLocalization.lift hunit from rfl, IsLocalization.lift_mk'_spec, mul_zero] at hx
      have ha : a ∈ primeIdealP p I :=
        IsFractionRing.injective (MvPolynomial I (ZMod p))
          (FractionRing (MvPolynomial I (ZMod p))) (by simpa [ψ] using hx)
      rw [primeIdealP_eq_span p I, Ideal.mem_span_singleton] at ha
      rcases ha with ⟨a', rfl⟩
      rw [Ideal.mem_span_singleton]
      refine ⟨IsLocalization.mk' (localizedPoly p I) a' s, ?_⟩
      rw [IsLocalization.mk'_eq_iff_eq_mul, map_mul, map_natCast, mul_assoc,
        mul_comm (IsLocalization.mk' (localizedPoly p I) a' s), IsLocalization.mk'_spec']
    · intro hx
      rw [Ideal.mem_span_singleton] at hx
      rcases hx with ⟨r, rfl⟩
      rw [map_mul, map_natCast, show (p : FractionRing (MvPolynomial I (ZMod p))) = 0 by
        have h0 : ψ (p : MvPolynomial I ℤ) = 0 := by
          simp [ψ, red]
        simpa only [map_natCast] using h0, zero_mul]
  let e2 : (localizedPoly p I ⧸ J) ≃+* FractionRing (MvPolynomial I (ZMod p)) :=
    (Ideal.quotEquivOfEq hker2.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj2)
  exact e1.trans e2

end CohenConstruction

/-! ### Part 3: Imperfect witness for `FractionRing (MvPolynomial I (ZMod p))` -/

private lemma coeff_pow_char_eq_zero (p : ℕ) [Fact p.Prime] (I : Type*) (i₀ : I)
    (f : MvPolynomial I (ZMod p)) (n : I →₀ ℕ) (hn : ¬ p ∣ n i₀) :
    MvPolynomial.coeff n (f ^ p) = 0 := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [MvPolynomial.monomial_pow, MvPolynomial.coeff_monomial]
    split_ifs with h
    · exfalso
      apply hn
      rw [← h, Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right p (u i₀)
    · rfl
  | add f g hf hg =>
    rw [add_pow_char, MvPolynomial.coeff_add, hf, hg, add_zero]

private theorem fracMvPoly_imperfect (p : ℕ) [Fact p.Prime] (I : Type*) [Nonempty I] :
    ∃ t : FractionRing (MvPolynomial I (ZMod p)),
      ∀ x : FractionRing (MvPolynomial I (ZMod p)), x ^ p ≠ t := by
  let i₀ : I := Classical.arbitrary I
  refine ⟨algebraMap (MvPolynomial I (ZMod p)) (FractionRing (MvPolynomial I (ZMod p)))
    (MvPolynomial.X i₀), ?_⟩
  intro x hxp
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective
    (nonZeroDivisors (MvPolynomial I (ZMod p))) x
  have hb0 : b.1 ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hmul : algebraMap (MvPolynomial I (ZMod p)) (FractionRing (MvPolynomial I (ZMod p))) (a ^ p) =
      algebraMap (MvPolynomial I (ZMod p)) (FractionRing (MvPolynomial I (ZMod p)))
        (MvPolynomial.X i₀ * b.1 ^ p) := by
    have h1 : algebraMap (MvPolynomial I (ZMod p)) (FractionRing (MvPolynomial I (ZMod p))) b.1 *
        IsLocalization.mk' (FractionRing (MvPolynomial I (ZMod p))) a b =
        algebraMap (MvPolynomial I (ZMod p)) (FractionRing (MvPolynomial I (ZMod p))) a :=
      IsLocalization.mk'_spec' _ a b
    have hpow := congr_arg (fun z => z ^ p) h1
    rw [mul_pow, hxp, mul_comm, ← map_pow, ← map_pow, ← map_mul] at hpow
    exact hpow.symm
  have hpoly : a ^ p = MvPolynomial.X i₀ * b.1 ^ p :=
    IsFractionRing.injective (MvPolynomial I (ZMod p))
      (FractionRing (MvPolynomial I (ZMod p))) hmul
  have hbp0 : b.1 ^ p ≠ 0 := pow_ne_zero p hb0
  have hexm : ∃ m : I →₀ ℕ, MvPolynomial.coeff m (b.1 ^ p) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hbp0
    ext m
    rw [MvPolynomial.coeff_zero]
    exact hall m
  rcases hexm with ⟨m, hm⟩
  have hpm : p ∣ m i₀ := by
    by_contra hnot
    exact hm (coeff_pow_char_eq_zero p I i₀ b.1 m hnot)
  let n : I →₀ ℕ := m + Finsupp.single i₀ 1
  have hpn : ¬ p ∣ n i₀ := by
    intro hdvd
    have hval : n i₀ = m i₀ + 1 := by simp [n]
    rw [hval] at hdvd
    have h1 : p ∣ 1 := (Nat.dvd_add_right hpm).mp hdvd
    exact (Fact.out : p.Prime).not_dvd_one h1
  have hL : MvPolynomial.coeff n (a ^ p) = 0 :=
    coeff_pow_char_eq_zero p I i₀ a n hpn
  have hR : MvPolynomial.coeff n (MvPolynomial.X i₀ * b.1 ^ p) = MvPolynomial.coeff m (b.1 ^ p) := by
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul']
    have hle : Finsupp.single i₀ 1 ≤ n := by
      intro j
      simp [n]
    rw [if_pos hle, one_mul]
    congr 1
    ext j
    simp [n]
  rw [hpoly, hR] at hL
  exact hm hL

end OMA.P_mo_449226

theorem OMA.solution : type_of% @OMA.S_mo_449226.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _ k _ _
    exact OMA.P_mo_449226.witt_span_p_eq_ker_iff p k
  · intro p _ I
    have := OMA.P_mo_449226.cohenRing_isDomain p I
    have := OMA.P_mo_449226.cohenRing_isDiscreteValuationRing p I
    refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
    · exact OMA.P_mo_449226.cohenRing_maximalIdeal p I
    · exact OMA.P_mo_449226.cohenRing_isAdicComplete p I
    · exact ⟨OMA.P_mo_449226.cohenRing_residueEquiv p I⟩
  · intro p _ I _
    have himp := OMA.P_mo_449226.fracMvPoly_imperfect p I
    refine ⟨himp, ?_⟩
    intro hEq
    have hperf := (OMA.P_mo_449226.witt_span_p_eq_ker_iff p
      (FractionRing (MvPolynomial I (ZMod p)))).mp hEq
    rcases himp with ⟨t, ht⟩
    rcases hperf t with ⟨x, hx⟩
    exact ht x hx
