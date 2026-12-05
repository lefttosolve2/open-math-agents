import OMAStatements.S_mo_250398
import Mathlib

open Polynomial

namespace OMA250398

variable (p : ℕ) [hp : Fact p.Prime]

theorem exists_transc : ∃ f : ℤ_[p], Transcendental ℤ f := by
  have hc : (Set.univ : Set ℚ_[p]).Countable → False := by
    intro h
    have h1 := continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]
    have h2 : Cardinal.mk ℚ_[p] ≤ Cardinal.aleph0 := by
      rw [← Cardinal.mk_univ]; exact h.le_aleph0
    exact absurd (h1.trans h2) (not_le.mpr Cardinal.aleph0_lt_continuum)
  have : ∃ t : ℚ_[p], Transcendental ℤ t := by
    by_contra hne
    apply hc
    have h3 := Algebraic.countable ℤ ℚ_[p]
    have h4 : {x : ℚ_[p] | IsAlgebraic ℤ x} = Set.univ := by
      refine Set.eq_univ_of_forall (fun x => ?_)
      by_contra hx
      exact hne ⟨x, hx⟩
    rwa [h4] at h3
  obtain ⟨t, ht⟩ := this
  by_cases hn : ‖t‖ ≤ 1
  · exact ⟨⟨t, hn⟩, (transcendental_algebraMap_iff (R := ℤ) (A := ℚ_[p]) (S := ℤ_[p])
      Subtype.coe_injective).1 ht⟩
  · have h5 : ‖t⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp hn))
    refine ⟨⟨t⁻¹, h5⟩, (transcendental_algebraMap_iff (R := ℤ) (A := ℚ_[p]) (S := ℤ_[p])
      Subtype.coe_injective).1 ?_⟩
    intro h; exact ht (IsAlgebraic.inv_iff.1 h)

noncomputable def f0 : ℤ_[p] := Classical.choose (exists_transc p)

theorem f0_transc : Transcendental ℤ (f0 p) := Classical.choose_spec (exists_transc p)

noncomputable def g0 : ℤ[X] →+* ℤ_[p] := (Polynomial.aeval (f0 p)).toRingHom

theorem g0_inj : Function.Injective (g0 p) := transcendental_iff_injective.1 (f0_transc p)

noncomputable def psi : ℤ[X] →+* ZMod p := (PadicInt.toZMod).comp (g0 p)

noncomputable def M0 : Ideal ℤ[X] := RingHom.ker (psi p)

instance M0_prime : (M0 p).IsPrime := RingHom.ker_isPrime _

theorem mem_M0 (a : ℤ[X]) : a ∈ M0 p ↔ ‖g0 p a‖ < 1 := by
  rw [M0, RingHom.mem_ker, psi, RingHom.comp_apply, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

abbrev R0 := Localization.AtPrime (M0 p)

theorem g0_unit (y : (M0 p).primeCompl) : IsUnit (g0 p y) := by
  rw [PadicInt.isUnit_iff]
  have h1 : ¬ ‖g0 p y‖ < 1 := fun h => y.2 ((mem_M0 p _).2 h)
  exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 h1)

noncomputable def gh : R0 p →+* ℤ_[p] := IsLocalization.lift (g0_unit p)

theorem gh_algebraMap (a : ℤ[X]) : gh p (algebraMap ℤ[X] (R0 p) a) = g0 p a :=
  IsLocalization.lift_eq _ a

theorem gh_isUnit (r : R0 p) (h : IsUnit (gh p r)) : IsUnit r := by
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (M0 p).primeCompl r
  rw [IsLocalization.AtPrime.isUnit_mk'_iff (R0 p) (M0 p)]
  have h1 : g0 p a = g0 p s * gh p (IsLocalization.mk' (R0 p) a s) :=
    (IsLocalization.lift_mk'_spec _ _ _ _).1 rfl
  have h2 : IsUnit (g0 p a) := h1 ▸ (g0_unit p s).mul h
  intro ha
  rw [PadicInt.isUnit_iff] at h2
  have := (mem_M0 p a).1 ha
  linarith


abbrev F0 := FractionRing ℤ[X]


theorem gq_inj : Function.Injective ((algebraMap ℤ_[p] ℚ_[p]).comp (g0 p)) :=
  (IsFractionRing.injective ℤ_[p] ℚ_[p]).comp (g0_inj p)

noncomputable def iota : F0 →+* ℚ_[p] := IsFractionRing.lift (gq_inj p)

theorem iota_algebraMap (r : R0 p) : iota p (algebraMap (R0 p) F0 r) = (gh p r : ℚ_[p]) := by
  have h : ((iota p).comp (algebraMap (R0 p) F0)) =
      ((algebraMap ℤ_[p] ℚ_[p]).comp (gh p)) := by
    apply IsLocalization.ringHom_ext (M0 p).primeCompl
    apply RingHom.ext
    intro a
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply ℤ[X] (R0 p) F0, gh_algebraMap]
    exact IsFractionRing.lift_algebraMap (gq_inj p) _
  exact congrArg (fun φ => φ r) h

noncomputable def A0 : ValuationSubring F0 where
  carrier := {x | ‖iota p x‖ ≤ 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_mul, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact (Padic.nonarchimedean _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simpa using ha
  mem_or_inv_mem' := by
    intro x
    simp only [Set.mem_ofPred_eq, map_inv₀, norm_inv]
    rcases le_total (‖iota p x‖) 1 with h | h
    · exact Or.inl h
    · exact Or.inr (inv_le_one_of_one_le₀ h)

theorem mem_A0 (x : F0) : x ∈ A0 p ↔ ‖iota p x‖ ≤ 1 := Iff.rfl

noncomputable def rho : R0 p →+* A0 p where
  toFun r := ⟨algebraMap (R0 p) F0 r, by
    rw [mem_A0, iota_algebraMap]; exact PadicInt.norm_le_one _⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

noncomputable instance algRA : Algebra (R0 p) (A0 p) := (rho p).toAlgebra

instance towerRAF : IsScalarTower (R0 p) (A0 p) F0 :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem iota_rho (r : R0 p) :
    iota p ((algebraMap (R0 p) (A0 p) r : A0 p) : F0) = (gh p r : ℚ_[p]) :=
  iota_algebraMap p r


theorem isUnit_of_norm (a : A0 p) (h : ‖iota p a‖ = 1) : IsUnit a := by
  have ha0 : (a : F0) ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at h; exact zero_ne_one h
  have hinv : (a : F0)⁻¹ ∈ A0 p := by
    rw [mem_A0, map_inv₀, norm_inv, h, inv_one]
  exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ ha0))

theorem norm_of_isUnit (a : A0 p) (h : IsUnit a) : ‖iota p a‖ = 1 := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  have h1 : ‖iota p a‖ * ‖iota p b‖ = 1 := by
    rw [← norm_mul, ← map_mul]
    have h2 : (a : F0) * (b : F0) = 1 := congrArg Subtype.val hb
    rw [h2, map_one, norm_one]
  have ha : ‖iota p a‖ ≤ 1 := a.2
  have hb' : ‖iota p b‖ ≤ 1 := b.2
  refine le_antisymm ha ?_
  nlinarith [mul_nonneg (norm_nonneg (iota p a)) (sub_nonneg.2 hb')]

theorem iota_p : iota p ((p : A0 p) : F0) = (p : ℚ_[p]) := by
  have h : ((p : A0 p) : F0) = (p : F0) := rfl
  rw [h, map_natCast]

theorem norm_pA : ‖iota p ((p : A0 p) : F0)‖ = (p : ℝ)⁻¹ := by rw [iota_p, Padic.norm_p]

theorem p_gt_one : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt

theorem exists_div (a : A0 p) (n : ℕ) (h : ‖iota p a‖ ≤ (p : ℝ) ^ (-(n : ℤ))) :
    ∃ b : A0 p, a = (p : A0 p) ^ n * b ∧ ‖iota p b‖ = ‖iota p a‖ * (p : ℝ) ^ n := by
  have hpr : (0 : ℝ) < p := lt_trans zero_lt_one (p_gt_one p)
  have hp0 : (p : F0) ≠ 0 := by
    intro h0
    have h1 := congrArg (iota p) h0
    rw [map_natCast, map_zero] at h1
    exact (Nat.cast_ne_zero.2 hp.out.ne_zero) h1
  have hn : ‖iota p ((a : F0) / (p : F0) ^ n)‖ = ‖iota p a‖ * (p : ℝ) ^ n := by
    rw [map_div₀, map_pow, map_natCast, norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
  refine ⟨⟨(a : F0) / (p : F0) ^ n, ?_⟩, ?_, hn⟩
  · rw [mem_A0, hn]
    calc ‖iota p a‖ * (p : ℝ) ^ n ≤ (p : ℝ) ^ (-(n : ℤ)) * (p : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = 1 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
  · apply Subtype.ext
    have h2 : (((p : A0 p) ^ n * ⟨(a : F0) / (p : F0) ^ n, by
        rw [mem_A0, hn]
        calc ‖iota p a‖ * (p : ℝ) ^ n ≤ (p : ℝ) ^ (-(n : ℤ)) * (p : ℝ) ^ n :=
              mul_le_mul_of_nonneg_right h (by positivity)
          _ = 1 := by rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]⟩ : A0 p) : F0)
        = (p : F0) ^ n * ((a : F0) / (p : F0) ^ n) := rfl
    rw [h2]
    field_simp

instance dvrA : IsDiscreteValuationRing (A0 p) := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  have hp1 : (1 : ℝ) < p := p_gt_one p
  have hpr : (0 : ℝ) < p := by linarith
  have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  refine ⟨(p : A0 p), ?_, ?_⟩
  · rw [irreducible_iff]
    refine ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have h1 := norm_of_isUnit p _ hu
      rw [norm_pA] at h1
      linarith
    · by_contra hcon
      rw [not_or] at hcon
      have key : ∀ c : A0 p, ¬ IsUnit c → ‖iota p c‖ ≤ (p : ℝ)⁻¹ := by
        intro c hc
        have h1 : ‖iota p c‖ < 1 := lt_of_le_of_ne c.2 (fun h => hc (isUnit_of_norm p c h))
        have h2 := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (iota p c) (-1)).2 (by simpa using h1)
        simpa using h2
      have h1 := key a hcon.1
      have h2 := key b hcon.2
      have h3 : ‖iota p ((p : A0 p) : F0)‖ = ‖iota p a‖ * ‖iota p b‖ := by
        rw [hab, ← norm_mul, ← map_mul]; rfl
      rw [norm_pA] at h3
      have h4 : ‖iota p a‖ * ‖iota p b‖ ≤ (p : ℝ)⁻¹ * (p : ℝ)⁻¹ :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      nlinarith [inv_pos.2 hpr]
  · intro x hx
    have hx0 : iota p (x : F0) ≠ 0 := by
      intro h0
      apply hx
      apply Subtype.ext
      apply (iota p).injective
      rw [h0]
      exact (map_zero _).symm
    have hval : 0 ≤ (iota p (x : F0)).valuation := (Padic.norm_le_one_iff_val_nonneg _).1 x.2
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hval
    have hnorm : ‖iota p (x : F0)‖ = (p : ℝ) ^ (-(n : ℤ)) := by
      rw [Padic.norm_eq_zpow_neg_valuation hx0, hn]
    obtain ⟨b, hb, hbn⟩ := exists_div p x n hnorm.le
    have hbu : IsUnit b := by
      apply isUnit_of_norm
      rw [hbn, hnorm, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    refine ⟨n, ?_⟩
    obtain ⟨u, rfl⟩ := hbu
    exact ⟨u, hb.symm⟩

instance localRA : IsLocalHom (algebraMap (R0 p) (A0 p)) := by
  constructor
  intro r hr
  apply gh_isUnit
  rw [PadicInt.isUnit_iff]
  have h1 := norm_of_isUnit p _ hr
  rw [iota_rho] at h1
  exact h1

theorem pA_mem : (p : A0 p) ∈ IsLocalRing.maximalIdeal (A0 p) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h1 := norm_of_isUnit p _ hu
  rw [norm_pA] at h1
  have h2 := inv_lt_one_of_one_lt₀ (p_gt_one p)
  linarith

theorem mem_max_pow (a : A0 p) (n : ℕ) (h : ‖iota p a‖ ≤ (p : ℝ) ^ (-(n : ℤ))) :
    a ∈ IsLocalRing.maximalIdeal (A0 p) ^ n := by
  obtain ⟨b, hb, -⟩ := exists_div p a n h
  rw [hb]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (pA_mem p) n)

theorem g0_X_sub_C (c : ℤ) : g0 p (X - C c) = f0 p - (c : ℤ_[p]) := by
  simp [g0]

noncomputable def cc (n : ℕ) : ℤ := ((f0 p).appr n : ℤ)

theorem norm_g0_cc (n : ℕ) : ‖g0 p (X - C (cc p n))‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  rw [g0_X_sub_C, PadicInt.norm_le_pow_iff_mem_span_pow]
  have h1 := PadicInt.appr_spec n (f0 p)
  simpa [cc] using h1

theorem X_sub_mem_M0 (n : ℕ) (hn : 1 ≤ n) : X - C (cc p n) ∈ M0 p := by
  rw [mem_M0]
  refine lt_of_le_of_lt (norm_g0_cc p n) ?_
  rw [zpow_neg, zpow_natCast]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (p_gt_one p) (by omega))

theorem Cp_mem_M0 : (C (p : ℤ) : ℤ[X]) ∈ M0 p := by
  rw [mem_M0]
  have h1 : g0 p (C (p : ℤ)) = (p : ℤ_[p]) := by simp [g0]
  rw [h1, PadicInt.norm_p]
  exact inv_lt_one_of_one_lt₀ (p_gt_one p)

theorem dim_R0 : ringKrullDim (R0 p) = 2 := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (M0 p) (R0 p)]
  apply le_antisymm
  · have h1 : ((M0 p).height : WithBot ℕ∞) ≤ ringKrullDim ℤ[X] :=
      Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top inferInstance)
    rw [Polynomial.ringKrullDim_of_isNoetherianRing,
      IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField] at h1
    exact h1.trans (le_of_eq (by norm_num))
  · have hQ : (Ideal.span {(X - C (cc p 1) : ℤ[X])}).IsPrime :=
      (Ideal.span_singleton_prime (X_sub_C_ne_zero _)).2 (prime_X_sub_C _)
    have hbot : (⊥ : Ideal ℤ[X]).IsPrime := Ideal.isPrime_bot
    have hlt1 : (⊥ : Ideal ℤ[X]) < Ideal.span {(X - C (cc p 1) : ℤ[X])} := by
      rw [bot_lt_iff_ne_bot, Ne, Ideal.span_singleton_eq_bot]
      exact X_sub_C_ne_zero _
    have hlt2 : Ideal.span {(X - C (cc p 1) : ℤ[X])} < M0 p := by
      refine lt_of_le_of_ne ?_ ?_
      · rw [Ideal.span_le, Set.singleton_subset_iff]; exact X_sub_mem_M0 p 1 le_rfl
      · intro heq
        have h5 := Cp_mem_M0 p
        rw [← heq, Ideal.mem_span_singleton, Polynomial.dvd_iff_isRoot, IsRoot, eval_C] at h5
        exact hp.out.ne_zero (by exact_mod_cast h5)
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt1
    have h2 := Ideal.height_add_one_le_of_lt_of_isPrime hlt2
    have h3 : (2 : ℕ∞) ≤ (M0 p).height := by
      calc (2 : ℕ∞) = 0 + 1 + 1 := by norm_num
        _ ≤ (⊥ : Ideal ℤ[X]).height + 1 + 1 := by gcongr; exact zero_le
        _ ≤ (Ideal.span {(X - C (cc p 1) : ℤ[X])}).height + 1 := by gcongr
        _ ≤ (M0 p).height := h2
    exact WithBot.coe_le_coe.2 h3

open IsLocalRing

theorem evalₐ_factor {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (hle : m ≤ n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I m x := by
  induction x using AdicCompletion.induction_on with
  | h c =>
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk]
    exact AdicCompletion.Ideal.mk_eq_mk I hle c

theorem max_le_comap (n : ℕ) : maximalIdeal (R0 p) ^ n ≤
    Ideal.comap (algebraMap (R0 p) (A0 p)) (maximalIdeal (A0 p) ^ n) := by
  have h : maximalIdeal (R0 p) ≤
      Ideal.comap (algebraMap (R0 p) (A0 p)) (maximalIdeal (A0 p)) :=
    ((IsLocalRing.local_hom_TFAE (algebraMap (R0 p) (A0 p))).out 0 3).1 (localRA p)
  exact (Ideal.pow_right_mono h n).trans (Ideal.le_comap_pow _ n)

noncomputable def phiN (n : ℕ) : AdicCompletion (maximalIdeal (R0 p)) (R0 p) →+*
    (A0 p) ⧸ (maximalIdeal (A0 p)) ^ n :=
  (Ideal.quotientMap _ (algebraMap (R0 p) (A0 p)) (max_le_comap p n)).comp
    (AdicCompletion.evalₐ (maximalIdeal (R0 p)) n).toRingHom

theorem phiN_apply (n : ℕ) (x : AdicCompletion (maximalIdeal (R0 p)) (R0 p)) (r : R0 p)
    (h : AdicCompletion.evalₐ (maximalIdeal (R0 p)) n x = Ideal.Quotient.mk _ r) :
    phiN p n x = Ideal.Quotient.mk _ (algebraMap (R0 p) (A0 p) r) := by
  have h1 : phiN p n x = Ideal.quotientMap _ (algebraMap (R0 p) (A0 p)) (max_le_comap p n)
      (AdicCompletion.evalₐ (maximalIdeal (R0 p)) n x) := rfl
  rw [h1, h, Ideal.quotientMap_mk]

theorem phiN_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal (A0 p)) hle).comp (phiN p n) = phiN p m := by
  apply RingHom.ext
  intro x
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal (R0 p)) n x)
  have hm : AdicCompletion.evalₐ (maximalIdeal (R0 p)) m x = Ideal.Quotient.mk _ r := by
    rw [← evalₐ_factor _ hle x, ← hr, Ideal.Quotient.factor_mk]
  rw [RingHom.comp_apply, phiN_apply p n x r hr.symm, phiN_apply p m x r hm,
    Ideal.Quotient.factor_mk]

noncomputable def phi : AdicCompletion (maximalIdeal (R0 p)) (R0 p) →+*
    AdicCompletion (maximalIdeal (A0 p)) (A0 p) :=
  AdicCompletion.liftRingHom (maximalIdeal (A0 p)) (phiN p) (fun hle => phiN_compat p hle)

theorem phi_spec (n : ℕ) (x : AdicCompletion (maximalIdeal (R0 p)) (R0 p)) (r : R0 p)
    (h : AdicCompletion.evalₐ (maximalIdeal (R0 p)) n x = Ideal.Quotient.mk _ r) :
    AdicCompletion.evalₐ (maximalIdeal (A0 p)) n (phi p x) =
      Ideal.Quotient.mk _ (algebraMap (R0 p) (A0 p) r) := by
  rw [phi, AdicCompletion.evalₐ_liftRingHom]
  exact phiN_apply p n x r h

theorem algCp_mem : algebraMap ℤ[X] (R0 p) (C (p : ℤ)) ∈ maximalIdeal (R0 p) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  exact Ideal.mem_map_of_mem _ (Cp_mem_M0 p)

theorem cc_succ (n : ℕ) : ∃ k : ℤ, cc p (n + 1) - cc p n = (p : ℤ) ^ n * k := by
  obtain ⟨k, hk⟩ := PadicInt.dvd_appr_sub_appr (f0 p) n (n + 1) (Nat.le_succ n)
  refine ⟨k, ?_⟩
  simp only [cc]
  rw [← Nat.cast_sub (PadicInt.appr_mono (f0 p) (Nat.le_succ n)), hk]
  push_cast
  ring

noncomputable def cs : AdicCompletion.AdicCauchySequence (maximalIdeal (R0 p)) (R0 p) :=
  AdicCompletion.AdicCauchySequence.mk _ _
    (fun n => algebraMap ℤ[X] (R0 p) (X - C (cc p n))) (by
      intro n
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      obtain ⟨k, hk⟩ := cc_succ p n
      have h1 : algebraMap ℤ[X] (R0 p) (X - C (cc p n)) -
          algebraMap ℤ[X] (R0 p) (X - C (cc p (n + 1))) =
          (algebraMap ℤ[X] (R0 p) (C (p : ℤ))) ^ n * algebraMap ℤ[X] (R0 p) (C k) := by
        rw [← map_sub, ← map_pow, ← map_mul, ← C_pow, ← C_mul, ← hk]
        congr 1
        simp only [C_sub]
        ring
      rw [h1]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (algCp_mem p) n))

noncomputable def x0 : AdicCompletion (maximalIdeal (R0 p)) (R0 p) :=
  AdicCompletion.mk (maximalIdeal (R0 p)) (R0 p) (cs p)

theorem evalₐ_x0 (n : ℕ) : AdicCompletion.evalₐ (maximalIdeal (R0 p)) n (x0 p) =
    Ideal.Quotient.mk _ (algebraMap ℤ[X] (R0 p) (X - C (cc p n))) := by
  rw [x0, AdicCompletion.evalₐ_mk]
  rfl

theorem phi_x0 : phi p (x0 p) = 0 := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [phi_spec p n (x0 p) _ (evalₐ_x0 p n), map_zero, Ideal.Quotient.eq_zero_iff_mem]
  apply mem_max_pow
  rw [iota_rho, gh_algebraMap]
  exact norm_g0_cc p n

theorem deriv_M0_sq (a : ℤ[X]) (ha : a ∈ M0 p ^ 2) : psi p (derivative a) = 0 := by
  rw [pow_two] at ha
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro m hm n hn
    have h1 : psi p m = 0 := hm
    have h2 : psi p n = 0 := hn
    rw [derivative_mul, map_add, map_mul, map_mul, h1, h2]
    ring
  · intro x y hx hy
    rw [derivative_add, map_add, hx, hy, add_zero]

theorem x0_ne_zero : x0 p ≠ 0 := by
  intro h
  have h1 : AdicCompletion.evalₐ (maximalIdeal (R0 p)) 2 (x0 p) = 0 := by rw [h, map_zero]
  rw [evalₐ_x0, Ideal.Quotient.eq_zero_iff_mem, ← Localization.AtPrime.map_eq_maximalIdeal,
    ← Ideal.map_pow, IsLocalization.mem_map_algebraMap_iff (M0 p).primeCompl] at h1
  obtain ⟨⟨a, s⟩, has⟩ := h1
  rw [← map_mul] at has
  have h2 : (X - C (cc p 2)) * (s : ℤ[X]) = (a : ℤ[X]) :=
    IsLocalization.injective (R0 p) (Ideal.primeCompl_le_nonZeroDivisors (M0 p)) has
  have h3 := deriv_M0_sq p _ a.2
  have h4 : psi p (X - C (cc p 2)) = 0 := X_sub_mem_M0 p 2 (by norm_num)
  have h5 : psi p (s : ℤ[X]) ≠ 0 := s.2
  rw [← h2, derivative_mul, map_add, map_mul, map_mul, h4] at h3
  simp at h3
  exact h5 h3

end OMA250398

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250398.main) := by
  intro h
  have h1 := h (OMA250398.R0 2) (OMA250398.A0 2) OMA250398.F0 (OMA250398.dim_R0 2)
    (OMA250398.phi 2) (OMA250398.phi_spec 2)
  exact OMA250398.x0_ne_zero 2 (h1 (by rw [OMA250398.phi_x0, map_zero]))
