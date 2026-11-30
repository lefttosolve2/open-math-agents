import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2

/-! Proof of step `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1`:
isomorphism invariance of the Hasse-Weil L-function of an elliptic curve over `ℚ`
under admissible Weierstrass variable changes `C • E`. -/

namespace OMA.Proof_weakBSD_R1_H3_R1_H2_R2_H1

open WeierstrassCurve Polynomial IsLocalRing IsDiscreteValuationRing
open WithZero Multiplicative IsDedekindDomain.HeightOneSpectrum

section LocalInvariance

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma exists_lift_of_valuation_le_one {a : K}
    (ha : valuation K (maximalIdeal R) a ≤ 1) : ∃ r : R, algebraMap R K r = a := by
  by_cases ha0 : a = 0
  · exact ⟨0, by simp [ha0]⟩
  · obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) a
    dsimp only at hrs
    have hs0 : (s : R) ≠ 0 := nonZeroDivisors.ne_zero s.2
    have hspec : a * algebraMap R K (s : R) = algebraMap R K r := by
      rw [← hrs, mul_comm, IsLocalization.mk'_spec']
    have hval : valuation K (maximalIdeal R) (algebraMap R K r) ≤
        valuation K (maximalIdeal R) (algebraMap R K (s : R)) := by
      calc valuation K (maximalIdeal R) (algebraMap R K r)
          = valuation K (maximalIdeal R) a *
              valuation K (maximalIdeal R) (algebraMap R K (s : R)) := by
            rw [← map_mul, hspec]
        _ ≤ 1 * valuation K (maximalIdeal R) (algebraMap R K (s : R)) :=
            mul_le_mul_left ha _
        _ = valuation K (maximalIdeal R) (algebraMap R K (s : R)) := one_mul _
    have hdvd : (s : R) ∣ r := by
      by_cases hr0 : r = 0
      · exact ⟨0, by simp [hr0]⟩
      obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
      obtain ⟨m, u, hsu⟩ := eq_unit_mul_pow_irreducible hs0 hϖ
      obtain ⟨n, w, hrw⟩ := eq_unit_mul_pow_irreducible hr0 hϖ
      have hval_irred : valuation K (maximalIdeal R) (algebraMap R K ϖ) < 1 := by
        rw [valuation_lt_one_iff_mem]
        exact (IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit
      have hval_irred_pos : 0 < valuation K (maximalIdeal R) (algebraMap R K ϖ) := by
        rw [zero_lt_iff, ne_eq, Valuation.zero_iff, map_eq_zero_iff _ (IsFractionRing.injective R K)]
        exact hϖ.ne_zero
      have hunit_val : ∀ (v : Rˣ), valuation K (maximalIdeal R) (algebraMap R K (v : R)) = 1 := by
        intro v
        apply le_antisymm (valuation_le_one _ _)
        by_contra hlt
        have hmem := (valuation_lt_one_iff_mem (maximalIdeal R) (v : R)).mp (lt_of_not_ge hlt)
        exact (IsLocalRing.mem_maximalIdeal _).mp hmem v.isUnit
      have hmn : m ≤ n := by
        by_contra hlt
        push Not at hlt
        rw [hsu, hrw] at hval
        simp only [map_mul, map_pow, hunit_val, one_mul] at hval
        have hpow_lt : valuation K (maximalIdeal R) (algebraMap R K ϖ) ^ m <
            valuation K (maximalIdeal R) (algebraMap R K ϖ) ^ n :=
          pow_lt_pow_right_of_lt_one₀ hval_irred_pos hval_irred hlt
        exact not_lt_of_ge hval hpow_lt
      refine ⟨(w : R) * ((u⁻¹ : Rˣ) : R) * ϖ ^ (n - m), ?_⟩
      have hpow_eq : ϖ ^ m * ϖ ^ (n - m) = ϖ ^ n := by rw [← pow_add, Nat.add_sub_of_le hmn]
      have hu1 : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u
      rw [hrw, hsu]
      calc (w : R) * ϖ ^ n = (w : R) * (ϖ ^ m * ϖ ^ (n - m)) := by rw [hpow_eq]
        _ = ((u : R) * ((u⁻¹ : Rˣ) : R)) * (w : R) * (ϖ ^ m * ϖ ^ (n - m)) := by rw [hu1, one_mul]
        _ = (u : R) * ϖ ^ m * ((w : R) * ((u⁻¹ : Rˣ) : R) * ϖ ^ (n - m)) := by ring
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q, ?_⟩
    have hsK : algebraMap R K (s : R) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R K)]
      exact hs0
    apply mul_right_cancel₀ hsK
    rw [hspec, hq, map_mul, mul_comm]

private lemma valuation_le_one_of_exists_lift {a : K} (h : ∃ r : R, algebraMap R K r = a) :
    valuation K (maximalIdeal R) a ≤ 1 := by
  obtain ⟨r, rfl⟩ := h
  exact valuation_le_one (maximalIdeal R) r

private lemma valuation_two_or_three_eq_one :
    valuation K (maximalIdeal R) (2 : K) = 1 ∨ valuation K (maximalIdeal R) (3 : K) = 1 := by
  have h2 : valuation K (maximalIdeal R) (2 : K) ≤ 1 := by
    simpa only [map_ofNat] using valuation_le_one (K := K) (maximalIdeal R) (2 : R)
  have h3 : valuation K (maximalIdeal R) (3 : K) ≤ 1 := by
    simpa only [map_ofNat] using valuation_le_one (K := K) (maximalIdeal R) (3 : R)
  by_contra h
  push Not at h
  have h2lt : valuation K (maximalIdeal R) (2 : K) < 1 := lt_of_le_of_ne h2 h.1
  have h3lt : valuation K (maximalIdeal R) (3 : K) < 1 := lt_of_le_of_ne h3 h.2
  have h1 : valuation K (maximalIdeal R) ((3 : K) - (2 : K)) < 1 :=
    (Valuation.map_sub _ _ _).trans_lt (max_lt h3lt h2lt)
  norm_num at h1

private lemma variableChange_lift_of_isIntegral {W : WeierstrassCurve K} [IsIntegral R W]
    (D : VariableChange K) [IsIntegral R (D • W)]
    (hu : valuation K (maximalIdeal R) (D.u : K) = 1) :
    ∃ D_R : VariableChange R, D_R.baseChange K = D := by
  let v := valuation K (maximalIdeal R)
  have hmul_one : ∀ {a b : ℤᵐ⁰}, b ≤ 1 → a * b ≤ a :=
    fun h => (mul_le_mul_right h _).trans_eq (mul_one _)
  have hone_mul : ∀ {a b : ℤᵐ⁰}, a ≤ 1 → a * b ≤ b :=
    fun h => (mul_le_mul_left h _).trans_eq (one_mul _)
  have hmul_lt_l : ∀ {a b c : ℤᵐ⁰}, a < b → 0 < c → c * a < c * b :=
    fun hab hc => (mul_lt_mul_iff_right₀ hc).mpr hab
  have hmul_lt_r : ∀ {a b c : ℤᵐ⁰}, a < b → 0 < c → a * c < b * c :=
    fun hab hc => (mul_lt_mul_iff_left₀ hc).mpr hab
  have hmul_one_lt : ∀ {a b : ℤᵐ⁰}, 0 < a → 1 < b → a < a * b :=
    fun ha hb => by simpa using hmul_lt_l hb ha
  have hval_sub_right : ∀ {a b : K}, v a < v b → v (a - b) = v b := fun {a b} hab => by
    apply le_antisymm ((Valuation.map_sub _ _ _).trans (max_le hab.le le_rfl))
    by_contra hlt
    have h1 : v b ≤ max (v (a - b)) (v a) := by
      have hb : b = a - (a - b) := by ring
      conv_lhs => rw [hb]
      exact (Valuation.map_sub _ _ _).trans (max_le (le_max_right _ _) (le_max_left _ _))
    exact not_lt_of_ge h1 (max_lt (lt_of_not_ge hlt) hab)
  have hval_sub_left : ∀ {a b : K}, v b < v a → v (a - b) = v a := fun {a b} hab => by
    apply le_antisymm ((Valuation.map_sub _ _ _).trans (max_le le_rfl hab.le))
    by_contra hlt
    have h1 : v a ≤ max (v (a - b)) (v b) := by
      have ha : a = (a - b) + b := by ring
      conv_lhs => rw [ha]
      exact Valuation.map_add _ _ _
    exact not_lt_of_ge h1 (max_lt (lt_of_not_ge hlt) hab)
  have hv_le : ∀ x : K, (∃ r : R, algebraMap R K r = x) → v x ≤ 1 :=
    fun _ h => valuation_le_one_of_exists_lift R h
  have ha1 : v W.a₁ ≤ 1 := hv_le _ ⟨(integralModel R W).a₁, integralModel_a₁_eq R W⟩
  have ha2 : v W.a₂ ≤ 1 := hv_le _ ⟨(integralModel R W).a₂, integralModel_a₂_eq R W⟩
  have ha3 : v W.a₃ ≤ 1 := hv_le _ ⟨(integralModel R W).a₃, integralModel_a₃_eq R W⟩
  have ha4 : v W.a₄ ≤ 1 := hv_le _ ⟨(integralModel R W).a₄, integralModel_a₄_eq R W⟩
  have ha6 : v W.a₆ ≤ 1 := hv_le _ ⟨(integralModel R W).a₆, integralModel_a₆_eq R W⟩
  have ha1' : v (D • W).a₁ ≤ 1 := hv_le _ ⟨(integralModel R (D • W)).a₁, integralModel_a₁_eq R (D • W)⟩
  have ha2' : v (D • W).a₂ ≤ 1 := hv_le _ ⟨(integralModel R (D • W)).a₂, integralModel_a₂_eq R (D • W)⟩
  have ha3' : v (D • W).a₃ ≤ 1 := hv_le _ ⟨(integralModel R (D • W)).a₃, integralModel_a₃_eq R (D • W)⟩
  have ha4' : v (D • W).a₄ ≤ 1 := hv_le _ ⟨(integralModel R (D • W)).a₄, integralModel_a₄_eq R (D • W)⟩
  have ha6' : v (D • W).a₆ ≤ 1 := hv_le _ ⟨(integralModel R (D • W)).a₆, integralModel_a₆_eq R (D • W)⟩
  have hu_pow : ∀ k : ℕ, v ((D.u : K) ^ k) = 1 := fun k => by rw [map_pow, hu, one_pow]
  have hu_ne : (D.u : K) ≠ 0 := D.u.ne_zero
  have he1 : v (W.a₁ + 2 * D.s) ≤ 1 := by
    have eq1 : (D.u : K) * (D • W).a₁ = W.a₁ + 2 * D.s := by
      simp only [variableChange_def, Units.val_inv_eq_inv_val]
      field_simp [hu_ne]
    rw [← eq1, map_mul, hu, one_mul]; exact ha1'
  have he2 : v (W.a₂ - D.s * W.a₁ + 3 * D.r - D.s ^ 2) ≤ 1 := by
    have eq2 : (D.u : K) ^ 2 * (D • W).a₂ = W.a₂ - D.s * W.a₁ + 3 * D.r - D.s ^ 2 := by
      simp only [variableChange_def, Units.val_inv_eq_inv_val]
      field_simp [hu_ne]
    rw [← eq2, map_mul, hu_pow 2, one_mul]; exact ha2'
  have he3 : v (W.a₃ + D.r * W.a₁ + 2 * D.t) ≤ 1 := by
    have eq3 : (D.u : K) ^ 3 * (D • W).a₃ = W.a₃ + D.r * W.a₁ + 2 * D.t := by
      simp only [variableChange_def, Units.val_inv_eq_inv_val]
      field_simp [hu_ne]
    rw [← eq3, map_mul, hu_pow 3, one_mul]; exact ha3'
  have he4 : v (W.a₄ - D.s * W.a₃ + 2 * D.r * W.a₂ - (D.t + D.r * D.s) * W.a₁ +
      3 * D.r ^ 2 - 2 * D.s * D.t) ≤ 1 := by
    have eq4 : (D.u : K) ^ 4 * (D • W).a₄ = W.a₄ - D.s * W.a₃ + 2 * D.r * W.a₂ -
        (D.t + D.r * D.s) * W.a₁ + 3 * D.r ^ 2 - 2 * D.s * D.t := by
      simp only [variableChange_def, Units.val_inv_eq_inv_val]
      field_simp [hu_ne]
    rw [← eq4, map_mul, hu_pow 4, one_mul]; exact ha4'
  have he6 : v (W.a₆ + D.r * W.a₄ + D.r ^ 2 * W.a₂ + D.r ^ 3 - D.t * W.a₃ - D.t ^ 2 -
      D.r * D.t * W.a₁) ≤ 1 := by
    have eq6 : (D.u : K) ^ 6 * (D • W).a₆ = W.a₆ + D.r * W.a₄ + D.r ^ 2 * W.a₂ + D.r ^ 3 -
        D.t * W.a₃ - D.t ^ 2 - D.r * D.t * W.a₁ := by
      simp only [variableChange_def, Units.val_inv_eq_inv_val]
      field_simp [hu_ne]
    rw [← eq6, map_mul, hu_pow 6, one_mul]; exact ha6'
  have h2le : v (2 : K) ≤ 1 := by simpa only [map_ofNat] using valuation_le_one (K := K) (maximalIdeal R) (2 : R)
  have h3le : v (3 : K) ≤ 1 := by simpa only [map_ofNat] using valuation_le_one (K := K) (maximalIdeal R) (3 : R)
  set x := v D.r
  set y := v D.s
  set z := v D.t
  have h2s : v (2 * D.s) ≤ 1 := by
    have : 2 * D.s = (W.a₁ + 2 * D.s) - W.a₁ := by ring
    rw [this]; exact (Valuation.map_sub _ _ _).trans (max_le he1 ha1)
  have h2t : v (2 * D.t) ≤ max 1 x := by
    have : 2 * D.t = (W.a₃ + D.r * W.a₁ + 2 * D.t) - W.a₃ - D.r * W.a₁ := by ring
    rw [this]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · exact (Valuation.map_sub _ _ _).trans (max_le (he3.trans (le_max_left _ _))
        (ha3.trans (le_max_left _ _)))
    · rw [map_mul]; exact (hmul_one ha1).trans (le_max_right 1 x)
  have hs2_3r : v (D.s ^ 2 - 3 * D.r) ≤ max 1 y := by
    have : D.s ^ 2 - 3 * D.r = W.a₂ - D.s * W.a₁ - (W.a₂ - D.s * W.a₁ + 3 * D.r - D.s ^ 2) := by ring
    rw [this]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ (he2.trans (le_max_left _ _)))
    refine (Valuation.map_sub _ _ _).trans (max_le (ha2.trans (le_max_left _ _)) ?_)
    rw [map_mul]; exact (hmul_one ha1).trans (le_max_right 1 y)
  have hdiff6 : v (D.r ^ 3 - D.t ^ 2) ≤ max (max (max 1 x) (x ^ 2)) (max z (x * z)) := by
    have : D.r ^ 3 - D.t ^ 2 = (W.a₆ + D.r * W.a₄ + D.r ^ 2 * W.a₂ + D.r ^ 3 - D.t * W.a₃ -
        D.t ^ 2 - D.r * D.t * W.a₁) - W.a₆ - D.r * W.a₄ - D.r ^ 2 * W.a₂ + D.t * W.a₃ +
        D.r * D.t * W.a₁ := by ring
    rw [this]
    have hm1 : v (D.r * W.a₄) ≤ x := by rw [map_mul]; exact hmul_one ha4
    have hm2 : v (D.r ^ 2 * W.a₂) ≤ x ^ 2 := by rw [map_mul, map_pow]; exact hmul_one ha2
    have hm3 : v (D.t * W.a₃) ≤ z := by rw [map_mul]; exact hmul_one ha3
    have hm4 : v (D.r * D.t * W.a₁) ≤ x * z := by rw [map_mul, map_mul]; exact hmul_one ha1
    refine (Valuation.map_add _ _ _).trans (max_le ?_ (hm4.trans (le_trans (le_max_right _ _) (le_max_right _ _))))
    refine (Valuation.map_add _ _ _).trans (max_le ?_ (hm3.trans (le_trans (le_max_left _ _) (le_max_right _ _))))
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ (hm2.trans (le_trans (le_max_right _ _) (le_max_left _ _))))
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ (hm1.trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))))
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ (ha6.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))))
    exact he6.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hxz_le : x ≤ 1 ∧ z ≤ 1 := by
    by_contra hbad
    have hor : 1 < x ∨ 1 < z := by
      by_cases hx : x ≤ 1
      · right; exact lt_of_not_ge fun hz => hbad ⟨hx, hz⟩
      · left; exact lt_of_not_ge hx
    have hsq_lt : ∀ {a b : ℤᵐ⁰}, a < b → a ^ 2 < b ^ 2 := by
      intro a b hab
      rcases eq_or_ne a 0 with rfl | ha0
      · have hb0 : 0 < b := hab
        simpa [sq] using mul_pos hb0 hb0
      · have ha_pos : 0 < a := zero_lt_iff.mpr ha0
        have hb_pos : 0 < b := ha_pos.trans hab
        rw [sq, sq]
        exact (hmul_lt_r hab ha_pos).trans (hmul_lt_l hab hb_pos)
    have heq32 : x ^ 3 = z ^ 2 := by
      rcases lt_trichotomy (x ^ 3) (z ^ 2) with hlt | heq | hgt
      · exfalso
        have hz1 : 1 < z := by
          rcases hor with hx1 | hz1
          · have : 1 < z ^ 2 := lt_trans (one_lt_pow₀ hx1 (by decide)) hlt
            by_contra hzle
            have : z ^ 2 ≤ 1 := pow_le_one₀ zero_le (not_lt.mp hzle)
            exact not_lt_of_ge this ‹1 < z ^ 2›
          · exact hz1
        have hz_pos : 0 < z := zero_lt_one.trans hz1
        have hz2 : 1 < z ^ 2 := one_lt_pow₀ hz1 (by decide)
        have hlt_x : x < z ^ 2 := by
          by_cases hx1 : 1 ≤ x
          · exact lt_of_le_of_lt (le_self_pow₀ hx1 (by decide)) hlt
          · exact lt_trans (not_le.mp hx1) hz2
        have hlt_x2 : x ^ 2 < z ^ 2 := by
          by_contra hge
          push Not at hge
          have h1 : (z ^ 2) ^ 3 ≤ (x ^ 2) ^ 3 := pow_le_pow_left' hge 3
          have h2 : (x ^ 3) ^ 2 < (z ^ 2) ^ 2 := hsq_lt hlt
          have h3 : (z ^ 2) ^ 2 < (z ^ 2) ^ 3 :=
            (hmul_one_lt (pow_pos (zero_lt_one.trans hz2) 2) hz2).trans_eq (pow_succ (z ^ 2) 2).symm
          have h4 : (x ^ 2) ^ 3 = (x ^ 3) ^ 2 := by rw [← pow_mul, ← pow_mul]
          exact not_lt_of_ge h1 (h4 ▸ lt_trans h2 h3)
        have hlt_z : z < z ^ 2 := by rw [sq]; exact hmul_one_lt hz_pos hz1
        have hlt_xz : x * z < z ^ 2 := by
          by_contra hge
          push Not at hge
          have h1 : (z ^ 2) ^ 3 ≤ (x * z) ^ 3 := pow_le_pow_left' hge 3
          have h2 : (x * z) ^ 3 = x ^ 3 * z ^ 3 := mul_pow x z 3
          have h3 : x ^ 3 * z ^ 3 < z ^ 2 * z ^ 3 := hmul_lt_r hlt (pow_pos hz_pos 3)
          have h4 : z ^ 2 * z ^ 3 < (z ^ 2) ^ 3 := by
            have he : (z ^ 2) ^ 3 = (z ^ 2 * z ^ 3) * z := by
              rw [← pow_mul, ← pow_add, ← pow_succ]
            rw [he]
            exact hmul_one_lt (mul_pos (pow_pos hz_pos 2) (pow_pos hz_pos 3)) hz1
          exact not_lt_of_ge h1 (h2 ▸ lt_trans h3 h4)
        have hrhs : max (max (max 1 x) (x ^ 2)) (max z (x * z)) < z ^ 2 :=
          max_lt (max_lt (max_lt hz2 hlt_x) hlt_x2) (max_lt hlt_z hlt_xz)
        have hval_diff : v (D.r ^ 3 - D.t ^ 2) = z ^ 2 := by
          have hvlt : v (D.r ^ 3) < v (D.t ^ 2) := by simpa only [map_pow] using hlt
          simpa only [map_pow] using hval_sub_right hvlt
        exact not_lt_of_ge (hval_diff ▸ hdiff6) hrhs
      · exact heq
      · exfalso
        have hx1 : 1 < x := by
          rcases hor with hx1 | hz1
          · exact hx1
          · have : 1 < x ^ 3 := lt_trans (one_lt_pow₀ hz1 (by decide)) hgt
            by_contra hxle
            have : x ^ 3 ≤ 1 := pow_le_one₀ zero_le (not_lt.mp hxle)
            exact not_lt_of_ge this ‹1 < x ^ 3›
        have hx_pos : 0 < x := zero_lt_one.trans hx1
        have hx3 : 1 < x ^ 3 := one_lt_pow₀ hx1 (by decide)
        have hlt_x : x < x ^ 3 := by
          have he : x ^ 3 = x * x ^ 2 := by rw [pow_succ', sq]
          rw [he]; exact hmul_one_lt hx_pos (one_lt_pow₀ hx1 (by decide))
        have hlt_x2 : x ^ 2 < x ^ 3 :=
          (hmul_one_lt (pow_pos hx_pos 2) hx1).trans_eq (pow_succ x 2).symm
        have hlt_z : z < x ^ 3 := by
          by_cases hz1 : 1 ≤ z
          · exact lt_of_le_of_lt (le_self_pow₀ hz1 (by decide)) hgt
          · exact lt_trans (not_le.mp hz1) hx3
        have hlt_xz : x * z < x ^ 3 := by
          by_contra hge
          push Not at hge
          have h1 : (x ^ 3) ^ 2 ≤ (x * z) ^ 2 := pow_le_pow_left' hge 2
          have h2 : (x * z) ^ 2 = x ^ 2 * z ^ 2 := mul_pow x z 2
          have h3 : x ^ 2 * z ^ 2 < x ^ 2 * x ^ 3 := hmul_lt_l hgt (pow_pos hx_pos 2)
          have h4 : x ^ 2 * x ^ 3 < (x ^ 3) ^ 2 := by
            have he : (x ^ 3) ^ 2 = (x ^ 2 * x ^ 3) * x := by
              rw [← pow_mul, ← pow_add, ← pow_succ]
            rw [he]
            exact hmul_one_lt (mul_pos (pow_pos hx_pos 2) (pow_pos hx_pos 3)) hx1
          exact not_lt_of_ge h1 (h2 ▸ lt_trans h3 h4)
        have hrhs : max (max (max 1 x) (x ^ 2)) (max z (x * z)) < x ^ 3 :=
          max_lt (max_lt (max_lt hx3 hlt_x) hlt_x2) (max_lt hlt_z hlt_xz)
        have hval_diff : v (D.r ^ 3 - D.t ^ 2) = x ^ 3 := by
          have hvgt : v (D.t ^ 2) < v (D.r ^ 3) := by simpa only [map_pow] using hgt
          simpa only [map_pow] using hval_sub_left hvgt
        exact not_lt_of_ge (hval_diff ▸ hdiff6) hrhs
    have hx1 : 1 < x := by
      rcases hor with hx1 | hz1
      · exact hx1
      · by_contra hxle
        have : x ^ 3 ≤ 1 := pow_le_one₀ zero_le (not_lt.mp hxle)
        exact not_lt_of_ge (heq32 ▸ this) (one_lt_pow₀ hz1 (by decide))
    have hx_ne : x ≠ 0 := (zero_lt_one.trans hx1).ne'
    set w : ℤᵐ⁰ := z * x⁻¹
    have hw2 : w ^ 2 = x := by
      have : w ^ 2 * x ^ 2 = x * x ^ 2 := by
        calc w ^ 2 * x ^ 2 = (z * x⁻¹ * x) ^ 2 := by rw [← mul_pow]
          _ = z ^ 2 := by rw [mul_assoc, inv_mul_cancel₀ hx_ne, mul_one]
          _ = x ^ 3 := heq32.symm
          _ = x * x ^ 2 := by rw [pow_succ']
      exact mul_right_cancel₀ (pow_ne_zero 2 hx_ne) this
    have hw3 : w ^ 3 = z := by
      calc w ^ 3 = w ^ 2 * w := by rw [pow_succ]
        _ = x * (z * x⁻¹) := by rw [hw2]
        _ = z * (x * x⁻¹) := by rw [mul_left_comm]
        _ = z := by rw [mul_inv_cancel₀ hx_ne, mul_one]
    have hw1 : 1 < w := by
      by_contra hwle
      have : w ^ 2 ≤ 1 := pow_le_one₀ zero_le (not_lt.mp hwle)
      exact not_lt_of_ge (hw2 ▸ this) hx1
    have hw_pos : 0 < w := zero_lt_one.trans hw1
    have hyw : y ≤ w := by
      by_contra hygt
      push Not at hygt
      have hy1 : 1 < y := lt_trans hw1 hygt
      have h3r : v (3 * D.r) ≤ x := by rw [map_mul]; exact hone_mul h3le
      have hy2 : v (D.s ^ 2) ≤ max (max 1 y) x := by
        have : D.s ^ 2 = (D.s ^ 2 - 3 * D.r) + 3 * D.r := by ring
        rw [this]
        exact (Valuation.map_add _ _ _).trans (max_le (hs2_3r.trans (le_max_left _ _))
          (h3r.trans (le_max_right _ _)))
      have hmax : max (max 1 y) x < y ^ 2 := by
        have h1y : 1 < y ^ 2 := one_lt_pow₀ hy1 (by decide)
        have hyy : y < y ^ 2 := by rw [sq]; exact hmul_one_lt (zero_lt_one.trans hy1) hy1
        have hxy : x < y ^ 2 := by rw [← hw2]; exact hsq_lt hygt
        exact max_lt (max_lt h1y hyy) hxy
      rw [map_pow] at hy2
      exact not_lt_of_ge hy2 hmax
    rcases valuation_two_or_three_eq_one R (K := K) with hv2 | hv3
    · have hz_le : z ≤ w ^ 2 := by
        have h1 : z ≤ max 1 x := by
          have hv2' : v (2 : K) = 1 := hv2
          calc z = 1 * v D.t := (one_mul _).symm
            _ = v (2 : K) * v D.t := by rw [hv2']
            _ = v (2 * D.t) := (map_mul _ _ _).symm
            _ ≤ max 1 x := h2t
        rwa [max_eq_right hx1.le, ← hw2] at h1
      have hw23 : w ^ 2 < w ^ 3 := (hmul_one_lt (pow_pos hw_pos 2) hw1).trans_eq (pow_succ w 2).symm
      exact not_lt_of_ge (hw3 ▸ hz_le) hw23
    · have h3r2_eq : v (3 * D.r ^ 2) = w ^ 4 := by
        have hv3' : v (3 : K) = 1 := hv3
        rw [map_mul, hv3', one_mul, map_pow]
        change x ^ 2 = w ^ 4
        rw [← hw2, ← pow_mul]
      have h3r2_le : v (3 * D.r ^ 2) ≤ w ^ 3 := by
        have eq_3r2 : 3 * D.r ^ 2 = (W.a₄ - D.s * W.a₃ + 2 * D.r * W.a₂ -
            (D.t + D.r * D.s) * W.a₁ + 3 * D.r ^ 2 - 2 * D.s * D.t) - W.a₄ + D.s * W.a₃ -
            2 * D.r * W.a₂ + (D.t + D.r * D.s) * W.a₁ + 2 * D.s * D.t := by ring
        rw [eq_3r2]
        have hw13 : (1 : ℤᵐ⁰) ≤ w ^ 3 := (one_lt_pow₀ hw1 (by decide)).le
        have hw1_le : w ≤ w ^ 3 := le_self_pow₀ hw1.le (by decide)
        have hw2_le : w ^ 2 ≤ w ^ 3 :=
          (hmul_one_lt (pow_pos hw_pos 2) hw1).le.trans_eq (pow_succ w 2).symm
        have ht1 : v (D.s * W.a₃) ≤ w ^ 3 := by
          rw [map_mul]; exact (hmul_one ha3).trans (hyw.trans hw1_le)
        have ht2 : v (2 * D.r * W.a₂) ≤ w ^ 3 := by
          rw [map_mul, map_mul]
          have hx_le : x ≤ w ^ 3 := hw2 ▸ hw2_le
          exact (hmul_one ha2).trans ((hone_mul h2le).trans hx_le)
        have ht3 : v ((D.t + D.r * D.s) * W.a₁) ≤ w ^ 3 := by
          rw [map_mul]
          refine (hmul_one ha1).trans ((Valuation.map_add _ _ _).trans (max_le (hw3 ▸ le_rfl) ?_))
          rw [map_mul]
          change x * y ≤ w ^ 3
          rw [← hw2]
          calc w ^ 2 * y ≤ w ^ 2 * w := mul_le_mul_right hyw _
            _ = w ^ 3 := by rw [← pow_succ]
        have ht4 : v (2 * D.s * D.t) ≤ w ^ 3 := by
          rw [map_mul]; exact (hone_mul h2s).trans (hw3 ▸ le_rfl)
        refine (Valuation.map_add _ _ _).trans (max_le ?_ ht4)
        refine (Valuation.map_add _ _ _).trans (max_le ?_ ht3)
        refine (Valuation.map_sub _ _ _).trans (max_le ?_ ht2)
        refine (Valuation.map_add _ _ _).trans (max_le ?_ ht1)
        exact (Valuation.map_sub _ _ _).trans (max_le (he4.trans hw13) (ha4.trans hw13))
      have hw34 : w ^ 3 < w ^ 4 := (hmul_one_lt (pow_pos hw_pos 3) hw1).trans_eq (pow_succ w 3).symm
      exact not_lt_of_ge (h3r2_eq ▸ h3r2_le) hw34
  have hy_le : y ≤ 1 := by
    by_contra hygt
    push Not at hygt
    have h3r : v (3 * D.r) ≤ 1 := by rw [map_mul]; exact (hone_mul h3le).trans hxz_le.1
    have hy2 : v (D.s ^ 2) ≤ max (max 1 y) 1 := by
      have : D.s ^ 2 = (D.s ^ 2 - 3 * D.r) + 3 * D.r := by ring
      rw [this]
      exact (Valuation.map_add _ _ _).trans (max_le (hs2_3r.trans (le_max_left _ _))
        (h3r.trans (le_max_right _ _)))
    have hmax : max (max 1 y) 1 < y ^ 2 := by
      have h1y : 1 < y ^ 2 := one_lt_pow₀ hygt (by decide)
      have hyy : y < y ^ 2 := by rw [sq]; exact hmul_one_lt (zero_lt_one.trans hygt) hygt
      exact max_lt (max_lt h1y hyy) h1y
    rw [map_pow] at hy2
    exact not_lt_of_ge hy2 hmax
  obtain ⟨uR, huR⟩ := exists_lift_of_valuation_le_one R (le_of_eq hu)
  have hu_inv : v ((D.u⁻¹ : Kˣ) : K) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]
  obtain ⟨uR', huR'⟩ := exists_lift_of_valuation_le_one R (le_of_eq hu_inv)
  have hu_mul : uR * uR' = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_one, huR, huR', Units.val_inv_eq_inv_val, mul_inv_cancel₀ hu_ne]
  have hu_mul' : uR' * uR = 1 := mul_comm uR uR' ▸ hu_mul
  obtain ⟨rR, hrR⟩ := exists_lift_of_valuation_le_one R hxz_le.1
  obtain ⟨sR, hsR⟩ := exists_lift_of_valuation_le_one R hy_le
  obtain ⟨tR, htR⟩ := exists_lift_of_valuation_le_one R hxz_le.2
  refine ⟨⟨⟨uR, uR', hu_mul, hu_mul'⟩, rR, sR, tR⟩, ?_⟩
  ext
  · simpa [VariableChange.baseChange, VariableChange.map] using huR
  · simpa [VariableChange.baseChange, VariableChange.map] using hrR
  · simpa [VariableChange.baseChange, VariableChange.map] using hsR
  · simpa [VariableChange.baseChange, VariableChange.map] using htR

private lemma card_point_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    [W.IsElliptic] (σ : VariableChange F) :
    Nat.card (σ • W).toAffine.Point = Nat.card W.toAffine.Point := by
  have : (σ • W).IsElliptic := by
    rw [isElliptic_iff, variableChange_Δ]
    exact (σ.u⁻¹ ^ 12).isUnit.mul (W.isElliptic_iff.mp ‹W.IsElliptic›)
  have hEq : ∀ x y : F, (σ • W).toAffine.Equation x y ↔
      W.toAffine.Equation (σ.u ^ 2 * x + σ.r) (σ.u ^ 3 * y + σ.s * σ.u ^ 2 * x + σ.t) := by
    intro x y
    simp only [Affine.equation_iff, variableChange_def, Units.val_inv_eq_inv_val]
    have hu : (σ.u : F) ≠ 0 := σ.u.ne_zero
    have lhs_eq : (σ.u : F) ^ 6 * (y ^ 2 + (σ.u : F)⁻¹ * (W.a₁ + 2 * σ.s) * x * y +
        (σ.u : F)⁻¹ ^ 3 * (W.a₃ + σ.r * W.a₁ + 2 * σ.t) * y) -
        (σ.u : F) ^ 6 * (x ^ 3 + (σ.u : F)⁻¹ ^ 2 * (W.a₂ - σ.s * W.a₁ + 3 * σ.r - σ.s ^ 2) * x ^ 2 +
        (σ.u : F)⁻¹ ^ 4 * (W.a₄ - σ.s * W.a₃ + 2 * σ.r * W.a₂ - (σ.t + σ.r * σ.s) * W.a₁ +
          3 * σ.r ^ 2 - 2 * σ.s * σ.t) * x +
        (σ.u : F)⁻¹ ^ 6 * (W.a₆ + σ.r * W.a₄ + σ.r ^ 2 * W.a₂ + σ.r ^ 3 - σ.t * W.a₃ - σ.t ^ 2 -
          σ.r * σ.t * W.a₁)) =
        ((σ.u : F) ^ 3 * y + σ.s * (σ.u : F) ^ 2 * x + σ.t) ^ 2 +
        W.a₁ * ((σ.u : F) ^ 2 * x + σ.r) * ((σ.u : F) ^ 3 * y + σ.s * (σ.u : F) ^ 2 * x + σ.t) +
        W.a₃ * ((σ.u : F) ^ 3 * y + σ.s * (σ.u : F) ^ 2 * x + σ.t) -
        (((σ.u : F) ^ 2 * x + σ.r) ^ 3 + W.a₂ * ((σ.u : F) ^ 2 * x + σ.r) ^ 2 +
        W.a₄ * ((σ.u : F) ^ 2 * x + σ.r) + W.a₆) := by
      field_simp [hu]; ring
    constructor <;> intro h
    · have h' := congr_arg (fun z => (σ.u : F) ^ 6 * z) h
      linear_combination h' - lhs_eq
    · apply mul_left_cancel₀ (pow_ne_zero 6 hu)
      linear_combination h + lhs_eq
  let eXY : F × F ≃ F × F :=
    { toFun := fun p => ((σ.u : F) ^ 2 * p.1 + σ.r, (σ.u : F) ^ 3 * p.2 + σ.s * (σ.u : F) ^ 2 * p.1 + σ.t)
      invFun := fun q => ((σ.u : F)⁻¹ ^ 2 * (q.1 - σ.r),
        (σ.u : F)⁻¹ ^ 3 * (q.2 - σ.s * (q.1 - σ.r) - σ.t))
      left_inv := fun ⟨x, y⟩ => by
        ext <;> dsimp only
        · have hu : (σ.u : F) ≠ 0 := σ.u.ne_zero
          field_simp [hu]; ring
        · have hu : (σ.u : F) ≠ 0 := σ.u.ne_zero
          field_simp [hu]; ring
      right_inv := fun ⟨x, y⟩ => by
        ext <;> dsimp only
        · have hu : (σ.u : F) ≠ 0 := σ.u.ne_zero
          field_simp [hu]; ring
        · have hu : (σ.u : F) ≠ 0 := σ.u.ne_zero
          field_simp [hu]; ring }
  let eSub : {xy : F × F // (σ • W).toAffine.Equation xy.1 xy.2} ≃
      {xy : F × F // W.toAffine.Equation xy.1 xy.2} :=
    Equiv.subtypeEquiv eXY fun ⟨x, y⟩ => hEq x y
  have ePt : (σ • W).toAffine.Point ≃ W.toAffine.Point :=
    ((σ • W).toAffine.pointEquiv.trans eSub.optionCongr).trans W.toAffine.pointEquiv.symm
  exact Nat.card_congr ePt

private lemma splitPoly_variableChange {F : Type*} [Field F] (W : WeierstrassCurve F)
    (σ : VariableChange F) :
    let P (W : WeierstrassCurve F) : F[X] :=
      C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X - C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)
    (P (σ • W)).Splits ↔ (P W).Splits := by
  intro P
  have hu : (σ.u : F) ≠ 0 := σ.u.ne_zero
  have hcomp : C ((σ.u : F) ^ 6) * P (σ • W) =
      (P W).comp (C (σ.u : F) * X + C σ.s) := by
    simp only [P, sub_comp, add_comp, mul_comp, C_comp, X_comp, pow_comp]
    have hc2 : (σ.u : F) ^ 6 * (σ • W).c₄ = W.c₄ * (σ.u : F) ^ 2 := by
      rw [variableChange_c₄, Units.val_inv_eq_inv_val]; field_simp [hu]
    have hc1 : (σ.u : F) ^ 6 * ((σ • W).a₁ * (σ • W).c₄) =
        (2 * W.c₄ * σ.s + W.a₁ * W.c₄) * (σ.u : F) := by
      rw [variableChange_c₄, variableChange_def, Units.val_inv_eq_inv_val]
      dsimp only; field_simp [hu]; ring
    have hc0 : (σ.u : F) ^ 6 * (54 * (σ • W).b₆ - 3 * (σ • W).b₂ * (σ • W).b₄ +
        (σ • W).a₂ * (σ • W).c₄) =
        (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄) - W.c₄ * σ.s ^ 2 - W.a₁ * W.c₄ * σ.s := by
      simp only [c₄, b₂, b₄, b₆, variableChange_def, Units.val_inv_eq_inv_val]
      field_simp [hu]; ring
    rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      hc2, hc1, hc0]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have hdeg_le1 : ∀ a b : F, (C a * X + C b).degree ≤ 1 := fun a b => by
    refine (degree_add_le _ _).trans (max_le ?_ (degree_C_le.trans (by decide)))
    refine (degree_mul_le _ _).trans ?_
    calc (C a).degree + X.degree ≤ 0 + 1 := add_le_add degree_C_le (by simp)
      _ = 1 := zero_add 1
  constructor
  · intro hsp
    have h1 : (C ((σ.u : F) ^ 6) * P (σ • W)).Splits := (Splits.C _).mul hsp
    rw [hcomp] at h1
    have h2 : ((P W).comp (C (σ.u : F) * X + C σ.s)).comp
        (C (σ.u : F)⁻¹ * X + C (-((σ.u : F)⁻¹ * σ.s))) = P W := by
      rw [comp_assoc]
      have hlin : (C (σ.u : F) * X + C σ.s).comp
          (C (σ.u : F)⁻¹ * X + C (-((σ.u : F)⁻¹ * σ.s))) = X := by
        simp only [add_comp, mul_comp, C_comp, X_comp]
        rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hu, map_one, one_mul,
          ← map_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hu, one_mul, map_neg, neg_add_cancel_right]
      rw [hlin, comp_X]
    rw [← h2]
    exact h1.comp_of_degree_le_one (hdeg_le1 _ _)
  · intro hsp
    have h1 : ((P W).comp (C (σ.u : F) * X + C σ.s)).Splits :=
      hsp.comp_of_degree_le_one (hdeg_le1 _ _)
    rw [← hcomp] at h1
    have h2 : P (σ • W) = C (((σ.u : F) ^ 6)⁻¹) * (C ((σ.u : F) ^ 6) * P (σ • W)) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero 6 hu), map_one, one_mul]
    rw [h2]
    exact (Splits.C _).mul h1

private lemma localPolynomial_variableChange (W : WeierstrassCurve K) [W.IsElliptic]
    (σ : VariableChange K) :
    (σ • W).localPolynomial R = W.localPolynomial R := by
  classical
  let W₁ := W.minimal R
  let W₂ := (σ • W).minimal R
  let C₁ := (W.exists_isMinimal R).choose
  let C₂ := ((σ • W).exists_isMinimal R).choose
  have hW₁ : W₁ = C₁ • W := rfl
  have hW₂ : W₂ = C₂ • (σ • W) := rfl
  let D : VariableChange K := C₂ * σ * C₁⁻¹
  have hDW : W₂ = D • W₁ := by
    rw [hW₁, hW₂]; simp [D, mul_smul]
  have hW₁_ell : W₁.IsElliptic := by
    rw [hW₁, isElliptic_iff, variableChange_Δ]
    exact (C₁.u⁻¹ ^ 12).isUnit.mul (W.isElliptic_iff.mp ‹W.IsElliptic›)
  have hΔ_eq : valuation K (maximalIdeal R) W₂.Δ = valuation K (maximalIdeal R) W₁.Δ := by
    have hmin1 := (inferInstance : IsMinimal R W₁).val_Δ_maximal
    have hmin2 := (inferInstance : IsMinimal R W₂).val_Δ_maximal
    have hint2 : IsIntegral R (D • W₁) := hDW ▸ inferInstance
    have hW₁_eq : D⁻¹ • W₂ = W₁ := by rw [hDW, inv_smul_smul]
    have hint1 : IsIntegral R (D⁻¹ • W₂) := hW₁_eq ▸ inferInstance
    have h12 : valuation_Δ_aux R W₁ ≤ valuation_Δ_aux R W₂ →
        valuation_Δ_aux R W₂ ≤ valuation_Δ_aux R W₁ := by
      have := hmin1.2 hint2
      simpa only [one_smul, ← hDW] using this
    have h21 : valuation_Δ_aux R W₂ ≤ valuation_Δ_aux R W₁ →
        valuation_Δ_aux R W₁ ≤ valuation_Δ_aux R W₂ := by
      have := hmin2.2 hint1
      simpa only [one_smul, hW₁_eq] using this
    have heq : valuation_Δ_aux R W₂ = valuation_Δ_aux R W₁ := by
      rcases le_total (valuation_Δ_aux R W₁) (valuation_Δ_aux R W₂) with h | h
      · exact le_antisymm (h12 h) h
      · exact le_antisymm h (h21 h)
    have hv1 := valuation_Δ_aux_eq_of_isIntegral R W₁
    have hv2 := valuation_Δ_aux_eq_of_isIntegral R W₂
    rw [← hv2, ← hv1, heq]
  have hu : valuation K (maximalIdeal R) (D.u : K) = 1 := by
    have hΔ0 : valuation K (maximalIdeal R) W₁.Δ ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]
      exact (W₁.isElliptic_iff.mp hW₁_ell).ne_zero
    have hpow : valuation K (maximalIdeal R) (D.u : K)⁻¹ ^ 12 = 1 := by
      have h := hΔ_eq
      rw [hDW, variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val] at h
      exact mul_right_cancel₀ hΔ0 (h.trans (one_mul _).symm)
    have hinv : valuation K (maximalIdeal R) (D.u : K)⁻¹ = 1 := by
      rcases lt_trichotomy (valuation K (maximalIdeal R) (D.u : K)⁻¹) 1 with hlt | heq | hgt
      · exfalso
        have hlt1 : valuation K (maximalIdeal R) (D.u : K)⁻¹ ^ 12 < 1 :=
          pow_lt_one₀ zero_le hlt (by decide)
        exact hlt1.ne hpow
      · exact heq
      · exfalso
        have hgt1 : 1 < valuation K (maximalIdeal R) (D.u : K)⁻¹ ^ 12 :=
          one_lt_pow₀ hgt (by decide)
        exact hgt1.ne' hpow
    rw [map_inv₀, inv_eq_one] at hinv
    exact hinv
  have : IsIntegral R (D • W₁) := hDW ▸ inferInstance
  obtain ⟨D_R, hD_R⟩ := variableChange_lift_of_isIntegral R (W := W₁) D hu
  have hI_eq : integralModel R W₂ = D_R • integralModel R W₁ := by
    have hmap : ((integralModel R W₂)⁄K : WeierstrassCurve K) = (D_R • integralModel R W₁)⁄K := by
      rw [baseChange_integralModel_eq, baseChange, ← map_variableChange, ← baseChange,
        baseChange_integralModel_eq]
      have : D_R.map (algebraMap R K) = D := hD_R
      rw [this, hDW]
    have hinj := IsFractionRing.injective R K
    ext
    · exact hinj (by simpa [baseChange] using congr_arg WeierstrassCurve.a₁ hmap)
    · exact hinj (by simpa [baseChange] using congr_arg WeierstrassCurve.a₂ hmap)
    · exact hinj (by simpa [baseChange] using congr_arg WeierstrassCurve.a₃ hmap)
    · exact hinj (by simpa [baseChange] using congr_arg WeierstrassCurve.a₄ hmap)
    · exact hinj (by simpa [baseChange] using congr_arg WeierstrassCurve.a₆ hmap)
  have hred_eq : W₂.reduction R = (D_R.map (residue R)) • W₁.reduction R := by
    simp only [reduction, hI_eq, map_variableChange]
  have hc4_eq : valuation K (maximalIdeal R) W₂.c₄ = valuation K (maximalIdeal R) W₁.c₄ := by
    rw [hDW, variableChange_c₄, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀, hu,
      inv_one, one_pow, one_mul]
  have hgood : W₂.HasGoodReduction R ↔ W₁.HasGoodReduction R := by
    rw [hasGoodReduction_iff, hasGoodReduction_iff, hΔ_eq]
    exact ⟨fun h => ⟨inferInstance, h.2⟩, fun h => ⟨inferInstance, h.2⟩⟩
  have hmult : W₂.HasMultiplicativeReduction R ↔ W₁.HasMultiplicativeReduction R := by
    rw [hasMultiplicativeReduction_iff, hasMultiplicativeReduction_iff, hΔ_eq, hc4_eq]
    exact ⟨fun h => ⟨inferInstance, h.2.1, h.2.2⟩, fun h => ⟨inferInstance, h.2.1, h.2.2⟩⟩
  have hsplit : W₂.HasSplitMultiplicativeReduction R ↔ W₁.HasSplitMultiplicativeReduction R := by
    rw [hasSplitMultiplicativeReduction_iff, hasSplitMultiplicativeReduction_iff]
    have hmap_poly : ∀ (W : WeierstrassCurve K) [IsMinimal R W],
        Polynomial.map (algebraMap R (ResidueField R))
          (C (integralModel R W).c₄ * X ^ 2 + C ((integralModel R W).a₁ * (integralModel R W).c₄) * X -
            C (54 * (integralModel R W).b₆ - 3 * (integralModel R W).b₂ * (integralModel R W).b₄ +
              (integralModel R W).a₂ * (integralModel R W).c₄)) =
        C (W.reduction R).c₄ * X ^ 2 + C ((W.reduction R).a₁ * (W.reduction R).c₄) * X -
          C (54 * (W.reduction R).b₆ - 3 * (W.reduction R).b₂ * (W.reduction R).b₄ +
            (W.reduction R).a₂ * (W.reduction R).c₄) := by
      intro W _
      simp [reduction, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, map_sub, map_add, map_mul,
        map_ofNat]
    constructor
    · rintro ⟨hm, hs⟩
      refine ⟨hmult.mp hm, ?_⟩
      rw [hmap_poly W₁]
      rw [hmap_poly W₂, hred_eq] at hs
      exact (splitPoly_variableChange (W₁.reduction R) (D_R.map (residue R))).mp hs
    · rintro ⟨hm, hs⟩
      refine ⟨hmult.mpr hm, ?_⟩
      rw [hmap_poly W₂, hred_eq]
      rw [hmap_poly W₁] at hs
      exact (splitPoly_variableChange (W₁.reduction R) (D_R.map (residue R))).mpr hs
  simp only [localPolynomial]
  change (if W₂.HasGoodReduction R then _ else _) = (if W₁.HasGoodReduction R then _ else _)
  by_cases hg : W₁.HasGoodReduction R
  · have hg2 : W₂.HasGoodReduction R := hgood.mpr hg
    rw [if_pos hg2, if_pos hg]
    have : (W₁.reduction R).IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
    have hcard : Nat.card (W₂.reduction R).toAffine.Point =
        Nat.card (W₁.reduction R).toAffine.Point := by
      rw [hred_eq]
      exact card_point_variableChange (W₁.reduction R) (D_R.map (residue R))
    rw [hcard]
  · have hg2 : ¬ W₂.HasGoodReduction R := fun h => hg (hgood.mp h)
    rw [if_neg hg2, if_neg hg]
    by_cases hs : W₁.HasSplitMultiplicativeReduction R
    · rw [if_pos (hsplit.mpr hs), if_pos hs]
    · rw [if_neg (fun h => hs (hsplit.mp h)), if_neg hs]
      by_cases hm : W₁.HasMultiplicativeReduction R
      · rw [if_pos (hmult.mpr hm), if_pos hm]
      · rw [if_neg (fun h => hm (hmult.mp h)), if_neg hm]

end LocalInvariance

end OMA.Proof_weakBSD_R1_H3_R1_H2_R2_H1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2.H1 := by
  intro E hE C
  unfold WeierstrassCurve.LFunction
  congr 1
  funext p
  unfold WeierstrassCurve.localEulerFactor WeierstrassCurve.localPowerSeries
  congr 3
  have : (E.baseChange (p.adicCompletion ℚ)).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    change IsUnit (E.map (algebraMap ℚ (p.adicCompletion ℚ))).Δ
    rw [WeierstrassCurve.map_Δ]
    exact (E.isElliptic_iff.mp hE).map _
  have hbc : WeierstrassCurve.baseChange (C • E) (p.adicCompletion ℚ) =
      (C.map (algebraMap ℚ (p.adicCompletion ℚ))) •
        WeierstrassCurve.baseChange E (p.adicCompletion ℚ) :=
    (WeierstrassCurve.map_variableChange E C (algebraMap ℚ (p.adicCompletion ℚ))).symm
  rw [hbc]
  exact OMA.Proof_weakBSD_R1_H3_R1_H2_R2_H1.localPolynomial_variableChange
    (p.adicCompletionIntegers ℚ) (WeierstrassCurve.baseChange E (p.adicCompletion ℚ))
    (C.map (algebraMap ℚ (p.adicCompletion ℚ)))
