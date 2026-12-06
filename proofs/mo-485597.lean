import OMAStatements.S_mo_485597

open OMA.S_mo_485597

private abbrev g0 : G := Multiplicative.ofAdd (0 : ZMod 4)
private abbrev g1 : G := Multiplicative.ofAdd (1 : ZMod 4)
private abbrev g2 : G := Multiplicative.ofAdd (2 : ZMod 4)
private abbrev g3 : G := Multiplicative.ofAdd (3 : ZMod 4)

private def chiHom (ζ : ℂ) (hζ : ζ ^ 4 = 1) : G →* ℂ where
  toFun g := ζ ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' x y := by
    have hmul : Multiplicative.toAdd (x * y) = Multiplicative.toAdd x + Multiplicative.toAdd y := rfl
    rw [hmul, ZMod.val_add]
    set a := (Multiplicative.toAdd x).val
    set b := (Multiplicative.toAdd y).val
    have ha : a < 4 := (Multiplicative.toAdd x).val_lt
    have hb : b < 4 := (Multiplicative.toAdd y).val_lt
    by_cases h : a + b < 4
    · rw [Nat.mod_eq_of_lt h, pow_add]
    · have hmod : (a + b) % 4 = a + b - 4 := by omega
      rw [hmod]
      calc ζ ^ (a + b - 4) = ζ ^ (a + b - 4) * 1 := (mul_one _).symm
        _ = ζ ^ (a + b - 4) * ζ ^ 4 := by rw [hζ]
        _ = ζ ^ (a + b - 4 + 4) := (pow_add _ _ _).symm
        _ = ζ ^ (a + b) := by rw [Nat.sub_add_cancel (by omega)]
        _ = ζ ^ a * ζ ^ b := pow_add _ _ _

private noncomputable def evC (ζ : ℂ) (hζ : ζ ^ 4 = 1) : MonoidAlgebra ℂ G →+* ℂ :=
  (MonoidAlgebra.lift ℂ ℂ G (chiHom ζ hζ)).toRingHom

private lemma evC_single (ζ : ℂ) (hζ : ζ ^ 4 = 1) (g : G) (c : ℂ) :
    evC ζ hζ (MonoidAlgebra.single g c) = c * ζ ^ (Multiplicative.toAdd g).val := by
  dsimp only [evC]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidAlgebra.lift_single]
  rfl

private lemma g_cases (g : G) : g = g0 ∨ g = g1 ∨ g = g2 ∨ g = g3 := by
  have hz4 : ∀ t : ZMod 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
  rcases hz4 (Multiplicative.toAdd g) with h | h | h | h
  · left; exact Multiplicative.toAdd.injective h
  · right; left; exact Multiplicative.toAdd.injective h
  · right; right; left; exact Multiplicative.toAdd.injective h
  · right; right; right; exact Multiplicative.toAdd.injective h

private lemma evC_apply (ζ : ℂ) (hζ : ζ ^ 4 = 1) (x : MonoidAlgebra ℂ G) :
    evC ζ hζ x = x.coeff g0 + x.coeff g1 * ζ + x.coeff g2 * ζ ^ 2 + x.coeff g3 * ζ ^ 3 := by
  have hx : x = MonoidAlgebra.single g0 (x.coeff g0) + MonoidAlgebra.single g1 (x.coeff g1) +
      MonoidAlgebra.single g2 (x.coeff g2) + MonoidAlgebra.single g3 (x.coeff g3) := by
    apply MonoidAlgebra.ext
    ext g
    rcases g_cases g with rfl | rfl | rfl | rfl <;>
      simp [MonoidAlgebra.coeff_single, g0, g1, g2, g3,
        show (1 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 0 by decide,
        show (3 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide,
        show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide,
        show (1 : ZMod 4) ≠ 2 by decide, show (1 : ZMod 4) ≠ 3 by decide,
        show (2 : ZMod 4) ≠ 3 by decide]
  conv_lhs => rw [hx]
  simp only [map_add, evC_single]
  change x.coeff g0 * ζ ^ 0 + x.coeff g1 * ζ ^ 1 + x.coeff g2 * ζ ^ 2 + x.coeff g3 * ζ ^ 3 =
    x.coeff g0 + x.coeff g1 * ζ + x.coeff g2 * ζ ^ 2 + x.coeff g3 * ζ ^ 3
  ring

private lemma h1_pow4 : (1 : ℂ) ^ 4 = 1 := by ring
private lemma hI_pow4 : (Complex.I : ℂ) ^ 4 = 1 := by
  calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
    _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
    _ = 1 := by ring
private lemma hm1_pow4 : (-1 : ℂ) ^ 4 = 1 := by ring
private lemma hmI_pow4 : (-Complex.I : ℂ) ^ 4 = 1 := by
  calc (-Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
    _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
    _ = 1 := by ring

private lemma eq_of_evC_eq {x y : MonoidAlgebra ℂ G}
    (h1 : evC 1 h1_pow4 x = evC 1 h1_pow4 y)
    (hI : evC Complex.I hI_pow4 x = evC Complex.I hI_pow4 y)
    (hm1 : evC (-1) hm1_pow4 x = evC (-1) hm1_pow4 y)
    (hmI : evC (-Complex.I) hmI_pow4 x = evC (-Complex.I) hmI_pow4 y) :
    x = y := by
  rw [evC_apply, evC_apply] at h1 hI hm1 hmI
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hI2]; ring
  have hmI2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, hI2]
  have hmI3 : (-Complex.I) ^ 3 = Complex.I := by
    calc (-Complex.I) ^ 3 = -(Complex.I ^ 3) := by ring
      _ = Complex.I := by rw [hI3]; ring
  rw [hI2, hI3] at hI
  rw [hmI2, hmI3] at hmI
  apply MonoidAlgebra.ext
  ext g
  rcases g_cases g with rfl | rfl | rfl | rfl
  · linear_combination (1 / 4 : ℂ) * (h1 + hI + hm1 + hmI)
  · linear_combination (1 / 4 : ℂ) * (h1 - Complex.I * hI - hm1 + Complex.I * hmI) +
      (1 / 2 : ℂ) * (x.coeff g1 - y.coeff g1) * hI2 +
      (1 / 2 : ℂ) * (x.coeff g3 - y.coeff g3) * (-hI2)
  · linear_combination (1 / 4 : ℂ) * (h1 - hI + hm1 - hmI)
  · linear_combination (1 / 4 : ℂ) * (h1 + Complex.I * hI - hm1 - Complex.I * hmI) +
      (1 / 2 : ℂ) * (x.coeff g1 - y.coeff g1) * (-hI2) +
      (1 / 2 : ℂ) * (x.coeff g3 - y.coeff g3) * hI2

private lemma evC_bar_I (x : MonoidAlgebra ℂ G) :
    evC Complex.I hI_pow4 (bar x) = starRingEnd ℂ (evC (-Complex.I) hmI_pow4 x) := by
  rw [evC_apply, evC_apply]
  have hbar : ∀ g : G, (bar x).coeff g = starRingEnd ℂ (x.coeff g) := fun g =>
    MonoidAlgebra.coeff_mapRingHom (starRingEnd ℂ) x g
  simp only [hbar, map_add, map_mul, map_pow, map_neg, Complex.conj_I]
  ring

private lemma evC_bar_mI (x : MonoidAlgebra ℂ G) :
    evC (-Complex.I) hmI_pow4 (bar x) = starRingEnd ℂ (evC Complex.I hI_pow4 x) := by
  rw [evC_apply, evC_apply]
  have hbar : ∀ g : G, (bar x).coeff g = starRingEnd ℂ (x.coeff g) := fun g =>
    MonoidAlgebra.coeff_mapRingHom (starRingEnd ℂ) x g
  simp only [hbar, map_add, map_mul, map_pow, Complex.conj_I]

private lemma evC_bar_one (x : MonoidAlgebra ℂ G) :
    evC 1 h1_pow4 (bar x) = starRingEnd ℂ (evC 1 h1_pow4 x) := by
  rw [evC_apply, evC_apply]
  have hbar : ∀ g : G, (bar x).coeff g = starRingEnd ℂ (x.coeff g) := fun g =>
    MonoidAlgebra.coeff_mapRingHom (starRingEnd ℂ) x g
  simp only [hbar, map_add, map_mul, map_pow, map_one]

private lemma evC_bar_m1 (x : MonoidAlgebra ℂ G) :
    evC (-1) hm1_pow4 (bar x) = starRingEnd ℂ (evC (-1) hm1_pow4 x) := by
  rw [evC_apply, evC_apply]
  have hbar : ∀ g : G, (bar x).coeff g = starRingEnd ℂ (x.coeff g) := fun g =>
    MonoidAlgebra.coeff_mapRingHom (starRingEnd ℂ) x g
  simp only [hbar, map_add, map_mul, map_pow, map_neg, map_one]

private lemma mapOfReal_injective :
    Function.Injective (MonoidAlgebra.mapRingHom G Complex.ofRealHom) := by
  intro x y hxy
  apply MonoidAlgebra.ext
  ext g
  have h := congr_arg (fun z : MonoidAlgebra ℂ G => z.coeff g) hxy
  rw [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_mapRingHom] at h
  exact Complex.ofReal_injective h

private lemma evC_mapOfReal_mI (x : MonoidAlgebra ℝ G) :
    evC (-Complex.I) hmI_pow4 (MonoidAlgebra.mapRingHom G Complex.ofRealHom x) =
      starRingEnd ℂ (evC Complex.I hI_pow4 (MonoidAlgebra.mapRingHom G Complex.ofRealHom x)) := by
  rw [evC_apply, evC_apply]
  have hm : ∀ g : G, (MonoidAlgebra.mapRingHom G Complex.ofRealHom x).coeff g = (x.coeff g : ℂ) :=
    fun g => MonoidAlgebra.coeff_mapRingHom Complex.ofRealHom x g
  simp only [hm, map_add, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I]

theorem OMA.solution : type_of% @OMA.S_mo_485597.main := by
  let e : MonoidAlgebra ℂ G :=
    MonoidAlgebra.single g0 (1 / 4 : ℂ) + MonoidAlgebra.single g1 (-Complex.I / 4) +
    MonoidAlgebra.single g2 (-1 / 4 : ℂ) + MonoidAlgebra.single g3 (Complex.I / 4)
  have he1 : evC 1 h1_pow4 e = 0 := by
    simp only [e, map_add, evC_single]; ring
  have heI : evC Complex.I hI_pow4 e = 1 := by
    simp only [e, map_add, evC_single]
    change (1 / 4 : ℂ) * Complex.I ^ 0 + -Complex.I / 4 * Complex.I ^ 1 +
      -1 / 4 * Complex.I ^ 2 + Complex.I / 4 * Complex.I ^ 3 = 1
    linear_combination -(1 / 2 : ℂ) * Complex.I_sq + (1 / 4 : ℂ) * hI_pow4
  have hem1 : evC (-1) hm1_pow4 e = 0 := by
    simp only [e, map_add, evC_single]
    change (1 / 4 : ℂ) * (-1 : ℂ) ^ 0 + -Complex.I / 4 * (-1 : ℂ) ^ 1 +
      -1 / 4 * (-1 : ℂ) ^ 2 + Complex.I / 4 * (-1 : ℂ) ^ 3 = 0
    ring
  have hemI : evC (-Complex.I) hmI_pow4 e = 0 := by
    simp only [e, map_add, evC_single]
    change (1 / 4 : ℂ) * (-Complex.I) ^ 0 + -Complex.I / 4 * (-Complex.I) ^ 1 +
      -1 / 4 * (-Complex.I) ^ 2 + Complex.I / 4 * (-Complex.I) ^ 3 = 0
    linear_combination -(1 / 4 : ℂ) * hI_pow4
  have hbe1 : evC 1 h1_pow4 (bar e) = 0 := by rw [evC_bar_one, he1, map_zero]
  have hbeI : evC Complex.I hI_pow4 (bar e) = 0 := by rw [evC_bar_I, hemI, map_zero]
  have hbem1 : evC (-1) hm1_pow4 (bar e) = 0 := by rw [evC_bar_m1, hem1, map_zero]
  have hbemI : evC (-Complex.I) hmI_pow4 (bar e) = 1 := by rw [evC_bar_mI, heI, map_one]
  refine ⟨e, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · apply eq_of_evC_eq <;> simp [map_mul, he1, heI, hem1, hemI]
    · intro h0
      have := congr_arg (evC Complex.I hI_pow4) h0
      rw [heI, map_zero] at this
      exact one_ne_zero this
    · intro a b ha hb hab _ hsum
      have hzero : ∀ (ζ : ℂ) (hζ : ζ ^ 4 = 1), evC ζ hζ e = 0 →
          evC ζ hζ a = 0 ∧ evC ζ hζ b = 0 := by
        intro ζ hζ hζe
        have hadd : evC ζ hζ a + evC ζ hζ b = 0 := by rw [← map_add, hsum, hζe]
        have hmul : evC ζ hζ a * evC ζ hζ b = 0 := by rw [← map_mul, hab, map_zero]
        have hsq : evC ζ hζ a * evC ζ hζ a = 0 := by
          linear_combination evC ζ hζ a * hadd - hmul
        have ha0 : evC ζ hζ a = 0 := mul_self_eq_zero.mp hsq
        exact ⟨ha0, by linear_combination hadd - ha0⟩
      obtain ⟨ha1, hb1⟩ := hzero 1 h1_pow4 he1
      obtain ⟨ham1, hbm1⟩ := hzero (-1) hm1_pow4 hem1
      obtain ⟨hamI, hbmI⟩ := hzero (-Complex.I) hmI_pow4 hemI
      have haddI : evC Complex.I hI_pow4 a + evC Complex.I hI_pow4 b = 1 := by
        rw [← map_add, hsum, heI]
      have haI_idem : evC Complex.I hI_pow4 a * evC Complex.I hI_pow4 a =
          evC Complex.I hI_pow4 a := by
        rw [← map_mul, ha]
      have haI_or : evC Complex.I hI_pow4 a = 0 ∨ evC Complex.I hI_pow4 a = 1 := by
        have hfac : evC Complex.I hI_pow4 a * (evC Complex.I hI_pow4 a - 1) = 0 := by
          linear_combination haI_idem
        rcases mul_eq_zero.mp hfac with h | h
        · left; exact h
        · right; linear_combination h
      rcases haI_or with haI0 | haI1
      · left
        apply eq_of_evC_eq <;> simp [ha1, haI0, ham1, hamI]
      · right
        have hbI0 : evC Complex.I hI_pow4 b = 0 := by linear_combination haddI - haI1
        apply eq_of_evC_eq <;> simp [hb1, hbI0, hbm1, hbmI]
  · intro hidem
    have h1 := congr_arg (evC Complex.I hI_pow4) hidem
    have hval : evC Complex.I hI_pow4 ((1 / 2 : ℂ) • (e + bar e)) = 1 / 2 := by
      have hsmul : evC Complex.I hI_pow4 ((1 / 2 : ℂ) • (e + bar e)) =
          (1 / 2 : ℂ) * evC Complex.I hI_pow4 (e + bar e) :=
        map_smul (MonoidAlgebra.lift ℂ ℂ G (chiHom Complex.I hI_pow4)) (1 / 2 : ℂ) (e + bar e)
      rw [hsmul, map_add, heI, hbeI]
      ring
    rw [map_mul, hval] at h1
    norm_num at h1
  · let E : MonoidAlgebra ℝ G :=
      MonoidAlgebra.single g0 (1 / 2 : ℝ) + MonoidAlgebra.single g2 (-1 / 2 : ℝ)
    let ι := MonoidAlgebra.mapRingHom G Complex.ofRealHom
    have hmapE : ι E = e + bar e := by
      apply eq_of_evC_eq
      · rw [map_add (evC 1 h1_pow4), he1, hbe1, add_zero]
        simp only [ι, E, map_add, MonoidAlgebra.mapRingHom_single, Complex.ofRealHom_eq_coe,
          evC_single]
        push_cast
        change (1 / 2 : ℂ) * 1 ^ 0 + (-1 / 2 : ℂ) * 1 ^ 2 = 0
        ring
      · rw [map_add (evC Complex.I hI_pow4), heI, hbeI, add_zero]
        simp only [ι, E, map_add, MonoidAlgebra.mapRingHom_single, Complex.ofRealHom_eq_coe,
          evC_single]
        push_cast
        change (1 / 2 : ℂ) * Complex.I ^ 0 + (-1 / 2 : ℂ) * Complex.I ^ 2 = 1
        linear_combination -(1 / 2 : ℂ) * Complex.I_sq
      · rw [map_add (evC (-1) hm1_pow4), hem1, hbem1, add_zero]
        simp only [ι, E, map_add, MonoidAlgebra.mapRingHom_single, Complex.ofRealHom_eq_coe,
          evC_single]
        push_cast
        change (1 / 2 : ℂ) * (-1 : ℂ) ^ 0 + (-1 / 2 : ℂ) * (-1 : ℂ) ^ 2 = 0
        ring
      · rw [map_add (evC (-Complex.I) hmI_pow4), hemI, hbemI, zero_add]
        simp only [ι, E, map_add, MonoidAlgebra.mapRingHom_single, Complex.ofRealHom_eq_coe,
          evC_single]
        push_cast
        change (1 / 2 : ℂ) * (-Complex.I) ^ 0 + (-1 / 2 : ℂ) * (-Complex.I) ^ 2 = 1
        linear_combination -(1 / 2 : ℂ) * Complex.I_sq
    refine ⟨E, ⟨?_, ?_, ?_⟩, hmapE⟩
    · apply mapOfReal_injective
      rw [map_mul]
      change ι E * ι E = ι E
      rw [hmapE]
      apply eq_of_evC_eq <;> simp [map_mul, map_add, he1, heI, hem1, hemI, hbe1, hbeI, hbem1, hbemI]
    · intro h0
      have h1 := congr_arg (fun z => evC Complex.I hI_pow4 (ι z)) h0
      rw [hmapE, map_add, heI, hbeI, add_zero, map_zero, map_zero] at h1
      exact one_ne_zero h1
    · intro a b ha hb hab _ hsum
      have hzero : ∀ (ζ : ℂ) (hζ : ζ ^ 4 = 1), evC ζ hζ (ι E) = 0 →
          evC ζ hζ (ι a) = 0 ∧ evC ζ hζ (ι b) = 0 := by
        intro ζ hζ hζE
        have hadd : evC ζ hζ (ι a) + evC ζ hζ (ι b) = 0 := by
          rw [← map_add, ← map_add, hsum, hζE]
        have hmul : evC ζ hζ (ι a) * evC ζ hζ (ι b) = 0 := by
          rw [← map_mul, ← map_mul, hab, map_zero, map_zero]
        have hsq : evC ζ hζ (ι a) * evC ζ hζ (ι a) = 0 := by
          linear_combination evC ζ hζ (ι a) * hadd - hmul
        have ha0 : evC ζ hζ (ι a) = 0 := mul_self_eq_zero.mp hsq
        exact ⟨ha0, by linear_combination hadd - ha0⟩
      have hE1 : evC 1 h1_pow4 (ι E) = 0 := by rw [hmapE, map_add, he1, hbe1, add_zero]
      have hEI : evC Complex.I hI_pow4 (ι E) = 1 := by rw [hmapE, map_add, heI, hbeI, add_zero]
      have hEm1 : evC (-1) hm1_pow4 (ι E) = 0 := by rw [hmapE, map_add, hem1, hbem1, add_zero]
      obtain ⟨ha1, hb1⟩ := hzero 1 h1_pow4 hE1
      obtain ⟨ham1, hbm1⟩ := hzero (-1) hm1_pow4 hEm1
      have haddI : evC Complex.I hI_pow4 (ι a) + evC Complex.I hI_pow4 (ι b) = 1 := by
        rw [← map_add, ← map_add, hsum, hEI]
      have haI_idem : evC Complex.I hI_pow4 (ι a) * evC Complex.I hI_pow4 (ι a) =
          evC Complex.I hI_pow4 (ι a) := by
        rw [← map_mul, ← map_mul, ha]
      have haI_or : evC Complex.I hI_pow4 (ι a) = 0 ∨ evC Complex.I hI_pow4 (ι a) = 1 := by
        have hfac : evC Complex.I hI_pow4 (ι a) * (evC Complex.I hI_pow4 (ι a) - 1) = 0 := by
          linear_combination haI_idem
        rcases mul_eq_zero.mp hfac with h | h
        · left; exact h
        · right; linear_combination h
      rcases haI_or with haI0 | haI1
      · left
        apply mapOfReal_injective
        rw [map_zero]
        change ι a = 0
        have hamI : evC (-Complex.I) hmI_pow4 (ι a) = 0 := by
          rw [evC_mapOfReal_mI, haI0, map_zero]
        apply eq_of_evC_eq <;> simp [ha1, haI0, ham1, hamI]
      · right
        apply mapOfReal_injective
        rw [map_zero]
        change ι b = 0
        have hbI0 : evC Complex.I hI_pow4 (ι b) = 0 := by linear_combination haddI - haI1
        have hbmI : evC (-Complex.I) hmI_pow4 (ι b) = 0 := by
          rw [evC_mapOfReal_mI, hbI0, map_zero]
        apply eq_of_evC_eq <;> simp [hb1, hbI0, hbm1, hbmI]
