import OMAStatements.S_mo_404914

open OMA.S_mo_404914

noncomputable section

namespace OMA.P_mo_404914

open PowerSeries

/-- Rationals lying in the localization `ℤ₍₂₎`. -/
def Z2 (q : ℚ) : Prop := ∃ a b : ℤ, Odd b ∧ q * b = a

lemma Z2_zero : Z2 0 := ⟨0, 1, odd_one, by simp⟩

lemma Z2_one : Z2 1 := ⟨1, 1, odd_one, by simp⟩

lemma Z2_add {p q : ℚ} (hp : Z2 p) (hq : Z2 q) : Z2 (p + q) := by
  obtain ⟨a, b, hb, h1⟩ := hp
  obtain ⟨c, d, hd, h2⟩ := hq
  refine ⟨a * d + c * b, b * d, hb.mul hd, ?_⟩
  push_cast
  rw [← h1, ← h2]
  ring

lemma Z2_mul {p q : ℚ} (hp : Z2 p) (hq : Z2 q) : Z2 (p * q) := by
  obtain ⟨a, b, hb, h1⟩ := hp
  obtain ⟨c, d, hd, h2⟩ := hq
  refine ⟨a * c, b * d, hb.mul hd, ?_⟩
  push_cast
  rw [← h1, ← h2]
  ring

lemma Z2_neg {p : ℚ} (hp : Z2 p) : Z2 (-p) := by
  obtain ⟨a, b, hb, h1⟩ := hp
  refine ⟨-a, b, hb, ?_⟩
  push_cast
  rw [← h1]
  ring

lemma Z2_or_inv (q : ℚ) : Z2 q ∨ Z2 q⁻¹ := by
  by_cases h : Odd (q.den : ℤ)
  · left
    refine ⟨q.num, q.den, h, ?_⟩
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    calc q * q.den = (q.num / q.den : ℚ) * q.den := by rw [Rat.num_div_den]
      _ = q.num := by field_simp
  · right
    have hden : Even (q.den : ℤ) := Int.not_odd_iff_even.mp h
    have hnum : Odd q.num := by
      by_contra hn
      have hn' : Even q.num := Int.not_odd_iff_even.mp hn
      have h1 : 2 ∣ q.num.natAbs := by
        have := hn'.two_dvd
        exact Int.natAbs_dvd_natAbs.mpr this
      have h2 : 2 ∣ q.den := by
        have := hden.two_dvd
        exact_mod_cast this
      have h3 := Nat.dvd_gcd h1 h2
      rw [q.reduced.gcd_eq_one] at h3
      omega
    refine ⟨q.den, q.num, hnum, ?_⟩
    have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have hn0 : q.num ≠ 0 := by
      rintro h0
      rw [h0] at hnum
      exact absurd hnum (by norm_num)
    have hn : (q.num : ℚ) ≠ 0 := by exact_mod_cast hn0
    calc q⁻¹ * q.num = ((q.num : ℚ) / q.den)⁻¹ * q.num := by rw [Rat.num_div_den]
      _ = q.den := by field_simp

lemma not_Z2_half : ¬ Z2 (1 / 2) := by
  rintro ⟨a, b, hb, h⟩
  have h' : b = 2 * a := by
    have : (b : ℚ) = 2 * a := by rw [← h]; ring
    exact_mod_cast this
  rw [h'] at hb
  exact (Int.not_odd_iff_even.mpr (even_two_mul a)) hb

/-- The rank two valuation ring `{f ∈ ℚ⟦X⟧ : f(0) ∈ ℤ₍₂₎}`. -/
def Vs : Subring ℚ⟦X⟧ where
  carrier := {f | Z2 (constantCoeff f)}
  mul_mem' := by
    intro a b ha hb
    change Z2 (constantCoeff (a * b))
    rw [map_mul]
    exact Z2_mul ha hb
  one_mem' := by
    change Z2 (constantCoeff 1)
    rw [map_one]
    exact Z2_one
  add_mem' := by
    intro a b ha hb
    change Z2 (constantCoeff (a + b))
    rw [map_add]
    exact Z2_add ha hb
  zero_mem' := by
    change Z2 (constantCoeff 0)
    rw [map_zero]
    exact Z2_zero
  neg_mem' := by
    intro a ha
    change Z2 (constantCoeff (-a))
    rw [map_neg]
    exact Z2_neg ha

lemma mem_Vs (f : ℚ⟦X⟧) : f ∈ Vs ↔ Z2 (constantCoeff f) := Iff.rfl

abbrev A : Type := Vs

/-- the constant coefficient on `A` -/
noncomputable def c : A →+* ℚ := constantCoeff.comp Vs.subtype

lemma c_apply (a : A) : c a = constantCoeff (a : ℚ⟦X⟧) := rfl

/-- the height one prime `{f : f(0) = 0}` -/
def P : Ideal A := RingHom.ker c

instance : P.IsPrime := RingHom.ker_isPrime c

lemma mem_P (a : A) : a ∈ P ↔ constantCoeff (a : ℚ⟦X⟧) = 0 := RingHom.mem_ker

abbrev L : Type := Localization.AtPrime P

abbrev B : Type := L × (A ⧸ P)

noncomputable def f : A →+* B := (algebraMap A L).prod (Ideal.Quotient.mk P)

lemma key_div (a b : A) (h : (a : ℚ⟦X⟧) ∣ b) : ∃ d : A, a * d = b ∨ b * d = a := by
  obtain ⟨d, hd⟩ := h
  by_cases hz : Z2 (constantCoeff d)
  · refine ⟨⟨d, hz⟩, Or.inl ?_⟩
    apply Subtype.ext
    simp [hd]
  · have hd0 : constantCoeff d ≠ 0 := by
      intro h0
      rw [h0] at hz
      exact hz Z2_zero
    have hinv : Z2 (constantCoeff d⁻¹) := by
      rw [constantCoeff_inv]
      rcases Z2_or_inv (constantCoeff d) with h1 | h1
      · exact absurd h1 hz
      · exact h1
    refine ⟨⟨d⁻¹, hinv⟩, Or.inr ?_⟩
    apply Subtype.ext
    simp only [Subring.coe_mul]
    rw [hd, mul_assoc, PowerSeries.mul_inv_cancel d hd0, mul_one]

instance : ValuationRing A where
  cond' a b := by
    rcases ValuationRing.dvd_total (a : ℚ⟦X⟧) (b : ℚ⟦X⟧) with h | h
    · exact key_div a b h
    · obtain ⟨d, hd⟩ := key_div b a h
      exact ⟨d, hd.symm⟩

/-- the variable `X` as an element of `A` -/
def Xa : A := ⟨PowerSeries.X, by
  change Z2 (constantCoeff X)
  rw [constantCoeff_X]
  exact Z2_zero⟩

lemma Xa_ne_zero : Xa ≠ 0 := by
  intro h
  have : (PowerSeries.X : ℚ⟦X⟧) = 0 := congrArg Subtype.val h
  exact PowerSeries.X_ne_zero this

lemma Xa_mem_P : Xa ∈ P := by
  rw [mem_P]
  exact constantCoeff_X

lemma coe_two : ((2 : A) : ℚ⟦X⟧) = 2 := rfl

lemma cc_two : constantCoeff (2 : ℚ⟦X⟧) = 2 := map_ofNat constantCoeff 2

lemma two_not_mem_P : (2 : A) ∉ P := by
  rw [mem_P, coe_two, cc_two]
  norm_num

lemma two_not_unit : ¬ IsUnit (2 : A) := by
  intro h
  obtain ⟨t, ht⟩ := h.exists_right_inv
  have h1 : constantCoeff (((2 : A) * t : A) : ℚ⟦X⟧) = 1 := by
    rw [ht]
    simp
  rw [Subring.coe_mul, map_mul, coe_two, cc_two] at h1
  have h2 : constantCoeff (t : ℚ⟦X⟧) = 1 / 2 := by linarith
  have ht2 : Z2 (constantCoeff (t : ℚ⟦X⟧)) := t.2
  rw [h2] at ht2
  exact not_Z2_half ht2

/-- For `s ∉ P`, some power of `2` is a multiple of `s` in `A`. -/
lemma dvd_two_pow (s : A) (hs : s ∉ P) : ∃ (t : A) (j : ℕ), s * t = 2 ^ j := by
  rw [mem_P] at hs
  have hsZ : Z2 (constantCoeff (s : ℚ⟦X⟧)) := s.2
  obtain ⟨a, b, hb, hab⟩ := hsZ
  have hb0 : (b : ℚ) ≠ 0 := by
    have : b ≠ 0 := by
      rintro rfl
      exact absurd hb (by norm_num)
    exact_mod_cast this
  have ha : a ≠ 0 := by
    rintro rfl
    have : constantCoeff (s : ℚ⟦X⟧) * b = 0 := by rw [hab]; simp
    rcases mul_eq_zero.mp this with h | h
    · exact hs h
    · exact hb0 h
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr ha)
  have hdec : ∃ a' : ℤ, Odd a' ∧ a = 2 ^ k * a' := by
    have hm' : Odd (m : ℤ) := (Int.odd_coe_nat m).mpr hm
    rcases Int.natAbs_eq a with h | h
    · exact ⟨m, hm', by rw [h, hkm]; push_cast; ring⟩
    · exact ⟨-m, hm'.neg, by rw [h, hkm]; push_cast; ring⟩
  obtain ⟨a', ha', hdec⟩ := hdec
  have hmem : Z2 (constantCoeff (C ((2 : ℚ) ^ k) * (s : ℚ⟦X⟧)⁻¹)) := by
    rw [map_mul, constantCoeff_C, constantCoeff_inv]
    refine ⟨b, a', ha', ?_⟩
    have hcast : (a : ℚ) = 2 ^ k * a' := by rw [hdec]; push_cast; ring
    calc (2 : ℚ) ^ k * (constantCoeff (s : ℚ⟦X⟧))⁻¹ * a'
        = (constantCoeff (s : ℚ⟦X⟧))⁻¹ * (2 ^ k * a') := by ring
      _ = (constantCoeff (s : ℚ⟦X⟧))⁻¹ * (constantCoeff (s : ℚ⟦X⟧) * b) := by rw [← hcast, hab]
      _ = b := by rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  refine ⟨⟨_, hmem⟩, k, ?_⟩
  apply Subtype.ext
  simp only [Subring.coe_mul, Subring.coe_pow, coe_two]
  rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hs, mul_one, map_pow]
  congr 1

/-- Elements of `P` are divisible by every power of `2` in `A`. -/
lemma two_pow_dvd (s : A) (hs : s ∈ P) (n : ℕ) : (2 : A) ^ n ∣ s := by
  rw [mem_P] at hs
  have hmem : Z2 (constantCoeff (C ((2 : ℚ) ^ n)⁻¹ * (s : ℚ⟦X⟧))) := by
    rw [map_mul, hs, mul_zero]
    exact Z2_zero
  refine ⟨⟨_, hmem⟩, ?_⟩
  apply Subtype.ext
  simp only [Subring.coe_mul, Subring.coe_pow, coe_two]
  have h2 : (2 : ℚ⟦X⟧) ^ n * C ((2 : ℚ) ^ n)⁻¹ = 1 := by
    rw [show (2 : ℚ⟦X⟧) ^ n = C ((2 : ℚ) ^ n) by rw [map_pow, map_ofNat], ← map_mul,
      mul_inv_cancel₀ (by positivity), map_one]
  rw [← mul_assoc, h2, one_mul]

/-- In a discrete valuation ring, an element divisible by all powers of a non-unit is zero. -/
lemma dvr_eq_zero {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (x y : R)
    (hx : ¬ IsUnit x) (h : ∀ n : ℕ, x ^ n ∣ y) : y = 0 := by
  have hm : IsLocalRing.maximalIdeal R ≠ ⊤ := Ideal.IsMaximal.ne_top inferInstance
  have hI := Ideal.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal R) hm
  have hxm : x ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal x).mpr (mem_nonunits_iff.mpr hx)
  have hy : y ∈ ⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n := by
    rw [Ideal.mem_iInf]
    intro n
    obtain ⟨z, hz⟩ := h n
    rw [hz]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hxm n)
  rw [hI] at hy
  exact (Submodule.mem_bot R).mp hy

theorem dvrLifts : DVRLifts f := by
  intro R _ _ _ φ
  refine ⟨R, inferInstance, inferInstance, inferInstance, RingHom.id R, Function.injective_id,
    isLocalHom_id R, ?_⟩
  by_cases h2 : IsUnit (φ 2)
  · have hu : ∀ y : P.primeCompl, IsUnit (φ y) := by
      intro y
      obtain ⟨t, j, ht⟩ := dvd_two_pow y y.2
      have : IsUnit (φ y * φ t) := by
        rw [← map_mul, ht, map_pow]
        exact h2.pow j
      exact isUnit_of_mul_isUnit_left this
    refine ⟨(IsLocalization.lift (S := L) hu).comp (RingHom.fst L (A ⧸ P)), ?_⟩
    ext a
    simp [f, IsLocalization.lift_eq]
  · have hz : ∀ s ∈ P, φ s = 0 := by
      intro s hs
      refine dvr_eq_zero (φ 2) (φ s) h2 (fun n => ?_)
      obtain ⟨t, ht⟩ := two_pow_dvd s hs n
      exact ⟨φ t, by rw [ht, map_mul, map_pow]⟩
    refine ⟨(Ideal.Quotient.lift P φ hz).comp (RingHom.snd L (A ⧸ P)), ?_⟩
    ext a
    simp [f]

theorem not_vLifts : ¬ VLifts f := by
  intro H
  obtain ⟨W, _, _, _, ι, hinj, hloc, ψ, hψ⟩ := H A (RingHom.id A)
  have hψa : ∀ a : A, ψ (f a) = ι a := fun a => by
    have := RingHom.congr_fun hψ a
    simpa using this
  have he : ψ (1, 0) * ψ (1, 0) = ψ (1, 0) := by
    rw [← map_mul]
    simp
  have hcases : ψ (1, 0) = 0 ∨ ψ (1, 0) = 1 := by
    have : ψ (1, 0) * (ψ (1, 0) - 1) = 0 := by rw [mul_sub, he, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases hcases with h0 | h1
  · apply Xa_ne_zero
    apply hinj
    rw [map_zero, ← hψa]
    have hfX : f Xa = ((algebraMap A L Xa, 0) : B) * (1, 0) := by
      have hq : Ideal.Quotient.mk P Xa = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr Xa_mem_P
      simp [f, hq]
    rw [hfX, map_mul, h0, mul_zero]
  · apply two_not_unit
    have := hloc
    apply (isUnit_map_iff ι (2 : A)).mp
    rw [← hψa]
    have h01 : ψ (0, 1) = 0 := by
      have : ((0, 1) : B) = 1 - (1, 0) := by ext <;> simp
      rw [this, map_sub, map_one, h1, sub_self]
    obtain ⟨v, hv⟩ :=
      (IsLocalization.map_units L (⟨2, two_not_mem_P⟩ : P.primeCompl)).exists_right_inv
    have hf2 : f 2 = ((algebraMap A L 2, 0) : B) + (0, 1) * (0, Ideal.Quotient.mk P 2) := by
      simp [f]
    refine IsUnit.of_mul_eq_one (ψ (v, 0)) ?_
    rw [hf2, map_add, map_mul, h01, zero_mul, add_zero, ← map_mul]
    have : ((algebraMap A L 2, 0) : B) * (v, 0) = (1, 0) := by
      simp only [Prod.mk_mul_mk, mul_zero]
      rw [hv]
    rw [this, h1]

end OMA.P_mo_404914

end

open OMA.P_mo_404914 in
theorem OMA.solution : type_of% @OMA.S_mo_404914.main :=
  ⟨A, B, inferInstance, inferInstance, f, dvrLifts, not_vLifts⟩
