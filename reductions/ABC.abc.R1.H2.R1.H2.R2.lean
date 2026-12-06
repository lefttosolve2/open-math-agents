import OMAReductions.R_ABC_abc_R1_H2_R1

-- Reduction ABC.abc.R1.H2.R1.H2.R2 of step ABC.abc.R1.H2.R1.H2
-- Credit: @magnusbjorklof

namespace OMA.R_ABC_abc_R1_H2_R1_H2_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4fcdc2acb109f3d80520150555e26d901c0eaaa7/proofs/ABC.abc.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki).
-- The split-cubic parametrization below is due to @Oceanswave.
private lemma sort_three_int (r₀ s₀ t₀ : ℤ) :
    ∃ r s t : ℤ, r ≤ s ∧ s ≤ t ∧
      r + s + t = r₀ + s₀ + t₀ ∧
      r * s + s * t + t * r = r₀ * s₀ + s₀ * t₀ + t₀ * r₀ ∧
      r * s * t = r₀ * s₀ * t₀ := by
  rcases le_total r₀ s₀ with hrs | hsr
  · rcases le_total s₀ t₀ with hst | hts
    · exact ⟨r₀, s₀, t₀, hrs, hst, rfl, rfl, rfl⟩
    · rcases le_total r₀ t₀ with hrt | htr
      · exact ⟨r₀, t₀, s₀, hrt, hts, by ring, by ring, by ring⟩
      · exact ⟨t₀, r₀, s₀, htr, hrs, by ring, by ring, by ring⟩
  · rcases le_total r₀ t₀ with hrt | htr
    · exact ⟨s₀, r₀, t₀, hsr, hrt, by ring, by ring, by ring⟩
    · rcases le_total s₀ t₀ with hst | hts
      · exact ⟨s₀, t₀, r₀, hst, htr, by ring, by ring, by ring⟩
      · exact ⟨t₀, s₀, r₀, hts, hsr, by ring, by ring, by ring⟩

private theorem parameters :
  ∀ (X z : ℕ) (Y : ℤ),
    0 < z → X.Coprime z →
    Y ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (X : ℤ) ^ 3 →
    (∃ r s t : ℤ, r + s + t = 0 ∧ r * s + s * t + t * r = -3 * (X : ℤ) ∧ r * s * t = Y) →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ X = a ^ 2 + a * b + b ^ 2 ∧ z = a * b * (a + b) := by
  intro X z Y hz hcop heq ⟨r₀, s₀, t₀, hsum₀, hsym₂₀, hprod₀⟩
  obtain ⟨r, s, t, hrs, hst, hsum', hsym₂', hprod'⟩ := sort_three_int r₀ s₀ t₀
  have hsum : r + s + t = 0 := hsum'.trans hsum₀
  have hsym₂ : r * s + s * t + t * r = -3 * (X : ℤ) := hsym₂'.trans hsym₂₀
  have hprod : r * s * t = Y := hprod'.trans hprod₀
  have ht : t = -(r + s) := by omega
  let u : ℤ := s - r
  let v : ℤ := t - s
  have hu : 0 ≤ u := by dsimp only [u]; omega
  have hv : 0 ≤ v := by dsimp only [v]; omega
  have hquad_aux : u ^ 2 + u * v + v ^ 2 = -3 * (r * s + s * t + t * r) := by
    dsimp only [u, v]
    rw [ht]
    ring
  have hquad : u ^ 2 + u * v + v ^ 2 = 9 * (X : ℤ) := by
    rw [hquad_aux, hsym₂]
    ring
  have hdisc_aux : (u * v * (u + v)) ^ 2 =
      -4 * (r * s + s * t + t * r) ^ 3 - 27 * (r * s * t) ^ 2 := by
    dsimp only [u, v]
    rw [ht]
    ring
  have hdisc_sq : (u * v * (u + v)) ^ 2 = (27 * (z : ℤ)) ^ 2 := by
    rw [hdisc_aux, hsym₂, hprod]
    linear_combination -27 * heq
  have hdisc : u * v * (u + v) = 27 * (z : ℤ) := by
    have hnonneg1 : 0 ≤ u * v * (u + v) := mul_nonneg (mul_nonneg hu hv) (add_nonneg hu hv)
    have hnonneg2 : 0 ≤ 27 * (z : ℤ) := by positivity
    nlinarith
  let U : ℕ := u.toNat
  let V : ℕ := v.toNat
  have hU_eq : (U : ℤ) = u := Int.toNat_of_nonneg hu
  have hV_eq : (V : ℤ) = v := Int.toNat_of_nonneg hv
  have hQ : U ^ 2 + U * V + V ^ 2 = 9 * X := by
    have hQ_int : ((U ^ 2 + U * V + V ^ 2 : ℕ) : ℤ) = ((9 * X : ℕ) : ℤ) := by
      push_cast
      rw [hU_eq, hV_eq]
      exact hquad
    exact Nat.cast_injective hQ_int
  have hP : U * V * (U + V) = 27 * z := by
    have hP_int : ((U * V * (U + V) : ℕ) : ℤ) = ((27 * z : ℕ) : ℤ) := by
      push_cast
      rw [hU_eq, hV_eq]
      exact hdisc
    exact Nat.cast_injective hP_int
  have hmod : U % 3 = 0 ∧ V % 3 = 0 := by
    let q₁ : ℕ := U / 3
    let q₂ : ℕ := V / 3
    obtain ⟨r₁, hr₁_eq⟩ : ∃ r₁ : ℕ, U % 3 = r₁ := ⟨U % 3, rfl⟩
    obtain ⟨r₂, hr₂_eq⟩ : ∃ r₂ : ℕ, V % 3 = r₂ := ⟨V % 3, rfl⟩
    have hU_div : U = 3 * q₁ + r₁ := by rw [← hr₁_eq]; exact (Nat.div_add_mod U 3).symm
    have hV_div : V = 3 * q₂ + r₂ := by rw [← hr₂_eq]; exact (Nat.div_add_mod V 3).symm
    have hQ_mod : (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) % 3 = 0 := by
      have hexp : U ^ 2 + U * V + V ^ 2 =
          3 * (3 * q₁ ^ 2 + 2 * q₁ * r₁ + 3 * q₁ * q₂ + q₁ * r₂ + q₂ * r₁ +
            3 * q₂ ^ 2 + 2 * q₂ * r₂) + (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) := by
        rw [hU_div, hV_div]
        ring
      omega
    have hP_mod : (r₁ * r₂ * (r₁ + r₂)) % 3 = 0 := by
      have hexp : U * V * (U + V) =
          3 * (9 * q₁ ^ 2 * q₂ + 9 * q₁ * q₂ ^ 2 + 6 * q₁ * q₂ * r₁ + 6 * q₁ * q₂ * r₂ +
            3 * q₁ ^ 2 * r₂ + 3 * q₂ ^ 2 * r₁ + 2 * q₁ * r₁ * r₂ + 2 * q₂ * r₁ * r₂ +
            q₁ * r₂ ^ 2 + q₂ * r₁ ^ 2) + r₁ * r₂ * (r₁ + r₂) := by
        rw [hU_div, hV_div]
        ring
      omega
    have hr₁ : r₁ < 3 := by rw [← hr₁_eq]; exact Nat.mod_lt U (by decide)
    have hr₂ : r₂ < 3 := by rw [← hr₂_eq]; exact Nat.mod_lt V (by decide)
    rw [hr₁_eq, hr₂_eq]
    interval_cases r₁ <;> interval_cases r₂ <;> omega
  let a : ℕ := U / 3
  let b : ℕ := V / 3
  have hUa : U = 3 * a := by
    have := Nat.div_add_mod U 3
    omega
  have hVb : V = 3 * b := by
    have := Nat.div_add_mod V 3
    omega
  have hX : X = a ^ 2 + a * b + b ^ 2 := by
    have : 9 * (a ^ 2 + a * b + b ^ 2) = 9 * X := by
      rw [← hQ, hUa, hVb]
      ring
    omega
  have hz_eq : z = a * b * (a + b) := by
    have : 27 * (a * b * (a + b)) = 27 * z := by
      rw [← hP, hUa, hVb]
      ring
    omega
  have ha : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at hz_eq
    omega
  have hb : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0] at hz_eq
    omega
  have hab : a.Coprime b := by
    apply Nat.eq_one_of_dvd_one
    rw [← hcop.gcd_eq_one]
    apply Nat.dvd_gcd
    · rw [hX, sq]
      exact dvd_add
        (dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) a)
          (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) b))
        (by rw [sq]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) b)
    · rw [hz_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.gcd_dvd_left a b) b) (a + b)
  exact ⟨a, b, ha, hb, hab, hX, hz_eq⟩

/-- If the discriminant has moderate size relative to its radical, the larger gap
obeys the height bound unless it is much larger than the smaller gap. -/
theorem balancedGaps (a b R m : ℕ) (ha : 0 < a)
    (size : (a*b*(a+b))^m ≤ R^(3*m+1))
    (balance : b^m ≤ a^m * R^2) : b^m ≤ R^(m+1) := by
  have product : a*b^2 ≤ a*b*(a+b) := by
    calc a*b^2 = a*b*b := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have bound : a^m * (b^m)^3 ≤ a^m * (R^(m+1))^3 := by
    calc
      a^m * (b^m)^3 = (a*b^2)^m * b^m := by rw [mul_pow]; ring
      _ ≤ (a*b*(a+b))^m * (a^m * R^2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left product _) balance
      _ ≤ R^(3*m+1) * (a^m * R^2) := Nat.mul_le_mul_right _ size
      _ = a^m * (R^(m+1))^3 := by ring
  exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.zero_le _)
    (Nat.le_of_mul_le_mul_left bound (pow_pos ha _))

/-- If a positive integer exceeds its radical to degree e, a prime occurs
with multiplicity at least e+1. -/
theorem multiplicityWitness (z e : ℕ) (hz : 0 < z) (large : ABC.radical z ^ e < z) :
    ∃ p : ℕ, Nat.Prime p ∧ p^(e+1) ∣ z := by
  by_contra! no
  have bound : z ≤ ABC.radical z ^ e := by
    calc
      z = ∏ p ∈ z.primeFactors, p ^ z.factorization p :=
        Nat.prod_primeFactors_pow_factorization hz.ne'
      _ ≤ ∏ p ∈ z.primeFactors, p^e := by
        apply Finset.prod_le_prod'
        intro p hp
        have prime := Nat.prime_of_mem_primeFactors hp
        have h := no p prime
        rw [prime.pow_dvd_iff_le_factorization hz.ne'] at h
        exact Nat.pow_le_pow_right prime.pos (by omega)
      _ = ABC.radical z ^ e := by simp [ABC.radical,Finset.prod_pow]
  omega

/-- A cube-free product satisfies the sharp ABC height inequality at exponent one. -/
theorem cubeFreeSum (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (free : ∀ p : ℕ, p.Prime → ¬ p^3 ∣ a*b*(a+b)) :
    a+b ≤ ABC.radical (a*b*(a+b)) := by
  let R := ABC.radical (a*b*(a+b))
  by_contra! less
  change R < a+b at less
  have addition : a+b ≤ a*b+1 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    nlinarith [Nat.zero_le (u*v)]
  have large : R^2 < a*b*(a+b) := by
    calc R^2 = R*R := sq _
         _ ≤ a*b*R := Nat.mul_le_mul_right R (by omega)
         _ < a*b*(a+b) := Nat.mul_lt_mul_of_pos_left less (by positivity)
  obtain ⟨p,hp,dvd⟩ := multiplicityWitness (a*b*(a+b)) 2 (by positivity) large
  exact free p hp dvd

/-- The remaining high-multiplicity products. The larger gap exceeds the radical. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ B : ℕ, ∀ a b : ℕ, 0 < a → a ≤ b → a.Coprime b →
  let z := a*b*(a+b)
  let R := ABC.radical z
  B < R → R < b → (∃ p : ℕ, p.Prime ∧ p^4 ∣ z) → R^(3*m+1) < z^m → b^m ≤ R^(m+1)

/-- For moderate multiplicity only very unequal coprime gaps remain. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ B : ℕ, ∀ a b : ℕ, 0 < a → a ≤ b → a.Coprime b →
  let z := a*b*(a+b)
  let R := ABC.radical z
  B < R → R < b → (∃ p : ℕ, p.Prime ∧ p^3 ∣ z) → z^m ≤ R^(3*m+1) → a^m * R^2 < b^m → b^m ≤ R^(m+1)

theorem main : H1 → H2 → OMA.R_ABC_abc_R1_H2_R1.H2 := by
  intro high skew m hm
  obtain ⟨B,hB⟩ := high (2*m) (by omega)
  obtain ⟨C,hC⟩ := skew (2*m) (by omega)
  refine ⟨max (max B C) (6^m),?_⟩
  intro X z Y hz cop threshold equation roots
  obtain ⟨u,v,hu,hv,uv,hX,hz'⟩ := parameters X z Y hz cop equation roots
  have ordered : ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ a.Coprime b ∧
      X = a^2+a*b+b^2 ∧ z = a*b*(a+b) := by
    rcases le_total u v with h|h
    · exact ⟨u,v,hu,h,uv,hX,hz'⟩
    · exact ⟨v,u,hv,h,uv.symm,hX.trans (by ring),hz'.trans (by ring)⟩
  obtain ⟨a,b,ha,hab,hcop,hx,rfl⟩ := ordered
  let z := a*b*(a+b)
  let R := ABC.radical z
  change max (max B C) (6^m) < R at threshold
  have bigB : B < R := lt_of_le_of_lt (le_trans (le_max_left ..) (le_max_left ..)) threshold
  have bigC : C < R := lt_of_le_of_lt (le_trans (le_max_right ..) (le_max_left ..)) threshold
  have six : 6^m ≤ R := (le_max_right ..).trans threshold.le
  have hR : 0 < R := lt_of_le_of_lt (Nat.zero_le _) threshold
  have gap : b^(2*m) ≤ R^(2*m+1) := by
    by_cases small : b ≤ R
    · exact (Nat.pow_le_pow_left small _).trans (Nat.pow_le_pow_right hR (by omega))
    by_cases large : R^(3*(2*m)+1) < z^(2*m)
    · have power : R^3 < z := by
        by_contra! low
        have bound := Nat.pow_le_pow_left low (2*m)
        rw [← pow_mul] at bound
        exact large.not_ge (bound.trans (Nat.pow_le_pow_right hR (by omega)))
      exact hB a b ha hab hcop bigB (lt_of_not_ge small)
        (multiplicityWitness z 3 (by dsimp [z]; positivity) power) large
    by_cases off : a^(2*m)*R^2 < b^(2*m)
    · have cube : ∃ p : ℕ, p.Prime ∧ p^3 ∣ z := by
        by_contra! free
        have h := cubeFreeSum a b ha (by omega) free
        change a+b ≤ R at h
        omega
      exact hC a b ha hab hcop bigC (lt_of_not_ge small) cube (le_of_not_gt large) off
    exact balancedGaps a b R (2*m) ha (le_of_not_gt large) (le_of_not_gt off)
  have size : 2*X ≤ 6*b^2 := by
    rw [hx]
    nlinarith [Nat.mul_le_mul hab hab, Nat.mul_le_mul_right b hab]
  change (2*X)^m ≤ R^(2*m+2)
  calc
    (2*X)^m ≤ (6*b^2)^m := Nat.pow_le_pow_left size _
    _ = 6^m * b^(2*m) := by rw [mul_pow,pow_mul]
    _ ≤ R*R^(2*m+1) := Nat.mul_le_mul six gap
    _ = R^(2*m+2) := (pow_succ' R (2*m+1)).symm

end OMA.R_ABC_abc_R1_H2_R1_H2_R2
