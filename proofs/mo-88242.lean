import OMAStatements.S_mo_88242
open OMA.S_mo_88242
namespace OMAAux_S_mo_88242
open Polynomial
lemma notpow (p : ℕ) (hp : p.Prime) (b : ℚ) : b ^ p ≠ (p : ℚ) := by
  intro h
  haveI : Fact p.Prime := ⟨hp⟩
  have hb : b ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at h
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) h.symm
  have h1 := congrArg (padicValRat p) h
  rw [padicValRat.pow, padicValRat.self hp.one_lt] at h1
  have h2 : (p : ℤ) ∣ 1 := ⟨padicValRat p b, h1.symm⟩
  have h3 := Int.le_of_dvd one_pos h2
  have h4 := hp.two_le
  omega

lemma two_part : ∃ x ∈ K 2, x ^ 2 = (2 : ℂ) := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ)) with hζ
  have hp : IsPrimitiveRoot ζ 8 := Complex.isPrimitiveRoot_exp 8 (by norm_num)
  have h8 : ζ ^ 8 = 1 := hp.pow_eq_one
  have h4 : ζ ^ 4 = -1 := by
    have : (ζ ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact h8
    rcases sq_eq_one_iff.mp this with h | h
    · exact absurd h (hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
    · exact h
  have hmem : ζ ∈ K 2 := IntermediateField.subset_adjoin ℚ _ ⟨3, h8⟩
  refine ⟨ζ + ζ ^ 7, add_mem hmem (pow_mem hmem 7), ?_⟩
  have h6 : ζ ^ 6 = -(ζ ^ 2) := by
    rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, h4, neg_one_mul]
  have e : (ζ + ζ ^ 7) ^ 2 = ζ ^ 2 + 2 * ζ ^ 8 + ζ ^ 8 * ζ ^ 6 := by ring
  rw [e, h8, h6]
  ring

lemma odd_part (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : ¬ ∃ x ∈ K p, x ^ p = (p : ℂ) := by
  rintro ⟨x, hxK, hx⟩
  let L := algebraicClosure ℚ ℂ
  have hpos : 0 < p := hp.pos
  haveI : IsAlgClosure ℚ L := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : Normal ℚ L := IsAlgClosure.normal ℚ L
  have alg : ∀ (z : ℂ) (n : ℕ), 0 < n → ∀ q : ℚ, z ^ n = (q : ℂ) → z ∈ L := by
    intro z n hn q h
    refine mem_algebraicClosure_iff'.mpr ?_
    refine ⟨X ^ n - C q, monic_X_pow_sub_C q hn.ne', ?_⟩
    simp [h]
  have hKL : K p ≤ L := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro z ⟨k, hk⟩
    exact alg z (p ^ k) (pow_pos hpos k) 1 (by simp [hk])
  have comm : ∀ σ τ : L ≃ₐ[ℚ] L, σ (τ ⟨x, hKL hxK⟩) = τ (σ ⟨x, hKL hxK⟩) := by
    intro σ τ
    let ι : K p →ₐ[ℚ] L := IntermediateField.inclusion hKL
    have : ((σ : L →ₐ[ℚ] L).comp (τ : L →ₐ[ℚ] L)).comp ι =
        ((τ : L →ₐ[ℚ] L).comp (σ : L →ₐ[ℚ] L)).comp ι := by
      refine IntermediateField.adjoin_algHom_ext ℚ ?_
      rintro z ⟨k, hk⟩
      have hn : 0 < p ^ k := pow_pos hpos k
      have hzK : z ∈ K p := IntermediateField.subset_adjoin ℚ _ ⟨k, hk⟩
      show σ (τ ⟨z, hKL hzK⟩) = τ (σ ⟨z, hKL hzK⟩)
      set zl : L := ⟨z, hKL hzK⟩ with hzl
      have hzn : zl ^ (p ^ k) = 1 := by
        apply Subtype.ext
        simpa [hzl] using hk
      have ho : 0 < orderOf zl := (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hn, hzn⟩).orderOf_pos
      have prim := IsPrimitiveRoot.orderOf zl
      have act : ∀ ρ : L ≃ₐ[ℚ] L, ∃ a : ℕ, ρ zl = zl ^ a := by
        intro ρ
        have : NeZero (orderOf zl) := ⟨ho.ne'⟩
        have h1 : (ρ zl) ^ orderOf zl = 1 := by
          rw [← map_pow, pow_orderOf_eq_one, map_one]
        obtain ⟨a, _, ha⟩ := prim.eq_pow_of_pow_eq_one h1
        exact ⟨a, ha.symm⟩
      obtain ⟨a, ha⟩ := act σ
      obtain ⟨b, hb⟩ := act τ
      rw [ha, hb, map_pow, map_pow, ha, hb, ← pow_mul, ← pow_mul, Nat.mul_comm]
    exact DFunLike.congr_fun this ⟨x, hxK⟩
  set xl : L := ⟨x, hKL hxK⟩ with hxl
  set r : ℝ := (p : ℝ) ^ ((p : ℝ)⁻¹) with hr
  have hrp : r ^ p = (p : ℝ) := Real.rpow_inv_natCast_pow (Nat.cast_nonneg p) hp.ne_zero
  have hrpC : ((r : ℂ)) ^ p = (p : ℂ) := by
    rw [← Complex.ofReal_pow, hrp, Complex.ofReal_natCast]
  have hr0 : (r : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne_zero] at hrpC
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hrpC.symm
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℕ)) with hω
  have prim : IsPrimitiveRoot ω p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  let rl : L := ⟨(r : ℂ), alg _ p hpos p (by simpa using hrpC)⟩
  let wl : L := ⟨ω, alg _ p hpos 1 (by simp [prim.pow_eq_one])⟩
  have irr : Irreducible (X ^ p - C (p : ℚ)) :=
    X_pow_sub_C_irreducible_of_prime hp (notpow p hp)
  have mp : ∀ y : L, y ^ p = (p : L) → minpoly ℚ y = X ^ p - C (p : ℚ) := by
    intro y hy
    refine (minpoly.eq_of_irreducible_of_monic irr ?_ (monic_X_pow_sub_C _ hp.ne_zero)).symm
    simp [hy]
  have conj : ∀ y y' : L, y ^ p = (p : L) → y' ^ p = (p : L) → ∃ σ : L ≃ₐ[ℚ] L, σ y = y' := by
    intro y y' hy hy'
    have h : IsConjRoot ℚ y' y := (mp y' hy').trans (mp y hy).symm
    exact h.exists_algEquiv
  have h1 : xl ^ p = (p : L) := by
    apply Subtype.ext
    simpa [hxl] using hx
  have h2 : rl ^ p = (p : L) := by
    apply Subtype.ext
    simpa [rl] using hrpC
  have hwp : wl ^ p = 1 := by
    apply Subtype.ext
    simpa [wl] using prim.pow_eq_one
  have h3 : (rl * wl) ^ p = (p : L) := by
    rw [mul_pow, h2, hwp, mul_one]
  obtain ⟨τ, hτ⟩ := conj xl rl h1 h2
  obtain ⟨σ, hσ⟩ := conj rl (rl * wl) h2 h3
  let c : L ≃ₐ[ℚ] L := (Complex.conjAe.restrictScalars ℚ).restrictNormal L
  have hc : ∀ y : L, ((c y : L) : ℂ) = (starRingEnd ℂ) (y : ℂ) := fun y =>
    AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) L y
  have key : c (σ rl) = σ (c rl) := by
    have a : c (σ (τ xl)) = σ (τ (c xl)) := comm c (σ * τ)
    have b : c (τ xl) = τ (c xl) := comm c τ
    rw [← hτ, a, b]
  have crl : c rl = rl := by
    apply Subtype.ext
    rw [hc]
    exact Complex.conj_ofReal r
  rw [crl, hσ, map_mul, crl] at key
  have hwl : rl ≠ 0 := by
    intro h0
    exact hr0 (congrArg Subtype.val h0)
  have k2 : c wl = wl := mul_left_cancel₀ hwl key
  have k3 : (starRingEnd ℂ) ω = ω := by
    have := congrArg Subtype.val k2
    rwa [hc] at this
  have k4 : (starRingEnd ℂ) ω = ω⁻¹ :=
    (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one prim.pow_eq_one hp.ne_zero)).symm
  have hw0 : ω ≠ 0 := prim.ne_zero hp.ne_zero
  have k5 : ω ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 2 [← k3]
    rw [k4, mul_inv_cancel₀ hw0]
  have k6 := Nat.le_of_dvd (by norm_num) (prim.dvd_of_pow_eq_one 2 k5)
  have := hp.two_le
  omega
theorem main_aux : (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ ∃ x ∈ K p, x ^ p = (p : ℂ)) ∧
    (∃ x ∈ K 2, x ^ 2 = (2 : ℂ))  := by
  exact ⟨fun p hp hp2 => odd_part p hp hp2, two_part⟩
end OMAAux_S_mo_88242

theorem OMA.solution : type_of% @OMA.S_mo_88242.main := by exact @OMAAux_S_mo_88242.main_aux
