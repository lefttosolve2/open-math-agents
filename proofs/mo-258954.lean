import OMAStatements.S_mo_258954

open Polynomial NumberField
open scoped BigOperators Classical

namespace OMA.S_mo_258954

private noncomputable def PL : Polynomial ℚ := X ^ 2 + C 3

private lemma PL_monic : PL.Monic := by
  unfold PL
  exact monic_X_pow_add_C 3 (by norm_num)

private lemma PL_natDegree : PL.natDegree = 2 := by
  unfold PL
  compute_degree!

private lemma PL_ne_zero : PL ≠ 0 := PL_monic.ne_zero

private lemma PL_irred : Irreducible PL := by
  have hdeg : PL.natDegree = 2 := PL_natDegree
  have hno : ∀ r : ℚ, PL.eval r ≠ 0 := by
    intro r
    simp only [PL, eval_add, eval_pow, eval_X, eval_C]
    nlinarith [sq_nonneg r]
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have ha0 : a ≠ 0 := fun h => PL_ne_zero (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => PL_ne_zero (by rw [hab, h, mul_zero])
    have hsum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl)
    · by_cases hb : b.natDegree = 0
      · right
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl)
      · have ha1 : a.natDegree = 1 := by omega
        have hda : a.degree = 1 := by rw [Polynomial.degree_eq_natDegree ha0, ha1]; rfl
        rcases Polynomial.exists_root_of_degree_eq_one hda with ⟨r, hr⟩
        have hroot : PL.eval r = 0 := by
          rw [hab, eval_mul, Polynomial.IsRoot.def.mp hr, zero_mul]
        exact (hno r hroot).elim

private local instance : Fact (Irreducible PL) := ⟨PL_irred⟩

private abbrev L : Type := AdjoinRoot PL

private noncomputable def sL : L := AdjoinRoot.root PL

private lemma sL_sq : sL ^ 2 = -3 := by
  have h : Polynomial.eval₂ (algebraMap ℚ L) sL (X ^ 2 + C 3) = 0 := AdjoinRoot.eval₂_root PL
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_ofNat] at h
  linear_combination h

private lemma L_decomp (x : L) :
    ∃ a b : ℚ, x = algebraMap ℚ L a + algebraMap ℚ L b * sL := by
  rcases AdjoinRoot.mk_surjective x with ⟨q, rfl⟩
  let r : Polynomial ℚ := q % PL
  have hmk : AdjoinRoot.mk PL q = AdjoinRoot.mk PL r := by
    have hdiv := EuclideanDomain.div_add_mod q PL
    have h1 : AdjoinRoot.mk PL (PL * (q / PL) + q % PL) = AdjoinRoot.mk PL q :=
      congrArg (AdjoinRoot.mk PL) hdiv
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add] at h1
    exact h1.symm
  have hdeg_lt : r.degree < PL.degree := Polynomial.degree_mod_lt q PL_ne_zero
  have hdeg2 : PL.degree = 2 := by rw [Polynomial.degree_eq_natDegree PL_ne_zero, PL_natDegree]; rfl
  have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · have hge : (2 : WithBot ℕ) ≤ (n + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
      have hgt : r.degree < (n + 2 : ℕ) := lt_of_lt_of_le (hdeg2 ▸ hdeg_lt) hge
      rw [Polynomial.coeff_eq_zero_of_degree_lt hgt]
      simp
  have hre : AdjoinRoot.mk PL r = algebraMap ℚ L (r.coeff 0) + algebraMap ℚ L (r.coeff 1) * sL := by
    conv_lhs => rw [hr_eq]
    rw [map_add, map_mul]
    rfl
  exact ⟨r.coeff 0, r.coeff 1, hmk.trans hre⟩

private lemma L_lin_zero {a b : ℚ} (h : algebraMap ℚ L a + algebraMap ℚ L b * sL = 0) :
    a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb0
    have hs : sL = algebraMap ℚ L (-a / b) := by
      have h1 : algebraMap ℚ L b * sL = -(algebraMap ℚ L a) := eq_neg_of_add_eq_zero_right h
      have hbi : algebraMap ℚ L b ≠ 0 := by
        intro h0
        exact hb0 ((algebraMap ℚ L).injective (by simpa using h0))
      apply mul_left_cancel₀ hbi
      rw [h1, ← map_mul]
      have hq : b * (-a / b) = -a := mul_div_cancel₀ (-a) hb0
      rw [hq, map_neg]
    have hsq := sL_sq
    rw [hs, ← map_pow] at hsq
    have hq : (-a / b) ^ 2 = (-3 : ℚ) := by
      apply (algebraMap ℚ L).injective
      simpa using hsq
    nlinarith [sq_nonneg (-a / b)]
  subst hb
  simp only [map_zero, zero_mul, add_zero] at h
  exact ⟨(algebraMap ℚ L).injective (by simpa using h), rfl⟩

private lemma no_rat_cube_two (q : ℚ) : q ^ 3 ≠ 2 := by
  intro hq
  have hnd : (q.num : ℚ) = q * (q.den : ℚ) := by
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    calc (q.num : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := (div_mul_cancel₀ _ hd).symm
      _ = q * (q.den : ℚ) := by rw [Rat.num_div_den]
  have hpow : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := by
    rw [hnd, mul_pow, hq]
  have hint : (q.num : ℤ) ^ 3 = 2 * (q.den : ℤ) ^ 3 := by
    exact_mod_cast hpow
  have hnum_even : 2 ∣ q.num := by
    by_contra hodd
    have hmod : q.num % 2 = 1 := by omega
    let t : ℤ := q.num / 2
    have ht : q.num = 2 * t + 1 := by omega
    have hcube : q.num ^ 3 = 2 * (4 * t ^ 3 + 6 * t ^ 2 + 3 * t) + 1 := by rw [ht]; ring
    omega
  rcases hnum_even with ⟨k, hk⟩
  have hden_cube : (q.den : ℤ) ^ 3 = 4 * k ^ 3 := by
    rw [hk] at hint
    linarith
  have hden_even : 2 ∣ (q.den : ℤ) := by
    by_contra hodd
    have hmod : (q.den : ℤ) % 2 = 1 := by omega
    let t : ℤ := (q.den : ℤ) / 2
    have ht : (q.den : ℤ) = 2 * t + 1 := by omega
    have hcube : (q.den : ℤ) ^ 3 = 2 * (4 * t ^ 3 + 6 * t ^ 2 + 3 * t) + 1 := by rw [ht]; ring
    omega
  have h2_num : 2 ∣ q.num.natAbs := by
    rw [hk]
    omega
  have h2_den : 2 ∣ q.den := by
    rcases hden_even with ⟨m, hm⟩
    omega
  have h2_gcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd h2_num h2_den
  rw [q.reduced] at h2_gcd
  omega

private noncomputable def PK : Polynomial L := X ^ 3 - C (2 : L)

private lemma PK_monic : PK.Monic := by
  unfold PK
  rw [sub_eq_add_neg, ← map_neg]
  exact monic_X_pow_add_C (-2 : L) (by norm_num)

private lemma PK_natDegree : PK.natDegree = 3 := by
  unfold PK
  compute_degree!

private lemma PK_ne_zero : PK ≠ 0 := PK_monic.ne_zero

private lemma PK_irred : Irreducible PK := by
  have hdeg : PK.natDegree = 3 := PK_natDegree
  have hno : ∀ z : L, PK.eval z ≠ 0 := by
    intro z hz
    simp only [PK, eval_sub, eval_pow, eval_X, eval_C] at hz
    have hz3 : z ^ 3 = 2 := sub_eq_zero.mp hz
    rcases L_decomp z with ⟨a, b, rfl⟩
    have hexp : (algebraMap ℚ L a + algebraMap ℚ L b * sL) ^ 3 - 2 =
        algebraMap ℚ L (a ^ 3 - 9 * a * b ^ 2 - 2) +
        algebraMap ℚ L (3 * a ^ 2 * b - 3 * b ^ 3) * sL := by
      have hs2 : sL ^ 2 = -3 := sL_sq
      have hs3 : sL ^ 3 = -3 * sL := by rw [pow_succ, hs2]
      simp only [map_sub, map_mul, map_pow, map_ofNat]
      linear_combination (3 * (algebraMap ℚ L a) * (algebraMap ℚ L b) ^ 2) * hs2 +
        (algebraMap ℚ L b) ^ 3 * hs3
    have h0 : algebraMap ℚ L (a ^ 3 - 9 * a * b ^ 2 - 2) +
        algebraMap ℚ L (3 * a ^ 2 * b - 3 * b ^ 3) * sL = 0 := by
      rw [← hexp, hz3, sub_self]
    rcases L_lin_zero h0 with ⟨hre, him⟩
    have hfac : 3 * b * (a - b) * (a + b) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | hab_add
    · rcases mul_eq_zero.mp h1 with h3b | hab_sub
      · have hb0 : b = 0 := by linarith
        subst hb0
        exact no_rat_cube_two a (by linarith)
      · have hab : a = b := sub_eq_zero.mp hab_sub
        subst hab
        exact no_rat_cube_two (-2 * a) (by linarith)
    · have hab : a = -b := eq_neg_of_add_eq_zero_left hab_add
      subst hab
      exact no_rat_cube_two (2 * b) (by linarith)
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have ha0 : a ≠ 0 := fun h => PK_ne_zero (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h => PK_ne_zero (by rw [hab, h, mul_zero])
    have hsum : a.natDegree + b.natDegree = 3 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
    by_cases ha : a.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl)
    · by_cases hb : b.natDegree = 0
      · right
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl)
      · have hone : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
        rcases hone with ha1 | hb1
        · have hda : a.degree = 1 := by rw [Polynomial.degree_eq_natDegree ha0, ha1]; rfl
          rcases Polynomial.exists_root_of_degree_eq_one hda with ⟨r, hr⟩
          exact (hno r (by rw [hab, eval_mul, Polynomial.IsRoot.def.mp hr, zero_mul])).elim
        · have hdb : b.degree = 1 := by rw [Polynomial.degree_eq_natDegree hb0, hb1]; rfl
          rcases Polynomial.exists_root_of_degree_eq_one hdb with ⟨r, hr⟩
          exact (hno r (by rw [hab, eval_mul, Polynomial.IsRoot.def.mp hr, mul_zero])).elim

private local instance : Fact (Irreducible PK) := ⟨PK_irred⟩

private abbrev K : Type := AdjoinRoot PK

private local instance : CharZero L :=
  ⟨fun m n h => by
    have h' : algebraMap ℚ L (m : ℚ) = algebraMap ℚ L (n : ℚ) := by simpa using h
    exact_mod_cast (algebraMap ℚ L).injective h'⟩

private local instance : CharZero K :=
  ⟨fun m n h => by
    have h' : algebraMap L K (algebraMap ℚ L (m : ℚ)) = algebraMap L K (algebraMap ℚ L (n : ℚ)) := by
      simpa using h
    exact_mod_cast (algebraMap ℚ L).injective ((algebraMap L K).injective h')⟩

private local instance : IsScalarTower ℚ L K :=
  IsScalarTower.of_algebraMap_eq fun q => by
    have h : algebraMap ℚ K = (algebraMap L K).comp (algebraMap ℚ L) :=
      RingHom.ext_rat _ _
    exact congrArg (fun f => f q) h

private lemma finrank_L : Module.finrank ℚ L = 2 := by
  have h := (AdjoinRoot.powerBasis PL_ne_zero).finrank
  rw [AdjoinRoot.powerBasis_dim, PL_natDegree] at h
  exact h

private lemma finrank_K_L : Module.finrank L K = 3 := by
  have h := (AdjoinRoot.powerBasis PK_ne_zero).finrank
  rw [AdjoinRoot.powerBasis_dim, PK_natDegree] at h
  exact h

private lemma finrank_K : Module.finrank ℚ K = 6 := by
  rw [← Module.finrank_mul_finrank ℚ L K, finrank_L, finrank_K_L]

private local instance : FiniteDimensional ℚ K :=
  Module.finite_of_finrank_pos (by rw [finrank_K]; omega)

private local instance : NumberField K := NumberField.mk

private noncomputable def αK : K := AdjoinRoot.root PK
private noncomputable def sK : K := algebraMap L K sL
private noncomputable def ωK : K := (-1 + sK) / 2

private lemma αK_cube : αK ^ 3 = 2 := by
  have h := AdjoinRoot.eval₂_root PK
  rw [PK, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_ofNat] at h
  exact sub_eq_zero.mp h

private lemma sK_sq : sK ^ 2 = -3 := by
  unfold sK
  rw [← map_pow, sL_sq, map_neg, map_ofNat]

private lemma ωK_sq : ωK ^ 2 + ωK + 1 = 0 := by
  unfold ωK
  have h := sK_sq
  linear_combination (1 / 4 : K) * h

private lemma ωK_cube : ωK ^ 3 = 1 := by
  have h := ωK_sq
  linear_combination (ωK - 1) * h

private lemma K_decomp (x : K) :
    ∃ p₀ p₁ p₂ : L, x = algebraMap L K p₀ + algebraMap L K p₁ * αK + algebraMap L K p₂ * αK ^ 2 := by
  rcases AdjoinRoot.mk_surjective x with ⟨q, rfl⟩
  let r : Polynomial L := q % PK
  have hmk : AdjoinRoot.mk PK q = AdjoinRoot.mk PK r := by
    have hdiv := EuclideanDomain.div_add_mod q PK
    have h1 : AdjoinRoot.mk PK (PK * (q / PK) + q % PK) = AdjoinRoot.mk PK q :=
      congrArg (AdjoinRoot.mk PK) hdiv
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add] at h1
    exact h1.symm
  have hdeg_lt : r.degree < PK.degree := Polynomial.degree_mod_lt q PK_ne_zero
  have hdeg3 : PK.degree = 3 := by rw [Polynomial.degree_eq_natDegree PK_ne_zero, PK_natDegree]; rfl
  have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X + C (r.coeff 2) * X ^ 2 := by
    ext n
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · simp
    · have hge : (3 : WithBot ℕ) ≤ (n + 3 : ℕ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
      have hgt : r.degree < (n + 3 : ℕ) := lt_of_lt_of_le (hdeg3 ▸ hdeg_lt) hge
      rw [Polynomial.coeff_eq_zero_of_degree_lt hgt]
      simp
  have hre : AdjoinRoot.mk PK r =
      algebraMap L K (r.coeff 0) + algebraMap L K (r.coeff 1) * αK + algebraMap L K (r.coeff 2) * αK ^ 2 := by
    conv_lhs => rw [hr_eq]
    rw [map_add, map_add, map_mul, map_mul, map_pow]
    rfl
  exact ⟨r.coeff 0, r.coeff 1, r.coeff 2, hmk.trans hre⟩

-- Complex constants and the 3 embeddings fixing L -> I * sqrt 3
private noncomputable def r3 : ℝ := Real.sqrt 3
private noncomputable def c2 : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
private noncomputable def ζ : ℂ := (-1 + Complex.I * (r3 : ℂ)) / 2

private lemma r3_pos : 0 < r3 := Real.sqrt_pos.mpr (by norm_num)
private lemma r3_sq : r3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma c2_pos : 0 < c2 := Real.rpow_pos_of_pos (by norm_num) _
private lemma c2_cube : c2 ^ 3 = 2 := by
  unfold c2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

private lemma c2_gt_one : 1 < c2 := by
  by_contra h
  push Not at h
  have h0 : 0 ≤ c2 := le_of_lt c2_pos
  have hsq : c2 ^ 2 ≤ 1 := by nlinarith
  have hcube : c2 ^ 3 ≤ 1 := by nlinarith
  linarith [c2_cube]

private lemma c2_lt_two : c2 < 2 := by
  by_contra h
  push Not at h
  have hsq : 4 ≤ c2 ^ 2 := by nlinarith
  have hcube : 8 ≤ c2 ^ 3 := by nlinarith
  linarith [c2_cube]

private lemma Isqrt3_sq : (Complex.I * (r3 : ℂ)) ^ 2 = -3 := by
  have hr : ((r3 : ℂ) ^ 2) = 3 := by exact_mod_cast r3_sq
  calc (Complex.I * (r3 : ℂ)) ^ 2 = Complex.I ^ 2 * (r3 : ℂ) ^ 2 := by ring
    _ = (-1) * 3 := by rw [Complex.I_sq, hr]
    _ = -3 := by ring

private lemma ζ_sq : ζ ^ 2 + ζ + 1 = 0 := by
  unfold ζ
  have h := Isqrt3_sq
  linear_combination (1 / 4 : ℂ) * h

private lemma ζ_cube : ζ ^ 3 = 1 := by
  have h := ζ_sq
  linear_combination (ζ - 1) * h

private lemma star_ζ : starRingEnd ℂ ζ = ζ ^ 2 := by
  have hsum : starRingEnd ℂ ζ + ζ = -1 := by
    unfold ζ
    simp only [map_div₀, map_add, map_neg, map_one, map_mul, Complex.conj_I,
      Complex.conj_ofReal, map_ofNat]
    ring
  linear_combination hsum - ζ_sq

private noncomputable def ιL : L →+* ℂ :=
  AdjoinRoot.lift (algebraMap ℚ ℂ) (Complex.I * (r3 : ℂ)) (by
    rw [PL, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_ofNat, Isqrt3_sq]
    ring)

private lemma ιL_sL : ιL sL = Complex.I * (r3 : ℂ) := AdjoinRoot.lift_root _

private noncomputable def τ (k : Fin 3) : K →+* ℂ :=
  AdjoinRoot.lift ιL (ζ ^ k.val * (c2 : ℂ)) (by
    rw [PK, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_ofNat]
    have hc : (c2 : ℂ) ^ 3 = 2 := by exact_mod_cast c2_cube
    have hz : (ζ ^ k.val) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, ζ_cube, one_pow]
    calc (ζ ^ k.val * (c2 : ℂ)) ^ 3 - 2 = (ζ ^ k.val) ^ 3 * (c2 : ℂ) ^ 3 - 2 := by ring
      _ = 1 * 2 - 2 := by rw [hz, hc]
      _ = 0 := by ring)

private lemma τ_αK (k : Fin 3) : τ k αK = ζ ^ k.val * (c2 : ℂ) := AdjoinRoot.lift_root _

private lemma τ_sK (k : Fin 3) : τ k sK = Complex.I * (r3 : ℂ) := by
  change AdjoinRoot.lift ιL (ζ ^ k.val * (c2 : ℂ)) _ (AdjoinRoot.of PK sL) = _
  rw [AdjoinRoot.lift_of, ιL_sL]

private lemma τ_ωK (k : Fin 3) : τ k ωK = ζ := by
  unfold ωK ζ
  rw [map_div₀, map_add, map_neg, map_one, map_ofNat, τ_sK]

private lemma τ_inj : Function.Injective τ := by
  intro i j hij
  have hα : ζ ^ i.val * (c2 : ℂ) = ζ ^ j.val * (c2 : ℂ) := by
    rw [← τ_αK i, ← τ_αK j, hij]
  have hc0 : (c2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt c2_pos)
  have hζ : ζ ^ i.val = ζ ^ j.val := mul_right_cancel₀ hc0 hα
  have him_ζ : ζ.im = r3 / 2 := by
    unfold ζ
    simp
  have him_ζ2 : (ζ ^ 2).im = -(r3 / 2) := by
    rw [← star_ζ, Complex.conj_im, him_ζ]
  have hrpos := r3_pos
  have h10 : ζ ≠ 1 := fun h => by
    have := congrArg Complex.im h
    simp [him_ζ] at this
    linarith
  have h20 : ζ ^ 2 ≠ 1 := fun h => by
    have := congrArg Complex.im h
    simp [him_ζ2] at this
    linarith
  have h21 : ζ ^ 2 ≠ ζ := fun h => by
    have := congrArg Complex.im h
    simp [him_ζ, him_ζ2] at this
    linarith
  fin_cases i <;> fin_cases j <;> dsimp only at hζ ⊢
  all_goals simp only [pow_zero, pow_one] at hζ
  all_goals first
    | rfl
    | exact (h10 hζ).elim
    | exact (h10 hζ.symm).elim
    | exact (h20 hζ).elim
    | exact (h20 hζ.symm).elim
    | exact (h21 hζ).elim
    | exact (h21 hζ.symm).elim

private lemma embedding_sK_cases (φ : K →+* ℂ) :
    φ sK = Complex.I * (r3 : ℂ) ∨ φ sK = -(Complex.I * (r3 : ℂ)) := by
  have h1 : (φ sK) ^ 2 = (Complex.I * (r3 : ℂ)) ^ 2 := by
    rw [← map_pow, sK_sq, map_neg, map_ofNat, Isqrt3_sq]
  have h2 : (φ sK - Complex.I * (r3 : ℂ)) * (φ sK + Complex.I * (r3 : ℂ)) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp h2 with h | h
  · left; exact sub_eq_zero.mp h
  · right; exact eq_neg_of_add_eq_zero_left h

private lemma embedding_eq_τ (φ : K →+* ℂ) (hs : φ sK = Complex.I * (r3 : ℂ)) :
    ∃ k : Fin 3, φ = τ k := by
  have hL : φ.comp (algebraMap L K) = ιL := by
    apply AdjoinRoot.ringHom_ext
    · exact RingHom.ext_rat _ _
    · change φ sK = ιL sL
      rw [hs, ιL_sL]
  have hα3 : (φ αK) ^ 3 = (c2 : ℂ) ^ 3 := by
    have hc : (c2 : ℂ) ^ 3 = 2 := by exact_mod_cast c2_cube
    rw [← map_pow, αK_cube, map_ofNat, hc]
  have hfac : (φ αK - (c2 : ℂ)) * (φ αK - ζ * (c2 : ℂ)) * (φ αK - ζ ^ 2 * (c2 : ℂ)) = 0 := by
    have h1 := ζ_sq
    have h2 := ζ_cube
    linear_combination hα3 - (c2 : ℂ) * (φ αK) ^ 2 * h1 + (c2 : ℂ) ^ 2 * (φ αK) * (ζ * h1) -
      (c2 : ℂ) ^ 3 * h2
  have hcase : φ αK = ζ ^ (0 : Fin 3).val * (c2 : ℂ) ∨
      φ αK = ζ ^ (1 : Fin 3).val * (c2 : ℂ) ∨
      φ αK = ζ ^ (2 : Fin 3).val * (c2 : ℂ) := by
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; simpa using sub_eq_zero.mp h1
      · right; left; simpa using sub_eq_zero.mp h2
    · right; right; simpa using sub_eq_zero.mp h3
  rcases hcase with h0 | h1 | h2
  · refine ⟨0, AdjoinRoot.ringHom_ext ?_ ?_⟩
    · exact hL.trans (by apply AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _); exact (τ_sK 0).symm ▸ ιL_sL)
    · exact h0.trans (τ_αK 0).symm
  · refine ⟨1, AdjoinRoot.ringHom_ext ?_ ?_⟩
    · exact hL.trans (by apply AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _); exact (τ_sK 1).symm ▸ ιL_sL)
    · exact h1.trans (τ_αK 1).symm
  · refine ⟨2, AdjoinRoot.ringHom_ext ?_ ?_⟩
    · exact hL.trans (by apply AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _); exact (τ_sK 2).symm ▸ ιL_sL)
    · exact h2.trans (τ_αK 2).symm

private lemma embedding_not_real (φ : K →+* ℂ) : ¬ ComplexEmbedding.IsReal φ := by
  intro hr
  have hstar : starRingEnd ℂ (φ sK) = φ sK := by
    have := ComplexEmbedding.isReal_iff.mp hr
    exact congrArg (fun f : K →+* ℂ => f sK) this
  have hne : (Complex.I * (r3 : ℂ)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt r3_pos))
  rcases embedding_sK_cases φ with h | h <;>
    rw [h] at hstar <;>
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg] at hstar
  · exact hne (by linear_combination - (1 / 2 : ℂ) * hstar)
  · exact hne (by linear_combination (1 / 2 : ℂ) * hstar)

private lemma all_places_complex (w : InfinitePlace K) : w.IsComplex :=
  InfinitePlace.isComplex_iff.mpr (embedding_not_real w.embedding)

private lemma nrReal_K : InfinitePlace.nrRealPlaces K = 0 := by
  rw [InfinitePlace.nrRealPlaces, Fintype.card_eq_zero_iff]
  refine ⟨fun ⟨w, hw⟩ => InfinitePlace.not_isReal_iff_isComplex.mpr (all_places_complex w) hw⟩

private lemma nrComplex_K : InfinitePlace.nrComplexPlaces K = 3 := by
  have h := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [nrReal_K, finrank_K] at h
  omega

private lemma card_places_K : Fintype.card (InfinitePlace K) = 3 := by
  have heq : Fintype.card {w : InfinitePlace K // w.IsComplex} = Fintype.card (InfinitePlace K) :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv all_places_complex)
  rw [← heq]
  exact nrComplex_K

private lemma rank_K : Units.rank K = 2 := by
  unfold Units.rank
  rw [card_places_K]

private lemma maximalRealSubfield_eq_rat (x : K) (hx : x ∈ maximalRealSubfield K) :
    ∃ q : ℚ, x = algebraMap ℚ K q := by
  rcases K_decomp x with ⟨p₀, p₁, p₂, rfl⟩
  rcases L_decomp p₀ with ⟨a₀, b₀, rfl⟩
  rcases L_decomp p₁ with ⟨a₁, b₁, rfl⟩
  rcases L_decomp p₂ with ⟨a₂, b₂, rfl⟩
  have hreal : ∀ k : Fin 3, starRingEnd ℂ (τ k (algebraMap L K (algebraMap ℚ L a₀ + algebraMap ℚ L b₀ * sL) +
      algebraMap L K (algebraMap ℚ L a₁ + algebraMap ℚ L b₁ * sL) * αK +
      algebraMap L K (algebraMap ℚ L a₂ + algebraMap ℚ L b₂ * sL) * αK ^ 2)) =
      τ k (algebraMap L K (algebraMap ℚ L a₀ + algebraMap ℚ L b₀ * sL) +
      algebraMap L K (algebraMap ℚ L a₁ + algebraMap ℚ L b₁ * sL) * αK +
      algebraMap L K (algebraMap ℚ L a₂ + algebraMap ℚ L b₂ * sL) * αK ^ 2) := fun k =>
    (mem_maximalRealSubfield_iff _).mp hx (τ k)
  let q₀ : ℂ := (a₀ : ℂ) + (b₀ : ℂ) * (Complex.I * (r3 : ℂ))
  let q₁ : ℂ := (a₁ : ℂ) + (b₁ : ℂ) * (Complex.I * (r3 : ℂ))
  let q₂ : ℂ := (a₂ : ℂ) + (b₂ : ℂ) * (Complex.I * (r3 : ℂ))
  have heval : ∀ k : Fin 3,
      τ k (algebraMap L K (algebraMap ℚ L a₀ + algebraMap ℚ L b₀ * sL) +
        algebraMap L K (algebraMap ℚ L a₁ + algebraMap ℚ L b₁ * sL) * αK +
        algebraMap L K (algebraMap ℚ L a₂ + algebraMap ℚ L b₂ * sL) * αK ^ 2) =
      q₀ + q₁ * (ζ ^ k.val * (c2 : ℂ)) + q₂ * (ζ ^ k.val * (c2 : ℂ)) ^ 2 := by
    intro k
    have hq : ∀ r : ℚ, τ k (algebraMap L K (algebraMap ℚ L r)) = (r : ℂ) := fun r => by
      have : (τ k).comp ((algebraMap L K).comp (algebraMap ℚ L)) = algebraMap ℚ ℂ :=
        RingHom.ext_rat _ _
      exact congrArg (fun f => f r) this
    simp only [map_add, map_mul, map_pow, hq, τ_αK]
    change (a₀ : ℂ) + (b₀ : ℂ) * τ k sK + ((a₁ : ℂ) + (b₁ : ℂ) * τ k sK) * (ζ ^ k.val * (c2 : ℂ)) +
      ((a₂ : ℂ) + (b₂ : ℂ) * τ k sK) * (ζ ^ k.val * (c2 : ℂ)) ^ 2 = _
    rw [τ_sK]
  have hr0 := hreal 0; rw [heval 0] at hr0
  have hr1 := hreal 1; rw [heval 1] at hr1
  have hr2 := hreal 2; rw [heval 2] at hr2
  set y₁ : ℂ := q₁ * (c2 : ℂ)
  set y₂ : ℂ := q₂ * (c2 : ℂ) ^ 2
  have he0 : starRingEnd ℂ q₀ + starRingEnd ℂ y₁ + starRingEnd ℂ y₂ = q₀ + y₁ + y₂ := by
    simpa [y₁, y₂] using hr0
  have he1 : starRingEnd ℂ q₀ + ζ ^ 2 * starRingEnd ℂ y₁ + ζ * starRingEnd ℂ y₂ =
      q₀ + ζ * y₁ + ζ ^ 2 * y₂ := by
    have := hr1
    simp only [Fin.val_one, pow_one, map_add, map_mul, map_pow, star_ζ, Complex.conj_ofReal] at this
    simp only [y₁, y₂, map_mul, map_pow, Complex.conj_ofReal]
    linear_combination this - (starRingEnd ℂ q₂ * (c2 : ℂ) ^ 2 * ζ) * ζ_cube
  have he2 : starRingEnd ℂ q₀ + ζ * starRingEnd ℂ y₁ + ζ ^ 2 * starRingEnd ℂ y₂ =
      q₀ + ζ ^ 2 * y₁ + ζ * y₂ := by
    have := hr2
    simp only [Fin.val_two, map_add, map_mul, map_pow, star_ζ, Complex.conj_ofReal] at this
    simp only [y₁, y₂, map_mul, map_pow, Complex.conj_ofReal]
    linear_combination this - (starRingEnd ℂ q₁ * (c2 : ℂ) * ζ) * ζ_cube +
      (q₂ * (c2 : ℂ) ^ 2 * ζ) * ζ_cube -
      (starRingEnd ℂ q₂ * (c2 : ℂ) ^ 2 * (ζ ^ 5 + ζ ^ 2)) * ζ_cube
  have hq0_real : starRingEnd ℂ q₀ = q₀ := by
    have hsum : 3 * starRingEnd ℂ q₀ = 3 * q₀ := by
      linear_combination he0 + he1 + he2 -
        (starRingEnd ℂ y₁ + starRingEnd ℂ y₂ - y₁ - y₂) * ζ_sq
    linear_combination (1 / 3 : ℂ) * hsum
  have hb0 : b₀ = 0 := by
    have him := congrArg Complex.im hq0_real
    simp only [q₀, Complex.conj_im, Complex.add_im, Complex.ratCast_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ratCast_re] at him
    have hbr : (b₀ : ℝ) * r3 = 0 := by linarith
    have hb_real : (b₀ : ℝ) = 0 := (mul_eq_zero.mp hbr).resolve_right (ne_of_gt r3_pos)
    exact_mod_cast hb_real
  have hy21 : starRingEnd ℂ y₂ = y₁ := by
    have hcomb : 3 * starRingEnd ℂ y₂ = 3 * y₁ := by
      linear_combination he0 + ζ ^ 2 * he1 + ζ * he2 -
        (starRingEnd ℂ q₀ - q₀) * ζ_sq -
        (starRingEnd ℂ y₁ - y₂) * ζ_sq -
        (starRingEnd ℂ y₁ - y₂) * ζ * ζ_cube -
        2 * (starRingEnd ℂ y₂ - y₁) * ζ_cube
    linear_combination (1 / 3 : ℂ) * hcomb
  have hre_y := congrArg Complex.re hy21
  have him_y := congrArg Complex.im hy21
  simp only [y₁, y₂, q₁, q₂, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ratCast_re, Complex.ratCast_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, sq] at hre_y him_y
  have hre_eq : (a₂ : ℝ) * (c2 * c2) = (a₁ : ℝ) * c2 := by linarith
  have ha2 : a₂ = 0 := by
    by_contra ha2_ne
    have hdiv : (a₁ : ℝ) / (a₂ : ℝ) = c2 := by
      have ha2r : (a₂ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr ha2_ne
      have hc0 : c2 ≠ 0 := ne_of_gt c2_pos
      have hfac : c2 * ((a₂ : ℝ) * c2 - (a₁ : ℝ)) = 0 := by linarith
      have hlin : (a₂ : ℝ) * c2 = (a₁ : ℝ) := by
        have h0 := (mul_eq_zero.mp hfac).resolve_left hc0
        linarith
      field_simp [ha2r]
      linarith
    have hqcube : ((a₁ / a₂ : ℚ) : ℝ) ^ 3 = 2 := by
      push_cast
      rw [hdiv, c2_cube]
    exact no_rat_cube_two (a₁ / a₂) (by exact_mod_cast hqcube)
  have ha1 : a₁ = 0 := by
    subst ha2
    have ha1c : (a₁ : ℝ) * c2 = 0 := by
      simp only [Rat.cast_zero, zero_mul] at hre_eq
      exact hre_eq.symm
    have ha1r : (a₁ : ℝ) = 0 := (mul_eq_zero.mp ha1c).resolve_right (ne_of_gt c2_pos)
    exact_mod_cast ha1r
  have hb2 : b₂ = 0 := by
    by_contra hb2_ne
    have hdiv : -(b₁ : ℝ) / (b₂ : ℝ) = c2 := by
      have hb2r : (b₂ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hb2_ne
      have hc0 : c2 ≠ 0 := ne_of_gt c2_pos
      have hr0 : r3 ≠ 0 := ne_of_gt r3_pos
      have hfac : r3 * c2 * (-(b₂ : ℝ) * c2 - (b₁ : ℝ)) = 0 := by linarith
      have hlin : -(b₂ : ℝ) * c2 = (b₁ : ℝ) := by
        have h0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hr0 hc0)
        linarith
      field_simp [hb2r]
      linarith
    have hqcube : ((-b₁ / b₂ : ℚ) : ℝ) ^ 3 = 2 := by
      push_cast
      rw [hdiv, c2_cube]
    exact no_rat_cube_two (-b₁ / b₂) (by exact_mod_cast hqcube)
  have hb1 : b₁ = 0 := by
    subst hb2
    simp only [Rat.cast_zero, zero_mul, sub_zero, add_zero] at him_y
    have hbr : (b₁ : ℝ) * r3 * c2 = 0 := by linarith
    have hb1r : (b₁ : ℝ) = 0 := by
      rcases mul_eq_zero.mp hbr with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_right (ne_of_gt r3_pos)
      · exact (ne_of_gt c2_pos h2).elim
    exact_mod_cast hb1r
  subst hb0; subst ha1; subst hb1; subst ha2; subst hb2
  refine ⟨a₀, ?_⟩
  simp only [map_zero, zero_mul, add_zero]
  exact (IsScalarTower.algebraMap_apply ℚ L K a₀).symm

private lemma not_isCMField_K : ¬ IsCMField K := by
  intro hcm
  have hquad : Module.finrank (maximalRealSubfield K) K = 2 :=
    Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield K) K
  let f : ℚ →ₗ[ℚ] maximalRealSubfield K :=
    { toFun := fun q => ⟨algebraMap ℚ K q, (mem_maximalRealSubfield_iff _).mpr fun φ => by
        have : φ (algebraMap ℚ K q) = (q : ℂ) := by
          have h := RingHom.ext_rat (φ.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ)
          exact congrArg (fun g => g q) h
        rw [this]
        simp⟩
      map_add' := fun x y => Subtype.ext (map_add _ x y)
      map_smul' := fun r x => Subtype.ext (by simp [Algebra.smul_def]) }
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact (algebraMap ℚ K).injective (congrArg Subtype.val hxy)
    · rintro ⟨x, hx⟩
      rcases maximalRealSubfield_eq_rat x hx with ⟨q, rfl⟩
      exact ⟨q, rfl⟩
  let e : ℚ ≃ₗ[ℚ] maximalRealSubfield K := LinearEquiv.ofBijective f hbij
  have hfin1 : Module.finrank ℚ (maximalRealSubfield K) = 1 := by
    rw [← e.finrank_eq, Module.finrank_self]
  have hmul := Module.finrank_mul_finrank ℚ (maximalRealSubfield K) K
  rw [hfin1, hquad, finrank_K] at hmul
  omega

-- Units ε₀ = 1 - αK and ε₁ = 1 - ωK * αK in (𝓞 K)ˣ
private lemma αK_integral : IsIntegral ℤ αK := by
  refine ⟨X ^ 3 - C 2, ?_, ?_⟩
  · rw [sub_eq_add_neg, ← map_neg]
    exact monic_X_pow_add_C (-2 : ℤ) (by norm_num)
  · simp [αK_cube]

private lemma ωK_integral : IsIntegral ℤ ωK := by
  refine ⟨X ^ 2 + X + 1, ?_, ?_⟩
  · have h1 : (X ^ 2 : Polynomial ℤ).Monic := monic_X_pow 2
    have hdeg : (X + 1 : Polynomial ℤ).degree < (X ^ 2 : Polynomial ℤ).degree := by
      compute_degree!
    simpa [add_assoc] using h1.add_of_left hdeg
  · simp [ωK_sq]

private noncomputable def αO : 𝓞 K := ⟨αK, αK_integral⟩
private noncomputable def ωO : 𝓞 K := ⟨ωK, ωK_integral⟩

private noncomputable def ε0 : (𝓞 K)ˣ :=
  { val := 1 - αO
    inv := -(1 + αO + αO ^ 2)
    val_inv := by
      apply Subtype.ext
      change (1 - αK) * -(1 + αK + αK ^ 2) = 1
      linear_combination αK_cube
    inv_val := by
      apply Subtype.ext
      change -(1 + αK + αK ^ 2) * (1 - αK) = 1
      linear_combination αK_cube }

private noncomputable def ε1 : (𝓞 K)ˣ :=
  { val := 1 - ωO * αO
    inv := -(1 + ωO * αO + (ωO * αO) ^ 2)
    val_inv := by
      apply Subtype.ext
      change (1 - ωK * αK) * -(1 + ωK * αK + (ωK * αK) ^ 2) = 1
      linear_combination αK ^ 3 * ωK_cube + αK_cube
    inv_val := by
      apply Subtype.ext
      change -(1 + ωK * αK + (ωK * αK) ^ 2) * (1 - ωK * αK) = 1
      linear_combination αK ^ 3 * ωK_cube + αK_cube }

private lemma norm_one_sub_c2 : ‖(1 : ℂ) - (c2 : ℂ)‖ = c2 - 1 := by
  have h : (1 : ℂ) - (c2 : ℂ) = ((1 - c2 : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [c2_gt_one])]
  ring

private lemma prod_τ_ε0 : τ 0 ((ε0 : 𝓞 K) : K) * τ 1 ((ε0 : 𝓞 K) : K) * τ 2 ((ε0 : 𝓞 K) : K) = -1 := by
  change τ 0 (1 - αK) * τ 1 (1 - αK) * τ 2 (1 - αK) = -1
  simp only [map_sub, map_one, τ_αK, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul]
  have hc : (c2 : ℂ) ^ 3 = 2 := by exact_mod_cast c2_cube
  linear_combination -(c2 : ℂ) * ζ_sq + (c2 : ℂ) ^ 2 * (ζ * ζ_sq) - (c2 : ℂ) ^ 3 * ζ_cube - hc

private lemma prod_τ_ε1 : τ 0 ((ε1 : 𝓞 K) : K) * τ 1 ((ε1 : 𝓞 K) : K) * τ 2 ((ε1 : 𝓞 K) : K) = -1 := by
  change τ 0 (1 - ωK * αK) * τ 1 (1 - ωK * αK) * τ 2 (1 - ωK * αK) = -1
  simp only [map_sub, map_one, map_mul, τ_ωK, τ_αK, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, one_mul]
  have hc : (c2 : ℂ) ^ 3 = 2 := by exact_mod_cast c2_cube
  have h1 : ζ * (ζ ^ 2 * (c2 : ℂ)) = (c2 : ℂ) := by linear_combination (c2 : ℂ) * ζ_cube
  have h2 : ζ * (ζ * (c2 : ℂ)) = ζ ^ 2 * (c2 : ℂ) := by ring
  rw [h1, h2]
  linear_combination -(c2 : ℂ) * ζ_sq + (c2 : ℂ) ^ 2 * (ζ * ζ_sq) - (c2 : ℂ) ^ 3 * ζ_cube - hc

private lemma norm_one_sub_ζ_c2_sq : ‖(1 : ℂ) - ζ * (c2 : ℂ)‖ ^ 2 = (c2 - 1)⁻¹ := by
  have hconj : starRingEnd ℂ ((1 : ℂ) - ζ * (c2 : ℂ)) = 1 - ζ ^ 2 * (c2 : ℂ) := by
    simp [star_ζ]
  have hnorm_eq : ‖(1 : ℂ) - ζ ^ 2 * (c2 : ℂ)‖ = ‖(1 : ℂ) - ζ * (c2 : ℂ)‖ := by
    rw [← hconj, Complex.norm_conj]
  have hprod := congrArg norm prod_τ_ε0
  change ‖τ 0 (1 - αK) * τ 1 (1 - αK) * τ 2 (1 - αK)‖ = ‖(-1 : ℂ)‖ at hprod
  simp only [map_sub, map_one, τ_αK, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    one_mul, norm_mul, norm_neg, norm_one] at hprod
  rw [norm_one_sub_c2, hnorm_eq] at hprod
  have hpos : 0 < c2 - 1 := by linarith [c2_gt_one]
  have hmul : (c2 - 1) * ‖(1 : ℂ) - ζ * (c2 : ℂ)‖ ^ 2 = 1 := by linarith
  exact eq_inv_of_mul_eq_one_right (by linarith)

private lemma units_indep (a₀ a₁ : ℤ) (h : ε0 ^ a₀ * ε1 ^ a₁ = 1) : a₀ = 0 ∧ a₁ = 0 := by
  have hval : ((ε0 : 𝓞 K) : K) ^ a₀ * ((ε1 : 𝓞 K) : K) ^ a₁ = 1 := by
    have h1 := congrArg (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)) h
    simp only [map_mul, map_zpow, map_one] at h1
    have h2 := congrArg (fun u : Kˣ => (u : K)) h1
    simpa [Units.val_mul, Units.val_zpow_eq_zpow_val] using h2
  have hc_pos : 0 < c2 - 1 := by linarith [c2_gt_one]
  have hc_lt : c2 - 1 < 1 := by linarith [c2_lt_two]
  have hzpow_one : ∀ n : ℤ, (c2 - 1) ^ n = 1 → n = 0 := by
    intro n hn
    by_contra hn0
    rcases lt_or_gt_of_ne hn0 with hlt | hgt
    · set m : ℕ := (-n).toNat
      have hm_pos : 0 < m := by omega
      have hmn : -(m : ℤ) = n := by omega
      have h1 : (c2 - 1) ^ m < 1 := pow_lt_one₀ (le_of_lt hc_pos) hc_lt (by omega)
      have h2 : (c2 - 1) ^ n = ((c2 - 1) ^ m)⁻¹ := by
        rw [← hmn, zpow_neg, zpow_natCast]
      have h3 : 1 < ((c2 - 1) ^ m)⁻¹ := (one_lt_inv₀ (pow_pos hc_pos m)).mpr h1
      linarith
    · set m : ℕ := n.toNat
      have hm_pos : 0 < m := by omega
      have hmn : (m : ℤ) = n := by omega
      have h1 : (c2 - 1) ^ m < 1 := pow_lt_one₀ (le_of_lt hc_pos) hc_lt (by omega)
      rw [← hmn, zpow_natCast] at hn
      linarith
  have hτ0 : ‖τ 0 (((ε0 : 𝓞 K) : K))‖ ^ a₀ * ‖τ 0 (((ε1 : 𝓞 K) : K))‖ ^ a₁ = 1 := by
    have h1 := congrArg (fun z : K => ‖τ 0 z‖) hval
    simpa [map_mul, map_zpow₀, norm_mul, norm_zpow] using h1
  have hτ2 : ‖τ 2 (((ε0 : 𝓞 K) : K))‖ ^ a₀ * ‖τ 2 (((ε1 : 𝓞 K) : K))‖ ^ a₁ = 1 := by
    have h1 := congrArg (fun z : K => ‖τ 2 z‖) hval
    simpa [map_mul, map_zpow₀, norm_mul, norm_zpow] using h1
  have hn00 : ‖τ 0 ((ε0 : 𝓞 K) : K)‖ = c2 - 1 := by
    change ‖τ 0 (1 - αK)‖ = c2 - 1
    simp [τ_αK, norm_one_sub_c2]
  have hn01 : ‖τ 0 ((ε1 : 𝓞 K) : K)‖ ^ 2 = (c2 - 1)⁻¹ := by
    change ‖τ 0 (1 - ωK * αK)‖ ^ 2 = (c2 - 1)⁻¹
    simp [τ_ωK, τ_αK, norm_one_sub_ζ_c2_sq]
  have hn20 : ‖τ 2 ((ε0 : 𝓞 K) : K)‖ ^ 2 = (c2 - 1)⁻¹ := by
    change ‖τ 2 (1 - αK)‖ ^ 2 = (c2 - 1)⁻¹
    simp only [map_sub, map_one, τ_αK, Fin.val_two]
    have hconj : starRingEnd ℂ ((1 : ℂ) - ζ * (c2 : ℂ)) = 1 - ζ ^ 2 * (c2 : ℂ) := by
      simp [star_ζ]
    rw [← hconj, Complex.norm_conj, norm_one_sub_ζ_c2_sq]
  have hn21 : ‖τ 2 ((ε1 : 𝓞 K) : K)‖ = c2 - 1 := by
    change ‖τ 2 (1 - ωK * αK)‖ = c2 - 1
    simp only [map_sub, map_one, map_mul, τ_ωK, τ_αK, Fin.val_two]
    have h3 : ζ * (ζ ^ 2 * (c2 : ℂ)) = (c2 : ℂ) := by linear_combination (c2 : ℂ) * ζ_cube
    rw [h3, norm_one_sub_c2]
  have hswap : ∀ (x : ℝ) (k : ℤ), (x ^ k) ^ (2 : ℕ) = (x ^ (2 : ℕ)) ^ k := fun x k => by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have heq1 : (c2 - 1) ^ (2 * a₀ - a₁) = 1 := by
    have hsq := congrArg (fun t : ℝ => t ^ (2 : ℕ)) hτ0
    simp only [mul_pow, one_pow] at hsq
    rw [hswap, hswap, hn00, hn01, ← zpow_natCast, ← zpow_mul, inv_zpow',
      ← zpow_add₀ (ne_of_gt hc_pos)] at hsq
    have hidx : ((2 : ℕ) : ℤ) * a₀ + -a₁ = 2 * a₀ - a₁ := by omega
    rwa [hidx] at hsq
  have heq2 : (c2 - 1) ^ (2 * a₁ - a₀) = 1 := by
    have hsq := congrArg (fun t : ℝ => t ^ (2 : ℕ)) hτ2
    simp only [mul_pow, one_pow] at hsq
    rw [hswap, hswap, hn20, hn21, inv_zpow', ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ (ne_of_gt hc_pos)] at hsq
    have hidx : -a₀ + ((2 : ℕ) : ℤ) * a₁ = 2 * a₁ - a₀ := by omega
    rwa [hidx] at hsq
  have h1 := hzpow_one (2 * a₀ - a₁) heq1
  have h2 := hzpow_one (2 * a₁ - a₀) heq2
  omega

private lemma exp_arg_unit (z : ℂ) (hz : z ≠ 0) :
    Complex.exp ((Complex.arg (z / (‖z‖ : ℂ)) : ℂ) * Complex.I) = z / (‖z‖ : ℂ) := by
  have hnorm : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (norm_pos_iff.mpr hz),
      div_self (ne_of_gt (norm_pos_iff.mpr hz))]
  have h := Complex.norm_mul_exp_arg_mul_I (z / (‖z‖ : ℂ))
  rw [hnorm, Complex.ofReal_one, one_mul] at h
  exact h

private lemma exp_neg_arg_unit (z : ℂ) (hz : z ≠ 0) :
    Complex.exp (-(Complex.arg (z / (‖z‖ : ℂ)) : ℂ) * Complex.I) =
      starRingEnd ℂ z / (‖z‖ : ℂ) := by
  have h1 := exp_arg_unit z hz
  have hneg : -(Complex.arg (z / (‖z‖ : ℂ)) : ℂ) * Complex.I =
      -((Complex.arg (z / (‖z‖ : ℂ)) : ℂ) * Complex.I) := by ring
  rw [hneg, Complex.exp_neg, h1]
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hz))
  have hmul : z * starRingEnd ℂ z = (‖z‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  field_simp [hz, hnorm_ne]
  linear_combination -hmul

private lemma main_proof : type_of% @main := by
  refine ⟨K, inferInstance, inferInstance, not_isCMField_K, ?_, ?_, ?_⟩
  · rw [nrComplex_K]; omega
  · rw [rank_K]; omega
  · let ε : Fin (Units.rank K) → (𝓞 K)ˣ :=
      fun j => if j.val = 0 then ε0 else ε1
    refine ⟨ε, ?_, ?_⟩
    · intro a ha
      have hr : Units.rank K = 2 := rank_K
      let j0 : Fin (Units.rank K) := ⟨0, by omega⟩
      let j1 : Fin (Units.rank K) := ⟨1, by omega⟩
      have huniv : (Finset.univ : Finset (Fin (Units.rank K))) = {j0, j1} := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hj : j.val < 2 := hr ▸ j.isLt
        have : j.val = 0 ∨ j.val = 1 := by omega
        rcases this with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h
      have hne01 : j0 ≠ j1 := by
        intro h
        have := congrArg Fin.val h
        simp [j0, j1] at this
      rw [huniv, Finset.prod_pair hne01] at ha
      have hε0 : ε j0 = ε0 := by simp [ε, j0]
      have hε1 : ε j1 = ε1 := by simp [ε, j1]
      rw [hε0, hε1] at ha
      rcases units_indep (a j0) (a j1) ha with ⟨h0, h1⟩
      funext j
      have hj : j.val < 2 := hr ▸ j.isLt
      have : j = j0 ∨ j = j1 := by
        have : j.val = 0 ∨ j.val = 1 := by omega
        rcases this with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h
      rcases this with rfl | rfl
      · exact h0
      · exact h1
    · intro σ hσ
      let sgn : {w : InfinitePlace K // w.IsComplex} → ℤ :=
        fun w => if σ w sK = Complex.I * (r3 : ℂ) then 1 else -1
      let nn : {w : InfinitePlace K // w.IsComplex} → ℤ :=
        fun w => 2 * sgn w
      let τw : {w : InfinitePlace K // w.IsComplex} → (K →+* ℂ) :=
        fun w => if σ w sK = Complex.I * (r3 : ℂ)
          then σ w else ComplexEmbedding.conjugate (σ w)
      have hτw_sK : ∀ w, τw w sK = Complex.I * (r3 : ℂ) := by
        intro w
        dsimp only [τw]
        split_ifs with h
        · exact h
        · rcases embedding_sK_cases (σ w) with hpos | hneg
          · exact (h hpos).elim
          · change starRingEnd ℂ (σ w sK) = _
            rw [hneg]
            simp
      have hex_idx : ∀ w, ∃ k : Fin 3, τw w = τ k :=
        fun w => embedding_eq_τ (τw w) (hτw_sK w)
      choose idx hidx using hex_idx
      have hidx_inj : Function.Injective idx := by
        intro w₁ w₂ h12
        have hτeq : τw w₁ = τw w₂ := by rw [hidx w₁, hidx w₂, h12]
        have hmk : ∀ w, InfinitePlace.mk (τw w) = w.1 := by
          intro w
          rw [← hσ w]
          dsimp only [τw]
          split_ifs
          · rfl
          · symm
            rw [InfinitePlace.mk_eq_iff]
            right
            rfl
        exact Subtype.ext (by rw [← hmk w₁, ← hmk w₂, hτeq])
      have hcard_c : Fintype.card {w : InfinitePlace K // w.IsComplex} =
          Fintype.card (Fin 3) := by
        rw [Fintype.card_fin]
        exact nrComplex_K
      have hidx_bij : Function.Bijective idx :=
        (Fintype.bijective_iff_injective_and_card idx).mpr ⟨hidx_inj, hcard_c⟩
      let eIdx : {w : InfinitePlace K // w.IsComplex} ≃ Fin 3 :=
        Equiv.ofBijective idx hidx_bij
      have hnn_ne : nn ≠ 0 := by
        intro h0
        have hne : Nonempty {w : InfinitePlace K // w.IsComplex} :=
          Fintype.card_pos_iff.mp (by rw [hcard_c, Fintype.card_fin]; omega)
        rcases hne with ⟨w0⟩
        have hw := congrFun h0 w0
        dsimp only [nn, sgn, Pi.zero_apply] at hw
        split_ifs at hw <;> omega
      have hrel : ∀ j : Fin (Units.rank K),
          ∃ mj : ℤ, 2 * Real.pi * mj -
            ∑ w : {w : InfinitePlace K // w.IsComplex},
              (nn w : ℝ) * Complex.arg
                (σ w ((ε j : 𝓞 K) : K) / ((‖σ w ((ε j : 𝓞 K) : K)‖ : ℝ) : ℂ)) = 0 := by
        intro j
        set u : K := ((ε j : 𝓞 K) : K)
        have hu_ne : u ≠ 0 := by
          intro h0
          have h1 : (ε j : 𝓞 K) = 0 := Subtype.ext h0
          exact (ε j).ne_zero h1
        have hprod_τ : ∏ w : {w : InfinitePlace K // w.IsComplex}, τw w u = -1 := by
          have h1 : ∏ w, τw w u = ∏ k : Fin 3, τ k u := by
            calc ∏ w, τw w u
                = ∏ w, τ (eIdx w) u :=
                  Finset.prod_congr rfl fun w _ => by rw [hidx w]; rfl
              _ = ∏ k : Fin 3, τ k u :=
                  Equiv.prod_comp eIdx (fun k => τ k u)
          rw [h1, Fin.prod_univ_three]
          dsimp only [u, ε]
          split_ifs
          · exact prod_τ_ε0
          · exact prod_τ_ε1
        have hprod_norm : ∏ w : {w : InfinitePlace K // w.IsComplex},
            ((‖σ w u‖ : ℝ) : ℂ) = 1 := by
          have hreal : ∏ w : {w : InfinitePlace K // w.IsComplex}, ‖τw w u‖ = 1 := by
            have := congrArg norm hprod_τ
            simpa [norm_prod] using this
          have hsame : ∀ w, ‖σ w u‖ = ‖τw w u‖ := by
            intro w
            dsimp only [τw]
            split_ifs
            · rfl
            · change ‖σ w u‖ = ‖starRingEnd ℂ (σ w u)‖
              rw [Complex.norm_conj]
          have hreal' : ∏ w : {w : InfinitePlace K // w.IsComplex}, ‖σ w u‖ = 1 := by
            simpa [hsame] using hreal
          exact_mod_cast hreal'
        have hexp_term : ∀ w : {w : InfinitePlace K // w.IsComplex},
            Complex.exp (((nn w : ℝ) * Complex.arg (σ w u / ((‖σ w u‖ : ℝ) : ℂ)) : ℝ) * Complex.I) =
            (τw w u / ((‖σ w u‖ : ℝ) : ℂ)) ^ 2 := by
          intro w
          have hσu : σ w u ≠ 0 := (map_ne_zero_iff (σ w) (σ w).injective).mpr hu_ne
          dsimp only [nn, sgn, τw]
          split_ifs with h
          · have heq : (((2 * (1 : ℤ) : ℤ) : ℝ) * Complex.arg (σ w u / ((‖σ w u‖ : ℝ) : ℂ)) : ℂ) * Complex.I =
                ((Complex.arg (σ w u / ((‖σ w u‖ : ℝ) : ℂ)) : ℂ) * Complex.I) +
                ((Complex.arg (σ w u / ((‖σ w u‖ : ℝ) : ℂ)) : ℂ) * Complex.I) := by
              push_cast; ring
            push_cast at heq ⊢
            rw [heq, Complex.exp_add, ← sq, exp_arg_unit (σ w u) hσu]
          · have heq : (((2 * (-1 : ℤ) : ℤ) : ℝ) * Complex.arg (σ w u / ((‖σ w u‖ : ℝ) : ℂ)) : ℂ) * Complex.I =
                (-(Complex.arg (σ w u / ((‖σ w u‖ : ℝ) : ℂ)) : ℂ) * Complex.I) +
                (-(Complex.arg (σ w u / ((‖σ w u‖ : ℝ) : ℂ)) : ℂ) * Complex.I) := by
              push_cast; ring
            push_cast at heq ⊢
            rw [heq, Complex.exp_add, ← sq, exp_neg_arg_unit (σ w u) hσu]
            rfl
        have hexp_prod :
            Complex.exp (((∑ w : {w : InfinitePlace K // w.IsComplex},
              (nn w : ℝ) * Complex.arg (σ w u / ((‖σ w u‖ : ℝ) : ℂ))) : ℝ) * Complex.I) = 1 := by
          push_cast
          rw [Finset.sum_mul, Complex.exp_sum]
          calc ∏ w, Complex.exp (((nn w : ℂ) * Complex.arg (σ w u / ((‖σ w u‖ : ℝ) : ℂ))) * Complex.I)
              = ∏ w, (τw w u / ((‖σ w u‖ : ℝ) : ℂ)) ^ 2 :=
                Finset.prod_congr rfl fun w _ => by
                  simpa using hexp_term w
            _ = (∏ w, (τw w u / ((‖σ w u‖ : ℝ) : ℂ))) ^ 2 := Finset.prod_pow Finset.univ 2 _
            _ = ((∏ w, τw w u) / ∏ w, ((‖σ w u‖ : ℝ) : ℂ)) ^ 2 := by rw [Finset.prod_div_distrib]
            _ = ((-1 : ℂ) / 1) ^ 2 := by rw [hprod_τ, hprod_norm]
            _ = 1 := by norm_num
        rcases Complex.exp_eq_one_iff.mp hexp_prod with ⟨mj, hmj⟩
        refine ⟨mj, ?_⟩
        have him := congrArg Complex.im hmj
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at him
        linarith
      choose m hm using hrel
      exact ⟨m, nn, Or.inr hnn_ne, hm⟩

end OMA.S_mo_258954

theorem OMA.solution : type_of% @OMA.S_mo_258954.main := OMA.S_mo_258954.main_proof
