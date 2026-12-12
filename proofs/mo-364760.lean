import OMAStatements.S_mo_364760

namespace OMA.P_mo_364760

open OMA.S_mo_364760

private lemma coeff_one_mul {R : Type*} [Semiring R] (p q : Polynomial R) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  have hanti : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
  rw [hanti, Finset.sum_pair]
  decide

private lemma coeff_zero_mul {R : Type*} [Semiring R] (p q : Polynomial R) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  have hanti : Finset.antidiagonal (0 : ℕ) = {(0, 0)} := by decide
  rw [hanti, Finset.sum_singleton]

private lemma poly_div_linear (t0 : ℚ) (f : Polynomial ℚ) :
    ∃ g : Polynomial ℚ, f = (Polynomial.X - Polynomial.C t0) * g + Polynomial.C (Polynomial.eval t0 f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rcases hp with ⟨gp, hgp⟩
    rcases hq with ⟨gq, hgq⟩
    refine ⟨gp + gq, ?_⟩
    rw [Polynomial.eval_add, map_add, mul_add]
    calc p + q
        = ((Polynomial.X - Polynomial.C t0) * gp + Polynomial.C (Polynomial.eval t0 p)) +
          ((Polynomial.X - Polynomial.C t0) * gq + Polynomial.C (Polynomial.eval t0 q)) := by
            rw [← hgp, ← hgq]
      _ = (Polynomial.X - Polynomial.C t0) * gp + (Polynomial.X - Polynomial.C t0) * gq +
          (Polynomial.C (Polynomial.eval t0 p) + Polynomial.C (Polynomial.eval t0 q)) := by
            abel
  | monomial n a =>
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ k ih =>
      rcases ih with ⟨gk, hgk⟩
      refine ⟨Polynomial.monomial k a + Polynomial.C t0 * gk, ?_⟩
      have hpow : Polynomial.monomial (k + 1) a = Polynomial.X * Polynomial.monomial k a := by
        ext m
        cases m with
        | zero => simp
        | succ m' => simp [Polynomial.coeff_monomial]
      have hev : Polynomial.eval t0 (Polynomial.monomial (k + 1) a) =
          t0 * Polynomial.eval t0 (Polynomial.monomial k a) := by
        simp [pow_succ, mul_comm, mul_left_comm]
      rw [hev, map_mul, mul_add]
      calc Polynomial.monomial (k + 1) a
          = Polynomial.X * Polynomial.monomial k a := hpow
        _ = (Polynomial.X - Polynomial.C t0) * Polynomial.monomial k a +
            Polynomial.C t0 * Polynomial.monomial k a := by
            rw [sub_mul, sub_add_cancel]
        _ = (Polynomial.X - Polynomial.C t0) * Polynomial.monomial k a +
            Polynomial.C t0 * ((Polynomial.X - Polynomial.C t0) * gk +
              Polynomial.C (Polynomial.eval t0 (Polynomial.monomial k a))) := by
            rw [← hgk]
        _ = (Polynomial.X - Polynomial.C t0) * Polynomial.monomial k a +
            (Polynomial.X - Polynomial.C t0) * (Polynomial.C t0 * gk) +
            Polynomial.C t0 * Polynomial.C (Polynomial.eval t0 (Polynomial.monomial k a)) := by
            rw [mul_add, ← mul_assoc, mul_comm (Polynomial.C t0) (Polynomial.X - Polynomial.C t0),
              mul_assoc, add_assoc]

private lemma exists_mul_sub_C_of_eval_eq_zero (t0 : ℚ) (f : Polynomial ℚ)
    (hf : Polynomial.eval t0 f = 0) :
    ∃ g : Polynomial ℚ, f = (Polynomial.X - Polynomial.C t0) * g := by
  rcases poly_div_linear t0 f with ⟨g, hg⟩
  rw [hf, map_zero, add_zero] at hg
  exact ⟨g, hg⟩

private lemma exists_mul_X_of_coeff_zero (f : Polynomial ℚ) (hf : f.coeff 0 = 0) :
    ∃ g : Polynomial ℚ, f = Polynomial.X * g := by
  have h0 : Polynomial.eval 0 f = f.coeff 0 := by
    clear hf
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp [Polynomial.eval_add, hp, hq]
    | monomial n a =>
      cases n with
      | zero => simp
      | succ k => simp
  have hev : Polynomial.eval 0 f = 0 := h0.trans hf
  rcases exists_mul_sub_C_of_eval_eq_zero 0 f hev with ⟨g, hg⟩
  simp at hg
  exact ⟨g, hg⟩

private lemma coeff_famT_mul (r : Qtu) (n : ℕ) :
    (famT * r).coeff n = Polynomial.X * r.coeff n := by
  simp [famT, Polynomial.coeff_C_mul]

private lemma coeff_sub_t0_mul (t0 : ℚ) (r : Qtu) (n : ℕ) :
    ((famT - Polynomial.C (Polynomial.C t0)) * r).coeff n =
      (Polynomial.X - Polynomial.C t0) * r.coeff n := by
  have h : famT - Polynomial.C (Polynomial.C t0) = Polynomial.C (Polynomial.X - Polynomial.C t0) := by
    simp [famT]
  rw [h, Polynomial.coeff_C_mul]

private lemma coeff_specFiberProj (p : Qtu) (n : ℕ) :
    (specFiberProj p).coeff n = (p.coeff n).coeff 0 := by
  simp [specFiberProj, Polynomial.coeff_map, Polynomial.constantCoeff_apply]

private lemma coeff_evalAt (t0 : ℚ) (p : Qtu) (n : ℕ) :
    (evalAt t0 p).coeff n = Polynomial.eval t0 (p.coeff n) := by
  simp [evalAt, Polynomial.coeff_map]

private lemma famT_mul_eq_zero (p : Qtu) (h : famT * p = 0) : p = 0 := by
  ext n m
  have hn : (famT * p).coeff n = 0 := by rw [h]; simp
  rw [coeff_famT_mul] at hn
  have hm := congrArg (fun f : Polynomial ℚ => f.coeff (m + 1)) hn
  simpa [Polynomial.coeff_X_mul] using hm

lemma part1_flat_family :
    InFlatFamily 0 ∧ InFlatFamily 1 ∧ InFlatFamily famT ∧
    InFlatFamily famX ∧ InFlatFamily famY ∧ InFlatFamily famZ ∧
    (∀ p q, InFlatFamily p → InFlatFamily q →
      InFlatFamily (p + q) ∧ InFlatFamily (-p) ∧ InFlatFamily (p * q)) ∧
    famX ^ 2 = famY ^ 3 ∧
    famT * famX = famY * famZ ∧
    famZ * famX = famT * famY ^ 2 ∧
    famZ ^ 2 = famT ^ 2 * famY ∧
    (∀ p, InFlatFamily p → famT * p = 0 → p = 0) ∧
    (∀ p q, InFlatFamily p → InFlatFamily q →
      InCuspidalCubic (specFiberProj p) ∧
      (specFiberProj (p * q), specFiberNilp (p * q)) =
        specialFiberMul (specFiberProj p, specFiberNilp p) (specFiberProj q, specFiberNilp q) ∧
      (specFiberProj p = 0 ∧ specFiberNilp p = 0 ↔
        ∃ r : Qtu, InFlatFamily r ∧ p = famT * r)) ∧
    (∀ (q : Polynomial ℚ) (c : ℚ), InCuspidalCubic q →
      ∃ p : Qtu, InFlatFamily p ∧ specFiberProj p = q ∧ specFiberNilp p = c) ∧
    specFiberProj famZ = 0 ∧ specFiberNilp famZ = 1 ∧
    specialFiberMul (specFiberProj famZ, specFiberNilp famZ)
      (specFiberProj famZ, specFiberNilp famZ) = (0, 0) ∧
    specialFiberMul (specFiberProj famX, specFiberNilp famX)
      (specFiberProj famZ, specFiberNilp famZ) = (0, 0) ∧
    specialFiberMul (specFiberProj famY, specFiberNilp famY)
      (specFiberProj famZ, specFiberNilp famZ) = (0, 0) ∧
    (∀ t0 : ℚ, t0 ≠ 0 →
      (∀ q : Polynomial ℚ, ∃ p : Qtu, InFlatFamily p ∧ evalAt t0 p = q) ∧
      (∀ p : Qtu, InFlatFamily p →
        (evalAt t0 p = 0 ↔ ∃ r : Qtu, InFlatFamily r ∧ p = (famT - Polynomial.C (Polynomial.C t0)) * r))) := by
  have hZ_proj : specFiberProj famZ = 0 := by
    ext n
    rw [coeff_specFiberProj]
    cases n with
    | zero => simp [famZ]
    | succ k =>
      cases k with
      | zero => simp [famZ]
      | succ k' => simp [famZ]
  have hZ_nilp : specFiberNilp famZ = 1 := by
    simp [specFiberNilp, famZ]
  have hX_c0 : (specFiberProj famX).coeff 0 = 0 := by
    rw [coeff_specFiberProj]
    simp [famX, Polynomial.coeff_X_pow]
  have hY_c0 : (specFiberProj famY).coeff 0 = 0 := by
    rw [coeff_specFiberProj]
    simp [famY, Polynomial.coeff_X_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hZ_proj, hZ_nilp, ?_, ?_, ?_, ?_⟩
  · simp [InFlatFamily]
  · simp [InFlatFamily, Polynomial.coeff_one]
  · simp [InFlatFamily, famT]
  · simp [InFlatFamily, famX, Polynomial.coeff_X_pow]
  · simp [InFlatFamily, famY, Polynomial.coeff_X_pow]
  · simp [InFlatFamily, famZ]
  · intro p q hp hq
    refine ⟨?_, ?_, ?_⟩
    · unfold InFlatFamily at hp hq ⊢
      rw [Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, add_zero]
    · simpa [InFlatFamily] using hp
    · unfold InFlatFamily at hp hq ⊢
      rw [coeff_one_mul, Polynomial.coeff_add, coeff_zero_mul, coeff_zero_mul, hp, hq]
      simp
  · unfold famX famY
    rw [← pow_mul, ← pow_mul]
  · unfold famT famX famY famZ
    rw [mul_left_comm (Polynomial.X ^ 2 : Qtu), ← pow_succ]
  · unfold famT famX famY famZ
    rw [mul_assoc, ← pow_succ', ← pow_mul]
  · unfold famT famY famZ
    rw [mul_pow]
  · intro p _ h
    exact famT_mul_eq_zero p h
  · intro p q hp hq
    refine ⟨?_, ?_, ?_⟩
    · unfold InCuspidalCubic
      rw [coeff_specFiberProj]
      exact hp
    · apply Prod.ext
      · simp [specFiberProj, specialFiberMul]
      · unfold specFiberNilp specialFiberMul
        rw [coeff_specFiberProj, coeff_specFiberProj]
        rw [coeff_one_mul, Polynomial.coeff_add, coeff_one_mul, coeff_one_mul]
        unfold InFlatFamily at hp hq
        rw [hp, hq]
        simp
    · constructor
      · rintro ⟨hproj, hnilp⟩
        have hdiv : ∀ n : ℕ, ∃ g : Polynomial ℚ, p.coeff n = Polynomial.X * g := by
          intro n
          apply exists_mul_X_of_coeff_zero
          have hn := congrArg (fun f : Polynomial ℚ => f.coeff n) hproj
          simpa [coeff_specFiberProj] using hn
        choose g hg using hdiv
        let r : Qtu := ∑ n ∈ p.support, Polynomial.monomial n (g n)
        have hr_coeff : ∀ n : ℕ, r.coeff n = if n ∈ p.support then g n else 0 := by
          intro n
          simp [r, Polynomial.coeff_monomial]
        have hpr : p = famT * r := by
          ext n
          rw [coeff_famT_mul, hr_coeff]
          by_cases hn : n ∈ p.support
          · rw [if_pos hn, hg n]
          · rw [if_neg hn, mul_zero]
            have h0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
            simp [h0]
        have hr_in : InFlatFamily r := by
          unfold InFlatFamily
          have h1 : (p.coeff 1).coeff 1 = (r.coeff 1).coeff 0 := by
            have hc := congrArg (fun f : Qtu => (f.coeff 1).coeff 1) hpr
            simpa [coeff_famT_mul, Polynomial.coeff_X_mul] using hc
          rw [← h1]
          exact hnilp
        exact ⟨r, hr_in, hpr⟩
      · rintro ⟨r, hr, rfl⟩
        constructor
        · ext n
          rw [coeff_specFiberProj, coeff_famT_mul]
          simp
        · unfold specFiberNilp
          rw [coeff_famT_mul, Polynomial.coeff_X_mul]
          exact hr
  · intro q c hq
    refine ⟨q.map Polynomial.C + Polynomial.C (Polynomial.C c * Polynomial.X) * Polynomial.X, ?_, ?_, ?_⟩
    · simp [InFlatFamily, Polynomial.coeff_map]
      exact hq
    · ext n
      rw [coeff_specFiberProj]
      cases n with
      | zero => simp [Polynomial.coeff_map]
      | succ k =>
        cases k with
        | zero => simp [Polynomial.coeff_map]
        | succ k' => simp [Polynomial.coeff_map]
    · simp [specFiberNilp, Polynomial.coeff_map]
  · simp [specialFiberMul, hZ_proj, hZ_nilp]
  · simp [specialFiberMul, hZ_proj, hZ_nilp, hX_c0]
  · simp [specialFiberMul, hZ_proj, hZ_nilp, hY_c0]
  · intro t0 ht0
    constructor
    · intro q
      let p : Qtu := q.map Polynomial.C - Polynomial.C (Polynomial.C (q.coeff 1)) * Polynomial.X +
        Polynomial.C (Polynomial.C (q.coeff 1 * t0⁻¹) * Polynomial.X) * Polynomial.X
      refine ⟨p, ?_, ?_⟩
      · simp [InFlatFamily, p, Polynomial.coeff_map]
      · ext n
        rw [coeff_evalAt]
        cases n with
        | zero => simp [p, Polynomial.coeff_map]
        | succ k =>
          cases k with
          | zero =>
            simp [p, Polynomial.coeff_map, mul_assoc, inv_mul_cancel₀ ht0]
          | succ k' =>
            simp [p, Polynomial.coeff_map]
    · intro p hp
      constructor
      · intro hev
        have hdiv : ∀ n : ℕ, ∃ g : Polynomial ℚ,
            p.coeff n = (Polynomial.X - Polynomial.C t0) * g := by
          intro n
          apply exists_mul_sub_C_of_eval_eq_zero t0
          have hn := congrArg (fun f : Polynomial ℚ => f.coeff n) hev
          simpa [coeff_evalAt] using hn
        choose g hg using hdiv
        let r : Qtu := ∑ n ∈ p.support, Polynomial.monomial n (g n)
        have hr_coeff : ∀ n : ℕ, r.coeff n = if n ∈ p.support then g n else 0 := by
          intro n
          simp [r, Polynomial.coeff_monomial]
        have hpr : p = (famT - Polynomial.C (Polynomial.C t0)) * r := by
          ext n
          rw [coeff_sub_t0_mul, hr_coeff]
          by_cases hn : n ∈ p.support
          · rw [if_pos hn, hg n]
          · rw [if_neg hn, mul_zero]
            have h0 : p.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
            simp [h0]
        have hr_in : InFlatFamily r := by
          unfold InFlatFamily
          have hc := congrArg (fun f : Qtu => (f.coeff 1).coeff 0) hpr
          rw [coeff_sub_t0_mul, coeff_zero_mul] at hc
          simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
            zero_sub, neg_mul] at hc
          have h0 : -(t0 * (r.coeff 1).coeff 0) = 0 := hc.symm.trans hp
          have hmul : t0 * (r.coeff 1).coeff 0 = 0 := neg_eq_zero.mp h0
          exact (mul_eq_zero.mp hmul).resolve_left ht0
        exact ⟨r, hr_in, hpr⟩
      · rintro ⟨r, _, rfl⟩
        ext n
        rw [coeff_evalAt, coeff_sub_t0_mul]
        simp

private lemma les_dims {HK HX HC : CohomologyPair}
    (les : CohomologyLES HK HX HC) (hK : IsLengthOneSkyscraper HK) :
    h0 HX = h0 HC + 1 ∧ h1 HX = h1 HC := by
  have hK1 : Module.finrank ℚ HK.H1 = 0 := hK.2
  have : Subsingleton HK.H1 := (Module.finrank_zero_iff (R := ℚ) (M := HK.H1)).mp hK1
  have hdelta_zero : les.delta = 0 := by
    ext x
    exact Subsingleton.elim _ _
  have hi1_zero : les.i1 = 0 := by
    ext x
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    simp
  have hp0_surj : Function.Surjective les.p0 := by
    rw [← LinearMap.range_eq_top, les.exact_at_HC0, hdelta_zero]
    exact LinearMap.ker_zero
  have hi0_rank : Module.finrank ℚ (LinearMap.range les.i0) = h0 HK := by
    have hrn := les.i0.finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr les.i0_injective, finrank_bot, add_zero] at hrn
    exact hrn
  have hp0_rank : Module.finrank ℚ (LinearMap.range les.p0) = h0 HC := by
    rw [LinearMap.range_eq_top.mpr hp0_surj, finrank_top]
    rfl
  have hh0 : h0 HX = h0 HC + 1 := by
    have hrn := les.p0.finrank_range_add_finrank_ker
    rw [← les.exact_at_HX0, hi0_rank, hp0_rank, hK.1] at hrn
    change Module.finrank ℚ HX.H0 = h0 HC + 1
    omega
  have hp1_inj : Function.Injective les.p1 := by
    rw [← LinearMap.ker_eq_bot, ← les.exact_at_HX1, hi1_zero]
    exact LinearMap.range_zero
  have hh1 : h1 HX = h1 HC :=
    (LinearEquiv.ofBijective les.p1 ⟨hp1_inj, les.p1_surjective⟩).finrank_eq
  exact ⟨hh0, hh1⟩

lemma part2_cohomology_jump
    (HK HX0 HC HXt : ℤ → CohomologyPair)
    (hLES : ∀ m : ℤ, Nonempty (CohomologyLES (HK m) (HX0 m) (HC m)))
    (hK : ∀ m : ℤ, IsLengthOneSkyscraper (HK m))
    (hC : IsPlaneCubicCohomology HC)
    (hXt : IsTwistedCubicCohomology HXt) :
    (∀ m : ℤ, h0 (HX0 m) = h0 (HC m) + 1 ∧ h1 (HX0 m) = h1 (HC m)) ∧
    h0 (HXt 0) = 1 ∧ h1 (HXt 0) = 0 ∧
    h0 (HX0 0) = 2 ∧ h1 (HX0 0) = 1 ∧
    h0 (HXt 0) < h0 (HX0 0) ∧ h1 (HXt 0) < h1 (HX0 0) ∧
    (∀ m : ℤ, chi (HX0 m) = 3 * m + 1 ∧ chi (HXt m) = 3 * m + 1) ∧
    (∀ m : ℤ, 1 ≤ m → h0 (HX0 m) = h0 (HXt m) ∧ h1 (HX0 m) = h1 (HXt m)) ∧
    (∀ m : ℤ, m ≤ 0 → h0 (HX0 m) = h0 (HXt m) + 1 ∧ h1 (HX0 m) = h1 (HXt m) + 1) := by
  have hshift : ∀ m : ℤ, h0 (HX0 m) = h0 (HC m) + 1 ∧ h1 (HX0 m) = h1 (HC m) := by
    intro m
    rcases hLES m with ⟨les⟩
    exact les_dims les (hK m)
  rcases hC with ⟨⟨hC0_0, hC0_1⟩, hCpos, hCneg⟩
  rcases hXt with ⟨hXt_nonneg, hXt_neg⟩
  have hXt0 : h0 (HXt 0) = 1 ∧ h1 (HXt 0) = 0 := by
    simpa using hXt_nonneg 0 (le_refl 0)
  have hX00_0 : h0 (HX0 0) = 2 := by rw [(hshift 0).1, hC0_0]
  have hX00_1 : h1 (HX0 0) = 1 := by rw [(hshift 0).2, hC0_1]
  refine ⟨hshift, hXt0.1, hXt0.2, hX00_0, hX00_1, by omega, by omega, ?_, ?_, ?_⟩
  · intro m
    by_cases hm0 : m = 0
    · subst hm0
      simp [chi, hX00_0, hX00_1, hXt0.1, hXt0.2]
    · by_cases hmpos : 1 ≤ m
      · rcases hCpos m hmpos with ⟨hc0, hc1⟩
        rcases hXt_nonneg m (by omega) with ⟨ht0, ht1⟩
        have hx0 := (hshift m).1
        have hx1 := (hshift m).2
        unfold chi
        rw [hx0, hx1, hc0, hc1, ht0, ht1]
        omega
      · have hmneg : m ≤ -1 := by omega
        rcases hCneg m hmneg with ⟨hc0, hc1⟩
        rcases hXt_neg m hmneg with ⟨ht0, ht1⟩
        have hx0 := (hshift m).1
        have hx1 := (hshift m).2
        unfold chi
        rw [hx0, hx1, hc0, hc1, ht0, ht1]
        omega
  · intro m hm
    rcases hCpos m hm with ⟨hc0, hc1⟩
    rcases hXt_nonneg m (by omega) with ⟨ht0, ht1⟩
    rw [(hshift m).1, (hshift m).2, hc0, hc1, ht0, ht1]
    omega
  · intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      omega
    · have hmneg : m ≤ -1 := by omega
      rcases hCneg m hmneg with ⟨hc0, hc1⟩
      rcases hXt_neg m hmneg with ⟨ht0, ht1⟩
      rw [(hshift m).1, (hshift m).2, hc0, hc1, ht0, ht1]
      omega

private def finPair (a b : ℕ) : CohomologyPair where
  H0 := Fin a → ℚ
  H1 := Fin b → ℚ
  addCommGroup0 := inferInstance
  moduleRat0 := inferInstance
  finiteDim0 := inferInstance
  addCommGroup1 := inferInstance
  moduleRat1 := inferInstance
  finiteDim1 := inferInstance

private def prodPair (HK HC : CohomologyPair) : CohomologyPair where
  H0 := HK.H0 × HC.H0
  H1 := HC.H1
  addCommGroup0 := inferInstance
  moduleRat0 := inferInstance
  finiteDim0 := inferInstance
  addCommGroup1 := HC.addCommGroup1
  moduleRat1 := HC.moduleRat1
  finiteDim1 := HC.finiteDim1

lemma part3_realization :
    ∃ (HK HX0 HC HXt : ℤ → CohomologyPair),
      (∀ m : ℤ, Nonempty (CohomologyLES (HK m) (HX0 m) (HC m))) ∧
      (∀ m : ℤ, IsLengthOneSkyscraper (HK m)) ∧
      IsPlaneCubicCohomology HC ∧
      IsTwistedCubicCohomology HXt := by
  let dC0 : ℤ → ℕ := fun m => if m = 0 then 1 else if 1 ≤ m then (3 * m).toNat else 0
  let dC1 : ℤ → ℕ := fun m => if m = 0 then 1 else if 1 ≤ m then 0 else (-3 * m).toNat
  let dXt0 : ℤ → ℕ := fun m => if 0 ≤ m then (3 * m + 1).toNat else 0
  let dXt1 : ℤ → ℕ := fun m => if 0 ≤ m then 0 else (-3 * m - 1).toNat
  let HK : ℤ → CohomologyPair := fun _ => finPair 1 0
  let HC : ℤ → CohomologyPair := fun m => finPair (dC0 m) (dC1 m)
  let HX0 : ℤ → CohomologyPair := fun m => prodPair (HK m) (HC m)
  let HXt : ℤ → CohomologyPair := fun m => finPair (dXt0 m) (dXt1 m)
  refine ⟨HK, HX0, HC, HXt, ?_, ?_, ?_, ?_⟩
  · intro m
    refine ⟨{
      i0 := LinearMap.inl ℚ (HK m).H0 (HC m).H0
      p0 := LinearMap.snd ℚ (HK m).H0 (HC m).H0
      delta := 0
      i1 := 0
      p1 := LinearMap.id
      i0_injective := fun x y h => (Prod.mk.inj h).1
      exact_at_HX0 := by
        ext ⟨u, v⟩
        constructor
        · rintro ⟨x, hx⟩
          exact (Prod.mk.inj hx).2.symm
        · intro hv
          have hv0 : v = 0 := hv
          exact ⟨u, Prod.ext rfl hv0.symm⟩
      exact_at_HC0 := by
        ext v
        constructor
        · intro _
          rfl
        · intro _
          exact ⟨(0, v), rfl⟩
      exact_at_HK1 := by
        ext x
        have hx : x = 0 := funext fun i => Fin.elim0 i
        rw [hx]
        simp
      exact_at_HX1 := by
        ext x
        constructor
        · rintro ⟨y, hy⟩
          exact hy.symm
        · intro hx
          exact ⟨0, hx.symm⟩
      p1_surjective := Function.surjective_id
    }⟩
  · intro m
    exact ⟨Module.finrank_fin_fun ℚ, Module.finrank_fin_fun ℚ⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact Module.finrank_fin_fun ℚ
    · exact Module.finrank_fin_fun ℚ
    · intro m hm
      have hne : m ≠ 0 := by omega
      refine ⟨?_, ?_⟩
      · change Module.finrank ℚ (Fin (dC0 m) → ℚ) = (3 * m).toNat
        rw [Module.finrank_fin_fun]
        simp [dC0, hne, hm]
      · change Module.finrank ℚ (Fin (dC1 m) → ℚ) = 0
        rw [Module.finrank_fin_fun]
        simp [dC1, hne, hm]
    · intro m hm
      have hne : m ≠ 0 := by omega
      have hnot : ¬ (1 ≤ m) := by omega
      refine ⟨?_, ?_⟩
      · change Module.finrank ℚ (Fin (dC0 m) → ℚ) = 0
        rw [Module.finrank_fin_fun]
        simp [dC0, hne, hnot]
      · change Module.finrank ℚ (Fin (dC1 m) → ℚ) = (-3 * m).toNat
        rw [Module.finrank_fin_fun]
        simp [dC1, hne, hnot]
  · refine ⟨?_, ?_⟩
    · intro m hm
      refine ⟨?_, ?_⟩
      · change Module.finrank ℚ (Fin (dXt0 m) → ℚ) = (3 * m + 1).toNat
        rw [Module.finrank_fin_fun]
        simp [dXt0, hm]
      · change Module.finrank ℚ (Fin (dXt1 m) → ℚ) = 0
        rw [Module.finrank_fin_fun]
        simp [dXt1, hm]
    · intro m hm
      have hnot : ¬ (0 ≤ m) := by omega
      refine ⟨?_, ?_⟩
      · change Module.finrank ℚ (Fin (dXt0 m) → ℚ) = 0
        rw [Module.finrank_fin_fun]
        simp [dXt0, hnot]
      · change Module.finrank ℚ (Fin (dXt1 m) → ℚ) = (-3 * m - 1).toNat
        rw [Module.finrank_fin_fun]
        simp [dXt1, hnot]

end OMA.P_mo_364760

open OMA.S_mo_364760 OMA.P_mo_364760 in
theorem OMA.solution : type_of% @OMA.S_mo_364760.main :=
  ⟨part1_flat_family, part2_cohomology_jump, part3_realization⟩
