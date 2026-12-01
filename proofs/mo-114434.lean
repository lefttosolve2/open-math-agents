import OMAStatements.S_mo_114434

/-! Analytic half:
for a primitive, even, nontrivial Dirichlet character `χ` mod `N`, `∑ χ(j) j² ≠ 0`. -/

open Complex ZMod Real

namespace MO114434

variable {N : ℕ} [NeZero N]

lemma bern2 (x : ℂ) :
    ((Polynomial.bernoulli 2).map (algebraMap ℚ ℂ)).eval x = x ^ 2 - x + 1 / 6 := by
  simp [Polynomial.bernoulli, Finset.sum_range_succ, bernoulli, bernoulli'_two, bernoulli'_one]
  ring

/-- the Bernoulli sum at `s = -1` -/
lemma LFunction_neg_one (Φ : ZMod N → ℂ) :
    LFunction Φ (-1) = N * ∑ j : ZMod N, Φ j * (-1 / 2 * (((j.val : ℂ) / N) ^ 2 - (j.val : ℂ) / N + 1 / 6)) := by
  rw [LFunction]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [toAddCircle_apply]
    have hx : (j.val / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hN]; exact_mod_cast (ZMod.val_lt j).le
    have h := HurwitzZeta.hurwitzZeta_neg_nat (k := 1) one_ne_zero hx
    rw [show (-1 : ℂ) = -((1 : ℕ) : ℂ) by simp, h, show (1 + 1 : ℕ) = 2 from rfl, bern2]
    push_cast; ring


lemma char_zero (hN : 1 < N) (χ : DirichletCharacter ℂ N) : χ 0 = 0 := by
  haveI : Fact (1 < N) := ⟨hN⟩
  exact MulChar.map_zero χ

lemma char_neg (χ : DirichletCharacter ℂ N) (he : χ.Even) (j : ZMod N) : χ (-j) = χ j := by
  rw [neg_eq_neg_one_mul, map_mul, he, one_mul]

lemma sum_char (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : ∑ j : ZMod N, χ j = 0 :=
  MulChar.sum_eq_zero_of_ne_one hχ

lemma sum_char_mul_val (hN : 1 < N) (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (he : χ.Even) :
    ∑ j : ZMod N, χ j * (j.val : ℂ) = 0 := by
  have key : ∑ j : ZMod N, χ j * (j.val : ℂ) = ∑ j : ZMod N, χ j * ((N : ℂ) - j.val) := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod N))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Equiv.neg_apply, char_neg χ he]
    by_cases hj : j = 0
    · subst hj; simp [char_zero hN χ]
    · haveI : NeZero j := ⟨hj⟩
      rw [ZMod.val_neg_of_ne_zero, Nat.cast_sub (ZMod.val_lt j).le]
  have hs := sum_char χ hχ
  have : ∑ j : ZMod N, χ j * ((N : ℂ) - j.val) = N * ∑ j : ZMod N, χ j - ∑ j : ZMod N, χ j * (j.val : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [this, hs, mul_zero, zero_sub] at key
  linear_combination key / 2

/-- `L(χ, -1) = -(1/(2N)) Σ χ(j) j²` -/
lemma LFunction_neg_one_char (hN : 1 < N) (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (he : χ.Even) :
    LFunction (χ : ZMod N → ℂ) (-1) = -(1 / (2 * N)) * ∑ j : ZMod N, χ j * ((j.val : ℂ) ^ 2) := by
  rw [LFunction_neg_one]
  have h1 := sum_char χ hχ
  have h2 := sum_char_mul_val hN χ hχ he
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have e : ∀ j : ZMod N, χ j * (-1 / 2 * (((j.val : ℂ) / N) ^ 2 - (j.val : ℂ) / N + 1 / 6))
      = -(1 / (2 * N ^ 2)) * (χ j * (j.val : ℂ) ^ 2) + (1 / (2 * N)) * (χ j * (j.val : ℂ)) - (1 / 12) * χ j := by
    intro j; field_simp; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2]
  field_simp; ring

/-- functional equation at `s = 2`, even case -/
lemma fe_even (χ : DirichletCharacter ℂ N) (he : χ.Even) :
    LFunction (χ : ZMod N → ℂ) (-1) = -(2 * N / (2 * π) ^ 2) * LFunction (𝓕 (χ : ZMod N → ℂ)) 2 := by
  have hs : ∀ n : ℕ, (2 : ℂ) ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h := ZMod.LFunction_one_sub (χ : ZMod N → ℂ) hs (Or.inr (by norm_num))
  have hneg : (fun x => (χ : ZMod N → ℂ) (-x)) = χ := by funext x; exact char_neg χ he x
  rw [hneg] at h
  rw [show (1 : ℂ) - 2 = -1 by norm_num] at h
  rw [h]
  have e1 : cexp (π * I * 2 / 2) = -1 := by rw [show (π : ℂ) * I * 2 / 2 = π * I by ring, exp_pi_mul_I]
  have e2 : cexp (-π * I * 2 / 2) = -1 := by
    rw [show -(π : ℂ) * I * 2 / 2 = -(π * I) by ring, Complex.exp_neg, exp_pi_mul_I]; norm_num
  have hG : Complex.Gamma 2 = 1 := by
    rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]; simp
  rw [e1, e2, show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one, hG,
    show (-(2 : ℂ)) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
  have hπ : (2 * π : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  field_simp
  ring

/-- the DFT of a primitive even character -/
lemma dft_char (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (he : χ.Even) :
    𝓕 (χ : ZMod N → ℂ) = fun k => gaussSum χ stdAddChar * χ⁻¹ k := by
  funext k
  have h := gaussSum_mulShift_of_isPrimitive (e := stdAddChar) hprim (-k)
  have hinv : χ⁻¹ (-k) = χ⁻¹ k := by
    rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', char_neg χ he]
  have hg : 𝓕 (χ : ZMod N → ℂ) k = gaussSum χ (stdAddChar.mulShift (-k)) := by
    rw [dft_apply]
    simp only [gaussSum, AddChar.mulShift_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, show -k * j = -(j * k) by ring]
  rw [hg, h, hinv, mul_comm]

lemma gauss_ne_zero (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (he : χ.Even) :
    gaussSum χ stdAddChar ≠ 0 := by
  intro h0
  have h1 := dft_char χ hprim he
  rw [h0] at h1
  simp only [zero_mul] at h1
  have h2 := congrFun (dft_dft (χ : ZMod N → ℂ)) (-1)
  rw [h1, show (fun _ : ZMod N => (0 : ℂ)) = 0 from rfl, map_zero] at h2
  simp at h2
  exact NeZero.ne N (by exact_mod_cast h2.symm)

lemma LFunction_const_mul' (c : ℂ) (Φ : ZMod N → ℂ) (s : ℂ) :
    LFunction (fun k => c * Φ k) s = c * LFunction Φ s := by
  simp only [LFunction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- analytic half of mo-114434 -/
theorem bridge (hN : 1 < N) (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (he : χ.Even)
    (hχ : χ ≠ 1) : ∑ j : ZMod N, χ j * ((j.val : ℂ) ^ 2) ≠ 0 := by
  intro hS
  have hL := LFunction_neg_one_char hN χ hχ he
  rw [hS, mul_zero, fe_even χ he, dft_char χ hprim he, LFunction_const_mul'] at hL
  have hnz : DirichletCharacter.LFunction χ⁻¹ 2 ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inr (by norm_num)) (by norm_num)
  have hτ := gauss_ne_zero χ hprim he
  have hc : -(2 * (N : ℂ) / (2 * π) ^ 2) ≠ 0 := by
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [hN0, hπ]
  exact mul_ne_zero hc (mul_ne_zero hτ hnz) hL

end MO114434


/-! Number-theory half, case `N ≡ 1 mod 4`. -/



namespace MO114434A
open OMA.S_mo_114434

variable {N : ℕ}

/-- For `N ≡ 1 mod 4`, the board's Kronecker symbol is the Jacobi symbol `(a | N)`. -/
lemma kronecker_eq_jacobi (hN : N % 4 = 1) {a : ℕ} (ha : a ≠ 0) :
    kronecker (N : ℤ) a = jacobiSym a N := by
  have hNodd : Odd N := Nat.odd_iff.mpr (by omega)
  set e := a.factorization 2
  set m := a / 2 ^ e
  have hm : Odd m := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.not_dvd_ordCompl Nat.prime_two ha))
  have h2 : kroneckerTwo (N : ℤ) = jacobiSym 2 N := by
    rw [jacobiSym.at_two hNodd, ZMod.χ₈_nat_eq_if_mod_eight]
    have hN2 : N % 2 = 1 := by omega
    have hZ2 : (N : ℤ) % 2 = 1 := by omega
    rcases (show N % 8 = 1 ∨ N % 8 = 5 by omega) with h | h
    · have hZ8 : (N : ℤ) % 8 = 1 := by omega
      simp [kroneckerTwo, hZ2, hZ8, hN2, h]
    · have hZ8 : (N : ℤ) % 8 = 5 := by omega
      simp [kroneckerTwo, hZ2, hZ8, hN2, h]
  have hrec : jacobiSym (N : ℤ) m = jacobiSym (m : ℤ) N :=
    jacobiSym.quadratic_reciprocity_one_mod_four hN hm
  unfold kronecker
  rw [h2, hrec, ← jacobiSym.pow_left, ← jacobiSym.mul_left]
  congr 1
  have := Nat.ordProj_mul_ordCompl_eq_self a 2
  exact_mod_cast this


/-- the Jacobi character `j ↦ (j | N)` on `ZMod N` -/
noncomputable def chiA (N : ℕ) [NeZero N] : DirichletCharacter ℂ N where
  toFun j := ((jacobiSym (j.val : ℤ) N : ℤ) : ℂ)
  map_one' := by
    show ((jacobiSym ((1 : ZMod N).val : ℤ) N : ℤ) : ℂ) = 1
    rw [show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by simp, ZMod.val_natCast, Int.natCast_mod,
      ← jacobiSym.mod_left]
    simp [jacobiSym.one_left]
  map_mul' := by
    intro a b
    show ((jacobiSym ((a * b).val : ℤ) N : ℤ) : ℂ)
      = ((jacobiSym (a.val : ℤ) N : ℤ) : ℂ) * ((jacobiSym (b.val : ℤ) N : ℤ) : ℂ)
    rw [← Int.cast_mul, ← jacobiSym.mul_left, ZMod.val_mul, Int.natCast_mod, ← jacobiSym.mod_left]
    push_cast; rfl
  map_nonunit' := by
    intro a ha
    show ((jacobiSym (a.val : ℤ) N : ℤ) : ℂ) = 0
    have hnc : ¬ Nat.Coprime a.val N := by
      intro hc; apply ha; rw [← ZMod.natCast_zmod_val a]; exact (ZMod.isUnit_iff_coprime _ _).mpr hc
    have : jacobiSym (a.val : ℤ) N = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]; exact hnc
    rw [this, Int.cast_zero]

lemma chiA_apply [NeZero N] (j : ZMod N) : chiA N j = ((jacobiSym (j.val : ℤ) N : ℤ) : ℂ) := rfl

lemma chiA_natCast [NeZero N] (a : ℕ) : chiA N (a : ZMod N) = ((jacobiSym (a : ℤ) N : ℤ) : ℂ) := by
  rw [chiA_apply, ZMod.val_natCast, Int.natCast_mod, ← jacobiSym.mod_left]

lemma chiA_even [NeZero N] (hN : N % 4 = 1) : (chiA N).Even := by
  show chiA N (-1) = 1
  have hNodd : Odd N := Nat.odd_iff.mpr (by omega)
  have hval : ((-1 : ZMod N).val : ℤ) % N = (-1 : ℤ) % N := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [ZMod.val_neg_one]
    push_cast
    rw [show (-1 : ℤ) = n - (n + 1) by ring, Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod_of_dvd _ dvd_rfl]
  rw [chiA_apply, jacobiSym.mod_left, hval, ← jacobiSym.mod_left, jacobiSym.at_neg_one hNodd,
    ZMod.χ₄_nat_eq_if_mod_four]
  have : N % 2 = 1 := by omega
  simp [this, hN]

lemma chiA_primitive (hN : N % 4 = 1) (hsq : Squarefree N) (h1 : 1 < N) [NeZero N] :
    (chiA N).IsPrimitive := by
  have hNodd : Odd N := Nat.odd_iff.mpr (by omega)
  rw [DirichletCharacter.isPrimitive_def]
  by_contra hne
  set c := (chiA N).conductor with hc
  have hcd : c ∣ N := DirichletCharacter.conductor_dvd_level _
  obtain ⟨q, hq⟩ := hcd
  have hq1 : q ≠ 1 := by intro h; apply hne; rw [hq, h, mul_one]
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq1
  obtain ⟨q', hq'⟩ := hpq
  have hpN : p ∣ N := ⟨c * q', by rw [hq, hq']; ring⟩
  set M := N / p with hM
  have hNM : N = p * M := (Nat.mul_div_cancel' hpN).symm
  have hcM : c ∣ M := ⟨q', by
    have hp0 : 0 < p := hp.pos
    rw [hM, hq, hq']
    rw [show c * (p * q') = p * (c * q') by ring, Nat.mul_div_cancel_left _ hp0]⟩
  have hMN : M ∣ N := Nat.div_dvd_of_dvd hpN
  have hft : (chiA N).FactorsThrough M :=
    DirichletCharacter.FactorsThrough.mono _ (DirichletCharacter.conductor_mem_conductorSet _) hcM hMN
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hMN] at hft
  -- p odd, and p coprime to M (squarefree)
  have hp2 : p ≠ 2 := by
    rintro rfl; exact (Nat.not_even_iff_odd.mpr hNodd) (even_iff_two_dvd.mpr hpN)
  have hpM : Nat.Coprime p M := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hpM'
    have : p * p ∣ N := by rw [hNM]; exact Nat.mul_dvd_mul_left p hpM'
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p this))
  haveI : Fact p.Prime := ⟨hp⟩
  -- a non-square r mod p
  obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hr0 : r ≠ 0 := by rintro rfl; exact hr ⟨0, by simp⟩
  -- CRT
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hpM.symm 1 r.val
  have hkp : Nat.Coprime k p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    have : (k : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p k).mpr hdvd
    have hk2' : (k : ZMod p) = (r.val : ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hk2
    rw [ZMod.natCast_zmod_val] at hk2'
    exact hr0 (hk2'.symm.trans this)
  have hkM : Nat.Coprime k M := by
    have := hk1.gcd_eq
    rw [Nat.Coprime, this, Nat.gcd_one_left]
  have hkN : Nat.Coprime k N := by rw [hNM]; exact Nat.Coprime.mul_right hkp hkM
  have hM0 : M ≠ 0 := by rintro h0; rw [h0, mul_zero] at hNM; omega
  haveI : NeZero M := ⟨hM0⟩
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime k hkN
  have hu : (u : ZMod N) = k := rfl
  have hker : u ∈ (ZMod.unitsMap hMN).ker := by
    rw [MonoidHom.mem_ker, ZMod.unitsMap_def]
    ext
    simp only [Units.coe_map, MonoidHom.coe_coe, ZMod.castHom_apply, Units.val_one, hu,
      ZMod.cast_natCast hMN]
    rw [show (1 : ZMod M) = ((1 : ℕ) : ZMod M) by simp]
    exact (ZMod.natCast_eq_natCast_iff k 1 M).mpr hk1
  have h1' := hft hker
  rw [MonoidHom.mem_ker] at h1'
  have hval : chiA N (u : ZMod N) = 1 := by
    have := congrArg (fun x : ℂˣ => (x : ℂ)) h1'
    simpa [MulChar.coe_toUnitHom] using this
  rw [hu, chiA_natCast] at hval
  have hJM : jacobiSym (k : ℤ) M = 1 := by
    rw [jacobiSym.mod_left' (a₂ := 1)]
    · exact jacobiSym.one_left M
    · rw [← Int.natCast_mod, hk1, Int.natCast_mod]; simp
  have hJp : jacobiSym (k : ℤ) p = -1 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
    have hkr : ((k : ℤ) : ZMod p) = r := by
      push_cast
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hk2, ZMod.natCast_zmod_val]
    rw [hkr]; exact hr
  have hJ : jacobiSym (k : ℤ) N = -1 := by
    rw [hNM, jacobiSym.mul_right, hJp, hJM]; norm_num
  rw [hJ] at hval
  norm_num at hval

end MO114434A



namespace MO114434B
open OMA.S_mo_114434

lemma jac_mod (m : ℕ) {b c : ℕ} (hb : Odd b) (hc : Odd c) (h : b % (4 * m) = c % (4 * m)) :
    jacobiSym (m : ℤ) b = jacobiSym (m : ℤ) c := by
  rw [jacobiSym.mod_right' m hb, jacobiSym.mod_right' m hc, h]

/-- `χ(j) = (m | j)` for odd `j`, `0` for even `j`, on `ZMod (4m)` -/
noncomputable def chiB (m : ℕ) [NeZero m] : DirichletCharacter ℂ (4 * m) where
  toFun j := if j.val % 2 = 1 then ((jacobiSym (m : ℤ) j.val : ℤ) : ℂ) else 0
  map_one' := by
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    haveI : Fact (1 < 4 * m) := ⟨by omega⟩
    show (if (1 : ZMod (4 * m)).val % 2 = 1 then ((jacobiSym (m : ℤ) (1 : ZMod (4 * m)).val : ℤ) : ℂ) else 0) = 1
    rw [ZMod.val_one]; simp [jacobiSym.one_right]
  map_mul' := by
    intro a b
    show (if (a * b).val % 2 = 1 then ((jacobiSym (m : ℤ) (a * b).val : ℤ) : ℂ) else 0)
      = (if a.val % 2 = 1 then ((jacobiSym (m : ℤ) a.val : ℤ) : ℂ) else 0)
        * (if b.val % 2 = 1 then ((jacobiSym (m : ℤ) b.val : ℤ) : ℂ) else 0)
    have hpar : (a * b).val % 2 = (a.val * b.val) % 2 := by
      rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (by exact Dvd.intro (2 * m) (by ring))]
    rw [hpar]
    by_cases ha : a.val % 2 = 1 <;> by_cases hb : b.val % 2 = 1
    · have hab : (a.val * b.val) % 2 = 1 := by rw [Nat.mul_mod, ha, hb]
      rw [if_pos hab, if_pos ha, if_pos hb, ← Int.cast_mul]
      congr 1
      haveI : NeZero a.val := ⟨by omega⟩
      haveI : NeZero b.val := ⟨by omega⟩
      rw [← jacobiSym.mul_right]
      apply jac_mod m (Nat.odd_iff.mpr (by rw [ZMod.val_mul, Nat.mod_mod_of_dvd _ (Dvd.intro (2 * m) (by ring))]; exact hab))
        (Nat.odd_iff.mpr hab)
      rw [ZMod.val_mul, Nat.mod_mod]
    · have hb0 : b.val % 2 = 0 := by omega
      have hab : ¬ (a.val * b.val) % 2 = 1 := by rw [Nat.mul_mod, hb0]; simp
      rw [if_neg hab, if_neg hb, mul_zero]
    · have ha0 : a.val % 2 = 0 := by omega
      have hab : ¬ (a.val * b.val) % 2 = 1 := by rw [Nat.mul_mod, ha0]; simp
      rw [if_neg hab, if_neg ha, zero_mul]
    · have ha0 : a.val % 2 = 0 := by omega
      have hab : ¬ (a.val * b.val) % 2 = 1 := by rw [Nat.mul_mod, ha0]; simp
      rw [if_neg hab, if_neg ha, zero_mul]
  map_nonunit' := by
    intro a ha
    show (if a.val % 2 = 1 then ((jacobiSym (m : ℤ) a.val : ℤ) : ℂ) else 0) = 0
    split_ifs with hodd
    · have hnc : ¬ Nat.Coprime a.val (4 * m) := by
        intro hc; apply ha; rw [← ZMod.natCast_zmod_val a]; exact (ZMod.isUnit_iff_coprime _ _).mpr hc
      have hz : jacobiSym (m : ℤ) a.val = 0 := by
        rw [jacobiSym.eq_zero_iff]
        refine ⟨by omega, ?_⟩
        rw [Int.gcd_natCast_natCast]
        intro hg
        apply hnc
        apply Nat.Coprime.mul_right
        · have h2 : Nat.Coprime 2 a.val := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
          have := h2.symm.pow_right 2
          norm_num at this
          exact this
        · exact Nat.Coprime.symm hg
      rw [hz, Int.cast_zero]
    · rfl


lemma chiB_apply (m : ℕ) [NeZero m] (j : ZMod (4 * m)) :
    chiB m j = if j.val % 2 = 1 then ((jacobiSym (m : ℤ) j.val : ℤ) : ℂ) else 0 := rfl

lemma chiB_natCast (m : ℕ) [NeZero m] (a : ℕ) :
    chiB m (a : ZMod (4 * m)) = if a % 2 = 1 then ((jacobiSym (m : ℤ) a : ℤ) : ℂ) else 0 := by
  rw [chiB_apply, ZMod.val_natCast]
  have hpar : a % (4 * m) % 2 = a % 2 := Nat.mod_mod_of_dvd _ (Dvd.intro (2 * m) (by ring))
  rw [hpar]
  split_ifs with h
  · rw [jac_mod m (Nat.odd_iff.mpr (by rw [hpar]; exact h)) (Nat.odd_iff.mpr h) (Nat.mod_mod _ _)]
  · rfl

lemma kronecker_four_mul (m : ℕ) {a : ℕ} (ha : a ≠ 0) :
    kronecker ((4 * m : ℕ) : ℤ) a = if a % 2 = 1 then jacobiSym (m : ℤ) a else 0 := by
  unfold kronecker
  have h2 : kroneckerTwo ((4 * m : ℕ) : ℤ) = 0 := by
    unfold kroneckerTwo; rw [if_pos (by push_cast; omega)]
  rw [h2]
  split_ifs with hodd
  · have hnd : ¬ 2 ∣ a := by omega
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero, pow_zero, Nat.div_one, one_mul]
    push_cast
    rw [jacobiSym.mul_left, show (4 : ℤ) = 2 ^ 2 by norm_num, jacobiSym.pow_left]
    have hg : (2 : ℤ).gcd (a : ℤ) = 1 := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, Int.gcd_natCast_natCast]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd
    rcases jacobiSym.eq_one_or_neg_one hg with h | h <;> rw [h] <;> norm_num
  · have hd : 2 ∣ a := by omega
    have hpos : 0 < a.factorization 2 := Nat.Prime.factorization_pos_of_dvd Nat.prime_two ha hd
    rw [zero_pow hpos.ne', zero_mul]

lemma chi4_of_mod (b : ℕ) (h : b % 4 = 1 ∨ b % 4 = 3) :
    ZMod.χ₄ (b : ZMod 4) = if b % 4 = 1 then 1 else -1 := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  rcases h with h | h <;> simp [h, show b % 2 = 1 by omega]

/-- `(m | 4m - 1) = 1` when `m ≡ 2, 3 mod 4` -/
lemma jac_four_sub_one (m : ℕ) (hm : m % 4 = 2 ∨ m % 4 = 3) :
    jacobiSym (m : ℤ) (4 * m - 1) = 1 := by
  have hb3 : (4 * m - 1) % 4 = 3 := by omega
  have hbodd : Odd (4 * m - 1) := Nat.odd_iff.mpr (by omega)
  have hneg : ∀ c : ℕ, ((4 * m - 1 : ℕ) : ℤ) % (c : ℤ) = (-1 : ℤ) % c → True := fun _ _ => trivial
  rcases hm with hm | hm
  · -- m = 2 m', m' odd
    obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
    have hm'odd : Odd m' := Nat.odd_iff.mpr (by omega)
    push_cast
    rw [jacobiSym.mul_left, jacobiSym.at_two hbodd, ZMod.χ₈_nat_eq_if_mod_eight]
    rw [if_neg (by omega), if_pos (by omega), one_mul]
    have hmod : ((4 * (2 * m') - 1 : ℕ) : ℤ) % (m' : ℤ) = (-1 : ℤ) % m' := by
      have : ((4 * (2 * m') - 1 : ℕ) : ℤ) = (m' : ℤ) * 8 + (-1) := by
        have : 1 ≤ 4 * (2 * m') := by omega
        push_cast [Nat.cast_sub this]; ring
      rw [this, Int.mul_add_emod_self_left]
    rcases (show m' % 4 = 1 ∨ m' % 4 = 3 by omega) with h1 | h3
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hbodd, jacobiSym.mod_left' hmod,
        jacobiSym.at_neg_one hm'odd, ZMod.χ₄_nat_eq_if_mod_four]
      simp [show m' % 2 = 1 by omega, h1]
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 hb3, jacobiSym.mod_left' hmod,
        jacobiSym.at_neg_one hm'odd, ZMod.χ₄_nat_eq_if_mod_four]
      simp [show m' % 2 = 1 by omega, h3]
  · have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
    have hmod : ((4 * m - 1 : ℕ) : ℤ) % (m : ℤ) = (-1 : ℤ) % m := by
      have : ((4 * m - 1 : ℕ) : ℤ) = (m : ℤ) * 4 + (-1) := by
        have : 1 ≤ 4 * m := by omega
        push_cast [Nat.cast_sub this]; ring
      rw [this, Int.mul_add_emod_self_left]
    rw [jacobiSym.quadratic_reciprocity_three_mod_four hm hb3, jacobiSym.mod_left' hmod,
      jacobiSym.at_neg_one hmodd, ZMod.χ₄_nat_eq_if_mod_four]
    simp [show m % 2 = 1 by omega, hm]

lemma chiB_even (m : ℕ) [NeZero m] (hm : m % 4 = 2 ∨ m % 4 = 3) : (chiB m).Even := by
  show chiB m (-1) = 1
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  haveI : Fact (1 < 4 * m) := ⟨by omega⟩
  have hval : (-1 : ZMod (4 * m)).val = 4 * m - 1 := by
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_one]
  rw [chiB_apply, hval, if_pos (by omega), jac_four_sub_one m hm]
  simp


/-- `(m | 2m + 1) = -1` when `m ≡ 2, 3 mod 4` -/
lemma jac_two_mul_add_one (m : ℕ) (hm : m % 4 = 2 ∨ m % 4 = 3) :
    jacobiSym (m : ℤ) (1 + 2 * m) = -1 := by
  rcases hm with hm | hm
  · obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
    have hm'odd : Odd m' := Nat.odd_iff.mpr (by omega)
    have hbodd : Odd (1 + 2 * (2 * m')) := Nat.odd_iff.mpr (by omega)
    push_cast
    rw [jacobiSym.mul_left, jacobiSym.at_two hbodd, ZMod.χ₈_nat_eq_if_mod_eight,
      if_neg (by omega), if_neg (by omega)]
    have h1 : (1 + 2 * (2 * m')) % 4 = 1 := by omega
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four h1 hm'odd]
    have hmod : ((1 + 2 * (2 * m') : ℕ) : ℤ) % (m' : ℤ) = (1 : ℤ) % m' := by
      push_cast
      rw [show (1 : ℤ) + 2 * (2 * (m' : ℤ)) = (m' : ℤ) * 4 + 1 by ring, Int.mul_add_emod_self_left]
    rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]; norm_num
  · have hb3 : (1 + 2 * m) % 4 = 3 := by omega
    rw [jacobiSym.quadratic_reciprocity_three_mod_four hm hb3]
    have hmod : ((1 + 2 * m : ℕ) : ℤ) % (m : ℤ) = (1 : ℤ) % m := by
      push_cast
      rw [show (1 : ℤ) + 2 * (m : ℤ) = (m : ℤ) * 2 + 1 by ring, Int.mul_add_emod_self_left]
    rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]

lemma chiB_primitive (m : ℕ) [NeZero m] (hm : m % 4 = 2 ∨ m % 4 = 3) (hsq : Squarefree m) :
    (chiB m).IsPrimitive := by
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  rw [DirichletCharacter.isPrimitive_def]
  by_contra hne
  set c := (chiB m).conductor with hc
  have hcd : c ∣ 4 * m := DirichletCharacter.conductor_dvd_level _
  obtain ⟨q, hq⟩ := hcd
  have hq1 : q ≠ 1 := by intro h; apply hne; rw [hq, h, mul_one]
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq1
  obtain ⟨q', hq'⟩ := hpq
  have hpN : p ∣ 4 * m := ⟨c * q', by rw [hq, hq']; ring⟩
  set M := 4 * m / p with hM
  have hNM : 4 * m = p * M := (Nat.mul_div_cancel' hpN).symm
  have hcM : c ∣ M := ⟨q', by
    rw [hM, hq, hq', show c * (p * q') = p * (c * q') by ring, Nat.mul_div_cancel_left _ hp.pos]⟩
  have hMN : M ∣ 4 * m := Nat.div_dvd_of_dvd hpN
  have hM0 : M ≠ 0 := by rintro h0; rw [h0, mul_zero] at hNM; omega
  haveI : NeZero M := ⟨hM0⟩
  have hft : (chiB m).FactorsThrough M :=
    DirichletCharacter.FactorsThrough.mono _ (DirichletCharacter.conductor_mem_conductorSet _) hcM hMN
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hMN] at hft
  -- a unit `k ≡ 1 mod M` with `χ(k) = -1`
  obtain ⟨k, hkN, hk1, hkval⟩ : ∃ k : ℕ, Nat.Coprime k (4 * m) ∧ k ≡ 1 [MOD M] ∧
      chiB m (k : ZMod (4 * m)) = -1 := by
    by_cases hp2 : p = 2
    · subst hp2
      have hM2 : M = 2 * m := by omega
      refine ⟨1 + 2 * m, ?_, ?_, ?_⟩
      · have h4 : Nat.Coprime (1 + 2 * m) 4 := by
          have h2 : Nat.Coprime 2 (1 + 2 * m) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
          have := h2.symm.pow_right 2; norm_num at this; exact this
        have hmc : Nat.Coprime (1 + 2 * m) m := by
          have : 1 + 2 * m ≡ 1 [MOD m] := by
            simp [Nat.ModEq, show 2 * m = m * 2 by ring]
          rw [Nat.Coprime, this.gcd_eq, Nat.gcd_one_left]
        exact Nat.Coprime.mul_right h4 hmc
      · rw [hM2]; simp [Nat.ModEq, Nat.add_mod_right]
      · rw [chiB_natCast, if_pos (by omega), jac_two_mul_add_one m hm]; simp
    · -- odd p divides m
      have hp4 : Nat.Coprime p 4 := by
        have : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
        have := this.pow_right 2; norm_num at this; exact this
      have hpm : p ∣ m := (Nat.Coprime.dvd_of_dvd_mul_left hp4 hpN)
      obtain ⟨m₁, hm₁⟩ := hpm
      have hM4 : M = 4 * m₁ := by
        rw [hM, hm₁, show 4 * (p * m₁) = p * (4 * m₁) by ring, Nat.mul_div_cancel_left _ hp.pos]
      have hpm₁ : ¬ p ∣ m₁ := by
        intro h
        have : p * p ∣ m := by rw [hm₁]; exact Nat.mul_dvd_mul_left p h
        exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p this))
      have hpM : Nat.Coprime p M := by
        rw [hM4]; exact Nat.Coprime.mul_right hp4 ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm₁)
      haveI : Fact p.Prime := ⟨hp⟩
      obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)
      have hr0 : r ≠ 0 := by rintro rfl; exact hr ⟨0, by simp⟩
      obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hpM.symm 1 r.val
      have hkp : Nat.Coprime k p := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
        intro hdvd
        have : (k : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p k).mpr hdvd
        have hk2' : (k : ZMod p) = (r.val : ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hk2
        rw [ZMod.natCast_zmod_val] at hk2'
        exact hr0 (hk2'.symm.trans this)
      have hkM : Nat.Coprime k M := by rw [Nat.Coprime, hk1.gcd_eq, Nat.gcd_one_left]
      have hk4 : k % (4 * m₁) = 1 % (4 * m₁) := by rw [← hM4]; exact hk1
      have hm₁0 : m₁ ≠ 0 := by rintro rfl; rw [mul_zero] at hm₁; exact NeZero.ne m hm₁
      have hk41 : k % 4 = 1 := by
        have := congrArg (· % 4) hk4
        simp only [Nat.mod_mod_of_dvd _ (Dvd.intro m₁ rfl)] at this
        omega
      have hkodd : Odd k := Nat.odd_iff.mpr (by omega)
      refine ⟨k, by rw [hNM]; exact Nat.Coprime.mul_right hkp hkM, hk1, ?_⟩
      rw [chiB_natCast, if_pos (by omega)]
      have hJ1 : jacobiSym (m₁ : ℤ) k = 1 := by
        rw [jac_mod m₁ hkodd (by norm_num : Odd 1) (by rw [hk4]), jacobiSym.one_right]
      have hJp : jacobiSym (p : ℤ) k = -1 := by
        have hpodd : Odd p := hp.odd_of_ne_two hp2
        rw [← jacobiSym.quadratic_reciprocity_one_mod_four hk41 hpodd,
          ← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
        have hkr : ((k : ℤ) : ZMod p) = r := by
          push_cast
          rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hk2, ZMod.natCast_zmod_val]
        rw [hkr]; exact hr
      rw [hm₁]; push_cast
      rw [jacobiSym.mul_left, hJp, hJ1]; norm_num
  let u : (ZMod (4 * m))ˣ := ZMod.unitOfCoprime k hkN
  have hu : (u : ZMod (4 * m)) = k := rfl
  have hker : u ∈ (ZMod.unitsMap hMN).ker := by
    rw [MonoidHom.mem_ker, ZMod.unitsMap_def]
    ext
    simp only [Units.coe_map, MonoidHom.coe_coe, ZMod.castHom_apply, Units.val_one, hu,
      ZMod.cast_natCast hMN]
    rw [show (1 : ZMod M) = ((1 : ℕ) : ZMod M) by simp]
    exact (ZMod.natCast_eq_natCast_iff k 1 M).mpr hk1
  have h1' := hft hker
  rw [MonoidHom.mem_ker] at h1'
  have hval : chiB m (u : ZMod (4 * m)) = 1 := by
    have := congrArg (fun x : ℂˣ => (x : ℂ)) h1'
    simpa [MulChar.coe_toUnitHom] using this
  rw [hu, hkval] at hval
  norm_num at hval

end MO114434B

namespace MO114434
open OMA.S_mo_114434

/-- generic assembly: if a primitive even nontrivial character agrees with `kronecker N` on `[1, N)`,
the board's sum is nonzero -/
theorem assembly {N : ℕ} [NeZero N] (hN : 1 < N) (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (he : χ.Even) (hχ : χ ≠ 1) (hk : ∀ a : ℕ, 1 ≤ a → a < N → ((kronecker (N : ℤ) a : ℤ) : ℂ) = χ a) :
    ∑ a ∈ Finset.Ico 1 N, (a : ℤ) * ((a : ℤ) - 1) * kronecker (N : ℤ) a ≠ 0 := by
  intro h0
  have hC : ∑ a ∈ Finset.Ico 1 N, ((a : ℂ) * ((a : ℂ) - 1) * χ a) = 0 := by
    have := congrArg (fun z : ℤ => (z : ℂ)) h0
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_Ico] at ha
    rw [hk a ha.1 ha.2]
  have hR : ∑ a ∈ Finset.Ico 1 N, ((a : ℂ) * ((a : ℂ) - 1) * χ a)
      = ∑ a ∈ Finset.range N, ((a : ℂ) * ((a : ℂ) - 1) * χ a) := by
    symm
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < N by omega)]
    simp
  have hZ : ∑ a ∈ Finset.range N, ((a : ℂ) * ((a : ℂ) - 1) * χ a)
      = ∑ j : ZMod N, χ j * (((j.val : ℂ)) ^ 2 - (j.val : ℂ)) := by
    refine Finset.sum_bij' (fun a _ => (a : ZMod N)) (fun j _ => j.val) ?_ ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_univ _
    · intro j _; exact Finset.mem_range.mpr (ZMod.val_lt j)
    · intro a ha; exact ZMod.val_cast_of_lt (Finset.mem_range.mp ha)
    · intro j _; exact ZMod.natCast_zmod_val j
    · intro a ha
      rw [ZMod.val_cast_of_lt (Finset.mem_range.mp ha)]; ring
  have hsplit : ∑ j : ZMod N, χ j * (((j.val : ℂ)) ^ 2 - (j.val : ℂ))
      = ∑ j : ZMod N, χ j * ((j.val : ℂ) ^ 2) - ∑ j : ZMod N, χ j * (j.val : ℂ) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hR, hZ, hsplit, sum_char_mul_val hN χ hχ he, sub_zero] at hC
  exact bridge hN χ hprim he hχ hC

/-- case `N ≡ 1 mod 4` of the board statement -/
theorem main_case_one_mod_four (N : ℕ) (hN4 : N % 4 = 1) (hsq : Squarefree N) (h1 : 1 < N) :
    ∑ a ∈ Finset.Ico 1 N, (a : ℤ) * ((a : ℤ) - 1) * kronecker (N : ℤ) a ≠ 0 := by
  haveI : NeZero N := ⟨by omega⟩
  have hprim := MO114434A.chiA_primitive hN4 hsq h1
  have hne : MO114434A.chiA N ≠ 1 := by
    intro h
    have := (DirichletCharacter.isPrimitive_def _).mp hprim
    rw [h, DirichletCharacter.conductor_one] at this
    omega
  refine assembly h1 (MO114434A.chiA N) hprim (MO114434A.chiA_even hN4) hne fun a ha _ => ?_
  rw [MO114434A.kronecker_eq_jacobi hN4 (by omega), MO114434A.chiA_natCast]



/-- case `N = 4m`, `m ≡ 2, 3 mod 4` -/
theorem main_case_four_mul (m : ℕ) (hm : m % 4 = 2 ∨ m % 4 = 3) (hsq : Squarefree m) :
    ∑ a ∈ Finset.Ico 1 (4 * m), (a : ℤ) * ((a : ℤ) - 1) * kronecker ((4 * m : ℕ) : ℤ) a ≠ 0 := by
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero (4 * m) := ⟨by omega⟩
  have hprim := MO114434B.chiB_primitive m hm hsq
  have hne : MO114434B.chiB m ≠ 1 := by
    intro h
    have := (DirichletCharacter.isPrimitive_def _).mp hprim
    rw [h, DirichletCharacter.conductor_one] at this
    omega
  refine assembly (by omega) (MO114434B.chiB m) hprim (MO114434B.chiB_even m hm) hne fun a ha _ => ?_
  rw [MO114434B.kronecker_four_mul m (by omega), MO114434B.chiB_natCast]
  split_ifs <;> simp

end MO114434

theorem OMA.solution : type_of% @OMA.S_mo_114434.main := by
  intro N hfd
  obtain ⟨h1, (⟨h4, hsq⟩ | ⟨h4, hsq, hm⟩)⟩ := hfd
  · have hN4 : N % 4 = 1 := by omega
    have hN1 : 1 < N := by
      have : N ≠ 1 := by exact_mod_cast h1
      omega
    exact MO114434.main_case_one_mod_four N hN4 (Int.squarefree_natCast.mp hsq) hN1
  · obtain ⟨m, rfl⟩ : ∃ m, N = 4 * m := ⟨N / 4, by omega⟩
    have hcast : ((4 * m : ℕ) : ℤ) / 4 = (m : ℤ) := by push_cast; omega
    rw [hcast] at hsq hm
    exact MO114434.main_case_four_mul m (by omega) (Int.squarefree_natCast.mp hsq)
