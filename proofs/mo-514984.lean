import OMAStatements.S_mo_514984
import Mathlib

namespace OMA.Aux514984

open OMA.S_mo_514984

lemma divisor_prime {m : ℕ} (hp : m.Prime) : divisor m = m := by
  unfold divisor
  apply Nat.dvd_antisymm
  · have h := Finset.gcd_dvd (f := Nat.choose m) (s := Finset.Ico 1 m) (b := 1)
      (by simp [hp.one_lt])
    simpa using h
  · apply Finset.dvd_gcd
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact hp.dvd_choose_self (by omega) hi.2

lemma divisor_composite {m : ℕ} (hm : 2 ≤ m) (hnp : ¬ m.Prime) : divisor m ≠ m := by
  intro h
  have hlt : m.minFac < m := (Nat.not_prime_iff_minFac_lt hm).1 hnp
  have hpp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hpm : m.minFac ∣ m := Nat.minFac_dvd m
  generalize m.minFac = p at hlt hpp hpm
  have hp2 := hpp.two_le
  have hd : m ∣ m.choose p := by
    have h1 := Finset.gcd_dvd (f := Nat.choose m) (s := Finset.Ico 1 m) (b := p)
      (by simp; omega)
    unfold divisor at h
    rw [h] at h1
    exact h1
  obtain ⟨c, hc⟩ := hd
  obtain ⟨t, rfl⟩ := hpm
  have ht : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; omega
    · exact h0
  have key := Nat.add_one_mul_choose_eq (p * t - 1) (p - 1)
  have e1 : p * t - 1 + 1 = p * t := by
    have : 1 ≤ p * t := by nlinarith
    omega
  have e2 : p - 1 + 1 = p := by omega
  rw [e1, e2, hc] at key
  have hdiv : p ∣ (p * t - 1).choose (p - 1) := by
    refine ⟨c, ?_⟩
    have hpos : 0 < p * t := by nlinarith
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [key]; ring
  have : Fact p.Prime := ⟨hpp⟩
  have luc := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (p * t - 1) (p - 1) p _
  have m1 : (p * t - 1) % p = p - 1 := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have : p * (s + 1) - 1 = p - 1 + p * s := by
      rw [Nat.mul_succ]; omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have m2 : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  have m3 : (p - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
  rw [m1, m2, m3] at luc
  simp at luc
  have := (Nat.modEq_zero_iff_dvd.2 hdiv).symm.trans luc
  have h01 : 0 % p = 1 % p := this
  rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h01
  omega

lemma dvd_pow_aux {R : Type*} [CommRing R] (t x y : R) (j : ℕ) (hx : t ∣ x) (hy : t ∣ y)
    (h : t ^ j ∣ x - y) (n : ℕ) : t ^ (j + n) ∣ x ^ (n + 1) - y ^ (n + 1) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have e : x ^ (n + 1 + 1) - y ^ (n + 1 + 1)
        = x * (x ^ (n + 1) - y ^ (n + 1)) + (x - y) * y ^ (n + 1) := by ring
    rw [e]
    apply dvd_add
    · have : t ^ (j + (n + 1)) = t * t ^ (j + n) := by ring
      rw [this]
      exact mul_dvd_mul hx ih
    · have : t ^ (j + (n + 1)) = t ^ j * t ^ (n + 1) := by ring
      rw [this]
      exact mul_dvd_mul h (pow_dvd_pow_of_dvd hy _)

noncomputable def th (e : ℕ) : Poly →ₐ[ℚ] Polynomial (Polynomial ℚ) :=
  MvPolynomial.aeval ![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X ^ e]

lemma coeff_th (e : ℕ) (p : Poly) (s : Fin 2 →₀ ℕ) :
    ((th e p).coeff (s 0 + e * s 1)).coeff (s 1) = p.coeff s := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    have h1 : th e (MvPolynomial.monomial u a)
        = Polynomial.C (Polynomial.C a * Polynomial.X ^ (u 1)) * Polynomial.X ^ (u 0 + e * u 1) := by
      unfold th
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_pow, ← pow_mul, Polynomial.algebraMap_apply, Polynomial.algebraMap_apply]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, map_mul, map_pow]
      ring
    rw [h1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, MvPolynomial.coeff_monomial]
    by_cases hus : u = s
    · subst hus
      simp
    · rw [if_neg hus]
      by_cases h2 : s 0 + e * s 1 = u 0 + e * u 1
      · rw [if_pos h2, mul_one, Polynomial.coeff_C_mul_X_pow]
        have : s 1 ≠ u 1 := by
          intro h3
          apply hus
          ext i
          fin_cases i
          · simp only [Fin.zero_eta]
            rw [h3] at h2
            omega
          · simpa using h3.symm
        rw [if_neg this]
      · rw [if_neg h2]; simp
  | add p q hp hq => simp [hp, hq]


noncomputable def it (g : ℕ → ℚ) (m k : ℕ) : Poly :=
  (fun f : Poly => (MvPolynomial.X 0 + nonlinear g m (MvPolynomial.X 0) + MvPolynomial.X 1
    + nonlinear g m (MvPolynomial.X 1)) - nonlinear g m f)^[k] 0

lemma law_eq (g : ℕ → ℚ) (m : ℕ) : law g m = it g m m := rfl

lemma it_zero (g : ℕ → ℚ) (m : ℕ) : it g m 0 = 0 := rfl

lemma it_succ (g : ℕ → ℚ) (m k : ℕ) : it g m (k + 1) =
    (MvPolynomial.X 0 + nonlinear g m (MvPolynomial.X 0) + MvPolynomial.X 1
    + nonlinear g m (MvPolynomial.X 1)) - nonlinear g m (it g m k) := by
  unfold it
  rw [Function.iterate_succ_apply']

lemma th_nonlinear (e : ℕ) (g : ℕ → ℚ) (m : ℕ) (f : Poly) :
    th e (nonlinear g m f) = ∑ r ∈ Finset.Ico 1 m,
      Polynomial.C (Polynomial.C (g r)) * (th e f) ^ (r + 1) := by
  unfold nonlinear
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_mul, map_pow]
  congr 1
  unfold th
  rw [MvPolynomial.aeval_C]
  rfl

lemma th_X0 (e : ℕ) : th e (MvPolynomial.X 0) = Polynomial.X := by
  simp [th]

lemma th_X1 (e : ℕ) : th e (MvPolynomial.X 1) = Polynomial.C Polynomial.X * Polynomial.X ^ e := by
  simp [th]

-- constant-in-u part of the k-th iterate, as a polynomial in v
noncomputable def AA (g : ℕ → ℚ) (m k : ℕ) : Polynomial ℚ := (th 0 (it g m k)).eval 0

-- linear-in-u part of the k-th iterate, as a polynomial in v
noncomputable def BB (g : ℕ → ℚ) (m k : ℕ) : Polynomial ℚ :=
  (Polynomial.derivative (th 0 (it g m k))).eval 0

noncomputable def QQ (g : ℕ → ℚ) (m : ℕ) (a : Polynomial ℚ) : Polynomial ℚ :=
  ∑ r ∈ Finset.Ico 1 m, Polynomial.C (((r + 1 : ℕ) : ℚ) * g r) * a ^ r

lemma AA_zero (g : ℕ → ℚ) (m : ℕ) : AA g m 0 = 0 := by simp [AA, it_zero]

lemma BB_zero (g : ℕ → ℚ) (m : ℕ) : BB g m 0 = 0 := by simp [BB, it_zero]

lemma AA_succ (g : ℕ → ℚ) (m k : ℕ) : AA g m (k + 1) = Polynomial.X
    + ∑ r ∈ Finset.Ico 1 m, Polynomial.C (g r) * Polynomial.X ^ (r + 1)
    - ∑ r ∈ Finset.Ico 1 m, Polynomial.C (g r) * (AA g m k) ^ (r + 1) := by
  simp only [AA, it_succ, map_sub, map_add, th_nonlinear, th_X0, th_X1]
  simp [Polynomial.eval_finsetSum]

lemma BB_succ (g : ℕ → ℚ) (m k : ℕ) :
    BB g m (k + 1) = 1 - QQ g m (AA g m k) * BB g m k := by
  simp only [AA, BB, QQ, it_succ, map_sub, map_add, th_nonlinear, th_X0, th_X1]
  simp [Polynomial.eval_finsetSum, Polynomial.derivative_pow, Finset.sum_mul]
  have hz : ∑ x ∈ Finset.Ico 1 m,
      Polynomial.C (g x) * (((x : Polynomial ℚ) + 1) * 0 ^ x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_Ico] at hx
    rw [zero_pow (by omega)]
    simp
  rw [hz, add_zero, sub_right_inj]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma AA_dvd (g : ℕ → ℚ) (m k : ℕ) :
    (Polynomial.X : Polynomial ℚ) ^ (k + 1) ∣ Polynomial.X - AA g m k := by
  induction k with
  | zero => rw [AA_zero]; simp
  | succ k ih =>
    have hXA : (Polynomial.X : Polynomial ℚ) ∣ AA g m k := by
      have h1 : (Polynomial.X : Polynomial ℚ) ∣ Polynomial.X - AA g m k :=
        dvd_trans (dvd_pow_self _ (by omega)) ih
      simpa using dvd_sub (dvd_refl (Polynomial.X : Polynomial ℚ)) h1
    rw [AA_succ]
    have e : (Polynomial.X : Polynomial ℚ) - (Polynomial.X
        + ∑ r ∈ Finset.Ico 1 m, Polynomial.C (g r) * Polynomial.X ^ (r + 1)
        - ∑ r ∈ Finset.Ico 1 m, Polynomial.C (g r) * (AA g m k) ^ (r + 1))
        = -∑ r ∈ Finset.Ico 1 m, Polynomial.C (g r)
          * (Polynomial.X ^ (r + 1) - (AA g m k) ^ (r + 1)) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [e]
    apply Dvd.dvd.neg_right
    apply Finset.dvd_sum
    intro r hr
    rw [Finset.mem_Ico] at hr
    apply dvd_mul_of_dvd_right
    have h2 := dvd_pow_aux (Polynomial.X : Polynomial ℚ) Polynomial.X (AA g m k) (k + 1)
      (dvd_refl _) hXA ih r
    exact dvd_trans (pow_dvd_pow _ (by omega)) h2

lemma X_dvd_AA (g : ℕ → ℚ) (m k : ℕ) : (Polynomial.X : Polynomial ℚ) ∣ AA g m k := by
  have h1 : (Polynomial.X : Polynomial ℚ) ∣ Polynomial.X - AA g m k :=
    dvd_trans (dvd_pow_self _ (by omega)) (AA_dvd g m k)
  simpa using dvd_sub (dvd_refl (Polynomial.X : Polynomial ℚ)) h1

lemma BB_dvd (g : ℕ → ℚ) (m k : ℕ) :
    (Polynomial.X : Polynomial ℚ) ^ k ∣ BB g m k * (1 + QQ g m Polynomial.X) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [BB_succ]
    have e : (1 - QQ g m (AA g m k) * BB g m k) * (1 + QQ g m Polynomial.X) - 1
        = (QQ g m Polynomial.X - QQ g m (AA g m k))
          - QQ g m (AA g m k) * (BB g m k * (1 + QQ g m Polynomial.X) - 1) := by
      ring
    rw [e]
    apply dvd_sub
    · unfold QQ
      rw [← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro r hr
      rw [← mul_sub]
      apply dvd_mul_of_dvd_right
      exact (AA_dvd g m k).trans (sub_dvd_pow_sub_pow _ _ r)
    · rw [pow_succ']
      apply mul_dvd_mul _ ih
      unfold QQ
      apply Finset.dvd_sum
      intro r hr
      rw [Finset.mem_Ico] at hr
      apply dvd_mul_of_dvd_right
      exact dvd_pow (X_dvd_AA g m k) (by omega)

lemma X_dvd_QQ (g : ℕ → ℚ) (m : ℕ) :
    (Polynomial.X : Polynomial ℚ) ∣ QQ g m Polynomial.X := by
  unfold QQ
  apply Finset.dvd_sum
  intro r hr
  rw [Finset.mem_Ico] at hr
  apply dvd_mul_of_dvd_right
  exact dvd_pow_self _ (by omega)

lemma geom_dvd (g : ℕ → ℚ) (m : ℕ) :
    (Polynomial.X : Polynomial ℚ) ^ m ∣
      (∑ j ∈ Finset.range m, (-QQ g m Polynomial.X) ^ j) - BB g m m := by
  have hgs : (1 + QQ g m Polynomial.X) * ∑ j ∈ Finset.range m, (-QQ g m Polynomial.X) ^ j
      = 1 - (-QQ g m Polynomial.X) ^ m := by
    have h := mul_neg_geom_sum (-QQ g m Polynomial.X) m
    rw [sub_neg_eq_add] at h
    exact h
  have hqm : (Polynomial.X : Polynomial ℚ) ^ m ∣ (-QQ g m Polynomial.X) ^ m :=
    pow_dvd_pow_of_dvd (X_dvd_QQ g m).neg_right m
  have e : (∑ j ∈ Finset.range m, (-QQ g m Polynomial.X) ^ j) - BB g m m
      = -((∑ j ∈ Finset.range m, (-QQ g m Polynomial.X) ^ j)
            * (BB g m m * (1 + QQ g m Polynomial.X) - 1))
        + BB g m m * ((1 + QQ g m Polynomial.X)
            * (∑ j ∈ Finset.range m, (-QQ g m Polynomial.X) ^ j) - 1) := by ring
  rw [e, hgs]
  apply dvd_add
  · apply Dvd.dvd.neg_right
    exact dvd_mul_of_dvd_right (BB_dvd g m m) _
  · apply dvd_mul_of_dvd_right
    have e2 : 1 - (-QQ g m Polynomial.X) ^ m - 1 = -((-QQ g m Polynomial.X) ^ m) := by ring
    rw [e2]
    exact hqm.neg_right

lemma reciprocal_eq (g : ℕ → ℚ) (m : ℕ) (hm : 2 ≤ m) : reciprocal g (m - 1)
    = (∑ j ∈ Finset.range m, (-QQ g m Polynomial.X) ^ j).coeff (m - 1) := by
  have hIcc : Finset.Icc 1 (m - 1) = Finset.Ico 1 m := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hm1 : m - 1 + 1 = m := by omega
  unfold reciprocal QQ
  simp only [hIcc, hm1]

lemma key (g : ℕ → ℚ) (m : ℕ) (hm : 2 ≤ m) : alpha g m 1 = reciprocal g (m - 1) := by
  have hco := Polynomial.X_pow_dvd_iff.1 (geom_dvd g m) (m - 1) (by omega)
  rw [Polynomial.coeff_sub, sub_eq_zero] at hco
  rw [reciprocal_eq g m hm, hco]
  have hal := coeff_th 0 (law g m) (Finsupp.single 0 1 + Finsupp.single 1 (m - 1))
  have s0 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 (m - 1) : Fin 2 →₀ ℕ) 0 = 1 := by
    simp
  have s1 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 (m - 1) : Fin 2 →₀ ℕ) 1
      = m - 1 := by simp
  rw [s0, s1] at hal
  unfold alpha
  rw [← hal, law_eq]
  unfold BB
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
  simp

noncomputable def g0 (m : ℕ) : ℕ → ℚ := fun r => if r = m - 1 then 1 else 0

lemma nonlinear_g0 (m : ℕ) (hm : 2 ≤ m) (f : Poly) : nonlinear (g0 m) m f = f ^ m := by
  unfold nonlinear
  rw [Finset.sum_eq_single (m - 1)]
  · have : m - 1 + 1 = m := by omega
    simp [g0, this]
  · intro r _ hr
    simp [g0, hr]
  · intro h
    exfalso
    apply h
    rw [Finset.mem_Ico]
    omega

noncomputable def TT : Polynomial (Polynomial ℚ) := Polynomial.X

noncomputable def VV : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X * Polynomial.X

noncomputable def GG (m k : ℕ) : Polynomial (Polynomial ℚ) := th 1 (it (g0 m) m k)

lemma GG_zero (m : ℕ) : GG m 0 = 0 := by simp [GG, it_zero]

lemma GG_succ (m : ℕ) (hm : 2 ≤ m) (k : ℕ) :
    GG m (k + 1) = TT + TT ^ m + VV + VV ^ m - (GG m k) ^ m := by
  simp only [GG, it_succ, nonlinear_g0 m hm, map_sub, map_add, map_pow, th_X0, th_X1, pow_one]
  rfl

lemma TT_dvd_VV : TT ∣ VV := dvd_mul_left _ _

lemma GG_dvd1 (m : ℕ) (hm : 2 ≤ m) (k : ℕ) : TT ∣ GG m k := by
  have hm0 : m ≠ 0 := by omega
  induction k with
  | zero => rw [GG_zero]; exact dvd_zero _
  | succ k ih =>
    rw [GG_succ m hm]
    exact dvd_sub (dvd_add (dvd_add (dvd_add (dvd_refl _) (dvd_pow_self _ hm0)) TT_dvd_VV)
      (dvd_pow TT_dvd_VV hm0)) (dvd_pow ih hm0)

lemma GG_dvd2 (m : ℕ) (hm : 2 ≤ m) (k : ℕ) : TT ^ 2 ∣ GG m (k + 1) - (TT + VV) := by
  rw [GG_succ m hm]
  have e : TT + TT ^ m + VV + VV ^ m - (GG m k) ^ m - (TT + VV)
      = TT ^ m + VV ^ m - (GG m k) ^ m := by ring
  rw [e]
  have h2m : TT ^ 2 ∣ TT ^ m := pow_dvd_pow _ hm
  exact dvd_sub (dvd_add h2m (h2m.trans (pow_dvd_pow_of_dvd TT_dvd_VV m)))
    (h2m.trans (pow_dvd_pow_of_dvd (GG_dvd1 m hm k) m))

lemma GG_dvd3 (m : ℕ) (hm : 2 ≤ m) :
    TT ^ (m + 1) ∣ GG m m - (TT + VV + TT ^ m + VV ^ m - (TT + VV) ^ m) := by
  have hmm : m = (m - 2) + 1 + 1 := by omega
  have h4 := dvd_pow_aux TT (GG m (m - 2 + 1)) (TT + VV) 2 (GG_dvd1 m hm _)
    (dvd_add (dvd_refl _) TT_dvd_VV) (GG_dvd2 m hm (m - 2)) (m - 2 + 1)
  rw [← hmm] at h4
  have e2 : 2 + (m - 2 + 1) = m + 1 := by omega
  rw [e2] at h4
  have e3 : GG m m = TT + TT ^ m + VV + VV ^ m - (GG m (m - 2 + 1)) ^ m := by
    rw [← GG_succ m hm, ← hmm]
  have e : GG m m - (TT + VV + TT ^ m + VV ^ m - (TT + VV) ^ m)
      = -((GG m (m - 2 + 1)) ^ m - (TT + VV) ^ m) := by
    rw [e3]; ring
  rw [e]
  exact h4.neg_right

lemma comp_alpha (m : ℕ) (hm : 2 ≤ m) (i : ℕ) (hi : i ∈ Finset.Ico 1 m) :
    alpha (g0 m) m i = -(m.choose i : ℚ) := by
  rw [Finset.mem_Ico] at hi
  have hco := Polynomial.X_pow_dvd_iff.1 (GG_dvd3 m hm) m (by omega)
  rw [Polynomial.coeff_sub, sub_eq_zero] at hco
  have hal := coeff_th 1 (law (g0 m) m) (Finsupp.single 0 i + Finsupp.single 1 (m - i))
  have s0 : (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (m - i) : Fin 2 →₀ ℕ) 0 = i := by
    simp
  have s1 : (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 (m - i) : Fin 2 →₀ ℕ) 1
      = m - i := by simp
  rw [s0, s1] at hal
  have e5 : i + 1 * (m - i) = m := by omega
  rw [e5] at hal
  unfold alpha
  rw [← hal, law_eq]
  have hGm : th 1 (it (g0 m) m m) = GG m m := rfl
  rw [hGm, hco]
  have eTV : TT + VV = Polynomial.C (1 + Polynomial.X) * Polynomial.X := by
    simp only [TT, VV, map_add, map_one]
    ring
  have eVm : VV ^ m = Polynomial.C (Polynomial.X ^ m) * Polynomial.X ^ m := by
    simp only [VV, mul_pow, map_pow]
  have eTVm : (TT + VV) ^ m = Polynomial.C ((1 + Polynomial.X) ^ m) * Polynomial.X ^ m := by
    rw [eTV, mul_pow, map_pow]
  rw [eTVm, eVm]
  simp only [TT, VV]
  have h1m : ¬ (1 = m) := by omega
  have h0 : ¬ (m - i = 0) := by omega
  have hmi : ¬ (m - i = m) := by omega
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_X]
  simp [Polynomial.coeff_one_add_X_pow, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  rw [if_neg h1m, if_neg h1m, if_neg h0, if_neg hmi, Nat.choose_symm (by omega)]
  simp

end OMA.Aux514984

open OMA.S_mo_514984 OMA.Aux514984

theorem OMA.solution : type_of% @OMA.S_mo_514984.main := by
  intro m hm b hb hprime
  constructor
  · intro h
    by_contra hnp
    have h1 := h (g0 m)
    rw [← key (g0 m) m hm, comp_alpha m hm 1 (by rw [Finset.mem_Ico]; omega)] at h1
    have h2 : ∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * alpha (g0 m) m i = -(divisor m : ℚ) := by
      have h3 : ∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * alpha (g0 m) m i
          = -∑ i ∈ Finset.Ico 1 m, (b i : ℚ) * (m.choose i : ℚ) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [comp_alpha m hm i hi]
        ring
      rw [h3]
      have h4 := congrArg (fun z : ℤ => (z : ℚ)) hb
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h4
      rw [h4]
    rw [h2, Nat.choose_one_right] at h1
    have h5 : (m : ℚ) = (divisor m : ℚ) := by linarith
    exact divisor_composite hm hnp (Nat.cast_injective h5).symm
  · intro hp g
    have hb1 : b 1 = 1 := by
      have h1 : ∑ i ∈ Finset.Ico 1 m, b i * (m.choose i : ℤ) = b 1 * (m : ℤ) := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro i hi hi1
          rw [hprime hp i hi hi1, zero_mul]
        · intro h
          exfalso
          apply h
          rw [Finset.mem_Ico]
          omega
      rw [h1, divisor_prime hp] at hb
      have hm0 : (m : ℤ) ≠ 0 := by
        have : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
        exact ne_of_gt this
      exact mul_right_cancel₀ hm0 (by rw [hb, one_mul])
    rw [Finset.sum_eq_single 1]
    · rw [hb1, ← key g m hm]
      simp
    · intro i hi hi1
      rw [hprime hp i hi hi1]
      simp
    · intro h
      exfalso
      apply h
      rw [Finset.mem_Ico]
      omega
