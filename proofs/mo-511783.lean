import OMAStatements.S_mo_511783

/-!
# Proof of Zink's exact sequence and its reduction to nilpotent `ℚ`-algebras

We prove `OMA.S_mo_511783.main` in four self-contained parts:
1. **Artin–Hasse integrality over `ℤ_{(p)}`**: We prove `qChoose q k ∈ ZLoc p` for all
   `q ∈ ZLoc p`, express the logarithmic derivative of the Möbius product
   `∏_{1 ≤ d ≤ n, p ∤ d} (1 - X^d)^{-μ(d)/d}` via `ArithmeticFunction.moebius_mul_coe_zeta`,
   and match Taylor coefficients against `E_p(X)` by strong induction.
2. **Weighted homogeneity and `V - 1` pullback**: Using `MvPolynomial.IsWeightedHomogeneous`
   for `wittAdd`, `wittSub`, `wittNeg`, and `xInTermsOfW`, we prove subgroup closure of `Ŵ(N)`
   and isolate the leading term `X(0, n) - X(1, n)` of `wittSub p n`, giving unconditional
   injectivity of `V - 1` and coordinatewise pullback of `V y - y = map ι x` into any subideal.
3. **Exactness over `ℚ`-algebras**: On nilpotent ideals of `ℚ`-algebras, truncated `exp`/`log`
   expresses `hex(x) = qExp (∑_n p^{-n} ghost_n(x))`, yielding multiplicativity, middle
   exactness (via telescoping partial ghost sums and `WittVector.ghostEquiv`), and surjectivity.
4. **Functorial reduction to `ℚ`-algebras**: Every nilpotent ideal `N ◁ R` is a quotient of
   `I_P ◁ P = ZLoc[N]/(aug)^r ↪ Q = ℚ[N]/(aug)^r`. Exactness descends along `ι : P ↪ Q` to both
   `I_P` and `K = I_P ⊓ ker φ` (with surjectivity by downward induction on powers of `J` via
   `teichmuller`), and along `φ : I_P ↠ N` via the 3×3 / Snake Lemma chase.
-/

namespace OMA.P_mo_511783

noncomputable section

open OMA.S_mo_511783
open scoped BigOperators Classical

universe u

/-! ### Section 1: `ZLoc p` and integrality of the Artin–Hasse exponential -/

private lemma ratToZLoc_coe {p : ℕ} {q : ℚ} (hq : q ∈ ZLoc p) :
    ((ratToZLoc p q : ZLoc p) : ℚ) = q := by
  have h : Nat.Coprime q.den p := hq
  unfold ratToZLoc
  rw [dif_pos h]

private lemma div_mem_ZLoc {p : ℕ} (hp : p.Prime) (u : ℤ) {v : ℕ} (hv : Nat.Coprime v p) :
    ((u : ℚ) / (v : ℚ)) ∈ ZLoc p := by
  have hv0 : v ≠ 0 := by
    intro h0; subst h0
    have := hv.gcd_eq_one
    simp at this
    exact hp.ne_one this
  set q : ℚ := (u : ℚ) / (v : ℚ)
  have hmul : (q.num : ℚ) * (v : ℚ) = (u : ℚ) * (q.den : ℚ) := by
    have hq := q.num_div_den
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hvn : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv0
    have : (q.num : ℚ) / (q.den : ℚ) = (u : ℚ) / (v : ℚ) := hq
    field_simp [hd, hvn] at this
    linarith
  have hmulZ : q.num * (v : ℤ) = u * (q.den : ℤ) := by exact_mod_cast hmul
  have hdvdZ : (q.den : ℤ) ∣ q.num * (v : ℤ) := ⟨u, by linarith⟩
  have hdvdN : q.den ∣ q.num.natAbs * v := by
    have := Int.natAbs_dvd_natAbs.mpr hdvdZ
    simpa [Int.natAbs_mul] using this
  have hcop : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
  have hdvd : q.den ∣ v := hcop.dvd_of_dvd_mul_left hdvdN
  exact hv.coprime_dvd_left hdvd

private def qChoose (q : ℚ) (k : ℕ) : ℚ :=
  (∏ j ∈ Finset.range k, (q - (j : ℚ))) / (k.factorial : ℚ)

private lemma qChoose_zero (q : ℚ) : qChoose q 0 = 1 := by
  simp [qChoose]

private lemma qChoose_succ (q : ℚ) (k : ℕ) :
    (k + 1 : ℚ) * qChoose q (k + 1) = (q - (k : ℚ)) * qChoose q k := by
  unfold qChoose
  rw [Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk1 : (k + 1 : ℚ) ≠ 0 := by positivity
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk1, hkf]

private lemma qChoose_mem_ZLoc {p : ℕ} [hp : Fact p.Prime] {q : ℚ} (hq : q ∈ ZLoc p) (k : ℕ) :
    qChoose q k ∈ ZLoc p := by
  have hv : Nat.Coprime q.den p := hq
  have hv0 : q.den ≠ 0 := q.den_nz
  let u : ℤ := q.num
  let v : ℕ := q.den
  have hqeq : q = (u : ℚ) / (v : ℚ) := q.num_div_den.symm
  have hprod : ∏ j ∈ Finset.range k, (q - (j : ℚ)) =
      ((∏ j ∈ Finset.range k, (u - (j : ℤ) * (v : ℤ)) : ℤ) : ℚ) / ((v ^ k : ℕ) : ℚ) := by
    have hvn : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv0
    have h1 : ∀ j : ℕ, q - (j : ℚ) = (((u - (j : ℤ) * (v : ℤ)) : ℤ) : ℚ) / (v : ℚ) := by
      intro j
      rw [hqeq]
      push_cast
      field_simp [hvn]
    simp_rw [h1, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    push_cast
    rfl
  let e : ℕ := padicValNat p k.factorial
  have hpe_dvd : p ^ e ∣ k.factorial := pow_padicValNat_dvd
  let M' : ℕ := k.factorial / p ^ e
  have hfac_eq : k.factorial = p ^ e * M' := (Nat.mul_div_cancel' hpe_dvd).symm
  have hM'_cop : Nat.Coprime M' p := by
    rw [Nat.coprime_comm]
    refine hp.out.coprime_iff_not_dvd.mpr fun hpm => ?_
    have hpe1 : p ^ (e + 1) ∣ k.factorial := by
      rw [hfac_eq, pow_succ]
      exact mul_dvd_mul_left (p ^ e) hpm
    have hle := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).mp hpe1
    omega
  have hv_cop_pe : Nat.Coprime v (p ^ e) := hv.pow_right e
  have hbez := Nat.gcd_eq_gcd_ab v (p ^ e)
  rw [hv_cop_pe.gcd_eq_one] at hbez
  let a : ℤ := Nat.gcdA v (p ^ e)
  have hpe_pos : 0 < p ^ e := pow_pos hp.out.pos e
  have hpeZ_pos : (0 : ℤ) < ((p ^ e : ℕ) : ℤ) := by exact_mod_cast hpe_pos
  let rem : ℤ := (u * a) % ((p ^ e : ℕ) : ℤ)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg (u * a) (ne_of_gt hpeZ_pos)
  let m : ℕ := k * p ^ e + rem.toNat
  have hkm : k ≤ m := by
    have : k ≤ k * p ^ e := Nat.le_mul_of_pos_right k hpe_pos
    omega
  have hm_mod : ((m : ℤ) : ZMod (p ^ e)) = ((u * a : ℤ) : ZMod (p ^ e)) := by
    have hmZ : (m : ℤ) = (k : ℤ) * ((p ^ e : ℕ) : ℤ) + rem := by
      dsimp only [m]
      rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg hrem_nn]
    rw [hmZ]
    have h1 : ((u * a : ℤ) : ZMod (p ^ e)) = (rem : ZMod (p ^ e)) := by
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      dsimp only [rem]
      exact ⟨-(u * a / ((p ^ e : ℕ) : ℤ)), by
        have := Int.mul_ediv_add_emod (u * a) ((p ^ e : ℕ) : ℤ)
        linarith⟩
    rw [h1, Int.cast_add, Int.cast_mul]
    have hpe0 : (((p ^ e : ℕ) : ℤ) : ZMod (p ^ e)) = 0 := by
      rw [Int.cast_natCast, ZMod.natCast_self]
    rw [hpe0, mul_zero, zero_add]
  have huv_mod : ((u : ℤ) : ZMod (p ^ e)) =
      ((m : ℤ) : ZMod (p ^ e)) * ((v : ℤ) : ZMod (p ^ e)) := by
    rw [hm_mod]
    have hva : ((v : ℤ) : ZMod (p ^ e)) * (a : ZMod (p ^ e)) = 1 := by
      have h1 : (((v : ℤ) * a + ((p ^ e : ℕ) : ℤ) * Nat.gcdB v (p ^ e) : ℤ) :
          ZMod (p ^ e)) = 1 := by
        dsimp only [a]
        rw [← hbez]
        simp
      have hpe0 : (((p ^ e : ℕ) : ℤ) : ZMod (p ^ e)) = 0 := by
        rw [Int.cast_natCast, ZMod.natCast_self]
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, hpe0, zero_mul, add_zero] at h1
      exact h1
    calc ((u : ℤ) : ZMod (p ^ e)) = ((u : ℤ) : ZMod (p ^ e)) * 1 := (mul_one _).symm
      _ = ((u : ℤ) : ZMod (p ^ e)) * (((v : ℤ) : ZMod (p ^ e)) * (a : ZMod (p ^ e))) := by rw [hva]
      _ = ((u * a : ℤ) : ZMod (p ^ e)) * ((v : ℤ) : ZMod (p ^ e)) := by push_cast; ring
  have hpe_dvd_prod : ((p ^ e : ℕ) : ℤ) ∣ ∏ j ∈ Finset.range k, (u - (j : ℤ) * (v : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [Int.cast_prod]
    have hterm : ∀ j ∈ Finset.range k,
        ((u - (j : ℤ) * (v : ℤ) : ℤ) : ZMod (p ^ e)) =
          (((m - j : ℕ) : ℤ) : ZMod (p ^ e)) * ((v : ℤ) : ZMod (p ^ e)) := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hjm : j ≤ m := le_trans (le_of_lt hjk) hkm
      push_cast [Nat.cast_sub hjm]
      rw [huv_mod]
      simp only [Int.cast_natCast]
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← Int.cast_prod]
    have hdesc : (∏ j ∈ Finset.range k, ((m - j : ℕ) : ℤ)) = ((m.descFactorial k : ℕ) : ℤ) := by
      rw [Nat.descFactorial_eq_prod_range]
      push_cast; rfl
    rw [hdesc, Nat.descFactorial_eq_factorial_mul_choose]
    have hzero : (((k.factorial * m.choose k : ℕ) : ℤ) : ZMod (p ^ e)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast dvd_mul_of_dvd_left hpe_dvd (m.choose k)
    rw [hzero, zero_mul]
  rcases hpe_dvd_prod with ⟨C, hC⟩
  have hqC : qChoose q k = (C : ℚ) / (((v ^ k * M' : ℕ) : ℚ)) := by
    unfold qChoose
    rw [hprod, hC, hfac_eq]
    have hpeQ : (p : ℚ) ^ e ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hvkQ : (v : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hv0)
    have hM'Q : (M' : ℚ) ≠ 0 := by
      intro h0
      have hM'0 : M' = 0 := Nat.cast_eq_zero.mp h0
      rw [hM'0, mul_zero] at hfac_eq
      exact Nat.factorial_ne_zero k hfac_eq
    push_cast
    field_simp [hpeQ, hvkQ, hM'Q]
  rw [hqC]
  exact div_mem_ZLoc hp.out C ((hv.pow_left k).mul_left hM'_cop)

private lemma artinHasseLogPoly_coeff {p N d : ℕ} (hp : 2 ≤ p) :
    (artinHasseLogPoly p N).coeff d =
      if ∃ m ≤ N, d = p ^ m then (1 : ℚ) / (d : ℚ) else 0 := by
  unfold artinHasseLogPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hex : ∃ m ≤ N, d = p ^ m
  · rcases hex with ⟨m, hmN, rfl⟩
    rw [if_pos ⟨m, hmN, rfl⟩]
    rw [Finset.sum_eq_single m]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro m' _ hne
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hne' : p ^ m ≠ p ^ m' := fun heq =>
        hne ((Nat.pow_right_injective hp) heq).symm
      rw [if_neg hne', mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmN)) hnot
  · rw [if_neg hex]
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hne : d ≠ p ^ m := fun heq =>
      hex ⟨m, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm), heq⟩
    rw [if_neg hne, mul_zero]

private lemma artinHasseLogPoly_coeff_zero {p N : ℕ} (hp : 2 ≤ p) :
    (artinHasseLogPoly p N).coeff 0 = 0 := by
  rw [artinHasseLogPoly_coeff hp]
  rw [if_neg]
  rintro ⟨m, _, hm⟩
  have : 0 < p ^ m := pow_pos (by omega) m
  omega

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {f : Polynomial R}
    (hf0 : f.coeff 0 = 0) {k n : ℕ} (hnk : n < k) : (f ^ k).coeff n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases hb : ab.2 = 0
    · rw [hb, hf0, mul_zero]
    · have ha : ab.1 < k := by omega
      rw [ih ha, zero_mul]

private lemma coeff_pow_eq_of_coeff_eq {R : Type*} [CommRing R] {f g : Polynomial R}
    {N : ℕ} (hfg : ∀ d ≤ N, f.coeff d = g.coeff d) (k : ℕ) :
    ∀ d ≤ N, (f ^ k).coeff d = (g ^ k).coeff d := by
  induction k with
  | zero => intro d _; simp
  | succ k ih =>
    intro d hd
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rw [ih ab.1 (by omega), hfg ab.2 (by omega)]

private lemma artinHasseCoeff_eq_of_le {p n N : ℕ} (hp : 2 ≤ p) (hn : n ≤ N) :
    artinHasseCoeff p n =
      (∑ k ∈ Finset.range (N + 1),
        Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) * (artinHasseLogPoly p N) ^ k).coeff n := by
  unfold artinHasseCoeff
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  have hlog : ∀ d ≤ n, (artinHasseLogPoly p n).coeff d = (artinHasseLogPoly p N).coeff d := by
    intro d hd
    rw [artinHasseLogPoly_coeff hp, artinHasseLogPoly_coeff hp]
    congr 1
    refine propext ⟨fun ⟨m, hm, heq⟩ => ⟨m, le_trans hm hn, heq⟩, fun ⟨m, _, heq⟩ => ?_⟩
    have hmle : m ≤ p ^ m := Nat.le_of_lt (Nat.lt_pow_self (by omega))
    exact ⟨m, by omega, heq⟩
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, coeff_pow_eq_of_coeff_eq hlog k n le_rfl]
  · intro k hk hnot
    simp only [Finset.mem_range] at hk hnot
    have h0 := coeff_pow_eq_zero_of_lt (artinHasseLogPoly_coeff_zero (N := N) hp)
      (k := k) (n := n) (by omega)
    rw [Polynomial.coeff_C_mul, h0, mul_zero]

private lemma artinHasseCoeff_zero {p : ℕ} : artinHasseCoeff p 0 = 1 := by
  simp [artinHasseCoeff]

private lemma artinHasseCoeff_one {p : ℕ} (hp : 2 ≤ p) : artinHasseCoeff p 1 = 1 := by
  simp only [artinHasseCoeff, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one,
    map_one, mul_one, one_mul, Polynomial.coeff_add, Polynomial.coeff_one,
    show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, zero_add]
  rw [artinHasseLogPoly_coeff hp, if_pos ⟨0, by omega, by simp⟩]
  norm_num

private def artinHasseSeries (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (artinHasseCoeff p)

private def ahLogDerivSeries (p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if ∃ m : ℕ, n = p ^ m then (1 : ℚ) else 0

private lemma artinHasseLogPoly_deriv_mul_X_coeff {p N n : ℕ} (hp : 2 ≤ p) (hn : n ≤ N) :
    (Polynomial.X * Polynomial.derivative (artinHasseLogPoly p N)).coeff n =
      if ∃ m : ℕ, n = p ^ m then (1 : ℚ) else 0 := by
  unfold artinHasseLogPoly
  rw [map_sum, Finset.mul_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ Finset.range (N + 1),
      (Polynomial.X * Polynomial.derivative
        (Polynomial.C ((1 : ℚ) / (p : ℚ) ^ m) * Polynomial.X ^ (p ^ m))).coeff n =
        if n = p ^ m then (1 : ℚ) else 0 := by
    intro m _
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    have hpm : 1 ≤ p ^ m := Nat.one_le_pow m p (by omega)
    have hpmQ : ((p : ℚ) ^ m) ≠ 0 := pow_ne_zero m (by positivity)
    have hpoly : Polynomial.X * (Polynomial.C ((1 : ℚ) / (p : ℚ) ^ m) *
        (Polynomial.C ((p ^ m : ℕ) : ℚ) * Polynomial.X ^ (p ^ m - 1))) =
        Polynomial.X ^ (p ^ m) := by
      have hC : Polynomial.C ((1 : ℚ) / (p : ℚ) ^ m) * Polynomial.C ((p ^ m : ℕ) : ℚ) = 1 := by
        rw [← map_mul, Nat.cast_pow, one_div_mul_cancel hpmQ, map_one]
      calc Polynomial.X * (Polynomial.C ((1 : ℚ) / (p : ℚ) ^ m) *
              (Polynomial.C ((p ^ m : ℕ) : ℚ) * Polynomial.X ^ (p ^ m - 1)))
          = (Polynomial.C ((1 : ℚ) / (p : ℚ) ^ m) * Polynomial.C ((p ^ m : ℕ) : ℚ)) *
              (Polynomial.X * Polynomial.X ^ (p ^ m - 1)) := by ring
        _ = 1 * (Polynomial.X ^ (1 + (p ^ m - 1))) := by rw [hC, pow_add, pow_one]
        _ = Polynomial.X ^ (p ^ m) := by rw [one_mul, Nat.add_sub_of_le hpm]
    rw [hpoly, Polynomial.coeff_X_pow]
  rw [Finset.sum_congr rfl hterm]
  by_cases hex : ∃ m : ℕ, n = p ^ m
  · rcases hex with ⟨m, rfl⟩
    rw [if_pos (⟨m, rfl⟩ : ∃ m' : ℕ, p ^ m = p ^ m')]
    have hmN : m ≤ N := le_trans (Nat.le_of_lt (Nat.lt_pow_self (by omega))) hn
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hne
      have hne' : p ^ m ≠ p ^ m' := fun heq => hne ((Nat.pow_right_injective hp) heq).symm
      simp [hne']
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmN)) hnot
  · rw [if_neg hex]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hne : n ≠ p ^ m := fun h => hex ⟨m, h⟩
    simp [hne]

private lemma artinHasseSeries_deriv_eq {p : ℕ} (hp : 2 ≤ p) :
    PowerSeries.X * PowerSeries.derivative ℚ (artinHasseSeries p) =
      ahLogDerivSeries p * artinHasseSeries p := by
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
    simp only [ahLogDerivSeries, PowerSeries.coeff_mk]
    rw [if_neg, zero_mul]
    rintro ⟨m, hm⟩
    have : 0 < p ^ m := pow_pos (by omega) m
    omega
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    let N : ℕ := n + 1
    let L : Polynomial ℚ := artinHasseLogPoly p N
    let P : Polynomial ℚ := ∑ k ∈ Finset.range (N + 1),
      Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) * L ^ k
    have hP_coeff : ∀ d ≤ N, P.coeff d = artinHasseCoeff p d := fun d hd =>
      (artinHasseCoeff_eq_of_le hp hd).symm
    have hLHS : PowerSeries.coeff (n + 1) (artinHasseSeries p) * ((n : ℚ) + 1) =
        (Polynomial.X * Polynomial.derivative P).coeff (n + 1) := by
      simp only [artinHasseSeries, PowerSeries.coeff_mk, ← hP_coeff (n + 1) le_rfl]
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    rw [hLHS]
    have hdP : Polynomial.derivative P =
        Polynomial.derivative L *
          (∑ k ∈ Finset.range N, Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) * L ^ k) := by
      dsimp only [P]
      rw [map_sum, Finset.sum_range_succ']
      simp only [pow_zero, mul_one, Polynomial.derivative_C, add_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow]
      have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hC : Polynomial.C ((1 : ℚ) / ((k + 1).factorial : ℚ)) *
          Polynomial.C ((k + 1 : ℕ) : ℚ) = Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) := by
        rw [← map_mul, Nat.factorial_succ, Nat.cast_mul]
        congr 1
        field_simp [hk1, hkf]
      calc Polynomial.C ((1 : ℚ) / ((k + 1).factorial : ℚ)) *
              (↑(k + 1) * L ^ k * Polynomial.derivative L)
          = Polynomial.derivative L *
              ((Polynomial.C ((1 : ℚ) / ((k + 1).factorial : ℚ)) *
                Polynomial.C ((k + 1 : ℕ) : ℚ)) * L ^ k) := by
            rw [Polynomial.C_eq_natCast]; ring
        _ = Polynomial.derivative L * (Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) * L ^ k) := by
            rw [hC]
    have hP_sub : ∀ d ≤ n,
        (∑ k ∈ Finset.range N, Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) * L ^ k).coeff d =
          P.coeff d := by
      intro d hd
      conv_rhs => dsimp only [P]; rw [Finset.sum_range_succ]
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul,
        coeff_pow_eq_zero_of_lt (artinHasseLogPoly_coeff_zero hp) (by omega), mul_zero, add_zero]
    have hXmul : Polynomial.X * Polynomial.derivative P =
        (Polynomial.X * Polynomial.derivative L) *
          (∑ k ∈ Finset.range N, Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) * L ^ k) := by
      rw [hdP, mul_assoc]
    rw [hXmul, Polynomial.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_cases ha0 : ab.1 = 0
    · rw [ha0, Polynomial.coeff_X_mul_zero, zero_mul]
      simp only [ahLogDerivSeries, PowerSeries.coeff_mk]
      rw [if_neg, zero_mul]
      rintro ⟨m, hm⟩
      have : 0 < p ^ m := pow_pos (by omega) m
      omega
    · have hb : ab.2 ≤ n := by omega
      have ha : ab.1 ≤ N := by omega
      rw [artinHasseLogPoly_deriv_mul_X_coeff hp ha, hP_sub ab.2 hb, hP_coeff ab.2 (by omega)]
      simp [ahLogDerivSeries, artinHasseSeries]

private def mobFactor (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if d ∣ n then
      qChoose (-(ArithmeticFunction.moebius d : ℚ) / (d : ℚ)) (n / d) * (-1 : ℚ) ^ (n / d)
    else 0

private def mobLogDeriv (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if n ≠ 0 ∧ d ∣ n then (ArithmeticFunction.moebius d : ℚ) else 0

private lemma mobFactor_coeff_mem_ZLoc {p d : ℕ} [hp : Fact p.Prime]
    (hpd : ¬ p ∣ d) (n : ℕ) :
    PowerSeries.coeff n (mobFactor d) ∈ ZLoc p := by
  simp only [mobFactor, PowerSeries.coeff_mk]
  split_ifs
  · have hcop : Nat.Coprime d p := (hp.out.coprime_iff_not_dvd.mpr hpd).symm
    have hq : -(ArithmeticFunction.moebius d : ℚ) / (d : ℚ) ∈ ZLoc p := by
      have := div_mem_ZLoc hp.out (-ArithmeticFunction.moebius d) hcop
      simpa using this
    exact (ZLoc p).mul_mem (qChoose_mem_ZLoc hq (n / d))
      ((ZLoc p).pow_mem ((ZLoc p).neg_mem (ZLoc p).one_mem) (n / d))
  · exact (ZLoc p).zero_mem

private lemma coeff_one_sub_X_pow_mul (d : ℕ) (g : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X ^ d) * g) =
      PowerSeries.coeff n g - if d ≤ n then PowerSeries.coeff (n - d) g else 0 := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']

private lemma eq_zero_of_one_sub_X_pow_mul_eq_zero {d : ℕ} (hd : 1 ≤ d) {g : PowerSeries ℚ}
    (h : (1 - PowerSeries.X ^ d) * g = 0) : g = 0 := by
  ext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h0 : PowerSeries.coeff n ((1 - PowerSeries.X ^ d) * g) = 0 := by rw [h]; simp
    rw [coeff_one_sub_X_pow_mul] at h0
    split_ifs at h0 with hdn
    · have hlt : n - d < n := by omega
      rw [ih (n - d) hlt, map_zero, sub_zero] at h0
      simpa using h0
    · simpa using h0

private lemma mobFactor_deriv_eq {d : ℕ} (hd : 1 ≤ d) :
    PowerSeries.X * PowerSeries.derivative ℚ (mobFactor d) =
      mobLogDeriv d * mobFactor d := by
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let q : ℚ := -(ArithmeticFunction.moebius d : ℚ) / (d : ℚ)
  have h1 : (1 - PowerSeries.X ^ d) * (PowerSeries.X * PowerSeries.derivative ℚ (mobFactor d)) =
      PowerSeries.C (ArithmeticFunction.moebius d : ℚ) * PowerSeries.X ^ d * mobFactor d := by
    ext n
    rw [coeff_one_sub_X_pow_mul, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    have hXd : ∀ m : ℕ,
        PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative ℚ (mobFactor d)) =
          (m : ℚ) * PowerSeries.coeff m (mobFactor d) := by
      intro m
      cases m with
      | zero => rw [PowerSeries.coeff_zero_X_mul]; simp
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
        push_cast; ring
    rw [hXd n]
    split_ifs with hdn
    · rw [hXd (n - d)]
      simp only [mobFactor, PowerSeries.coeff_mk]
      have hdvd_iff : d ∣ n ↔ d ∣ n - d := by
        constructor
        · intro h; exact (Nat.dvd_sub_iff_right hdn h).mpr (dvd_refl d)
        · intro h
          have : n = (n - d) + d := (Nat.sub_add_cancel hdn).symm
          rw [this]
          exact dvd_add h (dvd_refl d)
      by_cases hdiv : d ∣ n
      · have hdiv' : d ∣ n - d := hdvd_iff.mp hdiv
        rw [if_pos hdiv, if_pos hdiv']
        let j : ℕ := (n - d) / d
        have hnd : n - d = d * j := (Nat.mul_div_cancel' hdiv').symm
        have hn_eq : n = d * (j + 1) := by
          have : n = (n - d) + d := (Nat.sub_add_cancel hdn).symm
          rw [this, hnd]; ring
        have hdiv_eq : n / d = j + 1 := by
          rw [hn_eq, Nat.mul_div_cancel_left (j + 1) (by omega)]
        rw [hdiv_eq]
        change (n : ℚ) * (qChoose q (j + 1) * (-1 : ℚ) ^ (j + 1)) -
            ((n - d : ℕ) : ℚ) * (qChoose q j * (-1 : ℚ) ^ j) =
            (ArithmeticFunction.moebius d : ℚ) * (qChoose q j * (-1 : ℚ) ^ j)
        rw [hnd, hn_eq]
        push_cast
        have hstep := qChoose_succ q j
        have hqd : q * (d : ℚ) = -(ArithmeticFunction.moebius d : ℚ) := by
          dsimp only [q]; field_simp [hdQ]
        have hpow : (-1 : ℚ) ^ (j + 1) = -((-1 : ℚ) ^ j) := by rw [pow_succ]; ring
        rw [hpow]
        calc (d : ℚ) * ((j : ℚ) + 1) * (qChoose q (j + 1) * -((-1 : ℚ) ^ j)) -
                (d : ℚ) * (j : ℚ) * (qChoose q j * (-1 : ℚ) ^ j)
            = -(d : ℚ) * (((j : ℚ) + 1) * qChoose q (j + 1) + (j : ℚ) * qChoose q j) *
                (-1 : ℚ) ^ j := by ring
          _ = -(d : ℚ) * ((q - (j : ℚ)) * qChoose q j + (j : ℚ) * qChoose q j) *
                (-1 : ℚ) ^ j := by rw [hstep]
          _ = -(q * (d : ℚ)) * (qChoose q j * (-1 : ℚ) ^ j) := by ring
          _ = (ArithmeticFunction.moebius d : ℚ) * (qChoose q j * (-1 : ℚ) ^ j) := by
                rw [hqd, neg_neg]
      · have hdiv' : ¬ d ∣ n - d := fun h => hdiv (hdvd_iff.mpr h)
        rw [if_neg hdiv, if_neg hdiv']; ring
    · simp only [mobFactor, PowerSeries.coeff_mk, sub_zero, mul_zero]
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hndiv : ¬ d ∣ n := fun h => hdn (Nat.le_of_dvd (by omega) h)
        rw [if_neg hndiv, mul_zero]
  have h2 : (1 - PowerSeries.X ^ d) * mobLogDeriv d =
      PowerSeries.C (ArithmeticFunction.moebius d : ℚ) * PowerSeries.X ^ d := by
    ext n
    rw [coeff_one_sub_X_pow_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    simp only [mobLogDeriv, PowerSeries.coeff_mk]
    by_cases hnd : n = d
    · rw [hnd]
      have hd0 : d ≠ 0 := by omega
      simp [hd0]
    · rw [if_neg hnd, mul_zero]
      by_cases hdn : d ≤ n
      · rw [if_pos hdn]
        have hn0 : n ≠ 0 := by omega
        have hnd0 : n - d ≠ 0 := by omega
        have hdvd_iff : d ∣ n ↔ d ∣ n - d := by
          constructor
          · intro h; exact (Nat.dvd_sub_iff_right hdn h).mpr (dvd_refl d)
          · intro h
            have : n = (n - d) + d := (Nat.sub_add_cancel hdn).symm
            rw [this]
            exact dvd_add h (dvd_refl d)
        by_cases hdiv : d ∣ n
        · simp [hn0, hnd0, hdiv, hdvd_iff.mp hdiv]
        · have hdiv' : ¬ d ∣ n - d := fun h => hdiv (hdvd_iff.mpr h)
          simp [hdiv, hdiv']
      · rw [if_neg hdn, sub_zero]
        by_cases hn0 : n = 0
        · simp [hn0]
        · have hndiv : ¬ d ∣ n := fun h => hdn (Nat.le_of_dvd (by omega) h)
          simp [hndiv]
  have hdiff : (1 - PowerSeries.X ^ d) *
      (PowerSeries.X * PowerSeries.derivative ℚ (mobFactor d) -
        mobLogDeriv d * mobFactor d) = 0 := by
    rw [mul_sub, h1, ← mul_assoc, h2, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_one_sub_X_pow_mul_eq_zero hd hdiff)

private lemma logDeriv_finset_prod {ι : Type*} (s : Finset ι) (f g : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, PowerSeries.X * PowerSeries.derivative ℚ (f i) = g i * f i) :
    PowerSeries.X * PowerSeries.derivative ℚ (∏ i ∈ s, f i) =
      (∑ i ∈ s, g i) * ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hmul : PowerSeries.derivative ℚ (f a * ∏ i ∈ s, f i) =
        f a * PowerSeries.derivative ℚ (∏ i ∈ s, f i) +
          (∏ i ∈ s, f i) * PowerSeries.derivative ℚ (f a) := by
      have hL := (PowerSeries.derivative ℚ).leibniz (f a) (∏ i ∈ s, f i)
      simp only [smul_eq_mul] at hL
      exact hL
    rw [hmul, mul_add]
    have ha_eq := h a (Finset.mem_insert_self a s)
    have hs_eq := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    calc PowerSeries.X * (f a * PowerSeries.derivative ℚ (∏ i ∈ s, f i)) +
            PowerSeries.X * ((∏ i ∈ s, f i) * PowerSeries.derivative ℚ (f a))
        = f a * (PowerSeries.X * PowerSeries.derivative ℚ (∏ i ∈ s, f i)) +
            (∏ i ∈ s, f i) * (PowerSeries.X * PowerSeries.derivative ℚ (f a)) := by ring
      _ = f a * ((∑ i ∈ s, g i) * ∏ i ∈ s, f i) + (∏ i ∈ s, f i) * (g a * f a) := by
            rw [hs_eq, ha_eq]
      _ = (g a + ∑ i ∈ s, g i) * (f a * ∏ i ∈ s, f i) := by ring

private lemma coeff_mem_ZLoc_mul {p : ℕ} {f g : PowerSeries ℚ}
    (hf : ∀ n, PowerSeries.coeff n f ∈ ZLoc p)
    (hg : ∀ n, PowerSeries.coeff n g ∈ ZLoc p) (n : ℕ) :
    PowerSeries.coeff n (f * g) ∈ ZLoc p := by
  rw [PowerSeries.coeff_mul]
  exact (ZLoc p).sum_mem fun ab _ => (ZLoc p).mul_mem (hf ab.1) (hg ab.2)

private lemma coeff_mem_ZLoc_prod {p : ℕ} {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, ∀ n, PowerSeries.coeff n (f i) ∈ ZLoc p) :
    ∀ n, PowerSeries.coeff n (∏ i ∈ s, f i) ∈ ZLoc p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs
    · exact (ZLoc p).one_mem
    · exact (ZLoc p).zero_mem
  | insert a s ha ih =>
    intro n
    rw [Finset.prod_insert ha]
    exact coeff_mem_ZLoc_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) n

private lemma sum_moebius_coprime_divisors {p k N : ℕ} [hp : Fact p.Prime]
    (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ p ∣ d),
      if d ∣ k then (ArithmeticFunction.moebius d : ℚ) else 0) =
      if ∃ m : ℕ, k = p ^ m then (1 : ℚ) else 0 := by
  let e : ℕ := padicValNat p k
  let u : ℕ := k / p ^ e
  have hpe_dvd : p ^ e ∣ k := pow_padicValNat_dvd
  have hk_eq : k = p ^ e * u := (Nat.mul_div_cancel' hpe_dvd).symm
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hk_eq; omega
  have hpu : ¬ p ∣ u := by
    intro hdiv
    have hpe1 : p ^ (e + 1) ∣ k := by
      rw [hk_eq, pow_succ]
      exact mul_dvd_mul_left (p ^ e) hdiv
    have hle := (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp hpe1
    omega
  have hfilter : ((Finset.Icc 1 N).filter (fun d => ¬ p ∣ d)).filter (fun d => d ∣ k) =
      u.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨_, _⟩, hpd⟩, hdk⟩
      have hcop : Nat.Coprime d (p ^ e) :=
        ((hp.out.coprime_iff_not_dvd.mpr hpd).symm).pow_right e
      rw [hk_eq] at hdk
      exact ⟨hcop.dvd_of_dvd_mul_left hdk, hu_ne⟩
    · rintro ⟨hdu, _⟩
      have hu_pos : 0 < u := Nat.pos_of_ne_zero hu_ne
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdu hu_pos
      have hdk : d ∣ k := by rw [hk_eq]; exact dvd_mul_of_dvd_right hdu (p ^ e)
      have hdN : d ≤ N := le_trans (Nat.le_of_dvd (by omega) hdk) hkN
      have hpd : ¬ p ∣ d := fun h => hpu (dvd_trans h hdu)
      exact ⟨⟨⟨hd1, hdN⟩, hpd⟩, hdk⟩
  rw [← Finset.sum_filter, hfilter]
  have hsumZ : (∑ d ∈ u.divisors, ArithmeticFunction.moebius d) =
      if u = 1 then (1 : ℤ) else 0 := by
    have h1 := congr_arg (fun f : ArithmeticFunction ℤ => f u)
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
    have h2 : ∑ x ∈ Nat.divisorsAntidiagonal u,
        ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2 =
        ∑ d ∈ u.divisors, ArithmeticFunction.moebius d := by
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x hx
        rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hprod, hne⟩
        exact Nat.mem_divisors.mpr ⟨⟨x.2, hprod.symm⟩, hne⟩
      · intro x1 hx1 x2 hx2 heq
        rcases Nat.mem_divisorsAntidiagonal.mp hx1 with ⟨h1, hne⟩
        rcases Nat.mem_divisorsAntidiagonal.mp hx2 with ⟨h2', _⟩
        have hx1_ne : x1.1 ≠ 0 := fun h0 => hne (by rw [h0, zero_mul] at h1; exact h1.symm)
        ext
        · exact heq
        · exact mul_left_cancel₀ hx1_ne (by rw [h1, ← h2', heq])
      · intro d hd
        rcases Nat.mem_divisors.mp hd with ⟨hdu, hne⟩
        refine ⟨(d, u / d), ?_, rfl⟩
        exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hdu, hne⟩
      · intro x hx
        rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hprod, hne⟩
        have hx2 : x.2 ≠ 0 := fun h0 => hne (by rw [h0, mul_zero] at hprod; exact hprod.symm)
        simp [ArithmeticFunction.zeta_apply, hx2]
    rw [← h2]
    exact h1
  have hcast : (∑ d ∈ u.divisors, (ArithmeticFunction.moebius d : ℚ)) =
      ((∑ d ∈ u.divisors, ArithmeticFunction.moebius d : ℤ) : ℚ) := by push_cast; rfl
  rw [hcast, hsumZ]
  have hu_iff : u = 1 ↔ ∃ m : ℕ, k = p ^ m := by
    constructor
    · intro h1; exact ⟨e, by rw [hk_eq, h1, mul_one]⟩
    · rintro ⟨m, hm⟩
      have hme : e = m := by
        dsimp only [e]; rw [hm, padicValNat.prime_pow]
      rw [hme] at hk_eq
      have hpm0 : p ^ m ≠ 0 := pow_ne_zero m hp.out.ne_zero
      exact mul_left_cancel₀ hpm0 (by rw [← hk_eq, hm, mul_one])
  by_cases hu1 : u = 1
  · rw [if_pos hu1, if_pos (hu_iff.mp hu1)]; norm_num
  · rw [if_neg hu1, if_neg (fun h => hu1 (hu_iff.mpr h))]; norm_num

private lemma artinHasseCoeff_mem_ZLoc (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    artinHasseCoeff p n ∈ ZLoc p := by
  let S : Finset ℕ := (Finset.Icc 1 n).filter (fun d => ¬ p ∣ d)
  let P : PowerSeries ℚ := ∏ d ∈ S, mobFactor d
  have hP_mem : ∀ k, PowerSeries.coeff k P ∈ ZLoc p :=
    coeff_mem_ZLoc_prod S mobFactor fun d hd => mobFactor_coeff_mem_ZLoc (Finset.mem_filter.mp hd).2
  have hP_zero : PowerSeries.coeff 0 P = 1 := by
    dsimp only [P]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
    refine Finset.prod_eq_one fun d _ => ?_
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [mobFactor, qChoose_zero]
  have hP_deriv : PowerSeries.X * PowerSeries.derivative ℚ P =
      (∑ d ∈ S, mobLogDeriv d) * P :=
    logDeriv_finset_prod S mobFactor mobLogDeriv fun d hd =>
      mobFactor_deriv_eq (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hLog_eq : ∀ k ≤ n, PowerSeries.coeff k (∑ d ∈ S, mobLogDeriv d) =
      PowerSeries.coeff k (ahLogDerivSeries p) := by
    intro k hk
    rw [map_sum]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [mobLogDeriv, ahLogDerivSeries, PowerSeries.coeff_mk, ne_eq, not_true_eq_false,
        false_and, ↓reduceIte, Finset.sum_const_zero]
      rw [if_neg]
      rintro ⟨m, hm⟩
      have : 0 < p ^ m := pow_pos hp.out.pos m
      omega
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      simp only [mobLogDeriv, ahLogDerivSeries, PowerSeries.coeff_mk, hk0, ne_eq,
        not_false_eq_true, true_and]
      exact sum_moebius_coprime_divisors hk1 hk
  have hcoeff_eq : ∀ k ≤ n, PowerSeries.coeff k (artinHasseSeries p) = PowerSeries.coeff k P := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hkn
      cases k with
      | zero =>
        rw [hP_zero]
        simpa [artinHasseSeries] using artinHasseCoeff_zero (p := p)
      | succ k =>
        have hk1Q : ((k : ℚ) + 1) ≠ 0 := by positivity
        have hLHS := congr_arg (PowerSeries.coeff (k + 1))
          (artinHasseSeries_deriv_eq hp.out.two_le)
        have hRHS := congr_arg (PowerSeries.coeff (k + 1)) hP_deriv
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at hLHS hRHS
        have hmul_eq : PowerSeries.coeff (k + 1) (ahLogDerivSeries p * artinHasseSeries p) =
            PowerSeries.coeff (k + 1) ((∑ d ∈ S, mobLogDeriv d) * P) := by
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine Finset.sum_congr rfl fun ab hab => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          by_cases ha0 : ab.1 = 0
          · rw [ha0, hLog_eq 0 (Nat.zero_le n)]
            simp only [ahLogDerivSeries, PowerSeries.coeff_mk]
            rw [if_neg, zero_mul, zero_mul]
            rintro ⟨m, hm⟩
            have : 0 < p ^ m := pow_pos hp.out.pos m
            omega
          · have hb_lt : ab.2 < k + 1 := by omega
            rw [hLog_eq ab.1 (by omega), ih ab.2 hb_lt (by omega)]
        have heq : PowerSeries.coeff (k + 1) (artinHasseSeries p) * ((k : ℚ) + 1) =
            PowerSeries.coeff (k + 1) P * ((k : ℚ) + 1) := by
          rw [hLHS, hmul_eq, ← hRHS]
        exact mul_right_cancel₀ hk1Q heq
  have := hcoeff_eq n le_rfl
  simp only [artinHasseSeries, PowerSeries.coeff_mk] at this
  rw [this]
  exact hP_mem n

/-! ### Section 2: Weighted homogeneity, `Ŵ(N)` subgroup closure, and `V - 1` pullback -/

private def wittWeight (p : ℕ) : ℕ → ℕ := fun j => p ^ j

private def wittPairWeight (p : ℕ) {idx : Type*} : idx × ℕ → ℕ := fun ij => p ^ ij.2

private lemma isWeightedHomogeneous_wittPolynomial {p : ℕ} {R : Type*} [CommRing R] (n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (wittWeight p) (wittPolynomial p R n) (p ^ n) := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hX : MvPolynomial.IsWeightedHomogeneous (wittWeight p)
      ((MvPolynomial.X i : MvPolynomial ℕ R) ^ (p ^ (n - i))) (p ^ n) := by
    have hpow := (MvPolynomial.isWeightedHomogeneous_X R (wittWeight p) i).pow (p ^ (n - i))
    have hdeg : p ^ (n - i) • wittWeight p i = p ^ n := by
      dsimp only [wittWeight, smul_eq_mul]
      rw [← pow_add, Nat.sub_add_cancel hin]
    rwa [hdeg] at hpow
  exact hX.C_mul ((p : R) ^ i)

private lemma isWeightedHomogeneous_rename_wittPolynomial {p : ℕ} {idx : Type*}
    {R : Type*} [CommRing R] (b : idx) (n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (wittPairWeight p)
      (MvPolynomial.rename (fun i : ℕ => (b, i)) (wittPolynomial p R n)) (p ^ n) := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [map_mul, MvPolynomial.rename_C, map_pow, MvPolynomial.rename_X]
  have hX : MvPolynomial.IsWeightedHomogeneous (wittPairWeight p)
      ((MvPolynomial.X (b, i) : MvPolynomial (idx × ℕ) R) ^ (p ^ (n - i))) (p ^ n) := by
    have hpow := (MvPolynomial.isWeightedHomogeneous_X R (wittPairWeight p) (b, i)).pow
      (p ^ (n - i))
    have hdeg : p ^ (n - i) • wittPairWeight p (b, i) = p ^ n := by
      dsimp only [wittPairWeight, smul_eq_mul]
      rw [← pow_add, Nat.sub_add_cancel hin]
    rwa [hdeg] at hpow
  rw [← map_pow]
  exact hX.C_mul ((p : R) ^ i)

private lemma isWeightedHomogeneous_xInTermsOfW {p : ℕ} {R : Type*} [CommRing R]
    [Invertible (p : R)] (n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (wittWeight p) (xInTermsOfW p R n) (p ^ n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [xInTermsOfW_eq]
    have hsub : MvPolynomial.IsWeightedHomogeneous (wittWeight p)
        (MvPolynomial.X n - ∑ i ∈ Finset.range n,
          MvPolynomial.C ((p : R) ^ i) * xInTermsOfW p R i ^ p ^ (n - i)) (p ^ n) := by
      refine (MvPolynomial.isWeightedHomogeneous_X R (wittWeight p) n).sub ?_
      refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
      have hin : i < n := Finset.mem_range.mp hi
      have hpow := (ih i hin).pow (p ^ (n - i))
      have hdeg : p ^ (n - i) • (p ^ i) = p ^ n := by
        dsimp only [smul_eq_mul]
        rw [← pow_add, Nat.sub_add_cancel (le_of_lt hin)]
      rw [hdeg] at hpow
      exact hpow.C_mul ((p : R) ^ i)
    have hmul := hsub.mul (MvPolynomial.isWeightedHomogeneous_C (wittWeight p) ((⅟(p : R)) ^ n))
    simpa only [add_zero] using hmul

private lemma isWeightedHomogeneous_wittStructureRat {p : ℕ} [Fact p.Prime] {idx : Type*}
    {Φ : MvPolynomial idx ℚ}
    (hΦ : ∀ n : ℕ, MvPolynomial.IsWeightedHomogeneous (wittPairWeight p)
      (MvPolynomial.bind₁ (fun b => MvPolynomial.rename (fun i => (b, i))
        (wittPolynomial p ℚ n)) Φ) (p ^ n)) (n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (wittPairWeight p)
      (wittStructureRat p Φ n) (p ^ n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [wittStructureRat_rec]
    refine MvPolynomial.IsWeightedHomogeneous.C_mul ?_ _
    refine (hΦ n).sub ?_
    refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
    have hin : i < n := Finset.mem_range.mp hi
    have hpow := (ih i hin).pow (p ^ (n - i))
    have hdeg : p ^ (n - i) • (p ^ i) = p ^ n := by
      dsimp only [smul_eq_mul]
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hin)]
    rw [hdeg] at hpow
    exact hpow.C_mul ((p : ℚ) ^ i)

private lemma isWeightedHomogeneous_of_map_intCast {σ : Type*} {w : σ → ℕ}
    {φ : MvPolynomial σ ℤ} {m : ℕ}
    (h : MvPolynomial.IsWeightedHomogeneous w (MvPolynomial.map (Int.castRingHom ℚ) φ) m) :
    MvPolynomial.IsWeightedHomogeneous w φ m := by
  intro d hd
  apply h
  rw [MvPolynomial.coeff_map]
  exact Int.cast_ne_zero.mpr hd

private lemma isWeightedHomogeneous_wittAdd (p : ℕ) [Fact p.Prime] (n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (wittPairWeight p) (WittVector.wittAdd p n) (p ^ n) := by
  refine isWeightedHomogeneous_of_map_intCast ?_
  unfold WittVector.wittAdd
  rw [map_wittStructureInt]
  refine isWeightedHomogeneous_wittStructureRat (p := p) (fun k => ?_) n
  simp only [map_add, MvPolynomial.map_X, MvPolynomial.bind₁_X_right]
  exact (isWeightedHomogeneous_rename_wittPolynomial (0 : Fin 2) k).add
    (isWeightedHomogeneous_rename_wittPolynomial (1 : Fin 2) k)

private lemma isWeightedHomogeneous_wittSub (p : ℕ) [Fact p.Prime] (n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (wittPairWeight p) (WittVector.wittSub p n) (p ^ n) := by
  refine isWeightedHomogeneous_of_map_intCast ?_
  unfold WittVector.wittSub
  rw [map_wittStructureInt]
  refine isWeightedHomogeneous_wittStructureRat (p := p) (fun k => ?_) n
  simp only [map_sub, MvPolynomial.map_X, MvPolynomial.bind₁_X_right]
  exact (isWeightedHomogeneous_rename_wittPolynomial (0 : Fin 2) k).sub
    (isWeightedHomogeneous_rename_wittPolynomial (1 : Fin 2) k)

private lemma isWeightedHomogeneous_wittNeg (p : ℕ) [Fact p.Prime] (n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous (wittPairWeight p) (WittVector.wittNeg p n) (p ^ n) := by
  refine isWeightedHomogeneous_of_map_intCast ?_
  unfold WittVector.wittNeg
  rw [map_wittStructureInt]
  refine isWeightedHomogeneous_wittStructureRat (p := p) (fun k => ?_) n
  simp only [map_neg, MvPolynomial.map_X, MvPolynomial.bind₁_X_right]
  exact (isWeightedHomogeneous_rename_wittPolynomial (0 : Fin 1) k).neg

private lemma ideal_pow_le_pow_left {A : Type*} [CommRing A] {I J : Ideal A} (h : I ≤ J) (k : ℕ) :
    I ^ k ≤ J ^ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact Ideal.mul_mono ih h

private lemma prod_pow_mem_ideal_pow {σ : Type*} {A : Type*} [CommRing A]
    {N : Ideal A} {v : σ → A} (hv : ∀ i, v i ∈ N) (d : σ →₀ ℕ) :
    d.prod (fun i k => v i ^ k) ∈ N ^ (d.sum fun _ k => k) := by
  classical
  induction d using Finsupp.induction with
  | zero =>
    simp [Finsupp.prod_zero_index, Finsupp.sum_zero_index]
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.prod_single_index (h := fun i k => v i ^ k) (pow_zero (v a)),
      Finsupp.sum_single_index rfl, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hv a) b) ih

private lemma aeval_mem_ideal_of_constantCoeff_zero {σ : Type*} {R A : Type*}
    [CommRing R] [CommRing A] [Algebra R A] {N : Ideal A}
    {φ : MvPolynomial σ R} (h0 : MvPolynomial.constantCoeff φ = 0)
    {v : σ → A} (hv : ∀ i, v i ∈ N) :
    MvPolynomial.aeval v φ ∈ N := by
  rw [φ.as_sum, map_sum]
  refine N.sum_mem fun d hd => ?_
  rw [MvPolynomial.aeval_monomial]
  have hd0 : d ≠ 0 := by
    intro h
    subst h
    have hc : MvPolynomial.coeff 0 φ = 0 := by simpa [MvPolynomial.constantCoeff_eq] using h0
    exact (MvPolynomial.mem_support_iff.mp hd) hc
  have hsum : 1 ≤ d.sum (fun _ k => k) := by
    rcases Finsupp.support_nonempty_iff.mpr hd0 with ⟨i, hi⟩
    have hi1 : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hle : d i ≤ ∑ j ∈ d.support, d j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
    exact le_trans hi1 hle
  have hmem : d.prod (fun i k => v i ^ k) ∈ N :=
    Ideal.pow_le_self (by omega : d.sum (fun _ k => k) ≠ 0) (prod_pow_mem_ideal_pow hv d)
  exact N.mul_mem_left _ hmem

private lemma aeval_eq_zero_of_weighted {σ : Type*} {R A : Type*}
    [CommRing R] [CommRing A] [Algebra R A] {N : Ideal A} {r B m : ℕ}
    (hr : N ^ r = ⊥) (hB : 1 ≤ B) (hm : r * B ≤ m)
    {w : σ → ℕ} {φ : MvPolynomial σ R} (hφ : MvPolynomial.IsWeightedHomogeneous w φ m)
    {v : σ → A} (hv : ∀ i, v i ∈ N) (hsupp : ∀ i, v i ≠ 0 → w i ≤ B) :
    MvPolynomial.aeval v φ = 0 := by
  rw [φ.as_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [MvPolynomial.aeval_monomial]
  by_cases hzero : ∃ i ∈ d.support, v i = 0
  · rcases hzero with ⟨i, hi, hvi⟩
    have hprod0 : d.prod (fun j k => v j ^ k) = 0 := by
      dsimp only [Finsupp.prod]
      refine Finset.prod_eq_zero hi ?_
      rw [hvi, zero_pow (Finsupp.mem_support_iff.mp hi)]
    rw [hprod0, mul_zero]
  · push Not at hzero
    have hw : Finsupp.weight w d = m := hφ (MvPolynomial.mem_support_iff.mp hd)
    have hle : m ≤ (d.sum fun _ k => k) * B := by
      rw [← hw]
      change ∑ i ∈ d.support, d i * w i ≤ (∑ i ∈ d.support, d i) * B
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left (d i) (hsupp i (hzero i hi))
    have hrd : r ≤ d.sum (fun _ k => k) :=
      Nat.le_of_mul_le_mul_right (le_trans hm hle) (by omega)
    have hmem : d.prod (fun j k => v j ^ k) ∈ N ^ r :=
      (Ideal.pow_le_pow_right hrd) (prod_pow_mem_ideal_pow hv d)
    rw [hr, Ideal.mem_bot] at hmem
    rw [hmem, mul_zero]

private lemma nilpIdx_spec {R : Type u} [CommRing R] {N : Ideal R} (hN : IsNilpotent N) :
    1 ≤ sInf {r : ℕ | 1 ≤ r ∧ N ^ r = ⊥} ∧ N ^ (sInf {r : ℕ | 1 ≤ r ∧ N ^ r = ⊥}) = ⊥ := by
  rcases hN with ⟨k, hk⟩
  have hne : {r : ℕ | 1 ≤ r ∧ N ^ r = ⊥}.Nonempty :=
    ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), by
      rw [pow_succ, show N ^ k = ⊥ from hk]
      simp⟩
  exact Nat.sInf_mem hne

private lemma pow_eq_zero_of_mem_nilpotent {R : Type u} [CommRing R] {N : Ideal R}
    {r n : ℕ} (hr : N ^ r = ⊥) (hrn : r ≤ n) {a : R} (ha : a ∈ N) : a ^ n = 0 := by
  have hmem : a ^ n ∈ N ^ r := (Ideal.pow_le_pow_right hrn) (Ideal.pow_mem_pow ha n)
  rw [hr, Ideal.mem_bot] at hmem
  exact hmem

private lemma isInWHat_zero (p : ℕ) [Fact p.Prime] {R : Type u} [CommRing R] (N : Ideal R) :
    IsInWHat p N 0 :=
  ⟨fun _ => by simp, ⟨0, fun _ _ => by simp⟩⟩

private lemma isInWHat_add {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R]
    {N : Ideal R} (hN : IsNilpotent N) {x y : WittVector p R}
    (hx : IsInWHat p N x) (hy : IsInWHat p N y) :
    IsInWHat p N (x + y) := by
  rcases nilpIdx_spec hN with ⟨hr1, hr⟩
  set r := sInf {r : ℕ | 1 ≤ r ∧ N ^ r = ⊥}
  rcases hx with ⟨hxN, Mx, hMx⟩
  rcases hy with ⟨hyN, My, hMy⟩
  let M : ℕ := max Mx My
  refine ⟨fun n => ?_, ⟨M + r, fun n hn => ?_⟩⟩
  · rw [WittVector.add_coeff]
    refine aeval_mem_ideal_of_constantCoeff_zero (WittVector.constantCoeff_wittAdd p n) ?_
    rintro ⟨i, j⟩
    fin_cases i
    · exact hxN j
    · exact hyN j
  · rw [WittVector.add_coeff]
    have hrm : r * p ^ M ≤ p ^ n := by
      have hr2 : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
      have h2p : 2 ^ r ≤ p ^ (n - M) :=
        le_trans (Nat.pow_le_pow_left hp.out.two_le r)
          (Nat.pow_le_pow_right hp.out.pos (by omega))
      calc r * p ^ M ≤ p ^ (n - M) * p ^ M := Nat.mul_le_mul_right _ (le_trans hr2 h2p)
        _ = p ^ n := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    refine aeval_eq_zero_of_weighted hr (Nat.one_le_pow M p hp.out.pos) hrm
      (isWeightedHomogeneous_wittAdd p n) ?_ ?_
    · rintro ⟨i, j⟩
      fin_cases i
      · exact hxN j
      · exact hyN j
    · rintro ⟨i, j⟩ hne
      have hjM : j < M := by
        by_contra hge
        push Not at hge
        fin_cases i
        · exact hne (hMx j (le_trans (le_max_left Mx My) hge))
        · exact hne (hMy j (le_trans (le_max_right Mx My) hge))
      exact Nat.pow_le_pow_right hp.out.pos (le_of_lt hjM)

private lemma isInWHat_neg {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R]
    {N : Ideal R} (hN : IsNilpotent N) {x : WittVector p R} (hx : IsInWHat p N x) :
    IsInWHat p N (-x) := by
  rcases nilpIdx_spec hN with ⟨hr1, hr⟩
  set r := sInf {r : ℕ | 1 ≤ r ∧ N ^ r = ⊥}
  rcases hx with ⟨hxN, M, hM⟩
  refine ⟨fun n => ?_, ⟨M + r, fun n hn => ?_⟩⟩
  · rw [WittVector.neg_coeff]
    refine aeval_mem_ideal_of_constantCoeff_zero (WittVector.constantCoeff_wittNeg p n) ?_
    rintro ⟨i, j⟩
    fin_cases i
    exact hxN j
  · rw [WittVector.neg_coeff]
    have hrm : r * p ^ M ≤ p ^ n := by
      have hr2 : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
      have h2p : 2 ^ r ≤ p ^ (n - M) :=
        le_trans (Nat.pow_le_pow_left hp.out.two_le r)
          (Nat.pow_le_pow_right hp.out.pos (by omega))
      calc r * p ^ M ≤ p ^ (n - M) * p ^ M := Nat.mul_le_mul_right _ (le_trans hr2 h2p)
        _ = p ^ n := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    refine aeval_eq_zero_of_weighted hr (Nat.one_le_pow M p hp.out.pos) hrm
      (isWeightedHomogeneous_wittNeg p n) ?_ ?_
    · rintro ⟨i, j⟩; fin_cases i; exact hxN j
    · rintro ⟨i, j⟩ hne
      have hjM : j < M := by
        by_contra hge
        push Not at hge
        fin_cases i
        exact hne (hM j hge)
      exact Nat.pow_le_pow_right hp.out.pos (le_of_lt hjM)

private lemma isInWHat_verschiebung {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    {N : Ideal R} {x : WittVector p R} (hx : IsInWHat p N x) :
    IsInWHat p N (WittVector.verschiebung x) := by
  rcases hx with ⟨hxN, M, hM⟩
  refine ⟨fun n => ?_, ⟨M + 1, fun n hn => ?_⟩⟩
  · cases n with
    | zero => rw [WittVector.verschiebung_coeff_zero]; exact N.zero_mem
    | succ n => rw [WittVector.verschiebung_coeff_succ]; exact hxN n
  · cases n with
    | zero => omega
    | succ n => rw [WittVector.verschiebung_coeff_succ]; exact hM n (by omega)

private lemma isInWHat_teichmuller {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    {N : Ideal R} {a : R} (ha : a ∈ N) :
    IsInWHat p N (WittVector.teichmuller p a) := by
  refine ⟨fun n => ?_, ⟨1, fun n hn => WittVector.teichmuller_coeff_pos p a n (by omega)⟩⟩
  cases n with
  | zero => simpa [WittVector.teichmuller_coeff_zero] using ha
  | succ n =>
    rw [WittVector.teichmuller_coeff_pos p a (n + 1) (Nat.succ_pos n)]
    exact N.zero_mem

private lemma isInWHat_map {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B]
    {I_A : Ideal A} {I_B : Ideal B} {f : A →+* B} (hf : ∀ a ∈ I_A, f a ∈ I_B)
    {x : WittVector p A} (hx : IsInWHat p I_A x) :
    IsInWHat p I_B (WittVector.map f x) := by
  rcases hx with ⟨hxA, M, hM⟩
  exact ⟨fun n => by rw [WittVector.map_coeff]; exact hf _ (hxA n),
    ⟨M, fun n hn => by rw [WittVector.map_coeff, hM n hn, map_zero]⟩⟩

private def wittSubLower (p : ℕ) [Fact p.Prime] (n : ℕ) : MvPolynomial (Fin 2 × ℕ) ℤ :=
  WittVector.wittSub p n - (MvPolynomial.X (0, n) - MvPolynomial.X (1, n))

private lemma constantCoeff_wittSubLower (p : ℕ) [Fact p.Prime] (n : ℕ) :
    MvPolynomial.constantCoeff (wittSubLower p n) = 0 := by
  simp [wittSubLower, WittVector.constantCoeff_wittSub]

private lemma wittSubLower_vars (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (wittSubLower p n).vars ⊆ Finset.univ ×ˢ Finset.range n := by
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  rw [← MvPolynomial.vars_map_of_injective _ hinj]
  have hmap : MvPolynomial.map (Int.castRingHom ℚ) (wittSubLower p n) =
      MvPolynomial.C (1 / (p : ℚ) ^ n) *
        ((∑ i ∈ Finset.range n, MvPolynomial.C ((p : ℚ) ^ i) *
            (MvPolynomial.X (0, i) ^ p ^ (n - i) - MvPolynomial.X (1, i) ^ p ^ (n - i))) -
          ∑ i ∈ Finset.range n, MvPolynomial.C ((p : ℚ) ^ i) *
            wittStructureRat p (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1) i ^
              p ^ (n - i)) := by
    unfold wittSubLower WittVector.wittSub
    rw [map_sub, map_sub, MvPolynomial.map_X, MvPolynomial.map_X,
      map_wittStructureInt, wittStructureRat_rec]
    simp only [map_sub, MvPolynomial.map_X, MvPolynomial.bind₁_X_right,
      wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, MvPolynomial.rename_C,
      map_pow, MvPolynomial.rename_X]
    simp only [← MvPolynomial.C_pow]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, pow_one]
    have hpn : ((p : ℚ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hCcancel : (MvPolynomial.C (1 / (p : ℚ) ^ n) : MvPolynomial (Fin 2 × ℕ) ℚ) *
        MvPolynomial.C ((p : ℚ) ^ n) = 1 := by
      rw [← map_mul, one_div_mul_cancel hpn, map_one]
    have halg : ∀ (c d s0 s1 s2 x0 x1 : MvPolynomial (Fin 2 × ℕ) ℚ),
        c * ((s0 + d * x0) - (s1 + d * x1) - s2) - (x0 - x1) =
          c * (s0 - s1 - s2) + (c * d - 1) * (x0 - x1) :=
      fun _ _ _ _ _ _ _ => by ring
    rw [halg, hCcancel, sub_self, zero_mul, add_zero, ← Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub]
  rw [hmap]
  intro v hv
  have h1 := MvPolynomial.vars_mul _ _ hv
  rw [MvPolynomial.vars_C, Finset.empty_union] at h1
  have h2 := MvPolynomial.vars_sub_subset (p := _) (q := _) h1
  rcases Finset.mem_union.mp h2 with hl | hr
  · rcases Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hl) with ⟨i, hi, hvi⟩
    have hin : i < n := Finset.mem_range.mp hi
    have hm := MvPolynomial.vars_mul _ _ hvi
    rw [MvPolynomial.vars_C, Finset.empty_union] at hm
    rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) hm) with h0 | h1'
    · have hX := MvPolynomial.vars_pow _ _ h0
      rw [MvPolynomial.vars_X, Finset.mem_singleton] at hX
      subst hX
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hin⟩
    · have hX := MvPolynomial.vars_pow _ _ h1'
      rw [MvPolynomial.vars_X, Finset.mem_singleton] at hX
      subst hX
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hin⟩
  · rcases Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hr) with ⟨i, hi, hvi⟩
    have hin : i < n := Finset.mem_range.mp hi
    have hm := MvPolynomial.vars_mul _ _ hvi
    rw [MvPolynomial.vars_C, Finset.empty_union] at hm
    have hpow := MvPolynomial.vars_pow _ _ hm
    have hvars := wittStructureRat_vars p _ i hpow
    rcases Finset.mem_product.mp hvars with ⟨_, hv2⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hv2) hin)⟩

private lemma sub_coeff_eq_add_lower {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    (x y : WittVector p R) (n : ℕ) :
    (x - y).coeff n = x.coeff n - y.coeff n +
      WittVector.peval (wittSubLower p n) ![x.coeff, y.coeff] := by
  rw [WittVector.sub_coeff]
  have h : WittVector.wittSub p n =
      MvPolynomial.X (0, n) - MvPolynomial.X (1, n) + wittSubLower p n := by
    simp [wittSubLower]
  rw [h]
  unfold WittVector.peval
  simp [map_add, map_sub]

private lemma aeval_eq_of_eq_on_vars {σ : Type*} {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {φ : MvPolynomial σ R} {f g : σ → A} (h : ∀ i ∈ φ.vars, f i = g i) :
    MvPolynomial.aeval f φ = MvPolynomial.aeval g φ := by
  rw [φ.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  dsimp only
  rw [h i ((MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨d, hd, hi⟩)]

private lemma vSubId_eq_zero_imp {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]
    {y : WittVector p R} (hy : vSubId p y = 0) : y = 0 := by
  ext n
  rw [WittVector.zero_coeff]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hcoeff : (vSubId p y).coeff n = 0 := by rw [hy, WittVector.zero_coeff]
    unfold vSubId at hcoeff
    rw [sub_coeff_eq_add_lower] at hcoeff
    have hV : (WittVector.verschiebung y).coeff n = 0 := by
      cases n with
      | zero => exact WittVector.verschiebung_coeff_zero y
      | succ n =>
        rw [WittVector.verschiebung_coeff_succ]
        exact ih n (Nat.lt_succ_self n)
    have hlow : WittVector.peval (wittSubLower p n)
        ![(WittVector.verschiebung y).coeff, y.coeff] = 0 := by
      unfold WittVector.peval
      have h0 : MvPolynomial.aeval
          (Function.uncurry ![(WittVector.verschiebung y).coeff, y.coeff])
          (wittSubLower p n) =
          MvPolynomial.aeval (fun _ : Fin 2 × ℕ => (0 : R)) (wittSubLower p n) := by
        refine aeval_eq_of_eq_on_vars fun v hv => ?_
        have hvn : v.2 < n := Finset.mem_range.mp (Finset.mem_product.mp
          (wittSubLower_vars p n hv)).2
        rcases v with ⟨i, j⟩
        fin_cases i
        · cases j with
          | zero => exact WittVector.verschiebung_coeff_zero y
          | succ j =>
            change (WittVector.verschiebung y).coeff (j + 1) = 0
            rw [WittVector.verschiebung_coeff_succ]
            exact ih j (by omega)
        · exact ih j hvn
      rw [h0]
      have : MvPolynomial.aeval (fun _ : Fin 2 × ℕ => (0 : R)) (wittSubLower p n) =
          algebraMap ℤ R (MvPolynomial.constantCoeff (wittSubLower p n)) := by
        change MvPolynomial.aeval (0 : Fin 2 × ℕ → R) (wittSubLower p n) = _
        rw [MvPolynomial.aeval_zero]
      rw [this, constantCoeff_wittSubLower, map_zero]
    rw [hV, hlow, zero_sub, add_zero, neg_eq_zero] at hcoeff
    exact hcoeff

private lemma vSubId_pullback_mem_range {p : ℕ} [Fact p.Prime] {P Q : Type u}
    [CommRing P] [CommRing Q] (ι : P →+* Q) (J : Ideal P)
    {x : WittVector p P} (hx : ∀ n, x.coeff n ∈ J)
    {y : WittVector p Q} (hy : vSubId p y = WittVector.map ι x) :
    ∀ n, ∃ a ∈ J, ι a = y.coeff n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hcoeff : (vSubId p y).coeff n = ι (x.coeff n) := by
      rw [hy, WittVector.map_coeff]
    unfold vSubId at hcoeff
    rw [sub_coeff_eq_add_lower] at hcoeff
    let aFun : ℕ → P := fun j =>
      if h : j < n then Classical.choose (ih j h) else 0
    have haMem : ∀ j, aFun j ∈ J := by
      intro j
      dsimp only [aFun]
      split_ifs with h
      · exact (Classical.choose_spec (ih j h)).1
      · exact J.zero_mem
    have haEq : ∀ j < n, ι (aFun j) = y.coeff j := by
      intro j hj
      dsimp only [aFun]
      rw [dif_pos hj]
      exact (Classical.choose_spec (ih j hj)).2
    let vFun : ℕ → P := fun j => match j with
      | 0 => 0
      | j + 1 => aFun j
    have hvMem : ∀ j, vFun j ∈ J := by
      intro j; cases j with
      | zero => exact J.zero_mem
      | succ j => exact haMem j
    have hvEq : ∀ j ≤ n, ι (vFun j) = (WittVector.verschiebung y).coeff j := by
      intro j hj
      cases j with
      | zero =>
        rw [WittVector.verschiebung_coeff_zero]; exact map_zero ι
      | succ j =>
        rw [WittVector.verschiebung_coeff_succ]
        exact haEq j (by omega)
    let lowP : P := WittVector.peval (wittSubLower p n) ![vFun, aFun]
    have hlowMem : lowP ∈ J := by
      refine aeval_mem_ideal_of_constantCoeff_zero (constantCoeff_wittSubLower p n) ?_
      rintro ⟨i, j⟩
      fin_cases i
      · exact hvMem j
      · exact haMem j
    have hlowEq : ι lowP =
        WittVector.peval (wittSubLower p n) ![(WittVector.verschiebung y).coeff, y.coeff] := by
      dsimp only [lowP, WittVector.peval]
      rw [MvPolynomial.map_aeval]
      have hcomp : ι.comp (algebraMap ℤ P) = algebraMap ℤ Q := Subsingleton.elim _ _
      change MvPolynomial.eval₂ (ι.comp (algebraMap ℤ P))
        (ι ∘ Function.uncurry ![vFun, aFun]) (wittSubLower p n) = _
      rw [hcomp, ← MvPolynomial.aeval_def]
      refine aeval_eq_of_eq_on_vars fun v hv => ?_
      have hvn : v.2 < n := Finset.mem_range.mp (Finset.mem_product.mp
        (wittSubLower_vars p n hv)).2
      rcases v with ⟨i, j⟩
      fin_cases i
      · exact hvEq j (le_of_lt hvn)
      · exact haEq j hvn
    refine ⟨vFun n + lowP - x.coeff n,
      J.sub_mem (J.add_mem (hvMem n) hlowMem) (hx n), ?_⟩
    rw [map_sub, map_add, hvEq n le_rfl, hlowEq]
    linear_combination hcoeff

/-! ### Section 3: Functoriality of `artinHasse`/`hexFun` and exactness over `ℚ`-algebras -/

private lemma artinHasse_eq_sum_of_pow_eq_bot {p : ℕ} {R : Type u} [CommRing R]
    [Algebra (ZLoc p) R] {N : Ideal R} (hN : IsNilpotent N) {k : ℕ}
    (hk : N ^ k = ⊥) {a : R} (ha : a ∈ N) :
    artinHasse p N a = ∑ n ∈ Finset.range k,
      algebraMap (ZLoc p) R (ratToZLoc p (artinHasseCoeff p n)) * a ^ n := by
  rcases nilpIdx_spec hN with ⟨hr1, hr⟩
  set r := sInf {r : ℕ | 1 ≤ r ∧ N ^ r = ⊥}
  unfold artinHasse
  change ∑ n ∈ Finset.range r, _ = ∑ n ∈ Finset.range k, _
  let m : ℕ := max r k
  have h1 : (∑ n ∈ Finset.range r,
      algebraMap (ZLoc p) R (ratToZLoc p (artinHasseCoeff p n)) * a ^ n) =
      ∑ n ∈ Finset.range m,
        algebraMap (ZLoc p) R (ratToZLoc p (artinHasseCoeff p n)) * a ^ n := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left r k)) fun n _ hnot => ?_
    rw [Finset.mem_range, not_lt] at hnot
    rw [pow_eq_zero_of_mem_nilpotent hr hnot ha, mul_zero]
  have h2 : (∑ n ∈ Finset.range k,
      algebraMap (ZLoc p) R (ratToZLoc p (artinHasseCoeff p n)) * a ^ n) =
      ∑ n ∈ Finset.range m,
        algebraMap (ZLoc p) R (ratToZLoc p (artinHasseCoeff p n)) * a ^ n := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right r k)) fun n _ hnot => ?_
    rw [Finset.mem_range, not_lt] at hnot
    rw [pow_eq_zero_of_mem_nilpotent hk hnot ha, mul_zero]
  rw [h1, h2]

private lemma artinHasse_zero {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [Algebra (ZLoc p) R] {N : Ideal R} (hN : IsNilpotent N) :
    artinHasse p N 0 = 1 := by
  rcases nilpIdx_spec hN with ⟨hr1, hr⟩
  rw [artinHasse_eq_sum_of_pow_eq_bot hN hr N.zero_mem]
  rw [Finset.sum_eq_single 0]
  · rw [pow_zero, mul_one, artinHasseCoeff_zero]
    have h1 : ratToZLoc p 1 = 1 := by
      apply Subtype.ext
      exact ratToZLoc_coe (ZLoc p).one_mem
    rw [h1, map_one]
  · intro n _ hn0
    rw [zero_pow hn0, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma artinHasse_sub_one_sub_mem {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R]
    [Algebra (ZLoc p) R] {N : Ideal R} (hN : IsNilpotent N) {k : ℕ} (hk : 1 ≤ k)
    {a : R} (ha : a ∈ N ^ k) :
    artinHasse p N a - (1 + a) ∈ N ^ (k + 1) := by
  have haN : a ∈ N := Ideal.pow_le_self (by omega) ha
  rcases nilpIdx_spec hN with ⟨hr1, hr⟩
  set r := sInf {r : ℕ | 1 ≤ r ∧ N ^ r = ⊥}
  let m : ℕ := max r 2
  have hm : N ^ m = ⊥ := by
    rw [eq_bot_iff, ← hr]
    exact Ideal.pow_le_pow_right (le_max_left r 2)
  rw [artinHasse_eq_sum_of_pow_eq_bot hN hm haN]
  have hm2 : 2 ≤ m := le_max_right r 2
  have hsplit : Finset.range m = {0, 1} ∪ Finset.Ico 2 m := by
    ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_union (by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hn1 hn2
    omega)]
  have h01 : (∑ n ∈ ({0, 1} : Finset ℕ),
      algebraMap (ZLoc p) R (ratToZLoc p (artinHasseCoeff p n)) * a ^ n) = 1 + a := by
    rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1),
      artinHasseCoeff_zero, artinHasseCoeff_one hp.out.two_le]
    have h1 : ratToZLoc p 1 = 1 := Subtype.ext (ratToZLoc_coe (ZLoc p).one_mem)
    rw [h1, map_one, pow_zero, pow_one, mul_one, one_mul]
  rw [h01, add_sub_cancel_left]
  refine (N ^ (k + 1)).sum_mem fun n hn => ?_
  have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
  have hmem : a ^ n ∈ N ^ (k * n) := by
    rw [pow_mul]
    exact Ideal.pow_mem_pow ha n
  have hkn : k + 1 ≤ k * n := by nlinarith
  exact (N ^ (k + 1)).mul_mem_left _ ((Ideal.pow_le_pow_right hkn) hmem)

private lemma artinHasse_mem_GmHat {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R]
    [Algebra (ZLoc p) R] {N : Ideal R} (hN : IsNilpotent N) {a : R} (ha : a ∈ N) :
    artinHasse p N a ∈ GmHat N := by
  have h := artinHasse_sub_one_sub_mem (p := p) hN le_rfl (by simpa using ha)
  have h1 : artinHasse p N a - (1 + a) ∈ N := Ideal.pow_le_self (by omega) h
  have : artinHasse p N a - 1 = (artinHasse p N a - (1 + a)) + a := by ring
  change artinHasse p N a - 1 ∈ N
  rw [this]
  exact N.add_mem h1 ha

private lemma map_artinHasse {p : ℕ} {A B : Type u} [CommRing A] [Algebra (ZLoc p) A]
    [CommRing B] [Algebra (ZLoc p) B] (f : A →ₐ[ZLoc p] B)
    {I_A : Ideal A} {I_B : Ideal B} (hA : IsNilpotent I_A) (hB : IsNilpotent I_B)
    {a : A} (ha : a ∈ I_A) (hfa : f a ∈ I_B) :
    f (artinHasse p I_A a) = artinHasse p I_B (f a) := by
  rcases nilpIdx_spec hA with ⟨_, hrA⟩
  rcases nilpIdx_spec hB with ⟨_, hrB⟩
  set rA := sInf {r : ℕ | 1 ≤ r ∧ I_A ^ r = ⊥}
  set rB := sInf {r : ℕ | 1 ≤ r ∧ I_B ^ r = ⊥}
  let k : ℕ := max rA rB
  have hkA : I_A ^ k = ⊥ := by
    rw [eq_bot_iff, ← hrA]; exact Ideal.pow_le_pow_right (le_max_left _ _)
  have hkB : I_B ^ k = ⊥ := by
    rw [eq_bot_iff, ← hrB]; exact Ideal.pow_le_pow_right (le_max_right _ _)
  rw [artinHasse_eq_sum_of_pow_eq_bot hA hkA ha,
    artinHasse_eq_sum_of_pow_eq_bot hB hkB hfa, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, f.commutes, map_pow]

private lemma hexFun_eq_prod_of_le {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [Algebra (ZLoc p) R] {N : Ideal R} (hN : IsNilpotent N)
    {x : WittVector p R} {M : ℕ} (hM : ∀ n, M ≤ n → x.coeff n = 0) :
    hexFun p N x = ∏ k ∈ Finset.range M, artinHasse p N (x.coeff k) := by
  unfold hexFun
  have hle : suppBound x ≤ M := Nat.sInf_le hM
  refine Finset.prod_subset (Finset.range_mono hle) fun k _ hnot => ?_
  have hsupp : ∀ n, suppBound x ≤ n → x.coeff n = 0 :=
    Nat.sInf_mem (⟨M, hM⟩ : {M : ℕ | ∀ n, M ≤ n → x.coeff n = 0}.Nonempty)
  rw [Finset.mem_range, not_lt] at hnot
  rw [hsupp k hnot, artinHasse_zero hN]

private lemma hexFun_zero {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [Algebra (ZLoc p) R] {N : Ideal R} (hN : IsNilpotent N) :
    hexFun p N 0 = 1 := by
  rw [hexFun_eq_prod_of_le hN (M := 0) (fun n _ => WittVector.zero_coeff p R n)]
  simp

private lemma hexFun_mem_GmHat {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [Algebra (ZLoc p) R] {N : Ideal R} (hN : IsNilpotent N)
    {x : WittVector p R} (hx : IsInWHat p N x) :
    hexFun p N x ∈ GmHat N := by
  rcases hx with ⟨hxN, M, hM⟩
  rw [hexFun_eq_prod_of_le hN hM]
  have hprod : ∀ s : Finset ℕ, (∀ k ∈ s, artinHasse p N (x.coeff k) ∈ GmHat N) →
      (∏ k ∈ s, artinHasse p N (x.coeff k)) ∈ GmHat N := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp [GmHat]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h1 : artinHasse p N (x.coeff a) - 1 ∈ N := hs a (Finset.mem_insert_self a s)
      have h2 : (∏ k ∈ s, artinHasse p N (x.coeff k)) - 1 ∈ N :=
        ih fun k hk => hs k (Finset.mem_insert_of_mem hk)
      change artinHasse p N (x.coeff a) * (∏ k ∈ s, artinHasse p N (x.coeff k)) - 1 ∈ N
      have hid : artinHasse p N (x.coeff a) * (∏ k ∈ s, artinHasse p N (x.coeff k)) - 1 =
          (artinHasse p N (x.coeff a) - 1) * (∏ k ∈ s, artinHasse p N (x.coeff k)) +
            ((∏ k ∈ s, artinHasse p N (x.coeff k)) - 1) := by ring
      rw [hid]
      exact N.add_mem (N.mul_mem_right _ h1) h2
  exact hprod _ fun k _ => artinHasse_mem_GmHat hN (hxN k)

private lemma hexFun_teichmuller {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    [Algebra (ZLoc p) R] {N : Ideal R} (hN : IsNilpotent N) (a : R) :
    hexFun p N (WittVector.teichmuller p a) = artinHasse p N a := by
  rw [hexFun_eq_prod_of_le hN (M := 1) (fun n hn =>
    WittVector.teichmuller_coeff_pos p a n (by omega))]
  simp [WittVector.teichmuller_coeff_zero]

private lemma map_hexFun {p : ℕ} [Fact p.Prime] {A B : Type u}
    [CommRing A] [Algebra (ZLoc p) A] [CommRing B] [Algebra (ZLoc p) B]
    (f : A →ₐ[ZLoc p] B) {I_A : Ideal A} {I_B : Ideal B}
    (hA : IsNilpotent I_A) (hB : IsNilpotent I_B)
    (hf : ∀ a ∈ I_A, f a ∈ I_B) {x : WittVector p A} (hx : IsInWHat p I_A x) :
    f (hexFun p I_A x) = hexFun p I_B (WittVector.map f.toRingHom x) := by
  rcases hx with ⟨hxA, M, hM⟩
  rw [hexFun_eq_prod_of_le hA hM,
    hexFun_eq_prod_of_le hB (M := M) (fun n hn => by
      rw [WittVector.map_coeff, hM n hn, map_zero]),
    map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [WittVector.map_coeff]
  exact map_artinHasse f hA hB (hxA k) (hf _ (hxA k))

private def qExp {Q : Type u} [CommRing Q] [Algebra ℚ Q] (r : ℕ) (a : Q) : Q :=
  ∑ k ∈ Finset.range r, algebraMap ℚ Q ((1 : ℚ) / (k.factorial : ℚ)) * a ^ k

private def qLog {Q : Type u} [CommRing Q] [Algebra ℚ Q] (r : ℕ) (u : Q) : Q :=
  ∑ k ∈ Finset.Ico 1 r, algebraMap ℚ Q (((-1 : ℚ) ^ (k + 1)) / (k : ℚ)) * (u - 1) ^ k

private lemma qExp_zero {Q : Type u} [CommRing Q] [Algebra ℚ Q] {r : ℕ} (hr : 1 ≤ r) :
    qExp r (0 : Q) = 1 := by
  unfold qExp
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0; rw [zero_pow hk0, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma qExp_add {Q : Type u} [CommRing Q] [Algebra ℚ Q] {I_Q : Ideal Q} {r : ℕ}
    (hr : I_Q ^ r = ⊥) {a b : Q} (ha : a ∈ I_Q) (hb : b ∈ I_Q) :
    qExp r (a + b) = qExp r a * qExp r b := by
  unfold qExp
  rw [Finset.sum_mul_sum]
  have hLHS : (∑ k ∈ Finset.range r,
      algebraMap ℚ Q ((1 : ℚ) / (k.factorial : ℚ)) * (a + b) ^ k) =
      ∑ k ∈ Finset.range r, ∑ i ∈ Finset.range (k + 1),
        (algebraMap ℚ Q ((1 : ℚ) / (i.factorial : ℚ)) * a ^ i) *
        (algebraMap ℚ Q ((1 : ℚ) / ((k - i).factorial : ℚ)) * b ^ (k - i)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hchoose : ((1 : ℚ) / (k.factorial : ℚ)) * ((k.choose i : ℕ) : ℚ) =
        ((1 : ℚ) / (i.factorial : ℚ)) * ((1 : ℚ) / ((k - i).factorial : ℚ)) := by
      have hfac := Nat.choose_mul_factorial_mul_factorial hik
      have hfacQ : ((k.choose i : ℕ) : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) =
          (k.factorial : ℚ) := by exact_mod_cast hfac
      have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hki0 : ((k - i).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
      field_simp [hk0, hi0, hki0]
      linarith
    have hmap : algebraMap ℚ Q ((1 : ℚ) / (k.factorial : ℚ)) * ((k.choose i : ℕ) : Q) =
        algebraMap ℚ Q ((1 : ℚ) / (i.factorial : ℚ)) *
          algebraMap ℚ Q ((1 : ℚ) / ((k - i).factorial : ℚ)) := by
      rw [← map_natCast (algebraMap ℚ Q), ← map_mul, ← map_mul, hchoose]
    calc algebraMap ℚ Q ((1 : ℚ) / (k.factorial : ℚ)) *
            (a ^ i * b ^ (k - i) * ↑(k.choose i))
        = (algebraMap ℚ Q ((1 : ℚ) / (k.factorial : ℚ)) * ↑(k.choose i)) *
            (a ^ i * b ^ (k - i)) := by ring
      _ = _ := by rw [hmap]; ring
  rw [hLHS]
  let f : ℕ × ℕ → Q := fun p =>
    (algebraMap ℚ Q ((1 : ℚ) / (p.1.factorial : ℚ)) * a ^ p.1) *
    (algebraMap ℚ Q ((1 : ℚ) / (p.2.factorial : ℚ)) * b ^ p.2)
  have hRHS : (∑ x ∈ Finset.range r, ∑ y ∈ Finset.range r, f (x, y)) =
      ∑ p ∈ (Finset.range r ×ˢ Finset.range r).filter (fun p => p.1 + p.2 < r), f p := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hnot => ?_
    have hge : r ≤ p.1 + p.2 := by
      simp only [Finset.mem_filter, not_and, not_lt] at hnot
      exact hnot (by assumption)
    have hab : a ^ p.1 * b ^ p.2 = 0 := by
      have hmem : a ^ p.1 * b ^ p.2 ∈ I_Q ^ r := by
        refine (Ideal.pow_le_pow_right hge) ?_
        rw [pow_add]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha p.1) (Ideal.pow_mem_pow hb p.2)
      rw [hr, Ideal.mem_bot] at hmem
      exact hmem
    dsimp only [f]
    calc (algebraMap ℚ Q (1 / ↑p.1.factorial) * a ^ p.1) *
            (algebraMap ℚ Q (1 / ↑p.2.factorial) * b ^ p.2)
        = algebraMap ℚ Q (1 / ↑p.1.factorial) * algebraMap ℚ Q (1 / ↑p.2.factorial) *
            (a ^ p.1 * b ^ p.2) := by ring
      _ = 0 := by rw [hab, mul_zero]
  rw [hRHS]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · intro x1 hx1 x2 hx2 heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hx1 hx2
    simp only [Prod.mk.injEq] at heq
    exact Sigma.ext (by omega) (heq_of_eq heq.1)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp
  · intro _ _; rfl

private lemma qExp_sum {ι : Type*} {Q : Type u} [CommRing Q] [Algebra ℚ Q] {I_Q : Ideal Q}
    {r : ℕ} (hr1 : 1 ≤ r) (hr : I_Q ^ r = ⊥) (s : Finset ι) (f : ι → Q)
    (hf : ∀ i ∈ s, f i ∈ I_Q) :
    qExp r (∑ i ∈ s, f i) = ∏ i ∈ s, qExp r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qExp_zero hr1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    rw [qExp_add hr (hf a (Finset.mem_insert_self a s))
      (I_Q.sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    rw [ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma qExp_eq_one_imp {Q : Type u} [CommRing Q] [Algebra ℚ Q] {I_Q : Ideal Q}
    {r : ℕ} (hr1 : 1 ≤ r) (hr : I_Q ^ r = ⊥) {a : Q} (ha : a ∈ I_Q)
    (hexp : qExp r a = 1) : a = 0 := by
  have hmem : ∀ k : ℕ, a ∈ I_Q ^ (k + 1) := by
    intro k
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      have hsplit : qExp r a - 1 = a +
          ∑ n ∈ Finset.Ico 2 r, algebraMap ℚ Q ((1 : ℚ) / (n.factorial : ℚ)) * a ^ n := by
        unfold qExp
        by_cases hr2 : r = 1
        · subst hr2
          simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, div_one, map_one,
            pow_zero, mul_one, sub_self, Finset.Ico_eq_empty (by omega : ¬ 2 < 1),
            Finset.sum_empty, add_zero]
          have ha0 : a = 0 := by
            have : a ∈ I_Q ^ 1 := by simpa using ha
            rw [hr, Ideal.mem_bot] at this
            exact this
          exact ha0.symm
        · have hr2' : 2 ≤ r := by omega
          have hrg : Finset.range r = {0, 1} ∪ Finset.Ico 2 r := by
            ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_Ico]; omega
          rw [hrg, Finset.sum_union (by
            rw [Finset.disjoint_left]
            intro n hn1 hn2
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hn1 hn2
            omega)]
          rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1)]
          simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, map_one,
            pow_zero, pow_one, mul_one, one_mul]
          ring
      have ha_eq : a = -∑ n ∈ Finset.Ico 2 r,
          algebraMap ℚ Q ((1 : ℚ) / (n.factorial : ℚ)) * a ^ n := by
        have h0 : qExp r a - 1 = 0 := sub_eq_zero.mpr hexp
        rw [hsplit] at h0
        exact eq_neg_of_add_eq_zero_left h0
      rw [ha_eq]
      refine (I_Q ^ (k + 2)).neg_mem ((I_Q ^ (k + 2)).sum_mem fun n hn => ?_)
      have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
      have hpow : a ^ n ∈ I_Q ^ ((k + 1) * n) := by
        rw [pow_mul]; exact Ideal.pow_mem_pow ih n
      have hle : k + 2 ≤ (k + 1) * n := by nlinarith
      exact (I_Q ^ (k + 2)).mul_mem_left _ ((Ideal.pow_le_pow_right hle) hpow)
  have har : a ∈ I_Q ^ r := by
    have := hmem (r - 1)
    rwa [Nat.sub_add_cancel hr1] at this
  rw [hr, Ideal.mem_bot] at har
  exact har

private lemma qLog_mem {Q : Type u} [CommRing Q] [Algebra ℚ Q] {I_Q : Ideal Q}
    (r : ℕ) {u : Q} (hu : u ∈ GmHat I_Q) : qLog r u ∈ I_Q := by
  unfold qLog
  refine I_Q.sum_mem fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
  exact I_Q.mul_mem_left _ (Ideal.pow_le_self (by omega) (Ideal.pow_mem_pow hu k))

private lemma aeval_eq_sum_range_of_pow_eq_zero {Q : Type u} [CommRing Q] [Algebra ℚ Q]
    {r : ℕ} {a : Q} (ha : ∀ m ≥ r, a ^ m = 0) (P : Polynomial ℚ) :
    Polynomial.aeval a P = ∑ n ∈ Finset.range r, algebraMap ℚ Q (P.coeff n) * a ^ n := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  let m : ℕ := max (P.natDegree + 1) r
  have h1 : (∑ i ∈ Finset.range (P.natDegree + 1), algebraMap ℚ Q (P.coeff i) * a ^ i) =
      ∑ i ∈ Finset.range m, algebraMap ℚ Q (P.coeff i) * a ^ i := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hnot => ?_
    rw [Finset.mem_range, not_lt] at hnot
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
  have h2 : (∑ i ∈ Finset.range r, algebraMap ℚ Q (P.coeff i) * a ^ i) =
      ∑ i ∈ Finset.range m, algebraMap ℚ Q (P.coeff i) * a ^ i := by
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hnot => ?_
    rw [Finset.mem_range, not_lt] at hnot
    rw [ha i hnot, mul_zero]
  rw [h1, h2]

private lemma qExp_qLog {Q : Type u} [CommRing Q] [Algebra ℚ Q] {I_Q : Ideal Q}
    {r : ℕ} (hr1 : 1 ≤ r) (hr : I_Q ^ r = ⊥) {u : Q} (hu : u ∈ GmHat I_Q) :
    qExp r (qLog r u) = u := by
  let x : Q := u - 1
  have hx : x ∈ I_Q := hu
  have hxpow : ∀ m ≥ r, x ^ m = 0 := fun m hm => pow_eq_zero_of_mem_nilpotent hr hm hx
  let L : Polynomial ℚ := ∑ k ∈ Finset.Ico 1 r,
    Polynomial.C (((-1 : ℚ) ^ (k + 1)) / (k : ℚ)) * Polynomial.X ^ k
  let P : Polynomial ℚ := ∑ k ∈ Finset.range r,
    Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) * L ^ k
  have haevalL : Polynomial.aeval x L = qLog r u := by
    dsimp only [L, qLog, x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.aeval_C, Polynomial.aeval_X]
  have haevalP : Polynomial.aeval x P = qExp r (qLog r u) := by
    dsimp only [P, qExp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.aeval_C, haevalL]
  have hL0 : L.coeff 0 = 0 := by
    dsimp only [L]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
  have hdL : (1 + Polynomial.X) * Polynomial.derivative L =
      (1 : Polynomial ℚ) - (-Polynomial.X) ^ (r - 1) := by
    have hdL_eq : Polynomial.derivative L =
        ∑ k ∈ Finset.range (r - 1), Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ k := by
      dsimp only [L]
      rw [map_sum]
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Ico] at hk1 hk2; omega
      · intro j hj; refine ⟨j + 1, ?_, by omega⟩
        simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
      · intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
        have hC : Polynomial.C (((-1 : ℚ) ^ (k + 1)) / (k : ℚ)) * Polynomial.C (k : ℚ) =
            Polynomial.C ((-1 : ℚ) ^ (k - 1)) := by
          rw [← map_mul, div_mul_cancel₀ _ hkQ]
          congr 1
          have : k + 1 = (k - 1) + 2 := by omega
          rw [this, pow_add]; norm_num
        rw [← mul_assoc, hC]
    rw [hdL_eq]
    have hgeom : (1 + Polynomial.X) *
        (∑ k ∈ Finset.range (r - 1), (-Polynomial.X) ^ k) =
        (1 : Polynomial ℚ) - (-Polynomial.X) ^ (r - 1) := by
      have h := geom_sum_mul (-Polynomial.X : Polynomial ℚ) (r - 1)
      have h1 : (-Polynomial.X : Polynomial ℚ) - 1 = -(1 + Polynomial.X) := by ring
      rw [h1] at h
      linear_combination -h
    have hsum_eq : (∑ k ∈ Finset.range (r - 1), Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ k) =
        ∑ k ∈ Finset.range (r - 1), (-Polynomial.X) ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      conv_rhs => rw [neg_eq_neg_one_mul, mul_pow]
      rw [← Polynomial.C_1, ← map_neg, ← map_pow]
    rw [hsum_eq, hgeom]
  have hdP_eq : ∀ m < r - 1, (Polynomial.derivative P).coeff m =
      (Polynomial.derivative L * P).coeff m := by
    intro m hm
    have hdP : Polynomial.derivative P = Polynomial.derivative L *
        (∑ k ∈ Finset.range (r - 1), Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) * L ^ k) := by
      dsimp only [P]
      have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr1).symm
      rw [hr_eq, map_sum, Finset.sum_range_succ']
      simp only [pow_zero, mul_one, Polynomial.derivative_C, add_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow]
      have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hC : Polynomial.C ((1 : ℚ) / ((k + 1).factorial : ℚ)) *
          Polynomial.C ((k + 1 : ℕ) : ℚ) = Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) := by
        rw [← map_mul, Nat.factorial_succ, Nat.cast_mul]; congr 1; field_simp [hk1, hkf]
      calc Polynomial.C ((1 : ℚ) / ((k + 1).factorial : ℚ)) *
              (↑(k + 1) * L ^ k * Polynomial.derivative L)
          = Polynomial.derivative L *
              ((Polynomial.C ((1 : ℚ) / ((k + 1).factorial : ℚ)) *
                Polynomial.C ((k + 1 : ℕ) : ℚ)) * L ^ k) := by
            rw [Polynomial.C_eq_natCast]; ring
        _ = Polynomial.derivative L * (Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) * L ^ k) := by
            rw [hC]
    rw [hdP, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    congr 1
    dsimp only [P]
    have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr1).symm
    conv_rhs => rw [hr_eq, Finset.sum_range_succ]
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul,
      coeff_pow_eq_zero_of_lt hL0 (by omega : ab.2 < r - 1), mul_zero, add_zero]
  have hrec : ∀ m < r - 1,
      ((m : ℚ) + 1) * P.coeff (m + 1) + (m : ℚ) * P.coeff m = P.coeff m := by
    intro m hm
    have h1 : ((1 + Polynomial.X) * Polynomial.derivative P).coeff m =
        ((1 + Polynomial.X) * (Polynomial.derivative L * P)).coeff m := by
      rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun ab hab => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      rw [hdP_eq ab.2 (by omega)]
    have h2 : ((1 + Polynomial.X) * (Polynomial.derivative L * P)).coeff m = P.coeff m := by
      rw [← mul_assoc, hdL, sub_mul, one_mul, Polynomial.coeff_sub]
      have hneg0 : ((-Polynomial.X : Polynomial ℚ) ^ (r - 1) * P).coeff m = 0 := by
        rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        have hlt : ab.1 < r - 1 := by omega
        have hnegX : ((-Polynomial.X : Polynomial ℚ) ^ (r - 1)).coeff ab.1 = 0 := by
          rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← map_neg, ← map_pow,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
        rw [hnegX, zero_mul]
      rw [hneg0, sub_zero]
    rw [h2] at h1
    rw [add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_derivative] at h1
    have hXm : (Polynomial.X * Polynomial.derivative P).coeff m = (m : ℚ) * P.coeff m := by
      cases m with
      | zero => rw [Polynomial.coeff_X_mul_zero]; simp
      | succ m => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
    rw [hXm] at h1
    linarith
  have hP0 : P.coeff 0 = 1 := by
    dsimp only [P]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      rw [Polynomial.coeff_C_mul, coeff_pow_eq_zero_of_lt hL0 (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hPcoeff : ∀ m < r, P.coeff m = ((1 : Polynomial ℚ) + Polynomial.X).coeff m := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [hP0, Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.coeff_X_zero, add_zero]
    | succ m ih =>
      intro hm
      have hm' : m < r - 1 := by omega
      have hstep := hrec m hm'
      cases m with
      | zero =>
        rw [hP0] at hstep
        have hP1 : P.coeff 1 = 1 := by
          simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero] at hstep
          exact hstep
        rw [hP1, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
        norm_num
      | succ m =>
        have hzero_rhs : ((1 : Polynomial ℚ) + Polynomial.X).coeff (m + 2) = 0 := by
          rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
          simp
        rw [hzero_rhs]
        cases m with
        | zero =>
          have hP1 : P.coeff 1 = 1 := by
            have := ih (by omega)
            rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X] at this
            simpa using this
          rw [hP1] at hstep
          simp only [zero_add, Nat.cast_one, mul_one] at hstep
          linarith
        | succ m =>
          have hPm : P.coeff (m + 1 + 1) = 0 := by
            have := ih (by omega)
            rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X] at this
            simpa using this
          rw [hPm] at hstep
          have hpos : ((m + 1 + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
          have : (((m + 1 + 1 : ℕ) : ℚ) + 1) * P.coeff (m + 1 + 1 + 1) = 0 := by
            simpa [mul_zero, add_zero] using hstep
          exact (mul_eq_zero.mp this).resolve_left hpos
  rw [← haevalP, aeval_eq_sum_range_of_pow_eq_zero hxpow P]
  have heq : (∑ n ∈ Finset.range r, algebraMap ℚ Q (P.coeff n) * x ^ n) =
      Polynomial.aeval x ((1 : Polynomial ℚ) + Polynomial.X) := by
    rw [aeval_eq_sum_range_of_pow_eq_zero hxpow ((1 : Polynomial ℚ) + Polynomial.X)]
    exact Finset.sum_congr rfl fun n hn => by rw [hPcoeff n (Finset.mem_range.mp hn)]
  rw [heq, map_add, map_one, Polynomial.aeval_X]
  dsimp only [x]
  ring

private lemma artinHasse_eq_qExp {p : ℕ} [hp : Fact p.Prime] {Q : Type u}
    [CommRing Q] [Algebra ℚ Q] [Algebra (ZLoc p) Q] [IsScalarTower (ZLoc p) ℚ Q]
    {I_Q : Ideal Q} (hQ : IsNilpotent I_Q) {a : Q} (ha : a ∈ I_Q) :
    artinHasse p I_Q a = qExp (sInf {r : ℕ | 1 ≤ r ∧ I_Q ^ r = ⊥})
      (∑ m ∈ Finset.range (sInf {r : ℕ | 1 ≤ r ∧ I_Q ^ r = ⊥}),
        algebraMap ℚ Q ((1 : ℚ) / (p : ℚ) ^ m) * a ^ (p ^ m)) := by
  rcases nilpIdx_spec hQ with ⟨hr1, hr⟩
  set r := sInf {r : ℕ | 1 ≤ r ∧ I_Q ^ r = ⊥}
  have hapow : ∀ m ≥ r, a ^ m = 0 := fun m hm => pow_eq_zero_of_mem_nilpotent hr hm ha
  let L : Polynomial ℚ := artinHasseLogPoly p (r - 1)
  let P : Polynomial ℚ := ∑ k ∈ Finset.range r,
    Polynomial.C ((1 : ℚ) / (k.factorial : ℚ)) * L ^ k
  have haevalL : Polynomial.aeval a L =
      ∑ m ∈ Finset.range r, algebraMap ℚ Q ((1 : ℚ) / (p : ℚ) ^ m) * a ^ (p ^ m) := by
    dsimp only [L, artinHasseLogPoly]
    rw [Nat.sub_add_cancel hr1, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Polynomial.aeval_C, Polynomial.aeval_X]
  have haevalP : Polynomial.aeval a P = qExp r (Polynomial.aeval a L) := by
    dsimp only [P, qExp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Polynomial.aeval_C]
  rw [← haevalL, ← haevalP, aeval_eq_sum_range_of_pow_eq_zero hapow P]
  rw [artinHasse_eq_sum_of_pow_eq_bot hQ hr ha]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnr : n ≤ r - 1 := by
    have := Finset.mem_range.mp hn; omega
  have hcoeff : artinHasseCoeff p n = P.coeff n := by
    rw [artinHasseCoeff_eq_of_le hp.out.two_le hnr, Nat.sub_add_cancel hr1]
  have halg : algebraMap (ZLoc p) Q (ratToZLoc p (artinHasseCoeff p n)) =
      algebraMap ℚ Q (artinHasseCoeff p n) := by
    rw [IsScalarTower.algebraMap_apply (ZLoc p) ℚ Q]
    congr 1
    exact ratToZLoc_coe (artinHasseCoeff_mem_ZLoc p n)
  rw [halg, hcoeff]

private lemma ghostComponent_mem_ideal {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
    {N : Ideal R} {x : WittVector p R} (hx : ∀ n, x.coeff n ∈ N) (n : ℕ) :
    WittVector.ghostComponent n x ∈ N := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
  refine N.sum_mem fun i _ => ?_
  simp only [map_mul, map_pow, MvPolynomial.aeval_X]
  exact N.mul_mem_left _ (Ideal.pow_le_self (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    (Ideal.pow_mem_pow (hx i) _))

private lemma ghostComponent_eq_zero_of_ge {p : ℕ} [hp : Fact p.Prime] {R : Type u} [CommRing R]
    {N : Ideal R} {r M n : ℕ} (hr : N ^ r = ⊥) {x : WittVector p R}
    (hxN : ∀ k, x.coeff k ∈ N) (hM : ∀ k, M ≤ k → x.coeff k = 0) (hn : M + r ≤ n) :
    WittVector.ghostComponent n x = 0 := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [map_mul, map_pow, MvPolynomial.aeval_X]
  by_cases hk : M ≤ k
  · rw [hM k hk, zero_pow (pow_ne_zero _ hp.out.ne_zero), mul_zero]
  · have hnk : r ≤ p ^ (n - k) := by
      have : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
      exact le_trans this (le_trans (Nat.pow_le_pow_left hp.out.two_le r)
        (Nat.pow_le_pow_right hp.out.pos (by omega)))
    rw [pow_eq_zero_of_mem_nilpotent hr hnk (hxN k), mul_zero]

private def ghostLogSum (p : ℕ) [Fact p.Prime] {Q : Type u} [CommRing Q] [Algebra ℚ Q]
    (x : WittVector p Q) (L : ℕ) : Q :=
  ∑ n ∈ Finset.range L, algebraMap ℚ Q ((1 : ℚ) / (p : ℚ) ^ n) * WittVector.ghostComponent n x

private lemma ghostLogSum_mem {p : ℕ} [Fact p.Prime] {Q : Type u} [CommRing Q] [Algebra ℚ Q]
    {I_Q : Ideal Q} {x : WittVector p Q} (hx : ∀ n, x.coeff n ∈ I_Q) (L : ℕ) :
    ghostLogSum p x L ∈ I_Q :=
  I_Q.sum_mem fun n _ => I_Q.mul_mem_left _ (ghostComponent_mem_ideal hx n)

private lemma hexFun_eq_qExp_ghostLogSum {p : ℕ} [hp : Fact p.Prime] {Q : Type u}
    [CommRing Q] [Algebra ℚ Q] [Algebra (ZLoc p) Q] [IsScalarTower (ZLoc p) ℚ Q]
    {I_Q : Ideal Q} (hQ : IsNilpotent I_Q) {x : WittVector p Q} (hx : IsInWHat p I_Q x)
    {M L : ℕ} (hM : ∀ k, M ≤ k → x.coeff k = 0)
    (hL : M + sInf {r : ℕ | 1 ≤ r ∧ I_Q ^ r = ⊥} ≤ L) :
    hexFun p I_Q x = qExp (sInf {r : ℕ | 1 ≤ r ∧ I_Q ^ r = ⊥}) (ghostLogSum p x L) := by
  rcases nilpIdx_spec hQ with ⟨hr1, hr⟩
  set r := sInf {r : ℕ | 1 ≤ r ∧ I_Q ^ r = ⊥}
  rw [hexFun_eq_prod_of_le hQ hM]
  have hprod : (∏ k ∈ Finset.range M, artinHasse p I_Q (x.coeff k)) =
      ∏ k ∈ Finset.range M, qExp r
        (∑ m ∈ Finset.range r, algebraMap ℚ Q ((1 : ℚ) / (p : ℚ) ^ m) *
          (x.coeff k) ^ (p ^ m)) :=
    Finset.prod_congr rfl fun k _ => artinHasse_eq_qExp hQ (hx.1 k)
  rw [hprod, ← qExp_sum hr1 hr]
  · congr 1
    let g : ℕ × ℕ → Q := fun km =>
      algebraMap ℚ Q ((1 : ℚ) / (p : ℚ) ^ km.2) * (x.coeff km.1) ^ (p ^ km.2)
    have hRHS : ghostLogSum p x L =
        ∑ n ∈ Finset.range L, ∑ k ∈ Finset.range (n + 1), g (k, n - k) := by
      unfold ghostLogSum
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow, map_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      have hC : algebraMap ℚ Q ((1 : ℚ) / (p : ℚ) ^ n) *
          (algebraMap ℤ Q (p : ℤ)) ^ k =
          algebraMap ℚ Q ((1 : ℚ) / (p : ℚ) ^ (n - k)) := by
        have hZ : (algebraMap ℤ Q (p : ℤ)) ^ k = algebraMap ℚ Q ((p : ℚ) ^ k) := by
          simp
        rw [hZ, ← map_mul]
        congr 1
        have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
        have hsplit : (p : ℚ) ^ n = (p : ℚ) ^ (n - k) * (p : ℚ) ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkn]
        rw [hsplit]
        field_simp [hpQ]
      dsimp only [g]
      rw [← mul_assoc, hC]
    rw [hRHS]
    have hzero : ∀ k m, (M ≤ k ∨ r ≤ m) → g (k, m) = 0 := by
      intro k m h
      dsimp only [g]
      rcases h with hk | hm
      · rw [hM k hk, zero_pow (pow_ne_zero _ hp.out.ne_zero), mul_zero]
      · have hpm : r ≤ p ^ m := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
          (le_trans (Nat.pow_le_pow_left hp.out.two_le r)
            (Nat.pow_le_pow_right hp.out.pos hm))
        rw [pow_eq_zero_of_mem_nilpotent hr hpm (hx.1 k), mul_zero]
    rw [← Finset.sum_product']
    symm
    rw [Finset.sum_sigma']
    let S1 : Finset (Σ n : ℕ, ℕ) := (Finset.range L).sigma (fun n => Finset.range (n + 1))
    let S1' : Finset (Σ n : ℕ, ℕ) := S1.filter (fun nk => nk.2 < M ∧ nk.1 - nk.2 < r)
    have hsub : (∑ nk ∈ S1, g (nk.2, nk.1 - nk.2)) =
        ∑ nk ∈ S1', g (nk.2, nk.1 - nk.2) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun nk hnk hnot => ?_
      simp only [S1', Finset.mem_filter, not_and, not_lt] at hnot
      by_cases hk : nk.2 < M
      · exact hzero nk.2 (nk.1 - nk.2) (Or.inr (hnot hnk hk))
      · exact hzero nk.2 (nk.1 - nk.2) (Or.inl (not_lt.mp hk))
    rw [hsub]
    refine Finset.sum_bij (fun nk _ => (nk.2, nk.1 - nk.2)) ?_ ?_ ?_ ?_
    · intro nk hnk
      simp only [S1', S1, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hnk
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hnk.2.1, Finset.mem_range.mpr hnk.2.2⟩
    · intro x1 hx1 x2 hx2 heq
      simp only [S1', S1, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx1 hx2
      simp only [Prod.mk.injEq] at heq
      exact Sigma.ext (by omega) (heq_of_eq heq.1)
    · intro km hkm
      rcases Finset.mem_product.mp hkm with ⟨hk, hm⟩
      rw [Finset.mem_range] at hk hm
      refine ⟨⟨km.1 + km.2, km.1⟩, ?_, by simp⟩
      simp only [S1', S1, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
      omega
    · intro _ _; rfl
  · intro k _
    refine I_Q.sum_mem fun m _ => ?_
    exact I_Q.mul_mem_left _ (Ideal.pow_le_self (pow_ne_zero _ hp.out.ne_zero)
      (Ideal.pow_mem_pow (hx.1 k) _))

private lemma isInWHat_ghostEquiv_symm {p : ℕ} [hp : Fact p.Prime] {Q : Type u}
    [CommRing Q] [Invertible (p : Q)] {I_Q : Ideal Q} (hQ : IsNilpotent I_Q)
    {w : ℕ → Q} (hw : ∀ n, w n ∈ I_Q) {M : ℕ} (hM : ∀ n, M ≤ n → w n = 0) :
    IsInWHat p I_Q ((WittVector.ghostEquiv p Q).symm w) := by
  rcases nilpIdx_spec hQ with ⟨hr1, hr⟩
  set r := sInf {r : ℕ | 1 ≤ r ∧ I_Q ^ r = ⊥}
  have hcoeff : ∀ n, ((WittVector.ghostEquiv p Q).symm w).coeff n =
      MvPolynomial.aeval w (xInTermsOfW p Q n) := by
    intro n
    have h1 := congr_arg (MvPolynomial.aeval ((WittVector.ghostEquiv p Q).symm w).coeff)
      (bind₁_wittPolynomial_xInTermsOfW p Q n)
    simp only [MvPolynomial.aeval_bind₁, MvPolynomial.aeval_X] at h1
    have h2 : (fun k => MvPolynomial.aeval ((WittVector.ghostEquiv p Q).symm w).coeff
        (wittPolynomial p Q k)) = w := by
      funext k
      have hg : WittVector.ghostComponent k ((WittVector.ghostEquiv p Q).symm w) = w k :=
        congr_fun ((WittVector.ghostEquiv p Q).apply_symm_apply w) k
      rw [WittVector.ghostComponent_apply] at hg
      have hmap : MvPolynomial.aeval ((WittVector.ghostEquiv p Q).symm w).coeff
          (wittPolynomial p Q k) =
          MvPolynomial.aeval ((WittVector.ghostEquiv p Q).symm w).coeff
            (wittPolynomial p ℤ k) := by
        rw [← map_wittPolynomial p (algebraMap ℤ Q) k, MvPolynomial.aeval_map_algebraMap]
      rw [hmap, ← hg]
    rw [h2] at h1
    exact h1.symm
  refine ⟨fun n => ?_, ⟨M + r, fun n hn => ?_⟩⟩
  · rw [hcoeff n]
    exact aeval_mem_ideal_of_constantCoeff_zero (constantCoeff_xInTermsOfW p Q n) hw
  · rw [hcoeff n]
    have hrm : r * p ^ M ≤ p ^ n := by
      have hr2 : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
      have h2p : 2 ^ r ≤ p ^ (n - M) :=
        le_trans (Nat.pow_le_pow_left hp.out.two_le r)
          (Nat.pow_le_pow_right hp.out.pos (by omega))
      calc r * p ^ M ≤ p ^ (n - M) * p ^ M := Nat.mul_le_mul_right _ (le_trans hr2 h2p)
        _ = p ^ n := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    refine aeval_eq_zero_of_weighted hr (Nat.one_le_pow M p hp.out.pos) hrm
      (isWeightedHomogeneous_xInTermsOfW n) hw fun j hne => ?_
    have hjM : j < M := by
      by_contra hge; push Not at hge; exact hne (hM j hge)
    exact Nat.pow_le_pow_right hp.out.pos (le_of_lt hjM)

private lemma zinkExactSeq_of_algebra_rat (p : ℕ) [hp : Fact p.Prime] (Q : Type u)
    [CommRing Q] [Algebra ℚ Q] [Algebra (ZLoc p) Q] [IsScalarTower (ZLoc p) ℚ Q]
    (I_Q : Ideal Q) (hQ : IsNilpotent I_Q) :
    ZinkExactSeq p Q I_Q := by
  rcases nilpIdx_spec hQ with ⟨hr1, hr⟩
  set r := sInf {r : ℕ | 1 ≤ r ∧ I_Q ^ r = ⊥}
  have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let : Invertible (p : Q) :=
    { invOf := algebraMap ℚ Q (1 / (p : ℚ))
      invOf_mul_self := by
        have h : (p : Q) = algebraMap ℚ Q (p : ℚ) := by simp
        rw [h, ← map_mul, one_div_mul_cancel hpQ, map_one]
      mul_invOf_self := by
        have h : (p : Q) = algebraMap ℚ Q (p : ℚ) := by simp
        rw [h, ← map_mul, mul_one_div_cancel hpQ, map_one] }
  refine ⟨⟨isInWHat_zero p I_Q,
    fun _ _ hx hy => isInWHat_add hQ hx hy,
    fun _ hx => isInWHat_neg hQ hx,
    fun _ hx => isInWHat_verschiebung hx,
    fun _ hx => hexFun_mem_GmHat hQ hx,
    hexFun_zero hQ,
    ?_⟩,
    fun _ _ h0 => vSubId_eq_zero_imp h0,
    ?_,
    ?_⟩
  · intro x y hx hy
    have hxy := isInWHat_add hQ hx hy
    rcases hx with ⟨hxN, Mx, hMx⟩
    rcases hy with ⟨hyN, My, hMy⟩
    rcases hxy with ⟨hxyN, Mxy, hMxy⟩
    let L : ℕ := max (max Mx My) Mxy + r
    rw [hexFun_eq_qExp_ghostLogSum (L := L) hQ ⟨hxyN, Mxy, hMxy⟩ hMxy (by omega),
      hexFun_eq_qExp_ghostLogSum (L := L) hQ ⟨hxN, Mx, hMx⟩ hMx (by omega),
      hexFun_eq_qExp_ghostLogSum (L := L) hQ ⟨hyN, My, hMy⟩ hMy (by omega)]
    have hsum : ghostLogSum p (x + y) L = ghostLogSum p x L + ghostLogSum p y L := by
      unfold ghostLogSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_add, mul_add]
    rw [hsum, qExp_add hr (ghostLogSum_mem hxN L) (ghostLogSum_mem hyN L)]
  · intro x hx
    constructor
    · intro hhex
      rcases hx with ⟨hxN, Mx, hMx⟩
      let L : ℕ := Mx + r
      rw [hexFun_eq_qExp_ghostLogSum hQ ⟨hxN, Mx, hMx⟩ hMx le_rfl] at hhex
      have hlog0 : ghostLogSum p x L = 0 :=
        qExp_eq_one_imp hr1 hr (ghostLogSum_mem hxN L) hhex
      let w : ℕ → Q := fun n =>
        -((p : Q) ^ n) * ghostLogSum p x (n + 1)
      have hw : ∀ n, w n ∈ I_Q := fun n =>
        I_Q.mul_mem_left _ (ghostLogSum_mem hxN (n + 1))
      have hw_supp : ∀ n, L ≤ n → w n = 0 := by
        intro n hn
        dsimp only [w]
        have hgls : ghostLogSum p x (n + 1) = ghostLogSum p x L := by
          unfold ghostLogSum
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot => ?_
          rw [Finset.mem_range, not_lt] at hnot
          rw [ghostComponent_eq_zero_of_ge hr hxN hMx hnot, mul_zero]
        rw [hgls, hlog0, mul_zero]
      let y : WittVector p Q := (WittVector.ghostEquiv p Q).symm w
      refine ⟨y, isInWHat_ghostEquiv_symm hQ hw hw_supp, ?_⟩
      apply (WittVector.ghostEquiv p Q).injective
      ext n
      change WittVector.ghostComponent n (vSubId p y) = WittVector.ghostComponent n x
      unfold vSubId
      rw [map_sub]
      have hy_ghost : ∀ k, WittVector.ghostComponent k y = w k := fun k =>
        congr_fun ((WittVector.ghostEquiv p Q).apply_symm_apply w) k
      cases n with
      | zero =>
        rw [WittVector.ghostComponent_zero_verschiebung, hy_ghost 0]
        simp [w, ghostLogSum]
      | succ n =>
        rw [WittVector.ghostComponent_verschiebung, hy_ghost n, hy_ghost (n + 1)]
        dsimp only [w]
        have hsplit : ghostLogSum p x (n + 2) = ghostLogSum p x (n + 1) +
            algebraMap ℚ Q ((1 : ℚ) / (p : ℚ) ^ (n + 1)) *
              WittVector.ghostComponent (n + 1) x := by
          unfold ghostLogSum
          rw [Finset.sum_range_succ]
        rw [show n + 1 + 1 = n + 2 by omega, hsplit]
        have hmul : (p : Q) ^ (n + 1) * algebraMap ℚ Q ((1 : ℚ) / (p : ℚ) ^ (n + 1)) = 1 := by
          have h1 : (p : Q) ^ (n + 1) = algebraMap ℚ Q ((p : ℚ) ^ (n + 1)) := by simp
          rw [h1, ← map_mul, mul_one_div_cancel (pow_ne_zero _ hpQ), map_one]
        calc (p : Q) * (-((p : Q) ^ n) * ghostLogSum p x (n + 1)) -
              (-((p : Q) ^ (n + 1)) * (ghostLogSum p x (n + 1) +
                algebraMap ℚ Q (1 / (p : ℚ) ^ (n + 1)) *
                  WittVector.ghostComponent (n + 1) x))
            = ((p : Q) ^ (n + 1) * algebraMap ℚ Q (1 / (p : ℚ) ^ (n + 1))) *
                WittVector.ghostComponent (n + 1) x := by rw [pow_succ']; ring
          _ = WittVector.ghostComponent (n + 1) x := by rw [hmul, one_mul]
    · rintro ⟨y, hy, rfl⟩
      rcases hy with ⟨hyN, My, hMy⟩
      rcases hx with ⟨hxN, Mx, hMx⟩
      let L : ℕ := max Mx (My + 1) + r
      rw [hexFun_eq_qExp_ghostLogSum (L := L) hQ ⟨hxN, Mx, hMx⟩ hMx (by omega)]
      have hlog0 : ghostLogSum p (vSubId p y) L = 0 := by
        unfold ghostLogSum vSubId
        have hL1 : 1 ≤ L := by omega
        have hsub : (∑ n ∈ Finset.range L,
            algebraMap ℚ Q ((1 : ℚ) / (p : ℚ) ^ n) *
              WittVector.ghostComponent n (WittVector.verschiebung y - y)) =
            (∑ n ∈ Finset.range L,
              algebraMap ℚ Q ((1 : ℚ) / (p : ℚ) ^ n) *
                WittVector.ghostComponent n (WittVector.verschiebung y)) -
            (∑ n ∈ Finset.range L,
              algebraMap ℚ Q ((1 : ℚ) / (p : ℚ) ^ n) *
                WittVector.ghostComponent n y) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [map_sub, mul_sub]
        rw [hsub]
        have hLeq : L = (L - 1) + 1 := (Nat.sub_add_cancel hL1).symm
        conv_lhs =>
          rw [hLeq, Finset.sum_range_succ', Finset.sum_range_succ]
        rw [WittVector.ghostComponent_zero_verschiebung, mul_zero, add_zero]
        have hshift : (∑ n ∈ Finset.range (L - 1),
            algebraMap ℚ Q ((1 : ℚ) / (p : ℚ) ^ (n + 1)) *
              WittVector.ghostComponent (n + 1) (WittVector.verschiebung y)) =
            ∑ n ∈ Finset.range (L - 1),
              algebraMap ℚ Q ((1 : ℚ) / (p : ℚ) ^ n) * WittVector.ghostComponent n y := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [WittVector.ghostComponent_verschiebung, ← mul_assoc]
          congr 1
          have h1 : (p : Q) = algebraMap ℚ Q (p : ℚ) := by simp
          rw [h1, ← map_mul]
          congr 1
          rw [pow_succ]
          field_simp [hpQ]
        rw [hshift]
        have hlast : WittVector.ghostComponent (L - 1) y = 0 :=
          ghostComponent_eq_zero_of_ge hr hyN hMy (by omega)
        rw [hlast, mul_zero, add_zero, sub_self]
      rw [hlog0, qExp_zero hr1]
  · intro u hu
    let a : Q := qLog r u
    have ha : a ∈ I_Q := qLog_mem r hu
    let w : ℕ → Q := fun n => if n = 0 then a else 0
    have hw : ∀ n, w n ∈ I_Q := fun n => by
      dsimp only [w]; split_ifs; exacts [ha, I_Q.zero_mem]
    have hw_supp : ∀ n, 1 ≤ n → w n = 0 := fun n hn => by
      dsimp only [w]; rw [if_neg (by omega)]
    let x : WittVector p Q := (WittVector.ghostEquiv p Q).symm w
    have hx : IsInWHat p I_Q x := isInWHat_ghostEquiv_symm hQ hw hw_supp
    refine ⟨x, hx, ?_⟩
    rcases hx with ⟨hxN, Mx, hMx⟩
    let L : ℕ := Mx + r
    have hL1 : 1 ≤ L := by omega
    rw [hexFun_eq_qExp_ghostLogSum hQ ⟨hxN, Mx, hMx⟩ hMx le_rfl]
    have hlog : ghostLogSum p x L = a := by
      unfold ghostLogSum
      rw [Finset.sum_eq_single 0]
      · have hg0 : WittVector.ghostComponent 0 x = a := by
          have h := congr_fun ((WittVector.ghostEquiv p Q).apply_symm_apply w) 0
          change WittVector.ghostComponent 0 x = w 0 at h
          simpa [w] using h
        rw [hg0]; simp
      · intro n _ hn0
        have hgn : WittVector.ghostComponent n x = 0 := by
          have h := congr_fun ((WittVector.ghostEquiv p Q).apply_symm_apply w) n
          change WittVector.ghostComponent n x = w n at h
          simpa [w, hn0] using h
        rw [hgn, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [hlog, qExp_qLog hr1 hr hu]

/-! ### Section 4: Free presentation, torsion-free descent, quotient descent, and main theorem -/

private def augIdeal (S : Type*) [CommRing S] (σ : Type u) : Ideal (MvPolynomial σ S) :=
  RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ S →+* S)

private lemma mem_augIdeal_pow_iff {S : Type*} [CommRing S] {σ : Type u}
    (r : ℕ) (f : MvPolynomial σ S) :
    f ∈ (augIdeal S σ) ^ r ↔ ∀ d : σ →₀ ℕ, d.sum (fun _ k => k) < r → f.coeff d = 0 := by
  constructor
  · intro hf
    induction r generalizing f with
    | zero => intro d hd; omega
    | succ r ih =>
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro g hg h hh d hd
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        have hsum : ab.1.sum (fun _ k => k) + ab.2.sum (fun _ k => k) =
            d.sum (fun _ k => k) := by
          rw [← hab, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
        by_cases hb : ab.2 = 0
        · rw [hb]
          have hh0 : h.coeff 0 = 0 := by
            simpa [augIdeal, MvPolynomial.constantCoeff_eq] using hh
          rw [hh0, mul_zero]
        · have hb1 : 1 ≤ ab.2.sum (fun _ k => k) := by
            rcases Finsupp.support_nonempty_iff.mpr hb with ⟨i, hi⟩
            exact le_trans (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
              (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
          rw [ih g hg ab.1 (by omega), zero_mul]
      · intro f1 f2 h1 h2 d hd
        rw [MvPolynomial.coeff_add, h1 d hd, h2 d hd, add_zero]
  · intro h
    rw [f.as_sum]
    refine ((augIdeal S σ) ^ r).sum_mem fun d hd => ?_
    have hrd : r ≤ d.sum (fun _ k => k) := by
      by_contra hlt; push Not at hlt
      exact (MvPolynomial.mem_support_iff.mp hd) (h d hlt)
    rw [MvPolynomial.monomial_eq]
    refine ((augIdeal S σ) ^ r).mul_mem_left _ ?_
    refine (Ideal.pow_le_pow_right hrd) ?_
    exact prod_pow_mem_ideal_pow (fun i => by simp [augIdeal]) d

private lemma exists_free_presentation (p : ℕ) [Fact p.Prime] (R : Type u)
    [CommRing R] [Algebra (ZLoc p) R] (N : Ideal R) (hN : IsNilpotent N) :
    ∃ (P Q : Type u) (_ : CommRing P) (_ : Algebra (ZLoc p) P)
      (_ : CommRing Q) (_ : Algebra ℚ Q) (_ : Algebra (ZLoc p) Q)
      (_ : IsScalarTower (ZLoc p) ℚ Q)
      (I_P : Ideal P) (I_Q : Ideal Q)
      (φ : P →ₐ[ZLoc p] R) (ι : P →ₐ[ZLoc p] Q),
      IsNilpotent I_P ∧ IsNilpotent I_Q ∧
      (∀ x ∈ I_P, φ x ∈ N) ∧ (∀ y ∈ N, ∃ x ∈ I_P, φ x = y) ∧
      Function.Injective ι ∧ I_P = I_Q.comap ι.toRingHom := by
  rcases nilpIdx_spec hN with ⟨hr1, hr⟩
  set r := sInf {r : ℕ | 1 ≤ r ∧ N ^ r = ⊥}
  let IZ : Ideal (MvPolynomial (N : Type u) (ZLoc p)) := augIdeal (ZLoc p) N
  let IQ : Ideal (MvPolynomial (N : Type u) ℚ) := augIdeal ℚ N
  let P : Type u := MvPolynomial (N : Type u) (ZLoc p) ⧸ IZ ^ r
  let Q : Type u := MvPolynomial (N : Type u) ℚ ⧸ IQ ^ r
  let : CommRing P := Ideal.Quotient.commRing (IZ ^ r)
  let : Algebra (ZLoc p) P := Ideal.Quotient.algebra (ZLoc p)
  let : CommRing Q := Ideal.Quotient.commRing (IQ ^ r)
  let : Algebra ℚ Q := Ideal.Quotient.algebra ℚ
  let : Algebra (ZLoc p) Q := Ideal.Quotient.algebra (ZLoc p)
  have : IsScalarTower (ZLoc p) ℚ Q := inferInstance
  let I_P : Ideal P := Ideal.map (Ideal.Quotient.mk (IZ ^ r)) IZ
  let I_Q : Ideal Q := Ideal.map (Ideal.Quotient.mk (IQ ^ r)) IQ
  have hmk_IP : ∀ f : MvPolynomial (N : Type u) (ZLoc p),
      Ideal.Quotient.mk (IZ ^ r) f ∈ I_P ↔ f ∈ IZ := by
    intro f
    constructor
    · intro hf
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hf
      rcases hf with ⟨g, hg, hfg⟩
      have hsub : f - g ∈ IZ ^ r := Ideal.Quotient.eq.mp hfg.symm
      have hsub' : f - g ∈ IZ := Ideal.pow_le_self (by omega) hsub
      simpa using IZ.add_mem hsub' hg
    · exact fun hf => Ideal.mem_map_of_mem _ hf
  have hmk_IQ : ∀ f : MvPolynomial (N : Type u) ℚ,
      Ideal.Quotient.mk (IQ ^ r) f ∈ I_Q ↔ f ∈ IQ := by
    intro f
    constructor
    · intro hf
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hf
      rcases hf with ⟨g, hg, hfg⟩
      have hsub : f - g ∈ IQ ^ r := Ideal.Quotient.eq.mp hfg.symm
      have hsub' : f - g ∈ IQ := Ideal.pow_le_self (by omega) hsub
      simpa using IQ.add_mem hsub' hg
    · exact fun hf => Ideal.mem_map_of_mem _ hf
  let evR : MvPolynomial (N : Type u) (ZLoc p) →ₐ[ZLoc p] R :=
    MvPolynomial.aeval (fun v : N => (v : R))
  have hevR_IZ : ∀ f ∈ IZ, evR f ∈ N := fun f hf =>
    aeval_mem_ideal_of_constantCoeff_zero hf (fun v => v.2)
  have hevR_pow : ∀ f ∈ IZ ^ r, evR f = 0 := by
    intro f hf
    rw [mem_augIdeal_pow_iff] at hf
    rw [f.as_sum, map_sum]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hrd : r ≤ d.sum (fun _ k => k) := by
      by_contra hlt; push Not at hlt
      exact (MvPolynomial.mem_support_iff.mp hd) (hf d hlt)
    dsimp only [evR]
    rw [MvPolynomial.aeval_monomial]
    have hmem : d.prod (fun v k => (v : R) ^ k) ∈ N ^ r :=
      (Ideal.pow_le_pow_right hrd) (prod_pow_mem_ideal_pow (fun v => v.2) d)
    rw [hr, Ideal.mem_bot] at hmem
    rw [hmem, mul_zero]
  let φ : P →ₐ[ZLoc p] R := Ideal.Quotient.liftₐ (IZ ^ r) evR hevR_pow
  let mapZQ : MvPolynomial (N : Type u) (ZLoc p) →ₐ[ZLoc p] Q :=
    { toRingHom := (Ideal.Quotient.mk (IQ ^ r)).comp (MvPolynomial.map (ZLoc p).subtype)
      commutes' := fun c => by
        change Ideal.Quotient.mk (IQ ^ r)
          (MvPolynomial.map (ZLoc p).subtype (MvPolynomial.C c)) =
          Ideal.Quotient.mk (IQ ^ r) (MvPolynomial.C ((ZLoc p).subtype c))
        rw [MvPolynomial.map_C] }
  have hmapZQ_pow : ∀ f ∈ IZ ^ r, mapZQ f = 0 := by
    intro f hf
    rw [mem_augIdeal_pow_iff] at hf
    change Ideal.Quotient.mk (IQ ^ r) (MvPolynomial.map (ZLoc p).subtype f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_augIdeal_pow_iff]
    intro d hd
    rw [MvPolynomial.coeff_map, hf d hd, map_zero]
  let ι : P →ₐ[ZLoc p] Q := Ideal.Quotient.liftₐ (IZ ^ r) mapZQ hmapZQ_pow
  refine ⟨P, Q, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, I_P, I_Q, φ, ι, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨r, ?_⟩
    dsimp only [I_P]
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
    rfl
  · refine ⟨r, ?_⟩
    dsimp only [I_Q]
    rw [← Ideal.map_pow, Ideal.map_quotient_self]
    rfl
  · intro x hx
    rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
    exact hevR_IZ f ((hmk_IP f).mp hx)
  · intro y hy
    refine ⟨Ideal.Quotient.mk (IZ ^ r) (MvPolynomial.X ⟨y, hy⟩), ?_, ?_⟩
    · exact (hmk_IP _).mpr (by simp [IZ, augIdeal])
    · change evR (MvPolynomial.X ⟨y, hy⟩) = y
      simp [evR]
  · intro x1 x2 heq
    rcases Ideal.Quotient.mk_surjective x1 with ⟨f1, rfl⟩
    rcases Ideal.Quotient.mk_surjective x2 with ⟨f2, rfl⟩
    have h0 : ι (Ideal.Quotient.mk (IZ ^ r) (f1 - f2)) = 0 := by
      rw [map_sub, map_sub, heq, sub_self]
    change Ideal.Quotient.mk (IQ ^ r) (MvPolynomial.map (ZLoc p).subtype (f1 - f2)) = 0 at h0
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_augIdeal_pow_iff] at h0
    have hmem : f1 - f2 ∈ IZ ^ r := by
      rw [mem_augIdeal_pow_iff]
      intro d hd
      have hcd := h0 d hd
      rw [MvPolynomial.coeff_map] at hcd
      exact Subtype.ext hcd
    exact Ideal.Quotient.eq.mpr hmem
  · ext x
    rcases Ideal.Quotient.mk_surjective x with ⟨f, rfl⟩
    rw [Ideal.mem_comap, hmk_IP]
    change f ∈ IZ ↔ Ideal.Quotient.mk (IQ ^ r) (MvPolynomial.map (ZLoc p).subtype f) ∈ I_Q
    rw [hmk_IQ]
    simp only [IZ, IQ, augIdeal, RingHom.mem_ker, MvPolynomial.constantCoeff_map]
    exact ⟨fun h => by rw [h, map_zero], fun h => Subtype.ext h⟩

private lemma zinkExactSeq_of_injective (p : ℕ) [hp : Fact p.Prime] (P Q : Type u)
    [CommRing P] [Algebra (ZLoc p) P] [CommRing Q] [Algebra ℚ Q] [Algebra (ZLoc p) Q]
    [IsScalarTower (ZLoc p) ℚ Q] (J : Ideal P) (I_Q : Ideal Q) (ι : P →ₐ[ZLoc p] Q)
    (hQ : IsNilpotent I_Q) (hι : Function.Injective ι) (hJI : ∀ x ∈ J, ι x ∈ I_Q)
    (hExQ : ZinkExactSeq p Q I_Q) :
    ZinkExactSeq p P J := by
  rcases nilpIdx_spec hQ with ⟨rQ1, hrQ⟩
  set rQ := sInf {r : ℕ | 1 ≤ r ∧ I_Q ^ r = ⊥}
  have hJ_pow : J ^ rQ = ⊥ := by
    rw [eq_bot_iff]
    intro a ha
    rw [Ideal.mem_bot]
    apply hι
    rw [map_zero]
    have hmap : ι a ∈ I_Q ^ rQ := by
      have hle : Ideal.map ι.toRingHom J ≤ I_Q := Ideal.map_le_iff_le_comap.mpr hJI
      have h1 : ι a ∈ (Ideal.map ι.toRingHom J) ^ rQ := by
        rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha
      exact (ideal_pow_le_pow_left hle rQ) h1
    rw [hrQ, Ideal.mem_bot] at hmap
    exact hmap
  have hJ : IsNilpotent J := ⟨rQ, hJ_pow⟩
  have hhex_mul : ∀ x y, IsInWHat p J x → IsInWHat p J y →
      hexFun p J (x + y) = hexFun p J x * hexFun p J y := by
    intro x y hx hy
    apply hι
    rw [map_mul, map_hexFun ι hJ hQ hJI (isInWHat_add hJ hx hy),
      map_hexFun ι hJ hQ hJI hx, map_hexFun ι hJ hQ hJI hy, map_add]
    exact hExQ.1.2.2.2.2.2.2 _ _ (isInWHat_map hJI hx) (isInWHat_map hJI hy)
  refine ⟨⟨isInWHat_zero p J,
    fun _ _ hx hy => isInWHat_add hJ hx hy,
    fun _ hx => isInWHat_neg hJ hx,
    fun _ hx => isInWHat_verschiebung hx,
    fun _ hx => hexFun_mem_GmHat hJ hx,
    hexFun_zero hJ,
    hhex_mul⟩,
    fun _ _ h0 => vSubId_eq_zero_imp h0,
    ?_,
    ?_⟩
  · intro x hx
    constructor
    · intro hhex
      have hxQ : IsInWHat p I_Q (WittVector.map ι.toRingHom x) := isInWHat_map hJI hx
      have hhexQ : hexFun p I_Q (WittVector.map ι.toRingHom x) = 1 := by
        rw [← map_hexFun ι hJ hQ hJI hx, hhex, map_one]
      rcases (hExQ.2.2.1 _ hxQ).mp hhexQ with ⟨yQ, hyQ, hvQ⟩
      have hpull := vSubId_pullback_mem_range ι.toRingHom J hx.1 hvQ
      let y : WittVector p P := WittVector.mk p fun n => Classical.choose (hpull n)
      have hy_mem : ∀ n, y.coeff n ∈ J := fun n => (Classical.choose_spec (hpull n)).1
      have hy_map : WittVector.map ι.toRingHom y = yQ := by
        ext n
        rw [WittVector.map_coeff]
        exact (Classical.choose_spec (hpull n)).2
      have hy : IsInWHat p J y := by
        refine ⟨hy_mem, ?_⟩
        rcases hyQ.2 with ⟨M, hM⟩
        refine ⟨M, fun n hn => hι ?_⟩
        rw [map_zero]
        change ι.toRingHom (y.coeff n) = 0
        rw [← WittVector.map_coeff ι.toRingHom, hy_map, hM n hn]
      refine ⟨y, hy, ?_⟩
      apply WittVector.map_injective ι.toRingHom hι
      rw [← hvQ]
      unfold vSubId
      rw [map_sub, WittVector.map_verschiebung, hy_map]
    · rintro ⟨y, hy, rfl⟩
      apply hι
      rw [map_hexFun ι hJ hQ hJI hx, map_one]
      have hyQ : IsInWHat p I_Q (WittVector.map ι.toRingHom y) := isInWHat_map hJI hy
      have hv_eq : WittVector.map ι.toRingHom (vSubId p y) =
          vSubId p (WittVector.map ι.toRingHom y) := by
        unfold vSubId; rw [map_sub, WittVector.map_verschiebung]
      rw [hv_eq]
      exact (hExQ.2.2.1 _ (by rw [← hv_eq]; exact isInWHat_map hJI hx)).mpr ⟨_, hyQ, rfl⟩
  · have hsurj : ∀ d : ℕ, d < rQ →
        ∀ u : P, u - 1 ∈ J ^ (rQ - d) → ∃ x, IsInWHat p J x ∧ hexFun p J x = u := by
      intro d
      induction d with
      | zero =>
        intro _ u hu
        rw [Nat.sub_zero, hJ_pow, Ideal.mem_bot] at hu
        exact ⟨0, isInWHat_zero p J, by rw [hexFun_zero hJ, sub_eq_zero.mp hu]⟩
      | succ d ih =>
        intro hd u hu
        let k : ℕ := rQ - (d + 1)
        have hk1 : 1 ≤ k := by omega
        have hk_succ : k + 1 = rQ - d := by omega
        let a : P := u - 1
        have ha_k : a ∈ J ^ k := hu
        have ha_J : a ∈ J := Ideal.pow_le_self (by omega) ha_k
        let x1 : WittVector p P := WittVector.teichmuller p a
        have hx1 : IsInWHat p J x1 := isInWHat_teichmuller ha_J
        have hx1_neg : IsInWHat p J (-x1) := isInWHat_neg hJ hx1
        let v1 : P := hexFun p J x1
        let v1' : P := hexFun p J (-x1)
        have hv1_eq : v1 = artinHasse p J a := hexFun_teichmuller hJ a
        have hinv : v1 * v1' = 1 := by
          rw [← hhex_mul x1 (-x1) hx1 hx1_neg, add_neg_cancel, hexFun_zero hJ]
        let u' : P := u * v1'
        have hu' : u' - 1 ∈ J ^ (rQ - d) := by
          rw [← hk_succ]
          have hdiff : u' - 1 = -((artinHasse p J a - (1 + a)) * v1') := by
            have hu_eq : u = 1 + a := by dsimp only [a]; ring
            calc u * v1' - 1 = u * v1' - v1 * v1' := by rw [hinv]
              _ = (u - v1) * v1' := by ring
              _ = -((artinHasse p J a - (1 + a)) * v1') := by rw [hu_eq, hv1_eq]; ring
          rw [hdiff]
          exact (J ^ (k + 1)).neg_mem ((J ^ (k + 1)).mul_mem_right v1'
            (artinHasse_sub_one_sub_mem (p := p) hJ hk1 ha_k))
        rcases ih (by omega) u' hu' with ⟨x2, hx2, hx2_eq⟩
        refine ⟨x1 + x2, isInWHat_add hJ hx1 hx2, ?_⟩
        rw [hhex_mul x1 x2 hx1 hx2, hx2_eq]
        change v1 * (u * v1') = u
        calc v1 * (u * v1') = u * (v1 * v1') := by ring
          _ = u := by rw [hinv, mul_one]
    intro u hu
    have hrQ_sub : rQ - (rQ - 1) = 1 := by omega
    refine hsurj (rQ - 1) (by omega) u ?_
    rw [hrQ_sub, pow_one]
    exact hu

private lemma lift_isInWHat {p : ℕ} [Fact p.Prime] {P R : Type u} [CommRing P] [CommRing R]
    {I_P : Ideal P} {N : Ideal R} {φ : P →+* R}
    (hsurj : ∀ y ∈ N, ∃ x ∈ I_P, φ x = y)
    {x : WittVector p R} (hx : IsInWHat p N x) :
    ∃ xL : WittVector p P, IsInWHat p I_P xL ∧ WittVector.map φ xL = x := by
  rcases hx with ⟨hxN, M, hM⟩
  let f : ℕ → P := fun n =>
    if h : n < M then Classical.choose (hsurj (x.coeff n) (hxN n)) else 0
  refine ⟨WittVector.mk p f, ⟨fun n => ?_, ⟨M, fun n hn => ?_⟩⟩, ?_⟩
  · change f n ∈ I_P
    dsimp only [f]
    split_ifs with h
    · exact (Classical.choose_spec (hsurj (x.coeff n) (hxN n))).1
    · exact I_P.zero_mem
  · change f n = 0
    dsimp only [f]
    rw [dif_neg (not_lt.mpr hn)]
  · ext n
    rw [WittVector.map_coeff]
    change φ (f n) = x.coeff n
    dsimp only [f]
    split_ifs with h
    · exact (Classical.choose_spec (hsurj (x.coeff n) (hxN n))).2
    · rw [map_zero, hM n (not_lt.mp h)]

private lemma zinkExactSeq_of_surjective (p : ℕ) [Fact p.Prime] (P R : Type u)
    [CommRing P] [Algebra (ZLoc p) P] [CommRing R] [Algebra (ZLoc p) R]
    (I_P : Ideal P) (N : Ideal R) (φ : P →ₐ[ZLoc p] R)
    (hIP : IsNilpotent I_P) (hN : IsNilpotent N)
    (hmap : ∀ x ∈ I_P, φ x ∈ N) (hsurj : ∀ y ∈ N, ∃ x ∈ I_P, φ x = y)
    (hExK : ZinkExactSeq p P (I_P ⊓ RingHom.ker φ.toRingHom))
    (hExP : ZinkExactSeq p P I_P) :
    ZinkExactSeq p R N := by
  let K : Ideal P := I_P ⊓ RingHom.ker φ.toRingHom
  have hK_le : ∀ a ∈ K, a ∈ I_P := fun _ ha => ha.1
  have hK : IsNilpotent K := by
    rcases hIP with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    change K ^ k = ⊥
    rw [eq_bot_iff, ← show I_P ^ k = ⊥ from hk]
    exact ideal_pow_le_pow_left inf_le_left k
  have hhex_mul : ∀ x y, IsInWHat p N x → IsInWHat p N y →
      hexFun p N (x + y) = hexFun p N x * hexFun p N y := by
    intro x y hx hy
    rcases lift_isInWHat hsurj hx with ⟨xL, hxL, rfl⟩
    rcases lift_isInWHat hsurj hy with ⟨yL, hyL, rfl⟩
    rw [← map_add, ← map_hexFun φ hIP hN hmap (isInWHat_add hIP hxL hyL),
      ← map_hexFun φ hIP hN hmap hxL, ← map_hexFun φ hIP hN hmap hyL,
      ← map_mul, hExP.1.2.2.2.2.2.2 xL yL hxL hyL]
  refine ⟨⟨isInWHat_zero p N,
    fun _ _ hx hy => isInWHat_add hN hx hy,
    fun _ hx => isInWHat_neg hN hx,
    fun _ hx => isInWHat_verschiebung hx,
    fun _ hx => hexFun_mem_GmHat hN hx,
    hexFun_zero hN,
    hhex_mul⟩,
    fun _ _ h0 => vSubId_eq_zero_imp h0,
    ?_,
    ?_⟩
  · intro x hx
    constructor
    · intro hhex
      rcases lift_isInWHat hsurj hx with ⟨xL, hxL, rfl⟩
      let u : P := hexFun p I_P xL
      have huK : u ∈ GmHat K := by
        refine ⟨hExP.1.2.2.2.2.1 xL hxL, ?_⟩
        change φ (u - 1) = 0
        rw [map_sub, map_one, map_hexFun φ hIP hN hmap hxL, hhex, sub_self]
      rcases hExK.2.2.2 u huK with ⟨z, hzK, hz_eq⟩
      have hzP : IsInWHat p I_P z := ⟨fun n => (hzK.1 n).1, hzK.2⟩
      have hhex_z : hexFun p I_P z = u := by
        have hid := map_hexFun (AlgHom.id (ZLoc p) P) hK hIP hK_le hzK
        have hmap_id : WittVector.map (AlgHom.id (ZLoc p) P).toRingHom z = z := by
          ext n; simp
        rw [hmap_id] at hid
        rw [← hid, hz_eq]
        rfl
      have hneg_z : IsInWHat p I_P (-z) := isInWHat_neg hIP hzP
      have hxz : IsInWHat p I_P (xL + (-z)) := isInWHat_add hIP hxL hneg_z
      have hhex_xz : hexFun p I_P (xL + (-z)) = 1 := by
        have h1 : hexFun p I_P (xL + (-z)) = u * hexFun p I_P (-z) :=
          hExP.1.2.2.2.2.2.2 xL (-z) hxL hneg_z
        have h2 : u * hexFun p I_P (-z) = 1 := by
          rw [← hhex_z, ← hExP.1.2.2.2.2.2.2 z (-z) hzP hneg_z, add_neg_cancel, hexFun_zero hIP]
        rw [h1, h2]
      rcases (hExP.2.2.1 (xL + (-z)) hxz).mp hhex_xz with ⟨yL, hyL, hvy⟩
      refine ⟨WittVector.map φ.toRingHom yL, isInWHat_map hmap hyL, ?_⟩
      have hv_map : vSubId p (WittVector.map φ.toRingHom yL) =
          WittVector.map φ.toRingHom (vSubId p yL) := by
        unfold vSubId; rw [map_sub, WittVector.map_verschiebung]
      have hz_zero : WittVector.map φ.toRingHom z = 0 := by
        ext n
        rw [WittVector.map_coeff, WittVector.zero_coeff p R n]
        exact (hzK.1 n).2
      rw [hv_map, hvy, map_add, map_neg, hz_zero, neg_zero, add_zero]
    · rintro ⟨y, hy, rfl⟩
      rcases lift_isInWHat hsurj hy with ⟨yL, hyL, rfl⟩
      have hv_map : vSubId p (WittVector.map φ.toRingHom yL) =
          WittVector.map φ.toRingHom (vSubId p yL) := by
        unfold vSubId; rw [map_sub, WittVector.map_verschiebung]
      have hvP : IsInWHat p I_P (vSubId p yL) := by
        unfold vSubId
        rw [sub_eq_add_neg]
        exact isInWHat_add hIP (isInWHat_verschiebung hyL) (isInWHat_neg hIP hyL)
      rw [hv_map, ← map_hexFun φ hIP hN hmap hvP]
      have h1 : hexFun p I_P (vSubId p yL) = 1 :=
        (hExP.2.2.1 _ hvP).mpr ⟨yL, hyL, rfl⟩
      rw [h1, map_one]
  · intro u hu
    rcases hsurj (u - 1) hu with ⟨a, haP, ha_eq⟩
    let uP : P := 1 + a
    have huP : uP ∈ GmHat I_P := by
      change uP - 1 ∈ I_P
      simpa [uP] using haP
    rcases hExP.2.2.2 uP huP with ⟨xL, hxL, hxL_eq⟩
    refine ⟨WittVector.map φ.toRingHom xL, isInWHat_map hmap hxL, ?_⟩
    rw [← map_hexFun φ hIP hN hmap hxL, hxL_eq]
    dsimp only [uP]
    rw [map_add, map_one, ha_eq]
    ring

private lemma zinkExactSeq_unconditional (p : ℕ) [Fact p.Prime] (R : Type u)
    [CommRing R] [Algebra (ZLoc p) R] (N : Ideal R) (hN : IsNilpotent N) :
    ZinkExactSeq p R N := by
  rcases exists_free_presentation p R N hN with
    ⟨P, Q, _, _, _, _, _, _, I_P, I_Q, φ, ι, hIP, hIQ, hmap, hsurj, hι, hcomap⟩
  have hExQ : ZinkExactSeq p Q I_Q := zinkExactSeq_of_algebra_rat p Q I_Q hIQ
  have hIP_to_IQ : ∀ x ∈ I_P, ι x ∈ I_Q := fun x hx => by
    rw [hcomap] at hx; exact hx
  have hExP : ZinkExactSeq p P I_P :=
    zinkExactSeq_of_injective p P Q I_P I_Q ι hIQ hι hIP_to_IQ hExQ
  have hExK : ZinkExactSeq p P (I_P ⊓ RingHom.ker φ.toRingHom) :=
    zinkExactSeq_of_injective p P Q (I_P ⊓ RingHom.ker φ.toRingHom) I_Q ι hIQ hι
      (fun x hx => hIP_to_IQ x hx.1) hExQ
  exact zinkExactSeq_of_surjective p P R I_P N φ hIP hN hmap hsurj hExK hExP

theorem solution :
    ∀ (p : ℕ) [Fact p.Prime],
      (∀ n : ℕ, artinHasseCoeff p n ∈ ZLoc p) ∧
      (∀ (R : Type u) [CommRing R] [Algebra (ZLoc p) R] (N : Ideal R), IsNilpotent N →
        ∃ (P Q : Type u) (_ : CommRing P) (_ : Algebra (ZLoc p) P)
          (_ : CommRing Q) (_ : Algebra ℚ Q) (_ : Algebra (ZLoc p) Q)
          (_ : IsScalarTower (ZLoc p) ℚ Q)
          (I_P : Ideal P) (I_Q : Ideal Q)
          (φ : P →ₐ[ZLoc p] R) (ι : P →ₐ[ZLoc p] Q),
          IsNilpotent I_P ∧ IsNilpotent I_Q ∧
          (∀ x ∈ I_P, φ x ∈ N) ∧ (∀ y ∈ N, ∃ x ∈ I_P, φ x = y) ∧
          Function.Injective ι ∧ I_P = I_Q.comap ι.toRingHom) ∧
      (∀ (P Q : Type u) [CommRing P] [Algebra (ZLoc p) P]
          [CommRing Q] [Algebra ℚ Q] [Algebra (ZLoc p) Q] [IsScalarTower (ZLoc p) ℚ Q]
          (J : Ideal P) (I_Q : Ideal Q) (ι : P →ₐ[ZLoc p] Q),
          IsNilpotent I_Q → Function.Injective ι → (∀ x ∈ J, ι x ∈ I_Q) →
          ZinkExactSeq p Q I_Q → ZinkExactSeq p P J) ∧
      (∀ (P R : Type u) [CommRing P] [Algebra (ZLoc p) P]
          [CommRing R] [Algebra (ZLoc p) R]
          (I_P : Ideal P) (N : Ideal R) (φ : P →ₐ[ZLoc p] R),
          IsNilpotent I_P → IsNilpotent N →
          (∀ x ∈ I_P, φ x ∈ N) → (∀ y ∈ N, ∃ x ∈ I_P, φ x = y) →
          ZinkExactSeq p P (I_P ⊓ RingHom.ker φ.toRingHom) →
          ZinkExactSeq p P I_P → ZinkExactSeq p R N) ∧
      (∀ (R : Type u) [CommRing R] [Algebra (ZLoc p) R] (N : Ideal R), IsNilpotent N →
        ZinkExactSeq p R N) :=
  fun p _ =>
    ⟨artinHasseCoeff_mem_ZLoc p,
     exists_free_presentation p,
     zinkExactSeq_of_injective p,
     zinkExactSeq_of_surjective p,
     zinkExactSeq_unconditional p⟩

end

end OMA.P_mo_511783

theorem OMA.solution : type_of% @OMA.S_mo_511783.main :=
  OMA.P_mo_511783.solution
