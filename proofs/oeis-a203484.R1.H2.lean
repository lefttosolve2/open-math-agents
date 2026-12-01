import OMAReductions.R_oeis_a203484_R1

/-! The cubic generalized factorial has a superadditive valuation at every prime. The odd-prime calculation expands the Newton recurrence over partitions and isolates the extremal coefficient over the residue field. -/
open scoped Polynomial
section

open Polynomial Finset

namespace CubicFactorial

noncomputable def delta (P : ℚ[X]) := taylor 1 P - P

lemma q142 (P : ℚ[X]) (d : ℕ) (hd : P.natDegree = d + 1) :
    (delta P).natDegree = d ∧
    (delta P).leadingCoeff = (d + 1 : ℕ) * P.leadingCoeff := by
  have hc : (delta P).coeff d = (d + 1 : ℕ) * P.leadingCoeff := by
    have hdeg := natDegree_hasseDeriv_le P d
    rw [hd] at hdeg
    rw [delta, coeff_sub, taylor_coeff, eval_eq_sum_range' (n := 2) (by omega)]
    simp [Finset.sum_range_succ, hasseDeriv_coeff, Nat.add_comm 1 d,
      Nat.choose_succ_self_right, leadingCoeff, hd]
  have hn : P ≠ 0 := by intro h; simp [h] at hd
  have hz : (delta P).coeff d ≠ 0 := by
    rw [hc]; exact mul_ne_zero (by positivity) (leadingCoeff_ne_zero.mpr hn)
  have hle : (delta P).natDegree ≤ d := by
    by_contra! h
    have hb : (delta P).natDegree ≤ d+1 := by
      simpa [delta, hd] using natDegree_sub_le (taylor 1 P) P
    have he : (delta P).natDegree = P.natDegree := by omega
    have hh : (delta P).coeff P.natDegree = 0 := by rw [delta, coeff_sub, coeff_taylor_natDegree, coeff_natDegree, sub_self]
    rw [← he, coeff_natDegree, leadingCoeff_eq_zero] at hh
    simp [hh] at h
  have hnd := natDegree_eq_of_le_of_coeff_ne_zero hle hz
  exact ⟨hnd, by rw [← coeff_natDegree, hnd, hc]⟩

lemma q133 (Q : ℕ → ℚ[X]) (n : ℕ)
    (hQ : ∀ k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ)) :
    delta (Q (n+1)) = taylor 1 (X^3 * Q n) := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨k, rfl⟩
  simp only [Set.mem_ofPred_eq, delta, eval_sub, taylor_eval, eval_mul, eval_pow, eval_X]
  rw [← Nat.cast_succ, hQ, hQ, sum_Icc_succ_top (by omega : 1 ≤ k+1)]
  ring

theorem q113 (Q : ℕ → ℚ[X]) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ)) (n : ℕ) :
    (Q n).natDegree = 4*n ∧ (Q n).leadingCoeff * (4^n * n.factorial : ℚ) = 1 := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hne : Q n ≠ 0 := by intro h; simp [h] at ih
    have hR := q133 Q n (hQ n)
    have hdR : (delta (Q (n+1))).natDegree = 3 + 4*n := by
      rw [hR, natDegree_taylor, natDegree_mul (by simp) hne]; simp [ih.1]
    obtain ⟨d, hd⟩ : ∃ d, (Q (n+1)).natDegree = d+1 := by
      by_contra! he
      have hz : (Q (n+1)).natDegree = 0 := by
        cases h : (Q (n+1)).natDegree with
        | zero => rfl
        | succ j => exact (he j h).elim
      have hconst := eq_C_of_natDegree_eq_zero hz
      rw [hconst] at hdR
      simp [delta] at hdR
      omega
    obtain ⟨hdeg,hc⟩ := q142 _ _ hd
    have hd' : d = 3+4*n := by omega
    rw [hR, leadingCoeff_taylor, leadingCoeff_mul] at hc
    simp only [leadingCoeff_pow, leadingCoeff_X, one_pow, one_mul] at hc
    constructor
    · omega
    · rw [Nat.factorial_succ, pow_succ]; push_cast
      rw [hd'] at hc
      push_cast at hc
      linear_combination ih.2 - (4 ^ n * (n.factorial : ℚ)) * hc
/-- The leading coefficient supplies a divisor of the full coefficient denominator. -/
theorem q124 (Q : ℕ → ℚ[X]) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ)) (n : ℕ) :
    4^n * n.factorial ∣ (Finset.range ((Q n).natDegree + 1)).lcm
      (fun j => ((Q n).coeff j).den) := by
  let D : ℕ := 4^n * n.factorial
  have hD : D ≠ 0 := by dsimp [D]; positivity
  have hlead : (Q n).leadingCoeff = (D : ℚ)⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff (by exact_mod_cast hD : (D : ℚ) ≠ 0)).2
    simpa [D] using (q113 Q h0 hQ n).2
  have hden : ((Q n).coeff (Q n).natDegree).den = D := by
    rw [coeff_natDegree, hlead, Rat.inv_natCast_den]; simp [hD]
  change D ∣ _
  rw [← hden]
  exact Finset.dvd_lcm (f := fun j => ((Q n).coeff j).den) (Finset.mem_range.mpr (Nat.lt_succ_self _))
end CubicFactorial

end
open Finset PowerSeries
open scoped PowerSeries

namespace CubicFactorial

noncomputable def geom (c : ℚ) : ℚ⟦X⟧ := PowerSeries.mk (fun n => c^n)

lemma q127 (c : ℚ) : geom c * (1 - C c * X) = 1 := by
  ext n
  rw [mul_sub, mul_one, ← mul_assoc]
  cases n with
  | zero => simp [geom]
  | succ j => simp [coeff_succ_mul_X, geom, pow_succ]

lemma q138 (c : ℚ) : derivative ℚ (geom c) = C c * geom c * geom c := by
  have h := congrArg (derivative ℚ) (q127 c)
  simp [Derivation.leibniz, smul_eq_mul] at h
  calc
    derivative ℚ (geom c) = (derivative ℚ (geom c) * (1 - C c * X)) * geom c := by
      rw [mul_assoc, mul_comm (1 - C c * X), q127, mul_one]
    _ = _ := by linear_combination geom c * h

noncomputable def values (Q : ℕ → Polynomial ℚ) (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (Q n).eval k

noncomputable def moments (k : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => ∑ i ∈ Icc 1 k, ((i : ℚ)^3)^(n+1)

lemma q137 (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ)) (k : ℕ) :
    values Q (k+1) = values Q k * geom (((k+1 : ℕ) : ℚ)^3) := by
  let c : ℚ := ((k+1 : ℕ) : ℚ)^3
  have h : values Q (k+1) * (1 - C c * X) = values Q k := by
    ext n
    rw [mul_sub, mul_one, ← mul_assoc]
    cases n with
    | zero => simp [values, h0]
    | succ j =>
      simp only [map_sub, coeff_succ_mul_X, coeff_mul_C, values, coeff_mk]
      rw [hQ, hQ, sum_Icc_succ_top (by omega : 1 ≤ k+1)]
      dsimp [c]; ring
  change _ = _ * geom c
  rw [← h, mul_assoc, mul_comm (1 - C c * X), q127, mul_one]

lemma q128 (k : ℕ) :
    moments (k+1) = moments k + C (((k+1 : ℕ) : ℚ)^3) * geom (((k+1 : ℕ) : ℚ)^3) := by
  ext n
  simp only [map_add, coeff_C_mul, moments, geom, coeff_mk]
  rw [sum_Icc_succ_top (by omega : 1 ≤ k+1), pow_succ]; ring

theorem q125 (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ)) (k : ℕ) :
    derivative ℚ (values Q k) = values Q k * moments k := by
  induction k with
  | zero =>
    have h : values Q 0 = 1 := by
      ext n
      cases n with
      | zero => simp [values, h0]
      | succ j => simpa [values] using hQ j 0
    have hm : moments 0 = 0 := by ext; simp [moments]
    rw [h, hm, mul_zero, derivative_one]
  | succ k ih =>
    rw [q137 Q h0 hQ, q128, Derivation.leibniz, ih, q138]
    simp only [smul_eq_mul]
    ring

noncomputable def q22 (e : ℕ) : Polynomial ℚ :=
  ∑ i ∈ range (e+1), Polynomial.C (bernoulli' i * (e+1).choose i / (e+1)) *
    Polynomial.X^(e+1-i)

lemma q123 (k e : ℕ) : (q22 e).eval (k : ℚ) = ∑ i ∈ Icc 1 k, (i : ℚ)^e := by
  have hset : Icc 1 k = Ico 1 (k+1) := by ext i; simp
  rw [hset, sum_Ico_pow]
  simp only [q22, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  apply sum_congr rfl; intro i hi; ring

theorem q118 (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ)) (n : ℕ) :
    Q (n+1) * Polynomial.C (n+1 : ℚ) =
      ∑ ab ∈ antidiagonal n, Q ab.1 * q22 (3*(ab.2+1)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨k, rfl⟩
  have h := congrArg (PowerSeries.coeff n) (q125 Q h0 hQ k)
  rw [coeff_derivative, coeff_mul] at h
  simp only [Set.mem_ofPred_eq, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, q123]
  simpa only [values, moments, coeff_mk, ← pow_mul] using h

/-- The denominator of each Bernoulli number contains any fixed prime at most once. -/
lemma q18 (p : ℕ) [Fact p.Prime] (j : ℕ) :
    (p : ℚ) * bernoulli' j ∈ (Rat.padicValuation p).integer := by
  let A := (Rat.padicValuation p).integer
  change _ ∈ A
  rcases Nat.even_or_odd j with ⟨k,hk⟩ | hodd
  · rw [show j = 2*k by omega, bernoulli'_eq_bernoulli]
    simp only [pow_mul, neg_one_sq, one_pow, one_mul]
    obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
    set I := (range (2*k+2)).filter (fun q => q.Prime ∧ (q-1) ∣ 2*k) with hI
    have he : bernoulli (2*k) = (z : ℚ) - ∑ q ∈ I, (1 : ℚ) / q := by
      rw [eq_sub_iff_add_eq]; exact hz.symm
    rw [he, mul_sub, mul_sum]
    apply A.sub_mem (A.mul_mem (natCast_mem A _) (intCast_mem A _))
    apply A.sum_mem; intro q hq
    have hp : p.Prime := Fact.out
    have hqp := (Finset.mem_filter.mp hq).2.1
    by_cases h : p = q
    · subst q
      have hne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      simp [hne]
    · apply A.mul_mem (natCast_mem A _)
      apply Rat.padicValuation_le_one_iff.mpr
      rw [one_div, Rat.inv_natCast_den, if_neg hqp.ne_zero]
      exact fun hd => h ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hd)
  · by_cases h1 : j = 1
    · subst j; rw [bernoulli'_one]
      by_cases h : p = 2
      · subst p; norm_num
      · apply A.mul_mem (natCast_mem A _)
        apply Rat.padicValuation_le_one_iff.mpr
        norm_num
        exact fun hd => h ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hd)
    · rw [bernoulli'_eq_zero_of_odd hodd (by rcases hodd with ⟨k,hk⟩; omega), mul_zero]
      exact A.zero_mem

noncomputable def q1 (p : ℕ) [Fact p.Prime] : Subring (Polynomial ℚ) :=
  (Polynomial.mapRingHom (Rat.padicValuation p).integer.subtype).range

lemma q20 (p : ℕ) [Fact p.Prime] (a : ℚ)
    (ha : a ∈ (Rat.padicValuation p).integer) : Polynomial.C a ∈ q1 p :=
  ⟨Polynomial.C ⟨a,ha⟩, by simp⟩

lemma x_local (p : ℕ) [Fact p.Prime] : Polynomial.X ∈ q1 p :=
  ⟨Polynomial.X, by simp⟩

lemma q94 (p : ℕ) [Fact p.Prime] {P : Polynomial ℚ} (hP : P ∈ q1 p) (i : ℕ) :
    P.coeff i ∈ (Rat.padicValuation p).integer := by
  obtain ⟨P, rfl⟩ := hP
  simp

noncomputable def q37 (P : Polynomial ℚ) : ℕ :=
  (Finset.range (P.natDegree+1)).lcm (fun j => (P.coeff j).den)

lemma q33 (P : Polynomial ℚ) : q37 P ≠ 0 :=
  Finset.lcm_ne_zero_iff.mpr (fun _ _ => Rat.den_nz _)

lemma q64 (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ) (D : ℕ) (hD : D ≠ 0)
    (hP : Polynomial.C (D : ℚ) * P ∈ q1 p) :
    (q37 P).factorization p ≤ D.factorization p := by
  rw [q37, Finset.factorization_lcm (fun _ _ => Rat.den_nz _)]
  apply Finset.sup_le; intro i hi
  have hlocal := q94 p hP i
  rw [Polynomial.coeff_C_mul] at hlocal
  let c := P.coeff i
  have hunit : ¬ p ∣ ((D : ℚ) * c).den := Rat.padicValuation_le_one_iff.mp hlocal
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have he : ((D : ℚ) * c) * (D : ℚ)⁻¹ = c := by field_simp
  have hd := Rat.mul_den_dvd ((D : ℚ) * c) (D : ℚ)⁻¹
  rw [he, Rat.inv_natCast_den, if_neg hD] at hd
  have hf := (Nat.factorization_le_iff_dvd (Rat.den_nz c) (Nat.mul_ne_zero (Rat.den_nz _) hD)).mpr hd p
  simpa [Nat.factorization_mul (Rat.den_nz _) hD, Nat.factorization_eq_zero_of_not_dvd hunit] using hf

lemma q15 (p q : ℕ) [Fact p.Prime] (hq : ¬p ∣ q) :
    (q : ℚ)⁻¹ ∈ (Rat.padicValuation p).integer := by
  apply Rat.padicValuation_le_one_iff.mpr
  have h0 : q ≠ 0 := by rintro rfl; simp at hq
  rwa [Rat.inv_natCast_den, if_neg h0]

lemma q90 (p i : ℕ) [Fact p.Prime] (hp : 3 ≤ p) (hi : ¬(p-1) ∣ i) :
    bernoulli' i ∈ (Rat.padicValuation p).integer := by
  let A := (Rat.padicValuation p).integer
  change _ ∈ A
  rcases Nat.even_or_odd i with ⟨k,hk⟩ | ho
  · have hik : i = 2*k := by omega
    rw [hik] at hi ⊢
    rw [bernoulli'_eq_bernoulli]
    simp only [pow_mul, neg_one_sq, one_pow, one_mul]
    obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
    set I := (range (2*k+2)).filter (fun q => q.Prime ∧ (q-1) ∣ 2*k)
    have he : bernoulli (2*k) = (z : ℚ) - ∑ q ∈ I, (1 : ℚ) / q := by
      rw [eq_sub_iff_add_eq]; exact hz.symm
    rw [he]
    apply A.sub_mem (intCast_mem A _); apply A.sum_mem; intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨hq',hq''⟩
    rw [one_div]
    apply q15
    intro hd
    have h := (Nat.prime_dvd_prime_iff_eq Fact.out hq').mp hd
    exact hi (h ▸ hq'')
  · by_cases h : i = 1
    · subst i; rw [bernoulli'_one, one_div]
      exact q15 p 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    · rw [bernoulli'_eq_zero_of_odd ho (by rcases ho with ⟨a,ha⟩; omega)]
      exact A.zero_mem

lemma q112 (p d j : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (hd : 3*d+1=p ∨ 3*d+1=2*p) (hj : j < d) :
    q22 (3*j) ∈ q1 p := by
  let A := (Rat.padicValuation p).integer
  let N := 3*j+1
  have hN0 : 0 < N := by dsimp [N]; omega
  have hN : N < 2*p-1 := by dsimp [N]; omega
  have hnot : ¬p ∣ N := by
    rintro ⟨k,hk⟩
    have : k ≤ 1 := by by_contra! hh; have := Nat.mul_le_mul_left p hh; omega
    dsimp [N] at hk
    interval_cases k <;> simp_all <;> omega
  rw [q22]
  apply (q1 p).sum_mem; intro i hi
  have hiN : i < N := mem_range.mp hi
  apply (q1 p).mul_mem _ ((q1 p).pow_mem (x_local p) _)
  apply q20
  rw [div_eq_mul_inv]
  apply A.mul_mem _ (by exact_mod_cast q15 p N hnot)
  by_cases h0 : i=0
  · subst i; simp [bernoulli'_zero]
  by_cases hbad : (p-1) ∣ i
  · have he : i = p-1 := by
      obtain ⟨k,hk⟩ := hbad
      have hpos : k ≠ 0 := by rintro rfl; simp_all
      have hsmall : k ≤ 1 := by
        by_contra! hh
        have := Nat.mul_le_mul_left (p-1) hh
        omega
      have : k=1 := by omega
      simpa [this] using hk
    subst i
    have hNge : p ≤ N := by omega
    have hres : N % p < p-1 := by
      rw [Nat.mod_eq_sub_mod hNge, Nat.mod_eq_of_lt (by omega)]
      omega
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=N) (k:=p-1) (p:=p)
    rw [Nat.mod_eq_of_lt (by omega : p-1<p), Nat.choose_eq_zero_of_lt hres, zero_mul] at hl
    have hdiv : p ∣ N.choose (p-1) := Nat.modEq_zero_iff_dvd.mp hl
    obtain ⟨t,ht⟩ := hdiv
    change bernoulli' (p-1) * (N.choose (p-1) : ℚ) ∈ A
    rw [ht, Nat.cast_mul, ← mul_assoc, mul_comm (bernoulli' _)]
    exact A.mul_mem (q18 p _) (natCast_mem A _)
  · exact A.mul_mem (q90 p i (by omega) hbad) (natCast_mem A _)

lemma q32 (p u n : ℕ) [Fact p.Prime] (hn : 0<n) (hsize : n<p^(u+1)) :
    ((p : ℚ)^u / n) ∈ (Rat.padicValuation p).integer := by
  have hp : p.Prime := Fact.out
  obtain ⟨e,m,hpm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hmp : 0 < m := by apply Nat.pos_of_ne_zero; rintro rfl; exact hpm (dvd_zero p)
  have heu : e≤u := by
    have hle : p^e ≤ n := he ▸ Nat.le_mul_of_pos_right _ hmp
    have := (pow_lt_pow_iff_right₀ hp.one_lt).mp (lt_of_le_of_lt hle hsize)
    omega
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le heu
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hmp.ne'
  have hrewrite : ((p : ℚ)^(e+v)/n) = p^v * (m : ℚ)⁻¹ := by
    rw [he, Nat.cast_mul, Nat.cast_pow, pow_add]; field_simp
  rw [hrewrite]
  exact Subring.mul_mem _ (Subring.pow_mem _ (natCast_mem _ p) _) (q15 p m hpm)

noncomputable def q3 (p k j : ℕ) : Polynomial ℚ :=
  Polynomial.C ((p : ℚ)^k / j) * q22 (3*j)

lemma q17 (p k j : ℕ) [Fact p.Prime]
    (h : ∀ i < 3*j+1, (p : ℚ)^k / (j * (3*j+1)) *
      (bernoulli' i * (↑((3*j+1).choose i) : ℚ)) ∈ (Rat.padicValuation p).integer) :
    q3 p k j ∈ q1 p := by
  rw [q3, q22, Finset.mul_sum]
  apply (q1 p).sum_mem; intro i hi
  rw [← mul_assoc, ← map_mul]
  apply (q1 p).mul_mem _ ((q1 p).pow_mem (x_local p) _)
  apply q20
  convert h i (Finset.mem_range.mp hi) using 1
  push_cast; simp only [div_eq_mul_inv, mul_inv_rev]; ring

lemma q80 (p k j : ℕ) [Fact p.Prime] (hj : 0<j)
    (hb : (p : ℚ)^k / (j * (3*j+1)) ∈ (Rat.padicValuation p).integer) :
    q3 p (k+1) j ∈ q1 p := by
  apply q17; intro i hi
  have h := Subring.mul_mem _ (Subring.mul_mem _ hb (q18 p i))
    (natCast_mem (Rat.padicValuation p).integer ((3*j+1).choose i))
  convert h using 1; rw [pow_succ]; ring

lemma q24 (p N i : ℕ) [Fact p.Prime] (hp : 3≤p)
    (hbad : i ≠ 0 → (p-1) ∣ i → p ∣ N.choose i) :
    bernoulli' i * (N.choose i : ℚ) ∈ (Rat.padicValuation p).integer := by
  by_cases h0 : i=0
  · subst i; simp [bernoulli'_zero]
  by_cases h : (p-1) ∣ i
  · obtain ⟨t,ht⟩ := hbad h0 h
    rw [ht,Nat.cast_mul,←mul_assoc,mul_comm (bernoulli' _)]
    exact Subring.mul_mem _ (q18 p i) (natCast_mem _ _)
  · exact Subring.mul_mem _ (q90 p i hp h) (natCast_mem _ _)

lemma q131 (p N i : ℕ) [Fact p.Prime] (hp : 5≤p)
    (hN : N≤3*p+1) (hr : N%p≤1) (hi : i<N) (hi0 : i≠0) (hpi : p-1 ∣ i) :
    p ∣ N.choose i := by
  obtain ⟨a,rfl⟩ := hpi
  have ha : a≤3 := by
    by_contra! h
    have hle := Nat.mul_le_mul_left (p-1) h
    omega
  have hdigit : 1 < ((p-1)*a)%p := by
    interval_cases a
    · simp at hi0
    · simp [Nat.mod_eq_of_lt (by omega : p-1<p)]; omega
    · have he : (p-1)*2 = p+(p-2) := by omega
      rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
    · have he : (p-1)*3 = p + (p + (p-3)) := by omega
      rw [he, Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
  have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=N) (k:=(p-1)*a) (p:=p)
  rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt hr hdigit), zero_mul] at hl
  exact Nat.modEq_zero_iff_dvd.mp hl

lemma q98 (p k j : ℕ) [Fact p.Prime] (hp : 5≤p) (hN : 3*j+1≤3*p+1)
    (hr : (3*j+1)%p≤1)
    (hden : (p : ℚ)^k / (j*(3*j+1)) ∈ (Rat.padicValuation p).integer) :
    q3 p k j ∈ q1 p := by
  apply q17; intro i hi
  exact Subring.mul_mem _ hden
    (q24 p _ _ (by omega) (fun hi0 hpi => q131 p _ i hp hN hr hi hi0 hpi))

lemma q134 (p d : ℕ) [Fact p.Prime] (hp : 5≤p) (hd : 3*d+1=p ∨ 3*d+1=2*p) :
    q3 p 1 d ∈ q1 p := by
  have hdu : ¬p ∣ d := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hpq : (p : ℚ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply q98 p 1 d hp (by omega)
  · rcases hd with hd|hd <;> simp [hd]
  · rcases hd with hd | hd
    · have h : 3*(d : ℚ)+1 = p := by exact_mod_cast hd
      rw [h,pow_one, div_mul_eq_div_div_swap, div_self hpq, one_div]
      exact q15 p d hdu
    · have h : 3*(d : ℚ)+1 = 2*p := by exact_mod_cast hd
      have he : (p : ℚ)^1 / (d*(3*d+1)) = (d : ℚ)⁻¹ * (2 : ℚ)⁻¹ := by
        rw [h]; field_simp
      rw [he]
      exact Subring.mul_mem _ (q15 p d hdu) (q15 p 2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))

lemma q136 (p : ℕ) [Fact p.Prime] (hp : 5≤p) :
    q3 p 1 p ∈ q1 p := by
  have hu : ¬p ∣ 3*p+1 := by simp [Nat.dvd_add_right (dvd_mul_left p 3), (Fact.out : p.Prime).not_dvd_one]
  have hpq : (p : ℚ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply q98 p 1 p hp le_rfl
  · simp [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1<p)]
  · have he : (p : ℚ)^1 / (p*(3*p+1)) = ((3*p+1 : ℕ) : ℚ)⁻¹ := by
      push_cast; field_simp
    rw [he]; exact q15 p _ hu

lemma q74 (p k j : ℕ) [Fact p.Prime] (hj : 0<j)
    (hjlt : j<p^(k+1)) (hNlt : 3*j+1<p^(k+1)) :
    q3 p (k+1) j ∈ q1 p := by
  apply q80 p k j hj
  have he : ((3*j+1 : ℕ) : ℚ) = 3*(j : ℚ)+1 := by push_cast; ring
  by_cases hd : p ∣ j
  · have hN : ¬p ∣ 3*j+1 := by
      rw [Nat.dvd_add_right (dvd_mul_of_dvd_right hd 3)]
      exact (Fact.out : p.Prime).not_dvd_one
    rw [← he, div_mul_eq_div_div, div_eq_mul_inv _ (↑(3*j+1) : ℚ)]
    exact Subring.mul_mem _ (q32 p k j hj hjlt) (q15 p _ hN)
  · rw [← he, mul_comm (j:ℚ), div_mul_eq_div_div, div_eq_mul_inv _ (j:ℚ)]
    exact Subring.mul_mem _ (q32 p k _ (by omega) hNlt) (q15 p j hd)

local instance fivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩

lemma q102 : q3 5 2 8 ∈ q1 5 := by
  apply q17
  intro i hi
  have hdiv (hi0 : i≠0) : 5 ∣ (25 : ℕ).choose i :=
    Nat.Prime.dvd_choose_pow (p:=5) (n:=2) (by decide) hi0 (by norm_num at hi ⊢; omega)
  have h := q24 5 25 i (by decide) (fun hi0 _ => hdiv hi0)
  norm_num only [Nat.reduceMul, Nat.reduceAdd] at *
  simpa only [one_div, Nat.cast_ofNat] using Subring.mul_mem _ (q15 5 8 (by decide)) h

lemma q135 (p k : ℕ) (hp : 5≤p) (hk : 3≤k) : 3*(k+1)*p ≤ p^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have := Nat.mul_le_mul hp hp
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul_right p (by omega)
  | succ k hk ih =>
    rw [pow_succ]
    calc
      3*(k+1+1)*p ≤ (3*(k+1)*p)*2 := by nlinarith
      _ ≤ p^k*p := Nat.mul_le_mul ih (by omega)

lemma q30 (p d j : ℕ) [Fact p.Prime] (hp : 5≤p)
    (hd : 3*d+1=p ∨ 3*d+1=2*p) (hj : 0<j) :
    q3 p (j/d) j ∈ q1 p := by
  have hd0 : 0<d := by omega
  have hrem := Nat.mod_lt j hd0
  have hparts := Nat.mod_add_div j d
  generalize h : j/d = k
  rw [h] at hparts
  rcases k with _ | k
  · have hjd : j<d := by simp at hparts; omega
    rw [q3, pow_zero, one_div]
    exact (q1 p).mul_mem (q20 p _ (q15 p j
      (Nat.not_dvd_of_pos_of_lt hj (by omega)))) (q112 p d j hp hd hjd)
  · cases k with
    | zero =>
      change q3 p 1 j ∈ _
      by_cases hfirst : j=d
      · simpa [hfirst] using q134 p d hp hd
      by_cases hprime : j=p
      · simpa [hprime] using q136 p hp
      have hj2 : j<2*p := by simp at hparts; omega
      have hN4 : 3*j+1<4*p := by simp at hparts; omega
      have hju : ¬p ∣ j := by
        rintro ⟨a,ha⟩
        have h2 : a≤1 := by by_contra! hb; have := Nat.mul_le_mul_left p hb; omega
        interval_cases a <;> simp_all
      have hNu : ¬p ∣ 3*j+1 := by
        rintro ⟨a,ha⟩
        have h4 : a≤3 := by by_contra! hb; have := Nat.mul_le_mul_left p hb; omega
        interval_cases a <;> simp_all <;> omega
      apply q80 p 0 j hj
      have he : (p : ℚ)^0 / (j*(3*j+1)) = (j : ℚ)⁻¹ * ((3*j+1 : ℕ) : ℚ)⁻¹ := by
        push_cast; simp [mul_comm]
      rw [he]; exact Subring.mul_mem _ (q15 p j hju) (q15 p _ hNu)
    | succ k =>
      have hsize : j < (k+3)*d := by
        calc
          j = j%d + (k+2)*d := by simpa [Nat.mul_comm] using hparts.symm
          _ < d + (k+2)*d := Nat.add_lt_add_right hrem _
          _ = _ := by ring
      by_cases h25 : p=5 ∧ j=8
      · obtain ⟨rfl,rfl⟩ := h25
        have hd3 : d=3 := by omega
        have hk : k=0 := by subst d; norm_num at h; omega
        simpa [hk] using q102
      have hNb : 3*j+1 < p^(k+2) := by
        cases k with
        | zero =>
          norm_num at hsize ⊢
          by_cases h5 : p=5
          · subst p; norm_num; omega
          · have h6 : 6≤p := by omega
            have h6p := Nat.mul_le_mul_right p h6
            rw [pow_two]; omega
        | succ k =>
          have hk : 3 ≤ k+1+2 := by omega
          have hdb : d ≤ p := by omega
          have hjp := Nat.mul_le_mul_left (k+1+3) hdb
          have hbig := q135 p (k+1+2) hp hk
          calc
            3*j+1 < 3*((k+1+3)*p) := by omega
            _ = 3*((k+1+2)+1)*p := by ring
            _ ≤ _ := hbig
      exact q74 p (k+1) j hj (lt_trans (by omega : j < 3*j+1) hNb) hNb

local instance threePrime : Fact (Nat.Prime 3) := ⟨by decide⟩

lemma q140 (q : ℕ) (hq : 3≤q) : 2*q+1 < 3^(q-1) := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    have he : q+1-1=(q-1)+1 := by omega
    rw [he, pow_succ]; omega

lemma q62 (j : ℕ) (hj : 4≤j) :
    q3 3 (j/2-1) j ∈ q1 3 := by
  have he : j/2-1=(j/2-2)+1 := by omega
  rw [he]
  apply q80 3 (j/2-2) j (by omega)
  have he' : (3:ℚ)^(j/2-2)/(j*(3*j+1)) =
      ((3:ℚ)^(j/2-2)/j)*((3*j+1 : ℕ) : ℚ)⁻¹ := by
    push_cast; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  norm_num only [Nat.cast_ofNat]
  rw [he']
  apply Subring.mul_mem _ _ (q15 3 (3*j+1) (by omega))
  by_cases h6 : 6≤j
  · apply q32 3 _ j (by omega)
    rw [←he]; have := q140 (j/2) (by omega); omega
  · have hunit : ¬3 ∣ j := by omega
    have hzero : j/2-2=0 := by omega
    simpa [hzero, one_div] using q15 3 j hunit

lemma q86 : q3 3 0 1 ∈ q1 3 := by
  apply q17
  intro i hi
  have h := q24 3 4 i (by decide) (by
    intro hi0 hi2
    norm_num at hi
    interval_cases i <;> norm_num [Nat.choose] at *)
  norm_num only [Nat.reduceMul,Nat.reduceAdd] at *
  have hu := Subring.mul_mem _ (q15 3 4 (by decide)) h
  simpa only [Nat.cast_ofNat, one_div] using hu

lemma q38 : q3 3 1 2 ∈ q1 3 := by
  apply q80 3 0 2 (by decide)
  convert q15 3 14 (by decide) using 1 <;> norm_num

lemma q70 : q3 3 1 3 ∈ q1 3 := by
  apply q17
  intro i hi
  have h := q24 3 10 i (by decide) (by
    intro hi0 hi2
    norm_num at hi
    interval_cases i <;> norm_num [Nat.choose] at *)
  norm_num only [Nat.reduceMul,Nat.reduceAdd] at *
  have hu := Subring.mul_mem _ (q15 3 10 (by decide)) h
  simpa only [Nat.cast_ofNat, one_div] using hu


end CubicFactorial

open PowerSeries Finset
open scoped PowerSeries

namespace CubicFactorial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

noncomputable def q45 (j : ℕ) (b : R) : R⟦X⟧ :=
  (rescale b (exp R)).subst ((X : R⟦X⟧)^j)

theorem q83 {j : ℕ} (hj : j ≠ 0) (b : R) (k : ℕ) :
    coeff k (q45 j b) = if j ∣ k then
      b^(k/j) * algebraMap ℚ R (1 / (k/j).factorial) else 0 := by
  simp [q45, coeff_subst_X_pow hj, coeff_rescale]

lemma q101 (b : R) :
    derivative R (rescale b (exp R)) = rescale b (exp R) * C b := by
  ext n
  have h := congrArg (coeff n) (derivative_exp R)
  rw [coeff_derivative] at h
  rw [coeff_derivative, coeff_mul_C, coeff_rescale, coeff_rescale, pow_succ]
  linear_combination (b ^ n * b) * h

lemma q114 {j : ℕ} (hj : j≠0) (b : R) :
    derivative R (q45 j b) = q45 j b * (C ((j : R)*b) * X^(j-1)) := by
  have hg : HasSubst ((X : R⟦X⟧)^j) := .X_pow hj
  rw [q45, derivative_subst hg, q101, subst_mul hg, show (C b).subst (X^j : R⟦X⟧) = C b from subst_C b]
  simp [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_mul]
  ring

theorem q106 (s : Finset ℕ) (b : ℕ → R) (hs : 0 ∉ s) :
    derivative R (∏ j ∈ s, q45 j (b j)) =
      (∏ j ∈ s, q45 j (b j)) *
        ∑ j ∈ s, C ((j : R)*b j) * X^(j-1) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
    have hne : j≠0 := by rintro rfl; simp at hs
    have hs' : 0 ∉ s := fun h => hs (Finset.mem_insert_of_mem h)
    rw [prod_insert hj, sum_insert hj, Derivation.leibniz, q114 hne, ih hs']
    simp only [smul_eq_mul]; ring

omit [Algebra ℚ R] in
lemma q119 (a : ℕ → R) {k N : ℕ} (hk : k<N) :
    coeff k (∑ j ∈ Icc 1 N, C (a j) * X^(j-1)) = a (k+1) := by
  rw [map_sum, Finset.sum_eq_single (k+1)]
  · simp [coeff_C_mul]
  · intro j hj hne
    have hj' := (Finset.mem_Icc.mp hj).1
    rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
  · simp [show k+1 ≤ N by omega]

/-- A Newton recurrence determines the coefficients through the chosen truncation order. -/
theorem q71 [IsDomain R] [CharZero R] (a b : ℕ → R)
    (h0 : a 0=1)
    (hrec : ∀ k, a (k+1) * (k+1 : R) =
      ∑ ij ∈ antidiagonal k, a ij.1 * ((ij.2+1 : ℕ) * b (ij.2+1)))
    (N k : ℕ) (hk : k≤N) :
    coeff k (∏ j ∈ Icc 1 N, q45 j (b j)) = a k := by
  let P := ∏ j ∈ Icc 1 N, q45 j (b j)
  change coeff k P = a k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [h0, coeff_zero_eq_constantCoeff, show P = _ by rfl, map_prod]
      apply Finset.prod_eq_one; intro j hj
      have hj' := (Finset.mem_Icc.mp hj).1
      rw [← coeff_zero_eq_constantCoeff, q83 (by omega)]
      simp
    | succ k =>
      apply mul_right_cancel₀ (show (k : R)+1≠0 by exact_mod_cast (Nat.succ_ne_zero k))
      rw [← coeff_derivative, hrec]
      have h := q106 (Icc 1 N) b (by simp)
      change derivative R P = P * _ at h
      rw [h, coeff_mul]
      apply Finset.sum_congr rfl; intro ij hij
      have he : ij.1+ij.2=k := by simpa using hij
      rw [ih _ (by omega) (by omega), q119 (fun j => (j : R)*b j) (by omega)]
      
theorem q89 [IsDomain R] [CharZero R] (a b : ℕ → R)
    (h0 : a 0=1)
    (hrec : ∀ k, a (k+1) * (k+1 : R) =
      ∑ ij ∈ antidiagonal k, a ij.1 * ((ij.2+1 : ℕ) * b (ij.2+1)))
    (n : ℕ) :
    a n = ∑ l ∈ (Icc 1 n).finsuppAntidiag n, ∏ j ∈ Icc 1 n,
      if j ∣ l j then b j^(l j / j) * algebraMap ℚ R (1/(l j / j).factorial) else 0 := by
  rw [← q71 a b h0 hrec n n le_rfl, PowerSeries.coeff_prod]
  apply Finset.sum_congr rfl; intro l hl
  apply Finset.prod_congr rfl; intro j hj
  exact q83 (by have := (Finset.mem_Icc.mp hj).1; omega) _ _

omit [CommRing R] [Algebra ℚ R] in
theorem q75 (p d s t q : ℕ) [Fact p.Prime]
    (hd : d ≤ p-1) (hs : s ≤ q) (ht : t < d*(q-s+1)) :
    s + padicValNat p s.factorial + padicValNat p t.factorial ≤
    q + padicValNat p q.factorial := by
  have hs' : padicValNat p s.factorial ≤ padicValNat p q.factorial := by
    rw [← Nat.factorization_def _ Fact.out, ← Nat.factorization_def _ Fact.out]
    exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
      (Nat.factorial_dvd_factorial hs) p
  have ht' : padicValNat p t.factorial ≤ q-s := by
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp
    · have hl := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p htpos.ne'
      have hb := Nat.mul_le_mul_right (q-s+1) hd
      by_contra! hh
      have hm := Nat.mul_le_mul_left (p-1) hh
      change (p-1)*(q-s+1) ≤ (p-1)*padicValNat p t.factorial at hm
      exact (not_lt_of_ge hm) (lt_of_lt_of_le (lt_trans hl ht) hb)
  omega

/-- Predicted odd-prime pole order at total weight n. -/
def q5 (p d n : ℕ) : ℕ :=
  n/d + padicValNat p (n/d).factorial

theorem q7 (p : ℕ) [Fact p.Prime] {a b : ℕ} (h : a≤b) :
    padicValNat p a.factorial ≤ padicValNat p b.factorial := by
  rw [← Nat.factorization_def _ Fact.out, ← Nat.factorization_def _ Fact.out]
  exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
    (Nat.factorial_dvd_factorial h) p

theorem q65 (p d a b : ℕ) [Fact p.Prime] :
    q5 p d a + q5 p d b ≤ q5 p d (a+b) := by
  have hq : a/d+b/d ≤ (a+b)/d := Nat.div_add_div_le_add_div
  have hprod : (a/d).factorial * (b/d).factorial ∣ ((a+b)/d).factorial :=
    (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial hq)
  have hval := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _)).mpr hprod p
  simp only [Nat.factorization_def _ (Fact.out : p.Prime), padicValNat.mul (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)] at hval
  unfold q5; omega

theorem q91 (p d j m : ℕ) [Fact p.Prime] (hd : 0<d) (hsmall : d ≤ p-1)
    (hj : 0<j) :
    (j/d)*m + padicValNat p m.factorial ≤ q5 p d (j*m) := by
  let q := (j*m)/d
  have hq : (j/d)*m ≤ q := by
    apply (Nat.le_div_iff_mul_le hd).2
    calc
      j / d * m * d = (j / d * d) * m := by ring
      _ ≤ j*m := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  by_cases h : j<d
  · rw [Nat.div_eq_of_lt h, zero_mul, zero_add]
    have ht : m < d*(q-0+1) := by
      simp only [Nat.sub_zero, Nat.mul_add, Nat.mul_one]
      have he := Nat.mod_add_div (j*m) d
      have hr := Nat.mod_lt (j*m) hd
      have hm : m ≤ j*m := Nat.le_mul_of_pos_left _ hj
      dsimp [q]; omega
    simpa [q5,q] using q75 p d 0 m q hsmall (Nat.zero_le _) ht
  · have hk : 1 ≤ j/d := (Nat.le_div_iff_mul_le hd).2 (by omega)
    have hm : m ≤ q := (Nat.le_mul_of_pos_left _ hk).trans hq
    exact Nat.add_le_add hq (q7 p hm)

theorem q34 {ι : Type*} (p d : ℕ) [Fact p.Prime] (hd : 0<d) (hsmall : d≤p-1)
    (s : Finset ι) (j m : ι → ℕ) (hj : ∀ i ∈ s, 0<j i) :
    (∑ i ∈ s, (((j i)/d)*(m i) + padicValNat p (m i).factorial)) ≤
      q5 p d (∑ i ∈ s, j i*m i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (Nat.add_le_add (q91 p d _ _ hd hsmall (hj _ (mem_insert_self _ _)))
      (ih fun t ht => hj t (mem_insert_of_mem ht))).trans (q65 p d _ _)

lemma q28 (p a b : ℕ) [Fact p.Prime] :
    padicValNat p a.factorial + padicValNat p b.factorial ≤ padicValNat p (a+b).factorial := by
  have h := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _)).mpr (Nat.factorial_mul_factorial_dvd_factorial_add a b) p
  simpa only [Nat.factorization_def _ (Fact.out : p.Prime), padicValNat.mul (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)] using h

theorem q51 {ι : Type*} (p : ℕ) [Fact p.Prime] (u : Finset ι)
    (m s t : ι → ℕ) (h : ∀ i ∈ u, m i ≤ s i ∨ m i ≤ t i) :
    (∑ i ∈ u, padicValNat p (m i).factorial) ≤
      padicValNat p (∑ i ∈ u, s i).factorial + padicValNat p (∑ i ∈ u, t i).factorial := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | insert i u hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi]
    have hprev := ih (fun a ha => h a (mem_insert_of_mem ha))
    have hs := q28 p (s i) (∑ a ∈ u, s a)
    have ht := q28 p (t i) (∑ a ∈ u, t a)
    rcases h i (mem_insert_self i u) with h | h
    · have := q7 p h; omega
    · have := q7 p h; omega

lemma q66 {j d : ℕ} (hj : 0<j) (hd : 2≤d) :
    1 ≤ j/d+j%d ∧ (j/d+j%d=1 ↔ j=1 ∨ j=d) := by
  have he := Nat.mod_add_div j d
  constructor
  · by_cases h : j<d
    · rw [Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,zero_add]; omega
    · have hq : 1≤j/d := (Nat.le_div_iff_mul_le (by omega : 0<d)).2 (by omega)
      exact hq.trans (Nat.le_add_right _ _)
  · constructor
    · intro h
      rcases Nat.eq_zero_or_pos (j/d) with z | hp
      · rw [z, mul_zero, add_zero] at he
        omega
      · have hq : j/d=1 := by omega
        have hr : j%d=0 := by omega
        rw [hq,hr,mul_one,zero_add] at he
        exact Or.inr he.symm
    · rintro (rfl|rfl)
      · rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      · simp [Nat.div_self (by omega : 0<j)]

end CubicFactorial
namespace CubicFactorial

noncomputable def q19 (j : ℕ) : Polynomial ℚ :=
    Polynomial.C (j : ℚ)⁻¹ * q22 (3*j)

theorem q88 (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) =
      ∑ i ∈ Finset.Icc 1 k, (i : ℚ)^3 * (Q j).eval (i : ℚ)) (n : ℕ) :
    Q n = ∑ l ∈ (Finset.Icc 1 n).finsuppAntidiag n, ∏ j ∈ Finset.Icc 1 n,
      if j ∣ l j then q19 j^(l j / j) *
        algebraMap ℚ (Polynomial ℚ) (1/(l j/j).factorial) else 0 := by
  apply q89 Q q19 h0
  intro k
  convert q118 Q h0 hQ k using 1
  · simp [map_add, Polynomial.C_eq_natCast]
  · apply Finset.sum_congr rfl; intro ij hij
    have he : (↑(ij.2+1) : Polynomial ℚ) * q19 (ij.2+1) =
        q22 (3*(ij.2+1)) := by
      unfold q19
      rw [← mul_assoc, ← Polynomial.C_eq_natCast, ← map_mul]
      rw [mul_inv_cancel₀ (by positivity), map_one, one_mul]
    rw [he]
end CubicFactorial
namespace CubicFactorial

lemma q92 (p k : ℕ) [Fact p.Prime] :
    (p : Polynomial ℚ)^k ∈ q1 p :=
  (q1 p).pow_mem (natCast_mem _ p) _

lemma q54 (p n : ℕ) [Fact p.Prime] (hn : n≠0) :
    (p : ℚ)^(padicValNat p n) / n ∈ (Rat.padicValuation p).integer := by
  have hp : p.Prime := Fact.out
  have he : (p : ℚ)^padicValNat p n * (Nat.divMaxPow n p : ℚ) = n := by
    exact_mod_cast Nat.pow_padicValNat_mul_divMaxPow p n
  have hu := q15 p _ (Nat.not_dvd_divMaxPow hp.one_lt hn)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [←he, div_mul_eq_div_div, div_self (pow_ne_zero _ hp0), one_div]
  exact hu

lemma q35 (p k j : ℕ) :
    q3 p k j = (p : Polynomial ℚ)^k * q19 j := by
  unfold q3 q19
  rw [←mul_assoc, ←Polynomial.C_eq_natCast, ←map_pow, ←map_mul, div_eq_mul_inv]

lemma q110 (p j a b : ℕ) [Fact p.Prime] (hab : a≤b)
    (h : q3 p a j ∈ q1 p) : q3 p b j ∈ q1 p := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [q35] at h ⊢
  rw [Nat.add_comm, pow_add, mul_assoc]
  exact (q1 p).mul_mem (q92 p t) h

lemma q16 (j : ℕ) (hj : 0<j) : q3 3 (j/2) j ∈ q1 3 := by
  by_cases h : 4≤j
  · exact q110 _ _ _ _ (Nat.sub_le _ _) (q62 j h)
  interval_cases j
  · exact q86
  · exact q38
  · exact q70

lemma q95 (p d j m : ℕ) [Fact p.Prime]
    (h : q3 p (j/d) j ∈ q1 p) :
    (p : Polynomial ℚ)^((j/d)*m+padicValNat p m.factorial) *
      (q19 j^m * algebraMap ℚ (Polynomial ℚ) (1/m.factorial)) ∈ q1 p := by
  have ha := (q1 p).pow_mem h m
  rw [q35, mul_pow, ←pow_mul] at ha
  have hb := q20 p _ (q54 p m.factorial (Nat.factorial_ne_zero _))
  rw [div_eq_mul_inv, map_mul, map_pow, Polynomial.C_eq_natCast] at hb
  have hab := (q1 p).mul_mem ha hb
  rw [pow_add, Polynomial.algebraMap_eq, one_div]
  convert hab using 1 <;> ring

lemma q12 (p d n : ℕ) [Fact p.Prime] (hd : 0<d) (hdp : d≤p-1)
    (hb : ∀ j, 0<j → q3 p (j/d) j ∈ q1 p)
    (l : ℕ →₀ ℕ) (hl : l ∈ (Icc 1 n).finsuppAntidiag n) :
    (p : Polynomial ℚ)^(q5 p d n) * (∏ j ∈ Icc 1 n, if j ∣ l j then
      q19 j^(l j/j) * algebraMap ℚ (Polynomial ℚ) (1/(l j/j).factorial) else 0)
      ∈ q1 p := by
  classical
  by_cases h : ∀ j ∈ Icc 1 n, j ∣ l j
  · let m := fun j => l j/j
    let e := fun j => (j/d)*m j + padicValNat p (m j).factorial
    have hsum : (∑ j ∈ Icc 1 n, j*m j) = n := by
      convert (mem_finsuppAntidiag.mp hl).1 using 1
      exact sum_congr rfl fun j hj => Nat.mul_div_cancel' (h j hj)
    have he := q34 p d hd hdp (Icc 1 n) id m (fun j hj => (mem_Icc.mp hj).1)
    change (∑ j ∈ Icc 1 n, e j) ≤ q5 p d (∑ j ∈ Icc 1 n, j*m j) at he
    rw [hsum] at he
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le he
    rw [ht, Nat.add_comm, pow_add, mul_assoc]
    apply (q1 p).mul_mem (q92 p t)
    rw [←prod_pow_eq_pow_sum, ←prod_mul_distrib]
    apply (q1 p).prod_mem
    intro j hj
    rw [if_pos (h j hj)]
    exact q95 p d j _ (hb _ (mem_Icc.mp hj).1)
  · push_neg at h
    obtain ⟨j,hj,hbad⟩ := h
    rw [prod_eq_zero hj (if_neg hbad), mul_zero]
    exact (q1 p).zero_mem

theorem q84 (p d : ℕ) [Fact p.Prime] (hd : 0<d) (hdp : d≤p-1)
    (hb : ∀ j, 0<j → q3 p (j/d) j ∈ q1 p)
    (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q j).eval (i : ℚ)) (n : ℕ) :
    (q37 (Q n)).factorization p ≤ q5 p d n := by
  have hp : p.Prime := Fact.out
  rw [←Nat.factorization_pow_self (n:=q5 p d n) hp]
  apply q64 p (Q n) _ (pow_ne_zero _ hp.ne_zero)
  rw [Nat.cast_pow, map_pow, Polynomial.C_eq_natCast, q88 Q h0 hQ n, Finset.mul_sum]
  exact (q1 p).sum_mem fun l hl => q12 p d n hd hdp hb l hl

theorem odd_denom_upper_all (p d : ℕ) [Fact p.Prime]
    (hd : (p=3 ∧ d=2) ∨ (5≤p ∧ (3*d+1=p ∨ 3*d+1=2*p)))
    (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q j).eval (i : ℚ)) (n : ℕ) :
    (q37 (Q n)).factorization p ≤ n/d + padicValNat p (n/d).factorial := by
  rcases hd with ⟨rfl,rfl⟩ | ⟨hp,hd⟩
  · exact q84 3 2 (by decide) (by decide) q16 Q h0 hQ n
  · exact q84 p d (by omega) (by omega)
      (fun j hj => q30 p d j hp hd hj) Q h0 hQ n

end CubicFactorial
namespace CubicFactorial

/-- A maximal replacement with parts d and 1 loses at most one d. -/
lemma extremal_large_prime (p d s h r : ℕ) [Fact p.Prime] (hp : 5≤p)
    (hd : 3*d+1=p ∨ 3*d+1=2*p) (hr : r<d)
    (he : s + padicValNat p s.factorial + padicValNat p (d*h+r).factorial =
      (s+h) + padicValNat p (s+h).factorial) :
    h=0 ∨ (h=1 ∧ p≤d+r ∧ ¬ p ∣ s+1) := by
  have hmono := q7 p (Nat.le_add_right s h)
  have hneed : h ≤ padicValNat p (d*h+r).factorial := by omega
  have hlim : h≤1 := by
    by_contra! hh
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2≤h by omega)
    have hd0 : 0<d := by omega
    have hh0 : 0<h := by omega
    have ht0 : d*h+r ≠ 0 := by positivity
    have hleg := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p ht0
    have hbound := Nat.mul_le_mul_left (p-1) hneed
    have hkbound := Nat.mul_le_mul_right k (show d ≤ p-1 by omega)
    rw [hk, Nat.mul_add, Nat.mul_add] at hbound
    rw [hk, Nat.mul_add] at hleg
    omega
  rcases Nat.eq_zero_or_pos h with h | hh
  · exact Or.inl h
  have h1 : h=1 := by omega
  subst h
  simp only [mul_one] at hneed he
  have hpdr : p≤d+r := by
    by_contra! hn
    have hz := padicValNat.eq_zero_of_not_dvd (show ¬p ∣ (d+r).factorial from
      fun h => (not_le.mpr hn) ((Fact.out : p.Prime).dvd_factorial.mp h))
    omega
  have hsmall : d+r < 2*p := by omega
  have ht := padicValNat_factorial_mul_add (p:=p) (n:=d+r-p) 1 (by omega)
  rw [mul_one, Nat.add_sub_of_le hpdr] at ht
  have hbase := padicValNat_factorial_mul (p:=p) 1
  simp at hbase
  have hq := padicValNat.mul (p:=p) (Nat.succ_ne_zero s) (Nat.factorial_ne_zero s)
  rw [Nat.factorial_succ, hq, ht, hbase] at he
  refine Or.inr ⟨rfl,hpdr,?_⟩
  intro hdv
  have hz : padicValNat p s.succ=0 := by omega
  rcases padicValNat.eq_zero_iff.mp hz with hx | hx | hx <;> first | omega | exact hx hdv

lemma q120 (s h r : ℕ) (hr : r≤1)
    (he : s + padicValNat 3 s.factorial + padicValNat 3 (2*h+r).factorial =
      (s+h) + padicValNat 3 (s+h).factorial) :
    h=0 ∨ (h=1 ∧ r=1 ∧ ¬ 3 ∣ s+1) := by
  have hsmall : padicValNat 3 (2*h+r).factorial ≤ h := by
    by_cases hz : 2*h+r = 0
    · simp [hz]
    · have hleg := sub_one_mul_padicValNat_factorial_lt_of_ne_zero 3 hz
      omega
  have hmon := q7 3 (Nat.le_add_right s h)
  have ht : padicValNat 3 (2*h+r).factorial = h := by omega
  have hq : padicValNat 3 (s+h).factorial = padicValNat 3 s.factorial := by omega
  have hsum := q28 3 s h
  have hf : padicValNat 3 (Nat.factorial 3)=1 := by
    simpa using padicValNat_factorial_mul (p:=3) 1
  have hless : h≤2 := by
    by_contra! hn
    have hm := q7 3 (show 3≤h by omega)
    omega
  interval_cases h
  · exact Or.inl rfl
  · have hu : ¬3 ∣ s+1 := by
      rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)] at hq
      intro hdiv
      have hz : padicValNat 3 s.succ=0 := by omega
      rcases padicValNat.eq_zero_iff.mp hz with hx | hx | hx <;> first | omega | exact hx hdiv
    refine Or.inr ⟨rfl,?_,hu⟩
    interval_cases r
    · have hz := padicValNat.eq_zero_of_not_dvd (p:=3) (n:=Nat.factorial 2) (by decide)
      change padicValNat 3 (Nat.factorial 2)=1 at ht
      omega
    · rfl
  · have hfive := padicValNat_factorial_mul_add (p:=3) (n:=2) 1 (by decide)
    change padicValNat 3 (Nat.factorial 5) = padicValNat 3 (Nat.factorial 3) at hfive
    have hm := q7 3 (show 2*2+r≤5 by omega)
    omega

end CubicFactorial
namespace CubicFactorial

abbrev q29 (p : ℕ) [Fact p.Prime] := (Rat.padicValuation p).integer

local instance pIntegersLocal (p : ℕ) [Fact p.Prime] : IsLocalRing (q29 p) :=
  inferInstanceAs (IsLocalRing (Rat.padicValuation p).valuationSubring)

abbrev q50 (p : ℕ) [Fact p.Prime] := IsLocalRing.ResidueField (q29 p)

noncomputable def q105 (p : ℕ) [Fact p.Prime] :
    Polynomial (q29 p) ≃+* q1 p := by
  let f := Polynomial.mapRingHom (q29 p).subtype
  apply RingEquiv.ofBijective f.rangeRestrict
  constructor
  · intro a b h
    exact Polynomial.map_injective _ Subtype.val_injective (congrArg Subtype.val h)
  · rintro ⟨x,u,hu⟩
    exact ⟨u, Subtype.ext hu⟩

noncomputable def q2 (p : ℕ) [Fact p.Prime] :
    q1 p →+* Polynomial (q50 p) :=
  (Polynomial.mapRingHom (IsLocalRing.residue (q29 p))).comp (q105 p).symm.toRingHom

lemma q77 (p : ℕ) [Fact p.Prime] (P : q1 p) (i : ℕ) :
    (q2 p P).coeff i = IsLocalRing.residue _ ⟨P.val.coeff i,q94 p P.property i⟩ := by
  obtain ⟨A,rfl⟩ := (q105 p).surjective P
  simp only [q2, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
  change (A.map _).coeff i = _
  rw [Polynomial.coeff_map]
  congr 1
  apply Subtype.ext
  change (A.coeff i : ℚ) = (A.map (q29 p).subtype).coeff i
  simp

lemma q60 (p : ℕ) [Fact p.Prime] : (p : q50 p) = 0 := by
  rw [←map_natCast (IsLocalRing.residue (q29 p))]
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  apply Valuation.Integer.not_isUnit_iff_valuation_lt_one.mpr
  exact (Int.padicValuation_lt_one_iff (p:=p) (x:=(p : ℤ))).mpr (dvd_refl _)

lemma q49 (p : ℕ) [Fact p.Prime] (P : q1 p) :
    q2 p ((p : q1 p)*P) = 0 := by
  rw [map_mul, map_natCast, ← Polynomial.C_eq_natCast, q60, map_zero, zero_mul]

lemma q93 (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ) :
    Polynomial.C (q37 P : ℚ) * P ∈ q1 p := by
  let D := q37 P
  change Polynomial.C (D : ℚ) * P ∈ _
  rw [P.as_sum_range_C_mul_X_pow, Finset.mul_sum]
  apply (q1 p).sum_mem
  intro i hi
  rw [←mul_assoc, ←map_mul]
  apply (q1 p).mul_mem _ ((q1 p).pow_mem (x_local p) _)
  apply q20
  set a := P.coeff i
  have hd : a.den ∣ D := Finset.dvd_lcm hi
  obtain ⟨u,hu⟩ := hd
  have ha : (a.den : ℚ)*a = a.num := by
    have h := a.num_div_den
    exact (mul_comm _ _).trans ((eq_div_iff (by exact_mod_cast a.den_ne_zero)).mp h.symm)
  rw [hu,Nat.cast_mul,mul_right_comm,ha]
  exact Subring.mul_mem _ (intCast_mem _ _) (natCast_mem _ _)

lemma q87 (p : ℕ) [Fact p.Prime] (P : Polynomial ℚ) :
    (p : Polynomial ℚ)^((q37 P).factorization p) * P ∈ q1 p := by
  let D := q37 P
  have hz : (D : ℚ) ≠ 0 := by exact_mod_cast q33 P
  have hu := q20 p _ (q54 p D (q33 P))
  have h := (q1 p).mul_mem hu (q93 p P)
  rw [←mul_assoc, ←map_mul] at h
  change Polynomial.C ((p : ℚ)^padicValNat p D/D * D) * P ∈ _ at h
  rwa [div_mul_cancel₀ _ hz, map_pow, Polynomial.C_eq_natCast, ←Nat.factorization_def _ (Fact.out : p.Prime)] at h

theorem q23 (p k : ℕ) [Fact p.Prime] (P : Polynomial ℚ)
    (h : (p : Polynomial ℚ)^k * P ∈ q1 p)
    (hne : q2 p ⟨_,h⟩ ≠ 0) : (q37 P).factorization p = k := by
  let v := (q37 P).factorization p
  have hupper : v≤k := by
    have h' := q64 p P (p^k) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    rw [Nat.factorization_pow_self (Fact.out : p.Prime)] at h'
    apply h'; simpa using h
  by_contra! hbad
  have hv : v+1≤k := by dsimp [v] at *; omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hv
  let A : q1 p := ⟨_,q87 p P⟩
  have he : (⟨_,h⟩ : q1 p) = (p : q1 p)*(p^t*A) := by
    apply Subtype.ext
    change (p : Polynomial ℚ)^k * P = p*(p^t*(p^v*P))
    rw [ht,pow_add,pow_succ]; ring
  exact hne (he ▸ q49 p _)

lemma q130 (p : ℕ) [Fact p.Prime] :
    q2 p ⟨Polynomial.X,x_local p⟩ = Polynomial.X := by
  have he : (q105 p) Polynomial.X = ⟨Polynomial.X,x_local p⟩ := by
    apply Subtype.ext
    change Polynomial.map (q29 p).subtype Polynomial.X = _
    simp
  rw [←he]
  simp [q2]

lemma q97 :
    28 * q3 3 1 2 =
      6*Polynomial.X^7 + 21*Polynomial.X^6 + 21*Polynomial.X^5 -
        7*Polynomial.X^3 + Polynomial.X := by
  have h5 : bernoulli' 5=0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have h6 : bernoulli' 6=1/42 := by
    rw [bernoulli'_def]
    norm_num [sum_range_succ, Nat.choose, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
      bernoulli'_three, bernoulli'_four, h5]
  apply Polynomial.funext; intro x
  norm_num [q3, q22, sum_range_succ, Polynomial.eval_finsetSum, Nat.choose,
    bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, h5, h6]
  ring

theorem q108 : q2 3 ⟨_,q38⟩ =
    Polynomial.X - Polynomial.X^3 := by
  let X : q1 3 := ⟨Polynomial.X,x_local 3⟩
  let B : q1 3 := ⟨_,q38⟩
  have he : 28*B = 6*X^7+21*X^6+21*X^5-7*X^3+X := Subtype.ext q97
  have hm := congrArg (q2 3) he
  have hx : q2 3 X = Polynomial.X := q130 3
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,hx] at hm
  have h3 : (3 : Polynomial (q50 3))=0 := by
    have hz := congrArg (Polynomial.C (R:=q50 3)) (q60 3)
    simpa only [Polynomial.C_ofNat,map_zero,Nat.cast_ofNat] using hz
  have h6 : (6 : Polynomial (q50 3))=0 := by linear_combination 2*h3
  have h7 : (7 : Polynomial (q50 3))=1 := by linear_combination 2*h3
  have h21 : (21 : Polynomial (q50 3))=0 := by linear_combination 7*h3
  have h28 : (28 : Polynomial (q50 3))=1 := by linear_combination 9*h3
  simpa [h6,h7,h21,h28,sub_eq_add_neg,add_comm] using hm

theorem q69 : (q2 3 ⟨_,q38⟩).natDegree = 3 := by
  rw [q108, Polynomial.natDegree_sub_eq_right_of_natDegree_lt] <;> simp

end CubicFactorial
namespace CubicFactorial

open Polynomial in
lemma q82 (e : ℕ) : (q22 e).natDegree ≤ e+1 := by
  unfold q22
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.sub_le _ _))

lemma q129 (e : ℕ) : (q22 e).coeff (e+1) = 1/(e+1) := by
  unfold q22
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single 0]
  · simp [bernoulli'_zero]
  · intro i hi hi0
    have hne : e+1-i ≠ e+1 := by omega
    simp [hne, Ne.symm hne]
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

lemma q55 (j : ℕ) : (q19 j).natDegree ≤ 3*j+1 :=
  (Polynomial.natDegree_C_mul_le _ _).trans (q82 _)

lemma q141 (j : ℕ) :
    (q19 j).coeff (3*j+1) = ((j : ℚ)*(3*j+1))⁻¹ := by
  rw [q19, Polynomial.coeff_C_mul, q129]
  push_cast
  simp [one_div,mul_comm]

noncomputable def q11 (u : Finset ℕ) (m : ℕ → ℕ) : Polynomial ℚ :=
  ∏ j ∈ u, q19 j^(m j) * Polynomial.C ((m j).factorial : ℚ)⁻¹

lemma q48 (u : Finset ℕ) (m : ℕ → ℕ) :
    (q11 u m).natDegree ≤ (∑ j ∈ u, (3*(j*m j)+m j)) := by
  unfold q11
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_comm]
  refine (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_pow_le_of_le (m j) (q55 j)).trans ?_)
  exact le_of_eq (by ring)

lemma q59 (u : Finset ℕ) (d : ℕ) (m : ℕ → ℕ) :
    d*(∑ j ∈ u, (j/d)*m j) + (∑ j ∈ u, (j%d)*m j) = ∑ j ∈ u, j*m j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [←mul_assoc, ←add_mul, add_comm, Nat.mod_add_div]

lemma q96 (u : Finset ℕ) (d : ℕ) (m : ℕ → ℕ)
    (hd : 2≤d) (hu : ∀ j∈u, 0<j) :
    (∑ j∈u, m j) ≤ (∑ j∈u, (j/d)*m j) + (∑ j∈u, (j%d)*m j) := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j hj
  rw [←add_mul]
  exact Nat.le_mul_of_pos_left _ (q66 (hu j hj) hd).1

lemma q58 (u : Finset ℕ) (d : ℕ) (m : ℕ → ℕ)
    (hd : 2≤d) (hu : ∀ j∈u, 0<j)
    (h : ∃ j : ℕ, j ∈ u ∧ 0 < m j ∧ j≠1 ∧ j≠d) :
    (∑ j∈u, m j) < (∑ j∈u, (j/d)*m j) + (∑ j∈u, (j%d)*m j) := by
  obtain ⟨j,hj,hm,h1,hdd⟩ := h
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro i hi
    rw [←add_mul]
    exact Nat.le_mul_of_pos_left _ (q66 (hu i hi) hd).1
  · refine ⟨j,hj,?_⟩
    rw [←add_mul]
    have hc := q66 (hu j hj) hd
    have hne : j/d+j%d≠1 := fun he => (hc.2.mp he).elim h1 hdd
    simpa using Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hc.1 hne.symm) hm

def q4 (p : ℕ) (u : Finset ℕ) (k m : ℕ → ℕ) : ℕ :=
  ∑ j ∈ u, (k j*m j + padicValNat p (m j).factorial)

lemma q109 (p d : ℕ) [Fact p.Prime] (u : Finset ℕ) (m : ℕ → ℕ)
    (hu : ∀ j∈u, 0<j) :
    let s := ∑ j∈u, (j/d)*m j
    let t := ∑ j∈u, (j%d)*m j
    q4 p u (fun j => j/d) m ≤ s + padicValNat p s.factorial + padicValNat p t.factorial := by
  dsimp [q4]
  rw [Finset.sum_add_distrib, add_assoc]
  apply Nat.add_le_add_left
  apply q51
  intro j hj
  by_cases hd : j<d
  · exact Or.inr (Nat.le_mul_of_pos_left _ (by rw [Nat.mod_eq_of_lt hd]; exact hu j hj))
  · rcases Nat.eq_zero_or_pos d with rfl|hd0
    · exact Or.inr (by simpa using Nat.le_mul_of_pos_left (m j) (hu j hj))
    · exact Or.inl (Nat.le_mul_of_pos_left _ ((Nat.le_div_iff_mul_le hd0).2 (by omega)))

lemma q40 (p d n : ℕ) [Fact p.Prime]
    (hd : 0<d) (hdp : d≤p-1) (u : Finset ℕ) (m : ℕ → ℕ)
    (hu : ∀ j∈u, 0<j) (hn : ∑ j∈u, j*m j = n)
    (he : q4 p u (fun j => j/d) m = q5 p d n) :
    let s := ∑ j∈u, (j/d)*m j
    let t := ∑ j∈u, (j%d)*m j
    s + padicValNat p s.factorial + padicValNat p t.factorial = q5 p d n := by
  dsimp
  have hw := q59 u d m
  rw [hn] at hw
  let s := ∑ j∈u, (j/d)*m j
  let t := ∑ j∈u, (j%d)*m j
  change d*s+t=n at hw
  change s + padicValNat p s.factorial + padicValNat p t.factorial = _
  have hlo := q109 p d u m hu
  rw [he] at hlo
  refine le_antisymm ?_ hlo
  have hs : s≤n/d := (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.mul_comm, ←hw]; omega)
  have hq := Nat.mod_add_div n d
  have hr := Nat.mod_lt n hd
  have hdsub : d*(n/d-s)=d*(n/d)-d*s := Nat.mul_sub ..
  have ht : t<d*(n/d-s+1) := by
    rw [Nat.mul_add, mul_one,hdsub]
    omega
  exact q75 p d s t (n/d) hdp hs ht

end CubicFactorial
namespace CubicFactorial

noncomputable def q10 (p m : ℕ) [Fact p.Prime] : q1 p :=
  ⟨_,q20 p _ (q54 p m.factorial (Nat.factorial_ne_zero _))⟩

noncomputable def q6 (p : ℕ) [Fact p.Prime] (u : Finset ℕ)
    (k m : ℕ → ℕ) (hb : ∀ j∈u, q3 p (k j) j ∈ q1 p) : q1 p :=
  u.attach.prod fun j =>
    (⟨_,hb j j.property⟩ : q1 p)^(m j) * q10 p (m j)

lemma q76 (p m : ℕ) [Fact p.Prime] :
    (q10 p m : Polynomial ℚ) =
      Polynomial.C ((Nat.divMaxPow m.factorial p : ℚ)⁻¹) := by
  have hp : p.Prime := Fact.out
  have he : (p : ℚ)^padicValNat p m.factorial * (Nat.divMaxPow m.factorial p : ℚ) = m.factorial := by
    exact_mod_cast Nat.pow_padicValNat_mul_divMaxPow p m.factorial
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  change Polynomial.C ((p : ℚ)^padicValNat p m.factorial / m.factorial) = _
  rw [←he, div_mul_eq_div_div, div_self (pow_ne_zero _ hp0), one_div]

lemma q39 (p : ℕ) [Fact p.Prime] (u : Finset ℕ)
    (k m : ℕ → ℕ) (hb : ∀ j∈u, q3 p (k j) j ∈ q1 p) :
    (q6 p u k m hb : Polynomial ℚ) =
      (p : Polynomial ℚ)^(q4 p u k m) * q11 u m := by
  change ((q1 p).subtype (q6 p u k m hb)) = _
  unfold q6 q4 q11
  rw [map_prod]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  rw [← Finset.prod_attach u]
  apply Finset.prod_congr rfl
  intro j hj
  simp only [map_mul,map_pow]
  change (q3 p (k j) j)^(m j) * Polynomial.C ((p : ℚ)^padicValNat p (m j).factorial /
    (m j).factorial) = _
  rw [q35, mul_pow, ←pow_mul, div_eq_mul_inv, map_mul,map_pow,
    Polynomial.C_eq_natCast, pow_add]
  ring

lemma q103 (p : ℕ) [Fact p.Prime] (u : Finset ℕ) (k m : ℕ → ℕ)
    (hb : ∀ j∈u, q3 p (k j) j ∈ q1 p)
    (e : ℕ) (he : q4 p u k m ≤ e) :
    ∃ h : (p : Polynomial ℚ)^e * q11 u m ∈ q1 p,
      q2 p ⟨_,h⟩ =
        if e = q4 p u k m then q2 p (q6 p u k m hb) else 0 := by
  classical
  have hv := q39 p u k m hb
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le he
  let A := q6 p u k m hb
  let B := (p : q1 p)^t*A
  have heq : (B : Polynomial ℚ) = (p : Polynomial ℚ)^e*q11 u m := by
    change (p : Polynomial ℚ)^t * (A : Polynomial ℚ) = _
    rw [hv, ht, pow_add]; ring
  refine ⟨heq ▸ B.property,?_⟩
  have hB : (⟨_,heq ▸ B.property⟩ : q1 p)=B := Subtype.ext heq.symm
  rw [hB]
  cases t with
  | zero => simp [B,A,ht]
  | succ t =>
    have hne : e ≠ q4 p u k m := by omega
    rw [if_neg hne]
    change q2 p ((p : q1 p)^(t+1)*A) = 0
    rw [pow_succ', mul_assoc, q49]

lemma q36 (p : ℕ) [Fact p.Prime] (P : q1 p) :
    (q2 p P).natDegree ≤ P.val.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [q77]
  have hz : (⟨P.val.coeff i,q94 p P.property i⟩ : q29 p) = 0 :=
    Subtype.ext (Polynomial.coeff_eq_zero_of_natDegree_lt hi)
  rw [hz,map_zero]

lemma q26 (p n : ℕ) [Fact p.Prime] (hn : ¬p ∣ n)
    (h : (n : ℚ)⁻¹ ∈ q29 p) :
    IsLocalRing.residue (q29 p) ⟨(n : ℚ)⁻¹,h⟩ ≠ 0 := by
  intro hz
  have hval := Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp
    ((IsLocalRing.mem_maximalIdeal _).mp ((IsLocalRing.residue_eq_zero_iff _).mp hz))
  have hu : Rat.padicValuation p (n : ℚ) = 1 := by
    exact (Int.padicValuation_eq_one_iff (p:=p) (x:=(n : ℤ))).mpr (by exact_mod_cast hn)
  change Rat.padicValuation p ((n : ℚ)⁻¹) < 1 at hval
  rw [map_inv₀,hu,inv_one] at hval
  exact (lt_irrefl 1) hval

end CubicFactorial
namespace CubicFactorial

def twoPart (i j a b k : ℕ) : ℕ := if k=i then a else if k=j then b else 0

lemma q111 {M : Type*} [CommMonoid M] (u : Finset ℕ) (i j a b : ℕ)
    (hij : i≠j) (hi : a≠0 → i∈u) (hj : b≠0 → j∈u)
    (f : ℕ → ℕ → M) (hf : ∀ k, f k 0 = 1) :
    (∏ k ∈ u, f k (twoPart i j a b k)) = f i a * f j b := by
  classical
  calc
    (∏ k ∈ u, f k (twoPart i j a b k)) =
        ∏ k∈u, ((if k=i then f i a else 1) * (if k=j then f j b else 1)) := by
      apply Finset.prod_congr rfl
      intro k hk
      by_cases hki : k=i
      · subst k; simp [twoPart,hij]
      by_cases hkj : k=j
      · subst k; simp [twoPart,hij.symm]
      · simp [twoPart,hki,hkj,hf]
    _ = _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.prod_ite_eq']
      split_ifs with h₁ h₂ h₂ <;> simp_all

lemma q63 {M : Type*} [AddCommMonoid M] (u : Finset ℕ) (i j a b : ℕ)
    (hij : i≠j) (hi : a≠0 → i∈u) (hj : b≠0 → j∈u)
    (f : ℕ → ℕ → M) (hf : ∀ k, f k 0 = 0) :
    (∑ k ∈ u, f k (twoPart i j a b k)) = f i a + f j b :=
  q111 (M:=Multiplicative M) u i j a b hij hi hj f hf

lemma q107 (u : Finset ℕ) (d : ℕ) (m : ℕ → ℕ)
    (hd : 2≤d) (hsupport : ∀ j, j∉u → m j=0)
    (hpure : ∀ j∈u, j≠1 → j≠d → m j=0) :
    m = twoPart d 1 (∑ j∈u, (j/d)*m j) (∑ j∈u, (j%d)*m j) := by
  have hf : m = twoPart d 1 (m d) (m 1) := by
    funext j
    by_cases hjd : j=d
    · subst j; simp [twoPart]
    by_cases hj1 : j=1
    · subst j; simp [twoPart,show 1≠d by omega]
    · by_cases hj : j∈u
      · simp [twoPart,hjd,hj1,hpure j hj hj1 hjd]
      · simp [twoPart,hjd,hj1,hsupport j hj]
  have hdu : m d ≠ 0 → d∈u := fun h => not_not.mp (mt (hsupport d) h)
  have h1u : m 1 ≠ 0 → 1∈u := fun h => not_not.mp (mt (hsupport 1) h)
  have ha : (∑ j∈u, (j/d)*m j)=m d := by
    conv_lhs => arg 2; intro j; rw [congrFun hf j]
    rw [q63 u d 1 (m d) (m 1) (by omega) hdu h1u (fun j x => j/d*x) (by simp)]
    simp [Nat.div_self (by omega : 0<d),Nat.div_eq_of_lt (by omega : 1<d)]
  have hb : (∑ j∈u, (j%d)*m j)=m 1 := by
    conv_lhs => arg 2; intro j; rw [congrFun hf j]
    rw [q63 u d 1 (m d) (m 1) (by omega) hdu h1u (fun j x => j%d*x) (by simp)]
    simp [Nat.mod_eq_of_lt (by omega : 1<d)]
  rwa [ha,hb]

lemma q25 (p d n : ℕ) [Fact p.Prime] (hd : 0<d) (hdp : d≤p-1) :
    ∃ s≤n/d, s + padicValNat p s.factorial + padicValNat p (n-d*s).factorial = q5 p d n := by
  refine ⟨n/d,le_rfl,?_⟩
  have he : n-d*(n/d) = n%d := by
    have hm := Nat.mod_add_div n d
    omega
  have hp : p.Prime := Fact.out
  have hunit : ¬p ∣ (n%d).factorial :=
    fun h => (not_le.mpr (by have := Nat.mod_lt n hd; omega)) (hp.dvd_factorial.mp h)
  rw [he, padicValNat.eq_zero_of_not_dvd hunit, add_zero, q5]

lemma q46 (p d n : ℕ) [Fact p.Prime]
    (hd : 2≤d) (hdp : d≤p-1)
    (u : Finset ℕ) (m : ℕ → ℕ) (hsupport : ∀ j, j∉u → m j=0)
    (hpos : ∀ j∈u, 0<j) (hn : ∑ j∈u, j*m j=n)
    (he : q4 p u (fun j=>j/d) m = q5 p d n) :
    let s := Nat.find (q25 p d n (by omega) hdp)
    m = twoPart d 1 s (n-d*s) ∨
      (q11 u m).natDegree < 3*n+s+(n-d*s) := by
  dsimp only
  let s := Nat.find (q25 p d n (by omega) hdp)
  let a := ∑ j∈u, (j/d)*m j
  let b := ∑ j∈u, (j%d)*m j
  change m = twoPart d 1 s (n-d*s) ∨
    (q11 u m).natDegree < 3*n+s+(n-d*s)
  have hwt : d*a+b=n := by simpa [a,b,hn] using q59 u d m
  have hat : a≤n/d := (Nat.le_div_iff_mul_le (by omega : 0<d)).2 (by rw [mul_comm,←hwt]; omega)
  have hb : b=n-d*a := by omega
  have hav := q40 p d n (by omega) hdp u m hpos hn he
  change a + padicValNat p a.factorial + padicValNat p b.factorial = _ at hav
  have hsa : s≤a := by
    apply Nat.find_min'
    exact ⟨hat,hb ▸ hav⟩
  have hsum : (q11 u m).natDegree ≤ 3*n+(∑ j∈u,m j) := by
    simpa only [Finset.sum_add_distrib, ←Finset.mul_sum, hn] using q48 u m
  have hcount : (∑ j∈u,m j) ≤ a+b := q96 u d m hd hpos
  have hsd : d*s ≤ n := by
    have h := Nat.mul_le_mul_left d hsa
    omega
  by_cases hlt : s<a
  · have hdiff : a-s<d*(a-s) :=
      lt_mul_of_one_lt_left (by omega) (by omega)
    rw [Nat.mul_sub] at hdiff
    exact Or.inr (by omega)
  have hsa' : a=s := by omega
  have heqwt : d*a=d*s := congrArg (d*·) hsa'
  by_cases h : ∃ j : ℕ, j ∈ u ∧ 0 < m j ∧ j≠1 ∧ j≠d
  · have hc : (∑ j∈u,m j) < a+b := q58 u d m hd hpos h
    exact Or.inr (by omega)
  · have hz : ∀ j∈u, j≠1 → j≠d → m j=0 := by
      intro j hj h1 h2
      by_contra! hn
      exact h ⟨j,hj,by omega,h1,h2⟩
    have heq := q107 u d m hd hsupport hz
    change m=twoPart d 1 a b at heq
    rw [heq,hb,hsa']
    exact Or.inl rfl

end CubicFactorial
namespace CubicFactorial

lemma q44 (p e : ℕ) [Fact p.Prime] (P : Polynomial ℚ) :
    ((p : Polynomial ℚ)^e * P).natDegree ≤ P.natDegree := by
  rw [←Polynomial.C_eq_natCast,←map_pow]
  exact Polynomial.natDegree_C_mul_le _ _

lemma q116 (p e j : ℕ) :
    (q3 p e j).coeff (3*j+1) = (p : ℚ)^e * ((j : ℚ)*(3*j+1))⁻¹ := by
  rw [q35,←Polynomial.C_eq_natCast,←map_pow, Polynomial.coeff_C_mul,q141]

lemma q67 (p e j : ℕ) [Fact p.Prime]
    (hb : q3 p e j ∈ q1 p) :
    (q2 p ⟨_,hb⟩).natDegree ≤ 3*j+1 := by
  refine (q36 p ⟨_,hb⟩).trans ?_
  change (q3 p e j).natDegree ≤ _
  rw [q35]
  exact (q44 p e _).trans (q55 j)

lemma q14 (p e j n : ℕ) [Fact p.Prime]
    (hb : q3 p e j ∈ q1 p)
    (hn : ¬p ∣ n) (ht : (p : ℚ)^e * ((j : ℚ)*(3*j+1))⁻¹ = (n : ℚ)⁻¹) :
    (q2 p ⟨_,hb⟩).natDegree = 3*j+1 := by
  refine le_antisymm (q67 p e j hb) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [q77]
  have h := q26 p n hn (q15 p n hn)
  convert h using 2
  apply Subtype.ext
  exact (q116 p e j).trans ht

lemma q31 (p m : ℕ) [Fact p.Prime] :
    ∃ a : q50 p, a≠0 ∧ q2 p (q10 p m) = Polynomial.C a := by
  let n := Nat.divMaxPow m.factorial p
  have hn : ¬p ∣ n := Nat.not_dvd_divMaxPow (Fact.out : p.Prime).one_lt (Nat.factorial_ne_zero _)
  let a : q29 p := ⟨_,q15 p n hn⟩
  have he : (q10 p m) = q105 p (Polynomial.C a) := by
    apply Subtype.ext
    rw [q76]
    change Polynomial.C ((n : ℚ)⁻¹) = (Polynomial.C a).map (q29 p).subtype
    simp [a]
  refine ⟨IsLocalRing.residue _ a,q26 p n hn _,?_⟩
  rw [he]
  simp [q2]

lemma q57 (p d : ℕ) [Fact p.Prime] (hp : 5≤p)
    (hd : 3*d+1=p ∨ 3*d+1=2*p) :
    (q2 p ⟨_,q30 p d 1 hp hd (by decide)⟩).natDegree = 4 ∧
    (q2 p ⟨_,q30 p d d hp hd (by omega)⟩).natDegree = 3*d+1 := by
  have hd0 : 0<d := by omega
  constructor
  · have hdiv : 1/d=0 := Nat.div_eq_of_lt (by omega)
    simp only [hdiv]
    exact q14 p 0 1 4 _ (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) (by norm_num)
  · simp only [Nat.div_self hd0]
    have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rcases hd with h | h
    · apply q14 p 1 d d _
        (Nat.not_dvd_of_pos_of_lt hd0 (by omega))
      rw [show 3*(d:ℚ)+1 = p by exact_mod_cast h,pow_one]
      field_simp
    · have hn : ¬p ∣ 2*d := by
        intro hdiv
        rcases (Fact.out : p.Prime).dvd_mul.mp hdiv with htwo | hdvd
        · exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p) htwo
        · exact Nat.not_dvd_of_pos_of_lt hd0 (by omega : d<p) hdvd
      apply q14 p 1 d (2*d) _ hn
      rw [show 3*(d:ℚ)+1 = 2*p by exact_mod_cast h,pow_one]
      push_cast
      field_simp
      <;> ring

lemma q53 (p : ℕ) [Fact p.Prime] (u : Finset ℕ)
    (k m : ℕ → ℕ) (hb : ∀ j, q3 p (k j) j ∈ q1 p) :
    q2 p (q6 p u k m (fun j _ => hb j)) =
      ∏ j ∈ u, (q2 p ⟨_,hb j⟩)^(m j) * q2 p (q10 p (m j)) := by
  unfold q6
  rw [map_prod,← Finset.prod_attach u (fun j : ℕ =>
    (q2 p ⟨_,hb j⟩)^(m j) * q2 p (q10 p (m j)))]
  simp only [map_mul,map_pow]

lemma q41 (p e : ℕ) [Fact p.Prime] :
    q3 p e 0 ∈ q1 p := by
  simp [q3]

lemma q42 (p : ℕ) [Fact p.Prime] (u : Finset ℕ) (k : ℕ → ℕ)
    (hb : ∀ j, q3 p (k j) j ∈ q1 p)
    (i j a b : ℕ) (hij : i≠j) (hi : a≠0 → i∈u) (hj : b≠0 → j∈u)
    (hni : q2 p ⟨_,hb i⟩≠0) (hnj : q2 p ⟨_,hb j⟩≠0) :
    let R := q2 p (q6 p u k (twoPart i j a b) (fun l _ => hb l))
    R ≠ 0 ∧ R.natDegree =
      a*(q2 p ⟨_,hb i⟩).natDegree + b*(q2 p ⟨_,hb j⟩).natDegree := by
  dsimp only
  rw [q53, q111 u i j a b hij hi hj
    (fun l c => (q2 p ⟨_,hb l⟩)^c * q2 p (q10 p c))]
  · obtain ⟨c,hc,hC⟩ := q31 p a
    obtain ⟨d,hd,hD⟩ := q31 p b
    rw [hC,hD]
    constructor
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hni) (Polynomial.C_ne_zero.mpr hc))
        (mul_ne_zero (pow_ne_zero _ hnj) (Polynomial.C_ne_zero.mpr hd))
    · rw [Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero _ hni) (Polynomial.C_ne_zero.mpr hc))
        (mul_ne_zero (pow_ne_zero _ hnj) (Polynomial.C_ne_zero.mpr hd))]
      rw [Polynomial.natDegree_mul_C_of_isUnit (isUnit_iff_ne_zero.mpr hc),
        Polynomial.natDegree_mul_C_of_isUnit (isUnit_iff_ne_zero.mpr hd)]
      simp only [Polynomial.natDegree_pow]
  · intro l
    have h : q10 p 0 = 1 := by
      apply Subtype.ext
      simp [q10]
    simp only [pow_zero, h, map_one, mul_one]

end CubicFactorial
namespace CubicFactorial

noncomputable def q21 (n : ℕ) (l : ℕ →₀ ℕ) : Polynomial ℚ :=
  ∏ j ∈ Icc 1 n, if j ∣ l j then q19 j^(l j/j) *
    algebraMap ℚ (Polynomial ℚ) (1/(l j/j).factorial) else 0

lemma q100 (n : ℕ) (l : ℕ →₀ ℕ) (h : ∀ j∈Icc 1 n, j∣l j) :
    q21 n l = q11 (Icc 1 n) (fun j => l j/j) := by
  unfold q21 q11
  apply Finset.prod_congr rfl
  intro j hj
  simp [h j hj, Polynomial.algebraMap_eq, one_div]

lemma q52 (n : ℕ) (l : ℕ →₀ ℕ) (h : ¬∀ j∈Icc 1 n, j∣l j) :
    q21 n l = 0 := by
  push Not at h
  obtain ⟨j,hj,h⟩ := h
  exact Finset.prod_eq_zero hj (if_neg h)

lemma q13 (n : ℕ) (l : ℕ →₀ ℕ)
    (hl : l ∈ (Icc 1 n).finsuppAntidiag n) (h : ∀ j∈Icc 1 n, j∣l j) :
    (∑ j∈Icc 1 n, j*(l j/j)) = n ∧ ∀ j, j∉Icc 1 n → l j/j=0 := by
  have hsum := (Finset.mem_finsuppAntidiag.mp hl).1
  refine ⟨?_,?_⟩
  · convert hsum using 1
    exact Finset.sum_congr rfl fun j hj => Nat.mul_div_cancel' (h j hj)
  · intro j hj
    have hz : l j=0 := Finsupp.notMem_support_iff.mp fun hmem =>
      hj ((Finset.mem_finsuppAntidiag.mp hl).2 hmem)
    simp [hz]

lemma q56 (n : ℕ) (a b : ℕ →₀ ℕ)
    (ha : a ∈ (Icc 1 n).finsuppAntidiag n) (hb : b ∈ (Icc 1 n).finsuppAntidiag n)
    (had : ∀ j∈Icc 1 n, j∣a j) (hbd : ∀ j∈Icc 1 n, j∣b j)
    (he : (fun j => a j/j) = fun j => b j/j) : a=b := by
  ext j
  by_cases hj : j∈Icc 1 n
  · calc
      a j = j*(a j/j) := (Nat.mul_div_cancel' (had j hj)).symm
      _ = j*(b j/j) := congrArg (j*·) (congrFun he j)
      _ = b j := Nat.mul_div_cancel' (hbd j hj)
  · have hz (l : ℕ →₀ ℕ) (hl : l ∈ (Icc 1 n).finsuppAntidiag n) : l j=0 :=
      Finsupp.notMem_support_iff.mp fun hm => hj ((Finset.mem_finsuppAntidiag.mp hl).2 hm)
    rw [hz a ha,hz b hb]

lemma q81 (d n a b : ℕ) (hd : 2≤d) (hw : d*a+b=n) :
    (a≠0 → d ∈ Icc 1 n) ∧ (b≠0 → 1 ∈ Icc 1 n) := by
  constructor
  · intro ha
    have hl := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero ha)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro hb
    exact mem_Icc.mpr ⟨le_rfl,by omega⟩

lemma q85 (d n a b : ℕ) (hd : 2≤d) (hw : d*a+b=n) :
    ∃ l ∈ (Icc 1 n).finsuppAntidiag n,
      (∀ j∈Icc 1 n, j∣l j) ∧ (fun j => l j/j) = twoPart d 1 a b := by
  classical
  obtain ⟨ha,hb⟩ := q81 d n a b hd hw
  let m := twoPart d 1 a b
  have hs : ∀ j, j*m j≠0 → j∈Icc 1 n := by
    intro j hj
    by_cases h : j=d
    · subst j; apply ha; intro h; simp [m,twoPart,h] at hj
    by_cases h1 : j=1
    · subst j; apply hb; intro hh; simp [m,twoPart,h,hh] at hj
    · simp [m,twoPart,h,h1] at hj
  refine ⟨Finsupp.onFinset (Icc 1 n) (fun j => j*m j) hs, ?_, ?_, ?_⟩
  · apply Finset.mem_finsuppAntidiag.mpr
    refine ⟨?_,Finsupp.support_onFinset_subset⟩
    change (∑ j∈Icc 1 n, j*(twoPart d 1 a b j)) = n
    rw [q63 (Icc 1 n) d 1 a b (by omega) ha hb (fun j c => j*c) (by simp),one_mul,hw]
  · intro j hj
    exact dvd_mul_right j (m j)
  · funext j
    change (j*m j)/j = m j
    rcases Nat.eq_zero_or_pos j with rfl|h
    · simp [m,twoPart,show 0≠d by omega]
    · rw [Nat.mul_div_cancel_left _ h]

lemma q132 (p d n a b : ℕ) (hd : 2≤d) (hw : d*a+b=n) :
    q4 p (Icc 1 n) (fun j => j/d) (twoPart d 1 a b) =
      a + padicValNat p a.factorial + padicValNat p b.factorial := by
  obtain ⟨ha,hb⟩ := q81 d n a b hd hw
  unfold q4
  rw [q63 _ d 1 a b (by omega) ha hb
    (fun j c => (j/d)*c + padicValNat p c.factorial) (by simp)]
  simp [Nat.div_self (by omega : 0<d),Nat.div_eq_of_lt (by omega : 1<d)]

lemma q47 (p d n : ℕ) [Fact p.Prime]
    (hd : 0<d) (hdp : d≤p-1) (hb : ∀ j, 0<j → q3 p (j/d) j ∈ q1 p)
    (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q j).eval (i : ℚ)) :
    ∃ h : (p : Polynomial ℚ)^(q5 p d n)*Q n ∈ q1 p,
      q2 p ⟨_,h⟩ = ∑ l ∈ ((Icc 1 n).finsuppAntidiag n).attach,
        q2 p ⟨_,q12 p d n hd hdp hb l l.property⟩ := by
  let A := ((Icc 1 n).finsuppAntidiag n).attach.sum fun l =>
      (⟨_,q12 p d n hd hdp hb l l.property⟩ : q1 p)
  have hA : (A : Polynomial ℚ) = (p : Polynomial ℚ)^(q5 p d n)*Q n := by
    change (q1 p).subtype A = _
    unfold A
    rw [map_sum,q88 Q h0 hQ n,Finset.mul_sum]
    change (∑ l ∈ ((Icc 1 n).finsuppAntidiag n).attach,
      (p : Polynomial ℚ)^(q5 p d n)*q21 n l.val) =
      ∑ l ∈ (Icc 1 n).finsuppAntidiag n,
      (p : Polynomial ℚ)^(q5 p d n)*q21 n l
    exact Finset.sum_attach _ (fun l => (p : Polynomial ℚ)^(q5 p d n)*q21 n l)
  refine ⟨hA ▸ A.property,?_⟩
  have he : (⟨_,hA ▸ A.property⟩ : q1 p) = A := Subtype.ext hA.symm
  rw [he]
  exact map_sum _ _ _

end CubicFactorial

namespace CubicFactorial

lemma q27 (p d n : ℕ) [Fact p.Prime]
    (hd : 0<d) (hdp : d≤p-1)
    (hb : ∀ j, 0<j → q3 p (j/d) j ∈ q1 p)
    (k : ℕ → ℕ) (hk : ∀ j, q3 p (k j) j ∈ q1 p)
    (l : ℕ →₀ ℕ) (hl : l ∈ (Icc 1 n).finsuppAntidiag n)
    (hgood : ∀ j∈Icc 1 n, j∣l j)
    (hle : q4 p (Icc 1 n) k (fun j => l j/j) ≤ q5 p d n) :
    q2 p ⟨_,q12 p d n hd hdp hb l hl⟩ =
      if q5 p d n = q4 p (Icc 1 n) k (fun j => l j/j)
      then q2 p (q6 p (Icc 1 n) k (fun j => l j/j) (fun j _ => hk j))
      else 0 := by
  obtain ⟨h,he⟩ := q103 p (Icc 1 n) k (fun j => l j/j)
    (fun j _ => hk j) (q5 p d n) hle
  have hc : (⟨_,q12 p d n hd hdp hb l hl⟩ : q1 p) =
      ⟨_,h⟩ := Subtype.ext (congrArg ((p : Polynomial ℚ)^(q5 p d n) * ·)
        (q100 n l hgood))
  exact hc.symm ▸ he

theorem q72 (p d : ℕ) [Fact p.Prime] (hp : 5≤p)
    (hd : 3*d+1=p ∨ 3*d+1=2*p)
    (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q j).eval (i : ℚ)) (n : ℕ) :
    (q37 (Q n)).factorization p = q5 p d n := by
  classical
  have hd2 : 2≤d := by omega
  have hd0 : 0<d := by omega
  have hdp : d≤p-1 := by omega
  have hb (j : ℕ) (hj : 0<j) := q30 p d j hp hd hj
  let k := fun j => j/d
  have hk (j : ℕ) : q3 p (k j) j ∈ q1 p := by
    rcases Nat.eq_zero_or_pos j with rfl|hj
    · exact q41 _ _
    · exact hb j hj
  obtain ⟨hQloc,hQsum⟩ := q47 p d n hd0 hdp hb Q h0 hQ
  apply q23 p _ (Q n) hQloc
  rw [hQsum]
  let s := Nat.find (q25 p d n hd0 hdp)
  let t := n-d*s
  let D := 3*n+s+t
  have hspec : s≤n/d ∧ s + padicValNat p s.factorial + padicValNat p t.factorial =
      q5 p d n := Nat.find_spec (q25 p d n hd0 hdp)
  have hwt : d*s+t=n := Nat.add_sub_of_le (by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hd0).mp hspec.1)
  obtain ⟨v,hv,hvdiv,hvm⟩ := q85 d n s t hd2 hwt
  let V : {l // l ∈ (Icc 1 n).finsuppAntidiag n} := ⟨v,hv⟩
  let R (l : {l // l ∈ (Icc 1 n).finsuppAntidiag n}) :=
    q2 p ⟨_,q12 p d n hd0 hdp hb l l.property⟩
  have hR (l : {l // l ∈ (Icc 1 n).finsuppAntidiag n})
      (hgood : ∀ j∈Icc 1 n, j∣l.val j) :
      R l = if q5 p d n = q4 p (Icc 1 n) k (fun j => l.val j/j)
        then q2 p (q6 p (Icc 1 n) k (fun j => l.val j/j) (fun j _ => hk j))
        else 0 := by
    have hwt := (q13 n l l.property hgood).1
    apply q27 p d n hd0 hdp hb k hk l l.property hgood
    simpa only [q4,k,id_eq,hwt] using
      q34 p d hd0 hdp (Icc 1 n) id (fun j => l.val j/j) (fun j hj => (mem_Icc.mp hj).1)
  have htop : (R V).coeff D ≠ 0 := by
    have hspec' := (q132 p d n s t hd2 hwt).trans hspec.2
    have hRV := hR V hvdiv
    change R V = _ at hRV
    dsimp only [V] at hRV
    rw [hvm] at hRV
    change q4 p (Icc 1 n) k (twoPart d 1 s t) = q5 p d n at hspec'
    rw [if_pos hspec'.symm] at hRV
    obtain ⟨hs,ht⟩ := q81 d n s t hd2 hwt
    obtain ⟨h1,hdg⟩ := q57 p d hp hd
    change (q2 p ⟨_,hk 1⟩).natDegree = 4 at h1
    change (q2 p ⟨_,hk d⟩).natDegree = 3*d+1 at hdg
    have hn1 : q2 p ⟨_,hk 1⟩ ≠ 0 := by intro hz; simp [hz] at h1
    have hnd : q2 p ⟨_,hk d⟩ ≠ 0 := by intro hz; simp [hz] at hdg
    obtain ⟨hne,hdeg⟩ := q42 p (Icc 1 n) k hk d 1 s t (by omega) hs ht hnd hn1
    rw [hdg,h1] at hdeg
    have hD : s*(3*d+1)+t*4 = D := by
      dsimp [D]
      rw [←hwt]
      ring
    rw [hD] at hdeg
    rw [hRV,←hdeg,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
  suffices hcoeff : (∑ l ∈ ((Icc 1 n).finsuppAntidiag n).attach, R l).coeff D ≠ 0 by
    intro hz
    apply hcoeff
    simpa only [R,Polynomial.coeff_zero] using congrArg (fun P : Polynomial (q50 p) => P.coeff D) hz
  simp only [Polynomial.finsetSum_coeff]
  change (∑ l∈((Icc 1 n).finsuppAntidiag n).attach, (R l).coeff D) ≠ 0
  rw [Finset.sum_eq_single_of_mem V (Finset.mem_attach _ _)]; exact htop
  intro l hl hne
  by_cases hgood : ∀ j∈Icc 1 n, j∣l.val j
  · rw [hR l hgood]
    split_ifs with he
    · have ⟨hn,hsupp⟩ := q13 n l l.property hgood
      rcases q46 p d n hd2 hdp (Icc 1 n) (fun j => l.val j/j)
          hsupp (fun j hj => (mem_Icc.mp hj).1) hn he.symm with hcanon | hlt
      · exact False.elim (hne (Subtype.ext (q56 n l v l.property hv hgood hvdiv (hcanon.trans hvm.symm))))
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine lt_of_le_of_lt ((q36 p _).trans ?_) hlt
        rw [q39]
        exact q44 _ _ _
    · simp
  · have hr : (⟨_,q12 p d n hd0 hdp hb l l.property⟩ : q1 p)=0 := by
      apply Subtype.ext
      change (p : Polynomial ℚ)^(q5 p d n)*q21 n l=0
      rw [q52 n l hgood,mul_zero]
    change (q2 p ⟨_,q12 p d n hd0 hdp hb l l.property⟩).coeff D = 0
    rw [hr,map_zero,Polynomial.coeff_zero]

end CubicFactorial
namespace CubicFactorial

def q9 (j : ℕ) : ℕ := if 4≤j then j/2-1 else j/2

lemma q8 (j : ℕ) : q3 3 (q9 j) j ∈ q1 3 := by
  unfold q9
  split_ifs with h
  · exact q62 j h
  · rcases Nat.eq_zero_or_pos j with rfl|hj
    · exact q41 _ _
    · exact q16 j hj

lemma q104 (u : Finset ℕ) (f : ℕ → ℕ)
    (hout : ∀ j, j∉u → f j=0) (hrest : ∀ j∈u, j≠1 → j≠2 → j≠3 → f j=0) :
    (∑ j∈u, f j) = f 1 + f 2 + f 3 := by
  classical
  let S : Finset ℕ := {1,2,3}
  calc
    (∑ j ∈ u, f j) = ∑ j ∈ u ∪ S, f j := Finset.sum_subset Finset.subset_union_left
      (fun j _ hj => hout j hj)
    _ = ∑ j ∈ S, f j := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro j hju hj
      have hu : j∈u := (Finset.mem_union.mp hju).resolve_right hj
      have h1 : j≠1 := fun he => hj (he ▸ (by decide : 1∈S))
      have h2 : j≠2 := fun he => hj (he ▸ (by decide : 2∈S))
      have h3 : j≠3 := fun he => hj (he ▸ (by decide : 3∈S))
      exact hrest j hu h1 h2 h3
    _ = _ := by simp [S,add_assoc]

lemma q99 (u : Finset ℕ) (m : ℕ → ℕ) :
    q4 3 u q9 m ≤ q4 3 u (fun j => j/2) m := by
  apply Finset.sum_le_sum
  intro j hj
  dsimp
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  unfold q9
  split_ifs <;> omega

lemma q61 (u : Finset ℕ) (m : ℕ → ℕ) (q r : ℕ) (hr : r≤1)
    (hsupp : ∀ j, j∉u → m j=0) (hpos : ∀ j∈u, 0<j)
    (hwt : (∑ j∈u, j*m j) = 2*q+r)
    (he : q4 3 u q9 m = q5 3 2 (2*q+r)) :
    m = twoPart 2 1 q r ∨
      (r=1 ∧ 0<q ∧ ¬3 ∣ q ∧ (m = twoPart 2 1 (q-1) 3 ∨ m = twoPart 2 3 (q-1) 1)) := by
  let a := m 1
  let b := m 2
  let c := m 3
  have hb := q34 3 2 (by decide) (by decide) u id m hpos
  change q4 3 u (fun j => j/2) m ≤ q5 3 2 (∑ j∈u, j*m j) at hb
  rw [hwt] at hb
  have he' : q4 3 u (fun j => j/2) m = q5 3 2 (2*q+r) :=
    le_antisymm hb (he ▸ q99 u m)
  have hz : ∀ j, j≠1 → j≠2 → j≠3 → m j=0 := by
    intro j h1 h2 h3
    by_cases hj : j∈u
    · by_contra! hm
      have hlt : q4 3 u q9 m < q4 3 u (fun j => j/2) m := by
        unfold q4
        apply Finset.sum_lt_sum
        · intro i hi
          dsimp only
          apply Nat.add_le_add_right
          apply Nat.mul_le_mul_right
          unfold q9
          split_ifs <;> omega
        · have h4 : 4≤j := by have := hpos j hj; omega
          refine ⟨j,hj,?_⟩
          dsimp only
          rw [q9,if_pos h4]
          exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)) _
      omega
    · exact hsupp j hj
  have hsingle (f : ℕ → ℕ → ℕ) (hf : ∀ j, f j 0=0) :
      (∑ j∈u, f j (m j)) = f 1 a + f 2 b + f 3 c := by
    apply q104
    · intro j hj
      rw [hsupp j hj,hf]
    · intro j _ h1 h2 h3
      rw [hz j h1 h2 h3,hf]
  have hnew := q40 3 2 (2*q+r) (by decide) (by decide) u m hpos hwt he'
  dsimp only at hnew
  rw [hsingle (fun j z => j/2*z) (by simp),hsingle (fun j z => j%2*z) (by simp)] at hnew
  simp only [Nat.reduceDiv,Nat.reduceMod,zero_mul,one_mul,zero_add,add_zero] at hnew
  have hwt' := hwt
  rw [hsingle (fun j z => j*z) (by simp),one_mul] at hwt'
  have hq : (2*q+r)/2=q := by omega
  rw [q5,hq] at hnew
  let h := q-(b+c)
  have hq' : b+c+h=q := by dsimp [h]; omega
  have ha' : a+c=2*h+r := by omega
  have hcls := q120 (b+c) h r hr (by rw [←ha',hq']; exact hnew)
  have hpole := he'
  unfold q4 at hpole
  rw [hsingle (fun j z => j/2*z + padicValNat 3 z.factorial) (by simp)] at hpole
  simp only [Nat.reduceDiv,zero_mul,one_mul,zero_add,q5,hq] at hpole
  have heval := q28 3 b c
  have hae : padicValNat 3 a.factorial = padicValNat 3 (a+c).factorial := by
    have := q7 3 (Nat.le_add_right a c)
    omega
  have hfact (n : ℕ) (hn : n<3) : padicValNat 3 n.factorial=0 :=
    padicValNat.eq_zero_of_not_dvd (fun h => (not_le.mpr hn) ((Fact.out : Nat.Prime 3).dvd_factorial.mp h))
  have ht3 : padicValNat 3 (Nat.factorial 3)=1 := by
    simpa using padicValNat_factorial_mul (p:=3) 1
  have hunit : 0<q → b=q-1 → c=1 → ¬3 ∣ q := by
    intro hq0 hb hc hdiv
    have ha0 : a=0 := by omega
    have ho : q=b+1 := by omega
    rw [ha0,hc] at hpole
    simp at hpole
    have hvan : padicValNat 3 (b+1)=0 := by
      rw [ho,Nat.factorial_succ,padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)] at hpole
      change padicValNat 3 b.succ = 0
      omega
    rcases padicValNat.eq_zero_iff.mp hvan with he | he | he
    · omega
    · omega
    · exact he (ho ▸ hdiv)
  have hform (i j x y : ℕ) (heq : ∀ z, m z = twoPart i j x y z) : m=twoPart i j x y :=
    funext heq
  rcases hcls with hc0|⟨hc1,hr1,hqu⟩
  · by_cases hcz : c=0
    · have hbq : b=q := by omega
      have har : a=r := by omega
      left
      apply hform
      intro j
      by_cases h1 : j=1
      · subst j; simp [twoPart,←har,a]
      by_cases h2 : j=2
      · subst j; simp [twoPart,←hbq,b]
      by_cases h3 : j=3
      · subst j; simp [twoPart,←hcz,c]
      · simp [twoPart,h1,h2,hz j h1 h2 h3]
    · have hc1 : c=1 := by omega
      have hr1 : r=1 := by omega
      have hq0 : 0<q := by omega
      have hbq : b=q-1 := by omega
      have ha0 : a=0 := by omega
      refine Or.inr ⟨hr1,hq0,hunit hq0 hbq hc1,Or.inr ?_⟩
      apply hform
      intro j
      by_cases h1 : j=1
      · subst j; simp [twoPart,←ha0,a]
      by_cases h2 : j=2
      · subst j; simp [twoPart,←hbq,b]
      by_cases h3 : j=3
      · subst j; simp [twoPart,←hc1,c]
      · simp [twoPart,h2,h3,hz j h1 h2 h3]
  · have hat : a+c=3 := by omega
    have ha3 : a=3 := by
      by_contra! hne
      rw [hat,ht3] at hae
      have := hfact a (by omega)
      omega
    have hc0 : c=0 := by omega
    have hbq : b=q-1 := by omega
    refine Or.inr ⟨hr1,by omega,by rwa [←hq',hc1],Or.inl ?_⟩
    apply hform
    intro j
    by_cases h1 : j=1
    · subst j; simp [twoPart,←ha3,a]
    by_cases h2 : j=2
    · subst j; simp [twoPart,←hbq,b]
    by_cases h3 : j=3
    · subst j; simp [twoPart,←hc0,c]
    · simp [twoPart,h1,h2,hz j h1 h2 h3]

end CubicFactorial

namespace CubicFactorial

lemma q78 :
    (q2 3 ⟨_,q8 1⟩).natDegree=4 :=
  q14 3 0 1 4 q86 (by decide) (by norm_num)

lemma q79 :
    (q2 3 ⟨_,q8 2⟩).natDegree=3 := q69

lemma q68 :
    (q2 3 ⟨_,q8 3⟩).natDegree=10 :=
  q14 3 1 3 10 q70 (by decide) (by norm_num)

lemma q43 (n a b j : ℕ) (hj : j=1 ∨ j=3)
    (hwt : 2*a+j*b=n) :
    let R := q2 3 (q6 3 (Icc 1 n) q9
      (twoPart 2 j a b) (fun z _ => q8 z))
    R≠0 ∧ R.natDegree = 3*a+(3*j+1)*b := by
  dsimp only
  have htwo : a≠0 → 2 ∈ Icc 1 n := fun ha => mem_Icc.mpr ⟨by decide,by omega⟩
  have hjmem : b≠0 → j ∈ Icc 1 n := by
    intro hb
    have h := Nat.le_mul_of_pos_right j (Nat.pos_of_ne_zero hb)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have h2 := q79
  have hdeg : (q2 3 ⟨_,q8 j⟩).natDegree = 3*j+1 := by
    rcases hj with rfl|rfl
    · exact q78
    · exact q68
  have hn2 : q2 3 ⟨_,q8 2⟩ ≠ 0 := by intro hz; simp [hz] at h2
  have hnj : q2 3 ⟨_,q8 j⟩ ≠ 0 := by intro hz; simp [hz] at hdeg
  obtain ⟨hn,he⟩ := q42 3 (Icc 1 n) q9
    q8 2 j a b (by omega) htwo hjmem hn2 hnj
  rw [h2,hdeg] at he
  exact ⟨hn,he.trans (by ring)⟩

lemma q117 (n a b : ℕ) (hwt : 2*a+b=n) :
    q4 3 (Icc 1 n) q9 (twoPart 2 1 a b) =
      a + padicValNat 3 a.factorial + padicValNat 3 b.factorial := by
  obtain ⟨ha,hb⟩ := q81 2 n a b (by decide) hwt
  unfold q4
  rw [q63 _ 2 1 a b (by decide) ha hb
    (fun j c => q9 j*c + padicValNat 3 c.factorial) (by simp)]
  simp [q9,add_assoc]

theorem q73
    (Q : ℕ → Polynomial ℚ) (h0 : Q 0=1)
    (hQ : ∀ j k : ℕ, (Q (j+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q j).eval (i : ℚ)) (n : ℕ) :
    (q37 (Q n)).factorization 3 = q5 3 2 n := by
  classical
  let q := n/2
  let r := n%2
  have hnqr : 2*q+r=n := by dsimp [q,r]; omega
  have hr : r≤1 := by dsimp [r]; omega
  let Good := r=1 ∧ 0<q ∧ ¬3 ∣ q
  let a := if Good then q-1 else q
  let b := if Good then 3 else r
  let D := 3*a+4*b
  have hwt : 2*a+b=n := by
    dsimp [a,b]
    split_ifs with h
    · rcases h with ⟨hr1,hq0,_⟩; omega
    · exact hnqr
  have ha : q4 3 (Icc 1 n) q9 (twoPart 2 1 a b) = q5 3 2 n := by
    rw [q117 n a b hwt]
    change a + padicValNat 3 a.factorial + padicValNat 3 b.factorial = q + padicValNat 3 q.factorial
    dsimp [a,b]
    split_ifs with h
    · rcases h with ⟨hr1,hq0,hq⟩
      have hstep : q=(q-1).succ := by omega
      have hval : padicValNat 3 q.factorial = padicValNat 3 (q-1).factorial := by
        nth_rw 1 [hstep]
        rw [Nat.factorial_succ,padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
          ←hstep,padicValNat.eq_zero_of_not_dvd hq,zero_add]
      have hf : padicValNat 3 (Nat.factorial 3)=1 := by
        simpa using padicValNat_factorial_mul (p:=3) 1
      omega
    · have hvr : padicValNat 3 r.factorial=0 := padicValNat.eq_zero_of_not_dvd
        (fun hd => (show ¬3≤r by omega) ((Fact.out : Nat.Prime 3).dvd_factorial.mp hd))
      rw [hvr,add_zero]
  obtain ⟨v,hv,hvdiv,hvm⟩ := q85 2 n a b (by decide) hwt
  let V : {l // l ∈ (Icc 1 n).finsuppAntidiag n} := ⟨v,hv⟩
  obtain ⟨hQloc,hQsum⟩ :=
    q47 3 2 n (by decide) (by decide) q16 Q h0 hQ
  let R (l : {l // l ∈ (Icc 1 n).finsuppAntidiag n}) :=
    q2 3 ⟨_,q12 3 2 n (by decide) (by decide) q16 l l.property⟩
  apply q23 3 _ (Q n) hQloc
  rw [hQsum]
  have hR (l : {l // l ∈ (Icc 1 n).finsuppAntidiag n})
      (hg : ∀ j∈Icc 1 n, j∣l.val j) :
      R l = if q5 3 2 n = q4 3 (Icc 1 n) q9 (fun j => l.val j/j)
        then q2 3 (q6 3 (Icc 1 n) q9 (fun j => l.val j/j)
          (fun j _ => q8 j)) else 0 := by
    have hwt := (q13 n l l.property hg).1
    apply q27 3 2 n (by decide) (by decide) q16
      q9 q8 l l.property hg
    apply (q99 (Icc 1 n) (fun j => l.val j/j)).trans
    simpa only [q4,id_eq,hwt] using
      q34 3 2 (by decide) (by decide) (Icc 1 n) id (fun j => l.val j/j)
        (fun j hj => (mem_Icc.mp hj).1)
  have hV : (R V).coeff D ≠ 0 := by
    have hRV := hR V hvdiv
    dsimp only [V] at hRV
    rw [hvm,if_pos ha.symm] at hRV
    obtain ⟨hne,hdegree⟩ := q43 n a b 1 (Or.inl rfl) (by omega)
    change _ = D at hdegree
    rw [hRV,←hdegree,Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hne
  suffices hcoeff : (∑ l∈((Icc 1 n).finsuppAntidiag n).attach, R l).coeff D ≠ 0 by
    intro hz
    apply hcoeff
    simpa only [R,Polynomial.coeff_zero] using congrArg (fun P : Polynomial (q50 3) => P.coeff D) hz
  simp only [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single_of_mem V (Finset.mem_attach _ _)]; exact hV
  intro l hl hne
  by_cases hg : ∀ j∈Icc 1 n, j∣l.val j
  · rw [hR l hg]
    split_ifs with he
    · have ⟨hw,hs⟩ := q13 n l l.property hg
      have hcls := q61 (Icc 1 n) (fun j => l.val j/j) q r hr hs
        (fun j hj => (mem_Icc.mp hj).1) (hw.trans hnqr.symm)
        (hnqr.symm ▸ he.symm)
      have hexclude (heq : (fun j => l.val j/j) = twoPart 2 1 a b) : False :=
        hne (Subtype.ext (q56 n l v l.property hv hg hvdiv (heq.trans hvm.symm)))
      rcases hcls with hbase | ⟨hr1,hq0,hq,hopt | hthird⟩
      · by_cases h : Good
        · rw [hbase]
          have hdegree := (q43 n q r 1 (Or.inl rfl) (by omega)).2
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          rw [hdegree]
          simp [D,a,b,h]
          omega
        · exact False.elim (hexclude (by simpa [a,b,h] using hbase))
      · have h : Good := ⟨hr1,hq0,hq⟩
        exact False.elim (hexclude (by simpa [a,b,h] using hopt))
      · have h : Good := ⟨hr1,hq0,hq⟩
        rw [hthird]
        have hdegree := (q43 n (q-1) 1 3 (Or.inr rfl) (by omega)).2
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        rw [hdegree]
        simp [D,a,b,h]
    · simp
  · have hz : (⟨_,q12 3 2 n (by decide) (by decide) q16 l l.property⟩
        : q1 3)=0 := by
      apply Subtype.ext
      change (3 : Polynomial ℚ)^(q5 3 2 n)*q21 n l=0
      rw [q52 n l hg,mul_zero]
    change (q2 3 ⟨_,q12 3 2 n (by decide) (by decide)
      q16 l l.property⟩).coeff D = 0
    rw [hz,map_zero,Polynomial.coeff_zero]

end CubicFactorial

namespace CubicFactorial
/-- Clear the Newton factorials once for any coefficient subring. -/
theorem q139 (A : Subring (Polynomial ℚ)) (Q : ℕ → Polynomial ℚ)
    (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ))
    (hs : ∀ j : ℕ, (4 : Polynomial ℚ)^(j+1) * q22 (3*(j+1)) ∈ A) (n : ℕ) :
    (4 : Polynomial ℚ)^n * (n.factorial : Polynomial ℚ) * Q n ∈ A := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [h0]
    | succ n =>
      have h := q118 Q h0 hQ n
      have he : (4 : Polynomial ℚ)^(n+1) * ((n+1).factorial : Polynomial ℚ) * Q (n+1) =
          ((4 : Polynomial ℚ)^(n+1) * (n.factorial : Polynomial ℚ)) *
            (Q (n+1) * Polynomial.C (n+1 : ℚ)) := by
        rw [Nat.factorial_succ, map_add, map_one, Polynomial.C_eq_natCast]; push_cast; ring
      rw [he, h, mul_sum]
      apply A.sum_mem; intro ab hab
      have hab' : ab.1 + ab.2 = n := by simpa using hab
      obtain ⟨t, ht⟩ := Nat.factorial_dvd_factorial (show ab.1 ≤ n by omega)
      have hrep : ((4 : Polynomial ℚ)^(n+1) * (n.factorial : Polynomial ℚ)) *
            (Q ab.1 * q22 (3*(ab.2+1))) =
          (4^ab.1 * (ab.1.factorial : Polynomial ℚ) * Q ab.1) *
            (4^(ab.2+1) * q22 (3*(ab.2+1))) * (t : Polynomial ℚ) := by
        rw [ht, show n+1=ab.1+(ab.2+1) by omega, pow_add, Nat.cast_mul]; ring
      rw [hrep]
      exact A.mul_mem (A.mul_mem (ih ab.1 (by omega)) (hs ab.2)) (natCast_mem A t)

/-- The denominator of each Bernoulli number contains any fixed prime at most once. -/
lemma q121 (j : ℕ) (hj : 2 ≤ j) :
    (4^j / (2*(3*(j : ℚ)+1)) : ℚ) ∈ (Rat.padicValuation 2).integer := by
  have hsmall : 3*j+1 < 4^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  obtain ⟨k,m,hm,hkm⟩ := Nat.exists_eq_two_pow_mul_odd (show 3*j+1 ≠ 0 by omega)
  have hmpos : 0 < m := by rcases hm with ⟨a,ha⟩; omega
  have hk : k < 2*j := by
    apply (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
    calc
      2^k ≤ 2^k*m := Nat.le_mul_of_pos_right _ hmpos
      _ = 3*j+1 := hkm.symm
      _ < 2^(2*j) := by simpa [pow_mul] using hsmall
  have he : (4^j / (2*(3*(j : ℚ)+1)) : ℚ) = 2^(2*j-k-1) * (m : ℚ)⁻¹ := by
    have h' : 3*(j : ℚ)+1 = 2^k * m := by exact_mod_cast hkm
    have hmne : (m : ℚ) ≠ 0 := by exact_mod_cast hmpos.ne'
    rw [h']; field_simp
    have hexp : 2*j = (2*j-k-1) + k + 1 := by omega
    calc
      (4 : ℚ)^j = 2^(2*j) := by rw [pow_mul]; norm_num
      _ = _ := by
        conv_lhs => rw [hexp, pow_succ, pow_add]
        ring
  rw [he]
  apply Subring.mul_mem
  · exact Subring.pow_mem _ (by norm_num) _
  · apply Rat.padicValuation_le_one_iff.mpr
    rw [Rat.inv_natCast_den, if_neg hmpos.ne']
    exact hm.not_two_dvd_nat

lemma q115 (j : ℕ) (hj : 0 < j) :
    (4 : Polynomial ℚ)^j * q22 (3*j) ∈ q1 2 := by
  by_cases h1 : j = 1
  · subst j
    have h : (4 : Polynomial ℚ)^1 * q22 (3*1) = Polynomial.X^2 * (Polynomial.X+1)^2 := by
      apply Polynomial.funext; intro x
      norm_num [q22, Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one,
        bernoulli'_two, bernoulli'_three, Nat.choose, Polynomial.eval_finsetSum]
      ring
    rw [h]
    exact (q1 2).mul_mem ((q1 2).pow_mem (x_local 2) _)
      ((q1 2).pow_mem ((q1 2).add_mem (x_local 2) (q1 2).one_mem) _)
  · have hs := q121 j (by omega)
    rw [q22, mul_sum]
    apply (q1 2).sum_mem; intro i hi
    have hC : (4 : Polynomial ℚ)^j *
        (Polynomial.C (bernoulli' i * (3*j+1).choose i / (↑(3*j)+1)) *
        Polynomial.X^(3*j+1-i)) =
        Polynomial.C ((4^j/(2*(3*(j : ℚ)+1))) * (2*bernoulli' i) * ((3*j+1).choose i)) *
        Polynomial.X^(3*j+1-i) := by
      rw [← mul_assoc, show (4 : Polynomial ℚ)^j = Polynomial.C ((4 : ℚ)^j) by rw [map_pow, Polynomial.C_ofNat], ← map_mul]
      congr 2
      push_cast
      field_simp
    rw [hC]
    exact (q1 2).mul_mem (q20 2 _ (((Rat.padicValuation 2).integer.mul_mem
      ((Rat.padicValuation 2).integer.mul_mem hs (q18 2 i))
      (natCast_mem _ _)))) ((q1 2).pow_mem (x_local 2) _)

theorem q122 (Q : ℕ → Polynomial ℚ) (h0 : Q 0 = 1)
    (hQ : ∀ n k : ℕ, (Q (n+1)).eval (k : ℚ) =
      ∑ i ∈ Icc 1 k, (i : ℚ)^3 * (Q n).eval (i : ℚ)) (n : ℕ) :
    (4 : Polynomial ℚ)^n * (n.factorial : Polynomial ℚ) * Q n ∈ q1 2 :=
  q139 _ Q h0 hQ (fun j => q115 (j+1) (by omega)) n


end CubicFactorial
namespace OMA.S_oeis_a203484
open CubicFactorial

theorem q126 {Q : ℕ → Polynomial ℚ} (hQ : IsQ 3 Q) (n : ℕ) :
    padicValNat 2 (gfact Q n) = padicValNat 2 (4^n * n.factorial) := by
  let D := 4^n * n.factorial
  have hn : D ≠ 0 := by dsimp [D]; positivity
  have hmul : Polynomial.C (D : ℚ) * Q n ∈ q1 2 := by
    have h := q122 Q hQ.1 hQ.2 n
    simpa [D, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, Polynomial.C_ofNat,
      Polynomial.C_eq_natCast] using h
  rw [← Nat.factorization_def _ Nat.prime_two, ← Nat.factorization_def _ Nat.prime_two]
  exact le_antisymm (q64 _ _ D hn hmul)
    ((Nat.factorization_le_iff_dvd hn (q33 (Q n))).mpr
      (q124 Q hQ.1 hQ.2 n) 2)

theorem gfact_mul_dvd {Q : ℕ → Polynomial ℚ} (hQ : IsQ 3 Q) (a b : ℕ) :
    gfact Q a * gfact Q b ∣ gfact Q (a+b) := by
  have hg (n : ℕ) : gfact Q n ≠ 0 := q33 (Q n)
  rw [←Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (hg a) (hg b)) (hg (a+b))]
  intro p
  rw [Nat.factorization_mul (hg a) (hg b), Finsupp.add_apply]
  by_cases hp : p.Prime
  · letI : Fact p.Prime := ⟨hp⟩
    by_cases h2 : p=2
    · subst p
      have hd (n : ℕ) : (4^n*n.factorial : ℕ)≠0 := by positivity
      have hv (n : ℕ) : (gfact Q n).factorization 2 = (4^n*n.factorial).factorization 2 := by
        simp only [Nat.factorization_def _ Nat.prime_two,q126 hQ]
      simp only [hv]
      have hdiv : (4^a*a.factorial)*(4^b*b.factorial) ∣ 4^(a+b)*(a+b).factorial := by
        rw [pow_add, mul_mul_mul_comm]
        exact Nat.mul_dvd_mul_left _ (Nat.factorial_mul_factorial_dvd_factorial_add a b)
      have ht := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (hd a) (hd b)) (hd (a+b))).mpr hdiv 2
      simpa only [Nat.factorization_mul (hd a) (hd b),Finsupp.add_apply] using ht
    by_cases h3 : p=3
    · subst p
      have hv (n : ℕ) : (gfact Q n).factorization 3 = q5 3 2 n :=
        q73 Q hQ.1 hQ.2 n
      simpa only [hv] using q65 3 2 a b
    have hp5 : 5≤p := by
      have hsmall := hp.two_le
      by_contra! h
      interval_cases p <;> simp_all
      exact (by decide : ¬Nat.Prime 4) hp
    have hdvd : ¬3 ∣ p := fun h => h3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h).symm
    have he : ∃ d : ℕ, 3*d+1=p ∨ 3*d+1=2*p := by
      rcases (show p%3=1 ∨ p%3=2 by omega) with h|h
      · exact ⟨p/3,Or.inl (by omega)⟩
      · exact ⟨(2*p)/3,Or.inr (by omega)⟩
    obtain ⟨d,hd⟩ := he
    have hv (n : ℕ) : (gfact Q n).factorization p = q5 p d n :=
      q72 p d hp5 hd Q hQ.1 hQ.2 n
    simpa only [hv] using q65 p d a b
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OMA.S_oeis_a203484

theorem OMA.solution : OMA.R_oeis_a203484_R1.H2 := by
  intro Q hQ a b
  exact OMA.S_oeis_a203484.gfact_mul_dvd hQ a b
