import OMAReductions.R_Erdos479_erdos_479_R1_H2_R2

/-
# Negative powers of two and the odd part of the modulus

For i ≥ 1 and j ≥ 1, there are infinitely many n with two-adic
valuation j and 2^n congruent to -(2^i) modulo n if and only if
j ≤ i and 2^j ≠ i. This includes j = i. The proof below also handles
the diagonal obstruction, on which the only admissible odd cofactor is 1.

The case (i,j) = (5,1) uses the seed 1506482. The certificate checks
its two odd prime factors at much smaller exponents.

For the first step when s = 2^j ≤ i-4 take e = i-s and a primitive prime p
of exponent 2e. Then sp-i is an odd multiple of e. For later steps take
e = n-i instead. The new prime exceeds n, so adjoining it to the odd
cofactor preserves all the old divisibilities.

The growth idea is from team note 1784152. The cyclotomic argument below
is the base-two Bang–Zsigmondy proof from the merged Erdős 977 file.
The two remaining hypotheses concern nonpowers only.
-/
-- Credit: @tibbar213
-- uses note #1784152

namespace OMA.R_Erdos479_erdos_479_R1_H2_R2_H2_R1

open Polynomial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos977.erdos_977.variants.schinzel.lean#L18-L318 (via LTS Wiki)
lemma dvd_sub_one_of_orderOf {q d : ℕ} [Fact q.Prime] (h : orderOf (2 : ZMod q) = d)
    (hd : 0 < d) : d ∣ q - 1 := by
  have h1 : (2 : ZMod q) ^ d = 1 := by aesop
  rw [← h]
  apply ZMod.orderOf_dvd_card_sub_one
  intro h0
  rw [h0, zero_pow hd.ne'] at h1
  exact zero_ne_one h1

lemma P_lemma (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  have := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by grind
  have : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have ha0 : (a : ZMod q) ≠ 0 := hprim.ne_zero hm'0
  have hdvd : m' ∣ q - 1 := by grind [hprim.eq_orderOf, ZMod.orderOf_dvd_card_sub_one]
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by
      rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by
      have := hq.pos; positivity
    have hb1 : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    obtain ⟨c, hc⟩ := hb1
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2:ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le
        nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
        rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1:ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q:ℤ) ^ 2 ∣ (q : ℤ) := by
      have := (dvd_sub (hsq.trans hS) key)
      simpa using this
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

lemma le_of_prime_factors (N n e : ℕ) (hN : 1 < N) (hn : 0 < n)
    (h : ∀ q, q.Prime → q ∣ N → q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧ N.factorization q ≤ e) :
    N ≤ (Nat.maxPrimeFac n) ^ e := by
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hqn, hqmax, hqe⟩ := h q hq hqN
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = q := by grind
  have hNe := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
  have hf : N.factorization q = N.primeFactorsList.length := by
    conv_lhs => rw [hNe]
    simp [hq.factorization_pow]
  rw [hNe, ← hf]
  calc q ^ N.factorization q ≤ q ^ e := Nat.pow_le_pow_right hq.pos hqe
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_maxPrimeFac hn.ne' hq hqn) e

lemma norm_cyclotomic_le (m : ℕ) (hm : 0 < m) (Y : ℂ) :
    ‖eval Y (cyclotomic m ℂ)‖ ≤ (‖Y‖ + 1) ^ Nat.totient m := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y - μ‖ ≤ ‖Y‖ + ‖μ‖ := norm_sub_le _ _
    _ = ‖Y‖ + 1 := by rw [hμ.norm'_eq_one hm.ne']

lemma norm_cyclotomic_ge (m : ℕ) (hm : 0 < m) (Y : ℂ) (hY : 1 ≤ ‖Y‖) :
    (‖Y‖ - 1) ^ Nat.totient m ≤ ‖eval Y (cyclotomic m ℂ)‖ := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => sub_nonneg.2 hY)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y‖ - 1 = ‖Y‖ - ‖μ‖ := by rw [hμ.norm'_eq_one hm.ne']
    _ ≤ ‖Y - μ‖ := norm_sub_norm_le _ _

lemma eval_cyclotomic_mul_pow (R : Type*) [CommRing R] (r : ℕ) (hr : r.Prime) (a : ℕ)
    (har : r ∣ a) : ∀ (t : ℕ) (z : R),
    eval z (cyclotomic (a * r ^ t) R) = eval (z ^ (r ^ t)) (cyclotomic a R)
  | 0, z => by simp
  | t + 1, z => by
    rw [pow_succ, ← mul_assoc, ← cyclotomic_expand_eq_cyclotomic hr (dvd_mul_of_dvd_left har _),
      expand_eval, eval_cyclotomic_mul_pow R r hr a har t, ← pow_mul]
    ring

lemma lower_bound (r s m : ℕ) (hr : r.Prime) (hs : 1 ≤ s) (hm : 0 < m) (hrm : ¬ r ∣ m)
    (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ((‖z‖ ^ (r ^ (s - 1))) ^ r - 1) ^ Nat.totient m ≤
      ‖eval z (cyclotomic (r ^ s * m) ℂ)‖ * (‖z‖ ^ (r ^ (s - 1)) + 1) ^ Nat.totient m := by
  have hk : r ^ s * m = (m * r) * r ^ (s - 1) := by
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
    grind
  have h1 : eval z (cyclotomic (r ^ s * m) ℂ) =
      eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) := by
    rw [hk, eval_cyclotomic_mul_pow ℂ r hr (m * r) (dvd_mul_left r m)]
  have h2 : eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) *
      eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ) =
      eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ) := by
    rw [← eval_mul, ← cyclotomic_expand_eq_cyclotomic_mul hr hrm, expand_eval]
  have hy : ‖z ^ (r ^ (s - 1))‖ = ‖z‖ ^ (r ^ (s - 1)) := norm_pow _ _
  have hy1 : 1 ≤ ‖z ^ (r ^ (s - 1))‖ := hy ▸ one_le_pow₀ hz
  have h3 := norm_cyclotomic_ge m hm ((z ^ (r ^ (s - 1))) ^ r)
    (by rw [norm_pow]; exact one_le_pow₀ hy1)
  have h4 := norm_cyclotomic_le m hm (z ^ (r ^ (s - 1)))
  rw [norm_pow, hy] at h3
  rw [hy] at h4
  rw [h1]
  calc _ ≤ ‖eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ)‖ := h3
    _ = ‖eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ)‖ *
        ‖eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ)‖ := by rw [← h2, norm_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)

lemma pow_ineq (u A c r : ℝ) (φ : ℕ) (hφ : φ ≠ 0) (hu : 0 < u + 1) (hc : 0 ≤ c)
    (hA : c * (u + 1) < A) (hr : r ≤ c ^ φ) : r * (u + 1) ^ φ < A ^ φ := by
  calc r * (u + 1) ^ φ ≤ c ^ φ * (u + 1) ^ φ := mul_le_mul_of_nonneg_right hr (pow_pos hu _).le
    _ = (c * (u + 1)) ^ φ := (mul_pow _ _ _).symm
    _ < A ^ φ := pow_lt_pow_left₀ hA (by positivity) hφ

lemma grow (u : ℝ) (hu : 14 / 5 ≤ u) : ∀ r : ℕ, 3 ≤ r → (r : ℝ) * (u + 1) < u ^ r - 1 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have h2 : 14 / 5 * u ≤ u * u := mul_le_mul_of_nonneg_right hu (by linarith)
    have h3 : 14 / 5 * (u * u) ≤ u * (u * u) := mul_le_mul_of_nonneg_right hu (by positivity)
    push_cast
    nlinarith
  | succ r hr ih =>
    have hu0 : 0 < u := by linarith
    have h1 := mul_lt_mul_of_pos_left ih hu0
    push_cast
    rw [pow_succ]
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    have h2 : (0:ℝ) ≤ (u + 1) * (u * r - r - 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

lemma grow2 : ∀ r : ℕ, 11 ≤ r → (r : ℝ) * (Real.sqrt 2 + 1) < Real.sqrt 2 ^ r - 1 := by
  have ht2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have : Real.sqrt 2 ^ 11 = 32 * Real.sqrt 2 := by grind
    rw [this]; push_cast; nlinarith
  | succ r hr ih =>
    have h1 := mul_lt_mul_of_pos_left ih (by linarith : (0:ℝ) < Real.sqrt 2)
    push_cast
    rw [pow_succ]
    have : (11:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith

lemma grow3 : ∀ r : ℕ, 4 ≤ r → 3 * r + 1 < 2 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih => rw [pow_succ]; omega

lemma totient_ge_two (m : ℕ) (hm : 3 ≤ m) : 2 ≤ Nat.totient m := by
  have h1 := Nat.totient_even (by omega : 2 < m)
  have h2 : 0 < Nat.totient m := Nat.totient_pos.2 (by omega)
  grind


lemma conclude (X u A r : ℝ) (φ : ℕ) (hu : 0 < u + 1) (LB : A ^ φ ≤ X * (u + 1) ^ φ)
    (key : r * (u + 1) ^ φ < A ^ φ) : r < X :=
  lt_of_mul_lt_mul_right (lt_of_lt_of_le key LB) (pow_pos hu _).le

lemma cyc_two_complex (n : ℕ) :
    ‖eval (2:ℂ) (cyclotomic n ℂ)‖ = ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
  have := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom ℂ)
  simp only [eq_intCast, Int.cast_ofNat] at this
  rw [this, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

lemma zsigmondy (n : ℕ) (hn : 7 ≤ n) : ∃ q, q.Prime ∧ orderOf (2 : ZMod q) = n := by
  have hN1 : 1 < (eval (2:ℤ) (cyclotomic n ℤ)).natAbs := by
    have := sub_one_lt_natAbs_cyclotomic_eval (n := n) (q := 2) (by omega) (by norm_num)
    omega
  have hodd : ¬ (2:ℤ) ∣ eval (2:ℤ) (cyclotomic n ℤ) := by
    have h := sub_dvd_eval_sub (2:ℤ) 0 (cyclotomic n ℤ)
    rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ (by omega)] at h
    omega
  by_contra hcon
  push Not at hcon
  have hall : ∀ q, q.Prime → q ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs → q ∣ n := by
    intro q hq hqN
    by_contra hqn
    apply hcon q hq
    have := Fact.mk hq
    have : NeZero (n : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqn⟩
    have hroot : IsRoot (cyclotomic n (ZMod q)) (2 : ZMod q) := by
      rw [IsRoot.def]
      have := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom (ZMod q))
      simp only [eq_intCast, Int.cast_ofNat] at this
      rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.2 hqN
    exact ((isRoot_cyclotomic_iff).1 hroot).eq_orderOf.symm
  have hP : ∀ q, q.Prime → q ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs →
      q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧
        (eval (2:ℤ) (cyclotomic n ℤ)).natAbs.factorization q ≤ 1 := by
    intro q hq hqN
    have hqn := hall q hq hqN
    have hqΦ : (q:ℤ) ∣ eval (2:ℤ) (cyclotomic n ℤ) := Int.natCast_dvd.2 hqN
    have hq2 : q ≠ 2 := by grind
    obtain ⟨h1, h2⟩ := P_lemma 2 (by norm_num) n q (by omega) hq hq2 hqn hqΦ
    refine ⟨hqn, h1, ?_⟩
    by_contra hf
    push Not at hf
    apply h2
    have : q ^ 2 ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs :=
      (hq.pow_dvd_iff_le_factorization (by omega)).2 hf
    exact Int.natCast_dvd.2 (by exact_mod_cast this)
  have hle := le_of_prime_factors _ n 1 hN1 (by omega) hP
  rw [pow_one] at hle
  obtain ⟨q0, hq0, hq0N⟩ := Nat.exists_prime_and_dvd hN1.ne'
  obtain ⟨hq0n, -, -⟩ := hP q0 hq0 hq0N
  have hrp : (Nat.maxPrimeFac n).Prime := Nat.prime_maxPrimeFac_of_one_lt n (by omega)
  have hr3 : 3 ≤ Nat.maxPrimeFac n := by omega
  set r := Nat.maxPrimeFac n with hr
  obtain ⟨s, m, hrm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) r (by omega)
  have hm : 0 < m := by grind
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exfalso
      have hrn : r ∣ n := hr ▸ Nat.maxPrimeFac_dvd
      rw [h, pow_zero, one_mul] at hnm; rw [hnm] at hrn; exact hrm hrn
    · exact h
  have LB := lower_bound r s m hrp hs hm hrm (2:ℂ) (by norm_num)
  rw [← hnm, cyc_two_complex] at LB
  have h2n : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h2n] at LB
  have hφ : Nat.totient m ≠ 0 := (Nat.totient_pos.2 hm).ne'
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr3
  have key : (r:ℝ) < ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
    apply conclude _ _ _ _ _ (by positivity) LB
    rcases (by omega : s = 1 ∨ 2 ≤ s) with hs1 | hs2
    · subst hs1
      simp only [Nat.sub_self, pow_zero, pow_one]
      rcases (by omega : r = 3 ∨ 4 ≤ r) with hr3' | hr4
      · have hm3 : 3 ≤ m := by rw [hr3', pow_one] at hnm; omega
        have hφ2 := totient_ge_two m hm3
        apply pow_ineq _ _ (23 / 10) _ _ hφ (by norm_num) (by norm_num)
        · rw [hr3']; norm_num
        · rw [hr3']
          calc ((3:ℕ):ℝ) ≤ (23/10) ^ 2 := by norm_num
            _ ≤ _ := pow_le_pow_right₀ (by norm_num) hφ2
      · apply pow_ineq _ _ r _ _ hφ (by norm_num) (by positivity)
        · have := grow3 r hr4
          have : ((3 * r + 1 : ℕ) : ℝ) < ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at this
          linarith
        · exact le_self_pow₀ (by linarith) hφ
    · have hu : (14 / 5 : ℝ) ≤ 2 ^ (r ^ (s - 1)) := by
        have h1 : 3 ≤ r ^ (s - 1) :=
          le_trans hr3 (Nat.le_self_pow (by omega) r)
        calc (14 / 5 : ℝ) ≤ 2 ^ 3 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) h1
      apply pow_ineq _ _ r _ _ hφ (by positivity) (by positivity)
      · exact grow _ hu r hr3
      · exact le_self_pow₀ (by linarith) hφ
  have : ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) ≤ r := by exact_mod_cast hle
  grind

lemma getPrime (e : ℕ) (he : 4 ≤ e) :
    ∃ p : ℕ, p.Prime ∧ 2*e < p ∧ 2*e ∣ p-1 ∧ p ∣ 2^e+1 := by
  obtain ⟨p, hp, ho⟩ := zsigmondy (2*e) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hd := dvd_sub_one_of_orderOf ho (by omega)
  have hl := Nat.le_of_dvd (by have := hp.one_lt; omega : 0 < p-1) hd
  refine ⟨p, hp, by omega, hd, ?_⟩
  have hsq : ((2 : ZMod p)^e)^2 = 1 := by
    rw [← pow_mul, mul_comm e, ← ho, pow_orderOf_eq_one]
  rcases sq_eq_one_iff.mp hsq with h | h
  · have hdiv := orderOf_dvd_of_pow_eq_one h
    rw [ho] at hdiv
    have := Nat.le_of_dvd (by omega : 0 < e) hdiv
    omega
  · rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h, neg_add_cancel]

/-- Growth preserves the odd cofactor condition, including the prescribed
    power of two in the modulus. The primitive prime exceeds the old modulus. -/
lemma growSeed {i s m : ℕ} (hs : 0 < s) (hm : Odd m)
    (hi : 2*i < s*m) (he : 4 ≤ s*m-i) (hd : m ∣ 2^(s*m-i)+1) :
    ∃ b : ℕ, m < b ∧ Odd b ∧ b ∣ 2^(s*b-i)+1 := by
  let e := s*m-i
  obtain ⟨p, hp, hl, ht, hp'⟩ := getPrime e he
  have hlm : m < p := by have := Nat.le_mul_of_pos_left m hs; dsimp [e] at hl; omega
  have hc : m.Coprime p := (hp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.le_of_dvd hm.pos h).not_gt hlm)).symm
  refine ⟨m*p, lt_mul_of_one_lt_right hm.pos hp.one_lt,
    hm.mul (hp.odd_of_ne_two (by dsimp [e] at hl; omega)), ?_⟩
  obtain ⟨t, ht⟩ := ht
  have ep : p = 1+2*e*t := by omega
  have eq : s*(m*p)-i = e*(2*(s*m*t)+1) := by
    rw [← mul_assoc, ep, mul_add, mul_one, add_comm, Nat.add_sub_assoc (by omega : i ≤ s*m)]
    change _ + e = _
    ring
  rw [eq, pow_mul]
  have ho : Odd (2*(s*m*t)+1) := ⟨_, rfl⟩
  exact (hc.mul_dvd_of_dvd_of_dvd hd hp').trans (by simpa using ho.nat_add_dvd_pow_add_pow (2^e) 1)

/-- A single admissible cofactor generates arbitrarily large odd cofactors. -/
lemma prescribed {i s m : ℕ} (hs : 0 < s) (hsd : s ∣ 2^i) (hm : Odd m)
    (hi : 2*i < s*m) (he : 4 ≤ s*m-i) (hd : m ∣ 2^(s*m-i)+1) :
    {n : ℕ | (∃ b : ℕ, Odd b ∧ n = s*b) ∧ (2 : ℤ)^n ≡ -(2^i) [ZMOD (n : ℤ)]}.Infinite := by
  have large (a : ℕ) : ∃ b : ℕ, a < b ∧ m ≤ b ∧ Odd b ∧ b ∣ 2^(s*b-i)+1 := by
    induction a with
    | zero => exact ⟨m, hm.pos, le_rfl, hm, hd⟩
    | succ a ih =>
      obtain ⟨b, hab, hmb, hb, hbd⟩ := ih
      have := Nat.mul_le_mul_left s hmb
      obtain ⟨c, hbc, hc, hcd⟩ := growSeed (i := i) hs hb (by omega) (by omega) hbd
      exact ⟨c, by omega, by omega, hc, hcd⟩
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨b, hab, hmb, hb, hbd⟩ := large a
  refine ⟨s*b, ⟨⟨b, hb, rfl⟩, ?_⟩, hab.trans_le (Nat.le_mul_of_pos_left b hs)⟩
  have h := mul_dvd_mul hsd hbd
  rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le (by have := Nat.mul_le_mul_left s hmb; omega)] at h
  rw [Int.modEq_iff_dvd, dvd_sub_comm, sub_neg_eq_add]
  exact_mod_cast h

/-- In particular, for every i ≥ 6 we may prescribe s = 2, obtaining
    infinitely many moduli congruent to two modulo four. -/
lemma smallPart (i s : ℕ) (hs : 2 ≤ s) (hsi : s+4 ≤ i) (hd : s ∣ 2^i) :
    {n : ℕ | (∃ b : ℕ, Odd b ∧ n = s*b) ∧ (2 : ℤ)^n ≡ -(2^i) [ZMOD (n : ℤ)]}.Infinite := by
  let e := i-s
  have he : 4 ≤ e := by dsimp [e]; omega
  have ei : i = s+e := by dsimp [e]; omega
  obtain ⟨p, hp, hl, ⟨t, ht⟩, hdv⟩ := getPrime e he
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at ht; omega)
  have hst := Nat.le_mul_of_pos_right s ht0
  have hprod : s*p = i + e*(2*(s*t-1)+1) := by
    have hh : p = 1+2*e*t := by omega
    rw [hh, ei]
    have hj : s*t = s*t-1+1 := by omega
    calc
      s*(1+2*e*t) = s+2*e*(s*t) := by ring
      _ = _ := by
        conv_lhs => rw [hj]
        ring
  have hlt : 2*i < s*p := by
    have := Nat.mul_le_mul_left e (show 3 ≤ 2*(s*t-1)+1 by omega)
    have h' := Nat.mul_le_mul_left s (show 2*e+1 ≤ p by omega)
    nlinarith
  apply prescribed (m := p) (by omega) hd (hp.odd_of_ne_two (by omega)) hlt (by omega)
  rw [hprod, Nat.add_sub_cancel_left, pow_mul]
  have ho : Odd (2*(s*t-1)+1) := ⟨_, rfl⟩
  exact hdv.trans (by simpa using ho.nat_add_dvd_pow_add_pow (2^e) 1)

/-- An odd multiplier exceeding one cannot extend the seed s = i.
    This is the obstruction to prescribing the 2-part of the modulus. -/
lemma diagonal {i b : ℕ} (hb : Odd b)
    (h : (2 : ℤ)^(i*b) ≡ -(2^i) [ZMOD ((i*b : ℕ) : ℤ)]) : b = 1 := by
  by_contra hne
  have hb1 : 1 < b := by have := hb.pos; omega
  rw [Int.modEq_iff_dvd, dvd_sub_comm, sub_neg_eq_add] at h
  have hd : i*b ∣ 2^(i*b)+2^i := by exact_mod_cast h
  have hbd := (dvd_mul_left b i).trans hd
  have hi' : i*b = i+i*(b-1) := by rw [← mul_one_add, Nat.add_sub_of_le hb1.le]
  rw [hi', pow_add, ← mul_add_one] at hbd
  have hm := (Nat.coprime_two_right.mpr hb).pow_right i
  have hx := hm.dvd_of_dvd_mul_left hbd
  obtain ⟨r, u, hu, hru⟩ := Nat.exists_eq_two_pow_mul_odd (show b-1 ≠ 0 by omega)
  let a := 2^(i*u)
  have hpow : b ∣ a^(2^r)+1 := by
    unfold a
    rw [← pow_mul, show i*u*2^r = i*(b-1) by rw [hru]; ring]
    exact hx
  have hall (l : List ℕ) (hl : ∀ p ∈ l, Nat.Prime p ∧ p ∣ b) :
      l.prod ≡ 1 [MOD 2^(r+1)] := by
    induction l with
    | nil => exact Nat.ModEq.refl 1
    | cons p t ih =>
      obtain ⟨hp, hpb⟩ := hl p (by simp)
      obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp
        (hb.ne_two_of_dvd_nat hpb) (hpb.trans hpow)
      have he : p ≡ 1 [MOD 2^(r+1)] := by
        rw [hk]
        exact (Nat.modEq_mul_modulus_add_iff.mpr (Nat.ModEq.refl 1)).symm
      simpa only [List.prod_cons, one_mul] using he.mul (ih fun q hq => hl q (by simp [hq]))
  have hlist := hall b.primeFactorsList (fun p hp =>
    ⟨Nat.prime_of_mem_primeFactorsList hp, Nat.dvd_of_mem_primeFactorsList hp⟩)
  rw [Nat.prod_primeFactorsList hb.pos.ne'] at hlist
  have hdiv := (Nat.modEq_iff_dvd' hb1.le).mp hlist.symm
  rw [hru, pow_succ] at hdiv
  exact hu.not_two_dvd_nat ((Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^r)) hdiv)

/-- The exceptional short jump for s=2, i=5. The two factors of the
    cofactor need exponents 69 and 21 respectively, both with odd quotient. -/
lemma certificate : 753241 ∣ 2^(2*753241-5)+1 := by
  have lift (a b d : ℕ) (ha : a ∣ 2^b+1) (hd : Odd d) (he : 2*753241-5 = b*d) :
      a ∣ 2^(2*753241-5)+1 := by
    rw [he, pow_mul]
    exact ha.trans (by simpa only [one_pow] using hd.nat_add_dvd_pow_add_pow (2^b) 1)
  exact (show Nat.Coprime 139 5419 by decide).mul_dvd_of_dvd_of_dvd
    (lift 139 69 21833 (by decide) (by decide) (by decide))
    (lift 5419 21 71737 (by decide) (by decide) (by decide))

lemma largePart (i s : ℕ) (hs : 2 ≤ s) (hsi : i+4 ≤ s) (hd : s ∣ 2^i) :
    {n : ℕ | (∃ b : ℕ, Odd b ∧ n = s*b) ∧ (2 : ℤ)^n ≡ -(2^i) [ZMOD (n : ℤ)]}.Infinite := by
  let e := s-i
  have he : 4 ≤ e := by dsimp [e]; omega
  obtain ⟨p, hp, hl, ⟨t, ht⟩, hdv⟩ := getPrime e he
  have hlt : 2*i+4 < s*p := by
    have := Nat.mul_le_mul_left s (by omega : 3 ≤ p)
    omega
  apply prescribed (m := p) (by omega) hd (hp.odd_of_ne_two (by omega)) (by omega) (by omega)
  have hprod : s*p-i = e*(2*(s*t)+1) := by
    have hh : p = 2*e*t+1 := by omega
    rw [hh, mul_add, mul_one, Nat.add_sub_assoc (by omega : i ≤ s)]
    change _ + e = _
    ring
  rw [hprod, pow_mul]
  have ho : Odd (2*(s*t)+1) := ⟨_, rfl⟩
  exact hdv.trans (by simpa using ho.nat_add_dvd_pow_add_pow (2^e) 1)

lemma nearby (i s : ℕ) (hi : 1 ≤ i) (hs : s = 2 ∨ s = 4 ∨ 8 ≤ s)
    (hsi : s < i+4) (his : i < s+4) (hne : s ≠ i) (hd : s ∣ 2^i) :
    {n : ℕ | (∃ b : ℕ, Odd b ∧ n = s*b) ∧ (2 : ℤ)^n ≡ -(2^i) [ZMOD (n : ℤ)]}.Infinite := by
  have useSeed (m : ℕ) (ho : Odd m) (h1 : 2*i < s*m) (h2 : 4 ≤ s*m-i)
      (h3 : m ∣ 2^(s*m-i)+1) := prescribed (by omega : 0 < s) hd ho h1 h2 h3
  by_cases h8 : s < 8
  · rcases hs with rfl | rfl | h
    · have : i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact useSeed 3 (by decide) (by decide) (by decide) (by decide)
      · exact useSeed 9 (by decide) (by decide) (by decide) (by decide)
      · exact useSeed 5 (by decide) (by decide) (by decide) (by decide)
      · exact useSeed 753241 (by decide) (by decide) (by decide) certificate
    · by_cases h7 : i = 7
      · subst i
        exact useSeed 33 (by decide) (by decide) (by decide) (by decide)
      have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;>
        first | exact useSeed 3 (by decide) (by decide) (by decide) (by decide)
              | exact useSeed 5 (by decide) (by decide) (by decide) (by decide)
    · omega
  by_cases ho : Odd (s*3-i)
  · apply useSeed 3 (by decide) (by omega) (by omega)
    simpa using ho.nat_add_dvd_pow_add_pow 2 1
  · rw [Nat.odd_iff] at ho
    apply useSeed 5 (by decide) (by omega) (by omega)
    obtain ⟨t, ht, he⟩ : ∃ t : ℕ, Odd t ∧ s*5-i = 2*t :=
      ⟨(s*5-i)/2, Nat.odd_iff.mpr (by omega), by omega⟩
    rw [he, pow_mul]
    change 4+1 ∣ 4^t+1
    simpa only [one_pow] using ht.nat_add_dvd_pow_add_pow 4 1

/-- Exact classification for every possible positive two-adic valuation. -/
theorem prescribedPart (i j : ℕ) (hj : 1 ≤ j) (hji : j ≤ i) :
    {n : ℕ | (∃ b : ℕ, Odd b ∧ n = 2^j*b) ∧ (2 : ℤ)^n ≡ -(2^i) [ZMOD (n : ℤ)]}.Infinite ↔
    2^j ≠ i := by
  constructor
  · intro hin he
    apply hin
    apply (Set.finite_singleton i).subset
    rintro n ⟨⟨b,hb,rfl⟩, h⟩
    rw [he] at h ⊢
    rw [diagonal hb h, mul_one]
    exact Set.mem_singleton i
  intro hne
  have hd : 2^j ∣ 2^i := pow_dvd_pow 2 hji
  have hs : 2 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  by_cases ha : 2^j+4 ≤ i
  · exact smallPart i _ hs ha hd
  by_cases hb : i+4 ≤ 2^j
  · exact largePart i _ hs hb hd
  apply nearby i _ (by omega) _ (by omega) (by omega) hne hd
  by_cases h : 3 ≤ j
  · exact Or.inr (Or.inr (Nat.pow_le_pow_right (by decide : 0 < 2) h))
  interval_cases j <;> decide

/-- For j > i there is no solution of this form at all, as n is then
    already larger than j. Together with the diagonal obstruction this
    covers every positive two-adic valuation. -/
theorem evenClassification (i j : ℕ) (hj : 1 ≤ j) :
    {n : ℕ | (∃ b : ℕ, Odd b ∧ n = 2^j*b) ∧ (2 : ℤ)^n ≡ -(2^i) [ZMOD (n : ℤ)]}.Infinite ↔
    j ≤ i ∧ 2^j ≠ i := by
  by_cases h : j ≤ i
  · rw [prescribedPart i j hj h, and_iff_right h]
  simp only [h, false_and, iff_false]
  intro hin
  obtain ⟨_, ⟨b,hb,rfl⟩, hm⟩ := hin.nonempty
  rw [Int.modEq_iff_dvd, dvd_sub_comm, sub_neg_eq_add] at hm
  have hd : 2^j*b ∣ 2^(2^j*b)+2^i := by exact_mod_cast hm
  have hw : j ≤ 2^j*b := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hb.pos)
  have hc := Nat.dvd_sub ((dvd_mul_right _ _).trans hd) (pow_dvd_pow 2 hw)
  rw [Nat.add_sub_cancel_left] at hc
  exact h ((Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2:ℕ))).mp hc)

lemma negative (i : ℕ) (hi : 2 ≤ i) :
    {n : ℕ | (2 : ℤ)^n ≡ -(2^i) [ZMOD (n : ℤ)]}.Infinite :=
  ((prescribedPart i i (by omega) le_rfl).mpr (Nat.lt_two_pow_self.ne')).mono fun _ hn => hn.2

def H1 : Prop := ∀ k : ℤ, 2 ≤ k → (¬ ∃ i : ℕ, 1 ≤ i ∧ k = 2^i) →
    {n : ℕ | (2 : ℤ)^n ≡ k [ZMOD (n : ℤ)]}.Infinite

def H2 : Prop := ∀ k : ℤ, k ≤ -3 → (¬ ∃ i : ℕ, 2 ≤ i ∧ k = -(2^i)) →
    {n : ℕ | (2 : ℤ)^n ≡ k [ZMOD (n : ℤ)]}.Infinite

theorem main : H1 → H2 → OMA.R_Erdos479_erdos_479_R1_H2_R2.H2 := by
  intro pos neg k hk h
  have h0 : k ≠ 0 := fun e => h (.inl e)
  have h1 : k ≠ -1 := fun e => h (.inr (.inl e))
  have h2 : k ≠ -2 := fun e => h (.inr (.inr (.inl e)))
  by_cases hp : 2 ≤ k
  · exact pos k hp fun e => h (.inr (.inr (.inr (.inl e))))
  by_cases hn : ∃ i : ℕ, 2 ≤ i ∧ k = -(2^i)
  · obtain ⟨i, hi, rfl⟩ := hn
    exact negative i hi
  exact neg k (by omega) hn

end OMA.R_Erdos479_erdos_479_R1_H2_R2_H2_R1
