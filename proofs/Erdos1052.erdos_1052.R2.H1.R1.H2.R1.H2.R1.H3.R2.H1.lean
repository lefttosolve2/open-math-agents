import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R2
-- Unitary divisor product formula copied from the merged reduction Erdos1052.erdos_1052.R1.H2.R1 (by @adammcarter).

namespace OMA.FastOneUPN

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

-- Balance equation: for a unitary perfect n the product of (1 + p^a) over p^a || n is 2 * n.
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

end OMA.FastOneUPN


namespace OMA.WallLe11

private def stripP (p : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % p == 0 then stripP p fuel (n / p) else n

private theorem stripP_pow (p : ℕ) (hp : 1 < p) :
    ∀ fuel e, ∃ k, k ≤ e ∧ stripP p fuel (p ^ e) = p ^ (e - k) := by
  intro fuel
  induction fuel with
  | zero => intro e; exact ⟨0, Nat.zero_le _, by simp [stripP]⟩
  | succ fuel ih =>
    intro e
    cases e with
    | zero =>
      refine ⟨0, le_rfl, ?_⟩
      simp only [pow_zero, stripP]
      have h1 : (1 % p == 0) = false := by
        rw [Nat.mod_eq_of_lt hp]
        decide
      rw [h1]
      rfl
    | succ e =>
      simp only [stripP]
      have hdvd : p ^ (e + 1) % p = 0 := by
        rw [pow_succ]
        exact Nat.mul_mod_left _ _
      have hcond : (p ^ (e + 1) % p == 0) = true := beq_iff_eq.mpr hdvd
      rw [hcond]
      simp only [↓reduceIte]
      have hdiv : p ^ (e + 1) / p = p ^ e := by
        rw [pow_succ]
        exact Nat.mul_div_cancel _ (by omega)
      rw [hdiv]
      obtain ⟨k, hke, hk⟩ := ih e
      refine ⟨k + 1, by omega, ?_⟩
      rw [hk]
      congr 1
      omega

private def hasOtherFactor (p n : ℕ) : Bool :=
  if n % p == 0 then
    let r := stripP p 20 n
    decide (1 < r ∧ r % p ≠ 0)
  else false

private theorem hasOtherFactor_false_of_primePow {p n : ℕ} (hp : p.Prime) (hpp : IsPrimePow n) :
    hasOtherFactor p n = false := by
  unfold hasOtherFactor
  split
  · rename_i hmod
    have hpdvd : p ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨q, e, hq, _, rfl⟩ := hpp
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpdvd)
    subst hpq
    obtain ⟨k, hke, hk⟩ := stripP_pow p hp.one_lt 20 e
    simp only [hk, decide_eq_false_iff_not, not_and, not_not]
    intro hgt
    have hpos : 0 < e - k := by
      by_contra h0
      have hze : e - k = 0 := by omega
      rw [hze, pow_zero] at hgt
      omega
    exact Nat.mod_eq_zero_of_dvd (dvd_pow_self p (by omega))
  · rfl

private def smallPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  intro p hp
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def okPP (n : ℕ) : Bool :=
  smallPrimes.all (fun p => !(hasOtherFactor p n))

private theorem okPP_of_isPrimePow {n : ℕ} (hpp : IsPrimePow n) : okPP n = true := by
  unfold okPP
  rw [List.all_eq_true]
  intro p hp
  rw [hasOtherFactor_false_of_primePow (smallPrimes_prime p hp) hpp]
  rfl

private def isAllowed (n : ℕ) : Bool :=
  n == 6 || n == 60 || n == 90 || n == 87360

private theorem eq_allowed_of_isAllowed {n : ℕ} (h : isAllowed n = true) :
    n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 := by
  unfold isAllowed at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private def wallLoop (k D N P : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x =>
    if (x + 1) ^ k * D < N * x ^ k then true
    else
      (if Nat.gcd x P == 1 && okPP x then f x else true) &&
      wallLoop k D N P f fuel (x + 2)

private theorem ratio_mono {k D N m x : ℕ} (hm : 1 ≤ m) (hmx : m ≤ x)
    (hx : N * x ^ k ≤ (x + 1) ^ k * D) : N * m ^ k ≤ (m + 1) ^ k * D := by
  have hxpos : 0 < x ^ k := pow_pos (by omega) k
  have h1 : (x + 1) * m ≤ (m + 1) * x := by nlinarith
  have h2 : ((x + 1) * m) ^ k ≤ ((m + 1) * x) ^ k := Nat.pow_le_pow_left h1 k
  rw [mul_pow, mul_pow] at h2
  apply Nat.le_of_mul_le_mul_right _ hxpos
  calc N * m ^ k * x ^ k = (N * x ^ k) * m ^ k := by ring
    _ ≤ ((x + 1) ^ k * D) * m ^ k := Nat.mul_le_mul_right _ hx
    _ = ((x + 1) ^ k * m ^ k) * D := by ring
    _ ≤ ((m + 1) ^ k * x ^ k) * D := Nat.mul_le_mul_right _ h2
    _ = (m + 1) ^ k * D * x ^ k := by ring

private theorem wallLoop_sound {k D N P : ℕ} {f : ℕ → Bool} :
    ∀ fuel m x, wallLoop k D N P f fuel m = true →
      1 ≤ m → m % 2 = 1 → m ≤ x → x % 2 = 1 →
      N * x ^ k ≤ (x + 1) ^ k * D → Nat.Coprime x P → IsPrimePow x → f x = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro m x h
    simp [wallLoop] at h
  | succ fuel ih =>
    intro m x h hm hm_odd hmx hx_odd hbound hcop hpp
    unfold wallLoop at h
    have hnotlt : ¬ ((m + 1) ^ k * D < N * m ^ k) :=
      not_lt.mpr (ratio_mono hm hmx hbound)
    rw [if_neg hnotlt, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hmx with rfl | hlt
    · have h1 := h.1
      have hgcd : (Nat.gcd m P == 1) = true := beq_iff_eq.mpr hcop
      have hok : okPP m = true := okPP_of_isPrimePow hpp
      rw [hgcd, hok, Bool.and_self] at h1
      simp only [↓reduceIte] at h1
      exact h1
    · exact ih (m + 2) x h.2 (by omega) (by omega) (by omega) hx_odd hbound hcop hpp

private def wallChk : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, D0, N0, P, _ =>
    let g := Nat.gcd D0 N0
    let D := D0 / g
    let N := N0 / g
    if D == N then isAllowed P else true
  | 1, D0, N0, P, m =>
    let g := Nat.gcd D0 N0
    let D := D0 / g
    let N := N0 / g
    if N ≤ D || D % 2 == 0 || N % 2 != 0 || Nat.gcd D P != 1 then true
    else
      let diff := N - D
      if D % diff == 0 then
        let y := D / diff
        if m ≤ y && y % 2 == 1 && Nat.gcd y P == 1 && okPP y then
          isAllowed (P * y)
        else true
      else true
  | k + 2, D0, N0, P, m =>
    let g := Nat.gcd D0 N0
    let D := D0 / g
    let N := N0 / g
    if N ≤ D || D % 2 == 0 || N % (2 ^ (k + 2)) != 0 || Nat.gcd D P != 1 then true
    else
      wallLoop (k + 2) D N P (fun x => wallChk (k + 1) (D * (1 + x)) (N * x) (P * x) (x + 2)) 200 m

private structure WInv (S : Finset ℕ) (D N P m : ℕ) : Prop where
  hD : 0 < D
  hN : 0 < N
  hP : 0 < P
  hm : 3 ≤ m
  hm_odd : m % 2 = 1
  hodd : ∀ y ∈ S, y % 2 = 1
  hge : ∀ y ∈ S, m ≤ y
  hcopP : ∀ y ∈ S, Nat.Coprime y P
  hpair : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → Nat.Coprime y z
  hpp : ∀ y ∈ S, IsPrimePow y
  heq : (∏ y ∈ S, (1 + y)) * D = N * ∏ y ∈ S, y

private theorem prod_pos_of_winv {S : Finset ℕ} {D N P m : ℕ} (h : WInv S D N P m) :
    0 < ∏ y ∈ S, y :=
  Finset.prod_pos (fun y hy => by have := h.hge y hy; have := h.hm; omega)

private theorem prod_odd_of_hodd {S : Finset ℕ} (hodd : ∀ y ∈ S, y % 2 = 1) :
    (∏ y ∈ S, y) % 2 = 1 := by
  have : Odd (∏ y ∈ S, y) := by
    induction S using Finset.cons_induction with
    | empty => exact odd_one
    | cons a s has ih =>
      rw [Finset.prod_cons]
      have ha : Odd a := Nat.odd_iff.mpr (hodd a (Finset.mem_cons_self a s))
      have hs : Odd (∏ y ∈ s, y) := ih (fun y hy => hodd y (Finset.mem_cons_of_mem hy))
      exact ha.mul hs
  exact Nat.odd_iff.mp this

private theorem prod_odd_of_winv {S : Finset ℕ} {D N P m : ℕ} (h : WInv S D N P m) :
    (∏ y ∈ S, y) % 2 = 1 := prod_odd_of_hodd h.hodd

private theorem two_pow_dvd_prod_succ {S : Finset ℕ} (hodd : ∀ y ∈ S, y % 2 = 1) :
    2 ^ S.card ∣ ∏ y ∈ S, (1 + y) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.card_cons, pow_succ, Finset.prod_cons]
    have ha : 2 ∣ 1 + a := by
      have := hodd a (Finset.mem_cons_self a s)
      omega
    have hs := ih (fun y hy => hodd y (Finset.mem_cons_of_mem hy))
    rw [mul_comm]
    exact mul_dvd_mul ha hs

private theorem prod_lt_prod_succ {S : Finset ℕ} (hne : S.Nonempty) (hpos : ∀ y ∈ S, 0 < y) :
    ∏ y ∈ S, y < ∏ y ∈ S, (1 + y) :=
  Finset.prod_lt_prod_of_nonempty (fun y hy => hpos y hy) (fun y _ => by omega) hne

private theorem min_bound {S : Finset ℕ} {D N x : ℕ}
    (heq : (∏ y ∈ S, (1 + y)) * D = N * ∏ y ∈ S, y)
    (hpos : ∀ y ∈ S, 0 < y) (hmin : ∀ y ∈ S, x ≤ y) :
    N * x ^ S.card ≤ (x + 1) ^ S.card * D := by
  have h1 : ∏ y ∈ S, ((1 + y) * x) ≤ ∏ y ∈ S, ((x + 1) * y) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun y hy => by have := hmin y hy; nlinarith)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const] at h1
  have hPpos : 0 < ∏ y ∈ S, y := Finset.prod_pos hpos
  apply Nat.le_of_mul_le_mul_right _ hPpos
  calc N * x ^ S.card * ∏ y ∈ S, y = (N * ∏ y ∈ S, y) * x ^ S.card := by ring
    _ = ((∏ y ∈ S, (1 + y)) * D) * x ^ S.card := by rw [heq]
    _ = ((∏ y ∈ S, (1 + y)) * x ^ S.card) * D := by ring
    _ ≤ ((x + 1) ^ S.card * ∏ y ∈ S, y) * D := Nat.mul_le_mul_right _ h1
    _ = (x + 1) ^ S.card * D * ∏ y ∈ S, y := by ring

private theorem reduced_facts {S : Finset ℕ} {D0 N0 P m k : ℕ}
    (h : WInv S D0 N0 P m) (hk : 1 ≤ k) (hcard : S.card = k) :
    let g := Nat.gcd D0 N0
    let D := D0 / g
    let N := N0 / g
    0 < D ∧ 0 < N ∧ D < N ∧ D % 2 = 1 ∧ 2 ^ k ∣ N ∧ Nat.Coprime D P ∧
    (∏ y ∈ S, (1 + y)) * D = N * ∏ y ∈ S, y := by
  intro g D N
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left N0 h.hD
  have hgD : g ∣ D0 := Nat.gcd_dvd_left D0 N0
  have hgN : g ∣ N0 := Nat.gcd_dvd_right D0 N0
  have hDg : D * g = D0 := Nat.div_mul_cancel hgD
  have hNg : N * g = N0 := Nat.div_mul_cancel hgN
  have hDpos : 0 < D := Nat.div_pos (Nat.le_of_dvd h.hD hgD) hgpos
  have hNpos : 0 < N := Nat.div_pos (Nat.le_of_dvd h.hN hgN) hgpos
  have hcopDN : Nat.Coprime D N := Nat.coprime_div_gcd_div_gcd hgpos
  have heq : (∏ y ∈ S, (1 + y)) * D = N * ∏ y ∈ S, y := by
    apply Nat.eq_of_mul_eq_mul_right hgpos
    calc (∏ y ∈ S, (1 + y)) * D * g = (∏ y ∈ S, (1 + y)) * (D * g) := by ring
      _ = (∏ y ∈ S, (1 + y)) * D0 := by rw [hDg]
      _ = N0 * ∏ y ∈ S, y := h.heq
      _ = (N * g) * ∏ y ∈ S, y := by rw [hNg]
      _ = N * (∏ y ∈ S, y) * g := by ring
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hpos : ∀ y ∈ S, 0 < y := fun y hy => by have := h.hge y hy; have := h.hm; omega
  have hPpos : 0 < ∏ y ∈ S, y := Finset.prod_pos hpos
  have hDltN : D < N := by
    have hlt := prod_lt_prod_succ hne hpos
    have hmul : (∏ y ∈ S, y) * D < (∏ y ∈ S, (1 + y)) * D := Nat.mul_lt_mul_of_pos_right hlt hDpos
    rw [heq, mul_comm N] at hmul
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h2k_dvd : 2 ^ k ∣ N := by
    have h1 : 2 ^ k ∣ ∏ y ∈ S, (1 + y) := by rw [← hcard]; exact two_pow_dvd_prod_succ h.hodd
    have h2 : 2 ^ k ∣ N * ∏ y ∈ S, y := by rw [← heq]; exact dvd_mul_of_dvd_left h1 D
    have hoddP : (∏ y ∈ S, y) % 2 = 1 := prod_odd_of_winv h
    have hcop2 : Nat.Coprime (2 ^ k) (∏ y ∈ S, y) := by
      refine Nat.Coprime.pow_left k ?_
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.mod_eq_zero_of_dvd hd; omega)
    exact hcop2.dvd_of_dvd_mul_right h2
  have hDodd : D % 2 = 1 := by
    have h2N : 2 ∣ N := dvd_trans (dvd_pow_self 2 (by omega)) h2k_dvd
    by_contra hnot
    have h2D : 2 ∣ D := Nat.dvd_of_mod_eq_zero (by omega)
    have h2g := Nat.dvd_gcd h2D h2N
    rw [hcopDN.gcd_eq_one] at h2g
    omega
  have hDcopP : Nat.Coprime D P := by
    have hDdvd : D ∣ ∏ y ∈ S, y := hcopDN.dvd_of_dvd_mul_left ⟨∏ y ∈ S, (1 + y), by linarith⟩
    have hPcop : Nat.Coprime (∏ y ∈ S, y) P :=
      Nat.Coprime.prod_left (fun y hy => h.hcopP y hy)
    exact hPcop.coprime_dvd_left hDdvd
  exact ⟨hDpos, hNpos, hDltN, hDodd, h2k_dvd, hDcopP, heq⟩

private theorem wallChk_sound : ∀ k D0 N0 P m (S : Finset ℕ),
    wallChk k D0 N0 P m = true → WInv S D0 N0 P m → S.card = k →
    isAllowed (P * ∏ y ∈ S, y) = true := by
  intro k
  induction k with
  | zero =>
    intro D0 N0 P m S hchk hinv hcard
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    simp only [Finset.prod_empty, mul_one] at hinv ⊢
    unfold wallChk at hchk
    dsimp only at hchk
    have heq : D0 / Nat.gcd D0 N0 = N0 / Nat.gcd D0 N0 := by
      have h1 : D0 = N0 := by simpa using hinv.heq
      rw [h1]
    have hbeq : (D0 / Nat.gcd D0 N0 == N0 / Nat.gcd D0 N0) = true := beq_iff_eq.mpr heq
    rw [hbeq] at hchk
    simp only [↓reduceIte] at hchk
    exact hchk
  | succ k ih =>
    cases k with
    | zero =>
      intro D0 N0 P m S hchk hinv hcard
      obtain ⟨hDpos, hNpos, hDltN, hDodd, h2dvd, hDcopP, heq⟩ :=
        reduced_facts hinv (by omega) hcard
      set g := Nat.gcd D0 N0
      set D := D0 / g
      set N := N0 / g
      unfold wallChk at hchk
      dsimp only at hchk
      have hg1 : decide (N ≤ D) = false := decide_eq_false (not_le.mpr hDltN)
      have hg2 : (D % 2 == 0) = false := beq_false_of_ne (by omega)
      have hg3 : (N % 2 != 0) = false := by
        have hmod : N % 2 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using h2dvd)
        simp [hmod]
      have hg4 : (Nat.gcd D P != 1) = false := by
        have : Nat.gcd D P = 1 := hDcopP
        simp [this]
      have hguard : (decide (N ≤ D) || (D % 2 == 0) || (N % 2 != 0) || (Nat.gcd D P != 1)) = false := by
        simp [hg1, hg2, hg3, hg4]
      change (if (decide (N ≤ D) || (D % 2 == 0) || (N % 2 != 0) || (Nat.gcd D P != 1)) then true
        else if D % (N - D) == 0 then
          if decide (m ≤ D / (N - D)) && (D / (N - D) % 2 == 1) && (Nat.gcd (D / (N - D)) P == 1) && okPP (D / (N - D))
          then isAllowed (P * (D / (N - D))) else true
        else true) = true at hchk
      rw [hguard] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hcard
      simp only [Finset.prod_singleton] at heq ⊢
      have hdiff_pos : 0 < N - D := by omega
      have hmul : (N - D) * y = D := by
        have h1 : N * y = D + D * y := by linarith
        zify [le_of_lt hDltN]
        linarith
      have hdvd : D % (N - D) = 0 := Nat.mod_eq_zero_of_dvd ⟨y, hmul.symm⟩
      have hdiv : D / (N - D) = y :=
        Nat.div_eq_of_eq_mul_right hdiff_pos hmul.symm
      have hy_mem : y ∈ ({y} : Finset ℕ) := Finset.mem_singleton_self y
      have hcond1 : (D % (N - D) == 0) = true := beq_iff_eq.mpr hdvd
      rw [hcond1] at hchk
      simp only [↓reduceIte, hdiv] at hchk
      have hc1 : decide (m ≤ y) = true := decide_eq_true (hinv.hge y hy_mem)
      have hc2 : (y % 2 == 1) = true := beq_iff_eq.mpr (hinv.hodd y hy_mem)
      have hc3 : (Nat.gcd y P == 1) = true := beq_iff_eq.mpr (hinv.hcopP y hy_mem)
      have hc4 : okPP y = true := okPP_of_isPrimePow (hinv.hpp y hy_mem)
      rw [hc1, hc2, hc3, hc4] at hchk
      simp only [Bool.and_self, ↓reduceIte] at hchk
      exact hchk
    | succ j =>
      intro D0 N0 P m S hchk hinv hcard
      obtain ⟨hDpos, hNpos, hDltN, hDodd, h2dvd, hDcopP, heq⟩ :=
        reduced_facts hinv (by omega) hcard
      set g := Nat.gcd D0 N0
      set D := D0 / g
      set N := N0 / g
      unfold wallChk at hchk
      dsimp only at hchk
      have hg1 : decide (N ≤ D) = false := decide_eq_false (not_le.mpr hDltN)
      have hg2 : (D % 2 == 0) = false := beq_false_of_ne (by omega)
      have hg3 : (N % (2 ^ (j + 2)) != 0) = false := by
        have hmod : N % (2 ^ (j + 2)) = 0 := Nat.mod_eq_zero_of_dvd h2dvd
        simp [hmod]
      have hg4 : (Nat.gcd D P != 1) = false := by
        have : Nat.gcd D P = 1 := hDcopP
        simp [this]
      have hguard : (decide (N ≤ D) || (D % 2 == 0) || (N % (2 ^ (j + 2)) != 0) || (Nat.gcd D P != 1)) = false := by
        simp [hg1, hg2, hg3, hg4]
      change (if (decide (N ≤ D) || (D % 2 == 0) || (N % (2 ^ (j + 2)) != 0) || (Nat.gcd D P != 1)) then true
        else wallLoop (j + 2) D N P (fun x => wallChk (j + 1) (D * (1 + x)) (N * x) (P * x) (x + 2)) 200 m) = true at hchk
      rw [hguard] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      let x := S.min' hne
      have hx : x ∈ S := Finset.min'_mem S hne
      have hmin : ∀ z ∈ S, x ≤ z := fun z hz => Finset.min'_le S z hz
      have hpos : ∀ z ∈ S, 0 < z := fun z hz => by have := hinv.hge z hz; have := hinv.hm; omega
      have hbound : N * x ^ (j + 2) ≤ (x + 1) ^ (j + 2) * D := by
        rw [← hcard]; exact min_bound heq hpos hmin
      have hchild : wallChk (j + 1) (D * (1 + x)) (N * x) (P * x) (x + 2) = true :=
        wallLoop_sound 200 m x hchk (by have := hinv.hm; omega) hinv.hm_odd
          (hinv.hge x hx) (hinv.hodd x hx) hbound (hinv.hcopP x hx) (hinv.hpp x hx)
      let S' := S.erase x
      have hcard' : S'.card = j + 1 := by
        rw [Finset.card_erase_of_mem hx, hcard]; omega
      have hinv' : WInv S' (D * (1 + x)) (N * x) (P * x) (x + 2) := {
        hD := Nat.mul_pos hDpos (by omega)
        hN := Nat.mul_pos hNpos (hpos x hx)
        hP := Nat.mul_pos hinv.hP (hpos x hx)
        hm := by have := hinv.hge x hx; have := hinv.hm; omega
        hm_odd := by have := hinv.hodd x hx; omega
        hodd := fun z hz => hinv.hodd z (Finset.mem_of_mem_erase hz)
        hge := fun z hz => by
          have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
          have hle := hmin z (Finset.mem_of_mem_erase hz)
          have hox := hinv.hodd x hx
          have hoz := hinv.hodd z (Finset.mem_of_mem_erase hz)
          omega
        hcopP := fun z hz =>
          Nat.Coprime.mul_right (hinv.hcopP z (Finset.mem_of_mem_erase hz))
            (hinv.hpair z (Finset.mem_of_mem_erase hz) x hx (Finset.mem_erase.mp hz).1)
        hpair := fun z hz w hw hzw =>
          hinv.hpair z (Finset.mem_of_mem_erase hz) w (Finset.mem_of_mem_erase hw) hzw
        hpp := fun z hz => hinv.hpp z (Finset.mem_of_mem_erase hz)
        heq := by
          have h1 := Finset.mul_prod_erase S (fun y => 1 + y) hx
          have h2 := Finset.mul_prod_erase S (fun y => y) hx
          calc (∏ y ∈ S', (1 + y)) * (D * (1 + x))
              = ((1 + x) * ∏ y ∈ S', (1 + y)) * D := by ring
            _ = (∏ y ∈ S, (1 + y)) * D := by rw [h1]
            _ = N * ∏ y ∈ S, y := heq
            _ = N * (x * ∏ y ∈ S', y) := by rw [← h2]
            _ = N * x * ∏ y ∈ S', y := by ring
      }
      have hres := ih (D * (1 + x)) (N * x) (P * x) (x + 2) S' hchild hinv' hcard'
      have hprod_eq : P * x * ∏ y ∈ S', y = P * ∏ y ∈ S, y := by
        rw [mul_assoc, Finset.mul_prod_erase S (fun y => y) hx]
      rwa [hprod_eq] at hres

private def wallAll : Bool :=
  (List.range 11).all fun i =>
    let a := i + 1
    (List.range (a + 1)).all fun j =>
      let k := j + 1
      wallChk k (1 + 2 ^ a) (2 ^ (a + 1)) (2 ^ a) 3

private theorem wallAll_ok : wallAll = true := by decide +kernel

private theorem wallAll_get {a k : ℕ} (ha1 : 1 ≤ a) (ha11 : a ≤ 11) (hk1 : 1 ≤ k) (hka : k ≤ a + 1) :
    wallChk k (1 + 2 ^ a) (2 ^ (a + 1)) (2 ^ a) 3 = true := by
  have h1 := List.all_eq_true.mp wallAll_ok (a - 1) (List.mem_range.mpr (by omega))
  have hae : a - 1 + 1 = a := by omega
  rw [hae] at h1
  have h2 := List.all_eq_true.mp h1 (k - 1) (List.mem_range.mpr (by omega))
  have hke : k - 1 + 1 = k := by omega
  rwa [hke] at h2

theorem wall_le_11 (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (hv2 : n.factorization 2 ≤ 11) :
    n = 6 ∨ n = 60 ∨ n = 90 ∨ n = 87360 := by
  have hprod := OMA.FastOneUPN.prod_eq_two_mul hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha1 : 1 ≤ n.factorization 2 := by
    by_contra h0
    have ha0 : n.factorization 2 = 0 := by omega
    have h2not : 2 ∉ n.primeFactors := by
      intro hm
      have := Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 (Nat.dvd_of_mem_primeFactors hm)
      omega
    have hodd_all : ∀ p ∈ n.primeFactors, (p ^ n.factorization p) % 2 = 1 := by
      intro p hp
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := fun h => h2not (h ▸ hp)
      exact Nat.odd_iff.mp ((hpP.odd_of_ne_two hp2).pow)
    by_cases hcard0 : n.primeFactors.card = 0
    · have hempty := Finset.card_eq_zero.mp hcard0
      have hn1 : n = 1 := by
        have hpf := (Nat.prod_primeFactors_pow_factorization hn0).symm
        rw [hempty, Finset.prod_empty] at hpf
        exact hpf.symm
      rw [hempty, Finset.prod_empty, hn1] at hprod
      omega
    · by_cases hcard1 : n.primeFactors.card = 1
      · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
        have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
        have hn_eq : n = p ^ n.factorization p := by
          have hpf := (Nat.prod_primeFactors_pow_factorization hn0).symm
          rw [hp_eq, Finset.prod_singleton] at hpf
          exact hpf.symm
        rw [hp_eq, Finset.prod_singleton] at hprod
        have hpP := Nat.prime_of_mem_primeFactors hp_mem
        have hpos := hpP.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp_mem)
        have hgt : 1 < p ^ n.factorization p := Nat.one_lt_pow hpos.ne' hpP.one_lt
        omega
      · have hge2 : 2 ≤ n.primeFactors.card := by omega
        have h2c : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
          have : ∀ s : Finset ℕ, (∀ p ∈ s, (p ^ n.factorization p) % 2 = 1) →
              2 ^ s.card ∣ ∏ p ∈ s, (1 + p ^ n.factorization p) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => intro _; simp
            | cons q t hqt ih =>
              intro ho
              rw [Finset.card_cons, pow_succ, Finset.prod_cons, mul_comm]
              have hq : 2 ∣ 1 + q ^ n.factorization q := by
                have := ho q (Finset.mem_cons_self q t); omega
              exact mul_dvd_mul hq (ih (fun r hr => ho r (Finset.mem_cons_of_mem hr)))
          exact this n.primeFactors hodd_all
        rw [hprod] at h2c
        have h4 : 4 ∣ 2 * n := dvd_trans (Nat.pow_dvd_pow 2 hge2) h2c
        have h2n : 2 ∣ n := by obtain ⟨t, ht⟩ := h4; exact ⟨t, by omega⟩
        exact h2not (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩)
  set a := n.factorization 2
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr ha1, hn0⟩
  let T := n.primeFactors.erase 2
  let f : ℕ → ℕ := fun p => p ^ n.factorization p
  have hT_prime : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ 0 < n.factorization p := by
    intro p hp
    have h1 := Finset.mem_erase.mp hp
    have hpP := Nat.prime_of_mem_primeFactors h1.2
    exact ⟨hpP, h1.1, hpP.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h1.2)⟩
  have hf_inj : Set.InjOn f (T : Set ℕ) := by
    intro p hp q hq hpq
    by_contra hne
    obtain ⟨hpP, _, hpe⟩ := hT_prime p hp
    obtain ⟨hqP, _, hqe⟩ := hT_prime q hq
    have hcop := Nat.coprime_pow_primes (n.factorization p) (n.factorization q) hpP hqP hne
    dsimp only [f] at hpq
    rw [hpq, Nat.coprime_self] at hcop
    have hgt := Nat.one_lt_pow hqe.ne' hqP.one_lt
    omega
  let S := T.image f
  have hS_prod : ∏ y ∈ S, y = ∏ p ∈ T, f p := Finset.prod_image hf_inj
  have hS_prod1 : ∏ y ∈ S, (1 + y) = ∏ p ∈ T, (1 + f p) := Finset.prod_image hf_inj
  have hn_split : n = 2 ^ a * ∏ y ∈ S, y := by
    rw [hS_prod]
    have h1 := Finset.mul_prod_erase n.primeFactors f h2mem
    have h2 : ∏ p ∈ n.primeFactors, f p = n := (Nat.prod_primeFactors_pow_factorization hn0).symm
    rw [← h1] at h2
    exact h2.symm
  have heq : (∏ y ∈ S, (1 + y)) * (1 + 2 ^ a) = 2 ^ (a + 1) * ∏ y ∈ S, y := by
    rw [hS_prod1]
    have h1 := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
    have h3 : (1 + 2 ^ a) * ∏ p ∈ T, (1 + f p) = 2 * n := by
      dsimp only [T, f, a]; rw [h1]; exact hprod
    calc (∏ p ∈ T, (1 + f p)) * (1 + 2 ^ a) = (1 + 2 ^ a) * ∏ p ∈ T, (1 + f p) := by ring
      _ = 2 * n := h3
      _ = 2 * (2 ^ a * ∏ y ∈ S, y) := by rw [hn_split]
      _ = 2 ^ (a + 1) * ∏ y ∈ S, y := by rw [pow_succ]; ring
  have hinv : WInv S (1 + 2 ^ a) (2 ^ (a + 1)) (2 ^ a) 3 := {
    hD := by positivity
    hN := by positivity
    hP := by positivity
    hm := le_rfl
    hm_odd := by decide
    hodd := fun y hy => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hpP, hp2, _⟩ := hT_prime p hp
      exact Nat.odd_iff.mp ((hpP.odd_of_ne_two hp2).pow)
    hge := fun y hy => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hpP, hp2, hpe⟩ := hT_prime p hp
      have hp3 : 3 ≤ p := by have := hpP.two_le; omega
      exact le_trans hp3 (Nat.le_self_pow hpe.ne' p)
    hcopP := fun y hy => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hpP, hp2, _⟩ := hT_prime p hp
      exact Nat.coprime_pow_primes (n.factorization p) a hpP Nat.prime_two hp2
    hpair := fun y hy z hz hyz => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hpP, _, _⟩ := hT_prime p hp
      obtain ⟨hqP, _, _⟩ := hT_prime q hq
      have hpq : p ≠ q := fun h => hyz (by rw [h])
      exact Nat.coprime_pow_primes (n.factorization p) (n.factorization q) hpP hqP hpq
    hpp := fun y hy => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hpP, _, hpe⟩ := hT_prime p hp
      exact (isPrimePow_nat_iff _).mpr ⟨p, n.factorization p, hpP, hpe, rfl⟩
    heq := heq
  }
  have hk1 : 1 ≤ S.card := by
    by_contra h0
    have hempty := Finset.card_eq_zero.mp (by omega : S.card = 0)
    simp only [hempty, Finset.prod_empty, one_mul, mul_one] at heq
    have h2a : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
    have hge2 : 2 ≤ 2 ^ a := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) ha1)
    omega
  have hka : S.card ≤ a + 1 := by
    have h2k := two_pow_dvd_prod_succ hinv.hodd
    have h2k' : 2 ^ S.card ∣ 2 ^ (a + 1) * ∏ y ∈ S, y := by
      rw [← heq]; exact dvd_mul_of_dvd_left h2k _
    have hoddP := prod_odd_of_winv hinv
    have hcop2 : Nat.Coprime (2 ^ S.card) (∏ y ∈ S, y) :=
      Nat.Coprime.pow_left S.card (Nat.prime_two.coprime_iff_not_dvd.mpr
        (fun hd => by have := Nat.mod_eq_zero_of_dvd hd; omega))
    have hpow := hcop2.dvd_of_dvd_mul_right h2k'
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp hpow
  have hchk := wallAll_get ha1 hv2 hk1 hka
  have hall := wallChk_sound S.card (1 + 2 ^ a) (2 ^ (a + 1)) (2 ^ a) 3 S hchk hinv rfl
  rw [← hn_split] at hall
  exact eq_allowed_of_isAllowed hall

end OMA.WallLe11


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1_H3_R2.H1 := OMA.WallLe11.wall_le_11
