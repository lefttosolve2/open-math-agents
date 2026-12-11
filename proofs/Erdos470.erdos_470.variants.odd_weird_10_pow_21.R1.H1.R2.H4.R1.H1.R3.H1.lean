import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3
import Mathlib

/-!
# Odd primitive abundant numbers below 10^21 with 10 prime factors and 3^14 | n

Write `n = 3^e * m` with `e >= 14` and `gcd(6, m) = 1`, where `m` has 9 distinct odd prime factors
and `m <= 209075158128768`. From `n.Abundant` and `(n / 3).Deficient` we obtain the tight window
`4 * m < 3 * sigma 1 m` and `1195742 * sigma 1 m < 1594323 * m`.

An elementary AM-GM product lower bound (`(c + 1)^k * prod q_i <= c^k * prod (q_i + 1)` whenever
`prod q_i <= c^k`) immediately rules out `5 | m` (`c = 51`) and `7 | m` (`c = 49`), and prunes a
complete branch-and-bound search over all 9-prime factorizations `m` with primes `>= 11` down to the
unique candidate `m = 13 * 17 * 23 * 29 * 43 * 53 * 67 * 73 * 101 = 165951609717023`, which forces
`e = 14` and `n = 793741404776619781287`. Finally, an explicit 8-element subset of proper divisors
sums to `sigma 1 n - 2 * n`, proving `n.Pseudoperfect`.
-/

namespace OMA.Erdos470TenPrimesPow14

open Finset ArithmeticFunction

private def M : ℕ := 209075158128768
private def A_HI : ℕ := 1594323
private def B_HI : ℕ := 1195742
private def TARGET_M : ℕ := 165951609717023

/- Section 1: Elementary sigma and AM-GM product bounds -/

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow hp (i := 1)
  simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    pow_zero] at h
  omega

private lemma sigma_three_pow (k : ℕ) :
    2 * sigma 1 (3 ^ k) + 1 = 3 ^ (k + 1) := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  induction k with
  | zero => norm_num
  | succ k ih =>
    change 2 * (∑ i ∈ range (k + 1 + 1), (3 : ℕ) ^ i) + 1 = 3 ^ (k + 1 + 1)
    rw [Finset.sum_range_succ, pow_succ (3 : ℕ) (k + 1)]
    omega

private lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p ^ a) * (p - 1) < p ^ a * p := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_mul_add (p - 1) (a + 1)
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  rw [hp1, pow_succ] at h
  omega

private lemma prime_pow_succ_le_sigma {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    p ^ a + 1 ≤ sigma 1 (p ^ a) := by
  rw [sigma_one_apply_prime_pow hp]
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [pow_zero]
  omega

private lemma prime_pow_abundancy_ge {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    (p + 1) * p ^ a ≤ p * sigma 1 (p ^ a) := by
  rw [sigma_one_apply_prime_pow hp]
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha
  have hsub : {b, b + 1} ⊆ Finset.range (b + 1 + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
    omega
  have hle : ∑ i ∈ ({b, b + 1} : Finset ℕ), p ^ i ≤ ∑ i ∈ Finset.range (b + 1 + 1), p ^ i :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair (by omega : b ≠ b + 1)] at hle
  have hmul := Nat.mul_le_mul_left p hle
  calc (p + 1) * p ^ (b + 1) = p * (p ^ b + p ^ (b + 1)) := by rw [pow_succ]; ring
    _ ≤ p * ∑ i ∈ Finset.range (b + 1 + 1), p ^ i := hmul

private lemma deficient_sigma {d : ℕ} (hd : d ≠ 0) (h : d.Deficient) :
    sigma 1 d < 2 * d := by
  have hn : d ∉ d.properDivisors := fun hm =>
    (lt_irrefl d) (Nat.mem_properDivisors.mp hm).2
  unfold Nat.Deficient at h
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hd, Finset.sum_insert hn]
  omega

private lemma prod_succ_ge_of_prod_le {ι : Type*} (s : Finset ι) (q : ι → ℕ)
    (hq : ∀ i ∈ s, 0 < q i) (c : ℕ) (hc : 0 < c)
    (hprod : ∏ i ∈ s, q i ≤ c ^ s.card) :
    (c + 1) ^ s.card * ∏ i ∈ s, q i ≤ c ^ s.card * ∏ i ∈ s, (q i + 1) := by
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]; simp
  · have hkpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    have hkne : (s.card : ℝ) ≠ 0 := hkpos.ne'
    have hwinv : ∀ i ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hkpos.le
    have hwsum : ∑ _i ∈ s, (s.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hkne]
    have hqi_pos : ∀ i ∈ s, (0 : ℝ) < (q i : ℝ) := fun i hi => Nat.cast_pos.mpr (hq i hi)
    have hqi1_pos : ∀ i ∈ s, (0 : ℝ) < (q i : ℝ) + 1 := fun i hi => by linarith [hqi_pos i hi]
    have hP_pos : (0 : ℝ) < ∏ i ∈ s, (q i : ℝ) := Finset.prod_pos hqi_pos
    have hQ_pos : (0 : ℝ) < ∏ i ∈ s, ((q i : ℝ) + 1) := Finset.prod_pos hqi1_pos
    have ham1 := Real.geom_mean_le_arith_mean_weighted s
      (fun _ => (s.card : ℝ)⁻¹) (fun i => (q i : ℝ) / ((q i : ℝ) + 1))
      hwinv hwsum (fun i hi => div_nonneg (hqi_pos i hi).le (hqi1_pos i hi).le)
    have ham2 := Real.geom_mean_le_arith_mean_weighted s
      (fun _ => (s.card : ℝ)⁻¹) (fun i => 1 / ((q i : ℝ) + 1))
      hwinv hwsum (fun i hi => div_nonneg zero_le_one (hqi1_pos i hi).le)
    have hprod1 : ∏ i ∈ s, ((q i : ℝ) / ((q i : ℝ) + 1)) ^ (s.card : ℝ)⁻¹ =
        (∏ i ∈ s, (q i : ℝ)) ^ (s.card : ℝ)⁻¹ /
        (∏ i ∈ s, ((q i : ℝ) + 1)) ^ (s.card : ℝ)⁻¹ := by
      rw [← Real.finsetProd_rpow s _ (fun i hi => (hqi_pos i hi).le),
          ← Real.finsetProd_rpow s _ (fun i hi => (hqi1_pos i hi).le),
          ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i hi => ?_
      exact Real.div_rpow (hqi_pos i hi).le (hqi1_pos i hi).le _
    have hprod2 : ∏ i ∈ s, (1 / ((q i : ℝ) + 1)) ^ (s.card : ℝ)⁻¹ =
        1 / (∏ i ∈ s, ((q i : ℝ) + 1)) ^ (s.card : ℝ)⁻¹ := by
      rw [← Real.finsetProd_rpow s _ (fun i hi => (hqi1_pos i hi).le)]
      calc ∏ i ∈ s, (1 / ((q i : ℝ) + 1)) ^ (s.card : ℝ)⁻¹
          = ∏ i ∈ s, (1 / ((q i : ℝ) + 1) ^ (s.card : ℝ)⁻¹) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            rw [Real.div_rpow zero_le_one (hqi1_pos i hi).le, Real.one_rpow]
        _ = (∏ _i ∈ s, (1 : ℝ)) / ∏ i ∈ s, ((q i : ℝ) + 1) ^ (s.card : ℝ)⁻¹ :=
            Finset.prod_div_distrib (s := s) (f := fun _ => (1 : ℝ))
              (g := fun i => ((q i : ℝ) + 1) ^ (s.card : ℝ)⁻¹)
        _ = 1 / ∏ i ∈ s, ((q i : ℝ) + 1) ^ (s.card : ℝ)⁻¹ := by simp
    rw [hprod1] at ham1
    rw [hprod2] at ham2
    have hadd : ((∏ i ∈ s, (q i : ℝ)) ^ (s.card : ℝ)⁻¹ + 1) /
        (∏ i ∈ s, ((q i : ℝ) + 1)) ^ (s.card : ℝ)⁻¹ ≤ 1 := by
      calc ((∏ i ∈ s, (q i : ℝ)) ^ (s.card : ℝ)⁻¹ + 1) /
            (∏ i ∈ s, ((q i : ℝ) + 1)) ^ (s.card : ℝ)⁻¹
          = (∏ i ∈ s, (q i : ℝ)) ^ (s.card : ℝ)⁻¹ /
              (∏ i ∈ s, ((q i : ℝ) + 1)) ^ (s.card : ℝ)⁻¹ +
            1 / (∏ i ∈ s, ((q i : ℝ) + 1)) ^ (s.card : ℝ)⁻¹ := by rw [add_div]
        _ ≤ (∑ i ∈ s, (s.card : ℝ)⁻¹ * ((q i : ℝ) / ((q i : ℝ) + 1))) +
            (∑ i ∈ s, (s.card : ℝ)⁻¹ * (1 / ((q i : ℝ) + 1))) := add_le_add ham1 ham2
        _ = ∑ i ∈ s, (s.card : ℝ)⁻¹ * (((q i : ℝ) / ((q i : ℝ) + 1)) + 1 / ((q i : ℝ) + 1)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ _i ∈ s, (s.card : ℝ)⁻¹ := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : (q i : ℝ) + 1 ≠ 0 := (hqi1_pos i hi).ne'
            rw [← add_div, div_self hne, mul_one]
        _ = 1 := hwsum
    have hQpow_pos : (0 : ℝ) < (∏ i ∈ s, ((q i : ℝ) + 1)) ^ (s.card : ℝ)⁻¹ :=
      Real.rpow_pos_of_pos hQ_pos _
    have hmink : (∏ i ∈ s, (q i : ℝ)) ^ (s.card : ℝ)⁻¹ + 1 ≤
        (∏ i ∈ s, ((q i : ℝ) + 1)) ^ (s.card : ℝ)⁻¹ := by
      rwa [div_le_one hQpow_pos] at hadd
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    have hP_le : ∏ i ∈ s, (q i : ℝ) ≤ (c : ℝ) ^ s.card := by exact_mod_cast hprod
    have hProot_le : (∏ i ∈ s, (q i : ℝ)) ^ (s.card : ℝ)⁻¹ ≤ (c : ℝ) := by
      calc (∏ i ∈ s, (q i : ℝ)) ^ (s.card : ℝ)⁻¹
          ≤ ((c : ℝ) ^ s.card) ^ (s.card : ℝ)⁻¹ :=
            Real.rpow_le_rpow hP_pos.le hP_le (inv_nonneg.mpr hkpos.le)
        _ = (c : ℝ) := Real.pow_rpow_inv_natCast hc_pos.le hs
    have hstep : ((c : ℝ) + 1) / (c : ℝ) * (∏ i ∈ s, (q i : ℝ)) ^ (s.card : ℝ)⁻¹ ≤
        (∏ i ∈ s, ((q i : ℝ) + 1)) ^ (s.card : ℝ)⁻¹ := by
      have hdiv : (∏ i ∈ s, (q i : ℝ)) ^ (s.card : ℝ)⁻¹ / (c : ℝ) ≤ 1 :=
        (div_le_one hc_pos).mpr hProot_le
      have heq : ((c : ℝ) + 1) / (c : ℝ) * (∏ i ∈ s, (q i : ℝ)) ^ (s.card : ℝ)⁻¹ =
          (∏ i ∈ s, (q i : ℝ)) ^ (s.card : ℝ)⁻¹ +
          (∏ i ∈ s, (q i : ℝ)) ^ (s.card : ℝ)⁻¹ / (c : ℝ) := by
        field_simp [hc_pos.ne']
      linarith
    have hpow := pow_le_pow_left₀
      (mul_nonneg (div_nonneg (by linarith) hc_pos.le) (Real.rpow_nonneg hP_pos.le _))
      hstep s.card
    rw [mul_pow, Real.rpow_inv_natCast_pow hP_pos.le hs,
        Real.rpow_inv_natCast_pow hQ_pos.le hs, div_pow] at hpow
    have hck_pos : (0 : ℝ) < (c : ℝ) ^ s.card := pow_pos hc_pos _
    have hreal : ((c : ℝ) + 1) ^ s.card * ∏ i ∈ s, (q i : ℝ) ≤
        (c : ℝ) ^ s.card * ∏ i ∈ s, ((q i : ℝ) + 1) := by
      have hm := mul_le_mul_of_nonneg_left hpow hck_pos.le
      have hcancel : (c : ℝ) ^ s.card * (((c : ℝ) + 1) ^ s.card / (c : ℝ) ^ s.card *
          ∏ i ∈ s, (q i : ℝ)) = ((c : ℝ) + 1) ^ s.card * ∏ i ∈ s, (q i : ℝ) := by
        field_simp [hck_pos.ne']
      linarith
    exact_mod_cast hreal

private lemma sigma_lower_finset (S : Finset ℕ) (a : ℕ → ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 1 ≤ a p) (c : ℕ) (hc : 0 < c)
    (hprod : ∏ p ∈ S, p ^ a p ≤ c ^ S.card) :
    (c + 1) ^ S.card * ∏ p ∈ S, p ^ a p ≤ c ^ S.card * ∏ p ∈ S, sigma 1 (p ^ a p) := by
  have h1 := prod_succ_ge_of_prod_le S (fun p => p ^ a p)
    (fun p hp => pow_pos (hS p hp).1.pos _) c hc hprod
  have h2 : ∏ p ∈ S, (p ^ a p + 1) ≤ ∏ p ∈ S, sigma 1 (p ^ a p) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p hp => prime_pow_succ_le_sigma (hS p hp).1 (hS p hp).2)
  exact h1.trans (Nat.mul_le_mul_left _ h2)

/- Section 2: Computable prime table and branch-and-bound verifier -/

private def primeAt : ℕ → ℕ
  | 0 => 11 | 1 => 13 | 2 => 17 | 3 => 19 | 4 => 23 | 5 => 29 | 6 => 31
  | 7 => 37 | 8 => 41 | 9 => 43 | 10 => 47 | 11 => 53 | 12 => 59 | 13 => 61
  | 14 => 67 | 15 => 71 | 16 => 73 | 17 => 79 | 18 => 83 | 19 => 89 | 20 => 97
  | 21 => 101 | 22 => 103 | 23 => 107 | 24 => 109 | 25 => 113 | 26 => 127 | 27 => 131
  | _ => 137

private def windowProd (idx : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => primeAt idx * windowProd (idx + 1) k

private def windowPredProd (idx : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (primeAt idx - 1) * windowPredProd (idx + 1) k

private def ceilRootAux (val k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    if lo ≥ hi then hi
    else
      let mid := (lo + hi) / 2
      if val ≤ mid ^ k then ceilRootAux val k fuel lo mid
      else ceilRootAux val k fuel (mid + 1) hi

private def ceilRoot (val k : ℕ) : ℕ :=
  ceilRootAux val k 10 1 512

private def checkRange (m s : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | p, n + 1 =>
    let ok :=
      if p % 2 != 0 && p % 3 != 0 && 4 * m * p < 3 * s * (p + 1) &&
          B_HI * s * (p + 1) < A_HI * m * p then
        m * p == TARGET_M
      else true
    ok && checkRange m s (p + 1) n

private def checkExps (cont : ℕ → ℕ → Bool) (p mpRem m s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | efuel + 1, pa, sa =>
    if M < m * pa * mpRem then true
    else
      cont (m * pa) (s * sa) &&
      checkExps cont p mpRem m s efuel (pa * p) (sa + pa * p)

private def verify : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, k, idx, m, s =>
    if idx + k > 28 then false
    else
      let mp := windowProd idx k
      let da := windowPredProd idx k
      if M < m * mp then true
      else if 3 * s * mp ≤ 4 * m * da then true
      else if k == 1 then
        let p0 := primeAt idx
        if m * (p0 * p0) ≤ M then false
        else if A_HI * m ≤ B_HI * s then true
        else if 4 * m ≤ 3 * s then false
        else
          let pLo := max p0 (B_HI * s / (A_HI * m - B_HI * s) + 1)
          let pHi := min (M / m) ((3 * s - 1) / (4 * m - 3 * s))
          checkRange m s pLo (pHi + 1 - pLo)
      else
        let c := ceilRoot ((M + m - 1) / m) k
        if 0 < c && M ≤ m * c ^ k && A_HI * m * c ^ k ≤ B_HI * s * (c + 1) ^ k then true
        else
          let p := primeAt idx
          let mpRem := windowProd (idx + 1) (k - 1)
          checkExps (verify fuel (k - 1) (idx + 1)) p mpRem m s 15 p (1 + p) &&
          verify fuel k (idx + 1) m s

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem verify_ok : verify 40 9 0 1 1 = true := by decide

private lemma primeAt_ge_eleven : ∀ i ∈ Finset.range 28, 11 ≤ primeAt i := by decide

set_option maxRecDepth 20000 in
private lemma primeAt_no_prime_between_fin :
    ∀ i ∈ Finset.range 27, ∀ q ∈ Finset.Ioo (primeAt i) (primeAt (i + 1)), ¬ q.Prime := by
  decide

private lemma primeAt_next_of_gt {idx q : ℕ} (hidx : idx < 27) (hq : q.Prime)
    (hgt : primeAt idx < q) : primeAt (idx + 1) ≤ q := by
  by_contra! hlt
  exact primeAt_no_prime_between_fin idx (Finset.mem_range.mpr hidx) q
    (Finset.mem_Ioo.mpr ⟨hgt, hlt⟩) hq

/- Section 3: Soundness of the branch-and-bound verifier -/

private def prodPow (L : List ℕ) (a : ℕ → ℕ) : ℕ :=
  (L.map fun p => p ^ a p).prod

private def prodSig (L : List ℕ) (a : ℕ → ℕ) : ℕ :=
  (L.map fun p => sigma 1 (p ^ a p)).prod

private lemma windowProd_pos (idx k : ℕ) (h : idx + k ≤ 28) :
    0 < windowProd idx k := by
  induction k generalizing idx with
  | zero => simp [windowProd]
  | succ k ih =>
    simp only [windowProd]
    have hge : 11 ≤ primeAt idx := primeAt_ge_eleven idx (Finset.mem_range.mpr (by omega))
    exact Nat.mul_pos (by omega) (ih (idx + 1) (by omega))

private lemma windowPredProd_pos (idx k : ℕ) (h : idx + k ≤ 28) :
    0 < windowPredProd idx k := by
  induction k generalizing idx with
  | zero => simp [windowPredProd]
  | succ k ih =>
    simp only [windowPredProd]
    have hge : 11 ≤ primeAt idx := primeAt_ge_eleven idx (Finset.mem_range.mpr (by omega))
    exact Nat.mul_pos (by omega) (ih (idx + 1) (by omega))

private lemma prodPow_pos (L : List ℕ) (a : ℕ → ℕ) (hL : ∀ p ∈ L, p.Prime) :
    0 < prodPow L a := by
  induction L with
  | nil => simp [prodPow]
  | cons p L' ih =>
    simp only [prodPow, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (hL p (by simp)).pos _) (ih (fun q hq => hL q (by simp [hq])))

private lemma list_ge_window (L : List ℕ) (a : ℕ → ℕ) (idx : ℕ)
    (hpair : L.Pairwise (· < ·))
    (hprime : ∀ p ∈ L, p.Prime)
    (ha : ∀ p ∈ L, 1 ≤ a p)
    (hbound : idx + L.length ≤ 28)
    (hhead : ∀ p, L.head? = some p → primeAt idx ≤ p) :
    windowProd idx L.length ≤ prodPow L a ∧
    (L ≠ [] → prodSig L a * windowPredProd idx L.length <
      prodPow L a * windowProd idx L.length) := by
  induction L generalizing idx with
  | nil =>
    simp [windowProd, prodPow]
  | cons p L' ih =>
    have hp_prime : p.Prime := hprime p (by simp)
    have ha_p : 1 ≤ a p := ha p (by simp)
    have hp_ge : primeAt idx ≤ p := hhead p rfl
    have hidx_lt : idx < 28 := by simp only [List.length_cons] at hbound; omega
    have hq_ge11 : 11 ≤ primeAt idx :=
      primeAt_ge_eleven idx (Finset.mem_range.mpr hidx_lt)
    have hstep1 : primeAt idx ≤ p ^ a p :=
      hp_ge.trans (Nat.le_self_pow (by omega) p)
    have hstep2 : sigma 1 (p ^ a p) * (primeAt idx - 1) < p ^ a p * primeAt idx := by
      have hlt := sigma_prime_pow_mul_pred_lt hp_prime (a p)
      have h1 : sigma 1 (p ^ a p) * (primeAt idx - 1) * (p - 1) <
          p ^ a p * p * (primeAt idx - 1) := by
        have hm := Nat.mul_lt_mul_of_pos_right hlt (show 0 < primeAt idx - 1 by omega)
        linarith
      have h2 : p * (primeAt idx - 1) ≤ (p - 1) * primeAt idx := by
        zify [show 1 ≤ primeAt idx by omega, hp_prime.one_lt.le]
        nlinarith
      have h3 : p ^ a p * p * (primeAt idx - 1) ≤ p ^ a p * primeAt idx * (p - 1) := by
        calc p ^ a p * p * (primeAt idx - 1) = p ^ a p * (p * (primeAt idx - 1)) := by ring
          _ ≤ p ^ a p * ((p - 1) * primeAt idx) := Nat.mul_le_mul_left _ h2
          _ = p ^ a p * primeAt idx * (p - 1) := by ring
      exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h3)
    cases L' with
    | nil =>
      simp only [List.length_singleton, windowProd, windowPredProd, prodPow, prodSig,
        List.map_singleton, List.prod_singleton, mul_one]
      exact ⟨hstep1, fun _ => hstep2⟩
    | cons q L'' =>
      have hpair' : (q :: L'').Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
      have hpq : p < q := (List.pairwise_cons.mp hpair).1 q (by simp)
      have hq_prime : q.Prime := hprime q (by simp)
      have hhead' : ∀ r, (q :: L'').head? = some r → primeAt (idx + 1) ≤ r := by
        intro r hr
        simp only [List.head?_cons, Option.some.injEq] at hr
        subst hr
        exact primeAt_next_of_gt (by simp only [List.length_cons] at hbound; omega)
          hq_prime (lt_of_le_of_lt hp_ge hpq)
      have ⟨hih1, hih2⟩ := ih (idx + 1) hpair'
        (fun r hr => hprime r (by simp [hr]))
        (fun r hr => ha r (by simp [hr]))
        (by simp only [List.length_cons] at hbound ⊢; omega) hhead'
      have hih2' := hih2 (by simp)
      simp only [List.length_cons] at hih1 hih2' ⊢
      simp only [windowProd, windowPredProd, prodPow, prodSig, List.map_cons, List.prod_cons]
      constructor
      · exact Nat.mul_le_mul hstep1 hih1
      · intro _
        have hpos1 : 0 < sigma 1 (p ^ a p) * (primeAt idx - 1) := by
          have hs : 0 < sigma 1 (p ^ a p) :=
            lt_of_lt_of_le (Nat.succ_pos _) (prime_pow_succ_le_sigma hp_prime ha_p)
          exact Nat.mul_pos hs (by omega)
        have hpos2 : 0 < prodPow (q :: L'') a * windowProd (idx + 1) (L''.length + 1) := by
          exact Nat.mul_pos
            (prodPow_pos (q :: L'') a (fun r hr => hprime r (by simp [hr])))
            (windowProd_pos (idx + 1) (L''.length + 1) (by simp only [List.length_cons] at hbound; omega))
        calc sigma 1 (p ^ a p) * prodSig (q :: L'') a *
              ((primeAt idx - 1) * windowPredProd (idx + 1) (L''.length + 1))
            = (sigma 1 (p ^ a p) * (primeAt idx - 1)) *
              (prodSig (q :: L'') a * windowPredProd (idx + 1) (L''.length + 1)) := by ring
          _ < (sigma 1 (p ^ a p) * (primeAt idx - 1)) *
              (prodPow (q :: L'') a * windowProd (idx + 1) (L''.length + 1)) :=
              Nat.mul_lt_mul_of_pos_left hih2' hpos1
          _ < (p ^ a p * primeAt idx) *
              (prodPow (q :: L'') a * windowProd (idx + 1) (L''.length + 1)) :=
              Nat.mul_lt_mul_of_pos_right hstep2 hpos2
          _ = p ^ a p * prodPow (q :: L'') a *
              (primeAt idx * windowProd (idx + 1) (L''.length + 1)) := by ring

private lemma sigma_lower_of_list (L : List ℕ) (a : ℕ → ℕ)
    (hpair : L.Pairwise (· < ·))
    (hprime : ∀ p ∈ L, p.Prime)
    (ha : ∀ p ∈ L, 1 ≤ a p)
    (c : ℕ) (hc : 0 < c)
    (hprod : prodPow L a ≤ c ^ L.length) :
    (c + 1) ^ L.length * prodPow L a ≤ c ^ L.length * prodSig L a := by
  have hnodup : L.Nodup := hpair.imp Nat.ne_of_lt
  have hcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnodup
  have hp1 : ∏ p ∈ L.toFinset, p ^ a p = prodPow L a := by
    rw [prodPow, List.prod_toFinset _ hnodup]
  have hp2 : ∏ p ∈ L.toFinset, sigma 1 (p ^ a p) = prodSig L a := by
    rw [prodSig, List.prod_toFinset _ hnodup]
  rw [← hcard, ← hp1, ← hp2]
  exact sigma_lower_finset L.toFinset a
    (fun p hp => ⟨hprime p (List.mem_toFinset.mp hp), ha p (List.mem_toFinset.mp hp)⟩)
    c hc (by rw [hp1, hcard]; exact hprod)

private lemma checkRange_sound (m s pLo len p : ℕ)
    (hcheck : checkRange m s pLo len = true)
    (hlo : pLo ≤ p) (hhi : p < pLo + len)
    (h2 : p % 2 ≠ 0) (h3 : p % 3 ≠ 0)
    (hab : 4 * m * p < 3 * s * (p + 1))
    (hdef : B_HI * s * (p + 1) < A_HI * m * p) :
    m * p = TARGET_M := by
  induction len generalizing pLo with
  | zero => omega
  | succ len ih =>
    simp only [checkRange, Bool.and_eq_true] at hcheck
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · have h1 := hcheck.1
      simp only [bne_iff_ne, ne_eq, h2, not_false_eq_true, h3, hab, hdef,
        decide_true, and_self, ↓reduceIte, beq_iff_eq] at h1
      exact h1
    · exact ih (pLo + 1) hcheck.2 (by omega) (by omega)

private lemma checkExps_sound (cont : ℕ → ℕ → Bool) (p mpRem m s efuel b e : ℕ)
    (hp : p.Prime) (hbe : b ≤ e)
    (hcheck : checkExps cont p mpRem m s efuel (p ^ b) (sigma 1 (p ^ b)) = true)
    (hle : m * p ^ e * mpRem ≤ M) :
    cont (m * p ^ e) (s * sigma 1 (p ^ e)) = true := by
  induction efuel generalizing b with
  | zero => simp [checkExps] at hcheck
  | succ efuel ih =>
    simp only [checkExps] at hcheck
    have hbp : m * p ^ b * mpRem ≤ M := by
      have hpow : p ^ b ≤ p ^ e := Nat.pow_le_pow_right hp.pos hbe
      exact (Nat.mul_le_mul_right mpRem (Nat.mul_le_mul_left m hpow)).trans hle
    have hnot : ¬ M < m * p ^ b * mpRem := by omega
    simp only [hnot, ↓reduceIte, Bool.and_eq_true] at hcheck
    rcases eq_or_lt_of_le hbe with rfl | hlt
    · exact hcheck.1
    · have hpow_next : p ^ b * p = p ^ (b + 1) := (pow_succ p b).symm
      have hsig_next : sigma 1 (p ^ b) + p ^ (b + 1) = sigma 1 (p ^ (b + 1)) := by
        rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
            Finset.sum_range_succ (fun x => p ^ x) (b + 1)]
      have h2 := hcheck.2
      rw [hpow_next, hsig_next] at h2
      exact ih (b + 1) (by omega) h2

private lemma verify_sound (fuel : ℕ) :
    ∀ (k idx m s : ℕ) (L : List ℕ) (a : ℕ → ℕ),
      verify fuel k idx m s = true →
      L.length = k → 1 ≤ k →
      L.Pairwise (· < ·) →
      (∀ p ∈ L, p.Prime) →
      (∀ p ∈ L, 1 ≤ a p) →
      (∀ p, L.head? = some p → primeAt idx ≤ p) →
      0 < m → 0 < s →
      m * prodPow L a ≤ M →
      4 * (m * prodPow L a) < 3 * (s * prodSig L a) →
      B_HI * (s * prodSig L a) < A_HI * (m * prodPow L a) →
      m * prodPow L a = TARGET_M := by
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ h
    simp [verify] at h
  | succ fuel ih =>
    intro k idx m s L a hcheck hlen hk hpair hprime ha hhead hm hs hM hab hdef
    simp only [verify] at hcheck
    by_cases hidx : idx + k > 28
    · simp [hidx] at hcheck
    simp only [hidx, ↓reduceIte] at hcheck
    have hbound : idx + L.length ≤ 28 := by omega
    have ⟨hwin1, hwin2⟩ := list_ge_window L a idx hpair hprime ha hbound hhead
    have hLne : L ≠ [] := by intro h; simp [h] at hlen; omega
    have hwin2' := hwin2 hLne
    rw [hlen] at hwin1 hwin2'
    by_cases hbr1 : M < m * windowProd idx k
    · exfalso
      have := Nat.mul_le_mul_left m hwin1
      omega
    simp only [hbr1, ↓reduceIte] at hcheck
    by_cases hbr2 : 3 * s * windowProd idx k ≤ 4 * m * windowPredProd idx k
    · exfalso
      have hda_pos : 0 < windowPredProd idx k := windowPredProd_pos idx k (by omega)
      have h1 : 3 * (s * prodSig L a) * windowPredProd idx k <
          3 * s * windowProd idx k * prodPow L a := by
        have hm' := Nat.mul_lt_mul_of_pos_left hwin2' (show 0 < 3 * s by omega)
        linarith
      have h2 : 3 * s * windowProd idx k * prodPow L a ≤
          4 * (m * prodPow L a) * windowPredProd idx k := by
        have hm' := Nat.mul_le_mul_right (prodPow L a) hbr2
        linarith
      have h3 : 3 * (s * prodSig L a) * windowPredProd idx k <
          4 * (m * prodPow L a) * windowPredProd idx k := lt_of_lt_of_le h1 h2
      have h4 := Nat.lt_of_mul_lt_mul_right h3
      omega
    simp only [hbr2, ↓reduceIte] at hcheck
    by_cases hk1 : k = 1
    · subst hk1
      simp only [beq_self_eq_true, ↓reduceIte] at hcheck
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hlen
      have hp_prime : p.Prime := hprime p (by simp)
      have ha_p : 1 ≤ a p := ha p (by simp)
      have hp_ge : primeAt idx ≤ p := hhead p rfl
      have hp0_ge11 : 11 ≤ primeAt idx :=
        primeAt_ge_eleven idx (Finset.mem_range.mpr (by omega))
      simp only [prodPow, prodSig, List.map_singleton, List.prod_singleton] at hM hab hdef ⊢
      by_cases hsq : m * (primeAt idx * primeAt idx) ≤ M
      · simp [hsq] at hcheck
      simp only [hsq, ↓reduceIte] at hcheck
      have ha1 : a p = 1 := by
        by_contra hne
        have ha2 : 2 ≤ a p := by omega
        have h1 : primeAt idx * primeAt idx ≤ p ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul hp_ge hp_ge
        have h2 : p ^ 2 ≤ p ^ a p := Nat.pow_le_pow_right hp_prime.pos ha2
        have h3 := Nat.mul_le_mul_left m (h1.trans h2)
        omega
      rw [ha1, pow_one] at hM hab hdef ⊢
      rw [sigma_one_prime hp_prime] at hab hdef
      by_cases hA : A_HI * m ≤ B_HI * s
      · exfalso
        have h1 : A_HI * (m * p) ≤ B_HI * (s * p) := by
          have := Nat.mul_le_mul_right p hA
          linarith
        have h2 : B_HI * (s * p) < B_HI * (s * (p + 1)) := by
          have hpos : 0 < B_HI * s := by unfold B_HI; omega
          nlinarith only [hpos]
        omega
      simp only [hA, ↓reduceIte] at hcheck
      by_cases h4 : 4 * m ≤ 3 * s
      · simp [h4] at hcheck
      simp only [h4, ↓reduceIte] at hcheck
      have h2ne : p % 2 ≠ 0 := by
        intro h
        have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp_prime).mp hd
        omega
      have h3ne : p % 3 ≠ 0 := by
        intro h
        have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
        have := (Nat.prime_dvd_prime_iff_eq (by decide) hp_prime).mp hd
        omega
      have hpLo : max (primeAt idx) (B_HI * s / (A_HI * m - B_HI * s) + 1) ≤ p := by
        apply max_le hp_ge
        have hlt : B_HI * s < (A_HI * m - B_HI * s) * p := by
          have hsub : (A_HI * m - B_HI * s) * p + B_HI * s * p = A_HI * m * p := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          nlinarith only [hdef, hsub]
        have hdiv : B_HI * s / (A_HI * m - B_HI * s) < p :=
          Nat.div_lt_of_lt_mul (by linarith only [hlt])
        omega
      have hpHi : p ≤ min (M / m) ((3 * s - 1) / (4 * m - 3 * s)) := by
        apply le_min
        · exact (Nat.le_div_iff_mul_le hm).mpr (by linarith only [hM])
        · apply (Nat.le_div_iff_mul_le (by omega : 0 < 4 * m - 3 * s)).mpr
          have hsub : p * (4 * m - 3 * s) + p * (3 * s) = p * (4 * m) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have hlt' : p * (4 * m - 3 * s) < 3 * s := by nlinarith only [hab, hsub]
          omega
      exact checkRange_sound m s _ _ p hcheck hpLo (by omega) h2ne h3ne
        (by linarith) (by linarith)
    · have hk1b : (k == 1) = false := beq_false_of_ne hk1
      simp only [hk1b, Bool.false_eq_true, ↓reduceIte] at hcheck
      set c := ceilRoot ((M + m - 1) / m) k
      by_cases hjen : (0 < c && decide (M ≤ m * c ^ k) &&
          decide (A_HI * m * c ^ k ≤ B_HI * s * (c + 1) ^ k)) = true
      · exfalso
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hjen
        obtain ⟨⟨hc_pos, hMc⟩, hjen_ineq⟩ := hjen
        have hprod_le : prodPow L a ≤ c ^ L.length := by
          rw [hlen]
          exact Nat.le_of_mul_le_mul_left (hM.trans hMc) hm
        have hlow := sigma_lower_of_list L a hpair hprime ha c hc_pos hprod_le
        rw [hlen] at hlow
        have hck_pos : 0 < c ^ k := pow_pos hc_pos k
        have h1 : A_HI * (m * prodPow L a) * c ^ k ≤ B_HI * (s * prodSig L a) * c ^ k := by
          calc A_HI * (m * prodPow L a) * c ^ k
              = (A_HI * m * c ^ k) * prodPow L a := by ring
            _ ≤ (B_HI * s * (c + 1) ^ k) * prodPow L a := Nat.mul_le_mul_right _ hjen_ineq
            _ = B_HI * s * ((c + 1) ^ k * prodPow L a) := by ring
            _ ≤ B_HI * s * (c ^ k * prodSig L a) := Nat.mul_le_mul_left _ hlow
            _ = B_HI * (s * prodSig L a) * c ^ k := by ring
        have h2 := Nat.le_of_mul_le_mul_right h1 hck_pos
        omega
      simp only [hjen, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcheck
      cases L with
      | nil => exact absurd rfl hLne
      | cons p L' =>
        have hp_prime : p.Prime := hprime p (by simp)
        have ha_p : 1 ≤ a p := ha p (by simp)
        have hp_ge : primeAt idx ≤ p := hhead p rfl
        have hidx27 : idx < 27 := by omega
        rcases eq_or_lt_of_le hp_ge with hpeq | hpgt
        · have hL'_len : L'.length = k - 1 := by simp only [List.length_cons] at hlen; omega
          have hL'_pair : L'.Pairwise (· < ·) := (List.pairwise_cons.mp hpair).2
          have hL'_prime : ∀ q ∈ L', q.Prime := fun q hq => hprime q (by simp [hq])
          have hL'_a : ∀ q ∈ L', 1 ≤ a q := fun q hq => ha q (by simp [hq])
          have hL'_head : ∀ q, L'.head? = some q → primeAt (idx + 1) ≤ q := by
            intro q hq
            have hq_mem : q ∈ L' := List.mem_of_head? hq
            have hpq : p < q := (List.pairwise_cons.mp hpair).1 q hq_mem
            exact primeAt_next_of_gt hidx27 (hL'_prime q hq_mem) (hpeq ▸ hpq)
          have hwin' := (list_ge_window L' a (idx + 1) hL'_pair hL'_prime hL'_a
            (by omega) hL'_head).1
          rw [hL'_len] at hwin'
          simp only [prodPow, prodSig, List.map_cons, List.prod_cons] at hM hab hdef ⊢
          have hle_exp : m * p ^ a p * windowProd (idx + 1) (k - 1) ≤ M := by
            have h1 : m * p ^ a p * windowProd (idx + 1) (k - 1) ≤
                m * (p ^ a p * prodPow L' a) := by
              calc m * p ^ a p * windowProd (idx + 1) (k - 1)
                  ≤ m * p ^ a p * prodPow L' a := Nat.mul_le_mul_left _ hwin'
                _ = m * (p ^ a p * prodPow L' a) := by ring
            exact h1.trans hM
          have hce : checkExps (verify fuel (k - 1) (idx + 1)) p
              (windowProd (idx + 1) (k - 1)) m s 15 (p ^ 1) (sigma 1 (p ^ 1)) = true := by
            have hce0 := hcheck.1
            rw [hpeq] at hce0
            have hsig1 : sigma 1 (p ^ 1) = 1 + p := by
              rw [pow_one, sigma_one_prime hp_prime]; omega
            rw [hsig1, pow_one]
            exact hce0
          have hv := checkExps_sound (verify fuel (k - 1) (idx + 1)) p
            (windowProd (idx + 1) (k - 1)) m s 15 1 (a p) hp_prime ha_p hce hle_exp
          have hres := ih (k - 1) (idx + 1) (m * p ^ a p) (s * sigma 1 (p ^ a p)) L' a
            hv hL'_len (by omega) hL'_pair hL'_prime hL'_a hL'_head
            (Nat.mul_pos hm (pow_pos hp_prime.pos _))
            (Nat.mul_pos hs (lt_of_lt_of_le (Nat.succ_pos _) (prime_pow_succ_le_sigma hp_prime ha_p)))
            (by dsimp only [prodPow]; linarith)
            (by dsimp only [prodPow, prodSig]; linarith)
            (by dsimp only [prodPow, prodSig]; linarith)
          dsimp only [prodPow] at hres
          linarith
        · have hp_next : primeAt (idx + 1) ≤ p := primeAt_next_of_gt hidx27 hp_prime hpgt
          have hhead' : ∀ q, (p :: L').head? = some q → primeAt (idx + 1) ≤ q := by
            intro q hq
            simp only [List.head?_cons, Option.some.injEq] at hq
            subst hq
            exact hp_next
          exact ih k (idx + 1) m s (p :: L') a hcheck.2 hlen hk hpair hprime ha hhead'
            hm hs hM hab hdef

/- Section 4: Ruling out 5 | m and 7 | m, classifying m, and verifying pseudoperfectness -/

private lemma not_dvd_five_or_seven {m : ℕ} (hm0 : m ≠ 0) (hmM : m ≤ M)
    (hcard : m.primeFactors.card = 9)
    (hdef : B_HI * sigma 1 m < A_HI * m)
    {q c : ℕ} (hq : q.Prime) (hc : 0 < c)
    (hqM : M ≤ q * c ^ 8)
    (hineq : A_HI * q * c ^ 8 ≤ B_HI * (q + 1) * (c + 1) ^ 8) :
    q ∉ m.primeFactors := by
  intro hmem
  let S := m.primeFactors.erase q
  let eq := m.factorization q
  let r := ∏ p ∈ S, p ^ m.factorization p
  let sr := ∏ p ∈ S, sigma 1 (p ^ m.factorization p)
  have hScard : S.card = 8 := by
    rw [Finset.card_erase_of_mem hmem, hcard]
  have hfac_m : m = q ^ eq * r := by
    have h1 := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.mul_prod_erase _ _ hmem] at h1
    exact h1.symm
  have hfac_s : sigma 1 m = sigma 1 (q ^ eq) * sr := by
    have h1 : sigma 1 m = m.factorization.prod fun p k => sigma 1 (p ^ k) :=
      isMultiplicative_sigma.multiplicative_factorization _ hm0
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.mul_prod_erase _ _ hmem] at h1
    exact h1
  have heq_pos : 1 ≤ eq :=
    Nat.Prime.factorization_pos_of_dvd hq hm0 (Nat.dvd_of_mem_primeFactors hmem)
  have hr_le : r ≤ c ^ S.card := by
    rw [hScard]
    have h1 : q * r ≤ m := by
      rw [hfac_m]
      exact Nat.mul_le_mul_right r (Nat.le_self_pow (by omega) q)
    exact Nat.le_of_mul_le_mul_left (h1.trans (hmM.trans hqM)) hq.pos
  have hlow : (c + 1) ^ 8 * r ≤ c ^ 8 * sr := by
    have h := sigma_lower_finset S m.factorization
      (fun p hp =>
        have hp' := Finset.mem_of_mem_erase hp
        have hpp := Nat.prime_of_mem_primeFactors hp'
        ⟨hpp, Nat.Prime.factorization_pos_of_dvd hpp hm0 (Nat.dvd_of_mem_primeFactors hp')⟩)
      c hc hr_le
    rw [hScard] at h
    exact h
  have hqab : (q + 1) * q ^ eq ≤ q * sigma 1 (q ^ eq) := prime_pow_abundancy_ge hq heq_pos
  have h1 : (q + 1) * (c + 1) ^ 8 * m ≤ q * c ^ 8 * sigma 1 m := by
    calc (q + 1) * (c + 1) ^ 8 * m
        = (q + 1) * (c + 1) ^ 8 * (q ^ eq * r) := by rw [hfac_m]
      _ = ((q + 1) * q ^ eq) * ((c + 1) ^ 8 * r) := by ring
      _ ≤ (q * sigma 1 (q ^ eq)) * (c ^ 8 * sr) := Nat.mul_le_mul hqab hlow
      _ = q * c ^ 8 * (sigma 1 (q ^ eq) * sr) := by ring
      _ = q * c ^ 8 * sigma 1 m := by rw [← hfac_s]
  have h2 : A_HI * m * (q * c ^ 8) ≤ B_HI * sigma 1 m * (q * c ^ 8) := by
    calc A_HI * m * (q * c ^ 8)
        = (A_HI * q * c ^ 8) * m := by ring
      _ ≤ (B_HI * (q + 1) * (c + 1) ^ 8) * m := Nat.mul_le_mul_right m hineq
      _ = B_HI * ((q + 1) * (c + 1) ^ 8 * m) := by ring
      _ ≤ B_HI * (q * c ^ 8 * sigma 1 m) := Nat.mul_le_mul_left B_HI h1
      _ = B_HI * sigma 1 m * (q * c ^ 8) := by ring
  have h3 := Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hq.pos (pow_pos hc 8))
  omega

private lemma pseudoOfExcess {n : ℕ} (hn : 0 < n)
    {s : Finset ℕ} (hsub : s ⊆ n.properDivisors)
    (hsum : sigma 1 n = 2 * n + ∑ d ∈ s, d) : n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

private lemma coprime_of_prime {p m : ℕ} (hp : p.Prime) (hnd : m % p ≠ 0) :
    Nat.Coprime p m :=
  hp.coprime_iff_not_dvd.mpr fun h => hnd (Nat.mod_eq_zero_of_dvd h)

private lemma sigma_step (a b : ℕ) {n sa sb sn : ℕ}
    (hcop : Nat.Coprime a b) (hn : n = a * b)
    (ha : sigma 1 a = sa) (hb : sigma 1 b = sb) (hprod : sa * sb = sn) :
    sigma 1 n = sn := by
  rw [hn, isMultiplicative_sigma.map_mul_of_coprime hcop, ha, hb, hprod]

private lemma sigma_target_n :
    sigma 1 793741404776619781287 = 1587482961102971412480 := by
  have h3pow : sigma 1 (3 ^ 14) = 7174453 := by have := sigma_three_pow 14; omega
  have s8 : sigma 1 7373 = 7548 :=
    sigma_step 73 101 (coprime_of_prime (by decide : Nat.Prime 73) (by norm_num)) (by norm_num)
      (sigma_one_prime (by decide)) (sigma_one_prime (by decide)) (by norm_num)
  have s7 : sigma 1 493991 = 513264 :=
    sigma_step 67 7373 (coprime_of_prime (by decide : Nat.Prime 67) (by norm_num)) (by norm_num)
      (sigma_one_prime (by decide)) s8 (by norm_num)
  have s6 : sigma 1 26181523 = 27716256 :=
    sigma_step 53 493991 (coprime_of_prime (by decide : Nat.Prime 53) (by norm_num)) (by norm_num)
      (sigma_one_prime (by decide)) s7 (by norm_num)
  have s5 : sigma 1 1125805489 = 1219515264 :=
    sigma_step 43 26181523 (coprime_of_prime (by decide : Nat.Prime 43) (by norm_num)) (by norm_num)
      (sigma_one_prime (by decide)) s6 (by norm_num)
  have s4 : sigma 1 32648359181 = 36585457920 :=
    sigma_step 29 1125805489 (coprime_of_prime (by decide : Nat.Prime 29) (by norm_num)) (by norm_num)
      (sigma_one_prime (by decide)) s5 (by norm_num)
  have s3 : sigma 1 750912261163 = 878050990080 :=
    sigma_step 23 32648359181 (coprime_of_prime (by decide : Nat.Prime 23) (by norm_num)) (by norm_num)
      (sigma_one_prime (by decide)) s4 (by norm_num)
  have s2 : sigma 1 12765508439771 = 15804917821440 :=
    sigma_step 17 750912261163 (coprime_of_prime (by decide : Nat.Prime 17) (by norm_num)) (by norm_num)
      (sigma_one_prime (by decide)) s3 (by norm_num)
  have s1 : sigma 1 165951609717023 = 221268849500160 :=
    sigma_step 13 12765508439771 (coprime_of_prime (by decide : Nat.Prime 13) (by norm_num)) (by norm_num)
      (sigma_one_prime (by decide)) s2 (by norm_num)
  exact sigma_step (3 ^ 14) 165951609717023
    ((coprime_of_prime (by decide : Nat.Prime 3) (by norm_num)).pow_left 14)
    (by norm_num) h3pow s1 (by norm_num)

private lemma prime_ge_11_of_ne {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7) : 11 ≤ p := by
  by_contra! hlt
  interval_cases p <;> first
    | exact absurd rfl h2
    | exact absurd rfl h3
    | exact absurd rfl h5
    | exact absurd rfl h7
    | exact absurd hp (by decide)

private lemma target_n_pseudoperfect : (793741404776619781287 : ℕ).Pseudoperfect := by
  let s : Finset ℕ :=
    {151133308309503, 415761590907, 659518281, 2424591, 6579, 29, 13, 3}
  have hsub : s ⊆ (793741404776619781287 : ℕ).properDivisors := by
    intro d hd
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.mem_properDivisors.mpr ⟨⟨5251929, by norm_num⟩, by norm_num⟩
    · exact Nat.mem_properDivisors.mpr ⟨⟨1909126341, by norm_num⟩, by norm_num⟩
    · exact Nat.mem_properDivisors.mpr ⟨⟨1203516911727, by norm_num⟩, by norm_num⟩
    · exact Nat.mem_properDivisors.mpr ⟨⟨327371257575657, by norm_num⟩, by norm_num⟩
    · exact Nat.mem_properDivisors.mpr ⟨⟨120647728344219453, by norm_num⟩, by norm_num⟩
    · exact Nat.mem_properDivisors.mpr ⟨⟨27370393268159302803, by norm_num⟩, by norm_num⟩
    · exact Nat.mem_properDivisors.mpr ⟨⟨61057031136663060099, by norm_num⟩, by norm_num⟩
    · exact Nat.mem_properDivisors.mpr ⟨⟨264580468258873260429, by norm_num⟩, by norm_num⟩
  have hsum : sigma 1 793741404776619781287 =
      2 * 793741404776619781287 + ∑ d ∈ s, d := by
    rw [sigma_target_n]
    have hs : ∑ d ∈ s, d = 151549731849906 := by
      dsimp only [s]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), Finset.sum_singleton]
      norm_num
    rw [hs]
  exact pseudoOfExcess (by norm_num) hsub hsum

end OMA.Erdos470TenPrimesPow14

open Finset ArithmeticFunction OMA.Erdos470TenPrimesPow14 in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3.H1 := by
  intro n hn ho ha hpd h3 hcard h314
  have hn0 : n ≠ 0 := ha.pos.ne'
  have p3 : Nat.Prime 3 := by decide
  have he14 : 14 ≤ n.factorization 3 := by
    have hpow : (3 : ℕ) ^ 14 ∣ n := by
      simpa only [show (3 : ℕ) ^ 14 = 4782969 by decide] using h314
    exact (p3.pow_dvd_iff_le_factorization hn0).mp hpow
  let e : ℕ := n.factorization 3
  let m : ℕ := n / 3 ^ e
  have hm0 : m ≠ 0 := (Nat.ordCompl_pos 3 hn0).ne'
  have hcop : Nat.Coprime 3 m := Nat.coprime_ordCompl p3 hn0
  have hnm : n = 3 ^ e * m := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  have hmM : m ≤ M := by
    have h1 : 3 ^ 14 * m ≤ n := by
      rw [hnm]
      exact Nat.mul_le_mul_right m (Nat.pow_le_pow_right (by decide) he14)
    unfold M
    omega
  have hsig_n : sigma 1 n = sigma 1 (3 ^ e) * sigma 1 m := by
    rw [hnm]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left e)
  have hAb : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have h4m_lt : 4 * m < 3 * sigma 1 m := by
    have hs3 := sigma_three_pow e
    have h1 : 4 * (3 ^ e * m) < (2 * sigma 1 (3 ^ e)) * sigma 1 m := by
      rw [hsig_n, hnm] at hAb; linarith only [hAb]
    have h2 : (2 * sigma 1 (3 ^ e)) * sigma 1 m < 3 ^ (e + 1) * sigma 1 m := by
      have hsm_pos : 0 < sigma 1 m := by
        rw [sigma_one_apply]
        exact Finset.sum_pos (fun d hd => Nat.pos_of_mem_divisors hd)
          (Nat.nonempty_divisors.mpr hm0)
      nlinarith only [hs3, hsm_pos]
    have h3' : 3 ^ e * (4 * m) < 3 ^ e * (3 * sigma 1 m) := by
      rw [pow_succ] at h2; linarith only [h1, h2]
    exact Nat.lt_of_mul_lt_mul_left h3'
  have hdef_m : B_HI * sigma 1 m < A_HI * m := by
    obtain ⟨k, hk⟩ : ∃ k, e = k + 1 := ⟨e - 1, by clear * - he14; omega⟩
    have hk13 : 13 ≤ k := by clear * - he14 hk; omega
    have hdiv_mem : 3 ^ k * m ∈ n.properDivisors := by
      apply Nat.mem_properDivisors.mpr
      refine ⟨⟨3, by rw [hnm, hk, pow_succ]; ring⟩, ?_⟩
      rw [hnm, hk, pow_succ]
      have hpos : 0 < 3 ^ k * m := Nat.mul_pos (pow_pos (by decide) k) (Nat.pos_of_ne_zero hm0)
      nlinarith only [hpos]
    have hdef_d := deficient_sigma
      (Nat.mul_pos (pow_pos (by decide) k) (Nat.pos_of_ne_zero hm0)).ne'
      (hpd _ hdiv_mem)
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left k)] at hdef_d
    have hs3 := sigma_three_pow k
    have h1 : (3 ^ (k + 1) - 1) * sigma 1 m < 4 * 3 ^ k * m := by
      have hsub : 2 * sigma 1 (3 ^ k) = 3 ^ (k + 1) - 1 := by clear * - hs3; omega
      rw [← hsub]
      linarith only [hdef_d]
    have hpow_le : 3 ^ 13 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk13
    have hmon : (3 ^ 14 - 1) * 3 ^ k ≤ (3 ^ (k + 1) - 1) * 3 ^ 13 := by
      have h14 : 3 ^ 14 = 3 * 3 ^ 13 := by decide
      have hk1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ]; ring
      have h3k_pos : 1 ≤ 3 * 3 ^ k := by
        have hp3k := pow_pos (by decide : 0 < 3) k
        clear * - hp3k; omega
      rw [h14, hk1]
      zify [show 1 ≤ 3 * 3 ^ 13 by decide, h3k_pos]
      nlinarith only [hpow_le]
    have h2 : (3 ^ 14 - 1) * sigma 1 m * 3 ^ k < 4 * 3 ^ 13 * m * 3 ^ k := by
      calc (3 ^ 14 - 1) * sigma 1 m * 3 ^ k
          = (3 ^ 14 - 1) * 3 ^ k * sigma 1 m := by ring
        _ ≤ (3 ^ (k + 1) - 1) * 3 ^ 13 * sigma 1 m := Nat.mul_le_mul_right _ hmon
        _ = (3 ^ (k + 1) - 1) * sigma 1 m * 3 ^ 13 := by ring
        _ < (4 * 3 ^ k * m) * 3 ^ 13 := Nat.mul_lt_mul_of_pos_right h1 (by decide)
        _ = 4 * 3 ^ 13 * m * 3 ^ k := by ring
    have h3' := Nat.lt_of_mul_lt_mul_right h2
    have hB : 3 ^ 14 - 1 = 4 * B_HI := by decide
    have hA : 4 * 3 ^ 13 = 4 * A_HI := by decide
    rw [hB, hA] at h3'
    have h4 : 4 * (B_HI * sigma 1 m) < 4 * (A_HI * m) := by linarith only [h3']
    exact Nat.lt_of_mul_lt_mul_left h4
  have hpf_m : m.primeFactors = n.primeFactors.erase 3 := by
    have h1 : n.primeFactors = (3 ^ e).primeFactors ∪ m.primeFactors := by
      rw [hnm]
      exact Nat.primeFactors_mul (pow_ne_zero e (by decide)) hm0
    have h3e : (3 ^ e).primeFactors = {3} := by
      rw [Nat.primeFactors_pow _ (by omega : e ≠ 0), p3.primeFactors]
    have h3m : 3 ∉ m.primeFactors := by
      intro hm3
      have hd := Nat.dvd_of_mem_primeFactors hm3
      exact p3.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd)
    rw [h1, h3e, Finset.singleton_union, Finset.erase_insert h3m]
  have hcard_m : m.primeFactors.card = 9 := by
    rw [hpf_m, Finset.card_erase_of_mem (Nat.mem_primeFactors.mpr ⟨p3, h3, hn0⟩), hcard]
  have hnot5 : 5 ∉ m.primeFactors :=
    not_dvd_five_or_seven (q := 5) (c := 51) hm0 hmM hcard_m hdef_m (by decide) (by decide)
      (by unfold M; decide) (by unfold A_HI B_HI; decide)
  have hnot7 : 7 ∉ m.primeFactors :=
    not_dvd_five_or_seven (q := 7) (c := 49) hm0 hmM hcard_m hdef_m (by decide) (by decide)
      (by unfold M; decide) (by unfold A_HI B_HI; decide)
  have hall11 : ∀ p ∈ m.primeFactors, 11 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hnot2 : p ≠ 2 := by
      rintro rfl
      have h2n : 2 ∣ n := dvd_trans hdvd (by rw [hnm]; exact dvd_mul_left m _)
      exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr h2n)
    have hnot3 : p ≠ 3 := by
      rintro rfl
      exact p3.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
    have hne5 : p ≠ 5 := fun h => hnot5 (h ▸ hp)
    have hne7 : p ≠ 7 := fun h => hnot7 (h ▸ hp)
    exact prime_ge_11_of_ne hpp hnot2 hnot3 hne5 hne7
  let L : List ℕ := m.primeFactors.sort (· ≤ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup _ _
  have hL_len : L.length = 9 := by rw [Finset.length_sort, hcard_m]
  have hL_pair : L.Pairwise (· < ·) :=
    ((Finset.pairwise_sort m.primeFactors (· ≤ ·)).and hL_nodup).imp fun h => lt_of_le_of_ne h.1 h.2
  have hL_mem : ∀ p, p ∈ L ↔ p ∈ m.primeFactors := fun p => Finset.mem_sort _
  have hL_toFinset : L.toFinset = m.primeFactors := by
    ext p; simp [hL_mem]
  have hL_prod : prodPow L m.factorization = m := by
    rw [prodPow, ← List.prod_toFinset _ hL_nodup, hL_toFinset]
    have h1 := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization] at h1
    exact h1
  have hL_sig : prodSig L m.factorization = sigma 1 m := by
    rw [prodSig, ← List.prod_toFinset _ hL_nodup, hL_toFinset]
    have h1 : sigma 1 m = m.factorization.prod fun p k => sigma 1 (p ^ k) :=
      isMultiplicative_sigma.multiplicative_factorization _ hm0
    rw [Finsupp.prod, Nat.support_factorization] at h1
    exact h1.symm
  have hm_eq : m = TARGET_M := by
    have hres := verify_sound 40 9 0 1 1 L m.factorization verify_ok hL_len (by decide)
      hL_pair
      (fun p hp => Nat.prime_of_mem_primeFactors ((hL_mem p).mp hp))
      (fun p hp =>
        have hp' := (hL_mem p).mp hp
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp') hm0
          (Nat.dvd_of_mem_primeFactors hp'))
      (fun p hp => hall11 p ((hL_mem p).mp (List.mem_of_head? hp)))
      (by decide) (by decide)
      (by rw [one_mul, hL_prod]; exact hmM)
      (by rw [one_mul, one_mul, hL_prod, hL_sig]; exact h4m_lt)
      (by rw [one_mul, one_mul, hL_prod, hL_sig]; exact hdef_m)
    rw [one_mul, hL_prod] at hres
    exact hres
  have he_eq : e = 14 := by
    by_contra hne
    have he15 : 15 ≤ e := by clear * - he14 hne; omega
    have h1 : 3 ^ 15 * TARGET_M ≤ n := by
      rw [hnm, hm_eq]
      exact Nat.mul_le_mul_right TARGET_M (Nat.pow_le_pow_right (by decide) he15)
    have h2 : 10 ^ 21 ≤ 3 ^ 15 * TARGET_M := by unfold TARGET_M; decide
    exact not_le.mpr hn (h2.trans h1)
  have hn_eq : n = 793741404776619781287 := by
    rw [hnm, he_eq, hm_eq]
    unfold TARGET_M
    decide
  rw [hn_eq]
  exact target_n_pseudoperfect
