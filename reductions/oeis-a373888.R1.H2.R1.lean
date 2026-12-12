import OMAReductions.R_oeis_a373888_R1

/-!
# A373888, arithmetic progressions of three primes

For endpoints from 9593 to one million inclusive, a common difference
6t with 1 ≤ t ≤ 245 always works when the endpoint is prime. To verify
this, shift a prime bitset by 6t and 12t, intersect the shifts and take
the union over t. The resulting bits cover every required prime.

For larger endpoints we also handle all such differences and the case
of a progression starting at three. The two remaining cases are indexed
by the endpoint modulo six.

The prime-mask lemmas through primes1021_cov are adapted from
proofs/oeis-a111499.R1.H1.lean by @ehsanmok, based on the sieve in
proofs/oeis-a067786.lean by @umarsxlim. The progression certificate
uses this sieve without computing prime counts.
-/

namespace OMA.R_oeis_a373888_R1_H2_R1

open OMA.S_oeis_a373888
open Finset

private def pow2Fuel : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, n, base, acc =>
    if n = 0 then acc
    else if n % 2 = 1 then pow2Fuel f (n / 2) (base * base) (acc * base)
    else pow2Fuel f (n / 2) (base * base) acc

private def fastPow2 (n : Nat) : Nat := pow2Fuel 25 n 2 1

private lemma pow2Fuel_eq : ∀ f n b a, n < 2 ^ f → pow2Fuel f n b a = a * b ^ n
  | 0, n, b, a, hn => by
    have h0 : n = 0 := by omega
    subst h0; simp [pow2Fuel]
  | f + 1, n, b, a, hn => by
    unfold pow2Fuel
    split_ifs with h0 h1
    · subst h0; simp
    · have hlt : n / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [pow2Fuel_eq f (n / 2) (b * b) (a * b) hlt]
      have hn_eq : n = 2 * (n / 2) + 1 := by omega
      conv_rhs => rw [hn_eq]
      rw [pow_succ, pow_mul]
      ring
    · have hlt : n / 2 < 2 ^ f := by
        have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [pow2Fuel_eq f (n / 2) (b * b) a hlt]
      have hn_eq : n = 2 * (n / 2) := by omega
      conv_rhs => rw [hn_eq]
      rw [pow_mul]
      ring

private lemma fastPow2_eq {n : ℕ} (hn : n < 2 ^ 25) : fastPow2 n = 2 ^ n := by
  rw [fastPow2, pow2Fuel_eq 25 n 2 1 hn, one_mul]

/-! ## Base-B digit extraction and bit testing -/

private lemma sum_pow_lt {B : ℕ} (hB : 2 ≤ B) : ∀ (r : ℕ) (c : ℕ → ℕ),
    (∀ j < r, c j < B) → ∑ j ∈ Finset.range r, c j * B ^ j < B ^ r
  | 0, _, _ => by simp
  | r + 1, c, hc => by
    rw [Finset.sum_range_succ]
    have ih := sum_pow_lt hB r c (fun j hj => hc j (by omega))
    have hcr : c r + 1 ≤ B := hc r (by omega)
    calc (∑ j ∈ Finset.range r, c j * B ^ j) + c r * B ^ r
      _ < B ^ r + c r * B ^ r := Nat.add_lt_add_right ih _
      _ = (c r + 1) * B ^ r := by ring
      _ ≤ B * B ^ r := Nat.mul_le_mul_right _ hcr
      _ = B ^ (r + 1) := by ring

private lemma digit_extract {B : ℕ} (hB : 2 ≤ B) (r : ℕ) (c : ℕ → ℕ)
    (hc : ∀ j < r, c j < B) (j : ℕ) (hj : j < r) :
    (∑ i ∈ Finset.range r, c i * B ^ i) / B ^ j % B = c j := by
  have hsplit : ∑ i ∈ Finset.range r, c i * B ^ i =
      (∑ i ∈ Finset.range j, c i * B ^ i) +
      c j * B ^ j +
      (∑ i ∈ Finset.range (r - j - 1), c (j + 1 + i) * B ^ i) * B ^ (j + 1) := by
    have hr1 : r = j + (r - j) := by omega
    have hr2 : r - j = 1 + (r - j - 1) := by omega
    conv_lhs => rw [hr1, Finset.sum_range_add, hr2, Finset.sum_range_add]
    simp only [Finset.sum_range_one, add_zero]
    rw [← add_assoc]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have : j + (1 + i) = j + 1 + i := by omega
    rw [this, pow_add]
    ring
  rw [hsplit]
  have hlt : ∑ i ∈ Finset.range j, c i * B ^ i < B ^ j :=
    sum_pow_lt hB j c (fun i hi => hc i (by omega))
  have hBj_pos : 0 < B ^ j := pow_pos (by omega) j
  have hrew : (∑ i ∈ Finset.range j, c i * B ^ i) + c j * B ^ j +
      (∑ i ∈ Finset.range (r - j - 1), c (j + 1 + i) * B ^ i) * B ^ (j + 1) =
      (∑ i ∈ Finset.range j, c i * B ^ i) +
      (c j + (∑ i ∈ Finset.range (r - j - 1), c (j + 1 + i) * B ^ i) * B) * B ^ j := by
    rw [pow_succ]; ring
  rw [hrew, Nat.add_mul_div_right _ _ hBj_pos, Nat.div_eq_of_lt hlt, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hc j hj)]

private lemma geom_sum_base {B : ℕ} (hB : 2 ≤ B) : ∀ r : ℕ,
    (∑ j ∈ Finset.range r, (B - 1) * B ^ j) = B ^ r - 1
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, geom_sum_base hB r]
    have h1 : 1 ≤ B ^ r := Nat.one_le_pow r B (by omega)
    have h3 : 1 ≤ B ^ (r + 1) := Nat.one_le_pow (r + 1) B (by omega)
    zify [h1, show 1 ≤ B by omega, h3]
    rw [pow_succ]; ring

private lemma geom_sum_pow2 (p : ℕ) (hp : 1 ≤ p) : ∀ r : ℕ,
    (∑ k ∈ Finset.range r, 2 ^ (k * p)) * (2 ^ p - 1) = 2 ^ (p * r) - 1
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_sum_pow2 p hp r]
    have h1 : 1 ≤ 2 ^ (p * r) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ 2 ^ p := Nat.one_le_pow _ _ (by omega)
    have h3 : 1 ≤ 2 ^ (p * (r + 1)) := Nat.one_le_pow _ _ (by omega)
    zify [h1, h2, h3]
    rw [show p * (r + 1) = p * r + p by ring, pow_add, mul_comm r p]; ring

/-! ## Sieve bitmask specification -/

private def multMask (N p : Nat) : Nat :=
  let m := N / p
  let bp := fastPow2 p
  (fastPow2 (p * (m + 1)) - 1) / (bp - 1) - 1 - bp

private lemma multMask_eq_sum {N p : ℕ} (hp : 2 ≤ p) (hbound : p * (N / p + 1) < 2 ^ 25) :
    multMask N p = ∑ k ∈ Finset.Ico 2 (N / p + 1), 2 ^ (k * p) := by
  unfold multMask
  dsimp only
  have hp_lt : p < 2 ^ 25 := by
    have : 1 ≤ N / p + 1 := Nat.succ_pos _
    nlinarith
  rw [fastPow2_eq hbound, fastPow2_eq hp_lt]
  have hden_pos : 0 < 2 ^ p - 1 := by
    have : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
    omega
  have hgeom := geom_sum_pow2 p (by omega) (N / p + 1)
  have hdiv : (2 ^ (p * (N / p + 1)) - 1) / (2 ^ p - 1) =
      ∑ k ∈ Finset.range (N / p + 1), 2 ^ (k * p) := by
    rw [← hgeom, Nat.mul_div_cancel _ hden_pos]
  rw [hdiv]
  rcases Nat.eq_zero_or_pos (N / p) with h0 | hpos
  · rw [h0]; simp
  · rcases Nat.eq_or_lt_of_le hpos with h1 | h2
    · rw [← h1]; simp [Finset.sum_range_succ]
    · have hsplit : Finset.range (N / p + 1) = Finset.range 2 ∪ Finset.Ico 2 (N / p + 1) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 (N / p + 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, pow_zero, one_mul]
      omega

private lemma multMask_testBit {N p n : ℕ} (hp : 2 ≤ p) (hbound : p * (N / p + 1) < 2 ^ 25) :
    (multMask N p).testBit n = true ↔ ∃ k, 2 ≤ k ∧ k ≤ N / p ∧ n = k * p := by
  rw [multMask_eq_sum hp hbound]
  let r := N / p + 1
  let c : ℕ → ℕ := fun j => if 2 ≤ j ∧ j < r then 1 else 0
  have hsum_eq : ∑ k ∈ Finset.Ico 2 r, 2 ^ (k * p) =
      ∑ j ∈ Finset.range (max r (n / p + 1)), c j * (2 ^ p) ^ j := by
    have hsub : Finset.Ico 2 r ⊆ Finset.range (max r (n / p + 1)) := by
      intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_Ico] at hj
      simp only [c, hj.1, hj.2, and_self, ↓reduceIte, one_mul, ← pow_mul, mul_comm p j]
    · intro j _ hjn
      simp only [Finset.mem_Ico] at hjn
      simp only [c, hjn, ↓reduceIte, zero_mul]
  rw [hsum_eq]
  have hBp : 2 ≤ 2 ^ p := by
    have : 2 ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc : ∀ j < max r (n / p + 1), c j < 2 ^ p := by
    intro j _; dsimp [c]; split_ifs <;> omega
  have hdig := digit_extract hBp (max r (n / p + 1)) c hc (n / p) (by omega)
  -- Express testBit n via chunk n / p and offset n % p
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hn_div : n = (n / p) * p + n % p := (Nat.div_add_mod' n p).symm
  have hmod_lt : n % p < p := Nat.mod_lt n (by omega)
  have hpow_split : 2 ^ n = (2 ^ p) ^ (n / p) * 2 ^ (n % p) := by
    conv_lhs => rw [hn_div]
    rw [pow_add, ← pow_mul, mul_comm p (n / p)]
  rw [hpow_split, ← Nat.div_div_eq_div_mul]
  set Q := (∑ j ∈ Finset.range (max r (n / p + 1)), c j * (2 ^ p) ^ j) / (2 ^ p) ^ (n / p)
  have hQ_mod : Q % 2 ^ p = c (n / p) := hdig
  have hQ_split : Q = (Q / 2 ^ p) * 2 ^ p + c (n / p) := by
    rw [← hQ_mod, mul_comm]; exact (Nat.div_add_mod Q (2 ^ p)).symm
  have hdiv2 : Q / 2 ^ (n % p) = (Q / 2 ^ p) * 2 ^ (p - n % p) + c (n / p) / 2 ^ (n % p) := by
    conv_lhs => rw [hQ_split]
    have h2p : 2 ^ p = 2 ^ (p - n % p) * 2 ^ (n % p) := by
      rw [← pow_add]; congr 1; omega
    have hrew : (Q / 2 ^ p) * 2 ^ p + c (n / p) =
        2 ^ (n % p) * ((Q / 2 ^ p) * 2 ^ (p - n % p)) + c (n / p) := by
      rw [h2p]; ring
    rw [hrew, Nat.mul_add_div (pow_pos (by omega) _)]
  rw [hdiv2]
  have h2even : 2 ∣ 2 ^ (p - n % p) := dvd_pow_self 2 (by omega)
  have hmod2 : ((Q / 2 ^ p) * 2 ^ (p - n % p) + c (n / p) / 2 ^ (n % p)) % 2 =
      (c (n / p) / 2 ^ (n % p)) % 2 := by
    obtain ⟨t, ht⟩ := h2even
    rw [ht, show (Q / 2 ^ p) * (2 * t) = 2 * ((Q / 2 ^ p) * t) by ring, Nat.mul_add_mod]
  rw [hmod2]
  simp only [decide_eq_true_eq]
  constructor
  · intro h1
    by_cases hrem : n % p = 0
    · rw [hrem, pow_zero, Nat.div_one] at h1
      dsimp [c] at h1
      split_ifs at h1 with hc_cond
      · exact ⟨n / p, hc_cond.1, by omega, by omega⟩
    · have hge2 : 2 ≤ 2 ^ (n % p) := by
        have : 2 ^ 1 ≤ 2 ^ (n % p) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hcle : c (n / p) ≤ 1 := by dsimp [c]; split_ifs <;> omega
      have hdz : c (n / p) / 2 ^ (n % p) = 0 := Nat.div_eq_of_lt (by omega)
      omega
  · rintro ⟨k, hk2, hkle, rfl⟩
    have hdiv_k : k * p / p = k := Nat.mul_div_cancel k (by omega)
    have hmod_k : k * p % p = 0 := Nat.mul_mod_left k p
    rw [hdiv_k, hmod_k, pow_zero, Nat.div_one]
    dsimp [c]
    have : 2 ≤ k ∧ k < r := ⟨hk2, by omega⟩
    simp [this]

private def buildCompMask (N : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | p :: ps, acc => buildCompMask N ps (acc ||| multMask N p)

private lemma buildCompMask_testBit (N : ℕ) : ∀ (ps : List ℕ) (acc n : ℕ),
    (buildCompMask N ps acc).testBit n =
      (acc.testBit n || ps.any (fun p => (multMask N p).testBit n))
  | [], acc, n => by simp [buildCompMask]
  | p :: ps, acc, n => by
    simp only [buildCompMask, buildCompMask_testBit, Nat.testBit_or, List.any_cons, Bool.or_assoc]

private def primeMaskWith (N : Nat) (ps : List Nat) : Nat :=
  let full := fastPow2 (N + 1) - 4
  let comp := buildCompMask N ps 0
  full &&& (full ^^^ comp)

private lemma full_testBit {N n : ℕ} (hN : 2 ≤ N) (hN25 : N + 1 < 2 ^ 25) :
    (fastPow2 (N + 1) - 4).testBit n = decide (2 ≤ n ∧ n ≤ N) := by
  rw [fastPow2_eq hN25]
  have hsum : 2 ^ (N + 1) - 4 = ∑ j ∈ Finset.range (max (N + 1) (n + 1)),
      (if 2 ≤ j ∧ j ≤ N then 1 else 0) * 2 ^ j := by
    have hsub : Finset.Ico 2 (N + 1) ⊆ Finset.range (max (N + 1) (n + 1)) := by
      intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
    have h1 : ∑ j ∈ Finset.range (max (N + 1) (n + 1)),
        (if 2 ≤ j ∧ j ≤ N then 1 else 0) * 2 ^ j =
        ∑ j ∈ Finset.Ico 2 (N + 1), 2 ^ j := by
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl; intro j hj
        simp only [Finset.mem_Ico] at hj
        have : 2 ≤ j ∧ j ≤ N := by omega
        simp [this]
      · intro j _ hjn
        simp only [Finset.mem_Ico] at hjn
        have : ¬ (2 ≤ j ∧ j ≤ N) := by omega
        simp [this]
    rw [h1]
    have hgeom := geom_sum_base (B := 2) (by omega) (N + 1)
    simp only [Nat.reduceSub, one_mul] at hgeom
    have hsplit : Finset.range (N + 1) = Finset.range 2 ∪ Finset.Ico 2 (N + 1) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 (N + 1)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj] at hgeom
    simp [Finset.sum_range_succ] at hgeom
    omega
  rw [hsum, Nat.testBit_eq_decide_div_mod_eq]
  have hdig := digit_extract (B := 2) (by omega) (max (N + 1) (n + 1))
    (fun j => if 2 ≤ j ∧ j ≤ N then 1 else 0)
    (fun j _ => by split_ifs <;> omega) n (by omega)
  rw [hdig]
  split_ifs with h <;> simp [h]

private lemma primeMaskWith_testBit {N : ℕ} {ps : List ℕ}
    (hN : 2 ≤ N) (hN25 : N + 1 < 2 ^ 25)
    (hps_ge : ∀ p ∈ ps, 2 ≤ p ∧ p * (N / p + 1) < 2 ^ 25)
    (hps_cover : ∀ q : ℕ, q.Prime → q * q ≤ N → q ∈ ps)
    {n : ℕ} (hn : n ≤ N) :
    (primeMaskWith N ps).testBit n = true ↔ n.Prime := by
  unfold primeMaskWith
  rw [Nat.testBit_and, Nat.testBit_xor, full_testBit hN hN25, buildCompMask_testBit]
  simp only [Nat.zero_testBit, Bool.false_or]
  by_cases hn2 : 2 ≤ n
  · have hdec : decide (2 ≤ n ∧ n ≤ N) = true := decide_eq_true ⟨hn2, hn⟩
    rw [hdec]
    simp only [Bool.true_and, Bool.true_xor, Bool.not_eq_true', List.any_eq_false]
    constructor
    · intro hno
      by_contra hnp
      have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmf_sq : n.minFac * n.minFac ≤ n := by
        simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hmf_mem : n.minFac ∈ ps := hps_cover n.minFac hmf_p (hmf_sq.trans hn)
      have hmf_ge2 : 2 ≤ n.minFac := hmf_p.two_le
      have hmf_bnd := (hps_ge n.minFac hmf_mem).2
      have htb : (multMask N n.minFac).testBit n = true :=
        (multMask_testBit (n := n) hmf_ge2 hmf_bnd).mpr ⟨n / n.minFac, ?_, ?_, ?_⟩
      · have := hno n.minFac hmf_mem
        rw [htb] at this; exact this rfl
      · have : n.minFac * 2 ≤ n.minFac * n.minFac := Nat.mul_le_mul_left _ hmf_ge2
        have : n.minFac * 2 ≤ n := this.trans hmf_sq
        exact (Nat.le_div_iff_mul_le hmf_p.pos).mpr (by linarith)
      · exact Nat.div_le_div_right hn
      · exact (Nat.div_mul_cancel hmf_dvd).symm
    · intro hp q hq
      have hq_info := hps_ge q hq
      intro htb
      obtain ⟨k, hk2, _, hnk⟩ := (multMask_testBit hq_info.1 hq_info.2).mp htb
      have hqdvd : q ∣ n := ⟨k, by linarith⟩
      rcases hp.eq_one_or_self_of_dvd q hqdvd with h1 | hself
      · omega
      · nlinarith
  · have hdec : decide (2 ≤ n ∧ n ≤ N) = false := decide_eq_false (by omega)
    rw [hdec]
    simp only [Bool.false_and, Bool.false_eq_true, false_iff]
    intro hp
    have := hp.two_le
    omega

private def primes1021 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]

private def isComp31 (q : ℕ) : Bool :=
  decide (q < 2) ||
  ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).any (fun p => decide (p < q) && decide (q % p = 0))

private lemma not_prime_of_isComp31 {q : ℕ} (h : isComp31 q = true) : ¬ q.Prime := by
  intro hp
  unfold isComp31 at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with hlt | ⟨p, hpmem, hlt, hmod⟩
  · have := hp.two_le; omega
  · have hp2 : 2 ≤ p := by
      have h : ∀ x ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), 2 ≤ x := by decide
      exact h p hpmem
    have hdvd : p ∣ q := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | hself <;> omega

private def checkCovSweep : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, q, [] => isComp31 q && checkCovSweep fuel (q + 1) []
  | fuel + 1, q, p :: ps =>
    if q == p then checkCovSweep fuel (q + 1) ps
    else isComp31 q && checkCovSweep fuel (q + 1) (p :: ps)

private lemma checkCovSweep_sound : ∀ (fuel q : ℕ) (ps : List ℕ),
    checkCovSweep fuel q ps = true →
    ∀ x, q ≤ x → x < q + fuel → x.Prime → x ∈ ps
  | 0, _, _, _, x, h1, h2, _ => by omega
  | fuel + 1, q, [], hchk, x, h1, h2, hxp => by
    unfold checkCovSweep at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hxq : x = q
    · subst hxq; exact absurd hxp (not_prime_of_isComp31 hchk.1)
    · exact checkCovSweep_sound fuel (q + 1) [] hchk.2 x (by omega) (by omega) hxp
  | fuel + 1, q, p :: ps, hchk, x, h1, h2, hxp => by
    unfold checkCovSweep at hchk
    by_cases hqp : (q == p) = true
    · rw [if_pos hqp] at hchk
      have heq : q = p := beq_iff_eq.mp hqp
      by_cases hxq : x = q
      · subst hxq; rw [heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (checkCovSweep_sound fuel (q + 1) ps hchk x (by omega) (by omega) hxp)
    · rw [if_neg hqp] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases hxq : x = q
      · subst hxq; exact absurd hxp (not_prime_of_isComp31 hchk.1)
      · exact checkCovSweep_sound fuel (q + 1) (p :: ps) hchk.2 x (by omega) (by omega) hxp


set_option maxRecDepth 8192 in
private lemma primes1021_ge : ∀ p ∈ primes1021, 2 ≤ p ∧ p * (1000000 / p + 1) < 2 ^ 25 := by decide

set_option maxRecDepth 8192 in
private lemma primes1021_cov : ∀ q < 1022, q.Prime → q ∈ primes1021 := by
  have h : checkCovSweep 1022 0 primes1021 = true := by decide
  intro q hq hp
  exact checkCovSweep_sound 1022 0 primes1021 h q (Nat.zero_le _) (by omega) hp

private def mask := primeMaskWith 1000000 primes1021

private theorem mask_spec (p : ℕ) (hp : p ≤ 1000000) :
    mask.testBit p = true ↔ p.Prime := by
  have hcov : ∀ q : ℕ, q.Prime → q * q ≤ 1000000 → q ∈ primes1021 := fun q hq hsq =>
    primes1021_cov q (by nlinarith) hq
  exact primeMaskWith_testBit (by decide) (by decide) primes1021_ge hcov hp

-- In the t-th intersection, bit p tests both p - 6t and p - 12t.
private def pairs (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 =>
    ((m <<< (6 * (t + 1))) &&& (m <<< (12 * (t + 1)))) ||| pairs m t

private theorem pairs_sound (m p b : ℕ) (h : (pairs m b).testBit p = true) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ b ∧ m.testBit (p - 6*t) = true ∧ m.testBit (p - 12*t) = true := by
  induction b with
  | zero => simp [pairs] at h
  | succ b ih =>
    rw [pairs, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true] at h
      exact ⟨b+1, by omega, le_rfl, h.1.2, h.2.2⟩
    · obtain ⟨t, ht, hb, hp, hq⟩ := ih h
      exact ⟨t, ht, by omega, hp, hq⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem covered :
    ((mask &&& pairs mask 245) >>> 9593) = (mask >>> 9593) := by
  decide +kernel

/-- All prime endpoints in the finite interval admit a common difference
divisible by six and no larger than 1470. -/
theorem finite_interval (p : ℕ) (hp : p.Prime) (lo : 9593 ≤ p) (hi : p ≤ 1000000) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 245 ∧ (p - 6*t).Prime ∧ (p - 12*t).Prime := by
  have h := congrArg (fun m : ℕ => m.testBit (p - 9593)) covered
  simp only [Nat.testBit_shiftRight, Nat.add_sub_of_le lo, Nat.testBit_and,
    (mask_spec p hi).mpr hp, Bool.true_and] at h
  obtain ⟨t, ht, hb, hq, hr⟩ := pairs_sound mask p 245 h
  exact ⟨t, ht, hb, (mask_spec _ (by omega)).mp hq, (mask_spec _ (by omega)).mp hr⟩

private theorem progression (p d : ℕ) (hp : p.Prime) (hd : 0 < d)
    (hlt : 2*d < p) (hq : (p-d).Prime) (hr : (p-2*d).Prime) : HasAP p 3 := by
  refine ⟨d, Finset.mem_range.mpr (by omega), hd, ?_⟩
  intro j hj
  interval_cases j
  · simpa using And.intro hp.pos hp
  · simpa using And.intro (show d < p by omega) hq
  · exact ⟨hlt, hr⟩

private theorem residues (p : ℕ) (hp : p.Prime) (h : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ 2 ∣ p := fun d => by
    rcases hp.eq_one_or_self_of_dvd 2 d with e | e <;> omega
  have h3 : ¬ 3 ∣ p := fun d => by
    rcases hp.eq_one_or_self_of_dvd 3 d with e | e <;> omega
  omega

/-- On the residual set the requested large step is necessary too.
Indeed the three primes are greater than three unless the progression
starts at three, which the midpoint assumption excludes. -/
theorem large_step (p : ℕ) (hp : p.Prime) (lo : 1000000 < p)
    (hmid : ¬ ((p + 3) / 2).Prime)
    (hno : ∀ t : ℕ, 1 ≤ t → t ≤ 245 → ¬ ((p - 6*t).Prime ∧ (p - 12*t).Prime))
    (h : HasAP p 3) :
    ∃ t : ℕ, 245 < t ∧ 12*t < p ∧ (p - 6*t).Prime ∧ (p - 12*t).Prime := by
  obtain ⟨d, _, hd, terms⟩ := h
  obtain ⟨_, hq⟩ := terms 1 (by decide)
  rw [one_mul] at hq
  obtain ⟨hbound, hr⟩ := terms 2 (by decide)
  have p6 := residues p hp (by omega)
  have q6 := residues _ hq (by omega)
  have r3 : 3 < p - 2*d := by
    have := hr.two_le
    by_contra e
    have hm : (p + 3) / 2 = p - d := by omega
    exact hmid (hm.symm ▸ hq)
  have r6 := residues _ hr r3
  have eq : d = 6 * (d/6) := by omega
  let t := d/6
  have hq' : (p - 6*t).Prime := by rwa [show 6*t = d from eq.symm]
  have hr' : (p - 12*t).Prime := by rwa [show 12*t = 2*d by dsimp [t]; omega]
  have ht : 245 < t := by
    by_contra! hle
    exact hno t (by dsimp [t]; omega) hle ⟨hq', hr'⟩
  exact ⟨t, ht, by dsimp [t]; omega, hq', hr'⟩

/-- Remaining endpoints congruent to 1 modulo 6. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 1000000 < p → p % 6 = 1 → ¬ ((p + 3) / 2).Prime →
    (∀ t : ℕ, 1 ≤ t → t ≤ 245 → ¬ ((p - 6*t).Prime ∧ (p - 12*t).Prime)) →
    ∃ t : ℕ, 245 < t ∧ 12*t < p ∧ (p - 6*t).Prime ∧ (p - 12*t).Prime

/-- Remaining endpoints congruent to 5 modulo 6. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1000000 < p → p % 6 = 5 → ¬ ((p + 3) / 2).Prime →
    (∀ t : ℕ, 1 ≤ t → t ≤ 245 → ¬ ((p - 6*t).Prime ∧ (p - 12*t).Prime)) →
    ∃ t : ℕ, 245 < t ∧ 12*t < p ∧ (p - 6*t).Prime ∧ (p - 12*t).Prime

theorem main : H1 → H2 → OMA.R_oeis_a373888_R1.H2 := by
  intro h₁ h₂ n hn
  let p := Nat.nth Nat.Prime (n - 1)
  have hp : p.Prime := Nat.prime_nth_prime _
  have lo : 9593 ≤ p := by
    have : n - 1 + 2 ≤ p := Nat.add_two_le_nth_prime _
    omega
  unfold a
  apply Nat.le_findGreatest (show 3 ≤ p by omega)
  change HasAP p 3
  by_cases hi : p ≤ 1000000
  · obtain ⟨t, ht, hb, hq, hr⟩ := finite_interval p hp lo hi
    exact progression p (6*t) hp (by omega) (by omega) hq (by rwa [show 2*(6*t) = 12*t by omega])
  have pr := residues p hp (by omega)
  by_cases hq : ((p + 3) / 2).Prime
  · refine progression p ((p - 3) / 2) hp (by omega) (by omega) ?_ ?_
    · rwa [show p - (p - 3) / 2 = (p + 3) / 2 by omega]
    · rw [show p - 2*((p - 3) / 2) = 3 by omega]
      exact Nat.prime_three
  by_cases h : ∃ t : ℕ, 1 ≤ t ∧ t ≤ 245 ∧ (p - 6*t).Prime ∧ (p - 12*t).Prime
  · obtain ⟨t, ht, hb, hq, hr⟩ := h
    exact progression p (6*t) hp (by omega) (by omega) hq (by rwa [show 2*(6*t) = 12*t by omega])
  have hno : ∀ t : ℕ, 1 ≤ t → t ≤ 245 → ¬ ((p - 6*t).Prime ∧ (p - 12*t).Prime) :=
    fun t ht hb hh => h ⟨t, ht, hb, hh⟩
  have hlarge := Nat.lt_of_not_ge hi
  obtain ⟨t, ht, hb, hq, hr⟩ := pr.elim
      (fun e => h₁ p hp hlarge e hq hno) (fun e => h₂ p hp hlarge e hq hno)
  exact progression p (6*t) hp (by omega) (by omega) hq (by rwa [show 2*(6*t) = 12*t by omega])

end OMA.R_oeis_a373888_R1_H2_R1
