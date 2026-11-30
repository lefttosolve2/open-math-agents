import OMAReductions.R_OeisA111114_conjecture_R1

/-!
# Proof of step `OeisA111114.conjecture.R1.H1`

Credit: @Heroic297

We prove `H1` using the single witness `n = 41112` (which satisfies `N ≤ 41112 ≤ 200000`
for every `N ≤ 40000`). Specifically:
* `Nat.primeCounting 41112 = 4300` and `41113.Prime`, so `Nat.primeCounting 41113 = 4301`.
* `Nat.count Nat.Prime 494500 ≤ 41111`, so `494500 ≤ Nat.nth Nat.Prime 41111`,
  hence `OeisA111114.a 41112 ≥ 494500 / 4300 = 115`.
* `41113 ≤ Nat.count Nat.Prime 494615`, so `Nat.nth Nat.Prime 41112 < 494615`,
  hence `OeisA111114.a 41113 ≤ 494614 / 4301 = 114`.

The prime bitmask up to `494614` is constructed via geometric-series multiple masks for
the 126 primes `≤ 701`, and exact prime counts are extracted in 19 steps via SWAR popcount
in the Lean kernel.
-/

namespace OeisA111114H1

open Finset

private theorem sum_base_lt {b : ℕ} (hb : 0 < b) (c : ℕ → ℕ) :
    ∀ N : ℕ, (∀ m < N, c m < b) → ∑ m ∈ Finset.range N, c m * b ^ m < b ^ N
  | 0, _ => by simp
  | N + 1, hc => by
    rw [Finset.sum_range_succ, pow_succ']
    have h1 := sum_base_lt hb c N (fun m hm => hc m (Nat.lt_succ_of_lt hm))
    have h2 : c N + 1 ≤ b := hc N (Nat.lt_succ_self N)
    have h3 : (c N + 1) * b ^ N ≤ b * b ^ N := Nat.mul_le_mul_right _ h2
    linarith

private theorem base_digit_extract {b N n : ℕ} (hb : 0 < b) (hn : n < N)
    (c : ℕ → ℕ) (hc : ∀ m < N, c m < b) :
    ((∑ m ∈ Finset.range N, c m * b ^ m) / b ^ n) % b = c n := by
  have hsplit1 :
      ∑ m ∈ Finset.range N, c m * b ^ m =
        (∑ m ∈ Finset.range (n + 1), c m * b ^ m) +
        ∑ m ∈ Finset.Ico (n + 1) N, c m * b ^ m := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
        Finset.sum_Ico_consecutive (f := fun m => c m * b ^ m) (Nat.zero_le _) hn]
  have hlow : ∑ m ∈ Finset.range n, c m * b ^ m < b ^ n :=
    sum_base_lt hb c n (fun m hm => hc m (hm.trans hn))
  have hhigh_div : b ^ (n + 1) ∣ ∑ m ∈ Finset.Ico (n + 1) N, c m * b ^ m := by
    apply Finset.dvd_sum
    intro m hm
    have hle : n + 1 ≤ m := (Finset.mem_Ico.mp hm).1
    exact dvd_mul_of_dvd_right (pow_dvd_pow b hle) (c m)
  obtain ⟨Q, hQ⟩ := hhigh_div
  have htotal :
      ∑ m ∈ Finset.range N, c m * b ^ m =
        (∑ m ∈ Finset.range n, c m * b ^ m) + b ^ n * (c n + b * Q) := by
    rw [hsplit1, Finset.sum_range_succ, hQ, pow_succ]
    ring
  have hbn_pos : 0 < b ^ n := pow_pos hb n
  rw [htotal, Nat.add_mul_div_left _ _ hbn_pos, Nat.div_eq_of_lt hlow, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc n hn)]

private theorem testBit_mod_two_pow (a w r : ℕ) (hr : r < w) :
    (a % 2 ^ w).testBit r = a.testBit r := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and]

private theorem testBit_sum_mul_pow (w N : ℕ) (hw : 0 < w) (c : ℕ → ℕ)
    (hc : ∀ i < N, c i < 2 ^ w) (t : ℕ) :
    (∑ i ∈ Finset.range N, c i * (2 ^ w) ^ i).testBit t =
      if t / w < N then (c (t / w)).testBit (t % w) else false := by
  set S := ∑ i ∈ Finset.range N, c i * (2 ^ w) ^ i
  set q := t / w
  set r := t % w
  have ht : w * q + r = t := Nat.div_add_mod t w
  have hr : r < w := Nat.mod_lt t hw
  split_ifs with hq
  · have hdig : (S / (2 ^ w) ^ q) % (2 ^ w) = c q :=
      base_digit_extract (pow_pos (by decide : 0 < 2) w) hq c hc
    have hshift : S.testBit t = (S / (2 ^ w) ^ q).testBit r := by
      rw [← ht, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          pow_add, pow_mul, Nat.div_div_eq_div_mul]
    rw [hshift, ← testBit_mod_two_pow (S / (2 ^ w) ^ q) w r hr, hdig]
  · have hlt : S < (2 ^ w) ^ N := sum_base_lt (pow_pos (by decide : 0 < 2) w) c N hc
    have hNq : N ≤ q := Nat.not_lt.mp hq
    have hpow : (2 ^ w) ^ N ≤ 2 ^ t := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      calc w * N ≤ w * q := Nat.mul_le_mul_left w hNq
        _ ≤ w * q + r := Nat.le_add_right _ _
        _ = t := ht
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hpow)

private theorem geom_sum_mul (b : ℕ) (hb : 1 ≤ b) :
    ∀ N : ℕ, (b - 1) * (∑ i ∈ Finset.range N, b ^ i) + 1 = b ^ N
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    have ih := geom_sum_mul b hb N
    have hstep : (b - 1) * b ^ N + b ^ N = b * b ^ N := by
      have : (b - 1 + 1) * b ^ N = b * b ^ N := by rw [Nat.sub_add_cancel hb]
      linarith
    linarith

private theorem geom_sum_Ico_mul (b a : ℕ) (hb : 1 ≤ b) :
    ∀ n : ℕ, a ≤ n → (b - 1) * (∑ i ∈ Finset.Ico a n, b ^ i) + b ^ a = b ^ n := by
  intro n han
  induction n, han using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, mul_add, pow_succ']
    have hstep : (b - 1) * b ^ k + b ^ k = b * b ^ k := by
      have : (b - 1 + 1) * b ^ k = b * b ^ k := by rw [Nat.sub_add_cancel hb]
      linarith
    linarith

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701]

private def hasDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then false
    else if n % d == 0 then true
    else hasDivFrom n fuel (d + 1)

private theorem hasDivFrom_true (n : ℕ) :
    ∀ fuel d, hasDivFrom n fuel d = true → ∃ k, d ≤ k ∧ k * k ≤ n ∧ k ∣ n
  | 0, _, h => by simp [hasDivFrom] at h
  | fuel + 1, d, h => by
    unfold hasDivFrom at h
    by_cases h1 : n < d * d
    · rw [if_pos h1] at h; exact absurd h (by decide)
    · rw [if_neg h1] at h
      by_cases h2 : (n % d == 0) = true
      · rw [if_pos h2] at h
        exact ⟨d, le_rfl, Nat.not_lt.mp h1, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)⟩
      · rw [if_neg h2] at h
        obtain ⟨k, hk1, hk2, hk3⟩ := hasDivFrom_true n fuel (d + 1) h
        exact ⟨k, by omega, hk2, hk3⟩

private theorem hasDivFrom_false (n : ℕ) :
    ∀ fuel d, hasDivFrom n fuel d = false →
      ∀ k, d ≤ k → k < d + fuel → k * k ≤ n → ¬ (k ∣ n)
  | 0, d, _, k, hk1, hk2, _, _ => by omega
  | fuel + 1, d, h, k, hk1, hk2, hkk, hdvd => by
    unfold hasDivFrom at h
    by_cases h1 : n < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · rw [if_neg h1] at h
      by_cases h2 : (n % d == 0) = true
      · rw [if_pos h2] at h; exact absurd h (by decide)
      · rw [if_neg h2] at h
        rcases eq_or_lt_of_le hk1 with rfl | hlt
        · exact h2 (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
        · exact hasDivFrom_false n fuel (d + 1) h k hlt (by omega) hkk hdvd

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false else !hasDivFrom n n 2

private theorem isPrimeFast_iff (n : ℕ) : isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  split_ifs with h2
  · constructor
    · intro h; exact absurd h (by decide)
    · intro hpr; have := hpr.two_le; omega
  · rw [Bool.not_eq_true']
    constructor
    · intro hf
      by_contra hnp
      set p := n.minFac
      have hp_pr : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hpp : p * p ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
      have hp_ge2 : 2 ≤ p := hp_pr.two_le
      have hp_lt : p < 2 + n := by
        have : p ≤ n := Nat.le_of_dvd (by omega) hp_dvd
        omega
      exact hasDivFrom_false n n 2 hf p hp_ge2 hp_lt hpp hp_dvd
    · intro hpr
      cases h : hasDivFrom n n 2
      · rfl
      · obtain ⟨k, hk2, hkk, hdvd⟩ := hasDivFrom_true n n 2 h
        rcases hpr.eq_one_or_self_of_dvd k hdvd with rfl | rfl
        · omega
        · nlinarith

private theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  have h : smallPrimes.all isPrimeFast = true := by decide +kernel
  intro p hp
  exact (isPrimeFast_iff p).mp (List.all_eq_true.mp h p hp)

private theorem prime_mem_smallPrimes : ∀ p ≤ 703, p.Prime → p ∈ smallPrimes := by
  have h : (List.range 704).all (fun p => !isPrimeFast p || smallPrimes.contains p) = true := by
    decide +kernel
  intro p hp hpr
  have h1 := List.all_eq_true.mp h p (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h1
  rcases h1 with hnot | hmem
  · have := (isPrimeFast_iff p).mpr hpr
    rw [hnot] at this
    exact absurd this (by decide)
  · exact hmem

private def maskP (N p : ℕ) : ℕ :=
  if p * p ≤ N then (2 ^ (p * (N / p + 1)) - 2 ^ (p * p)) / (2 ^ p - 1) else 0

private theorem maskP_eq_sum (N p : ℕ) (hp : 2 ≤ p) :
    maskP N p = ∑ i ∈ Finset.range (N / p + 1), (if p ≤ i then 1 else 0) * (2 ^ p) ^ i := by
  unfold maskP
  split_ifs with hpp
  · have hle : p ≤ N / p + 1 := by
      have : p * p ≤ p * (N / p + 1) := lt_of_le_of_lt hpp (Nat.lt_mul_div_succ N (by omega)) |>.le
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hsum :
        (∑ i ∈ Finset.range (N / p + 1), (if p ≤ i then 1 else 0) * (2 ^ p) ^ i) =
        ∑ i ∈ Finset.Ico p (N / p + 1), (2 ^ p) ^ i := by
      rw [← Nat.Ico_zero_eq_range,
          ← Finset.sum_Ico_consecutive (f := fun i => (if p ≤ i then 1 else 0) * (2 ^ p) ^ i)
            (Nat.zero_le p) hle]
      have hzero :
          ∑ i ∈ Finset.Ico 0 p, (if p ≤ i then 1 else 0) * (2 ^ p) ^ i = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        have : ¬ p ≤ i := Nat.not_le.mpr (Finset.mem_Ico.mp hi).2
        simp [this]
      rw [hzero, zero_add]
      apply Finset.sum_congr rfl; intro i hi
      have : p ≤ i := (Finset.mem_Ico.mp hi).1
      simp [this]
    rw [hsum]
    have hb : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
    have hpos : 0 < 2 ^ p - 1 := by
      have : 2 ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    have hmul := geom_sum_Ico_mul (2 ^ p) p hb (N / p + 1) hle
    have hpow1 : (2 ^ p) ^ p = 2 ^ (p * p) := (pow_mul 2 p p).symm
    have hpow2 : (2 ^ p) ^ (N / p + 1) = 2 ^ (p * (N / p + 1)) := (pow_mul 2 p (N / p + 1)).symm
    rw [hpow1, hpow2] at hmul
    have hsub : (2 ^ p - 1) * (∑ i ∈ Finset.Ico p (N / p + 1), (2 ^ p) ^ i) =
        2 ^ (p * (N / p + 1)) - 2 ^ (p * p) := by omega
    rw [← hsub, Nat.mul_div_cancel_left _ hpos]
  · symm
    apply Finset.sum_eq_zero; intro i hi
    have hi_lt : i < N / p + 1 := Finset.mem_range.mp hi
    have hnot : ¬ p ≤ i := by
      intro hpi
      have : p * p ≤ p * (N / p) := Nat.mul_le_mul_left p (by omega)
      have : p * (N / p) ≤ N := Nat.mul_div_le N p
      omega
    simp [hnot]

private theorem maskP_testBit (N p t : ℕ) (hp : 2 ≤ p) (ht : t ≤ N) :
    (maskP N p).testBit t = true ↔ p * p ≤ t ∧ p ∣ t := by
  rw [maskP_eq_sum N p hp]
  have hc : ∀ i < N / p + 1, (if p ≤ i then 1 else 0) < 2 ^ p := by
    intro i _
    have : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    split_ifs <;> omega
  rw [testBit_sum_mul_pow p (N / p + 1) (by omega) _ hc t]
  have hq : t / p < N / p + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right ht)
  rw [if_pos hq]
  split_ifs with hpi
  · constructor
    · intro h1
      have hr0 : t % p = 0 := by
        cases hr : t % p with
        | zero => rfl
        | succ k =>
          rw [hr] at h1
          have : (1 : ℕ).testBit (k + 1) = false := by
            exact Nat.testBit_lt_two_pow (by
              have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
              omega)
          rw [this] at h1
          exact absurd h1 (by decide)
      refine ⟨?_, Nat.dvd_of_mod_eq_zero hr0⟩
      calc p * p ≤ p * (t / p) := Nat.mul_le_mul_left p hpi
        _ ≤ t := Nat.mul_div_le t p
    · rintro ⟨_, hdvd⟩
      rw [Nat.mod_eq_zero_of_dvd hdvd]
      decide
  · constructor
    · intro h; simp at h
    · rintro ⟨hpp, _⟩
      exfalso
      apply hpi
      have : p * p ≤ p * (t / p) + t % p := by rwa [Nat.div_add_mod]
      have hmod : t % p < p := Nat.mod_lt t (by omega)
      nlinarith

private def compMaskAux (N : ℕ) : List ℕ → ℕ
  | [] => 3
  | p :: ps => compMaskAux N ps ||| maskP N p

private theorem compMaskAux_testBit (N : ℕ) :
    ∀ (ps : List ℕ), (∀ p ∈ ps, 2 ≤ p) →
      ∀ t ≤ N, (compMaskAux N ps).testBit t = true ↔
        t ≤ 1 ∨ ∃ p ∈ ps, p * p ≤ t ∧ p ∣ t
  | [], _, t, _ => by
    simp only [compMaskAux, List.not_mem_nil, false_and, exists_false, or_false]
    rcases lt_or_ge t 2 with ht | ht
    · interval_cases t <;> decide
    · constructor
      · intro h
        have hlt : (3 : ℕ) < 2 ^ t := by
          have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
          omega
        rw [Nat.testBit_lt_two_pow hlt] at h
        exact absurd h (by decide)
      · omega
  | p :: ps, hps, t, ht => by
    simp only [compMaskAux, Nat.testBit_lor, Bool.or_eq_true, List.mem_cons]
    have hp : 2 ≤ p := hps p (List.mem_cons_self ..)
    have ih := compMaskAux_testBit N ps (fun q hq => hps q (List.mem_cons_of_mem p hq)) t ht
    rw [ih, maskP_testBit N p t hp ht]
    constructor
    · rintro (h | h)
      · rcases h with h1 | ⟨q, hq, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨q, Or.inr hq, h2⟩
      · exact Or.inr ⟨p, Or.inl rfl, h⟩
    · rintro (h1 | ⟨q, rfl | hq, h2⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h2
      · exact Or.inl (Or.inr ⟨q, hq, h2⟩)

private def primeMask : ℕ :=
  (2 ^ 494615 - 1) ^^^ (compMaskAux 494614 smallPrimes &&& (2 ^ 494615 - 1))

private theorem primeMask_testBit (t : ℕ) (ht : t < 494615) :
    primeMask.testBit t = true ↔ t.Prime := by
  unfold primeMask
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      decide_eq_true ht, Bool.and_true, Bool.true_xor]
  have hps : ∀ p ∈ smallPrimes, 2 ≤ p := fun p hp => (smallPrimes_prime p hp).two_le
  have hcomp := compMaskAux_testBit 494614 smallPrimes hps t (by omega)
  have hiff : ((compMaskAux 494614 smallPrimes).testBit t = false) ↔
      ¬ ((compMaskAux 494614 smallPrimes).testBit t = true) := by
    cases (compMaskAux 494614 smallPrimes).testBit t <;> decide
  rw [Bool.not_eq_true', hiff, hcomp]
  constructor
  · intro hnot
    by_contra hnp
    apply hnot
    rcases lt_or_ge t 2 with ht2 | ht2
    · exact Or.inl (by omega)
    · right
      set p := t.minFac
      have hp_pr : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ t := Nat.minFac_dvd t
      have hpp : p * p ≤ t := by
        have hsq := Nat.minFac_sq_le_self (by omega) hnp
        simpa [sq] using hsq
      have hp703 : p ≤ 703 := by nlinarith
      exact ⟨p, prime_mem_smallPrimes p hp703 hp_pr, hpp, hp_dvd⟩
  · intro hpr hbad
    rcases hbad with ht1 | ⟨p, hp, hpp, hdvd⟩
    · have := hpr.two_le; omega
    · have hp_pr := smallPrimes_prime p hp
      rcases hpr.eq_one_or_self_of_dvd p hdvd with rfl | rfl
      · exact hp_pr.ne_one rfl
      · have := hp_pr.two_le; nlinarith

private def swarMask (W w : ℕ) : ℕ :=
  ((2 ^ W - 1) / (2 ^ (2 * w) - 1)) * (2 ^ w - 1)

private def swarPop (W : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j + 1, x =>
    let x' := swarPop W j x
    let w := 2 ^ j
    let m := swarMask W w
    (x' &&& m) + ((x' >>> w) &&& m)

private def blockCount (x j i : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (2 ^ j), if x.testBit (i * 2 ^ j + t) then 1 else 0

private theorem blockCount_le (x j i : ℕ) : blockCount x j i ≤ 2 ^ j := by
  unfold blockCount
  calc
    (∑ t ∈ Finset.range (2 ^ j), if x.testBit (i * 2 ^ j + t) then 1 else 0)
      ≤ ∑ _t ∈ Finset.range (2 ^ j), 1 := by
        apply Finset.sum_le_sum; intro t _; split_ifs <;> omega
    _ = 2 ^ j := by simp

private theorem blockCount_succ (x j i : ℕ) :
    blockCount x (j + 1) i = blockCount x j (2 * i) + blockCount x j (2 * i + 1) := by
  unfold blockCount
  have hlen : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [pow_succ]; omega
  rw [hlen, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl; intro t _
    have : i * (2 ^ j + 2 ^ j) + t = 2 * i * 2 ^ j + t := by ring
    rw [this]
  · apply Finset.sum_congr rfl; intro t _
    have : i * (2 ^ j + 2 ^ j) + (2 ^ j + t) = (2 * i + 1) * 2 ^ j + t := by ring
    rw [this]

private theorem swarMask_eq_sum (k j : ℕ) (hjk : j < k) :
    swarMask (2 ^ k) (2 ^ j) =
      ∑ i ∈ Finset.range (2 ^ (k - (j + 1))), (2 ^ (2 ^ j) - 1) * (2 ^ (2 * 2 ^ j)) ^ i := by
  unfold swarMask
  set w := 2 ^ j
  set M := 2 ^ (k - (j + 1))
  have hmul_exp : 2 * w * M = 2 ^ k := by
    have : 2 * w = 2 ^ (j + 1) := by rw [pow_succ']
    rw [this, ← pow_add, Nat.add_sub_of_le hjk]
  have hpos : 0 < 2 ^ (2 * w) - 1 := by
    have : 2 ≤ 2 ^ (2 * w) := by
      have hw : 1 ≤ 2 * w := by have := Nat.one_le_pow j 2 (by decide); omega
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    omega
  have hgeom := geom_sum_mul (2 ^ (2 * w)) (Nat.one_le_pow _ 2 (by decide)) M
  have hpow : (2 ^ (2 * w)) ^ M = 2 ^ (2 ^ k) := by rw [← pow_mul, hmul_exp]
  rw [hpow] at hgeom
  have hsub : (2 ^ (2 * w) - 1) * (∑ i ∈ Finset.range M, (2 ^ (2 * w)) ^ i) = 2 ^ (2 ^ k) - 1 := by
    omega
  rw [← hsub, Nat.mul_div_cancel_left _ hpos, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  ring

private theorem swarMask_testBit (k j t : ℕ) (hjk : j < k) :
    (swarMask (2 ^ k) (2 ^ j)).testBit t =
      decide (t / (2 * 2 ^ j) < 2 ^ (k - (j + 1)) ∧ t % (2 * 2 ^ j) < 2 ^ j) := by
  rw [swarMask_eq_sum k j hjk]
  set w := 2 ^ j
  set M := 2 ^ (k - (j + 1))
  have hw : 0 < w := pow_pos (by decide : 0 < 2) j
  have hc : ∀ i < M, 2 ^ w - 1 < 2 ^ (2 * w) := by
    intro i _
    have h1 : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have h2 : 1 ≤ 2 ^ w := Nat.one_le_pow w 2 (by decide)
    omega
  rw [testBit_sum_mul_pow (2 * w) M (by omega) _ hc t]
  split_ifs with hq
  · rw [Nat.testBit_two_pow_sub_one]
    simp [hq, w, M]
  · simp [hq, w, M]

private theorem swarPop_eq (k : ℕ) (x : ℕ) (hx : x < 2 ^ (2 ^ k)) :
    ∀ j ≤ k,
      swarPop (2 ^ k) j x =
        ∑ i ∈ Finset.range (2 ^ (k - j)), blockCount x j i * (2 ^ (2 ^ j)) ^ i
  | 0, _ => by
    simp only [swarPop, Nat.sub_zero, pow_zero, pow_one]
    apply Nat.eq_of_testBit_eq
    intro t
    have hc : ∀ i < 2 ^ k, blockCount x 0 i < 2 ^ 1 := by
      intro i _; have := blockCount_le x 0 i; simp at this; omega
    have htb := testBit_sum_mul_pow 1 (2 ^ k) (by decide) (blockCount x 0) hc t
    simp only [pow_one, Nat.div_one, Nat.mod_one] at htb
    rw [htb]
    split_ifs with ht
    · unfold blockCount; simp only [pow_zero, mul_one, Finset.range_one, Finset.sum_singleton, add_zero]
      cases x.testBit t <;> decide
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.not_lt.mp ht)))
  | j + 1, hjk => by
    have hjlt : j < k := hjk
    have ih := swarPop_eq k x hx j (Nat.le_of_lt hjlt)
    simp only [swarPop]
    set x' := swarPop (2 ^ k) j x
    set w := 2 ^ j
    set M := 2 ^ (k - (j + 1))
    set m := swarMask (2 ^ k) w
    have hw : 0 < w := pow_pos (by decide : 0 < 2) j
    have h2M : 2 ^ (k - j) = 2 * M := by
      have hexp : k - j = (k - (j + 1)) + 1 := by omega
      rw [hexp, pow_succ']
    have hc_lt : ∀ r < 2 * M, blockCount x j r < 2 ^ w := fun r _ =>
      lt_of_le_of_lt (blockCount_le x j r) (Nat.lt_two_pow_self)
    have hc2_lt : ∀ i < M, blockCount x j (2 * i) < 2 ^ (2 * w) := fun i hi =>
      lt_of_lt_of_le (hc_lt (2 * i) (by omega)) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hc21_lt : ∀ i < M, blockCount x j (2 * i + 1) < 2 ^ (2 * w) := fun i hi =>
      lt_of_lt_of_le (hc_lt (2 * i + 1) (by omega)) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    set E := ∑ i ∈ Finset.range M, blockCount x j (2 * i) * (2 ^ (2 * w)) ^ i
    set O := ∑ i ∈ Finset.range M, blockCount x j (2 * i + 1) * (2 ^ (2 * w)) ^ i
    have hx'_tb : ∀ t, x'.testBit t =
        if t / w < 2 * M then (blockCount x j (t / w)).testBit (t % w) else false := by
      intro t
      rw [ih, h2M]
      exact testBit_sum_mul_pow w (2 * M) hw (blockCount x j) hc_lt t
    have hm_tb : ∀ t, m.testBit t = decide (t / (2 * w) < M ∧ t % (2 * w) < w) :=
      fun t => swarMask_testBit k j t hjlt
    have hE : x' &&& m = E := by
      apply Nat.eq_of_testBit_eq
      intro t
      rw [Nat.testBit_and, hx'_tb t, hm_tb t,
          testBit_sum_mul_pow (2 * w) M (by omega) _ hc2_lt t]
      by_cases hq : t / (2 * w) < M
      · by_cases hr : t % (2 * w) < w
        · have hdiv : t / w = 2 * (t / (2 * w)) := by
            have h1 := Nat.div_add_mod t (2 * w)
            have ht_eq : t = w * (2 * (t / (2 * w))) + t % (2 * w) := by linarith
            conv_lhs => rw [ht_eq]
            rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hr, add_zero]
          have hmod : t % w = t % (2 * w) := by
            have h1 := Nat.div_add_mod t (2 * w)
            have ht_eq : t = w * (2 * (t / (2 * w))) + t % (2 * w) := by linarith
            conv_lhs => rw [ht_eq]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
          have htw : t / w < 2 * M := by omega
          rw [if_pos htw, if_pos hq, hdiv, hmod, decide_eq_true ⟨hq, hr⟩, Bool.and_true]
        · have hlt_c : blockCount x j (2 * (t / (2 * w))) < 2 ^ (t % (2 * w)) :=
            lt_of_lt_of_le (hc_lt _ (by omega))
              (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.not_lt.mp hr))
          rw [if_pos hq, Nat.testBit_lt_two_pow hlt_c, decide_eq_false (fun h => hr h.2), Bool.and_false]
      · rw [if_neg hq, decide_eq_false (fun h => hq h.1), Bool.and_false]
    have hO : (x' >>> w) &&& m = O := by
      apply Nat.eq_of_testBit_eq
      intro t
      rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm, hx'_tb (t + w),
          hm_tb t,
          testBit_sum_mul_pow (2 * w) M (by omega) _ hc21_lt t]
      by_cases hq : t / (2 * w) < M
      · by_cases hr : t % (2 * w) < w
        · have hdiv : (t + w) / w = 2 * (t / (2 * w)) + 1 := by
            have h1 := Nat.div_add_mod t (2 * w)
            have ht_eq : t + w = w * (2 * (t / (2 * w)) + 1) + t % (2 * w) := by linarith
            conv_lhs => rw [ht_eq]
            rw [Nat.mul_add_div hw, Nat.div_eq_of_lt hr, add_zero]
          have hmod : (t + w) % w = t % (2 * w) := by
            have h1 := Nat.div_add_mod t (2 * w)
            have ht_eq : t + w = w * (2 * (t / (2 * w)) + 1) + t % (2 * w) := by linarith
            conv_lhs => rw [ht_eq]
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
          have htw : (t + w) / w < 2 * M := by omega
          rw [if_pos htw, if_pos hq, hdiv, hmod, decide_eq_true ⟨hq, hr⟩, Bool.and_true]
        · have hlt_c : blockCount x j (2 * (t / (2 * w)) + 1) < 2 ^ (t % (2 * w)) :=
            lt_of_lt_of_le (hc_lt _ (by omega))
              (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.not_lt.mp hr))
          rw [if_pos hq, Nat.testBit_lt_two_pow hlt_c, decide_eq_false (fun h => hr h.2), Bool.and_false]
      · rw [if_neg hq, decide_eq_false (fun h => hq h.1), Bool.and_false]
    rw [hE, hO, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← add_mul, ← blockCount_succ, pow_succ']

private theorem swarPop_full (k : ℕ) (x : ℕ) (hx : x < 2 ^ (2 ^ k)) :
    swarPop (2 ^ k) k x = ∑ t ∈ Finset.range (2 ^ k), if x.testBit t then 1 else 0 := by
  have h := swarPop_eq k x hx k le_rfl
  simp only [Nat.sub_self, pow_zero, Finset.range_one, Finset.sum_singleton, mul_one,
             blockCount, zero_mul, zero_add] at h
  exact h

private theorem count_primes_eq_swarPop (M : ℕ) (hM : M ≤ 494615) :
    Nat.count Nat.Prime M = swarPop 524288 19 (primeMask &&& (2 ^ M - 1)) := by
  have hlt : primeMask &&& (2 ^ M - 1) < 2 ^ (2 ^ 19) := by
    have h1 : primeMask &&& (2 ^ M - 1) < 2 ^ M :=
      lt_of_le_of_lt Nat.and_le_right (by have := Nat.one_le_pow M 2 (by decide); omega)
    have h2 : 2 ^ M ≤ 2 ^ (2 ^ 19) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact lt_of_lt_of_le h1 h2
  have hpop := swarPop_full 19 (primeMask &&& (2 ^ M - 1)) hlt
  have hW : (524288 : ℕ) = 2 ^ 19 := by decide
  rw [hW, hpop, Nat.count_eq_card_filter_range, Finset.card_filter]
  have hle : M ≤ 2 ^ 19 := by omega
  rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive
        (f := fun t => if (primeMask &&& (2 ^ M - 1)).testBit t then 1 else 0)
        (Nat.zero_le M) hle]
  have hzero :
      ∑ t ∈ Finset.Ico M (2 ^ 19),
        (if (primeMask &&& (2 ^ M - 1)).testBit t then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero; intro t ht
    have hMt : M ≤ t := (Finset.mem_Ico.mp ht).1
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false (Nat.not_lt.mpr hMt),
        Bool.and_false]
    rfl
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl; intro t ht
  have htM : t < M := (Finset.mem_Ico.mp ht).2
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true htM, Bool.and_true]
  by_cases hpr : t.Prime
  · have htb : primeMask.testBit t = true := (primeMask_testBit t (by omega)).mpr hpr
    simp [hpr, htb]
  · have htb : primeMask.testBit t = false := by
      cases h : primeMask.testBit t
      · rfl
      · exact absurd ((primeMask_testBit t (by omega)).mp h) hpr
    simp [hpr, htb]

private def checkAll : Bool :=
  let pm := primeMask
  let c1 := swarPop 524288 19 (pm &&& (2 ^ 41113 - 1))
  let c2 := swarPop 524288 19 (pm &&& (2 ^ 494500 - 1))
  let c3 := swarPop 524288 19 (pm &&& (2 ^ 494615 - 1))
  (c1 == 4300) && (c2 ≤ 41111) && (41113 ≤ c3) && pm.testBit 41113

private theorem checkAll_eq : checkAll = true := by
  decide +kernel

private theorem unpack4 {a b c d : Bool} (h : (((a && b) && c) && d) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem kernel_checks :
    swarPop 524288 19 (primeMask &&& (2 ^ 41113 - 1)) = 4300 ∧
    swarPop 524288 19 (primeMask &&& (2 ^ 494500 - 1)) ≤ 41111 ∧
    41113 ≤ swarPop 524288 19 (primeMask &&& (2 ^ 494615 - 1)) ∧
    Nat.Prime 41113 := by
  have h := checkAll_eq
  unfold checkAll at h
  dsimp only at h
  obtain ⟨h1, h2, h3, h4⟩ := unpack4 h
  exact ⟨beq_iff_eq.mp h1, of_decide_eq_true h2, of_decide_eq_true h3,
         (primeMask_testBit 41113 (by omega)).mp h4⟩

end OeisA111114H1

theorem OMA.solution : OMA.R_OeisA111114_conjecture_R1.H1 := by
  intro N hN
  refine ⟨41112, by omega, by omega, ?_⟩
  obtain ⟨hc1, hc2, hc3, hpr41113⟩ := OeisA111114H1.kernel_checks
  have hpi41112 : Nat.primeCounting 41112 = 4300 := by
    rw [Nat.primeCounting, Nat.primeCounting',
        OeisA111114H1.count_primes_eq_swarPop 41113 (by omega), hc1]
  have hpi41113 : Nat.primeCounting 41113 = 4301 := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, if_pos hpr41113]
    have : Nat.count Nat.Prime 41113 = 4300 := by
      rw [OeisA111114H1.count_primes_eq_swarPop 41113 (by omega), hc1]
    omega
  have hcount_lo : Nat.count Nat.Prime 494500 ≤ 41111 := by
    rw [OeisA111114H1.count_primes_eq_swarPop 494500 (by omega)]; exact hc2
  have hcount_hi : 41113 ≤ Nat.count Nat.Prime 494615 := by
    rw [OeisA111114H1.count_primes_eq_swarPop 494615 (by omega)]; exact hc3
  have hp_lo : 494500 ≤ Nat.nth Nat.Prime 41111 := by
    by_contra hlt
    have hle : Nat.nth Nat.Prime 41111 + 1 ≤ 494500 := by omega
    have hpr : Nat.Prime (Nat.nth Nat.Prime 41111) := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 41111
    have hcnt : Nat.count Nat.Prime (Nat.nth Nat.Prime 41111 + 1) = 41112 := by
      rw [Nat.count_succ, if_pos hpr, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    have hmono : Nat.count Nat.Prime (Nat.nth Nat.Prime 41111 + 1) ≤ Nat.count Nat.Prime 494500 :=
      Nat.count_monotone Nat.Prime hle
    omega
  have hp_hi : Nat.nth Nat.Prime 41112 < 494615 := by
    by_contra hge
    have hle : 494615 ≤ Nat.nth Nat.Prime 41112 := by omega
    have hmono : Nat.count Nat.Prime 494615 ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime 41112) :=
      Nat.count_monotone Nat.Prime hle
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hmono
    omega
  unfold OeisA111114.a
  change Nat.nth Nat.Prime 41111 / Nat.primeCounting 41112 >
         Nat.nth Nat.Prime 41112 / Nat.primeCounting 41113
  rw [hpi41112, hpi41113]
  have h1 : 115 ≤ Nat.nth Nat.Prime 41111 / 4300 := by
    have : 494500 / 4300 ≤ Nat.nth Nat.Prime 41111 / 4300 := Nat.div_le_div_right hp_lo
    omega
  have h2 : Nat.nth Nat.Prime 41112 / 4301 ≤ 114 := by
    have : Nat.nth Nat.Prime 41112 / 4301 ≤ 494614 / 4301 := Nat.div_le_div_right (by omega)
    omega
  omega
