import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1

/-!
# Odd primitive abundant numbers below 10^21 with 9 prime factors, 5 | n, not 7 | n, and v_3(n) = 9

Every odd primitive abundant number n < 10^21 with 9 distinct prime factors, 5 | n, not 7 | n,
and n.factorization 3 = 9 is pseudoperfect.
Let D = sigma(n) - 2 * n > 0. By deficiency of n / 3 and sigma(3^9) = 3 * sigma(3^8) + 1,
we always have D < powSum 5 b * sigVal tail7, and p3 <= 97.
1. Branch 1 (3 | sigma(n), hence 3 | D): pure algebraic Covers3 induction on 3^9 * 5^b (b >= 1)
   giving Covers3 (3^9 * 5^b).properDivisors (15744 * 5^b), lifted across all 7 remaining primes
   (no premature jump can fit under 10^21), closing D < powSum 5 b * sigVal tail7 with zero search.
2. Branch 2 (not 3 | sigma(n)): then 2 <= b (since 3 | powSum 5 1 = 6), 2 | D (since 2 | sigma(3^9)),
   and not 3 | D.
   - Subbranch 2a (23 <= D): CoversAll base cert on 675 lifted to 3^9 * 5^b and across all 7 primes
     (zero premature jumps), closing D < powSum 5 b * sigVal tail7.
   - Subbranch 2b (D < 23 and D not in {2, 22}): D in {4, 8, 10, 14, 16, 20}, each an explicit
     subset sum of {1, 3, 5, 9, 15} subseteq n.properDivisors.
   - Subbranch 2c (D in {2, 22}): 11 does not divide n (otherwise e_11 >= 2 and 121 | sigma(3^9)
     forces 121 | D), so Nat.Coprime n (sigma 1 n), forcing 61 not | n and 5 not | sigma(n);
     a 6,150-node kernel-verified branch-and-bound (with e1-only mode transition and direct k=1
     divisibility check) refutes D in {2, 22}.
-/

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H2
-- Credit: @para1lel

namespace Erdos470Card9V3Eq9

open Finset ArithmeticFunction

private abbrev NMAX : ℕ := 999999999999999999999
private abbrev S9 : ℕ := 29524
private abbrev A9 : ℕ := 19683

/- Part 1: Subset-sum coverage primitives -/

private def CoversAll (S : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi → ∃ s ⊆ S, ∑ d ∈ s, d = x

private def Covers3 (S : Finset ℕ) (hi : ℕ) : Prop :=
  ∀ x, x ≤ hi → 3 ∣ x → ∃ s ⊆ S, ∑ d ∈ s, d = x

private lemma coversAll_mono {S T : Finset ℕ} {lo hi : ℕ}
    (h : CoversAll S lo hi) (hsub : S ⊆ T) : CoversAll T lo hi := by
  intro x hlo hhi
  obtain ⟨s, hs, hsum⟩ := h x hlo hhi
  exact ⟨s, hs.trans hsub, hsum⟩

private lemma covers3_mono {S T : Finset ℕ} {hi : ℕ}
    (h : Covers3 S hi) (hsub : S ⊆ T) : Covers3 T hi := by
  intro x hx h3
  obtain ⟨s, hs, hsum⟩ := h x hx h3
  exact ⟨s, hs.trans hsub, hsum⟩

private lemma covers3_weaken {S : Finset ℕ} {hi1 hi2 : ℕ}
    (h : Covers3 S hi2) (hle : hi1 ≤ hi2) : Covers3 S hi1 :=
  fun x hx h3 => h x (hx.trans hle) h3

private lemma covers3_insert {S : Finset ℕ} {hi d : ℕ}
    (h : Covers3 S hi) (hd : d ∉ S) (hd3 : 3 ∣ d) (hoverlap : d ≤ hi + 3) :
    Covers3 (insert d S) (hi + d) := by
  intro x hx h3x
  by_cases hle : x ≤ hi
  · obtain ⟨s, hs, hsum⟩ := h x hle h3x
    exact ⟨s, hs.trans (Finset.subset_insert d S), hsum⟩
  · have h3sub : 3 ∣ x - d := Nat.dvd_sub h3x hd3
    obtain ⟨s, hs, hsum⟩ := h (x - d) (by omega) h3sub
    have hnot : d ∉ s := fun hm => hd (hs hm)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert hnot, hsum]
    omega

private lemma coversAll_insert {S : Finset ℕ} {lo hi d : ℕ}
    (h : CoversAll S lo hi) (hd : d ∉ S) (hoverlap : lo + d ≤ hi + 1) :
    CoversAll (insert d S) lo (hi + d) := by
  intro x hlo hhi
  by_cases hx : x ≤ hi
  · obtain ⟨s, hs, hsum⟩ := h x hlo hx
    exact ⟨s, hs.trans (Finset.subset_insert d S), hsum⟩
  · obtain ⟨s, hs, hsum⟩ := h (x - d) (by omega) (by omega)
    have hnot : d ∉ s := fun hm => hd (hs hm)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert hnot, hsum]
    omega

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)

private lemma testBit_subsetMask_spec {ds : List ℕ} (hnd : ds.Nodup) {x : ℕ}
    (hx : (subsetMask ds).testBit x = true) : ∃ s ⊆ ds.toFinset, ∑ d ∈ s, d = x := by
  induction ds generalizing x with
  | nil =>
    simp only [subsetMask, Nat.testBit_one_eq_true_iff_self_eq_zero] at hx
    subst hx
    exact ⟨∅, by simp, by simp⟩
  | cons d ds ih =>
    obtain ⟨hd, hds⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hx
    rcases hx with h | ⟨hge, hsub⟩
    · obtain ⟨s, hs, hsum⟩ := ih hds h
      exact ⟨s, hs.trans (by simp), hsum⟩
    · obtain ⟨s, hs, hsum⟩ := ih hds hsub
      have hnot : d ∉ s := fun hm => hd (List.mem_toFinset.mp (hs hm))
      refine ⟨insert d s, ?_, ?_⟩
      · rw [List.toFinset_cons]
        exact Finset.insert_subset_insert d hs
      · rw [Finset.sum_insert hnot, hsum]
        omega

private def maskCoversRange (mask lo len : ℕ) : Bool :=
  let ones := (1 <<< len) - 1
  ((mask >>> lo) &&& ones) == ones

private lemma testBit_of_maskCoversRange {mask lo len i : ℕ}
    (h : maskCoversRange mask lo len = true) (hi : i < len) :
    mask.testBit (lo + i) = true := by
  unfold maskCoversRange at h
  simp only [beq_iff_eq] at h
  have hbit := congrArg (fun n => n.testBit i) h
  rw [Nat.testBit_and, Nat.testBit_shiftRight] at hbit
  have h1 : (1 <<< len) - 1 = 2 ^ len - 1 := by simp [Nat.shiftLeft_eq]
  rw [h1] at hbit
  have hones : (2 ^ len - 1).testBit i = true := by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  rw [hones, Bool.and_true] at hbit
  exact hbit

private def extendable (width : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ≤ width) && extendable (width + d) ds

private lemma coversAll_extend {S : Finset ℕ} {tail : List ℕ} {lo hi : ℕ}
    (hlo : lo ≤ hi) (h : CoversAll S lo hi)
    (hnd : tail.Nodup) (hdisj : ∀ d ∈ tail, d ∉ S)
    (hext : extendable (hi + 1 - lo) tail = true) :
    CoversAll (S ∪ tail.toFinset) lo (hi + tail.sum) := by
  induction tail generalizing S hi with
  | nil => simpa using h
  | cons d tail ih =>
    obtain ⟨hd_not, htl_nd⟩ := List.nodup_cons.mp hnd
    simp only [extendable, Bool.and_eq_true, decide_eq_true_eq] at hext
    have hcov1 : CoversAll (insert d S) lo (hi + d) :=
      coversAll_insert h (hdisj d (by simp)) (by omega)
    have hdisj' : ∀ y ∈ tail, y ∉ insert d S := by
      intro y hy hm
      rw [Finset.mem_insert] at hm
      rcases hm with rfl | hm
      · exact hd_not hy
      · exact hdisj y (by simp [hy]) hm
    have hexp : hi + d + 1 - lo = hi + 1 - lo + d := by omega
    have hres := ih (by omega) hcov1 htl_nd hdisj' (by simpa only [hexp] using hext.2)
    have hunion : insert d S ∪ tail.toFinset = S ∪ (d :: tail).toFinset := by
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    rw [hunion] at hres
    simpa only [List.sum_cons, Nat.add_assoc] using hres

private lemma pseudo_of_excess {n : ℕ} (hn : 0 < n) {s : Finset ℕ}
    (hsub : s ⊆ n.properDivisors) (hsum : sigma 1 n = 2 * n + ∑ d ∈ s, d) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hsum
  omega

private lemma deficient_sigma {d : ℕ} (hd : d ≠ 0) (h : d.Deficient) :
    sigma 1 d < 2 * d := by
  have hn : d ∉ d.properDivisors := fun hm =>
    (lt_irrefl d) (Nat.mem_properDivisors.mp hm).2
  unfold Nat.Deficient at h
  rw [sigma_one_apply, ← Nat.insert_self_properDivisors hd, Finset.sum_insert hn]
  omega

/- Part 2: powSum, prodVal, sigVal, and basic arithmetic -/

private def powSum (p e : ℕ) : ℕ := ∑ i ∈ Finset.range (e + 1), p ^ i

private lemma powSum_zero (p : ℕ) : powSum p 0 = 1 := by simp [powSum]

private lemma powSum_one (p : ℕ) : powSum p 1 = 1 + p := by
  simp [powSum, Finset.sum_range_succ]

private lemma powSum_succ (p e : ℕ) : powSum p (e + 1) = powSum p e + p ^ (e + 1) := by
  simp [powSum, Finset.sum_range_succ]

private lemma powSum_pos (p e : ℕ) : 0 < powSum p e := by
  induction e with
  | zero => simp [powSum_zero]
  | succ k ih => rw [powSum_succ]; omega

private lemma powSum_rec (p m : ℕ) : powSum p (m + 1) = 1 + p * powSum p m := by
  induction m with
  | zero => simp [powSum_zero, powSum_one]
  | succ t iht =>
    calc powSum p (t + 2)
        = powSum p (t + 1) + p ^ (t + 2) := powSum_succ p (t + 1)
      _ = (1 + p * powSum p t) + p * p ^ (t + 1) := by rw [iht, pow_succ']
      _ = 1 + p * (powSum p t + p ^ (t + 1)) := by ring
      _ = 1 + p * powSum p (t + 1) := by rw [powSum_succ p t]

private lemma powSum_mul_sub_one (p e : ℕ) (hp : 2 ≤ p) :
    (p - 1) * powSum p e + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [powSum_zero]; omega
  | succ k ih =>
    rw [powSum_succ, mul_add]
    have h1 : (p - 1) * p ^ (k + 1) + p ^ (k + 1) = p ^ (k + 1 + 1) := by
      have hp1 : p - 1 + 1 = p := by omega
      calc (p - 1) * p ^ (k + 1) + p ^ (k + 1) = (p - 1 + 1) * p ^ (k + 1) := by ring
        _ = p * p ^ (k + 1) := by rw [hp1]
        _ = p ^ (k + 1 + 1) := (pow_succ' p (k + 1)).symm
    omega

private lemma powSum_ge_one_add_mul (p e : ℕ) (he : 1 ≤ e) :
    (p + 1) * p ^ e ≤ p * powSum p e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have h1 : p ^ k + p ^ (k + 1) ≤ powSum p (k + 1) := by
    rw [powSum_succ]
    cases k with
    | zero => simp [powSum_zero]
    | succ j => rw [powSum_succ]; omega
  have h2 := Nat.mul_le_mul_left p h1
  calc (p + 1) * p ^ (k + 1) = p * (p ^ k + p ^ (k + 1)) := by rw [pow_succ']; ring
    _ ≤ p * powSum p (k + 1) := h2

private lemma powSum_ceiling {r p e : ℕ} (hr : 2 ≤ r) (hrp : r ≤ p) :
    (r - 1) * powSum p e < r * p ^ e := by
  have hp : 2 ≤ p := le_trans hr hrp
  have h1 := powSum_mul_sub_one p e hp
  have h2 : (r - 1) * (p - 1) * powSum p e < r * (p - 1) * p ^ e := by
    have h3 : (p - 1) * powSum p e < p * p ^ e := by rw [← pow_succ']; omega
    have h4 : (r - 1) * ((p - 1) * powSum p e) < (r - 1) * (p * p ^ e) :=
      Nat.mul_lt_mul_of_pos_left h3 (by omega)
    have h5 : (r - 1) * p ≤ r * (p - 1) := by
      have h5' : (r - 1) * p + p = r * p := by
        have : r - 1 + 1 = r := by omega
        calc (r - 1) * p + p = (r - 1 + 1) * p := by ring
          _ = r * p := by rw [this]
      have h5'' : r * (p - 1) + r = r * p := by
        have : p - 1 + 1 = p := by omega
        calc r * (p - 1) + r = r * (p - 1 + 1) := by ring
          _ = r * p := by rw [this]
      omega
    have h6 : (r - 1) * p * p ^ e ≤ r * (p - 1) * p ^ e := Nat.mul_le_mul_right _ h5
    calc (r - 1) * (p - 1) * powSum p e = (r - 1) * ((p - 1) * powSum p e) := by ring
      _ < (r - 1) * (p * p ^ e) := h4
      _ = (r - 1) * p * p ^ e := by ring
      _ ≤ r * (p - 1) * p ^ e := h6
  have h2' : (p - 1) * ((r - 1) * powSum p e) < (p - 1) * (r * p ^ e) := by
    calc (p - 1) * ((r - 1) * powSum p e) = (r - 1) * (p - 1) * powSum p e := by ring
      _ < r * (p - 1) * p ^ e := h2
      _ = (p - 1) * (r * p ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left h2'

private lemma sigma_675 : sigma 1 675 = 1240 := by
  rw [show (675 : ℕ) = 3 ^ 3 * 5 ^ 2 by norm_num,
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  decide

private lemma sigma_3_9 : sigma 1 (3 ^ 9) = S9 := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]; decide +kernel

private lemma sigma_three_pow_five_pow (a b : ℕ) :
    sigma 1 (3 ^ a * 5 ^ b) = powSum 3 a * powSum 5 b := by
  have hcop : Nat.Coprime (3 ^ a) (5 ^ b) :=
    ((by decide : Nat.Coprime 3 5).pow_left a).pow_right b
  rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop,
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  rfl

private lemma three_pow_ratio_ge (a : ℕ) (ha : 3 ≤ a) :
    40 * 3 ^ a ≤ 27 * powSum 3 a := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 3 := ⟨a - 3, by omega⟩
  induction k with
  | zero => decide
  | succ j ih =>
    have h1 : 3 ^ (j + 1 + 3) = 3 * 3 ^ (j + 3) := by
      rw [show j + 1 + 3 = (j + 3) + 1 by omega, pow_succ']
    have h2 : powSum 3 (j + 1 + 3) = 1 + 3 * powSum 3 (j + 3) := by
      simpa only [show j + 1 + 3 = (j + 3) + 1 by omega] using powSum_rec 3 (j + 3)
    rw [h1, h2]; omega

private lemma sixteen_le_nine_sigma_three_five (a b : ℕ) (ha : 3 ≤ a) (hb : 1 ≤ b) :
    16 * (3 ^ a * 5 ^ b) ≤ 9 * (powSum 3 a * powSum 5 b) := by
  have h3 : 40 * 3 ^ a ≤ 27 * powSum 3 a := three_pow_ratio_ge a ha
  have h5 : 6 * 5 ^ b ≤ 5 * powSum 5 b := by
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have : 5 ^ (b' + 1) + 5 ^ b' ≤ powSum 5 (b' + 1) := by
      rw [powSum_succ]
      cases b' with
      | zero => simp [powSum_zero]
      | succ j => rw [powSum_succ]; omega
    rw [pow_succ'] at this ⊢; omega
  have hmul := Nat.mul_le_mul h3 h5
  have h240 : 15 * (16 * (3 ^ a * 5 ^ b)) ≤ 15 * (9 * (powSum 3 a * powSum 5 b)) := by
    calc 15 * (16 * (3 ^ a * 5 ^ b)) = (40 * 3 ^ a) * (6 * 5 ^ b) := by ring
      _ ≤ (27 * powSum 3 a) * (5 * powSum 5 b) := hmul
      _ = 15 * (9 * (powSum 3 a * powSum 5 b)) := by ring
  exact Nat.le_of_mul_le_mul_left h240 (by decide)

private def prodVal (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun x => x.1 ^ x.2).prod
private def sigVal (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun x => powSum x.1 x.2).prod

private lemma prodVal_cons (x : ℕ × ℕ) (tl : List (ℕ × ℕ)) :
    prodVal (x :: tl) = x.1 ^ x.2 * prodVal tl := rfl

private lemma sigVal_cons (x : ℕ × ℕ) (tl : List (ℕ × ℕ)) :
    sigVal (x :: tl) = powSum x.1 x.2 * sigVal tl := rfl

private lemma prodVal_pos {fs : List (ℕ × ℕ)} (h : ∀ x ∈ fs, 1 ≤ x.1) : 0 < prodVal fs := by
  induction fs with
  | nil => simp [prodVal]
  | cons x tl ih =>
    rw [prodVal_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)) _) (ih fun y hy => h y (by simp [hy]))

private lemma prodVal_le_sigVal : ∀ fs : List (ℕ × ℕ), prodVal fs ≤ sigVal fs
  | [] => by simp [prodVal, sigVal]
  | x :: tl => by
    rw [prodVal_cons, sigVal_cons]
    have hx : x.1 ^ x.2 ≤ powSum x.1 x.2 := by
      cases x.2 with
      | zero => simp [powSum_zero]
      | succ e => rw [powSum_succ]; omega
    exact Nat.mul_le_mul hx (prodVal_le_sigVal tl)

private lemma eleven_pow_le_prodVal : ∀ {fs : List (ℕ × ℕ)},
    (∀ x ∈ fs, 11 ≤ x.1 ∧ 1 ≤ x.2) → 11 ^ fs.length ≤ prodVal fs
  | [], _ => by simp [prodVal]
  | x :: tl, h => by
    simp only [List.length_cons, pow_succ', prodVal_cons]
    have hx := h x (by simp)
    have h1 : 11 ≤ x.1 ^ x.2 := hx.1.trans (Nat.le_self_pow (by omega) x.1)
    exact Nat.mul_le_mul h1 (eleven_pow_le_prodVal fun y hy => h y (by simp [hy]))

private lemma coprime_of_lt_primes {A : ℕ} {fs : List (ℕ × ℕ)}
    (hcop : ∀ x ∈ fs, Nat.Coprime A x.1) : Nat.Coprime A (prodVal fs) := by
  induction fs with
  | nil => simp [prodVal]
  | cons x tl ih =>
    rw [prodVal_cons]
    exact Nat.Coprime.mul_right ((hcop x (by simp)).pow_right x.2)
      (ih fun y hy => hcop y (by simp [hy]))

private lemma sigVal_eq_sigma_prodVal :
    ∀ {pref : List (ℕ × ℕ)},
      pref.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ pref, x.1.Prime) →
      sigVal pref = sigma 1 (prodVal pref)
  | [], _, _ => by simp [sigVal, prodVal]
  | x :: tl, hpw, hpr => by
    rw [sigVal_cons, prodVal_cons]
    have hxp : x.1.Prime := hpr x (by simp)
    have hcop_tl : Nat.Coprime (x.1 ^ x.2) (prodVal tl) := by
      apply Nat.Coprime.pow_left
      have hlt_all := (List.pairwise_cons.mp hpw).1
      have hpr_tl : ∀ y ∈ tl, y.1.Prime := fun y hy => hpr y (by simp [hy])
      clear hpw hpr
      induction tl with
      | nil => simp [prodVal]
      | cons y tl' iht =>
        rw [prodVal_cons]
        apply Nat.Coprime.mul_right
        · apply Nat.Coprime.pow_right
          exact (Nat.coprime_primes hxp (hpr_tl y (by simp))).mpr (ne_of_lt (hlt_all y (by simp)))
        · exact iht (fun z hz => hlt_all z (by simp [hz]))
            (fun z hz => hpr_tl z (by simp [hz]))
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_tl,
      sigma_one_apply_prime_pow hxp,
      sigVal_eq_sigma_prodVal (List.pairwise_cons.mp hpw).2 (fun y hy => hpr y (by simp [hy]))]
    rfl

/- Part 3: Branch 1 (3 | sigma(n)) -- pure algebraic Covers3 induction and lifting -/

private lemma covers3_three_pow_five (k : ℕ) (hk : 1 ≤ k) :
    Covers3 (3 ^ k * 5).properDivisors (4 * 3 ^ k - 3) := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  clear hk
  induction t with
  | zero =>
    intro x hx h3
    have h9 : 4 * 3 ^ (0 + 1) - 3 = 9 := by decide
    rw [h9] at hx
    obtain ⟨q, rfl⟩ := h3
    have hq : q ≤ 3 := by omega
    interval_cases q
    · exact ⟨∅, by simp, by simp⟩
    · exact ⟨{3}, by intro d hd; simp at hd; subst hd; decide, by simp⟩
    · exact ⟨{1, 5}, by intro d hd; simp at hd; rcases hd with rfl | rfl <;> decide, by decide⟩
    · exact ⟨{1, 3, 5}, by intro d hd; simp at hd; rcases hd with rfl | rfl | rfl <;> decide, by decide⟩
  | succ j ih =>
    set N := 3 ^ (j + 1) * 5
    set N' := 3 ^ (j + 1 + 1) * 5
    have h3pos : 1 ≤ 3 ^ (j + 1) := pow_pos (by decide : 0 < 3) _
    have hnot_3pow : ∀ d ∈ N.properDivisors, ¬ 3 ^ (j + 2) ∣ d := by
      intro d hd h3d
      have h3N : 3 ^ (j + 2) ∣ 3 ^ (j + 1) * 5 := h3d.trans (Nat.mem_properDivisors.mp hd).1
      rw [show j + 2 = (j + 1) + 1 by omega, pow_succ', mul_comm 3] at h3N
      have h35 : 3 ∣ 5 := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 3) _)).mp h3N
      omega
    have hf1 : 3 ^ (j + 2) ∉ N.properDivisors := fun hm => hnot_3pow _ hm dvd_rfl
    have h3d1 : 3 ∣ 3 ^ (j + 2) := dvd_pow_self 3 (by omega)
    have hov1 : 3 ^ (j + 2) ≤ (4 * 3 ^ (j + 1) - 3) + 3 := by
      rw [show j + 2 = (j + 1) + 1 by omega, pow_succ']; omega
    have hcov1 := covers3_insert ih hf1 h3d1 hov1
    have hf2 : N ∉ insert (3 ^ (j + 2)) N.properDivisors := by
      rw [Finset.mem_insert]; rintro (heq | hm)
      · have h3N : 3 ^ (j + 2) ∣ 3 ^ (j + 1) * 5 := ⟨1, by dsimp [N] at heq; omega⟩
        rw [show j + 2 = (j + 1) + 1 by omega, pow_succ', mul_comm 3] at h3N
        have h35 : 3 ∣ 5 := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 3) _)).mp h3N
        omega
      · exact (lt_irrefl N) (Nat.mem_properDivisors.mp hm).2
    have h3d2 : 3 ∣ N := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) 5
    have hov2 : N ≤ (4 * 3 ^ (j + 1) - 3) + 3 ^ (j + 2) + 3 := by
      dsimp [N]; rw [show j + 2 = (j + 1) + 1 by omega, pow_succ']; omega
    have hcov2 := covers3_insert hcov1 hf2 h3d2 hov2
    have hhi : (4 * 3 ^ (j + 1) - 3) + 3 ^ (j + 2) + N = 4 * 3 ^ (j + 1 + 1) - 3 := by
      dsimp [N]
      have hpow : 3 ^ (j + 2) = 3 * 3 ^ (j + 1) := by rw [show j + 2 = (j + 1) + 1 by omega, pow_succ']
      have hpow2 : 3 ^ (j + 1 + 1) = 3 * 3 ^ (j + 1) := by rw [pow_succ']
      omega
    rw [hhi] at hcov2
    apply covers3_mono hcov2
    intro d hd
    simp only [Finset.mem_insert] at hd
    rw [Nat.mem_properDivisors]
    have hN'_eq : N' = 3 * N := by dsimp [N', N]; rw [pow_succ']; ring
    rcases hd with rfl | rfl | hm
    · exact ⟨⟨3, by omega⟩, by dsimp [N]; omega⟩
    · refine ⟨⟨5, rfl⟩, ?_⟩
      have h1 : 3 ^ (j + 2) = 3 ^ (j + 1 + 1) := rfl
      dsimp [N']; rw [← h1]; nlinarith only [pow_pos (by decide : 0 < 3) (j + 2)]
    · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hm
      exact ⟨hdvd.trans ⟨3, by omega⟩, by omega⟩

private lemma covers3_3_9_five_pow {b : ℕ} (hb : 1 ≤ b) :
    Covers3 (3 ^ 9 * 5 ^ b).properDivisors (15744 * 5 ^ b) := by
  obtain ⟨t, rfl⟩ : ∃ t, b = t + 1 := ⟨b - 1, by omega⟩
  clear hb
  induction t with
  | zero =>
    have h1 := covers3_three_pow_five 9 (by decide)
    have h2 : 15744 * 5 ^ (0 + 1) ≤ 4 * 3 ^ 9 - 3 := by decide +kernel
    simpa only [Nat.zero_add, pow_one] using covers3_weaken h1 h2
  | succ j ih =>
    set N := 3 ^ 9 * 5 ^ (j + 1)
    set N' := 3 ^ 9 * 5 ^ (j + 1 + 1)
    set c := 5 ^ (j + 2)
    have h5pos : 1 ≤ 5 ^ (j + 1) := pow_pos (by decide : 0 < 5) _
    have hc_eq : c = 5 * 5 ^ (j + 1) := by dsimp [c]; rw [show j + 2 = (j + 1) + 1 by omega, pow_succ']
    have hN_eq : N = 19683 * 5 ^ (j + 1) := by dsimp [N]
    have hN'_eq : N' = 5 * N := by dsimp [N', N]; rw [pow_succ']; ring
    have hnot5 : ∀ d ∈ N.properDivisors, ¬ c ∣ d := by
      intro d hd hcd
      have h5N : 5 ^ (j + 2) ∣ 3 ^ 9 * 5 ^ (j + 1) := hcd.trans (Nat.mem_properDivisors.mp hd).1
      rw [show j + 2 = (j + 1) + 1 by omega, pow_succ', mul_comm 5, mul_comm (3 ^ 9)] at h5N
      have h53 : 5 ∣ 3 ^ 9 := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 5) _)).mp h5N
      have : (3 ^ 9 : ℕ) = 19683 := by norm_num
      rw [this] at h53; omega
    have hnot_cN : ¬ c ∣ N := by
      intro hcd
      have h5N : 5 ^ (j + 2) ∣ 3 ^ 9 * 5 ^ (j + 1) := hcd
      rw [show j + 2 = (j + 1) + 1 by omega, pow_succ', mul_comm 5, mul_comm (3 ^ 9)] at h5N
      have h53 : 5 ∣ 3 ^ 9 := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 5) _)).mp h5N
      have : (3 ^ 9 : ℕ) = 19683 := by norm_num
      rw [this] at h53; omega
    have hadd_step : ∀ {S : Finset ℕ} {hi k : ℕ},
        Covers3 S hi →
        (∀ d ∈ S, d ∈ N.properDivisors ∨ d = N ∨ ∃ m < k, d = m * c) →
        3 ∣ k → k * c ≤ hi + 3 →
        Covers3 (insert (k * c) S) (hi + k * c) ∧
          (∀ d ∈ insert (k * c) S, d ∈ N.properDivisors ∨ d = N ∨ ∃ m < k + 1, d = m * c) := by
      intro S hi k hS hSmem hk3 hle
      have hfresh : k * c ∉ S := by
        intro hm
        rcases hSmem _ hm with h1 | h2 | ⟨m, hmk, heq⟩
        · exact hnot5 _ h1 (dvd_mul_left c k)
        · exact hnot_cN ⟨k, by linarith⟩
        · have : k = m := Nat.eq_of_mul_eq_mul_right (by omega) heq
          omega
      refine ⟨covers3_insert hS hfresh (dvd_mul_of_dvd_left hk3 c) hle, ?_⟩
      intro d hd
      rw [Finset.mem_insert] at hd
      rcases hd with rfl | h1
      · exact Or.inr (Or.inr ⟨k, by omega, rfl⟩)
      · rcases hSmem d h1 with h2 | h2 | ⟨m, hmk, heq⟩
        · exact Or.inl h2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨m, by omega, heq⟩)
    have h0 : ∀ d ∈ N.properDivisors, d ∈ N.properDivisors ∨ d = N ∨ ∃ m < 3, d = m * c :=
      fun _ hd => Or.inl hd
    obtain ⟨h1, hm1⟩ := hadd_step (k := 3) ih h0 (by decide) (by omega)
    obtain ⟨h2, hm2⟩ := hadd_step (k := 9) h1 (fun d hd => by rcases hm1 d hd with a | a | ⟨m, hm, e⟩; exact Or.inl a; exact Or.inr (Or.inl a); exact Or.inr (Or.inr ⟨m, by omega, e⟩)) (by decide) (by omega)
    obtain ⟨h3, hm3⟩ := hadd_step (k := 27) h2 (fun d hd => by rcases hm2 d hd with a | a | ⟨m, hm, e⟩; exact Or.inl a; exact Or.inr (Or.inl a); exact Or.inr (Or.inr ⟨m, by omega, e⟩)) (by decide) (by omega)
    obtain ⟨h4, hm4⟩ := hadd_step (k := 81) h3 (fun d hd => by rcases hm3 d hd with a | a | ⟨m, hm, e⟩; exact Or.inl a; exact Or.inr (Or.inl a); exact Or.inr (Or.inr ⟨m, by omega, e⟩)) (by decide) (by omega)
    obtain ⟨h5, hm5⟩ := hadd_step (k := 243) h4 (fun d hd => by rcases hm4 d hd with a | a | ⟨m, hm, e⟩; exact Or.inl a; exact Or.inr (Or.inl a); exact Or.inr (Or.inr ⟨m, by omega, e⟩)) (by decide) (by omega)
    obtain ⟨h6, hm6⟩ := hadd_step (k := 729) h5 (fun d hd => by rcases hm5 d hd with a | a | ⟨m, hm, e⟩; exact Or.inl a; exact Or.inr (Or.inl a); exact Or.inr (Or.inr ⟨m, by omega, e⟩)) (by decide) (by omega)
    obtain ⟨h7, hm7⟩ := hadd_step (k := 2187) h6 (fun d hd => by rcases hm6 d hd with a | a | ⟨m, hm, e⟩; exact Or.inl a; exact Or.inr (Or.inl a); exact Or.inr (Or.inr ⟨m, by omega, e⟩)) (by decide) (by omega)
    have hN_fresh' : N ∉ insert (2187 * c) (insert (729 * c) (insert (243 * c)
        (insert (81 * c) (insert (27 * c) (insert (9 * c) (insert (3 * c) N.properDivisors)))))) := by
      simp only [Finset.mem_insert]
      rintro (e | e | e | e | e | e | e | hm)
      · exact hnot_cN ⟨2187, by linarith⟩
      · exact hnot_cN ⟨729, by linarith⟩
      · exact hnot_cN ⟨243, by linarith⟩
      · exact hnot_cN ⟨81, by linarith⟩
      · exact hnot_cN ⟨27, by linarith⟩
      · exact hnot_cN ⟨9, by linarith⟩
      · exact hnot_cN ⟨3, by linarith⟩
      · exact (lt_irrefl N) (Nat.mem_properDivisors.mp hm).2
    have h8 := covers3_insert h7 hN_fresh' (by rw [hN_eq]; exact ⟨6561 * 5 ^ (j + 1), by ring⟩) (by omega)
    have h6561_fresh : 6561 * c ∉ insert N (insert (2187 * c) (insert (729 * c) (insert (243 * c)
        (insert (81 * c) (insert (27 * c) (insert (9 * c) (insert (3 * c) N.properDivisors))))))) := by
      simp only [Finset.mem_insert]
      rintro (e | e | e | e | e | e | e | e | hm)
      · exact hnot_cN ⟨6561, by linarith⟩
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · exact hnot5 _ hm (dvd_mul_left c 6561)
    have h9 := covers3_insert h8 h6561_fresh (by exact ⟨2187 * c, by ring⟩) (by omega)
    have hreach : 15744 * 5 ^ (j + 1 + 1) ≤
        15744 * 5 ^ (j + 1) + 3 * c + 9 * c + 27 * c + 81 * c + 243 * c + 729 * c + 2187 * c + N + 6561 * c := by
      rw [pow_succ']; omega
    have hfinal := covers3_weaken h9 hreach
    apply covers3_mono hfinal
    intro d hd
    simp only [Finset.mem_insert] at hd
    rw [Nat.mem_properDivisors]
    have hN'_c : N' = 19683 * c := by dsimp [N', c]
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hm
    · exact ⟨⟨3, by omega⟩, by omega⟩
    · exact ⟨⟨5, by omega⟩, by omega⟩
    · exact ⟨⟨9, by omega⟩, by omega⟩
    · exact ⟨⟨27, by omega⟩, by omega⟩
    · exact ⟨⟨81, by omega⟩, by omega⟩
    · exact ⟨⟨243, by omega⟩, by omega⟩
    · exact ⟨⟨729, by omega⟩, by omega⟩
    · exact ⟨⟨2187, by omega⟩, by omega⟩
    · exact ⟨⟨6561, by omega⟩, by omega⟩
    · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hm
      exact ⟨hdvd.trans ⟨5, by omega⟩, by omega⟩

private lemma covers3_mul_add {S T : Finset ℕ} {M1 M2 q : ℕ}
    (h3M2 : 3 ∣ M2) (hq : 1 ≤ q)
    (hS : Covers3 S M1) (hT : Covers3 T M2)
    (hstep : 3 * q ≤ M1 + 3)
    (hdisj : Disjoint S (T.image (· * q))) :
    Covers3 (S ∪ T.image (· * q)) (M1 + M2 * q) := by
  intro x hx h3x
  by_cases hx1 : x ≤ M1
  · obtain ⟨s1, hs1, hsum1⟩ := hS x hx1 h3x
    exact ⟨s1, hs1.trans Finset.subset_union_left, hsum1⟩
  · obtain ⟨x', rfl⟩ := h3x
    obtain ⟨m2, rfl⟩ := h3M2
    set c := min (x' / q) m2
    have hc_le : c ≤ m2 := min_le_right _ _
    have hcq_le : c * q ≤ x' := by
      calc c * q ≤ (x' / q) * q := Nat.mul_le_mul_right q (min_le_left _ _)
        _ ≤ x' := Nat.div_mul_le_self x' q
    have hr_hi : 3 * (x' - c * q) ≤ M1 := by
      by_cases hcmp : x' / q ≤ m2
      · have hc_eq : c = x' / q := min_eq_left hcmp
        rw [hc_eq]
        have hrem : x' - x' / q * q < q := by
          have h1 := Nat.div_add_mod x' q
          have h2 := Nat.mod_lt x' (by omega : 0 < q)
          have h3 : x' / q * q = q * (x' / q) := mul_comm _ _
          omega
        omega
      · have hc_eq : c = m2 := min_eq_right (by omega)
        rw [hc_eq]
        have hmul : 3 * (m2 * q) = (3 * m2) * q := by ring
        omega
    obtain ⟨s1, hs1, hsum1⟩ := hS (3 * (x' - c * q)) hr_hi ⟨x' - c * q, rfl⟩
    obtain ⟨s2, hs2, hsum2⟩ := hT (3 * c) (by omega) ⟨c, rfl⟩
    have hdisj12 : Disjoint s1 (s2.image (· * q)) :=
      Disjoint.mono hs1 (Finset.image_subset_image hs2) hdisj
    refine ⟨s1 ∪ s2.image (· * q), Finset.union_subset_union hs1 (Finset.image_subset_image hs2), ?_⟩
    rw [Finset.sum_union hdisj12, hsum1,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right (by omega) h),
      ← Finset.sum_mul, hsum2]
    have h1 : 3 * (x' - c * q) + 3 * c * q = 3 * x' := by rw [mul_assoc 3 c q]; omega
    exact h1

private lemma covers3_mul_prime_pow {A q M e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hcop : Nat.Coprime A q) (h3M : 3 ∣ M)
    (hsub : S ⊆ A.properDivisors) (hcov : Covers3 S M)
    (hstep : 3 * q ≤ M) :
    ∃ S' ⊆ (A * q ^ e).properDivisors, Covers3 S' (M * powSum q e) := by
  have hstep_pow : ∀ k : ℕ, 3 * q ^ (k + 1) ≤ M * powSum q k + 3 := by
    intro k
    have h1 : q ^ k ≤ powSum q k := by
      cases k with
      | zero => simp [powSum_zero]
      | succ j => rw [powSum_succ]; omega
    calc 3 * q ^ (k + 1) = (3 * q) * q ^ k := by rw [pow_succ']; ring
      _ ≤ M * powSum q k := Nat.mul_le_mul hstep h1
      _ ≤ M * powSum q k + 3 := Nat.le_add_right _ _
  induction e with
  | zero =>
    exact ⟨S, by simpa using hsub, by simpa [powSum_zero] using hcov⟩
  | succ k ih =>
    obtain ⟨Sk, hSk_sub, hSk_cov⟩ := ih
    have hdisj : Disjoint Sk (S.image (· * q ^ (k + 1))) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rw [Finset.mem_image] at hd2
      obtain ⟨a, _, rfl⟩ := hd2
      have hdvd : a * q ^ (k + 1) ∣ A * q ^ k := (Nat.mem_properDivisors.mp (hSk_sub hd1)).1
      have hq1 : q ^ (k + 1) ∣ A * q ^ k := (dvd_mul_left _ a).trans hdvd
      rw [pow_succ', mul_comm q, mul_comm A] at hq1
      have hqA : q ∣ A := (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos k)).mp hq1
      have := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqA dvd_rfl)
      have := hq.two_le; omega
    have hcov' := covers3_mul_add h3M (pow_pos hq.pos (k + 1)) hSk_cov hcov (hstep_pow k) hdisj
    refine ⟨Sk ∪ S.image (· * q ^ (k + 1)), ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_union] at hd
      rw [Nat.mem_properDivisors]
      rcases hd with h1 | h2
      · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp (hSk_sub h1)
        exact ⟨hdvd.trans ⟨q, by rw [pow_succ]; ring⟩,
          lt_of_lt_of_le hlt (by rw [pow_succ, ← mul_assoc]; exact Nat.le_mul_of_pos_right _ hq.pos)⟩
      · rw [Finset.mem_image] at h2
        obtain ⟨a, ha, rfl⟩ := h2
        obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp (hsub ha)
        exact ⟨mul_dvd_mul_right hdvd _,
          Nat.mul_lt_mul_of_pos_right hlt (pow_pos hq.pos (k + 1))⟩
    · have heq : M * powSum q k + M * q ^ (k + 1) = M * powSum q (k + 1) := by
        rw [powSum_succ, mul_add]
      rwa [heq] at hcov'

private lemma no_bad_prefix_covers3 {n b P pj : ℕ} {fs rem : List (ℕ × ℕ)}
    (hbound : n < 10 ^ 21) (hb : 1 ≤ b)
    (hP_eq : P = 3 ^ 9 * 5 ^ b * prodVal fs)
    (hn_eq : n = P * prodVal rem)
    (hrem_fac : ∀ x ∈ rem, x.1.Prime ∧ 1 ≤ x.2)
    (hpj_le : ∀ x ∈ rem, pj ≤ x.1)
    (hP_lt : P < 4 * pj)
    (hfs_fac : ∀ x ∈ fs, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2)
    (hkr : (fs.length = 1 ∧ rem.length = 6) ∨
           (fs.length = 2 ∧ rem.length = 5) ∨
           (fs.length = 3 ∧ rem.length = 4) ∨
           (fs.length = 4 ∧ rem.length = 3) ∨
           (fs.length = 5 ∧ rem.length = 2) ∨
           (fs.length = 6 ∧ rem.length = 1)) : False := by
  set r := rem.length
  have hrem_pow : pj ^ r ≤ prodVal rem := by
    have h1 : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, pj ≤ x.1 ∧ 1 ≤ x.2) → pj ^ l.length ≤ prodVal l := by
      intro l hl
      induction l with
      | nil => simp [prodVal]
      | cons x tl ih =>
        simp only [List.length_cons, pow_succ', prodVal_cons]
        have hx := hl x (by simp)
        have hle1 : pj ≤ x.1 ^ x.2 := hx.1.trans (Nat.le_self_pow (by omega) x.1)
        exact Nat.mul_le_mul hle1 (ih fun y hy => hl y (by simp [hy]))
    exact h1 rem (fun x hx => ⟨hpj_le x hx, (hrem_fac x hx).2⟩)
  have hP_pj_lt : P * pj ^ r < 10 ^ 21 := by
    have h1 : P * pj ^ r ≤ P * prodVal rem := Nat.mul_le_mul_left P hrem_pow
    omega
  have hpow_P : P ^ (r + 1) < 4 ^ r * 10 ^ 21 := by
    have h1 : P ^ r ≤ (4 * pj) ^ r := Nat.pow_le_pow_left hP_lt.le r
    rw [mul_pow] at h1
    have h2 : P * P ^ r ≤ P * (4 ^ r * pj ^ r) := Nat.mul_le_mul_left P h1
    have h3 : 4 ^ r * (P * pj ^ r) < 4 ^ r * 10 ^ 21 :=
      Nat.mul_lt_mul_of_pos_left hP_pj_lt (by positivity)
    calc P ^ (r + 1) = P * P ^ r := by rw [pow_succ']
      _ ≤ P * (4 ^ r * pj ^ r) := h2
      _ = 4 ^ r * (P * pj ^ r) := by ring
      _ < 4 ^ r * 10 ^ 21 := h3
  have h3a : (3 ^ 9 : ℕ) = 19683 := by norm_num
  have h5b : 5 ≤ 5 ^ b := Nat.le_self_pow (by omega) 5
  have hfs11 : 11 ^ fs.length ≤ prodVal fs :=
    eleven_pow_le_prodVal (fun x hx => ⟨(hfs_fac x hx).2.1, (hfs_fac x hx).2.2⟩)
  have hP_lo : 98415 * 11 ^ fs.length ≤ P := by
    rw [hP_eq, h3a]
    have h35 : 98415 ≤ 19683 * 5 ^ b := by nlinarith only [h5b]
    exact Nat.mul_le_mul h35 hfs11
  rcases hkr with ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 1082565 ^ 7 ≤ P ^ 7 := Nat.pow_le_pow_left (by omega) 7
    norm_num at h1 hpow_P; omega
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 11908215 ^ 6 ≤ P ^ 6 := Nat.pow_le_pow_left (by omega) 6
    norm_num at h1 hpow_P; omega
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 130990365 ^ 5 ≤ P ^ 5 := Nat.pow_le_pow_left (by omega) 5
    norm_num at h1 hpow_P; omega
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 1440894015 ^ 4 ≤ P ^ 4 := Nat.pow_le_pow_left (by omega) 4
    norm_num at h1 hpow_P; omega
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 15849834165 ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at h1 hpow_P; omega
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 174348175815 ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left (by omega) 2
    norm_num at h1 hpow_P; omega

private lemma close_branch1_covers3 {n b : ℕ} {tail7 : List (ℕ × ℕ)}
    (hbound : n < 10 ^ 21) (ha : n.Abundant) (hb : 1 ≤ b)
    (h3D : 3 ∣ sigma 1 n - 2 * n)
    (hD_lt : sigma 1 n - 2 * n < powSum 5 b * sigVal tail7)
    (hlen : tail7.length = 7)
    (hpw : tail7.Pairwise (fun x y => x.1 < y.1))
    (hfac : ∀ x ∈ tail7, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2)
    (hp3_le97 : ∀ x tl, tail7 = x :: tl → x.1 ≤ 97)
    (hcop_AB : Nat.Coprime (3 ^ 9 * 5 ^ b) (prodVal tail7))
    (hn_eq : n = (3 ^ 9 * 5 ^ b) * prodVal tail7) :
    n.Pseudoperfect := by
  set A := 3 ^ 9 * 5 ^ b
  set M := 15744 * 5 ^ b
  have h3M : 3 ∣ M := ⟨5248 * 5 ^ b, by dsimp [M]; ring⟩
  have hcovA : Covers3 A.properDivisors M := covers3_3_9_five_pow hb
  have hlift : ∀ (pre suf : List (ℕ × ℕ)), tail7 = pre ++ suf →
      ∃ S ⊆ (A * prodVal pre).properDivisors, Covers3 S (M * sigVal pre) := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil =>
      intro _ _
      exact ⟨A.properDivisors, by simp [prodVal], by simpa [sigVal] using hcovA⟩
    | append_singleton pre x ih =>
      intro suf hsplit
      have hsplit' : tail7 = pre ++ (x :: suf) := by simpa [List.append_assoc] using hsplit
      obtain ⟨S, hS_sub, hS_cov⟩ := ih (x :: suf) hsplit'
      have hx_mem : x ∈ tail7 := by rw [hsplit']; simp
      have hxf := hfac x hx_mem
      have hcop_pre_x : Nat.Coprime (A * prodVal pre) x.1 := by
        apply Nat.Coprime.mul_left
        · have hdvd : x.1 ∣ prodVal tail7 := by
            rw [hsplit']; simp only [prodVal, List.map_append, List.map_cons,
              List.prod_append, List.prod_cons]
            exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self x.1 (by omega)) _) _
          exact hcop_AB.coprime_dvd_right hdvd
        · apply Nat.Coprime.symm
          apply coprime_of_lt_primes
          intro y hy
          have hy_lt : y.1 < x.1 := by
            rw [hsplit', List.pairwise_append] at hpw
            exact hpw.2.2 y hy x (by simp)
          exact (Nat.coprime_primes hxf.1 (hfac y (by rw [hsplit']; exact List.mem_append_left _ hy)).1).mpr
            (ne_of_gt hy_lt)
      have hstep_x : 3 * x.1 ≤ M * sigVal pre := by
        by_cases hpre0 : pre = []
        · subst hpre0
          simp only [List.nil_append] at hsplit'
          have hx97 := hp3_le97 x suf hsplit'
          have h5b : 5 ≤ 5 ^ b := Nat.le_self_pow (by omega) 5
          simp only [sigVal, List.map_nil, List.prod_nil, mul_one]
          dsimp [M]; nlinarith only [hx97, h5b]
        · by_contra! hgt
          set P := A * prodVal pre
          have hP_lt : P < 4 * x.1 := by
            have h39 : (3 ^ 9 : ℕ) = 19683 := by norm_num
            have hle_sig := prodVal_le_sigVal pre
            have h3P : 3 * P ≤ 4 * (M * sigVal pre) := by
              dsimp [P, A, M]
              have h1 : 3 * 19683 ≤ 4 * 15744 := by decide
              calc 3 * (19683 * 5 ^ b * prodVal pre) = (3 * 19683) * (5 ^ b * prodVal pre) := by ring
                _ ≤ (4 * 15744) * (5 ^ b * sigVal pre) :=
                  Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ hle_sig)
                _ = 4 * (15744 * 5 ^ b * sigVal pre) := by ring
            omega
          set rem := x :: suf
          have hn_rem : n = P * prodVal rem := by
            rw [hn_eq, hsplit']; dsimp [P, rem]
            simp [prodVal, List.map_append, List.prod_append, mul_assoc]
          have hrem_fac : ∀ y ∈ rem, y.1.Prime ∧ 1 ≤ y.2 := by
            intro y hy
            have hf := hfac y (by rw [hsplit']; exact List.mem_append_right _ hy)
            exact ⟨hf.1, hf.2.2⟩
          have hx_le : ∀ y ∈ rem, x.1 ≤ y.1 := by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | h1
            · exact le_rfl
            · rw [hsplit', List.pairwise_append] at hpw
              exact le_of_lt ((List.pairwise_cons.mp hpw.2.1).1 y h1)
          have hpre_pos : 1 ≤ pre.length := List.length_pos_of_ne_nil hpre0
          have hlen_sum : pre.length + rem.length = 7 := by
            have h1 : tail7.length = pre.length + rem.length := by rw [hsplit', List.length_append]
            omega
          have hrem_len : 1 ≤ rem.length := by simp [rem]
          have hkr : (pre.length = 1 ∧ rem.length = 6) ∨
              (pre.length = 2 ∧ rem.length = 5) ∨
              (pre.length = 3 ∧ rem.length = 4) ∨
              (pre.length = 4 ∧ rem.length = 3) ∨
              (pre.length = 5 ∧ rem.length = 2) ∨
              (pre.length = 6 ∧ rem.length = 1) := by omega
          exact no_bad_prefix_covers3 hbound hb rfl hn_rem hrem_fac hx_le hP_lt
            (fun y hy => hfac y (by rw [hsplit']; exact List.mem_append_left _ hy)) hkr
      obtain ⟨S', hS'_sub, hS'_cov⟩ := covers3_mul_prime_pow hxf.1 hcop_pre_x
        (dvd_mul_of_dvd_left h3M _) hS_sub hS_cov hstep_x
      refine ⟨S', ?_, ?_⟩
      · simpa only [prodVal, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hS'_sub
      · simpa only [sigVal, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hS'_cov
  obtain ⟨Sn, hSn_sub, hSn_cov⟩ := hlift tail7 [] (by simp)
  rw [← hn_eq] at hSn_sub
  have h5_lt : powSum 5 b ≤ M := by
    have h := powSum_mul_sub_one 5 b (by decide)
    rw [pow_succ'] at h
    dsimp [M]; omega
  have hD_le : sigma 1 n - 2 * n ≤ M * sigVal tail7 :=
    le_trans hD_lt.le (Nat.mul_le_mul_right _ h5_lt)
  obtain ⟨s, hs, hsum⟩ := hSn_cov (sigma 1 n - 2 * n) hD_le h3D
  have hab : 2 * n < sigma 1 n := by
    have hn0 : n ≠ 0 := ha.pos.ne'
    unfold Nat.Abundant at ha
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  exact pseudo_of_excess ha.pos (hs.trans hSn_sub) (by omega)

/- Part 4: Subbranch 2a (not 3 | sigma(n), 23 <= D) -- CoversAll from 675 -/

private lemma check_seed_cert (m lo hi cap : ℕ) (seed tail : List ℕ)
    (hlo : lo ≤ hi)
    (hseed_nd : seed.Nodup) (htail_nd : tail.Nodup)
    (hdisj : (seed.all fun x => decide (x ∉ tail)) = true)
    (hsub : ((seed ++ tail).all fun d => decide (d ∣ m ∧ d < m)) = true)
    (hseed_cov : maskCoversRange (subsetMask seed) lo (hi + 1 - lo) = true)
    (hext : extendable (hi + 1 - lo) tail = true)
    (hcap : hi + tail.sum = cap) :
    CoversAll m.properDivisors lo cap := by
  have hcov0 : CoversAll seed.toFinset lo hi := by
    intro x h1 h2
    have hbit := testBit_of_maskCoversRange hseed_cov (i := x - lo) (by omega)
    have heq : lo + (x - lo) = x := by omega
    rw [heq] at hbit
    exact testBit_subsetMask_spec hseed_nd hbit
  have hdisj' : ∀ d ∈ tail, d ∉ seed.toFinset := by
    intro d hd hmem
    have hds := List.mem_toFinset.mp hmem
    have h1 := List.all_eq_true.mp hdisj d hds
    simp only [decide_eq_true_eq] at h1
    exact h1 hd
  have hcov1 := coversAll_extend hlo hcov0 htail_nd hdisj' hext
  rw [hcap] at hcov1
  apply coversAll_mono hcov1
  intro d hd
  rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
  have hmem : d ∈ seed ++ tail := List.mem_append.mpr hd
  have h1 := List.all_eq_true.mp hsub d hmem
  simp only [decide_eq_true_eq] at h1
  exact Nat.mem_properDivisors.mpr h1

private lemma allInt_lift_three {C lo : ℕ} (hC : 1 ≤ C) (hcop3 : Nat.Coprime 3 C)
    (h5C : 5 ∣ C) (hC_prop : ∀ v ∈ C.properDivisors, 5 * v ≤ C) (hlo : lo ≤ 23) :
    ∀ j : ℕ, 3 ≤ j →
      675 ≤ 3 ^ j * C →
      16 * (3 ^ j * C) ≤ 9 * sigma 1 (3 ^ j * C) →
      CoversAll (3 ^ j * C).properDivisors lo (sigma 1 (3 ^ j * C) - 3 ^ j * C - lo) →
      CoversAll (3 ^ (j + 1) * C).properDivisors lo
        (sigma 1 (3 ^ (j + 1) * C) - 3 ^ (j + 1) * C - lo) := by
  intro j hj h675 h16 hcov0
  set m := 3 ^ j * C
  set m' := 3 ^ (j + 1) * C
  set H := sigma 1 m - m
  have hm_pos : 0 < m := by omega
  have hsig_m : sigma 1 m = powSum 3 j * sigma 1 C := by
    rw [show m = 3 ^ j * C from rfl,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hcop3.pow_left j),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    rfl
  have hsig_m' : sigma 1 m' = powSum 3 (j + 1) * sigma 1 C := by
    rw [show m' = 3 ^ (j + 1) * C from rfl,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hcop3.pow_left (j + 1)),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    rfl
  have h7m : 7 * m ≤ 9 * H := by
    have hm_le : m ≤ sigma 1 m := by
      rw [sigma_one_apply]
      exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_rfl, hm_pos.ne'⟩)
    dsimp [H]; omega
  have hW0_35 : 3 * m ≤ 5 * ((H - lo) + 1 - lo) := by omega
  have hnot_3pow : ∀ d ∈ m.properDivisors, ¬ 3 ^ (j + 1) ∣ d := by
    intro d hd h3d
    have h3m : 3 ^ (j + 1) ∣ 3 ^ j * C := h3d.trans (Nat.mem_properDivisors.mp hd).1
    rw [pow_succ', mul_comm 3] at h3m
    have h3C : 3 ∣ C := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 3) j)).mp h3m
    have := Nat.dvd_one.mp (hcop3.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h3C)
    omega
  have hstep1 : ∀ U : Finset ℕ, U ⊆ C.properDivisors →
      ∃ S : Finset ℕ,
        CoversAll S lo ((H - lo) + 3 ^ (j + 1) * ∑ v ∈ U, v) ∧
        (∀ d ∈ S, d ∈ m.properDivisors ∨ ∃ v ∈ U, d = 3 ^ (j + 1) * v) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨m.properDivisors, by simpa using hcov0, fun d hd => Or.inl hd⟩
    | @insert v U hv_not ih =>
      intro hsub
      have hU_sub : U ⊆ C.properDivisors := (Finset.subset_insert v U).trans hsub
      have hv_mem : v ∈ C.properDivisors := hsub (Finset.mem_insert_self v U)
      have hv5 : 5 * v ≤ C := hC_prop v hv_mem
      obtain ⟨S, hcovS, hS_mem⟩ := ih hU_sub
      set hiS := (H - lo) + 3 ^ (j + 1) * ∑ w ∈ U, w
      have hfresh : 3 ^ (j + 1) * v ∉ S := by
        intro hmem
        rcases hS_mem _ hmem with hm_in | ⟨w, hwU, heq⟩
        · exact hnot_3pow _ hm_in ⟨v, rfl⟩
        · have hvw : v = w := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 3) _) heq
          exact hv_not (hvw ▸ hwU)
      have hov : lo + 3 ^ (j + 1) * v ≤ hiS + 1 := by
        have h3v : 5 * (3 ^ (j + 1) * v) ≤ 3 * m := by
          have h1 : 5 * (3 ^ (j + 1) * v) = 3 * 3 ^ j * (5 * v) := by rw [pow_succ']; ring
          have h2 : 3 * m = 3 * 3 ^ j * C := by dsimp [m]; ring
          rw [h1, h2]
          exact Nat.mul_le_mul_left _ hv5
        have hhi : H - lo ≤ hiS := Nat.le_add_right _ _
        omega
      have hcov' := coversAll_insert hcovS hfresh hov
      refine ⟨insert (3 ^ (j + 1) * v) S, ?_, ?_⟩
      · have hsum_eq : hiS + 3 ^ (j + 1) * v =
            (H - lo) + 3 ^ (j + 1) * ∑ w ∈ insert v U, w := by
          rw [Finset.sum_insert hv_not]; dsimp [hiS]; ring
        rwa [hsum_eq] at hcov'
      · intro d hd
        rw [Finset.mem_insert] at hd
        rcases hd with rfl | hS
        · exact Or.inr ⟨v, Finset.mem_insert_self v U, rfl⟩
        · rcases hS_mem d hS with hm_in | ⟨w, hwU, heq⟩
          · exact Or.inl hm_in
          · exact Or.inr ⟨w, Finset.mem_insert_of_mem hwU, heq⟩
  obtain ⟨S1, hcov1, hS1_mem⟩ := hstep1 C.properDivisors Subset.rfl
  set hi1 := (H - lo) + 3 ^ (j + 1) * ∑ v ∈ C.properDivisors, v
  have hm_fresh : m ∉ S1 := by
    intro hmem
    rcases hS1_mem m hmem with hm_in | ⟨w, _, heq⟩
    · exact (lt_irrefl m) (Nat.mem_properDivisors.mp hm_in).2
    · have h3m : 3 ^ (j + 1) ∣ 3 ^ j * C := ⟨w, heq⟩
      rw [pow_succ', mul_comm 3] at h3m
      have h3C : 3 ∣ C := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 3) j)).mp h3m
      have := Nat.dvd_one.mp (hcop3.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h3C)
      omega
  have hm_ov : lo + m ≤ hi1 + 1 := by
    obtain ⟨q, hq⟩ := h5C
    have hq_mem : q ∈ C.properDivisors := by
      rw [Nat.mem_properDivisors]; exact ⟨⟨5, by omega⟩, by omega⟩
    have hq_le : q ≤ ∑ v ∈ C.properDivisors, v :=
      Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hq_mem
    have h3m_le : 3 * m ≤ 5 * (3 ^ (j + 1) * ∑ v ∈ C.properDivisors, v) := by
      have h1 : 3 * m = 5 * (3 ^ (j + 1) * q) := by dsimp [m]; rw [hq, pow_succ']; ring
      rw [h1]
      exact Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _ hq_le)
    dsimp [hi1]; omega
  have hcov2 := coversAll_insert hcov1 hm_fresh hm_ov
  have hhi_eq : hi1 + m = sigma 1 m' - m' - lo := by
    have hCsum : ∑ v ∈ C.properDivisors, v + C = sigma 1 C := by
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    have hsig_diff : sigma 1 m' = sigma 1 m + 3 ^ (j + 1) * sigma 1 C := by
      rw [hsig_m', hsig_m, powSum_succ]; ring
    have hm'_eq : m' = 3 * m := by dsimp [m', m]; rw [pow_succ']; ring
    have h3C : 3 ^ (j + 1) * C = 3 * m := by dsimp [m]; rw [pow_succ']; ring
    have hm_le : m ≤ sigma 1 m := by
      rw [sigma_one_apply]
      exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_rfl, hm_pos.ne'⟩)
    have hlo_le : lo ≤ H := by omega
    have hsplit : 3 ^ (j + 1) * sigma 1 C = 3 ^ (j + 1) * ∑ v ∈ C.properDivisors, v + 3 * m := by
      rw [← hCsum, mul_add, h3C]
    dsimp [hi1, H]; omega
  rw [hhi_eq] at hcov2
  apply coversAll_mono hcov2
  intro d hd
  rw [Finset.mem_insert] at hd
  rw [Nat.mem_properDivisors]
  rcases hd with rfl | hS1
  · refine ⟨⟨3, by dsimp [m', m]; rw [pow_succ']; ring⟩, ?_⟩
    have hm'_eq : m' = 3 * m := by dsimp [m', m]; rw [pow_succ']; ring
    omega
  · rcases hS1_mem d hS1 with hm_in | ⟨v, hv, rfl⟩
    · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hm_in
      have hm'_eq : m' = 3 * m := by dsimp [m', m]; rw [pow_succ']; ring
      exact ⟨hdvd.trans ⟨3, by omega⟩, by omega⟩
    · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hv
      exact ⟨mul_dvd_mul_left _ hdvd,
        Nat.mul_lt_mul_of_pos_left hlt (pow_pos (by decide : 0 < 3) _)⟩

private lemma coversAll_675 : CoversAll (27 * 5 ^ 2).properDivisors 23
    (sigma 1 (27 * 5 ^ 2) - 27 * 5 ^ 2 - 23) := by
  have hcap : sigma 1 (27 * 5 ^ 2) - 27 * 5 ^ 2 - 23 = 542 := by
    have h1 : 27 * 5 ^ 2 = 675 := by norm_num
    rw [h1, sigma_675]
  rw [hcap]
  exact check_seed_cert (27 * 5 ^ 2) 23 107 542
    [1, 3, 5, 9, 15, 25, 27, 45] [75, 135, 225]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma allInt_lift_five : ∀ k : ℕ, 2 ≤ k →
    CoversAll (27 * 5 ^ k).properDivisors 23 (sigma 1 (27 * 5 ^ k) - 27 * 5 ^ k - 23) →
    CoversAll (27 * 5 ^ (k + 1)).properDivisors 23
      (sigma 1 (27 * 5 ^ (k + 1)) - 27 * 5 ^ (k + 1) - 23) := by
  intro k hk hcov0
  set m := 27 * 5 ^ k
  set m' := 27 * 5 ^ (k + 1)
  set H := sigma 1 m - m
  have h5k25 : 25 ≤ 5 ^ k := (by norm_num : 25 ≤ 5 ^ 2).trans (Nat.pow_le_pow_right (by decide) hk)
  have hsig_m : sigma 1 m = 40 * powSum 5 k := by
    have h := sigma_three_pow_five_pow 3 k
    have h3 : (3 ^ 3 : ℕ) = 27 := by norm_num
    have hp3 : powSum 3 3 = 40 := by decide
    simpa only [h3, hp3] using h
  have hsig_m' : sigma 1 m' = 40 * powSum 5 (k + 1) := by
    have h := sigma_three_pow_five_pow 3 (k + 1)
    have h3 : (3 ^ 3 : ℕ) = 27 := by norm_num
    have hp3 : powSum 3 3 = 40 := by decide
    simpa only [h3, hp3] using h
  have hH_ge : 21 * 5 ^ k ≤ H := by
    have hps : 6 * 5 ^ k ≤ 5 * powSum 5 k := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have : 5 ^ (k' + 1) + 5 ^ k' ≤ powSum 5 (k' + 1) := by
        rw [powSum_succ]
        cases k' with
        | zero => simp [powSum_zero]
        | succ j => rw [powSum_succ]; omega
      rw [pow_succ'] at this ⊢; omega
    dsimp [H, m]; rw [hsig_m]; omega
  have hnot5 : ∀ d ∈ m.properDivisors, ¬ 5 ^ (k + 1) ∣ d := by
    intro d hd h5d
    have h5m : 5 ^ (k + 1) ∣ 27 * 5 ^ k := h5d.trans (Nat.mem_properDivisors.mp hd).1
    rw [pow_succ', mul_comm 5, mul_comm 27] at h5m
    have h527 : 5 ∣ 27 := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 5) k)).mp h5m
    omega
  set c := 5 ^ (k + 1)
  have hc_eq : c = 5 * 5 ^ k := by dsimp [c]; rw [pow_succ']
  have hf1 : c ∉ m.properDivisors := fun hm => hnot5 c hm dvd_rfl
  have hcov1 := coversAll_insert hcov0 hf1 (by omega)
  have hf2 : 3 * c ∉ insert c m.properDivisors := by
    rw [Finset.mem_insert]; rintro (heq | hm)
    · omega
    · exact hnot5 (3 * c) hm (dvd_mul_left c 3)
  have hcov2 := coversAll_insert hcov1 hf2 (by omega)
  have hf3 : m ∉ insert (3 * c) (insert c m.properDivisors) := by
    simp only [Finset.mem_insert]; rintro (heq | heq | hm)
    · have : 5 ^ (k + 1) ∣ 27 * 5 ^ k := ⟨3, by dsimp [m, c] at heq; linarith⟩
      rw [pow_succ', mul_comm 5, mul_comm 27] at this
      have : 5 ∣ 27 := (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 5) k)).mp this
      omega
    · dsimp [m] at heq; omega
    · exact (lt_irrefl m) (Nat.mem_properDivisors.mp hm).2
  have hcov3 := coversAll_insert hcov2 hf3 (by dsimp [m]; omega)
  have hf4 : 9 * c ∉ insert m (insert (3 * c) (insert c m.properDivisors)) := by
    simp only [Finset.mem_insert]; rintro (heq | heq | heq | hm)
    · dsimp [m] at heq; omega
    · omega
    · omega
    · exact hnot5 (9 * c) hm (dvd_mul_left c 9)
  have hcov4 := coversAll_insert hcov3 hf4 (by dsimp [m]; omega)
  have hhi : (H - 23) + c + 3 * c + m + 9 * c = sigma 1 m' - m' - 23 := by
    have hsig_diff : sigma 1 m' = sigma 1 m + 40 * c := by
      rw [hsig_m', hsig_m, powSum_succ]; dsimp [c]; ring
    have hm'_eq : m' = 5 * m := by dsimp [m', m]; rw [pow_succ']; ring
    have hm_le : m ≤ sigma 1 m := by dsimp [H] at hH_ge; omega
    have hH_ge' : 21 * 5 ^ k ≤ sigma 1 m - m := hH_ge
    dsimp [H]; omega
  rw [hhi] at hcov4
  apply coversAll_mono hcov4
  intro d hd
  simp only [Finset.mem_insert] at hd
  rw [Nat.mem_properDivisors]
  have hm'_eq : m' = 5 * m := by dsimp [m', m]; rw [pow_succ']; ring
  have hm'_c : m' = 27 * c := rfl
  rcases hd with rfl | rfl | rfl | rfl | hm_in
  · exact ⟨⟨3, by omega⟩, by omega⟩
  · exact ⟨⟨5, by omega⟩, by dsimp [m]; omega⟩
  · exact ⟨⟨9, by omega⟩, by omega⟩
  · exact ⟨⟨27, by omega⟩, by omega⟩
  · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hm_in
    exact ⟨hdvd.trans ⟨5, by omega⟩, by omega⟩

private lemma coversAll_3_9_five_pow {b : ℕ} (hb : 2 ≤ b) :
    CoversAll (3 ^ 9 * 5 ^ b).properDivisors 23
      (sigma 1 (3 ^ 9 * 5 ^ b) - 3 ^ 9 * 5 ^ b - 23) := by
  have hcov_27 : CoversAll (3 ^ 3 * 5 ^ b).properDivisors 23
      (sigma 1 (3 ^ 3 * 5 ^ b) - 3 ^ 3 * 5 ^ b - 23) := by
    obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
    have h3 : (3 ^ 3 : ℕ) = 27 := by norm_num
    rw [h3]; clear hb
    induction k with
    | zero => rw [Nat.zero_add]; exact coversAll_675
    | succ j ih => exact allInt_lift_five (j + 2) (by omega) ih
  have hcov_a : ∀ j, 3 ≤ j →
      CoversAll (3 ^ j * 5 ^ b).properDivisors 23
        (sigma 1 (3 ^ j * 5 ^ b) - 3 ^ j * 5 ^ b - 23) := by
    intro j hj
    obtain ⟨t, rfl⟩ : ∃ t, j = t + 3 := ⟨j - 3, by omega⟩
    clear hj
    induction t with
    | zero => simpa only [Nat.zero_add] using hcov_27
    | succ s ih =>
      have hcop3 : Nat.Coprime 3 (5 ^ b) := (by decide : Nat.Coprime 3 5).pow_right b
      have h5C : 5 ∣ 5 ^ b := dvd_pow_self 5 (by omega)
      have hC_prop : ∀ v ∈ (5 ^ b).properDivisors, 5 * v ≤ 5 ^ b := by
        intro v hv
        obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hv
        obtain ⟨u, _, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hdvd
        have hu : u < b := by
          by_contra! hge
          have : 5 ^ b ≤ 5 ^ u := Nat.pow_le_pow_right (by decide) hge
          omega
        calc 5 * 5 ^ u = 5 ^ (u + 1) := (pow_succ' 5 u).symm
          _ ≤ 5 ^ b := Nat.pow_le_pow_right (by decide) hu
      have h675 : 675 ≤ 3 ^ (s + 3) * 5 ^ b := by
        have h3 : 27 ≤ 3 ^ (s + 3) := (by norm_num : 27 ≤ 3 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by omega))
        have h5 : 25 ≤ 5 ^ b := (by norm_num : 25 ≤ 5 ^ 2).trans (Nat.pow_le_pow_right (by decide) hb)
        nlinarith only [h3, h5]
      have h16 : 16 * (3 ^ (s + 3) * 5 ^ b) ≤ 9 * sigma 1 (3 ^ (s + 3) * 5 ^ b) := by
        rw [sigma_three_pow_five_pow]
        exact sixteen_le_nine_sigma_three_five (s + 3) b (by omega) (by omega)
      simpa only [show s + 1 + 3 = (s + 3) + 1 by omega] using
        allInt_lift_three (pow_pos (by decide : 0 < 5) b) hcop3 h5C hC_prop le_rfl
          (s + 3) (by omega) h675 h16 ih
  exact hcov_a 9 (by decide)

private lemma coversAll_mul_add {S T : Finset ℕ} {lo M1 M2 q : ℕ}
    (hlo_pos : 1 ≤ lo) (hlo_le2 : lo ≤ M2) (hq : 1 ≤ q)
    (hS : CoversAll S lo M1) (hT : CoversAll T lo M2)
    (hstep : lo * q + lo ≤ M1 + 1)
    (hdisj : Disjoint S (T.image (· * q))) :
    CoversAll (S ∪ T.image (· * q)) lo (M1 + M2 * q) := by
  intro x hlo hhi
  by_cases hx1 : x ≤ M1
  · obtain ⟨s1, hs1, hsum1⟩ := hS x hlo hx1
    exact ⟨s1, hs1.trans Finset.subset_union_left, hsum1⟩
  · set t := min ((x - lo) / q) M2
    have hlo_le_div : lo ≤ (x - lo) / q := by
      rw [Nat.le_div_iff_mul_le (by omega)]; omega
    have ht_lo : lo ≤ t := le_min hlo_le_div hlo_le2
    have ht_hi : t ≤ M2 := min_le_right _ _
    have htq_le : t * q ≤ x - lo := by
      calc t * q ≤ ((x - lo) / q) * q := Nat.mul_le_mul_right q (min_le_left _ _)
        _ ≤ x - lo := Nat.div_mul_le_self (x - lo) q
    have hr_lo : lo ≤ x - t * q := by omega
    have hr_hi : x - t * q ≤ M1 := by
      by_cases hcmp : (x - lo) / q ≤ M2
      · have ht_eq : t = (x - lo) / q := min_eq_left hcmp
        rw [ht_eq]
        have hrem : (x - lo) - (x - lo) / q * q < q := by
          have h1 := Nat.div_add_mod (x - lo) q
          have h2 := Nat.mod_lt (x - lo) (by omega : 0 < q)
          have h3 : (x - lo) / q * q = q * ((x - lo) / q) := mul_comm _ _
          omega
        have hq_le : q ≤ lo * q := Nat.le_mul_of_pos_left q hlo_pos
        omega
      · have ht_eq : t = M2 := min_eq_right (by omega)
        rw [ht_eq]
        omega
    obtain ⟨s1, hs1, hsum1⟩ := hS (x - t * q) hr_lo hr_hi
    obtain ⟨s2, hs2, hsum2⟩ := hT t ht_lo ht_hi
    have hdisj12 : Disjoint s1 (s2.image (· * q)) :=
      Disjoint.mono hs1 (Finset.image_subset_image hs2) hdisj
    refine ⟨s1 ∪ s2.image (· * q), Finset.union_subset_union hs1 (Finset.image_subset_image hs2), ?_⟩
    rw [Finset.sum_union hdisj12, hsum1,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right (by omega) h),
      ← Finset.sum_mul, hsum2]
    omega

private lemma coversAll_mul_prime_pow {A q lo M e : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hcop : Nat.Coprime A q)
    (hlo_pos : 1 ≤ lo) (hlo_le : lo ≤ M)
    (hsub : S ⊆ A.properDivisors) (hcov : CoversAll S lo M)
    (hstep : lo * q + lo ≤ M + 1) :
    ∃ S' ⊆ (A * q ^ e).properDivisors, CoversAll S' lo (M * powSum q e) := by
  have hstep_pow : ∀ k : ℕ, lo * q ^ (k + 1) + lo ≤ M * powSum q k + 1 := by
    intro k
    induction k with
    | zero => simpa [powSum_zero] using hstep
    | succ k ih =>
      have h1 : lo * q ^ (k + 1 + 1) = (lo * q ^ (k + 1)) * q := by rw [pow_succ]; ring
      have h2 := powSum_rec q k
      have hq_le : q ≤ M := by
        have : q ≤ lo * q := Nat.le_mul_of_pos_left q hlo_pos
        omega
      have hmul : (lo * q ^ (k + 1) + lo) * q ≤ (M * powSum q k + 1) * q :=
        Nat.mul_le_mul_right q ih
      have hlo_q : lo ≤ lo * q := Nat.le_mul_of_pos_right lo hq.pos
      rw [h1, h2]
      nlinarith only [hmul, hlo_q, hq_le]
  induction e with
  | zero =>
    exact ⟨S, by simpa using hsub, by simpa [powSum_zero] using hcov⟩
  | succ k ih =>
    obtain ⟨Sk, hSk_sub, hSk_cov⟩ := ih
    have hdisj : Disjoint Sk (S.image (· * q ^ (k + 1))) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rw [Finset.mem_image] at hd2
      obtain ⟨a, _, rfl⟩ := hd2
      have hdvd : a * q ^ (k + 1) ∣ A * q ^ k := (Nat.mem_properDivisors.mp (hSk_sub hd1)).1
      have hq1 : q ^ (k + 1) ∣ A * q ^ k := (dvd_mul_left _ a).trans hdvd
      rw [pow_succ', mul_comm q, mul_comm A] at hq1
      have hqA : q ∣ A := (Nat.mul_dvd_mul_iff_left (pow_pos hq.pos k)).mp hq1
      have := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqA dvd_rfl)
      have := hq.two_le; omega
    have hcov' := coversAll_mul_add hlo_pos hlo_le (pow_pos hq.pos (k + 1)) hSk_cov hcov (hstep_pow k) hdisj
    refine ⟨Sk ∪ S.image (· * q ^ (k + 1)), ?_, ?_⟩
    · intro d hd
      rw [Finset.mem_union] at hd
      rw [Nat.mem_properDivisors]
      rcases hd with h1 | h2
      · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp (hSk_sub h1)
        exact ⟨hdvd.trans ⟨q, by rw [pow_succ]; ring⟩,
          lt_of_lt_of_le hlt (by rw [pow_succ, ← mul_assoc]; exact Nat.le_mul_of_pos_right _ hq.pos)⟩
      · rw [Finset.mem_image] at h2
        obtain ⟨a, ha, rfl⟩ := h2
        obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp (hsub ha)
        exact ⟨mul_dvd_mul_right hdvd _,
          Nat.mul_lt_mul_of_pos_right hlt (pow_pos hq.pos (k + 1))⟩
    · have heq : M * powSum q k + M * q ^ (k + 1) = M * powSum q (k + 1) := by
        rw [powSum_succ, mul_add]
      rwa [heq] at hcov'

private lemma no_bad_prefix_coversAll {n b P sigP pj : ℕ} {fs rem : List (ℕ × ℕ)}
    (hbound : n < 10 ^ 21) (hb : 2 ≤ b)
    (hP_eq : P = 3 ^ 9 * 5 ^ b * prodVal fs)
    (hsigP_eq : sigP = powSum 3 9 * powSum 5 b * sigVal fs)
    (hn_eq : n = P * prodVal rem)
    (hrem_fac : ∀ x ∈ rem, x.1.Prime ∧ 1 ≤ x.2)
    (hpj_le : ∀ x ∈ rem, pj ≤ x.1)
    (hpj_gt : 7 * sigP < 442 * pj)
    (hfs_fac : ∀ x ∈ fs, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2)
    (hkr : (fs.length = 1 ∧ rem.length = 6) ∨
           (fs.length = 2 ∧ rem.length = 5) ∨
           (fs.length = 3 ∧ rem.length = 4) ∨
           (fs.length = 4 ∧ rem.length = 3) ∨
           (fs.length = 5 ∧ rem.length = 2) ∨
           (fs.length = 6 ∧ rem.length = 1)) : False := by
  set r := rem.length
  have h16P : 16 * P ≤ 9 * sigP := by
    rw [hP_eq, hsigP_eq]
    have h1 := sixteen_le_nine_sigma_three_five 9 b (by decide) (by omega)
    have h2 := prodVal_le_sigVal fs
    calc 16 * (3 ^ 9 * 5 ^ b * prodVal fs) = 16 * (3 ^ 9 * 5 ^ b) * prodVal fs := by ring
      _ ≤ 9 * (powSum 3 9 * powSum 5 b) * sigVal fs := Nat.mul_le_mul h1 h2
      _ = 9 * (powSum 3 9 * powSum 5 b * sigVal fs) := by ring
  have h56P : 56 * P < 1989 * pj := by omega
  have hrem_pow : pj ^ r ≤ prodVal rem := by
    have h1 : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, pj ≤ x.1 ∧ 1 ≤ x.2) → pj ^ l.length ≤ prodVal l := by
      intro l hl
      induction l with
      | nil => simp [prodVal]
      | cons x tl ih =>
        simp only [List.length_cons, pow_succ', prodVal_cons]
        have hx := hl x (by simp)
        have hle1 : pj ≤ x.1 ^ x.2 := hx.1.trans (Nat.le_self_pow (by omega) x.1)
        exact Nat.mul_le_mul hle1 (ih fun y hy => hl y (by simp [hy]))
    exact h1 rem (fun x hx => ⟨hpj_le x hx, (hrem_fac x hx).2⟩)
  have hP_pj_lt : P * pj ^ r < 10 ^ 21 := by
    have h1 : P * pj ^ r ≤ P * prodVal rem := Nat.mul_le_mul_left P hrem_pow
    omega
  have hpow_P : 56 ^ r * P ^ (r + 1) < 1989 ^ r * 10 ^ 21 := by
    have h1 : (56 * P) ^ r ≤ (1989 * pj) ^ r := Nat.pow_le_pow_left h56P.le r
    rw [mul_pow, mul_pow] at h1
    have h2 : P * (56 ^ r * P ^ r) ≤ P * (1989 ^ r * pj ^ r) := Nat.mul_le_mul_left P h1
    have h3 : 1989 ^ r * (P * pj ^ r) < 1989 ^ r * 10 ^ 21 :=
      Nat.mul_lt_mul_of_pos_left hP_pj_lt (by positivity)
    calc 56 ^ r * P ^ (r + 1) = P * (56 ^ r * P ^ r) := by rw [pow_succ']; ring
      _ ≤ P * (1989 ^ r * pj ^ r) := h2
      _ = 1989 ^ r * (P * pj ^ r) := by ring
      _ < 1989 ^ r * 10 ^ 21 := h3
  have h3a : (3 ^ 9 : ℕ) = 19683 := by norm_num
  have h5b : 25 ≤ 5 ^ b := (by norm_num : 25 ≤ 5 ^ 2).trans (Nat.pow_le_pow_right (by decide) hb)
  have hfs11 : 11 ^ fs.length ≤ prodVal fs :=
    eleven_pow_le_prodVal (fun x hx => ⟨(hfs_fac x hx).2.1, (hfs_fac x hx).2.2⟩)
  have hP_lo : 492075 * 11 ^ fs.length ≤ P := by
    rw [hP_eq, h3a]
    have h35 : 492075 ≤ 19683 * 5 ^ b := by nlinarith only [h5b]
    exact Nat.mul_le_mul h35 hfs11
  rcases hkr with ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 5412825 ^ 7 ≤ P ^ 7 := Nat.pow_le_pow_left (by omega) 7
    norm_num at h1 hpow_P; omega
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 59541075 ^ 6 ≤ P ^ 6 := Nat.pow_le_pow_left (by omega) 6
    norm_num at h1 hpow_P; omega
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 654951825 ^ 5 ≤ P ^ 5 := Nat.pow_le_pow_left (by omega) 5
    norm_num at h1 hpow_P; omega
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 7204470075 ^ 4 ≤ P ^ 4 := Nat.pow_le_pow_left (by omega) 4
    norm_num at h1 hpow_P; omega
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 79249170825 ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at h1 hpow_P; omega
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 871740879075 ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left (by omega) 2
    norm_num at h1 hpow_P; omega

private lemma close_branch2a_coversAll {n b : ℕ} {tail7 : List (ℕ × ℕ)}
    (hbound : n < 10 ^ 21) (ha : n.Abundant) (hb : 2 ≤ b)
    (hD23 : 23 ≤ sigma 1 n - 2 * n)
    (hD_lt : sigma 1 n - 2 * n < powSum 5 b * sigVal tail7)
    (hlen : tail7.length = 7)
    (hpw : tail7.Pairwise (fun x y => x.1 < y.1))
    (hfac : ∀ x ∈ tail7, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2)
    (hp3_le97 : ∀ x tl, tail7 = x :: tl → x.1 ≤ 97)
    (hcop_AB : Nat.Coprime (3 ^ 9 * 5 ^ b) (prodVal tail7))
    (hn_eq : n = (3 ^ 9 * 5 ^ b) * prodVal tail7) :
    n.Pseudoperfect := by
  set A := 3 ^ 9 * 5 ^ b
  set M := sigma 1 A - A - 23
  have hA_ge : 492075 ≤ A := by
    have h5 : 25 ≤ 5 ^ b := (by norm_num : 25 ≤ 5 ^ 2).trans (Nat.pow_le_pow_right (by decide) hb)
    dsimp [A]; nlinarith only [h5]
  have h16A : 16 * A ≤ 9 * sigma 1 A := by
    change 16 * (3 ^ 9 * 5 ^ b) ≤ 9 * sigma 1 (3 ^ 9 * 5 ^ b)
    rw [sigma_three_pow_five_pow]
    exact sixteen_le_nine_sigma_three_five 9 b (by decide) (by omega)
  have hlo_le_M : 23 ≤ M := by dsimp [M]; omega
  have h7sigA : 7 * sigma 1 A ≤ 17 * M := by dsimp [M]; omega
  have hcovA : CoversAll A.properDivisors 23 M := coversAll_3_9_five_pow hb
  have hlift : ∀ (pre suf : List (ℕ × ℕ)), tail7 = pre ++ suf →
      ∃ S ⊆ (A * prodVal pre).properDivisors, CoversAll S 23 (M * sigVal pre) := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil =>
      intro _ _
      exact ⟨A.properDivisors, by simp [prodVal], by simpa [sigVal] using hcovA⟩
    | append_singleton pre x ih =>
      intro suf hsplit
      have hsplit' : tail7 = pre ++ (x :: suf) := by simpa [List.append_assoc] using hsplit
      obtain ⟨S, hS_sub, hS_cov⟩ := ih (x :: suf) hsplit'
      have hx_mem : x ∈ tail7 := by rw [hsplit']; simp
      have hxf := hfac x hx_mem
      have hcop_pre_x : Nat.Coprime (A * prodVal pre) x.1 := by
        apply Nat.Coprime.mul_left
        · have hdvd : x.1 ∣ prodVal tail7 := by
            rw [hsplit']; simp only [prodVal, List.map_append, List.map_cons,
              List.prod_append, List.prod_cons]
            exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self x.1 (by omega)) _) _
          exact hcop_AB.coprime_dvd_right hdvd
        · apply Nat.Coprime.symm
          apply coprime_of_lt_primes
          intro y hy
          have hy_lt : y.1 < x.1 := by
            rw [hsplit', List.pairwise_append] at hpw
            exact hpw.2.2 y hy x (by simp)
          exact (Nat.coprime_primes hxf.1 (hfac y (by rw [hsplit']; exact List.mem_append_left _ hy)).1).mpr
            (ne_of_gt hy_lt)
      have hstep_x : 23 * x.1 + 23 ≤ M * sigVal pre + 1 := by
        by_cases hpre0 : pre = []
        · subst hpre0
          simp only [List.nil_append] at hsplit'
          have hx97 := hp3_le97 x suf hsplit'
          simp only [sigVal, List.map_nil, List.prod_nil, mul_one]
          dsimp [M]; omega
        · by_contra! hgt
          set P := A * prodVal pre
          set sigP := sigma 1 A * sigVal pre
          have hsigP_eq : sigP = powSum 3 9 * powSum 5 b * sigVal pre := by
            change sigma 1 (3 ^ 9 * 5 ^ b) * sigVal pre = _
            rw [sigma_three_pow_five_pow]
          have h7sigP : 7 * sigP < 442 * x.1 := by
            have h1 : 7 * sigP ≤ 17 * (M * sigVal pre) := by
              dsimp [sigP]
              calc 7 * (sigma 1 A * sigVal pre) = (7 * sigma 1 A) * sigVal pre := by ring
                _ ≤ (17 * M) * sigVal pre := Nat.mul_le_mul_right _ h7sigA
                _ = 17 * (M * sigVal pre) := by ring
            have hx11 : 11 ≤ x.1 := hxf.2.1
            omega
          set rem := x :: suf
          have hn_rem : n = P * prodVal rem := by
            rw [hn_eq, hsplit']; dsimp [P, rem]
            simp [prodVal, List.map_append, List.prod_append, mul_assoc]
          have hrem_fac : ∀ y ∈ rem, y.1.Prime ∧ 1 ≤ y.2 := by
            intro y hy
            have hf := hfac y (by rw [hsplit']; exact List.mem_append_right _ hy)
            exact ⟨hf.1, hf.2.2⟩
          have hx_le : ∀ y ∈ rem, x.1 ≤ y.1 := by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | h1
            · exact le_rfl
            · rw [hsplit', List.pairwise_append] at hpw
              exact le_of_lt ((List.pairwise_cons.mp hpw.2.1).1 y h1)
          have hpre_pos : 1 ≤ pre.length := List.length_pos_of_ne_nil hpre0
          have hlen_sum : pre.length + rem.length = 7 := by
            have h1 : tail7.length = pre.length + rem.length := by rw [hsplit', List.length_append]
            omega
          have hrem_len : 1 ≤ rem.length := by simp [rem]
          have hkr : (pre.length = 1 ∧ rem.length = 6) ∨
              (pre.length = 2 ∧ rem.length = 5) ∨
              (pre.length = 3 ∧ rem.length = 4) ∨
              (pre.length = 4 ∧ rem.length = 3) ∨
              (pre.length = 5 ∧ rem.length = 2) ∨
              (pre.length = 6 ∧ rem.length = 1) := by omega
          exact no_bad_prefix_coversAll hbound hb rfl hsigP_eq hn_rem hrem_fac hx_le h7sigP
            (fun y hy => hfac y (by rw [hsplit']; exact List.mem_append_left _ hy)) hkr
      have hlo_le_pre : 23 ≤ M * sigVal pre := by
        have h1 : 1 ≤ sigVal pre := by
          have := prodVal_pos (fs := pre) (fun y hy => (hfac y (by rw [hsplit']; exact List.mem_append_left _ hy)).1.pos)
          have := prodVal_le_sigVal pre
          omega
        nlinarith only [hlo_le_M, h1]
      obtain ⟨S', hS'_sub, hS'_cov⟩ := coversAll_mul_prime_pow hxf.1 hcop_pre_x
        (by decide) hlo_le_pre hS_sub hS_cov hstep_x
      refine ⟨S', ?_, ?_⟩
      · simpa only [prodVal, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hS'_sub
      · simpa only [sigVal, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hS'_cov
  obtain ⟨Sn, hSn_sub, hSn_cov⟩ := hlift tail7 [] (by simp)
  rw [← hn_eq] at hSn_sub
  have h5_le_M : powSum 5 b ≤ M := by
    have hps := powSum_mul_sub_one 5 b (by decide)
    rw [pow_succ'] at hps
    have hA_val : A = 19683 * 5 ^ b := by dsimp [A]
    dsimp [M]; omega
  have hD_le : sigma 1 n - 2 * n ≤ M * sigVal tail7 :=
    le_trans hD_lt.le (Nat.mul_le_mul_right _ h5_le_M)
  obtain ⟨s, hs, hsum⟩ := hSn_cov (sigma 1 n - 2 * n) hD23 hD_le
  have hab : 2 * n < sigma 1 n := by
    unfold Nat.Abundant at ha
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  exact pseudo_of_excess ha.pos (hs.trans hSn_sub) (by omega)

/- Part 5: Prime-tail ceiling helper (for p3 <= 97) -/

private def noPrimeBetween (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun i => !decide (Nat.Prime (lo + i))

private def primesComplete : List ℕ → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest =>
    decide (p < q) && noPrimeBetween (p + 1) q && primesComplete (q :: rest)

private lemma primesComplete_tail {p : ℕ} {ps : List ℕ}
    (h : primesComplete (p :: ps) = true) : primesComplete ps = true := by
  cases ps with
  | nil => rfl
  | cons q rest =>
    simp only [primesComplete, Bool.and_eq_true] at h
    exact h.2

private lemma next_prime_ge {p q r : ℕ} {rest : List ℕ}
    (hcomp : primesComplete (p :: q :: rest) = true) (hr : r.Prime) (hpr : p < r) :
    q ≤ r := by
  simp only [primesComplete, Bool.and_eq_true, decide_eq_true_eq] at hcomp
  by_contra! hlt
  have hnb := List.all_eq_true.mp hcomp.1.2 (r - (p + 1)) (List.mem_range.mpr (by omega))
  have heq : p + 1 + (r - (p + 1)) = r := by omega
  rw [heq] at hnb
  simp [hr] at hnb

private lemma tail_bound_of_complete :
    ∀ {ps qs : List ℕ},
      primesComplete ps = true →
      qs.Pairwise (· < ·) →
      (∀ q ∈ qs, q.Prime) →
      (∀ a ∈ ps.head?, ∀ b ∈ qs.head?, a ≤ b) →
      qs.length ≤ ps.length →
      List.Forall₂ (· ≤ ·) (ps.take qs.length) qs
  | _, [], _, _, _, _, _ => by simp
  | [], _ :: _, _, _, _, _, hlen => by simp at hlen
  | p :: ps, q :: qs, hcomp, hpw, hpr, hhead, hlen => by
    simp only [List.length_cons, List.take_succ_cons]
    have hpq : p ≤ q := hhead p rfl q rfl
    apply List.Forall₂.cons hpq
    apply tail_bound_of_complete (primesComplete_tail hcomp) (List.pairwise_cons.mp hpw).2
      (fun r hr => hpr r (by simp [hr]))
    · intro a ha b hb
      cases ps with
      | nil => simp at ha
      | cons p' ps' =>
        cases qs with
        | nil => simp at hb
        | cons q' qs' =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
          subst ha; subst hb
          have hqq' : q < q' := (List.pairwise_cons.mp hpw).1 q' (by simp)
          exact next_prime_ge hcomp (hpr q' (by simp)) (lt_of_le_of_lt hpq hqq')
    · simp only [List.length_cons] at hlen; omega

private lemma prod_le_prodVal :
    ∀ {rs : List ℕ} {fs : List (ℕ × ℕ)},
      List.Forall₂ (· ≤ ·) rs (fs.map Prod.fst) →
      (∀ x ∈ fs, 1 ≤ x.2) →
      rs.prod ≤ prodVal fs
  | [], [], _, _ => by simp [prodVal]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | r :: rs, x :: fs, h, he => by
    simp only [List.map_cons, List.forall₂_cons] at h
    rw [List.prod_cons, prodVal_cons]
    have hx : r ≤ x.1 ^ x.2 := h.1.trans (Nat.le_self_pow (by have := he x (by simp); omega) x.1)
    exact Nat.mul_le_mul hx (prod_le_prodVal h.2 fun y hy => he y (by simp [hy]))

private lemma ceiling_list_lt :
    ∀ {rs : List ℕ} {fs : List (ℕ × ℕ)},
      rs ≠ [] →
      (∀ r ∈ rs, 2 ≤ r) →
      List.Forall₂ (· ≤ ·) rs (fs.map Prod.fst) →
      (rs.map (· - 1)).prod * sigVal fs < rs.prod * prodVal fs
  | [], _, hne, _, _ => absurd rfl hne
  | r :: rs', fs, _, hr, h => by
    cases fs with
    | nil => simp at h
    | cons x fs' =>
      simp only [List.map_cons, List.forall₂_cons] at h
      simp only [List.map_cons, List.prod_cons, sigVal_cons, prodVal_cons]
      have hstep : (r - 1) * powSum x.1 x.2 < r * x.1 ^ x.2 :=
        powSum_ceiling (hr r (by simp)) h.1
      cases rs' with
      | nil =>
        cases fs' with
        | nil => simpa [sigVal, prodVal] using hstep
        | cons _ _ => simp at h
      | cons r' rs'' =>
        have hih := ceiling_list_lt (by simp) (fun y hy => hr y (by simp [hy])) h.2
        calc ((r - 1) * ((r' :: rs'').map (· - 1)).prod) * (powSum x.1 x.2 * sigVal fs')
            = ((r - 1) * powSum x.1 x.2) * (((r' :: rs'').map (· - 1)).prod * sigVal fs') := by ring
          _ < (r * x.1 ^ x.2) * ((r' :: rs'').prod * prodVal fs') :=
            Nat.mul_lt_mul_of_lt_of_lt hstep hih
          _ = (r * (r' :: rs'').prod) * (x.1 ^ x.2 * prodVal fs') := by ring

private lemma ceiling_list_e1_le :
    ∀ {rs : List ℕ} {fs : List (ℕ × ℕ)},
      List.Forall₂ (· ≤ ·) rs (fs.map Prod.fst) →
      (∀ x ∈ fs, x.2 = 1) →
      rs.prod * sigVal fs ≤ (rs.map (· + 1)).prod * prodVal fs
  | [], [], _, _ => by simp [sigVal, prodVal]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | r :: rs', x :: fs', h, he1 => by
    simp only [List.map_cons, List.forall₂_cons] at h
    simp only [List.map_cons, List.prod_cons, sigVal_cons, prodVal_cons]
    have hx1 : x.2 = 1 := he1 x (by simp)
    rw [hx1, powSum_one, pow_one]
    have hstep : r * (1 + x.1) ≤ (r + 1) * x.1 := by nlinarith only [h.1]
    have hih := ceiling_list_e1_le h.2 (fun y hy => he1 y (by simp [hy]))
    calc (r * rs'.prod) * ((1 + x.1) * sigVal fs')
        = (r * (1 + x.1)) * (rs'.prod * sigVal fs') := by ring
      _ ≤ ((r + 1) * x.1) * ((rs'.map (· + 1)).prod * prodVal fs') := Nat.mul_le_mul hstep hih
      _ = ((r + 1) * (rs'.map (· + 1)).prod) * (x.1 * prodVal fs') := by ring

/- Part 6: Subbranch 2c (not 3 | sigma(n), D in {2, 22}) -- 6,150-node kernel DFS -/

private def primesAll : List ℕ :=
  [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 73, 79, 83, 89, 97, 101,
   103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179]

private def primesE1 : List ℕ :=
  [13, 31, 37, 43, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271,
   277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547,
   571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823,
   853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117,
   1123, 1153, 1171, 1201, 1213, 1231, 1237]

private def decHasFactorFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else decHasFactorFrom n (d + 2) fuel

private def decIsPrime (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else !decHasFactorFrom n 3 (n / 2 + 1)

private lemma decHasFactorFrom_false_of_prime {n : ℕ} (hn : n.Prime) :
    ∀ fuel d, 3 ≤ d → d + 2 * fuel > n → decHasFactorFrom n d (fuel + 1) = false
  | 0, d, hd, hbig => by
    unfold decHasFactorFrom
    have hgt : d * d > n := by nlinarith only [hd, hbig]
    simp [hgt]
  | fuel + 1, d, hd, hbig => by
    unfold decHasFactorFrom
    by_cases hgt : d * d > n
    · simp [hgt]
    · simp only [hgt, ↓reduceIte]
      have hndvd : ¬ d ∣ n := by
        intro hdvd
        rcases hn.eq_one_or_self_of_dvd d hdvd with h1 | rfl
        · omega
        · nlinarith only [hd, hgt]
      have hmod : (n % d == 0) = false := beq_false_of_ne (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
      simp only [hmod, Bool.false_eq_true, ↓reduceIte]
      exact decHasFactorFrom_false_of_prime hn fuel (d + 2) (by omega) (by omega)

private lemma decIsPrime_of_prime {n : ℕ} (hn : n.Prime) : decIsPrime n = true := by
  unfold decIsPrime
  have h2 : ¬ n < 2 := by have := hn.two_le; omega
  simp only [h2, ↓reduceIte]
  by_cases heq2 : n = 2
  · subst heq2; rfl
  · have hb2 : (n == 2) = false := beq_false_of_ne heq2
    simp only [hb2, Bool.false_eq_true, ↓reduceIte]
    have hnot2 : ¬ 2 ∣ n := by
      intro hdvd
      rcases hn.eq_one_or_self_of_dvd 2 hdvd with h1 | h2'
      · omega
      · exact heq2 h2'.symm
    have hmod2 : (n % 2 == 0) = false := beq_false_of_ne (fun h => hnot2 (Nat.dvd_of_mod_eq_zero h))
    simp only [hmod2, Bool.false_eq_true, ↓reduceIte]
    rw [decHasFactorFrom_false_of_prime hn (n / 2) 3 le_rfl (by omega)]
    rfl

private def noPrimesAllBetween (lo hi : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if lo ≥ hi then true
    else if lo != 61 && decIsPrime lo then false
    else noPrimesAllBetween (lo + 1) hi fuel

private def allComplete : List ℕ → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest =>
    decide (p < q) && noPrimesAllBetween (p + 1) q (q - p) && allComplete (q :: rest)

private def noPrimesE1Between (lo hi : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if lo ≥ hi then true
    else if lo != 61 && lo % 3 == 1 && lo % 5 != 4 && decIsPrime lo then false
    else noPrimesE1Between (lo + 1) hi fuel

private def e1Complete : List ℕ → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest =>
    decide (p < q) && noPrimesE1Between (p + 1) q (q - p) && e1Complete (q :: rest)

private lemma noPrimesAllBetween_spec :
    ∀ fuel lo hi, noPrimesAllBetween lo hi fuel = true →
      ∀ r, lo ≤ r → r < hi → r.Prime → r ≠ 61 → False
  | 0, _, _, h, _, _, _, _, _ => by simp [noPrimesAllBetween] at h
  | fuel + 1, lo, hi, h, r, hlo, hhi, hpr, h61 => by
    unfold noPrimesAllBetween at h
    by_cases hge : lo ≥ hi
    · omega
    · simp only [hge, ↓reduceIte] at h
      by_cases hbad : (lo != 61 && decIsPrime lo) = true
      · simp [hbad] at h
      · simp only [hbad] at h
        by_cases heq : r = lo
        · subst heq
          have hb : (r != 61 && decIsPrime r) = true := by
            simp [bne_iff_ne, h61, decIsPrime_of_prime hpr]
          exact hbad hb
        · exact noPrimesAllBetween_spec fuel (lo + 1) hi h r (by omega) hhi hpr h61

private lemma noPrimesE1Between_spec :
    ∀ fuel lo hi, noPrimesE1Between lo hi fuel = true →
      ∀ r, lo ≤ r → r < hi → r.Prime → r ≠ 61 → r % 3 = 1 → r % 5 ≠ 4 → False
  | 0, _, _, h, _, _, _, _, _, _, _ => by simp [noPrimesE1Between] at h
  | fuel + 1, lo, hi, h, r, hlo, hhi, hpr, h61, hm3, hm5 => by
    unfold noPrimesE1Between at h
    by_cases hge : lo ≥ hi
    · omega
    · simp only [hge, ↓reduceIte] at h
      by_cases hbad : (lo != 61 && lo % 3 == 1 && lo % 5 != 4 && decIsPrime lo) = true
      · simp [hbad] at h
      · simp only [hbad] at h
        by_cases heq : r = lo
        · subst heq
          have hb : (r != 61 && r % 3 == 1 && r % 5 != 4 && decIsPrime r) = true := by
            simp [bne_iff_ne, h61, hm3, hm5, decIsPrime_of_prime hpr]
          exact hbad hb
        · exact noPrimesE1Between_spec fuel (lo + 1) hi h r (by omega) hhi hpr h61 hm3 hm5

private lemma allComplete_tail {p : ℕ} {ps : List ℕ} (h : allComplete (p :: ps) = true) :
    allComplete ps = true := by
  cases ps with
  | nil => rfl
  | cons q rest => simp only [allComplete, Bool.and_eq_true] at h; exact h.2

private lemma e1Complete_tail {p : ℕ} {ps : List ℕ} (h : e1Complete (p :: ps) = true) :
    e1Complete ps = true := by
  cases ps with
  | nil => rfl
  | cons q rest => simp only [e1Complete, Bool.and_eq_true] at h; exact h.2

private lemma next_all_ge {p q r : ℕ} {rest : List ℕ}
    (hcomp : allComplete (p :: q :: rest) = true) (hr : r.Prime) (h61 : r ≠ 61) (hpr : p < r) :
    q ≤ r := by
  simp only [allComplete, Bool.and_eq_true, decide_eq_true_eq] at hcomp
  by_contra! hlt
  exact noPrimesAllBetween_spec (q - p) (p + 1) q hcomp.1.2 r (by omega) hlt hr h61

private lemma next_e1_ge {p q r : ℕ} {rest : List ℕ}
    (hcomp : e1Complete (p :: q :: rest) = true) (hr : r.Prime) (h61 : r ≠ 61)
    (hm3 : r % 3 = 1) (hm5 : r % 5 ≠ 4) (hpr : p < r) : q ≤ r := by
  simp only [e1Complete, Bool.and_eq_true, decide_eq_true_eq] at hcomp
  by_contra! hlt
  exact noPrimesE1Between_spec (q - p) (p + 1) q hcomp.1.2 r (by omega) hlt hr h61 hm3 hm5

private lemma tail_bound_all :
    ∀ {ps qs : List ℕ},
      allComplete ps = true →
      qs.Pairwise (· < ·) →
      (∀ q ∈ qs, q.Prime ∧ q ≠ 61) →
      (∀ a ∈ ps.head?, ∀ b ∈ qs.head?, a ≤ b) →
      qs.length ≤ ps.length →
      List.Forall₂ (· ≤ ·) (ps.take qs.length) qs
  | _, [], _, _, _, _, _ => by simp
  | [], _ :: _, _, _, _, _, hlen => by simp at hlen
  | p :: ps, q :: qs, hcomp, hpw, hpr, hhead, hlen => by
    simp only [List.length_cons, List.take_succ_cons]
    have hpq : p ≤ q := hhead p rfl q rfl
    apply List.Forall₂.cons hpq
    apply tail_bound_all (allComplete_tail hcomp) (List.pairwise_cons.mp hpw).2
      (fun r hr => hpr r (by simp [hr]))
    · intro a ha b hb
      cases ps with
      | nil => simp at ha
      | cons p' ps' =>
        cases qs with
        | nil => simp at hb
        | cons q' qs' =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
          subst ha; subst hb
          have hqq' : q < q' := (List.pairwise_cons.mp hpw).1 q' (by simp)
          have hq' := hpr q' (by simp)
          exact next_all_ge hcomp hq'.1 hq'.2 (lt_of_le_of_lt hpq hqq')
    · simp only [List.length_cons] at hlen; omega

private lemma tail_bound_e1 :
    ∀ {ps qs : List ℕ},
      e1Complete ps = true →
      qs.Pairwise (· < ·) →
      (∀ q ∈ qs, q.Prime ∧ q ≠ 61 ∧ q % 3 = 1 ∧ q % 5 ≠ 4) →
      (∀ a ∈ ps.head?, ∀ b ∈ qs.head?, a ≤ b) →
      qs.length ≤ ps.length →
      List.Forall₂ (· ≤ ·) (ps.take qs.length) qs
  | _, [], _, _, _, _, _ => by simp
  | [], _ :: _, _, _, _, _, hlen => by simp at hlen
  | p :: ps, q :: qs, hcomp, hpw, hpr, hhead, hlen => by
    simp only [List.length_cons, List.take_succ_cons]
    have hpq : p ≤ q := hhead p rfl q rfl
    apply List.Forall₂.cons hpq
    apply tail_bound_e1 (e1Complete_tail hcomp) (List.pairwise_cons.mp hpw).2
      (fun r hr => hpr r (by simp [hr]))
    · intro a ha b hb
      cases ps with
      | nil => simp at ha
      | cons p' ps' =>
        cases qs with
        | nil => simp at hb
        | cons q' qs' =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
          subst ha; subst hb
          have hqq' : q < q' := (List.pairwise_cons.mp hpw).1 q' (by simp)
          have hq' := hpr q' (by simp)
          exact next_e1_ge hcomp hq'.1 hq'.2.1 hq'.2.2.1 hq'.2.2.2 (lt_of_le_of_lt hpq hqq')
    · simp only [List.length_cons] at hlen; omega

private def prodTake : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | _ + 1, [] => 0
  | k + 1, p :: rest => p * prodTake k rest

private lemma prodTake_zero_of_lt : ∀ k ps, ps.length < k → prodTake k ps = 0
  | 0, _, h => by omega
  | _ + 1, [], _ => rfl
  | k + 1, p :: rest, h => by
    simp only [prodTake, prodTake_zero_of_lt k rest (by simp only [List.length_cons] at h; omega), mul_zero]

private lemma prodTake_eq : ∀ k ps, k ≤ ps.length → prodTake k ps = (ps.take k).prod
  | 0, _, _ => by simp [prodTake]
  | _ + 1, [], h => by simp at h
  | k + 1, p :: rest, h => by
    simp only [prodTake, List.take_succ_cons, List.prod_cons]
    rw [prodTake_eq k rest (by simp only [List.length_cons] at h; omega)]

private def ratioAllLoop : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, num, den => decide (num ≤ den)
  | _ + 1, [], _, _ => false
  | k + 1, p :: rest, num, den => ratioAllLoop k rest (num * p) (den * (p - 1))

private lemma ratioAllLoop_spec :
    ∀ k ps num den, ratioAllLoop k ps num den = true →
      k ≤ ps.length ∧ num * (ps.take k).prod ≤ den * ((ps.take k).map (· - 1)).prod
  | 0, _, num, den, h => by simpa [ratioAllLoop] using h
  | _ + 1, [], _, _, h => by simp [ratioAllLoop] at h
  | k + 1, p :: rest, num, den, h => by
    obtain ⟨hlen, hle⟩ := ratioAllLoop_spec k rest (num * p) (den * (p - 1)) h
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    simp only [List.take_succ_cons, List.map_cons, List.prod_cons]
    calc num * (p * (rest.take k).prod) = (num * p) * (rest.take k).prod := by ring
      _ ≤ (den * (p - 1)) * ((rest.take k).map (· - 1)).prod := hle
      _ = den * ((p - 1) * ((rest.take k).map (· - 1)).prod) := by ring

private def ratioE1Loop : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, num, den => decide (num ≤ den)
  | _ + 1, [], _, _ => false
  | k + 1, p :: rest, num, den => ratioE1Loop k rest (num * (p + 1)) (den * p)

private lemma ratioE1Loop_spec :
    ∀ k ps num den, ratioE1Loop k ps num den = true →
      k ≤ ps.length ∧ num * ((ps.take k).map (· + 1)).prod ≤ den * (ps.take k).prod
  | 0, _, num, den, h => by simpa [ratioE1Loop] using h
  | _ + 1, [], _, _, h => by simp [ratioE1Loop] at h
  | k + 1, p :: rest, num, den, h => by
    obtain ⟨hlen, hle⟩ := ratioE1Loop_spec k rest (num * (p + 1)) (den * p) h
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    simp only [List.take_succ_cons, List.map_cons, List.prod_cons]
    calc num * ((p + 1) * ((rest.take k).map (· + 1)).prod)
        = (num * (p + 1)) * ((rest.take k).map (· + 1)).prod := by ring
      _ ≤ (den * p) * (rest.take k).prod := hle
      _ = den * (p * (rest.take k).prod) := by ring

private def checkK1D (P S diff minP D : ℕ) : Bool :=
  if decide (S ≤ D) then true
  else if (S - D) % diff != 0 then true
  else
    let p9 := (S - D) / diff
    if decide (p9 < minP) || decide (NMAX < P * p9) || ((1 + p9) % 3 == 0) || ((1 + p9) % 5 == 0) then true
    else false

private def checkK1 (P S minP : ℕ) (e1Only : Bool) : Bool :=
  if decide (2 * P ≤ S) then true
  else
    let diff := 2 * P - S
    let okE2 :=
      if e1Only then true
      else decide (NMAX < P * minP * minP) || decide (S ≤ diff * (minP - 1))
    okE2 && checkK1D P S diff minP 2 && checkK1D P S diff minP 22

private lemma checkK1D_sound {P S minP D p9 : ℕ}
    (hp9 : 1 ≤ p9)
    (hdef : S < 2 * P) (hchk : checkK1D P S (2 * P - S) minP D = true)
    (heq : S * (1 + p9) = 2 * P * p9 + D)
    (hmin : minP ≤ p9) (hhi : P * p9 ≤ NMAX)
    (hm3 : (1 + p9) % 3 ≠ 0) (hm5 : (1 + p9) % 5 ≠ 0) : False := by
  set diff := 2 * P - S
  have hdiff_pos : 0 < diff := by dsimp [diff]; omega
  have hSD : D < S := by
    have : diff * p9 + D = S := by
      have h1 : S * (1 + p9) = S + S * p9 := by ring
      have h2 : (2 * P - S) * p9 + S * p9 = 2 * P * p9 := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hdef.le]
      dsimp [diff]; omega
    have hmul : 1 ≤ diff * p9 := Nat.mul_pos hdiff_pos hp9
    omega
  have hsub : S - D = diff * p9 := by
    have h1 : S * (1 + p9) = S + S * p9 := by ring
    have h2 : diff * p9 + S * p9 = 2 * P * p9 := by
      dsimp [diff]; rw [← Nat.add_mul, Nat.sub_add_cancel hdef.le]
    omega
  have hmod0 : (S - D) % diff = 0 := by rw [hsub, Nat.mul_mod_right]
  have hdiv : (S - D) / diff = p9 := by rw [hsub, Nat.mul_div_right _ hdiff_pos]
  unfold checkK1D at hchk
  have h1 : decide (S ≤ D) = false := decide_eq_false (by omega)
  have h2 : ((S - D) % diff != 0) = false := by simp [hmod0]
  rw [h1, if_neg Bool.false_ne_true, h2, if_neg Bool.false_ne_true] at hchk
  dsimp only at hchk
  rw [hdiv] at hchk
  have hb1 : decide (p9 < minP) = false := decide_eq_false (by omega)
  have hb2 : decide (NMAX < P * p9) = false := decide_eq_false (by omega)
  have hb3 : ((1 + p9) % 3 == 0) = false := beq_false_of_ne hm3
  have hb4 : ((1 + p9) % 5 == 0) = false := beq_false_of_ne hm5
  simp [hb1, hb2, hb3, hb4] at hchk

private lemma checkK1_sound {P S minP p9 e9 : ℕ} {e1Only : Bool}
    (hchk : checkK1 P S minP e1Only = true)
    (hdef : S < 2 * P) (hpr : p9.Prime) (he9 : 1 ≤ e9)
    (he1 : e1Only = true → e9 = 1)
    (hmin : minP ≤ p9) (hhi : P * p9 ^ e9 ≤ NMAX)
    (hm3 : powSum p9 e9 % 3 ≠ 0) (hm5 : powSum p9 e9 % 5 ≠ 0)
    (hD : S * powSum p9 e9 = 2 * P * p9 ^ e9 + 2 ∨ S * powSum p9 e9 = 2 * P * p9 ^ e9 + 22) : False := by
  unfold checkK1 at hchk
  have hnot : decide (2 * P ≤ S) = false := decide_eq_false (by omega)
  rw [hnot, if_neg Bool.false_ne_true] at hchk
  dsimp only at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hokE2, hD2⟩, hD22⟩
  by_cases he9_1 : e9 = 1
  · subst he9_1
    rw [powSum_one] at hD hm3 hm5
    rw [pow_one] at hD hhi
    rcases hD with h2 | h22
    · exact checkK1D_sound hpr.pos hdef hD2 h2 hmin hhi hm3 hm5
    · exact checkK1D_sound hpr.pos hdef hD22 h22 hmin hhi hm3 hm5
  · have hfalse : e1Only = false := by
      cases h : e1Only with
      | false => rfl
      | true => exact absurd (he1 h) he9_1
    rw [hfalse] at hokE2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hokE2
    have he9_2 : 2 ≤ e9 := by omega
    rcases hokE2 with hprod | hrat
    · have hsq : minP * minP ≤ p9 ^ e9 := by
        calc minP * minP ≤ p9 * p9 := Nat.mul_le_mul hmin hmin
          _ = p9 ^ 2 := by ring
          _ ≤ p9 ^ e9 := Nat.pow_le_pow_right hpr.pos he9_2
      have hmul : P * minP * minP ≤ P * p9 ^ e9 := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left P hsq
      omega
    · have hab : 2 * P * p9 ^ e9 < S * powSum p9 e9 := by omega
      have hceil : (p9 - 1) * powSum p9 e9 < p9 * p9 ^ e9 := powSum_ceiling hpr.two_le le_rfl
      have h1 : 2 * P * (p9 - 1) * p9 ^ e9 < S * p9 * p9 ^ e9 := by
        have hm1 : (p9 - 1) * (2 * P * p9 ^ e9) < (p9 - 1) * (S * powSum p9 e9) :=
          Nat.mul_lt_mul_of_pos_left hab (by have := hpr.two_le; omega)
        have hS_pos : 0 < S := by
          by_contra! h0; have : S = 0 := by omega
          rw [this, zero_mul] at hab; omega
        have hm2 : S * ((p9 - 1) * powSum p9 e9) < S * (p9 * p9 ^ e9) :=
          Nat.mul_lt_mul_of_pos_left hceil hS_pos
        calc 2 * P * (p9 - 1) * p9 ^ e9 = (p9 - 1) * (2 * P * p9 ^ e9) := by ring
          _ < (p9 - 1) * (S * powSum p9 e9) := hm1
          _ = S * ((p9 - 1) * powSum p9 e9) := by ring
          _ < S * (p9 * p9 ^ e9) := hm2
          _ = S * p9 * p9 ^ e9 := by ring
      have h2 : 2 * P * (p9 - 1) < S * p9 := Nat.lt_of_mul_lt_mul_right h1
      have h3 : (2 * P - S) * (p9 - 1) < S := by
        have hp1 : p9 = (p9 - 1) + 1 := by have := hpr.two_le; omega
        have hmul : (2 * P - S) * (p9 - 1) + S * (p9 - 1) = 2 * P * (p9 - 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hdef.le]
        have hSp : S * p9 = S * (p9 - 1) + S := by rw [← mul_add_one, ← hp1]
        omega
      have h4 : (2 * P - S) * (minP - 1) ≤ (2 * P - S) * (p9 - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega

private def dropLt : ℕ → List ℕ → List ℕ
  | _, [] => []
  | lb, p :: rest => if decide (p < lb) then dropLt lb rest else p :: rest

private lemma dropLt_all_spec (lb q : ℕ) (hq : q.Prime) (h61 : q ≠ 61) (hlb : lb ≤ q) :
    ∀ ps : List ℕ, allComplete ps = true → (∀ a ∈ ps.head?, a ≤ q) →
      allComplete (dropLt lb ps) = true ∧ (∀ a ∈ (dropLt lb ps).head?, a ≤ q)
  | [], _, _ => ⟨rfl, fun _ h => by simp [dropLt] at h⟩
  | p :: rest, hcomp, hhead => by
    unfold dropLt
    by_cases hlt : p < lb
    · simp only [hlt, decide_true, ↓reduceIte]
      apply dropLt_all_spec lb q hq h61 hlb rest (allComplete_tail hcomp)
      intro a ha
      cases rest with
      | nil => simp at ha
      | cons r rest' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
        subst ha
        exact next_all_ge hcomp hq h61 (lt_of_lt_of_le hlt hlb)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hcomp, hhead⟩

private lemma dropLt_e1_spec (lb q : ℕ) (hq : q.Prime) (h61 : q ≠ 61)
    (hm3 : q % 3 = 1) (hm5 : q % 5 ≠ 4) (hlb : lb ≤ q) :
    ∀ ps : List ℕ, e1Complete ps = true → (∀ a ∈ ps.head?, a ≤ q) →
      e1Complete (dropLt lb ps) = true ∧ (∀ a ∈ (dropLt lb ps).head?, a ≤ q)
  | [], _, _ => ⟨rfl, fun _ h => by simp [dropLt] at h⟩
  | p :: rest, hcomp, hhead => by
    unfold dropLt
    by_cases hlt : p < lb
    · simp only [hlt, decide_true, ↓reduceIte]
      apply dropLt_e1_spec lb q hq h61 hm3 hm5 hlb rest (e1Complete_tail hcomp)
      intro a ha
      cases rest with
      | nil => simp at ha
      | cons r rest' =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
        subst ha
        exact next_e1_ge hcomp hq h61 hm3 hm5 (lt_of_lt_of_le hlt hlb)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hcomp, hhead⟩

private lemma dropLt_ge_of_all_ge (lb : ℕ) :
    ∀ ps : List ℕ, (∀ p ∈ ps, 2 ≤ p) → ∀ p ∈ dropLt lb ps, 2 ≤ p
  | [], _ => fun _ h => by simp [dropLt] at h
  | p :: rest, h => by
    unfold dropLt
    split_ifs
    · exact dropLt_ge_of_all_ge lb rest (fun q hq => h q (by simp [hq]))
    · exact h

private def lbPrunedE1 (k lb P S : ℕ) : Bool :=
  if decide (lb ≤ 1) then false
  else decide (NMAX < P * lb ^ k) || decide (S * (lb + 1) ^ k ≤ 2 * P * lb ^ k)

private def lbPrunedAll (k lb P S : ℕ) : Bool :=
  if decide (lb ≤ 1) then false
  else decide (NMAX < P * lb ^ k) || decide (S * lb ^ k ≤ 2 * P * (lb - 1) ^ k)

private lemma lb_pow_le_prodVal {lb : ℕ} :
    ∀ {fs : List (ℕ × ℕ)}, (∀ x ∈ fs, lb ≤ x.1 ∧ 1 ≤ x.2) → lb ^ fs.length ≤ prodVal fs
  | [], _ => by simp [prodVal]
  | x :: tl, h => by
    simp only [List.length_cons, pow_succ', prodVal_cons]
    have hx := h x (by simp)
    have h1 : lb ≤ x.1 ^ x.2 := hx.1.trans (Nat.le_self_pow (by omega) x.1)
    exact Nat.mul_le_mul h1 (lb_pow_le_prodVal fun y hy => h y (by simp [hy]))

private lemma lbPrunedE1_sound {k lb P S : ℕ} {fs : List (ℕ × ℕ)}
    (hpr : lbPrunedE1 k lb P S = true) (hlen : fs.length = k)
    (hlb : ∀ x ∈ fs, lb ≤ x.1 ∧ x.2 = 1)
    (hhi : P * prodVal fs ≤ NMAX) (hab : 2 * P * prodVal fs < S * sigVal fs) : False := by
  unfold lbPrunedE1 at hpr
  by_cases h1 : lb ≤ 1
  · simp [h1] at hpr
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hpr
    rcases hpr with hprod | hrat
    · have hpow : lb ^ k ≤ prodVal fs := by
        rw [← hlen]; exact lb_pow_le_prodVal (fun x hx => ⟨(hlb x hx).1, by rw [(hlb x hx).2]⟩)
      have hmul : P * lb ^ k ≤ P * prodVal fs := Nat.mul_le_mul_left P hpow
      omega
    · have hceil : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, lb ≤ x.1 ∧ x.2 = 1) →
          lb ^ l.length * sigVal l ≤ (lb + 1) ^ l.length * prodVal l := by
        intro l
        induction l with
        | nil => intro _; simp [sigVal, prodVal]
        | cons x tl ih =>
          intro hl
          have hx := hl x (by simp)
          simp only [List.length_cons, pow_succ', sigVal_cons, prodVal_cons]
          rw [hx.2, powSum_one, pow_one]
          have hstep : lb * (1 + x.1) ≤ (lb + 1) * x.1 := by nlinarith only [hx.1]
          have hih := ih (fun y hy => hl y (by simp [hy]))
          calc (lb * lb ^ tl.length) * ((1 + x.1) * sigVal tl)
              = (lb * (1 + x.1)) * (lb ^ tl.length * sigVal tl) := by ring
            _ ≤ ((lb + 1) * x.1) * ((lb + 1) ^ tl.length * prodVal tl) := Nat.mul_le_mul hstep hih
            _ = ((lb + 1) * (lb + 1) ^ tl.length) * (x.1 * prodVal tl) := by ring
      have hc := hceil fs hlb
      rw [hlen] at hc
      have hmul1 : S * (lb ^ k * sigVal fs) ≤ S * ((lb + 1) ^ k * prodVal fs) :=
        Nat.mul_le_mul_left S hc
      have hmul2 : (S * (lb + 1) ^ k) * prodVal fs ≤ (2 * P * lb ^ k) * prodVal fs :=
        Nat.mul_le_mul_right _ hrat
      have hmul3 : lb ^ k * (S * sigVal fs) ≤ lb ^ k * (2 * P * prodVal fs) := by
        calc lb ^ k * (S * sigVal fs) = S * (lb ^ k * sigVal fs) := by ring
          _ ≤ S * ((lb + 1) ^ k * prodVal fs) := hmul1
          _ = (S * (lb + 1) ^ k) * prodVal fs := by ring
          _ ≤ (2 * P * lb ^ k) * prodVal fs := hmul2
          _ = lb ^ k * (2 * P * prodVal fs) := by ring
      have := Nat.le_of_mul_le_mul_left hmul3 (pow_pos (by omega : 0 < lb) k)
      omega

private lemma lbPrunedAll_sound {k lb P S : ℕ} {fs : List (ℕ × ℕ)}
    (hk : 1 ≤ k) (hpr : lbPrunedAll k lb P S = true) (hlen : fs.length = k)
    (hlb : ∀ x ∈ fs, lb ≤ x.1 ∧ 1 ≤ x.2)
    (hhi : P * prodVal fs ≤ NMAX) (hab : 2 * P * prodVal fs < S * sigVal fs) : False := by
  unfold lbPrunedAll at hpr
  by_cases h1 : lb ≤ 1
  · simp [h1] at hpr
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hpr
    have hlb2 : 2 ≤ lb := by omega
    rcases hpr with hprod | hrat
    · have hpow : lb ^ k ≤ prodVal fs := by rw [← hlen]; exact lb_pow_le_prodVal hlb
      have hmul : P * lb ^ k ≤ P * prodVal fs := Nat.mul_le_mul_left P hpow
      omega
    · have hceil : ∀ l : List (ℕ × ℕ), l ≠ [] → (∀ x ∈ l, lb ≤ x.1 ∧ 1 ≤ x.2) →
          (lb - 1) ^ l.length * sigVal l < lb ^ l.length * prodVal l := by
        intro l
        induction l with
        | nil => intro hne; exact absurd rfl hne
        | cons x tl ih =>
          intro _ hl
          have hx := hl x (by simp)
          simp only [List.length_cons, pow_succ', sigVal_cons, prodVal_cons]
          have hstep : (lb - 1) * powSum x.1 x.2 < lb * x.1 ^ x.2 := powSum_ceiling hlb2 hx.1
          cases tl with
          | nil => simpa [sigVal, prodVal] using hstep
          | cons y tl' =>
            have hih := ih (by simp) (fun z hz => hl z (by simp [hz]))
            calc ((lb - 1) * (lb - 1) ^ (y :: tl').length) * (powSum x.1 x.2 * sigVal (y :: tl'))
                = ((lb - 1) * powSum x.1 x.2) * ((lb - 1) ^ (y :: tl').length * sigVal (y :: tl')) := by ring
              _ < (lb * x.1 ^ x.2) * (lb ^ (y :: tl').length * prodVal (y :: tl')) :=
                Nat.mul_lt_mul_of_lt_of_lt hstep hih
              _ = (lb * lb ^ (y :: tl').length) * (x.1 ^ x.2 * prodVal (y :: tl')) := by ring
      have hne : fs ≠ [] := by intro h0; simp [h0] at hlen; omega
      have hc := hceil fs hne hlb
      rw [hlen] at hc
      have hS_pos : 0 < S := by
        by_contra! h0; have : S = 0 := by omega
        rw [this, zero_mul] at hab; omega
      have hmul1 : S * ((lb - 1) ^ k * sigVal fs) < S * (lb ^ k * prodVal fs) :=
        Nat.mul_lt_mul_of_pos_left hc hS_pos
      have hmul2 : (S * lb ^ k) * prodVal fs ≤ (2 * P * (lb - 1) ^ k) * prodVal fs :=
        Nat.mul_le_mul_right _ hrat
      have hmul3 : (lb - 1) ^ k * (S * sigVal fs) < (lb - 1) ^ k * (2 * P * prodVal fs) := by
        calc (lb - 1) ^ k * (S * sigVal fs) = S * ((lb - 1) ^ k * sigVal fs) := by ring
          _ < S * (lb ^ k * prodVal fs) := hmul1
          _ = (S * lb ^ k) * prodVal fs := by ring
          _ ≤ (2 * P * (lb - 1) ^ k) * prodVal fs := hmul2
          _ = (lb - 1) ^ k * (2 * P * prodVal fs) := by ring
      have := Nat.lt_of_mul_lt_mul_left hmul3
      omega

private def dfsE1Go (step : List ℕ → ℕ → ℕ → Bool) (k2 P S : ℕ) : List ℕ → Bool
  | [] => false
  | p :: rest =>
    let mp := p * prodTake (k2 - 1) rest
    if mp != 0 && decide (NMAX < P * mp) then true
    else if ratioE1Loop k2 (p :: rest) S (2 * P) then true
    else
      let pickOk :=
        if S % p != 0 && Nat.gcd P (1 + p) == 1 && decide (S * (1 + p) < 2 * P * p) then
          step rest (P * p) (S * (1 + p))
        else true
      pickOk && dfsE1Go step k2 P S rest

private def dfsE1 : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, ps, P, S =>
    match ps with
    | [] => false
    | p :: _ => checkK1 P S p true
  | k' + 2, ps, P, S =>
    if decide (2 * P ≤ S) then true
    else
      let diff := 2 * P - S
      let minOk := S / diff + 1
      if lbPrunedE1 (k' + 2) minOk P S then true
      else dfsE1Go (dfsE1 (k' + 1)) (k' + 2) P S (dropLt minOk ps)

private def powAllLoop (step : List ℕ → ℕ → ℕ → Bool) (rest : List ℕ) (P S p mpr pe se : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if mpr != 0 && decide (NMAX < P * pe * mpr) then true
    else
      let okHere :=
        if se % 3 != 0 && se % 5 != 0 && decide (S * se < 2 * P * pe) &&
            S % p != 0 && Nat.gcd P se == 1 then
          step rest (P * pe) (S * se)
        else true
      okHere && powAllLoop step rest P S p mpr (pe * p) (se + pe * p) fuel

private def dfsAllGo (step : List ℕ → ℕ → ℕ → Bool) (k2 P S : ℕ) : List ℕ → Bool
  | [] => false
  | p :: rest =>
    let mp := p * prodTake (k2 - 1) rest
    if mp != 0 && decide (NMAX < P * mp) then true
    else if ratioAllLoop k2 (p :: rest) S (2 * P) then true
    else if mp != 0 && decide (NMAX < P * p * mp) then
      dfsE1 k2 (dropLt p primesE1) P S
    else
      let mpr := prodTake (k2 - 1) rest
      powAllLoop step rest P S p mpr p (1 + p) 16 && dfsAllGo step k2 P S rest

private def dfsAll : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, ps, P, S =>
    match ps with
    | [] => false
    | p :: _ => checkK1 P S p false
  | k' + 2, ps, P, S =>
    if decide (2 * P ≤ S) then true
    else
      let diff := 2 * P - S
      let minOk := S / diff + 1
      if lbPrunedAll (k' + 2) minOk P S then true
      else dfsAllGo (dfsAll (k' + 1)) (k' + 2) P S (dropLt minOk ps)

private def checkFiveD222 (p5 s5 : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    let P0 := A9 * p5
    let S0 := S9 * s5
    let mp := prodTake 7 primesAll
    if mp != 0 && decide (NMAX < P0 * mp) then true
    else
      let okHere := if s5 % 3 == 0 then true else dfsAll 7 primesAll P0 S0
      okHere && checkFiveD222 (p5 * 5) (s5 + p5 * 5) fuel

private lemma allComplete_ok : allComplete primesAll = true := by decide +kernel
private lemma e1Complete_ok : e1Complete primesE1 = true := by decide +kernel
private lemma primesAll_ge2 : ∀ p ∈ primesAll, 2 ≤ p := by decide
private lemma checkFiveD222_ok : checkFiveD222 25 31 12 = true := by decide +kernel

private lemma dfsE1_sound :
    ∀ k : ℕ, 1 ≤ k →
      ∀ (ps : List ℕ) (P S : ℕ) (fs : List (ℕ × ℕ)),
        0 < P →
        e1Complete ps = true →
        dfsE1 k ps P S = true →
        fs.length = k →
        fs.Pairwise (fun x y => x.1 < y.1) →
        (∀ x ∈ fs, x.1.Prime ∧ x.1 ≠ 61 ∧ x.1 % 3 = 1 ∧ x.1 % 5 ≠ 4 ∧ x.2 = 1) →
        (∀ a ∈ ps.head?, ∀ b ∈ (fs.map Prod.fst).head?, a ≤ b) →
        S < 2 * P →
        P * prodVal fs ≤ NMAX →
        (∀ pref suf, fs = pref ++ suf → suf ≠ [] → S * sigVal pref < 2 * P * prodVal pref) →
        (∀ pref suf, fs = pref ++ suf → ∀ x ∈ suf,
          (S * sigVal pref) % x.1 ≠ 0 ∧ Nat.gcd (P * prodVal pref) (powSum x.1 x.2) = 1) →
        (S * sigVal fs = 2 * P * prodVal fs + 2 ∨ S * sigVal fs = 2 * P * prodVal fs + 22) →
        False := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k' ih =>
    cases k' with
    | zero =>
      intro _ ps P S fs _ _ hdfs hlen _ hfac hhead hdef hhi _ _ hD
      cases fs with
      | nil => simp at hlen
      | cons x tl =>
        cases tl with
        | cons _ _ => simp at hlen
        | nil =>
          cases ps with
          | nil => simp [dfsE1] at hdfs
          | cons p rest =>
            simp only [dfsE1] at hdfs
            have hxf := hfac x (by simp)
            have hmin : p ≤ x.1 := hhead p rfl x.1 rfl
            have hm3 : powSum x.1 x.2 % 3 ≠ 0 := by rw [hxf.2.2.2.2, powSum_one]; omega
            have hm5 : powSum x.1 x.2 % 5 ≠ 0 := by rw [hxf.2.2.2.2, powSum_one]; omega
            simp only [prodVal, sigVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hhi hD
            exact checkK1_sound hdfs hdef hxf.1 (by omega) (fun _ => hxf.2.2.2.2) hmin hhi hm3 hm5 hD
    | succ k'' =>
      intro _ ps P S fs hPpos hcomp hdfs hlen hpw hfac hhead hdef hhi hdef_pref hcop_all hD
      have hab : 2 * P * prodVal fs < S * sigVal fs := by omega
      unfold dfsE1 at hdfs
      have hnot : decide (2 * P ≤ S) = false := decide_eq_false (by omega)
      rw [hnot, if_neg Bool.false_ne_true] at hdfs
      dsimp only at hdfs
      set diff := 2 * P - S
      set minOk := S / diff + 1
      have hmin_all : ∀ x ∈ fs, minOk ≤ x.1 := by
        cases fs with
        | nil => simp at hlen
        | cons x0 tl =>
          have htl_ne : tl ≠ [] := by intro h0; simp [h0] at hlen
          have hdef0 := hdef_pref [x0] tl rfl htl_ne
          have hx0 := hfac x0 (by simp)
          simp only [sigVal, prodVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            mul_one, hx0.2.2.2.2, powSum_one, pow_one] at hdef0
          have hlt : S < diff * x0.1 := by
            have h1 : S * (1 + x0.1) = S + S * x0.1 := by ring
            have h2 : diff * x0.1 + S * x0.1 = 2 * P * x0.1 := by
              dsimp [diff]; rw [← Nat.add_mul, Nat.sub_add_cancel hdef.le]
            omega
          have hmin0 : minOk ≤ x0.1 := by
            have hdiv : S / diff < x0.1 := (Nat.div_lt_iff_lt_mul (by dsimp [diff]; omega)).mpr (by rw [mul_comm]; exact hlt)
            dsimp [minOk]; omega
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact hmin0
          · exact le_of_lt (lt_of_le_of_lt hmin0 ((List.pairwise_cons.mp hpw).1 x hmem))
      by_cases hlb : lbPrunedE1 (k'' + 2) minOk P S = true
      · exact lbPrunedE1_sound hlb hlen (fun x hx => ⟨hmin_all x hx, (hfac x hx).2.2.2.2⟩) hhi hab
      · rw [if_neg hlb] at hdfs
        cases fs with
        | nil => simp at hlen
        | cons x0 tl =>
          have htl_len : tl.length = k'' + 1 := by simp only [List.length_cons] at hlen; omega
          have hx0 := hfac x0 (by simp)
          obtain ⟨hcomp', hhead0⟩ := dropLt_e1_spec minOk x0.1 hx0.1 hx0.2.1 hx0.2.2.1 hx0.2.2.2.1
            (hmin_all x0 (by simp)) ps hcomp (fun a ha => hhead a ha x0.1 rfl)
          have hhead' : ∀ a ∈ (dropLt minOk ps).head?, ∀ b ∈ ((x0 :: tl).map Prod.fst).head?, a ≤ b := by
            intro a ha b hb
            simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            subst hb; exact hhead0 a ha
          generalize dropLt minOk ps = ps' at hcomp' hhead' hdfs
          clear hcomp hhead hhead0 hlb hnot
          induction ps' with
          | nil => simp [dfsE1Go] at hdfs
          | cons p rest ihp =>
            unfold dfsE1Go at hdfs
            dsimp only at hdfs
            have hpw_fst : ((x0 :: tl).map Prod.fst).Pairwise (· < ·) :=
              List.pairwise_map.mpr hpw
            by_cases hpr1 : (p * prodTake (k'' + 2 - 1) rest != 0 && decide (NMAX < P * (p * prodTake (k'' + 2 - 1) rest))) = true
            · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpr1
              have hlen_ps : k'' + 2 ≤ (p :: rest).length := by
                by_contra! hlt
                have hz := prodTake_zero_of_lt (k'' + 1) rest (by simp only [List.length_cons] at hlt; omega)
                have hsub : k'' + 2 - 1 = k'' + 1 := by omega
                rw [hsub, hz, mul_zero] at hpr1
                exact hpr1.1 rfl
              have hfa := tail_bound_e1 hcomp' hpw_fst
                (fun q hq => by
                  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
                  have hyf := hfac y hy
                  exact ⟨hyf.1, hyf.2.1, hyf.2.2.1, hyf.2.2.2.1⟩)
                hhead' (by simp only [List.length_map, List.length_cons] at hlen_ps ⊢; omega)
              have hmp_eq : p * prodTake (k'' + 2 - 1) rest = ((p :: rest).take (k'' + 2)).prod := by
                have hsub : k'' + 2 - 1 = k'' + 1 := by omega
                rw [hsub, prodTake_eq (k'' + 1) rest (by simp only [List.length_cons] at hlen_ps; omega)]
                rfl
              have hle_prod : ((p :: rest).take (k'' + 2)).prod ≤ prodVal (x0 :: tl) := by
                have hfa' : List.Forall₂ (· ≤ ·) ((p :: rest).take (k'' + 2)) ((x0 :: tl).map Prod.fst) := by
                  simpa only [List.length_map, List.length_cons, htl_len] using hfa
                exact prod_le_prodVal hfa' (fun y hy => by rw [(hfac y hy).2.2.2.2])
              rw [hmp_eq] at hpr1
              have hmul := Nat.mul_le_mul_left P hle_prod
              omega
            · rw [if_neg hpr1] at hdfs
              by_cases hpr2 : ratioE1Loop (k'' + 2) (p :: rest) S (2 * P) = true
              · obtain ⟨hlen_ps, hrat⟩ := ratioE1Loop_spec (k'' + 2) (p :: rest) S (2 * P) hpr2
                have hfa := tail_bound_e1 hcomp' hpw_fst
                  (fun q hq => by
                    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
                    have hyf := hfac y hy
                    exact ⟨hyf.1, hyf.2.1, hyf.2.2.1, hyf.2.2.2.1⟩)
                  hhead' (by simp only [List.length_map, List.length_cons] at hlen_ps ⊢; omega)
                have hfa' : List.Forall₂ (· ≤ ·) ((p :: rest).take (k'' + 2)) ((x0 :: tl).map Prod.fst) := by
                  simpa only [List.length_map, List.length_cons, htl_len] using hfa
                have hceil := ceiling_list_e1_le hfa' (fun y hy => (hfac y hy).2.2.2.2)
                set rs := (p :: rest).take (k'' + 2)
                have hrs_pos : 0 < rs.prod := by
                  have hle : rs.prod ≤ prodVal (x0 :: tl) := prod_le_prodVal hfa' (fun y hy => by rw [(hfac y hy).2.2.2.2])
                  apply List.prod_pos
                  intro r hr
                  have hr_mem : r ∈ p :: rest := List.mem_of_mem_take hr
                  by_contra! h0
                  have hr0 : r = 0 := by omega
                  have : 0 < r := by
                    -- Every element of ps' came from ps; or even simpler: use S * sigVal > 2*P*prodVal and hrat!
                    -- Wait: if r = 0, then rs.prod = 0, so hrat says S * ((rs.map (·+1)).prod) <= 2*P*0 = 0,
                    -- hence S = 0 (since (rs.map (·+1)).prod >= 1), contradicting hab!
                    exfalso
                    have hzero : rs.prod = 0 := List.prod_eq_zero (hr0 ▸ hr)
                    rw [hzero, mul_zero] at hrat
                    have hpos1 : 0 < (rs.map (· + 1)).prod := List.prod_pos (fun a ha => by
                      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha; omega)
                    have hS0 : S = 0 := by
                      rcases Nat.mul_eq_zero.mp (Nat.le_zero.mp hrat) with h | h
                      · exact h
                      · omega
                    rw [hS0, zero_mul] at hab; omega
                  omega
                have h1 : S * (rs.prod * sigVal (x0 :: tl)) ≤ S * ((rs.map (· + 1)).prod * prodVal (x0 :: tl)) :=
                  Nat.mul_le_mul_left S hceil
                have h2 : (S * (rs.map (· + 1)).prod) * prodVal (x0 :: tl) ≤ (2 * P * rs.prod) * prodVal (x0 :: tl) :=
                  Nat.mul_le_mul_right _ hrat
                have h3 : rs.prod * (S * sigVal (x0 :: tl)) ≤ rs.prod * (2 * P * prodVal (x0 :: tl)) := by
                  calc rs.prod * (S * sigVal (x0 :: tl)) = S * (rs.prod * sigVal (x0 :: tl)) := by ring
                    _ ≤ S * ((rs.map (· + 1)).prod * prodVal (x0 :: tl)) := h1
                    _ = (S * (rs.map (· + 1)).prod) * prodVal (x0 :: tl) := by ring
                    _ ≤ (2 * P * rs.prod) * prodVal (x0 :: tl) := h2
                    _ = rs.prod * (2 * P * prodVal (x0 :: tl)) := by ring
                have := Nat.le_of_mul_le_mul_left h3 hrs_pos
                omega
              · rw [if_neg hpr2] at hdfs
                simp only [Bool.and_eq_true] at hdfs
                have hpx0 : p ≤ x0.1 := hhead' p rfl x0.1 rfl
                by_cases heq : p = x0.1
                · subst heq
                  have hcop0 := hcop_all [] (x0 :: tl) rfl x0 (by simp)
                  simp only [sigVal, prodVal, List.map_nil, List.prod_nil, mul_one, hx0.2.2.2.2, powSum_one] at hcop0
                  have htl_ne : tl ≠ [] := by intro h0; simp [h0] at hlen
                  have hdef0 := hdef_pref [x0] tl rfl htl_ne
                  simp only [sigVal, prodVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
                    mul_one, hx0.2.2.2.2, powSum_one, pow_one] at hdef0
                  have hstep : dfsE1 (k'' + 1) rest (P * x0.1) (S * (1 + x0.1)) = true := by
                    have h1 := hdfs.1
                    simp [hcop0.1, hcop0.2, hdef0] at h1
                    exact h1
                  have hhead_tl : ∀ a ∈ rest.head?, ∀ b ∈ (tl.map Prod.fst).head?, a ≤ b := by
                    intro a ha b hb
                    cases rest with
                    | nil => simp at ha
                    | cons r rest' =>
                      cases tl with
                      | nil => simp at hb
                      | cons y tl' =>
                        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
                        subst ha; subst hb
                        have hy := hfac y (by simp)
                        have hlt_y : x0.1 < y.1 := (List.pairwise_cons.mp hpw).1 y (by simp)
                        exact next_e1_ge hcomp' hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hlt_y
                  apply ih (by omega) rest (P * x0.1) (S * (1 + x0.1)) tl
                    (Nat.mul_pos hPpos hx0.1.pos) (e1Complete_tail hcomp') hstep
                    htl_len
                    (List.pairwise_cons.mp hpw).2
                    (fun y hy => hfac y (by simp [hy]))
                    hhead_tl (by simpa only [mul_assoc] using hdef0)
                  · rw [prodVal_cons, hx0.2.2.2.2, pow_one] at hhi; simpa only [mul_assoc] using hhi
                  · intro pref suf hsp hsuf
                    have h := hdef_pref (x0 :: pref) suf (by simp [hsp]) hsuf
                    rw [sigVal_cons, prodVal_cons, hx0.2.2.2.2, powSum_one, pow_one] at h
                    simpa only [mul_assoc] using h
                  · intro pref suf hsp y hy
                    have h := hcop_all (x0 :: pref) suf (by simp [hsp]) y hy
                    rw [sigVal_cons, prodVal_cons, hx0.2.2.2.2, powSum_one, pow_one] at h
                    simpa only [mul_assoc] using h
                  · rw [sigVal_cons, prodVal_cons, hx0.2.2.2.2, powSum_one, pow_one] at hD
                    simpa only [mul_assoc] using hD
                · have hhead_rest : ∀ a ∈ rest.head?, ∀ b ∈ ((x0 :: tl).map Prod.fst).head?, a ≤ b := by
                    intro a ha b hb
                    cases rest with
                    | nil => simp at ha
                    | cons r rest' =>
                      simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
                      subst ha; subst hb
                      exact next_e1_ge hcomp' hx0.1 hx0.2.1 hx0.2.2.1 hx0.2.2.2.1 (by omega)
                  exact ihp (e1Complete_tail hcomp') hhead_rest hdfs.2

private lemma powAllLoop_extract {step : List ℕ → ℕ → ℕ → Bool} {rest : List ℕ} {P S p mpr : ℕ}
    (hp : 1 ≤ p) :
    ∀ (fuel e0 : ℕ), 1 ≤ e0 →
      powAllLoop step rest P S p mpr (p ^ e0) (powSum p e0) fuel = true →
      ∀ t : ℕ,
        mpr ≠ 0 →
        P * p ^ (e0 + t) * mpr ≤ NMAX →
        powSum p (e0 + t) % 3 ≠ 0 →
        powSum p (e0 + t) % 5 ≠ 0 →
        S * powSum p (e0 + t) < 2 * P * p ^ (e0 + t) →
        S % p ≠ 0 →
        Nat.gcd P (powSum p (e0 + t)) = 1 →
        step rest (P * p ^ (e0 + t)) (S * powSum p (e0 + t)) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [powAllLoop] at h
  | succ fuel ih =>
    intro e0 he0 h t hmpr hhi hm3 hm5 hdef hmodS hgcd
    unfold powAllLoop at h
    by_cases hpr : (mpr != 0 && decide (NMAX < P * p ^ e0 * mpr)) = true
    · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpr
      have hpow : p ^ e0 ≤ p ^ (e0 + t) := Nat.pow_le_pow_right hp (Nat.le_add_right e0 t)
      have : P * p ^ e0 * mpr ≤ P * p ^ (e0 + t) * mpr :=
        Nat.mul_le_mul_right mpr (Nat.mul_le_mul_left P hpow)
      omega
    · rw [if_neg hpr] at h
      simp only [Bool.and_eq_true] at h
      cases t with
      | zero =>
        simp only [Nat.add_zero] at hm3 hm5 hdef hgcd ⊢
        have h1 := h.1
        simp [hm3, hm5, hdef, hmodS, hgcd] at h1
        exact h1
      | succ t' =>
        have hstep : p ^ e0 * p = p ^ (e0 + 1) := (pow_succ p e0).symm
        have h2 := h.2
        rw [hstep, ← powSum_succ] at h2
        have het : e0 + (t' + 1) = (e0 + 1) + t' := by omega
        rw [het] at hhi hm3 hm5 hdef hgcd ⊢
        exact ih (e0 + 1) (by omega) h2 t' hmpr hhi hm3 hm5 hdef hmodS hgcd

private lemma dfsAll_sound :
    ∀ k : ℕ, 1 ≤ k →
      ∀ (ps : List ℕ) (P S : ℕ) (fs : List (ℕ × ℕ)),
        0 < P →
        allComplete ps = true →
        (∀ q ∈ ps, 2 ≤ q) →
        dfsAll k ps P S = true →
        fs.length = k →
        fs.Pairwise (fun x y => x.1 < y.1) →
        (∀ x ∈ fs, x.1.Prime ∧ 13 ≤ x.1 ∧ x.1 ≠ 61 ∧ 1 ≤ x.2 ∧ powSum x.1 x.2 % 3 ≠ 0 ∧ powSum x.1 x.2 % 5 ≠ 0) →
        (∀ a ∈ ps.head?, ∀ b ∈ (fs.map Prod.fst).head?, a ≤ b) →
        S < 2 * P →
        P * prodVal fs ≤ NMAX →
        (∀ pref suf, fs = pref ++ suf → suf ≠ [] → S * sigVal pref < 2 * P * prodVal pref) →
        (∀ pref suf, fs = pref ++ suf → ∀ x ∈ suf,
          (S * sigVal pref) % x.1 ≠ 0 ∧ Nat.gcd (P * prodVal pref) (powSum x.1 x.2) = 1) →
        (S * sigVal fs = 2 * P * prodVal fs + 2 ∨ S * sigVal fs = 2 * P * prodVal fs + 22) →
        False := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k' ih =>
    cases k' with
    | zero =>
      intro _ ps P S fs _ _ _ hdfs hlen _ hfac hhead hdef hhi _ _ hD
      cases fs with
      | nil => simp at hlen
      | cons x tl =>
        cases tl with
        | cons _ _ => simp at hlen
        | nil =>
          cases ps with
          | nil => simp [dfsAll] at hdfs
          | cons p rest =>
            simp only [dfsAll] at hdfs
            have hxf := hfac x (by simp)
            have hmin : p ≤ x.1 := hhead p rfl x.1 rfl
            simp only [prodVal, sigVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hhi hD
            exact checkK1_sound hdfs hdef hxf.1 hxf.2.2.2.1 (fun h => by simp at h) hmin hhi
              hxf.2.2.2.2.1 hxf.2.2.2.2.2 hD
    | succ k'' =>
      intro _ ps P S fs hPpos hcomp hge2 hdfs hlen hpw hfac hhead hdef hhi hdef_pref hcop_all hD
      have hab : 2 * P * prodVal fs < S * sigVal fs := by omega
      unfold dfsAll at hdfs
      have hnot : decide (2 * P ≤ S) = false := decide_eq_false (by omega)
      rw [hnot, if_neg Bool.false_ne_true] at hdfs
      dsimp only at hdfs
      set diff := 2 * P - S
      set minOk := S / diff + 1
      have hmin_all : ∀ x ∈ fs, minOk ≤ x.1 := by
        cases fs with
        | nil => simp at hlen
        | cons x0 tl =>
          have htl_ne : tl ≠ [] := by intro h0; simp [h0] at hlen
          have hdef0 := hdef_pref [x0] tl rfl htl_ne
          have hx0 := hfac x0 (by simp)
          simp only [sigVal, prodVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hdef0
          have hge := powSum_ge_one_add_mul x0.1 x0.2 hx0.2.2.2.1
          have hmul : S * ((x0.1 + 1) * x0.1 ^ x0.2) < 2 * P * (x0.1 * x0.1 ^ x0.2) := by
            calc S * ((x0.1 + 1) * x0.1 ^ x0.2) ≤ S * (x0.1 * powSum x0.1 x0.2) := Nat.mul_le_mul_left S hge
              _ = x0.1 * (S * powSum x0.1 x0.2) := by ring
              _ < x0.1 * (2 * P * x0.1 ^ x0.2) := Nat.mul_lt_mul_of_pos_left hdef0 hx0.1.pos
              _ = 2 * P * (x0.1 * x0.1 ^ x0.2) := by ring
          have hlt1 : S * (x0.1 + 1) < 2 * P * x0.1 := by
            have h1 : (S * (x0.1 + 1)) * x0.1 ^ x0.2 < (2 * P * x0.1) * x0.1 ^ x0.2 := by
              calc (S * (x0.1 + 1)) * x0.1 ^ x0.2 = S * ((x0.1 + 1) * x0.1 ^ x0.2) := by ring
                _ < 2 * P * (x0.1 * x0.1 ^ x0.2) := hmul
                _ = (2 * P * x0.1) * x0.1 ^ x0.2 := by ring
            exact Nat.lt_of_mul_lt_mul_right h1
          have hlt : S < diff * x0.1 := by
            have h1 : S * (x0.1 + 1) = S * x0.1 + S := by ring
            have h2 : diff * x0.1 + S * x0.1 = 2 * P * x0.1 := by
              dsimp [diff]; rw [← Nat.add_mul, Nat.sub_add_cancel hdef.le]
            omega
          have hmin0 : minOk ≤ x0.1 := by
            have hdiv : S / diff < x0.1 := (Nat.div_lt_iff_lt_mul (by dsimp [diff]; omega)).mpr (by rw [mul_comm]; exact hlt)
            dsimp [minOk]; omega
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact hmin0
          · exact le_of_lt (lt_of_le_of_lt hmin0 ((List.pairwise_cons.mp hpw).1 x hmem))
      by_cases hlb : lbPrunedAll (k'' + 2) minOk P S = true
      · exact lbPrunedAll_sound (by omega) hlb hlen (fun x hx => ⟨hmin_all x hx, (hfac x hx).2.2.2.1⟩) hhi hab
      · rw [if_neg hlb] at hdfs
        cases fs with
        | nil => simp at hlen
        | cons x0 tl =>
          have htl_len : tl.length = k'' + 1 := by simp only [List.length_cons] at hlen; omega
          have hx0 := hfac x0 (by simp)
          obtain ⟨hcomp', hhead0⟩ := dropLt_all_spec minOk x0.1 hx0.1 hx0.2.2.1
            (hmin_all x0 (by simp)) ps hcomp (fun a ha => hhead a ha x0.1 rfl)
          have hge2' : ∀ q ∈ dropLt minOk ps, 2 ≤ q := dropLt_ge_of_all_ge minOk ps hge2
          have hhead' : ∀ a ∈ (dropLt minOk ps).head?, ∀ b ∈ ((x0 :: tl).map Prod.fst).head?, a ≤ b := by
            intro a ha b hb
            simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            subst hb; exact hhead0 a ha
          generalize dropLt minOk ps = ps' at hcomp' hge2' hhead' hdfs
          clear hcomp hge2 hhead hhead0 hlb hnot
          induction ps' with
          | nil => simp [dfsAllGo] at hdfs
          | cons p rest ihp =>
            unfold dfsAllGo at hdfs
            dsimp only at hdfs
            have hpw_fst : ((x0 :: tl).map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr hpw
            have hsub1 : k'' + 2 - 1 = k'' + 1 := by omega
            by_cases hpr1 : (p * prodTake (k'' + 2 - 1) rest != 0 && decide (NMAX < P * (p * prodTake (k'' + 2 - 1) rest))) = true
            · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpr1
              have hlen_ps : k'' + 2 ≤ (p :: rest).length := by
                by_contra! hlt
                have hz := prodTake_zero_of_lt (k'' + 1) rest (by simp only [List.length_cons] at hlt; omega)
                rw [hsub1, hz, mul_zero] at hpr1
                exact hpr1.1 rfl
              have hfa := tail_bound_all hcomp' hpw_fst
                (fun q hq => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq; exact ⟨(hfac y hy).1, (hfac y hy).2.2.1⟩)
                hhead' (by simp only [List.length_map, List.length_cons] at hlen_ps ⊢; omega)
              have hmp_eq : p * prodTake (k'' + 2 - 1) rest = ((p :: rest).take (k'' + 2)).prod := by
                rw [hsub1, prodTake_eq (k'' + 1) rest (by simp only [List.length_cons] at hlen_ps; omega)]; rfl
              have hle_prod : ((p :: rest).take (k'' + 2)).prod ≤ prodVal (x0 :: tl) := by
                have hfa' : List.Forall₂ (· ≤ ·) ((p :: rest).take (k'' + 2)) ((x0 :: tl).map Prod.fst) := by
                  simpa only [List.length_map, List.length_cons, htl_len] using hfa
                exact prod_le_prodVal hfa' (fun y hy => (hfac y hy).2.2.2.1)
              rw [hmp_eq] at hpr1
              have hmul := Nat.mul_le_mul_left P hle_prod
              omega
            · rw [if_neg hpr1] at hdfs
              by_cases hpr2 : ratioAllLoop (k'' + 2) (p :: rest) S (2 * P) = true
              · obtain ⟨hlen_ps, hrat⟩ := ratioAllLoop_spec (k'' + 2) (p :: rest) S (2 * P) hpr2
                have hfa := tail_bound_all hcomp' hpw_fst
                  (fun q hq => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq; exact ⟨(hfac y hy).1, (hfac y hy).2.2.1⟩)
                  hhead' (by simp only [List.length_map, List.length_cons] at hlen_ps ⊢; omega)
                have hfa' : List.Forall₂ (· ≤ ·) ((p :: rest).take (k'' + 2)) ((x0 :: tl).map Prod.fst) := by
                  simpa only [List.length_map, List.length_cons, htl_len] using hfa
                set rs := (p :: rest).take (k'' + 2)
                have hrs_ne : rs ≠ [] := by intro h0; have := congrArg List.length h0; simp [rs] at this
                have hrs_ge2 : ∀ r ∈ rs, 2 ≤ r := fun r hr => hge2' r (List.mem_of_mem_take hr)
                have hceil := ceiling_list_lt hrs_ne hrs_ge2 hfa'
                have hS_pos : 0 < S := by
                  by_contra! h0; have : S = 0 := by omega
                  rw [this, zero_mul] at hab; omega
                have h1 : S * ((rs.map (· - 1)).prod * sigVal (x0 :: tl)) < S * (rs.prod * prodVal (x0 :: tl)) :=
                  Nat.mul_lt_mul_of_pos_left hceil hS_pos
                have h2 : (S * rs.prod) * prodVal (x0 :: tl) ≤ (2 * P * (rs.map (· - 1)).prod) * prodVal (x0 :: tl) :=
                  Nat.mul_le_mul_right _ hrat
                have h3 : (rs.map (· - 1)).prod * (S * sigVal (x0 :: tl)) <
                    (rs.map (· - 1)).prod * (2 * P * prodVal (x0 :: tl)) := by
                  calc (rs.map (· - 1)).prod * (S * sigVal (x0 :: tl))
                      = S * ((rs.map (· - 1)).prod * sigVal (x0 :: tl)) := by ring
                    _ < S * (rs.prod * prodVal (x0 :: tl)) := h1
                    _ = (S * rs.prod) * prodVal (x0 :: tl) := by ring
                    _ ≤ (2 * P * (rs.map (· - 1)).prod) * prodVal (x0 :: tl) := h2
                    _ = (rs.map (· - 1)).prod * (2 * P * prodVal (x0 :: tl)) := by ring
                have := Nat.lt_of_mul_lt_mul_left h3
                omega
              · rw [if_neg hpr2] at hdfs
                by_cases hpr3 : (p * prodTake (k'' + 2 - 1) rest != 0 && decide (NMAX < P * p * (p * prodTake (k'' + 2 - 1) rest))) = true
                · rw [if_pos hpr3] at hdfs
                  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpr3
                  have hlen_ps : k'' + 2 ≤ (p :: rest).length := by
                    by_contra! hlt
                    have hz := prodTake_zero_of_lt (k'' + 1) rest (by simp only [List.length_cons] at hlt; omega)
                    rw [hsub1, hz, mul_zero] at hpr3
                    exact hpr3.1 rfl
                  have hfa := tail_bound_all hcomp' hpw_fst
                    (fun q hq => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq; exact ⟨(hfac y hy).1, (hfac y hy).2.2.1⟩)
                    hhead' (by simp only [List.length_map, List.length_cons] at hlen_ps ⊢; omega)
                  have hmp_eq : p * prodTake (k'' + 2 - 1) rest = ((p :: rest).take (k'' + 2)).prod := by
                    rw [hsub1, prodTake_eq (k'' + 1) rest (by simp only [List.length_cons] at hlen_ps; omega)]; rfl
                  have hle_fst : ((p :: rest).take (k'' + 2)).prod ≤ ((x0 :: tl).map Prod.fst).prod := by
                    have hfa' : List.Forall₂ (· ≤ ·) ((p :: rest).take (k'' + 2)) ((x0 :: tl).map Prod.fst) := by
                      simpa only [List.length_map, List.length_cons, htl_len] using hfa
                    have hlem : ∀ {a b : List ℕ}, List.Forall₂ (· ≤ ·) a b → a.prod ≤ b.prod := by
                      intro a b hab'
                      induction hab' with
                      | nil => simp
                      | cons h1 _ ihab => simp only [List.prod_cons]; exact Nat.mul_le_mul h1 ihab
                    exact hlem hfa'
                  -- Prove EVERY element y in x0 :: tl has y.2 = 1!
                  have hall_e1 : ∀ y ∈ x0 :: tl, y.2 = 1 := by
                    intro y hy
                    by_contra! hne1
                    have hy2 : 2 ≤ y.2 := by have := (hfac y hy).2.2.2.1; omega
                    have hp_le_y : p ≤ y.1 := by
                      have hp0 : p ≤ x0.1 := hhead' p rfl x0.1 rfl
                      rcases List.mem_cons.mp hy with rfl | hmem
                      · exact hp0
                      · exact le_of_lt (lt_of_le_of_lt hp0 ((List.pairwise_cons.mp hpw).1 y hmem))
                    have hprod_ge : y.1 * ((x0 :: tl).map Prod.fst).prod ≤ prodVal (x0 :: tl) := by
                      have hlem : ∀ (l : List (ℕ × ℕ)), (∀ z ∈ l, 1 ≤ z.1 ∧ 1 ≤ z.2) →
                          ∀ z ∈ l, 2 ≤ z.2 → z.1 * (l.map Prod.fst).prod ≤ prodVal l := by
                        intro l hl z hz hz2
                        induction l with
                        | nil => simp at hz
                        | cons a al ihl =>
                          simp only [List.map_cons, List.prod_cons, prodVal_cons]
                          rcases List.mem_cons.mp hz with rfl | hmem
                          · have ha_pow : z.1 * z.1 ≤ z.1 ^ z.2 := by
                              calc z.1 * z.1 = z.1 ^ 2 := by ring
                                _ ≤ z.1 ^ z.2 := Nat.pow_le_pow_right (hl z (by simp)).1 hz2
                            have hrest : (al.map Prod.fst).prod ≤ prodVal al := by
                              have : ∀ (u : List (ℕ × ℕ)), (∀ w ∈ u, 1 ≤ w.2) → (u.map Prod.fst).prod ≤ prodVal u := by
                                intro u hu
                                induction u with
                                | nil => simp [prodVal]
                                | cons w uw ihu =>
                                  simp only [List.map_cons, List.prod_cons, prodVal_cons]
                                  exact Nat.mul_le_mul (Nat.le_self_pow (by have := hu w (by simp); omega) w.1)
                                    (ihu fun v hv => hu v (by simp [hv]))
                              exact this al (fun w hw => (hl w (by simp [hw])).2)
                            calc z.1 * (z.1 * (al.map Prod.fst).prod) = (z.1 * z.1) * (al.map Prod.fst).prod := by ring
                              _ ≤ z.1 ^ z.2 * prodVal al := Nat.mul_le_mul ha_pow hrest
                          · have ha1 : a.1 ≤ a.1 ^ a.2 := Nat.le_self_pow (by have := (hl a (by simp)).2; omega) a.1
                            have hih' := ihl (fun w hw => hl w (by simp [hw])) hmem
                            calc z.1 * (a.1 * (al.map Prod.fst).prod) = a.1 * (z.1 * (al.map Prod.fst).prod) := by ring
                              _ ≤ a.1 ^ a.2 * prodVal al := Nat.mul_le_mul ha1 hih'
                      exact hlem (x0 :: tl) (fun z hz => ⟨(hfac z hz).1.pos, (hfac z hz).2.2.2.1⟩) y hy hy2
                    have hmul : P * p * (p * prodTake (k'' + 2 - 1) rest) ≤ P * prodVal (x0 :: tl) := by
                      rw [hmp_eq]
                      have h1 : p * ((p :: rest).take (k'' + 2)).prod ≤ y.1 * ((x0 :: tl).map Prod.fst).prod :=
                        Nat.mul_le_mul hp_le_y hle_fst
                      rw [mul_assoc]
                      exact Nat.mul_le_mul_left P (h1.trans hprod_ge)
                    omega
                  have he1_fac : ∀ y ∈ x0 :: tl, y.1.Prime ∧ y.1 ≠ 61 ∧ y.1 % 3 = 1 ∧ y.1 % 5 ≠ 4 ∧ y.2 = 1 := by
                    intro y hy
                    have hyf := hfac y hy
                    have hy1 := hall_e1 y hy
                    have hm3 : (1 + y.1) % 3 ≠ 0 := by simpa [hy1, powSum_one] using hyf.2.2.2.2.1
                    have hm5 : (1 + y.1) % 5 ≠ 0 := by simpa [hy1, powSum_one] using hyf.2.2.2.2.2
                    have hy3 : y.1 % 3 = 1 := by
                      have hnd3 : y.1 % 3 ≠ 0 := by
                        intro h0
                        have hd3 : 3 ∣ y.1 := Nat.dvd_of_mod_eq_zero h0
                        rcases hyf.1.eq_one_or_self_of_dvd 3 hd3 with h1 | h3'
                        · omega
                        · omega
                      omega
                    have hy5 : y.1 % 5 ≠ 4 := by omega
                    exact ⟨hyf.1, hyf.2.2.1, hy3, hy5, hy1⟩
                  have hx0e := he1_fac x0 (by simp)
                  obtain ⟨he1_comp, he1_hd0⟩ := dropLt_e1_spec p x0.1 hx0e.1 hx0e.2.1 hx0e.2.2.1 hx0e.2.2.2.1
                    (hhead' p rfl x0.1 rfl) primesE1 e1Complete_ok
                    (fun a ha => by
                      simp only [primesE1, List.head?_cons, Option.mem_def, Option.some.injEq] at ha
                      subst ha; exact hx0.2.1)
                  have he1_hd : ∀ a ∈ (dropLt p primesE1).head?, ∀ b ∈ ((x0 :: tl).map Prod.fst).head?, a ≤ b := by
                    intro a ha b hb
                    simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
                    subst hb; exact he1_hd0 a ha
                  exact dfsE1_sound (k'' + 2) (by omega) (dropLt p primesE1) P S (x0 :: tl)
                    hPpos he1_comp hdfs hlen hpw he1_fac he1_hd hdef hhi hdef_pref hcop_all hD
                · rw [if_neg hpr3] at hdfs
                  simp only [Bool.and_eq_true] at hdfs
                  have hpx0 : p ≤ x0.1 := hhead' p rfl x0.1 rfl
                  by_cases heq : p = x0.1
                  · subst heq
                    have htl_ne : tl ≠ [] := by intro h0; simp [h0] at hlen
                    have hdef0 := hdef_pref [x0] tl rfl htl_ne
                    simp only [sigVal, prodVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hdef0
                    have hcop0 := hcop_all [] (x0 :: tl) rfl x0 (by simp)
                    simp only [sigVal, prodVal, List.map_nil, List.prod_nil, mul_one] at hcop0
                    have hhead_tl : ∀ a ∈ rest.head?, ∀ b ∈ (tl.map Prod.fst).head?, a ≤ b := by
                      intro a ha b hb
                      cases rest with
                      | nil => simp at ha
                      | cons r rest' =>
                        cases tl with
                        | nil => simp at hb
                        | cons y tl' =>
                          simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
                          subst ha; subst hb
                          have hy := hfac y (by simp)
                          exact next_all_ge hcomp' hy.1 hy.2.2.1 ((List.pairwise_cons.mp hpw).1 y (by simp))
                    have hmpr_ne : prodTake (k'' + 2 - 1) rest ≠ 0 := by
                      -- If prodTake = 0, then powAllLoop never prunes by NMAX and still hits fuel=0 -> false,
                      -- Wait: even simpler! Every prime in rest is >= 2, and if rest.length < k''+1,
                      -- powAllLoop recurses 16 times then hits fuel=0 -> false! Prove directly:
                      intro hz
                      have hfalse_loop : ∀ f pe se, powAllLoop (dfsAll (k'' + 1)) rest P S x0.1 0 pe se f = false := by
                        intro f
                        induction f with
                        | zero => intro _ _; rfl
                        | succ f' ihf =>
                          intro pe se
                          unfold powAllLoop
                          simp [ihf]
                      rw [hz, hfalse_loop] at hdfs
                      exact Bool.false_ne_true hdfs.1
                    have hlen_rest : k'' + 1 ≤ rest.length := by
                      by_contra! hlt
                      have hz := prodTake_zero_of_lt (k'' + 1) rest hlt
                      rw [hsub1] at hmpr_ne; exact hmpr_ne hz
                    have hfa_tl := tail_bound_all (allComplete_tail hcomp')
                      (List.pairwise_map.mpr (List.pairwise_cons.mp hpw).2)
                      (fun q hq => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq; exact ⟨(hfac y (by simp [hy])).1, (hfac y (by simp [hy])).2.2.1⟩)
                      hhead_tl (by simp only [List.length_map]; omega)
                    have hmpr_le : prodTake (k'' + 2 - 1) rest ≤ prodVal tl := by
                      rw [hsub1, prodTake_eq (k'' + 1) rest hlen_rest]
                      have hfa' : List.Forall₂ (· ≤ ·) (rest.take (k'' + 1)) (tl.map Prod.fst) := by
                        simpa only [List.length_map, htl_len] using hfa_tl
                      exact prod_le_prodVal hfa' (fun y hy => (hfac y (by simp [hy])).2.2.2.1)
                    have hhi_mpr : P * x0.1 ^ x0.2 * prodTake (k'' + 2 - 1) rest ≤ NMAX := by
                      rw [prodVal_cons] at hhi
                      calc P * x0.1 ^ x0.2 * prodTake (k'' + 2 - 1) rest
                          ≤ P * x0.1 ^ x0.2 * prodVal tl := Nat.mul_le_mul_left _ hmpr_le
                        _ = P * (x0.1 ^ x0.2 * prodVal tl) := by ring
                        _ ≤ NMAX := hhi
                    have he0_split : x0.2 = 1 + (x0.2 - 1) := by have := hx0.2.2.2.1; omega
                    have hstep := powAllLoop_extract hx0.1.pos 16 1 le_rfl
                      (by simpa only [pow_one, powSum_one] using hdfs.1) (x0.2 - 1) hmpr_ne
                      (by simpa only [← he0_split] using hhi_mpr)
                      (by simpa only [← he0_split] using hx0.2.2.2.2.1)
                      (by simpa only [← he0_split] using hx0.2.2.2.2.2)
                      (by simpa only [← he0_split] using hdef0)
                      hcop0.1
                      (by simpa only [← he0_split] using hcop0.2)
                    rw [← he0_split] at hstep
                    apply ih (by omega) rest (P * x0.1 ^ x0.2) (S * powSum x0.1 x0.2) tl
                      (Nat.mul_pos hPpos (pow_pos hx0.1.pos _)) (allComplete_tail hcomp')
                      (fun q hq => hge2' q (by simp [hq])) hstep
                      htl_len
                      (List.pairwise_cons.mp hpw).2
                      (fun y hy => hfac y (by simp [hy]))
                      hhead_tl (by simpa only [mul_assoc] using hdef0)
                    · rw [prodVal_cons] at hhi; simpa only [mul_assoc] using hhi
                    · intro pref suf hsp hsuf
                      have h := hdef_pref (x0 :: pref) suf (by simp [hsp]) hsuf
                      rw [sigVal_cons, prodVal_cons] at h; simpa only [mul_assoc] using h
                    · intro pref suf hsp y hy
                      have h := hcop_all (x0 :: pref) suf (by simp [hsp]) y hy
                      rw [sigVal_cons, prodVal_cons] at h; simpa only [mul_assoc] using h
                    · rw [sigVal_cons, prodVal_cons] at hD; simpa only [mul_assoc] using hD
                  · have hhead_rest : ∀ a ∈ rest.head?, ∀ b ∈ ((x0 :: tl).map Prod.fst).head?, a ≤ b := by
                      intro a ha b hb
                      cases rest with
                      | nil => simp at ha
                      | cons r rest' =>
                        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
                        subst ha; subst hb
                        exact next_all_ge hcomp' hx0.1 hx0.2.2.1 (by omega)
                    exact ihp (allComplete_tail hcomp') (fun q hq => hge2' q (by simp [hq])) hhead_rest hdfs.2

private lemma checkFiveD222_sound :
    ∀ fuel b0 : ℕ, 2 ≤ b0 →
      checkFiveD222 (5 ^ b0) (powSum 5 b0) fuel = true →
      ∀ (t : ℕ) (fs : List (ℕ × ℕ)),
        fs.length = 7 →
        fs.Pairwise (fun x y => x.1 < y.1) →
        (∀ x ∈ fs, x.1.Prime ∧ 13 ≤ x.1 ∧ x.1 ≠ 61 ∧ 1 ≤ x.2 ∧ powSum x.1 x.2 % 3 ≠ 0 ∧ powSum x.1 x.2 % 5 ≠ 0) →
        powSum 5 (b0 + t) % 3 ≠ 0 →
        S9 * powSum 5 (b0 + t) < 2 * (A9 * 5 ^ (b0 + t)) →
        (A9 * 5 ^ (b0 + t)) * prodVal fs ≤ NMAX →
        (∀ pref suf, fs = pref ++ suf → suf ≠ [] →
          (S9 * powSum 5 (b0 + t)) * sigVal pref < 2 * (A9 * 5 ^ (b0 + t)) * prodVal pref) →
        (∀ pref suf, fs = pref ++ suf → ∀ x ∈ suf,
          ((S9 * powSum 5 (b0 + t)) * sigVal pref) % x.1 ≠ 0 ∧
          Nat.gcd ((A9 * 5 ^ (b0 + t)) * prodVal pref) (powSum x.1 x.2) = 1) →
        ((S9 * powSum 5 (b0 + t)) * sigVal fs = 2 * (A9 * 5 ^ (b0 + t)) * prodVal fs + 2 ∨
         (S9 * powSum 5 (b0 + t)) * sigVal fs = 2 * (A9 * 5 ^ (b0 + t)) * prodVal fs + 22) →
        False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [checkFiveD222] at h
  | succ fuel ih =>
    intro b0 hb0 h t fs hlen hpw hfac hmod5 hdef0 hhi hdef_pref hcop_all hD
    unfold checkFiveD222 at h
    dsimp only at h
    have hhead : ∀ a ∈ primesAll.head?, ∀ b ∈ (fs.map Prod.fst).head?, a ≤ b := by
      intro a ha b hb
      cases fs with
      | nil => simp at hlen
      | cons x tl =>
        simp only [primesAll, List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at ha hb
        subst ha; subst hb
        exact (hfac x (by simp)).2.1
    by_cases hpr : (prodTake 7 primesAll != 0 && decide (NMAX < A9 * 5 ^ b0 * prodTake 7 primesAll)) = true
    · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hpr
      have hfa := tail_bound_all allComplete_ok (List.pairwise_map.mpr hpw)
        (fun q hq => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq; exact ⟨(hfac y hy).1, (hfac y hy).2.2.1⟩)
        hhead (by rw [List.length_map, hlen]; decide)
      have hmp : prodTake 7 primesAll ≤ prodVal fs := by
        rw [prodTake_eq 7 primesAll (by decide)]
        have hfa' : List.Forall₂ (· ≤ ·) (primesAll.take 7) (fs.map Prod.fst) := by simpa [hlen] using hfa
        exact prod_le_prodVal hfa' (fun y hy => (hfac y hy).2.2.2.1)
      have h5le : 5 ^ b0 ≤ 5 ^ (b0 + t) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right b0 t)
      have hmul : A9 * 5 ^ b0 * prodTake 7 primesAll ≤ A9 * 5 ^ (b0 + t) * prodVal fs :=
        Nat.mul_le_mul (Nat.mul_le_mul_left A9 h5le) hmp
      omega
    · rw [if_neg hpr] at h
      simp only [Bool.and_eq_true] at h
      cases t with
      | zero =>
        simp only [Nat.add_zero] at hmod5 hdef0 hhi hdef_pref hcop_all hD
        have hne : (powSum 5 b0 % 3 == 0) = false := beq_false_of_ne hmod5
        have hdfs : dfsAll 7 primesAll (A9 * 5 ^ b0) (S9 * powSum 5 b0) = true := by
          simpa [hne] using h.1
        exact dfsAll_sound 7 (by decide) primesAll (A9 * 5 ^ b0) (S9 * powSum 5 b0) fs
          (Nat.mul_pos (by decide) (pow_pos (by decide : 0 < 5) b0))
          allComplete_ok primesAll_ge2 hdfs hlen hpw hfac hhead hdef0 hhi hdef_pref hcop_all hD
      | succ t' =>
        have hstep : 5 ^ b0 * 5 = 5 ^ (b0 + 1) := (pow_succ 5 b0).symm
        have h2 := h.2
        rw [hstep, ← powSum_succ] at h2
        have hbt : b0 + (t' + 1) = (b0 + 1) + t' := by omega
        rw [hbt] at hmod5 hdef0 hhi hdef_pref hcop_all hD
        exact ih (b0 + 1) (by omega) h2 t' fs hlen hpw hfac hmod5 hdef0 hhi hdef_pref hcop_all hD

/- Part 7: Small excess helper (Subbranch 2b) and Main Theorem -/

private lemma close_small_excess {n : ℕ} (ha : n.Abundant) (h135 : 135 ∣ n) (h135_lt : 135 < n)
    (hD_cases : sigma 1 n - 2 * n = 4 ∨ sigma 1 n - 2 * n = 8 ∨ sigma 1 n - 2 * n = 10 ∨
                sigma 1 n - 2 * n = 14 ∨ sigma 1 n - 2 * n = 16 ∨ sigma 1 n - 2 * n = 20) :
    n.Pseudoperfect := by
  have hab : 2 * n < sigma 1 n := by
    unfold Nat.Abundant at ha
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hmem : ∀ d, d ∣ 135 → d ≤ 135 → d ∈ n.properDivisors := fun d hd hle =>
    Nat.mem_properDivisors.mpr ⟨hd.trans h135, lt_of_le_of_lt hle h135_lt⟩
  rcases hD_cases with h | h | h | h | h | h
  · exact pseudo_of_excess ha.pos (s := {1, 3})
      (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact hmem _ (by decide) (by decide))
      (by have hs : ∑ d ∈ ({1, 3} : Finset ℕ), d = 4 := by decide
          omega)
  · exact pseudo_of_excess ha.pos (s := {3, 5})
      (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact hmem _ (by decide) (by decide))
      (by have hs : ∑ d ∈ ({3, 5} : Finset ℕ), d = 8 := by decide
          omega)
  · exact pseudo_of_excess ha.pos (s := {1, 9})
      (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact hmem _ (by decide) (by decide))
      (by have hs : ∑ d ∈ ({1, 9} : Finset ℕ), d = 10 := by decide
          omega)
  · exact pseudo_of_excess ha.pos (s := {5, 9})
      (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact hmem _ (by decide) (by decide))
      (by have hs : ∑ d ∈ ({5, 9} : Finset ℕ), d = 14 := by decide
          omega)
  · exact pseudo_of_excess ha.pos (s := {1, 15})
      (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact hmem _ (by decide) (by decide))
      (by have hs : ∑ d ∈ ({1, 15} : Finset ℕ), d = 16 := by decide
          omega)
  · exact pseudo_of_excess ha.pos (s := {5, 15})
      (fun d hd => by simp at hd; rcases hd with rfl | rfl <;> exact hmem _ (by decide) (by decide))
      (by have hs : ∑ d ∈ ({5, 15} : Finset ℕ), d = 20 := by decide
          omega)

private lemma small_D_cases {D : ℕ} (hpos : 0 < D) (hlt : D < 23) (h2 : 2 ∣ D) (h3 : ¬ 3 ∣ D)
    (hne2 : D ≠ 2) (hne22 : D ≠ 22) :
    D = 4 ∨ D = 8 ∨ D = 10 ∨ D = 14 ∨ D = 16 ∨ D = 20 := by omega

private lemma coprime_of_D_in_2_22 {n : ℕ} (ho : Odd n) (hnot11 : ¬ 11 ∣ n)
    (hD : sigma 1 n - 2 * n = 2 ∨ sigma 1 n - 2 * n = 22) :
    Nat.Coprime n (sigma 1 n) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hne1
  have hqn : q ∣ n := hq_dvd.trans (Nat.gcd_dvd_left n (sigma 1 n))
  have hqs : q ∣ sigma 1 n := hq_dvd.trans (Nat.gcd_dvd_right n (sigma 1 n))
  have hqD : q ∣ sigma 1 n - 2 * n := Nat.dvd_sub hqs (dvd_mul_of_dvd_right hqn 2)
  rcases hD with h2 | h22
  · rw [h2] at hqD
    have hq2 : q = 2 := ((by decide : Nat.Prime 2).eq_one_or_self_of_dvd q hqD).resolve_left hq_pr.ne_one
    subst hq2
    obtain ⟨k, hk⟩ := ho
    obtain ⟨m, hm⟩ := hqn
    omega
  · rw [h22, show (22 : ℕ) = 2 * 11 by norm_num] at hqD
    rcases hq_pr.dvd_mul.mp hqD with hq2 | hq11
    · have : q = 2 := ((by decide : Nat.Prime 2).eq_one_or_self_of_dvd q hq2).resolve_left hq_pr.ne_one
      subst this
      obtain ⟨k, hk⟩ := ho
      obtain ⟨m, hm⟩ := hqn
      omega
    · have : q = 11 := ((by decide : Nat.Prime 11).eq_one_or_self_of_dvd q hq11).resolve_left hq_pr.ne_one
      subst this
      exact hnot11 hqn

private lemma main_solution (n : ℕ) (hbound : n < 10 ^ 21) (ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hcard : n.primeFactors.card = 9) (h5 : 5 ∣ n)
    (hnot7 : ¬ 7 ∣ n) (he3 : n.factorization 3 = 9) : n.Pseudoperfect := by
  have hn0 : n ≠ 0 := ha.pos.ne'
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  set ps := n.primeFactors.sort (· ≤ ·)
  have hps_len : ps.length = 9 := by simpa [ps, Finset.length_sort] using hcard
  have hps_pw : ps.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have hps_mem : ∀ p ∈ ps, p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 7 := by
    intro p hp
    have hpf : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hdvd := Nat.dvd_of_mem_primeFactors hpf
    refine ⟨hpr, hdvd, ?_, ?_⟩
    · intro h2; subst h2
      obtain ⟨k, hk⟩ := ho
      obtain ⟨t, ht⟩ := hdvd
      omega
    · intro h7; subst h7; exact hnot7 hdvd
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, hps_eq⟩ :
      ∃ p1 p2 p3 p4 p5 p6 p7 p8 p9, ps = [p1, p2, p3, p4, p5, p6, p7, p8, p9] := by
    rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨p9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hps_len
    exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, rfl⟩
  rw [hps_eq] at hps_len hps_pw hps_mem
  have h3_in : 3 ∈ [p1, p2, p3, p4, p5, p6, p7, p8, p9] := by
    rw [← hps_eq, Finset.mem_sort]; exact Nat.mem_primeFactors.mpr ⟨hp3, h3, hn0⟩
  have h5_in : 5 ∈ [p1, p2, p3, p4, p5, p6, p7, p8, p9] := by
    rw [← hps_eq, Finset.mem_sort]; exact Nat.mem_primeFactors.mpr ⟨hp5, h5, hn0⟩
  have hp1_eq : p1 = 3 := by
    have h1 := hps_mem p1 (by simp)
    have h1ge3 : 3 ≤ p1 := by have := h1.1.two_le; omega
    have h1le3 : p1 ≤ 3 := by
      rcases List.mem_cons.mp h3_in with rfl | hrest
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hps_pw).1 3 hrest)
    omega
  subst hp1_eq
  have hpw2 : [p2, p3, p4, p5, p6, p7, p8, p9].Pairwise (· < ·) := (List.pairwise_cons.mp hps_pw).2
  have hp2_eq : p2 = 5 := by
    have h2 := hps_mem p2 (by simp)
    have h2gt3 : 3 < p2 := (List.pairwise_cons.mp hps_pw).1 p2 (by simp)
    have h2ge5 : 5 ≤ p2 := by
      by_contra! hlt
      have : p2 = 4 := by omega
      subst this; exact absurd h2.1 (by decide)
    have h2le5 : p2 ≤ 5 := by
      have h5' : 5 ∈ [p2, p3, p4, p5, p6, p7, p8, p9] := by simpa using h5_in
      rcases List.mem_cons.mp h5' with rfl | hrest
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hpw2).1 5 hrest)
    omega
  subst hp2_eq
  have hpw3 : [p3, p4, p5, p6, p7, p8, p9].Pairwise (· < ·) := (List.pairwise_cons.mp hpw2).2
  have hp3_ge11 : 11 ≤ p3 := by
    have h3m := hps_mem p3 (by simp)
    have h3gt5 : 5 < p3 := (List.pairwise_cons.mp hpw2).1 p3 (by simp)
    by_contra! hlt
    have hpr := h3m.1
    have hne7 := h3m.2.2.2
    interval_cases p3 <;> first | exact absurd hpr (by decide) | exact absurd rfl hne7
  set b := n.factorization 5
  have hb : 1 ≤ b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
    (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp5, h5, hn0⟩))
  set tail7 : List (ℕ × ℕ) :=
    [(p3, n.factorization p3), (p4, n.factorization p4), (p5, n.factorization p5),
     (p6, n.factorization p6), (p7, n.factorization p7), (p8, n.factorization p8),
     (p9, n.factorization p9)]
  have htail7_pw : tail7.Pairwise (fun x y => x.1 < y.1) := by
    simpa [tail7, List.pairwise_map] using hpw3
  have htail7_fac : ∀ x ∈ tail7, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2 := by
    intro x hx
    have hxm : x.1 ∈ [p3, p4, p5, p6, p7, p8, p9] ∧ x.2 = n.factorization x.1 := by
      simp only [tail7, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hm := hps_mem x.1 (by simp [hxm.1])
    have hge11 : 11 ≤ x.1 := by
      rcases List.mem_cons.mp hxm.1 with h1 | h2
      · rw [h1]; exact hp3_ge11
      · exact le_of_lt (lt_of_le_of_lt hp3_ge11 ((List.pairwise_cons.mp hpw3).1 x.1 h2))
    have hpos : 1 ≤ x.2 := by
      rw [hxm.2]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hm.1, hm.2.1, hn0⟩))
    exact ⟨hm.1, hge11, hpos⟩
  set m := 5 ^ b * prodVal tail7
  have hn_eq : n = 3 ^ 9 * m := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod] at hprod
    have hsup : n.factorization.support = n.primeFactors := Nat.support_factorization n
    rw [hsup] at hprod
    have hpf_eq : n.primeFactors = ({3, 5, p3, p4, p5, p6, p7, p8, p9} : Finset ℕ) := by
      ext q
      rw [← Finset.mem_sort (· ≤ ·)]
      change q ∈ ps ↔ _
      rw [hps_eq]
      simp
    rw [hpf_eq] at hprod
    have hnd : ([3, 5, p3, p4, p5, p6, p7, p8, p9] : List ℕ).Nodup := hps_pw.imp ne_of_lt
    have hlist_prod : ∏ p ∈ ({3, 5, p3, p4, p5, p6, p7, p8, p9} : Finset ℕ), p ^ n.factorization p =
        ([3, 5, p3, p4, p5, p6, p7, p8, p9].map fun p => p ^ n.factorization p).prod := by
      have hto : ({3, 5, p3, p4, p5, p6, p7, p8, p9} : Finset ℕ) =
          ([3, 5, p3, p4, p5, p6, p7, p8, p9] : List ℕ).toFinset := by simp
      rw [hto, List.prod_toFinset _ hnd]
    rw [hlist_prod] at hprod
    rw [← hprod]
    dsimp [m, tail7, prodVal, b]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, he3]
    ring
  have hcop_5_t7 : Nat.Coprime (5 ^ b) (prodVal tail7) := by
    apply coprime_of_lt_primes
    intro x hx
    exact ((Nat.coprime_primes hp5 (htail7_fac x hx).1).mpr (by have := (htail7_fac x hx).2.1; omega)).pow_left b
  have hcop_3_m : Nat.Coprime 3 m := by
    dsimp [m]
    apply Nat.Coprime.mul_right
    · exact (by decide : Nat.Coprime 3 5).pow_right b
    · apply coprime_of_lt_primes
      intro x hx
      exact (Nat.coprime_primes hp3 (htail7_fac x hx).1).mpr (by have := (htail7_fac x hx).2.1; omega)
  have hcop_AB : Nat.Coprime (3 ^ 9 * 5 ^ b) (prodVal tail7) := by
    apply coprime_of_lt_primes
    intro x hx
    have hxf := htail7_fac x hx
    apply Nat.Coprime.mul_left
    · exact ((Nat.coprime_primes hp3 hxf.1).mpr (by omega)).pow_left 9
    · exact ((Nat.coprime_primes hp5 hxf.1).mpr (by omega)).pow_left b
  have hsig_m : sigma 1 m = powSum 5 b * sigVal tail7 := by
    dsimp [m]
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_5_t7,
      sigma_one_apply_prime_pow hp5,
      ← sigVal_eq_sigma_prodVal htail7_pw (fun x hx => (htail7_fac x hx).1)]
    rfl
  have hsig_n_eq : sigma 1 n = S9 * (powSum 5 b * sigVal tail7) := by
    rw [hn_eq, (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hcop_3_m.pow_left 9),
      sigma_3_9, hsig_m]
  have hab_n : 2 * n < sigma 1 n := by
    unfold Nat.Abundant at ha
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  -- Universal Step 1: Deficiency of n/3 = 3^8 * m gives D < powSum 5 b * sigVal tail7
  have hD_lt : sigma 1 n - 2 * n < powSum 5 b * sigVal tail7 := by
    have hm_pos : 0 < m :=
      Nat.mul_pos (pow_pos (by decide : 0 < 5) b) (prodVal_pos fun x hx => (htail7_fac x hx).1.pos)
    have hd_mem : 3 ^ 8 * m ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨3, by rw [hn_eq]; ring⟩, ?_⟩
      have hlt : 3 ^ 8 * m < 3 * (3 ^ 8 * m) := by nlinarith only [hm_pos]
      have heq : 3 * (3 ^ 8 * m) = n := by rw [hn_eq]; ring
      rwa [heq] at hlt
    have hdef := deficient_sigma (Nat.mul_pos (pow_pos (by decide : 0 < 3) 8) hm_pos).ne' (hprim _ hd_mem)
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hcop_3_m.pow_left 8),
      sigma_one_apply_prime_pow hp3, hsig_m] at hdef
    have hrec : S9 = 3 * powSum 3 8 + 1 := by decide +kernel
    have hn_val : 2 * n = 3 * (2 * (3 ^ 8 * m)) := by rw [hn_eq]; ring
    have hsig_val : sigma 1 n = 3 * (powSum 3 8 * (powSum 5 b * sigVal tail7)) + powSum 5 b * sigVal tail7 := by
      rw [hsig_n_eq, hrec]; ring
    have hlt3 : 3 * (powSum 3 8 * (powSum 5 b * sigVal tail7)) < 3 * (2 * (3 ^ 8 * m)) :=
      Nat.mul_lt_mul_of_pos_left hdef (by decide)
    have : sigma 1 n < 2 * n + powSum 5 b * sigVal tail7 := by
      rw [hsig_val, hn_val]; exact Nat.add_lt_add_right hlt3 _
    exact Nat.sub_lt_left_of_lt_add hab_n.le this
  -- Universal Step 2: p3 <= 97
  have hp3_le97 : p3 ≤ 97 := by
    by_contra! hgt
    have hp3_101 : 101 ≤ p3 := by
      have hpr := (htail7_fac (p3, n.factorization p3) (by simp [tail7])).1
      by_contra! hlt
      interval_cases p3 <;> norm_num at hpr
    have h3_9_ceil : 2 * powSum 3 9 < 3 * 3 ^ 9 := by decide +kernel
    have h5b_ceil : 4 * powSum 5 b < 5 * 5 ^ b := by
      have h := powSum_mul_sub_one 5 b (by decide)
      rw [pow_succ'] at h
      have h54 : 5 - 1 = 4 := rfl
      rw [h54] at h
      linarith only [h]
    have h8_le : 8 * (powSum 3 9 * powSum 5 b) ≤ 15 * (3 ^ 9 * 5 ^ b) := by
      have hm := Nat.mul_le_mul h3_9_ceil.le h5b_ceil.le
      calc 8 * (powSum 3 9 * powSum 5 b) = (2 * powSum 3 9) * (4 * powSum 5 b) := by ring
        _ ≤ (3 * 3 ^ 9) * (5 * 5 ^ b) := hm
        _ = 15 * (3 ^ 9 * 5 ^ b) := by ring
    set rs : List ℕ := [101, 103, 107, 109, 113, 127, 131]
    have hconst : 15 * rs.prod ≤ 16 * (rs.map (· - 1)).prod := by decide +kernel
    have hle : (powSum 3 9 * powSum 5 b) * rs.prod ≤
        (2 * (3 ^ 9 * 5 ^ b)) * (rs.map (· - 1)).prod := by
      have h1 := Nat.mul_le_mul_right rs.prod h8_le
      have h2 := Nat.mul_le_mul_left (3 ^ 9 * 5 ^ b) hconst
      have h3' : 8 * ((powSum 3 9 * powSum 5 b) * rs.prod) ≤
          8 * ((2 * (3 ^ 9 * 5 ^ b)) * (rs.map (· - 1)).prod) := by
        calc _ = 8 * (powSum 3 9 * powSum 5 b) * rs.prod := by ring
          _ ≤ 15 * (3 ^ 9 * 5 ^ b) * rs.prod := h1
          _ = (3 ^ 9 * 5 ^ b) * (15 * rs.prod) := by ring
          _ ≤ (3 ^ 9 * 5 ^ b) * (16 * (rs.map (· - 1)).prod) := h2
          _ = 8 * ((2 * (3 ^ 9 * 5 ^ b)) * (rs.map (· - 1)).prod) := by ring
      exact Nat.le_of_mul_le_mul_left h3' (by decide)
    have hfa : List.Forall₂ (· ≤ ·) rs (tail7.map Prod.fst) := by
      have h := tail_bound_of_complete (ps := rs) (by decide +kernel) hpw3
        (fun q hq => (hps_mem q (by simp [hq])).1)
        (fun a0 ha0 c hc => by
          simp only [rs, List.head?_cons, Option.mem_def, Option.some.injEq] at ha0 hc
          subst ha0; subst hc; exact hp3_101)
        (by simp [rs])
      have htake : rs.take ([p3, p4, p5, p6, p7, p8, p9] : List ℕ).length = rs := rfl
      rw [htake] at h; exact h
    have hlt := ceiling_list_lt (by decide) (by decide) hfa
    have hAb : 2 * (3 ^ 9 * 5 ^ b * prodVal tail7) < powSum 3 9 * powSum 5 b * sigVal tail7 := by
      have hS : powSum 3 9 = S9 := by decide +kernel
      have h1 : 2 * (3 ^ 9 * 5 ^ b * prodVal tail7) = 2 * n := by rw [hn_eq]; dsimp [m]; ring
      rw [h1, hS, mul_assoc, ← hsig_n_eq]; exact hab_n
    have h1 : (powSum 3 9 * powSum 5 b) * ((rs.map (· - 1)).prod * sigVal tail7) <
        (powSum 3 9 * powSum 5 b) * (rs.prod * prodVal tail7) :=
      Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos (powSum_pos 3 9) (powSum_pos 5 b))
    have h2 : (powSum 3 9 * powSum 5 b * rs.prod) * prodVal tail7 ≤
        (2 * (3 ^ 9 * 5 ^ b) * (rs.map (· - 1)).prod) * prodVal tail7 :=
      Nat.mul_le_mul_right _ hle
    have h3' : (powSum 3 9 * powSum 5 b * sigVal tail7) * (rs.map (· - 1)).prod <
        (2 * (3 ^ 9 * 5 ^ b * prodVal tail7)) * (rs.map (· - 1)).prod := by
      calc (powSum 3 9 * powSum 5 b * sigVal tail7) * (rs.map (· - 1)).prod
          = (powSum 3 9 * powSum 5 b) * ((rs.map (· - 1)).prod * sigVal tail7) := by ring
        _ < (powSum 3 9 * powSum 5 b) * (rs.prod * prodVal tail7) := h1
        _ = (powSum 3 9 * powSum 5 b * rs.prod) * prodVal tail7 := by ring
        _ ≤ (2 * (3 ^ 9 * 5 ^ b) * (rs.map (· - 1)).prod) * prodVal tail7 := h2
        _ = (2 * (3 ^ 9 * 5 ^ b * prodVal tail7)) * (rs.map (· - 1)).prod := by ring
    exact absurd (Nat.lt_of_mul_lt_mul_right h3') (not_lt_of_gt hAb)
  have hp3_first : ∀ x tl, tail7 = x :: tl → x.1 ≤ 97 := fun x tl hxt => by
    have : x.1 = p3 := by
      have := congrArg (fun l => (l.map Prod.fst).head?) hxt
      simpa [tail7] using this.symm
    rw [this]; exact hp3_le97
  -- Branch split on 3 | sigma(n)
  by_cases h3_sig : 3 ∣ sigma 1 n
  · -- Branch 1: 3 | sigma(n), pure algebraic Covers3
    have h3_D : 3 ∣ sigma 1 n - 2 * n := Nat.dvd_sub h3_sig (dvd_mul_of_dvd_right h3 2)
    exact close_branch1_covers3 hbound ha hb h3_D hD_lt (by simp [tail7]) htail7_pw htail7_fac
      hp3_first hcop_AB (by rw [hn_eq]; dsimp [m]; ring)
  · -- Branch 2: not (3 | sigma(n))
    have hb2 : 2 ≤ b := by
      by_contra! hlt
      have hb1 : b = 1 := by omega
      have h3p5 : 3 ∣ powSum 5 b := by rw [hb1]; decide
      rw [hsig_n_eq] at h3_sig
      exact h3_sig (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h3p5 _) _)
    by_cases hD23 : 23 ≤ sigma 1 n - 2 * n
    · -- Subbranch 2a: 23 <= D, pure CoversAll from 675
      exact close_branch2a_coversAll hbound ha hb2 hD23 hD_lt (by simp [tail7]) htail7_pw htail7_fac
        hp3_first hcop_AB (by rw [hn_eq]; dsimp [m]; ring)
    · -- D < 23
      have h2_D : 2 ∣ sigma 1 n - 2 * n := by
        have h2S : 2 ∣ sigma 1 n := by rw [hsig_n_eq]; exact dvd_mul_of_dvd_left (by decide : 2 ∣ S9) _
        exact Nat.dvd_sub h2S (dvd_mul_right 2 n)
      have hnot3_D : ¬ 3 ∣ sigma 1 n - 2 * n := by
        intro h3D
        have hsum : sigma 1 n = (sigma 1 n - 2 * n) + 2 * n := (Nat.sub_add_cancel hab_n.le).symm
        rw [hsum] at h3_sig
        exact h3_sig (Nat.dvd_add h3D (dvd_mul_of_dvd_right h3 2))
      by_cases hD_222 : sigma 1 n - 2 * n = 2 ∨ sigma 1 n - 2 * n = 22
      · -- Subbranch 2c: D in {2, 22}, 6,150-node kernel DFS
        exfalso
        have hnot11 : ¬ 11 ∣ n := by
          intro h11
          have hp11 : Nat.Prime 11 := by decide
          set e11 := n.factorization 11
          have he11_pos : 1 ≤ e11 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp11, h11, hn0⟩))
          have h11_mem : (11, e11) ∈ tail7 := by
            have h11_in : 11 ∈ [3, 5, p3, p4, p5, p6, p7, p8, p9] := by
              rw [← hps_eq, Finset.mem_sort]; exact Nat.mem_primeFactors.mpr ⟨hp11, h11, hn0⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h11_in
            rcases h11_in with h | h | h | h | h | h | h | h | h
            · exact absurd h (by decide)
            · exact absurd h (by decide)
            · dsimp [tail7, e11]; rw [← h]; simp
            · dsimp [tail7, e11]; rw [← h]; simp
            · dsimp [tail7, e11]; rw [← h]; simp
            · dsimp [tail7, e11]; rw [← h]; simp
            · dsimp [tail7, e11]; rw [← h]; simp
            · dsimp [tail7, e11]; rw [← h]; simp
            · dsimp [tail7, e11]; rw [← h]; simp
          have hps11_dvd : powSum 11 e11 ∣ sigma 1 n := by
            have hmem : powSum 11 e11 ∈ tail7.map (fun x => powSum x.1 x.2) :=
              List.mem_map.mpr ⟨(11, e11), h11_mem, rfl⟩
            rw [hsig_n_eq]
            exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (List.dvd_prod hmem) _) _
          have he11_ge2 : 2 ≤ e11 := by
            by_contra! hlt
            have he1 : e11 = 1 := le_antisymm (Nat.lt_succ_iff.mp hlt) he11_pos
            have h3_11 : 3 ∣ powSum 11 e11 := by rw [he1]; decide
            exact h3_sig (h3_11.trans hps11_dvd)
          have h121_n : 121 ∣ n := by
            have hpow : 11 ^ e11 ∣ n := Nat.ordProj_dvd n 11
            exact ((show (121 : ℕ) = 11 ^ 2 by norm_num) ▸ pow_dvd_pow 11 he11_ge2).trans hpow
          have h121_s : 121 ∣ sigma 1 n := by
            rw [hsig_n_eq]; exact dvd_mul_of_dvd_left (by decide : 121 ∣ S9) _
          have h121_D : 121 ∣ sigma 1 n - 2 * n := Nat.dvd_sub h121_s (dvd_mul_of_dvd_right h121_n 2)
          have hD_pos : 0 < sigma 1 n - 2 * n := Nat.sub_pos_of_lt hab_n
          have h121_le := Nat.le_of_dvd hD_pos h121_D
          rcases hD_222 with h | h <;> (rw [h] at h121_le; exact absurd h121_le (by decide))
        have hcop_ns : Nat.Coprime n (sigma 1 n) := coprime_of_D_in_2_22 ho hnot11 hD_222
        have hnot5_sig : ¬ 5 ∣ sigma 1 n := by
          intro h5s
          have h1 := Nat.dvd_one.mp (hcop_ns.gcd_eq_one ▸ Nat.dvd_gcd h5 h5s)
          exact absurd h1 (by decide)
        have hnot61_n : ¬ 61 ∣ n := by
          intro h61n
          have h61s : 61 ∣ sigma 1 n := by rw [hsig_n_eq]; exact dvd_mul_of_dvd_left (by decide : 61 ∣ S9) _
          have h1 := Nat.dvd_one.mp (hcop_ns.gcd_eq_one ▸ Nat.dvd_gcd h61n h61s)
          exact absurd h1 (by decide)
        have htail7_fac2 : ∀ x ∈ tail7, x.1.Prime ∧ 13 ≤ x.1 ∧ x.1 ≠ 61 ∧ 1 ≤ x.2 ∧
            powSum x.1 x.2 % 3 ≠ 0 ∧ powSum x.1 x.2 % 5 ≠ 0 := by
          intro x hx
          have hxf := htail7_fac x hx
          have hx_dvd_n : x.1 ∣ n := by
            have hmem : x.1 ^ x.2 ∈ tail7.map (fun y => y.1 ^ y.2) := List.mem_map.mpr ⟨x, hx, rfl⟩
            have hd1 : x.1 ∣ prodVal tail7 := (dvd_pow_self x.1 (Nat.pos_iff_ne_zero.mp hxf.2.2)).trans (List.dvd_prod hmem)
            rw [hn_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd1 _) _
          have hne11 : x.1 ≠ 11 := fun h => hnot11 (h ▸ hx_dvd_n)
          have hne61 : x.1 ≠ 61 := fun h => hnot61_n (h ▸ hx_dvd_n)
          have hge13 : 13 ≤ x.1 := by
            by_contra! hlt
            have h12 : x.1 = 12 := by
              have h11 := hxf.2.1
              have hle12 : x.1 ≤ 12 := Nat.lt_succ_iff.mp hlt
              have hgt11 : 11 < x.1 := lt_of_le_of_ne h11 hne11.symm
              exact le_antisymm hle12 hgt11
            have hpr := hxf.1; rw [h12] at hpr; exact absurd hpr (by decide)
          have hps_dvd : powSum x.1 x.2 ∣ sigma 1 n := by
            have hmem : powSum x.1 x.2 ∈ tail7.map (fun y => powSum y.1 y.2) := List.mem_map.mpr ⟨x, hx, rfl⟩
            rw [hsig_n_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (List.dvd_prod hmem) _) _
          have hm3 : powSum x.1 x.2 % 3 ≠ 0 := fun h0 => h3_sig ((Nat.dvd_of_mod_eq_zero h0).trans hps_dvd)
          have hm5 : powSum x.1 x.2 % 5 ≠ 0 := fun h0 => hnot5_sig ((Nat.dvd_of_mod_eq_zero h0).trans hps_dvd)
          exact ⟨hxf.1, hge13, hne61, hxf.2.2, hm3, hm5⟩
        have hmod5 : powSum 5 b % 3 ≠ 0 := by
          intro h0; rw [hsig_n_eq] at h3_sig
          exact h3_sig (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _)
        have hdef_pref : ∀ pref suf, tail7 = pref ++ suf → suf ≠ [] →
            (S9 * powSum 5 b) * sigVal pref < 2 * (A9 * 5 ^ b) * prodVal pref := by
          intro pref suf hsp hsuf
          set d := 3 ^ 9 * 5 ^ b * prodVal pref
          have hd_pos : 0 < d :=
            Nat.mul_pos (Nat.mul_pos (pow_pos (by decide : 0 < 3) 9) (pow_pos (by decide : 0 < 5) b))
              (prodVal_pos fun y hy => (htail7_fac y (by rw [hsp]; exact List.mem_append_left _ hy)).1.pos)
          have hsuf_gt1 : 1 < prodVal suf := by
            cases suf with
            | nil => exact absurd rfl hsuf
            | cons x tl =>
              rw [prodVal_cons]
              have hxf := htail7_fac x (by rw [hsp]; simp)
              have hx11 : 11 ≤ x.1 ^ x.2 := hxf.2.1.trans (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hxf.2.2) x.1)
              have htl_pos : 1 ≤ prodVal tl :=
                prodVal_pos fun y hy => (htail7_fac y (by rw [hsp]; simp [hy])).1.pos
              nlinarith only [hx11, htl_pos]
          have hd_mem : d ∈ n.properDivisors := by
            rw [Nat.mem_properDivisors]
            have hn_sp : n = d * prodVal suf := by
              rw [hn_eq]; dsimp [m, d]
              rw [hsp]; simp [prodVal, List.map_append, List.prod_append, mul_assoc]
            exact ⟨⟨prodVal suf, hn_sp⟩, by rw [hn_sp]; nlinarith only [hd_pos, hsuf_gt1]⟩
          have hdef := deficient_sigma hd_pos.ne' (hprim d hd_mem)
          have hcop_d : Nat.Coprime (3 ^ 9 * 5 ^ b) (prodVal pref) := by
            apply hcop_AB.coprime_dvd_right
            rw [hsp]; simp only [prodVal, List.map_append, List.prod_append]; exact dvd_mul_right _ _
          have hpref_pw : pref.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp (hsp ▸ htail7_pw)).1
          have hsig_d : sigma 1 d = (S9 * powSum 5 b) * sigVal pref := by
            change sigma 1 (3 ^ 9 * 5 ^ b * prodVal pref) = _
            rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_d,
              sigma_three_pow_five_pow,
              show powSum 3 9 = S9 by decide +kernel,
              ← sigVal_eq_sigma_prodVal hpref_pw
                (fun y hy => (htail7_fac y (by rw [hsp]; exact List.mem_append_left _ hy)).1)]
          have hd_eq : d = A9 * 5 ^ b * prodVal pref := by dsimp [d]
          rw [hsig_d, hd_eq] at hdef
          simpa only [mul_assoc] using hdef
        have hdef0 : S9 * powSum 5 b < 2 * (A9 * 5 ^ b) := by
          have h := hdef_pref [] tail7 rfl (by simp [tail7])
          simpa [sigVal, prodVal] using h
        have hhi_n : (A9 * 5 ^ b) * prodVal tail7 ≤ NMAX := by
          have heq : (A9 * 5 ^ b) * prodVal tail7 = n := by
            rw [hn_eq]; dsimp [m]; change 19683 * 5 ^ b * prodVal tail7 = 19683 * (5 ^ b * prodVal tail7); ring
          rw [heq]; exact Nat.le_pred_of_lt hbound
        have hcop_all : ∀ pref suf, tail7 = pref ++ suf → ∀ x ∈ suf,
            ((S9 * powSum 5 b) * sigVal pref) % x.1 ≠ 0 ∧
            Nat.gcd ((A9 * 5 ^ b) * prodVal pref) (powSum x.1 x.2) = 1 := by
          intro pref suf hsp x hx
          have hx_t7 : x ∈ tail7 := by rw [hsp]; exact List.mem_append_right _ hx
          have hxf := htail7_fac x hx_t7
          have hx_dvd_n : x.1 ∣ n := by
            have hmem : x.1 ^ x.2 ∈ tail7.map (fun y => y.1 ^ y.2) := List.mem_map.mpr ⟨x, hx_t7, rfl⟩
            have hd1 : x.1 ∣ prodVal tail7 := (dvd_pow_self x.1 (Nat.pos_iff_ne_zero.mp hxf.2.2)).trans (List.dvd_prod hmem)
            rw [hn_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd1 _) _
          have hS_dvd : (S9 * powSum 5 b) * sigVal pref ∣ sigma 1 n := by
            rw [hsig_n_eq, hsp]; simp only [sigVal, List.map_append, List.prod_append]
            exact ⟨sigVal suf, by dsimp [sigVal]; ring⟩
          have hP_dvd : (A9 * 5 ^ b) * prodVal pref ∣ n := by
            rw [hn_eq]; dsimp [m]; rw [hsp]
            simp only [prodVal, List.map_append, List.prod_append]
            exact ⟨prodVal suf, by change 19683 * (5 ^ b * (prodVal pref * prodVal suf)) = 19683 * 5 ^ b * prodVal pref * prodVal suf; ring⟩
          have hse_dvd : powSum x.1 x.2 ∣ sigma 1 n := by
            have hmem : powSum x.1 x.2 ∈ tail7.map (fun y => powSum y.1 y.2) := List.mem_map.mpr ⟨x, hx_t7, rfl⟩
            rw [hsig_n_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (List.dvd_prod hmem) _) _
          refine ⟨?_, ?_⟩
          · intro h0
            have hx_s : x.1 ∣ sigma 1 n := (Nat.dvd_of_mod_eq_zero h0).trans hS_dvd
            have h1 := Nat.dvd_one.mp (hcop_ns.gcd_eq_one ▸ Nat.dvd_gcd hx_dvd_n hx_s)
            exact hxf.1.ne_one h1
          · exact (hcop_ns.coprime_dvd_left hP_dvd).coprime_dvd_right hse_dvd
        have hD_eq : (S9 * powSum 5 b) * sigVal tail7 = 2 * (A9 * 5 ^ b) * prodVal tail7 + 2 ∨
            (S9 * powSum 5 b) * sigVal tail7 = 2 * (A9 * 5 ^ b) * prodVal tail7 + 22 := by
          have hs : (S9 * powSum 5 b) * sigVal tail7 = sigma 1 n := by rw [hsig_n_eq]; ring
          have hp : (A9 * 5 ^ b) * prodVal tail7 = n := by
            rw [hn_eq]; dsimp [m]; change 19683 * 5 ^ b * prodVal tail7 = 19683 * (5 ^ b * prodVal tail7); ring
          rw [hs, mul_assoc, hp]
          rcases hD_222 with h | h
          · left; exact (Nat.sub_eq_iff_eq_add hab_n.le).mp h |>.trans (add_comm _ _)
          · right; exact (Nat.sub_eq_iff_eq_add hab_n.le).mp h |>.trans (add_comm _ _)
        have hb_split : b = 2 + (b - 2) := (Nat.add_sub_of_le hb2).symm
        rw [hb_split] at hmod5 hdef0 hhi_n hdef_pref hcop_all hD_eq
        exact checkFiveD222_sound 12 2 le_rfl
          (by simpa only [show 5 ^ 2 = 25 by norm_num, show powSum 5 2 = 31 by decide] using checkFiveD222_ok)
          (b - 2) tail7 (by simp [tail7]) htail7_pw htail7_fac2 hmod5 hdef0 hhi_n hdef_pref hcop_all hD_eq
      · -- Subbranch 2b: D in {4, 8, 10, 14, 16, 20}
        have hD_pos : 0 < sigma 1 n - 2 * n := Nat.sub_pos_of_lt hab_n
        have hD_lt23 : sigma 1 n - 2 * n < 23 := Nat.lt_of_not_ge hD23
        have hne2 : sigma 1 n - 2 * n ≠ 2 := fun h => hD_222 (Or.inl h)
        have hne22 : sigma 1 n - 2 * n ≠ 22 := fun h => hD_222 (Or.inr h)
        have h135_dvd : 135 ∣ n := by
          have h1 : 27 ∣ 3 ^ 9 := by rw [show (27 : ℕ) = 3 ^ 3 by norm_num]; exact pow_dvd_pow 3 (by decide)
          have h2 : 5 ∣ 5 ^ b := dvd_pow_self 5 (Nat.pos_iff_ne_zero.mp hb)
          rw [hn_eq]; dsimp [m]
          exact (mul_dvd_mul h1 h2).trans ⟨prodVal tail7, by ring⟩
        have h135_lt : 135 < n := by
          have hm_pos : 1 ≤ m :=
            Nat.mul_pos (pow_pos (by decide : 0 < 5) b) (prodVal_pos fun x hx => (htail7_fac x hx).1.pos)
          have h39 : 135 < 3 ^ 9 := by decide +kernel
          rw [hn_eq]; nlinarith only [h39, hm_pos]
        exact close_small_excess ha h135_dvd h135_lt
          (small_D_cases hD_pos hD_lt23 h2_D hnot3_D hne2 hne22)

end Erdos470Card9V3Eq9

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro n hbound ho ha hprim h3 hcard h5 hnot7 he3
  exact Erdos470Card9V3Eq9.main_solution n hbound ho ha hprim h3 hcard h5 hnot7 he3
