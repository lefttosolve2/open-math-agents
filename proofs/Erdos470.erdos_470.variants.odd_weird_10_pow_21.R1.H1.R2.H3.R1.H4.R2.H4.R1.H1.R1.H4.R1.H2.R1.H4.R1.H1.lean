import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1

/-!
# Odd primitive abundant numbers below 10^21 with 9 prime factors, 5 | n, not 7 | n, and v_3(n) = 13

Every odd primitive abundant number n < 10^21 with 9 distinct prime factors, 5 | n, not 7 | n,
and n.factorization 3 = 13 is pseudoperfect.
1. Writing n = 3^13 * m with m = m' * p9^e9 and m' = 5^b * p3^e3 * ... * p8^e8, a tiny
   (129-node) kernel-verified branch-and-bound refutes not (3 | sigma(m')), hence 3 | sigma(n)
   and 3 | (sigma(n) - 2 * n).
2. We establish all-integer subset-sum coverage CoversAll on base divisors A = 3^13 * 5^b
   (for b >= 2, lo = 23, lifted from 675) and A = 3^13 * 5 * p3^e3 (for b = 1, p3 <= 53,
   lo <= 80, lifted from 405 * p3), and lift CoversAll across ALL remaining prime powers
   (every premature jump for j in {4..9} violates n < 10^21 directly since 3^13 * 5 = 7971615).
3. Deficiency of n / 3 gives 8 * sigma(Bfull) < 9 * Bfull, hence D = sigma(n) - 2 * n is
   covered by Covers3(135.properDivisors, 105) when D <= 105, and by CoversAll on n when D > 105.
-/

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1
-- Credit: @para1lel

namespace Erdos470Card9V3Eq13

open Finset ArithmeticFunction

private abbrev MMAX : ℕ := 627225474386306
private abbrev S13 : ℕ := 2391484
private abbrev A13_2 : ℕ := 3188646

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

private def check135Mult3 : Bool :=
  let mask := subsetMask [1, 3, 5, 9, 15, 27, 45]
  (List.range 36).all fun k => mask.testBit (3 * k)

private lemma check135Mult3_true : check135Mult3 = true := by decide +kernel

private lemma covers3_135 : Covers3 (135 : ℕ).properDivisors 105 := by
  intro x hx h3
  obtain ⟨k, rfl⟩ := h3
  have hk : k < 36 := by omega
  have hbit : (subsetMask [1, 3, 5, 9, 15, 27, 45]).testBit (3 * k) = true := by
    have hall := List.all_eq_true.mp check135Mult3_true
    exact hall k (List.mem_range.mpr hk)
  obtain ⟨s, hs, hsum⟩ := testBit_subsetMask_spec (by decide) hbit
  refine ⟨s, hs.trans ?_, hsum⟩
  intro d hd
  rw [List.mem_toFinset] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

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

private lemma powSum_ratio_mono {p e0 : ℕ} (hp : 1 ≤ p) :
    ∀ d, powSum p e0 * p ^ (e0 + d) ≤ powSum p (e0 + d) * p ^ e0
  | 0 => by simp
  | d + 1 => by
    have ihd := powSum_ratio_mono (e0 := e0) hp d
    rw [show e0 + (d + 1) = e0 + d + 1 by omega, pow_succ, powSum_rec p (e0 + d)]
    have h1 : powSum p e0 * (p ^ (e0 + d) * p) ≤ p * powSum p (e0 + d) * p ^ e0 := by
      calc powSum p e0 * (p ^ (e0 + d) * p) = powSum p e0 * p ^ (e0 + d) * p := by ring
        _ ≤ powSum p (e0 + d) * p ^ e0 * p := Nat.mul_le_mul_right p ihd
        _ = p * powSum p (e0 + d) * p ^ e0 := by ring
    calc powSum p e0 * (p ^ (e0 + d) * p) ≤ p * powSum p (e0 + d) * p ^ e0 := h1
      _ ≤ 1 * p ^ e0 + p * powSum p (e0 + d) * p ^ e0 := Nat.le_add_left _ _
      _ = (1 + p * powSum p (e0 + d)) * p ^ e0 := by ring

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow hp (i := 1)
  simpa [Finset.sum_range_succ, add_comm] using h

private lemma sigma_405 : sigma 1 405 = 726 := by
  rw [show (405 : ℕ) = 3 ^ 4 * 5 by norm_num,
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_prime (by decide : Nat.Prime 5)]
  decide

private lemma sigma_675 : sigma 1 675 = 1240 := by
  rw [show (675 : ℕ) = 3 ^ 3 * 5 ^ 2 by norm_num,
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by decide),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
  decide

private lemma sigma_3_13 : sigma 1 (3 ^ 13) = S13 := by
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

/- Part 3: CoversAll base certificates and lifting -/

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
    (h5C : 5 ∣ C) (hC_prop : ∀ v ∈ C.properDivisors, 5 * v ≤ C) (hlo : lo ≤ 109) :
    ∀ j : ℕ, 3 ≤ j →
      675 ≤ 3 ^ j * C →
      (lo ≤ 23 ∨ 1225 ≤ 3 ^ j * C) →
      16 * (3 ^ j * C) ≤ 9 * sigma 1 (3 ^ j * C) →
      CoversAll (3 ^ j * C).properDivisors lo (sigma 1 (3 ^ j * C) - 3 ^ j * C - lo) →
      CoversAll (3 ^ (j + 1) * C).properDivisors lo
        (sigma 1 (3 ^ (j + 1) * C) - 3 ^ (j + 1) * C - lo) := by
  intro j hj h675 hlo_or h16 hcov0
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
  have hW0_35 : 3 * m ≤ 5 * ((H - lo) + 1 - lo) := by
    rcases hlo_or with h23 | h1225 <;> omega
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

private lemma coversAll_3_13_five_pow {b : ℕ} (hb : 2 ≤ b) :
    CoversAll (3 ^ 13 * 5 ^ b).properDivisors 23
      (sigma 1 (3 ^ 13 * 5 ^ b) - 3 ^ 13 * 5 ^ b - 23) := by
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
        allInt_lift_three (pow_pos (by decide : 0 < 5) b) hcop3 h5C hC_prop (by omega)
          (s + 3) (by omega) h675 (Or.inl le_rfl) h16 ih
  exact hcov_a 13 (by decide)

/- Base Case 2: 12 seed certs 405 * p3 for p3 in {11..53} -/

private lemma sigma_405_mul_prime {p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime 405 p) :
    sigma 1 (405 * p ^ 1) = 726 * (p + 1) := by
  rw [pow_one, (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop,
    sigma_405, sigma_one_prime hp]

private lemma coversAll_405_11 : CoversAll (405 * 11 ^ 1).properDivisors 23
    (sigma 1 (405 * 11 ^ 1) - 405 * 11 ^ 1 - 23) := by
  have hcap : sigma 1 (405 * 11 ^ 1) - 405 * 11 ^ 1 - 23 = 4234 := by
    rw [sigma_405_mul_prime (by decide) (by decide)]; norm_num
  rw [hcap]
  exact check_seed_cert (405 * 11 ^ 1) 23 81 4234
    [1, 3, 5, 9, 11, 15, 27, 33] [45, 55, 81, 99, 135, 165, 297, 405, 495, 891, 1485]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma coversAll_405_13 : CoversAll (405 * 13 ^ 1).properDivisors 12
    (sigma 1 (405 * 13 ^ 1) - 405 * 13 ^ 1 - 12) := by
  have hcap : sigma 1 (405 * 13 ^ 1) - 405 * 13 ^ 1 - 12 = 4887 := by
    rw [sigma_405_mul_prime (by decide) (by decide)]; norm_num
  rw [hcap]
  exact check_seed_cert (405 * 13 ^ 1) 12 61 4887
    [1, 3, 5, 9, 13, 15, 27] [39, 45, 65, 81, 117, 135, 195, 351, 405, 585, 1053, 1755]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma coversAll_405_17 : CoversAll (405 * 17 ^ 1).properDivisors 12
    (sigma 1 (405 * 17 ^ 1) - 405 * 17 ^ 1 - 12) := by
  have hcap : sigma 1 (405 * 17 ^ 1) - 405 * 17 ^ 1 - 12 = 6171 := by
    rw [sigma_405_mul_prime (by decide) (by decide)]; norm_num
  rw [hcap]
  exact check_seed_cert (405 * 17 ^ 1) 12 38 6171
    [1, 3, 5, 9, 15, 17] [27, 45, 51, 81, 85, 135, 153, 255, 405, 459, 765, 1377, 2295]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma coversAll_405_19 : CoversAll (405 * 19 ^ 1).properDivisors 27
    (sigma 1 (405 * 19 ^ 1) - 405 * 19 ^ 1 - 27) := by
  have hcap : sigma 1 (405 * 19 ^ 1) - 405 * 19 ^ 1 - 27 = 6798 := by
    rw [sigma_405_mul_prime (by decide) (by decide)]; norm_num
  rw [hcap]
  exact check_seed_cert (405 * 19 ^ 1) 27 97 6798
    [1, 3, 5, 9, 15, 19, 27, 45] [57, 81, 95, 135, 171, 285, 405, 513, 855, 1539, 2565]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma coversAll_405_23 : CoversAll (405 * 23 ^ 1).properDivisors 35
    (sigma 1 (405 * 23 ^ 1) - 405 * 23 ^ 1 - 35) := by
  have hcap : sigma 1 (405 * 23 ^ 1) - 405 * 23 ^ 1 - 35 = 8074 := by
    rw [sigma_405_mul_prime (by decide) (by decide)]; norm_num
  rw [hcap]
  exact check_seed_cert (405 * 23 ^ 1) 35 162 8074
    [1, 3, 5, 9, 15, 23, 27, 45, 69] [81, 115, 135, 207, 345, 405, 621, 1035, 1863, 3105]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma coversAll_405_29 : CoversAll (405 * 29 ^ 1).properDivisors 68
    (sigma 1 (405 * 29 ^ 1) - 405 * 29 ^ 1 - 68) := by
  have hcap : sigma 1 (405 * 29 ^ 1) - 405 * 29 ^ 1 - 68 = 9967 := by
    rw [sigma_405_mul_prime (by decide) (by decide)]; norm_num
  rw [hcap]
  exact check_seed_cert (405 * 29 ^ 1) 68 234 9967
    [1, 3, 5, 9, 15, 27, 29, 45, 81, 87] [135, 145, 261, 405, 435, 783, 1305, 2349, 3915]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma coversAll_405_31 : CoversAll (405 * 31 ^ 1).properDivisors 39
    (sigma 1 (405 * 31 ^ 1) - 405 * 31 ^ 1 - 39) := by
  have hcap : sigma 1 (405 * 31 ^ 1) - 405 * 31 ^ 1 - 39 = 10638 := by
    rw [sigma_405_mul_prime (by decide) (by decide)]; norm_num
  rw [hcap]
  exact check_seed_cert (405 * 31 ^ 1) 39 178 10638
    [1, 3, 5, 9, 15, 27, 31, 45, 81] [93, 135, 155, 279, 405, 465, 837, 1395, 2511, 4185]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma coversAll_405_37 : CoversAll (405 * 37 ^ 1).properDivisors 72
    (sigma 1 (405 * 37 ^ 1) - 405 * 37 ^ 1 - 72) := by
  have hcap : sigma 1 (405 * 37 ^ 1) - 405 * 37 ^ 1 - 72 = 12531 := by
    rw [sigma_405_mul_prime (by decide) (by decide)]; norm_num
  rw [hcap]
  exact check_seed_cert (405 * 37 ^ 1) 72 262 12531
    [1, 3, 5, 9, 15, 27, 37, 45, 81, 111] [135, 185, 333, 405, 555, 999, 1665, 2997, 4995]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma coversAll_405_41 : CoversAll (405 * 41 ^ 1).properDivisors 80
    (sigma 1 (405 * 41 ^ 1) - 405 * 41 ^ 1 - 80) := by
  have hcap : sigma 1 (405 * 41 ^ 1) - 405 * 41 ^ 1 - 80 = 13807 := by
    rw [sigma_405_mul_prime (by decide) (by decide)]; norm_num
  rw [hcap]
  exact check_seed_cert (405 * 41 ^ 1) 80 270 13807
    [1, 3, 5, 9, 15, 27, 41, 45, 81, 123] [135, 205, 369, 405, 615, 1107, 1845, 3321, 5535]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma coversAll_405_43 : CoversAll (405 * 43 ^ 1).properDivisors 39
    (sigma 1 (405 * 43 ^ 1) - 405 * 43 ^ 1 - 39) := by
  have hcap : sigma 1 (405 * 43 ^ 1) - 405 * 43 ^ 1 - 39 = 14490 := by
    rw [sigma_405_mul_prime (by decide) (by decide)]; norm_num
  rw [hcap]
  exact check_seed_cert (405 * 43 ^ 1) 39 190 14490
    [1, 3, 5, 9, 15, 27, 43, 45, 81] [129, 135, 215, 387, 405, 645, 1161, 1935, 3483, 5805]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma coversAll_405_47 : CoversAll (405 * 47 ^ 1).properDivisors 39
    (sigma 1 (405 * 47 ^ 1) - 405 * 47 ^ 1 - 39) := by
  have hcap : sigma 1 (405 * 47 ^ 1) - 405 * 47 ^ 1 - 39 = 15774 := by
    rw [sigma_405_mul_prime (by decide) (by decide)]; norm_num
  rw [hcap]
  exact check_seed_cert (405 * 47 ^ 1) 39 194 15774
    [1, 3, 5, 9, 15, 27, 45, 47, 81] [135, 141, 235, 405, 423, 705, 1269, 2115, 3807, 6345]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma coversAll_405_53 : CoversAll (405 * 53 ^ 1).properDivisors 80
    (sigma 1 (405 * 53 ^ 1) - 405 * 53 ^ 1 - 80) := by
  have hcap : sigma 1 (405 * 53 ^ 1) - 405 * 53 ^ 1 - 80 = 17659 := by
    rw [sigma_405_mul_prime (by decide) (by decide)]; norm_num
  rw [hcap]
  exact check_seed_cert (405 * 53 ^ 1) 80 294 17659
    [1, 3, 5, 9, 15, 27, 45, 53, 81, 135] [159, 265, 405, 477, 795, 1431, 2385, 4293, 7155]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma allInt_lift_p3_405 {p lo : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hp53 : p ≤ 53)
    (hcop : Nat.Coprime 405 p) (hlo : lo ≤ 80) :
    ∀ f : ℕ, 1 ≤ f →
      CoversAll (405 * p ^ f).properDivisors lo (sigma 1 (405 * p ^ f) - 405 * p ^ f - lo) →
      CoversAll (405 * p ^ (f + 1)).properDivisors lo
        (sigma 1 (405 * p ^ (f + 1)) - 405 * p ^ (f + 1) - lo) := by
  intro f hf hcov0
  set m := 405 * p ^ f
  set m' := 405 * p ^ (f + 1)
  set pf := p ^ f
  set c := p ^ (f + 1)
  set H := sigma 1 m - m
  have hpf11 : 11 ≤ pf := hp11.trans (Nat.le_self_pow (by omega) p)
  have hc_eq : c = p * pf := by dsimp [c, pf]; rw [pow_succ']
  have hc_le : c ≤ 53 * pf := by rw [hc_eq]; exact Nat.mul_le_mul_right pf hp53
  have hc_ge : 11 * pf ≤ c := by rw [hc_eq]; exact Nat.mul_le_mul_right pf hp11
  have hsig_m : sigma 1 m = 726 * powSum p f := by
    rw [show m = 405 * p ^ f from rfl,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hcop.pow_right f),
      sigma_405, sigma_one_apply_prime_pow hp]
    rfl
  have hsig_m' : sigma 1 m' = 726 * powSum p (f + 1) := by
    rw [show m' = 405 * p ^ (f + 1) from rfl,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hcop.pow_right (f + 1)),
      sigma_405, sigma_one_apply_prime_pow hp]
    rfl
  have hps_ge : pf ≤ powSum p f := by
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    dsimp [pf]; rw [powSum_succ]; omega
  have hH_ge : 321 * pf ≤ H := by dsimp [H, m]; rw [hsig_m]; omega
  have hnot_p : ∀ d ∈ m.properDivisors, ¬ c ∣ d := by
    intro d hd hcd
    have hpm : p ^ (f + 1) ∣ 405 * p ^ f := hcd.trans (Nat.mem_properDivisors.mp hd).1
    rw [pow_succ', mul_comm p, mul_comm 405] at hpm
    have hp405 : p ∣ 405 := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos f)).mp hpm
    have := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp405 dvd_rfl)
    have := hp.two_le; omega
  set us : List ℕ := [1, 3, 5, 9, 15, 27, 45, 81, 135]
  have hnd : (us.map (· * c)).Nodup :=
    List.Nodup.map (fun a b h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < c) h) (by decide)
  have hdisj : ∀ d ∈ us.map (· * c), d ∉ m.properDivisors := by
    intro d hd hm_in
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hd
    exact hnot_p _ hm_in (dvd_mul_left c u)
  have hext : extendable ((H - lo) + 1 - lo) (us.map (· * c)) = true := by
    simp only [us, List.map_cons, List.map_nil, extendable, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩
  have hcov1 := coversAll_extend (by omega) hcov0 hnd hdisj hext
  have hsum : (us.map (· * c)).sum = 321 * c := by
    simp only [us, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [hsum] at hcov1
  have hm_fresh : m ∉ m.properDivisors ∪ (us.map (· * c)).toFinset := by
    rw [Finset.mem_union]; rintro (hm_in | h2)
    · exact (lt_irrefl m) (Nat.mem_properDivisors.mp hm_in).2
    · rw [List.mem_toFinset] at h2
      obtain ⟨u, _, heq⟩ := List.mem_map.mp h2
      have hpm : p ^ (f + 1) ∣ 405 * p ^ f := ⟨u, by dsimp [m, c] at heq; linarith⟩
      rw [pow_succ', mul_comm p, mul_comm 405] at hpm
      have hp405 : p ∣ 405 := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos f)).mp hpm
      have := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp405 dvd_rfl)
      have := hp.two_le; omega
  have hm_ov : lo + m ≤ (H - lo) + 321 * c + 1 := by dsimp [m]; omega
  have hcov2 := coversAll_insert hcov1 hm_fresh hm_ov
  have hhi : (H - lo) + 321 * c + m = sigma 1 m' - m' - lo := by
    have hsig_diff : sigma 1 m' = sigma 1 m + 726 * c := by
      rw [hsig_m', hsig_m, powSum_succ]; dsimp [c]; ring
    have hm'_eq : m' = 405 * c := rfl
    have hm_le : m ≤ sigma 1 m := by dsimp [H] at hH_ge; omega
    have hlo_le : lo ≤ H := by omega
    dsimp [H] at hlo_le ⊢; omega
  rw [hhi] at hcov2
  apply coversAll_mono hcov2
  intro d hd
  rw [Finset.mem_insert] at hd
  rw [Nat.mem_properDivisors]
  rcases hd with rfl | h1
  · exact ⟨⟨p, by dsimp [m', m]; rw [pow_succ]; ring⟩,
      by
        have : m' = m * p := by dsimp [m', m]; rw [pow_succ]; ring
        have hm_pos : 0 < m := by dsimp [m]; omega
        have hp2 : 2 ≤ p := hp.two_le
        rw [this]; nlinarith only [hm_pos, hp2]⟩
  · rw [Finset.mem_union] at h1
    rcases h1 with hm_in | h2
    · obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hm_in
      have hm'_eq : m' = m * p := by dsimp [m', m]; rw [pow_succ]; ring
      have hp1 : 1 ≤ p := hp.pos
      exact ⟨hdvd.trans ⟨p, by omega⟩, lt_of_lt_of_le hlt (by rw [hm'_eq]; nlinarith only [hp1])⟩
    · rw [List.mem_toFinset] at h2
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
      have hu_dvd : u ∣ 405 := by
        simp only [us, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hu_lt : u < 405 := by
        simp only [us, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      obtain ⟨k, hk⟩ := hu_dvd
      exact ⟨⟨k, by dsimp [m']; rw [hk]; ring⟩,
        Nat.mul_lt_mul_of_pos_right hu_lt (by omega : 0 < c)⟩

private lemma prime_in_11_53 {p : ℕ} (hp : p.Prime) (h1 : 11 ≤ p) (h2 : p ≤ 53) :
    p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨
    p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 := by
  interval_cases p <;> first | decide | (norm_num at hp)

private lemma coversAll_3_13_five_p_pow {p e : ℕ}
    (hp : p.Prime) (hp11 : 11 ≤ p) (hp53 : p ≤ 53) (he : 1 ≤ e) :
    ∃ lo, 1 ≤ lo ∧ lo ≤ 80 ∧
      CoversAll (3 ^ 13 * 5 * p ^ e).properDivisors lo
        (sigma 1 (3 ^ 13 * 5 * p ^ e) - 3 ^ 13 * 5 * p ^ e - lo) := by
  have hpc := prime_in_11_53 hp hp11 hp53
  have hcop405 : Nat.Coprime 405 p := by
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hbase : ∃ lo, 1 ≤ lo ∧ lo ≤ 80 ∧ CoversAll (405 * p ^ 1).properDivisors lo
      (sigma 1 (405 * p ^ 1) - 405 * p ^ 1 - lo) := by
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨23, by omega, by omega, coversAll_405_11⟩
    · exact ⟨12, by omega, by omega, coversAll_405_13⟩
    · exact ⟨12, by omega, by omega, coversAll_405_17⟩
    · exact ⟨27, by omega, by omega, coversAll_405_19⟩
    · exact ⟨35, by omega, by omega, coversAll_405_23⟩
    · exact ⟨68, by omega, by omega, coversAll_405_29⟩
    · exact ⟨39, by omega, by omega, coversAll_405_31⟩
    · exact ⟨72, by omega, by omega, coversAll_405_37⟩
    · exact ⟨80, by omega, by omega, coversAll_405_41⟩
    · exact ⟨39, by omega, by omega, coversAll_405_43⟩
    · exact ⟨39, by omega, by omega, coversAll_405_47⟩
    · exact ⟨80, by omega, by omega, coversAll_405_53⟩
  obtain ⟨lo, hlo1, hlo80, hcov1⟩ := hbase
  have hcov_405_pe : CoversAll (3 ^ 4 * (5 * p ^ e)).properDivisors lo
      (sigma 1 (3 ^ 4 * (5 * p ^ e)) - 3 ^ 4 * (5 * p ^ e) - lo) := by
    have heq : 3 ^ 4 * (5 * p ^ e) = 405 * p ^ e := by ring
    rw [heq]
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    clear he heq
    induction k with
    | zero => simpa only [Nat.zero_add] using hcov1
    | succ j ih => exact allInt_lift_p3_405 hp hp11 hp53 hcop405 hlo80 (j + 1) (by omega) ih
  have hcov_a : ∀ j, 4 ≤ j →
      CoversAll (3 ^ j * (5 * p ^ e)).properDivisors lo
        (sigma 1 (3 ^ j * (5 * p ^ e)) - 3 ^ j * (5 * p ^ e) - lo) := by
    intro j hj
    obtain ⟨t, rfl⟩ : ∃ t, j = t + 4 := ⟨j - 4, by omega⟩
    clear hj
    induction t with
    | zero => simpa only [Nat.zero_add] using hcov_405_pe
    | succ s ih =>
      set C := 5 * p ^ e
      have hcop3 : Nat.Coprime 3 C := by
        dsimp [C]
        exact Nat.Coprime.mul_right (by decide)
          (((Nat.coprime_primes (by decide : Nat.Prime 3) hp).mpr (by omega)).pow_right e)
      have h5C : 5 ∣ C := dvd_mul_right 5 _
      have hC_prop : ∀ v ∈ C.properDivisors, 5 * v ≤ C := by
        intro v hv
        obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hv
        obtain ⟨q, hq⟩ := hdvd
        have hq_gt1 : 1 < q := by
          have hv_pos : 0 < v := Nat.pos_of_dvd_of_pos ⟨q, hq⟩ (Nat.mul_pos (by decide) (pow_pos hp.pos e))
          nlinarith only [hq, hlt, hv_pos]
        have hq_ge5 : 5 ≤ q := by
          obtain ⟨r, hr_pr, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
          have hr_C : r ∣ 5 * p ^ e := hr_dvd.trans ⟨v, by dsimp [C] at hq; linarith⟩
          rcases hr_pr.dvd_mul.mp hr_C with h5r | hpr
          · have : r = 5 := ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd r h5r).resolve_left hr_pr.ne_one
            have := Nat.le_of_dvd (by omega) hr_dvd; omega
          · have : r = p := (hp.eq_one_or_self_of_dvd r (hr_pr.dvd_of_dvd_pow hpr)).resolve_left hr_pr.ne_one
            have := Nat.le_of_dvd (by omega) hr_dvd; omega
        calc 5 * v ≤ q * v := Nat.mul_le_mul_right v hq_ge5
          _ = C := by linarith
      have hpe11 : 11 ≤ p ^ e := hp11.trans (Nat.le_self_pow (by omega) p)
      have h3ge : 81 ≤ 3 ^ (s + 4) :=
        (by norm_num : 81 ≤ 3 ^ 4).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have h1225 : 1225 ≤ 3 ^ (s + 4) * C := by dsimp [C]; nlinarith only [h3ge, hpe11]
      have h16 : 16 * (3 ^ (s + 4) * C) ≤ 9 * sigma 1 (3 ^ (s + 4) * C) := by
        have hcop_p : Nat.Coprime (3 ^ (s + 4) * 5) (p ^ e) :=
          (Nat.Coprime.mul_left (((Nat.coprime_primes (by decide : Nat.Prime 3) hp).mpr (by omega)).pow_left _)
            ((Nat.coprime_primes (by decide : Nat.Prime 5) hp).mpr (by omega))).pow_right e
        have hsig_eq : sigma 1 (3 ^ (s + 4) * C) = (powSum 3 (s + 4) * powSum 5 1) * powSum p e := by
          rw [show 3 ^ (s + 4) * C = (3 ^ (s + 4) * 5 ^ 1) * p ^ e by dsimp [C]; ring,
            (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (by simpa using hcop_p),
            sigma_three_pow_five_pow, sigma_one_apply_prime_pow hp]
          rfl
        rw [hsig_eq]
        have h1 := sixteen_le_nine_sigma_three_five (s + 4) 1 (by omega) le_rfl
        have h2 : p ^ e ≤ powSum p e := by
          obtain ⟨k, hk⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
          rw [hk, powSum_succ]; omega
        calc 16 * (3 ^ (s + 4) * C) = (16 * (3 ^ (s + 4) * 5 ^ 1)) * p ^ e := by dsimp [C]; ring
          _ ≤ (9 * (powSum 3 (s + 4) * powSum 5 1)) * powSum p e := Nat.mul_le_mul h1 h2
          _ = 9 * ((powSum 3 (s + 4) * powSum 5 1) * powSum p e) := by ring
      simpa only [show s + 1 + 4 = (s + 4) + 1 by omega] using
        allInt_lift_three (Nat.mul_pos (by decide) (pow_pos hp.pos e)) hcop3 h5C hC_prop (by omega)
          (s + 4) (by omega) ((by omega : 675 ≤ 1225).trans h1225) (Or.inr h1225) h16 ih
  have hfinal := hcov_a 13 (by decide)
  rw [← mul_assoc] at hfinal
  exact ⟨lo, hlo1, hlo80, hfinal⟩

/- Part 4: All-integer prime-power lifting -/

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

/- Part 5: List products, prime-tail ceilings, and 129-node not-(3 | sigma(m')) refutation -/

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

private def primesSmall : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private lemma primesSmall_complete : primesComplete primesSmall = true := by decide +kernel

private lemma primesSmall_ge2 : ∀ q ∈ primesSmall, 2 ≤ q := by decide

private def minProdAcc : ℕ → List ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | _ + 1, [], _ => 0
  | k + 1, p :: rest, acc => minProdAcc k rest (acc * p)

private lemma minProdAcc_zero_of_lt : ∀ k ps acc, ps.length < k → minProdAcc k ps acc = 0
  | 0, _, _, h => by omega
  | _ + 1, [], _, _ => rfl
  | k + 1, _ :: rest, acc, h =>
    minProdAcc_zero_of_lt k rest _ (by simp only [List.length_cons] at h; omega)

private lemma minProdAcc_eq : ∀ k ps acc, k ≤ ps.length → minProdAcc k ps acc = acc * (ps.take k).prod
  | 0, _, acc, _ => by simp [minProdAcc]
  | _ + 1, [], _, h => by simp at h
  | k + 1, p :: rest, acc, h => by
    simp only [minProdAcc, List.take_succ_cons, List.prod_cons]
    rw [minProdAcc_eq k rest (acc * p) (by simp only [List.length_cons] at h; omega), mul_assoc]

private def ceilDenAcc : ℕ → List ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | _ + 1, [], _ => 0
  | k + 1, p :: rest, acc => ceilDenAcc k rest (acc * (p - 1))

private lemma ceilDenAcc_eq : ∀ k ps acc, k ≤ ps.length →
    ceilDenAcc k ps acc = acc * ((ps.take k).map (· - 1)).prod
  | 0, _, acc, _ => by simp [ceilDenAcc]
  | _ + 1, [], _, h => by simp at h
  | k + 1, p :: rest, acc, h => by
    simp only [ceilDenAcc, List.take_succ_cons, List.map_cons, List.prod_cons]
    rw [ceilDenAcc_eq k rest (acc * (p - 1)) (by simp only [List.length_cons] at h; omega), mul_assoc]

private def checkPowNot3 (cont : ℕ → ℕ → Bool) (p P sigP remMin pe se : ℕ) : ℕ → Bool
  | 0 => decide (MMAX < P * pe * remMin) || decide (A13_2 * (P * pe) ≤ S13 * (sigP * se))
  | fuel + 1 =>
    if MMAX < P * pe * remMin then true
    else if A13_2 * (P * pe) ≤ S13 * (sigP * se) then true
    else (if se % 3 == 0 then true else cont (P * pe) (sigP * se)) &&
      checkPowNot3 cont p P sigP remMin (pe * p) (se + pe * p) fuel

private lemma checkPowNot3_extract {cont : ℕ → ℕ → Bool} {p P sigP remMin : ℕ}
    (hp : 1 ≤ p) :
    ∀ (fuel e0 : ℕ), 1 ≤ e0 →
      checkPowNot3 cont p P sigP remMin (p ^ e0) (powSum p e0) fuel = true →
      ∀ t : ℕ,
        P * p ^ (e0 + t) * remMin ≤ MMAX →
        S13 * (sigP * powSum p (e0 + t)) < A13_2 * (P * p ^ (e0 + t)) →
        powSum p (e0 + t) % 3 ≠ 0 →
        cont (P * p ^ (e0 + t)) (sigP * powSum p (e0 + t)) = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro e0 _ h t hhi hdef _
    unfold checkPowNot3 at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    have hpow : p ^ e0 ≤ p ^ (e0 + t) := Nat.pow_le_pow_right hp (Nat.le_add_right e0 t)
    rcases h with h1 | h2
    · have : P * p ^ e0 * remMin ≤ P * p ^ (e0 + t) * remMin :=
        Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left P hpow)
      omega
    · have hmon := powSum_ratio_mono (e0 := e0) hp t
      have hmul1 : (A13_2 * (P * p ^ e0)) * p ^ (e0 + t) ≤ (S13 * (sigP * powSum p e0)) * p ^ (e0 + t) :=
        Nat.mul_le_mul_right _ h2
      have hmul2 : (S13 * sigP) * (powSum p e0 * p ^ (e0 + t)) ≤ (S13 * sigP) * (powSum p (e0 + t) * p ^ e0) :=
        Nat.mul_le_mul_left _ hmon
      have hmul3 : (A13_2 * (P * p ^ (e0 + t))) * p ^ e0 ≤ (S13 * (sigP * powSum p (e0 + t))) * p ^ e0 := by
        calc (A13_2 * (P * p ^ (e0 + t))) * p ^ e0
            = (A13_2 * (P * p ^ e0)) * p ^ (e0 + t) := by ring
          _ ≤ (S13 * (sigP * powSum p e0)) * p ^ (e0 + t) := hmul1
          _ = (S13 * sigP) * (powSum p e0 * p ^ (e0 + t)) := by ring
          _ ≤ (S13 * sigP) * (powSum p (e0 + t) * p ^ e0) := hmul2
          _ = (S13 * (sigP * powSum p (e0 + t))) * p ^ e0 := by ring
      have := Nat.le_of_mul_le_mul_right hmul3 (pow_pos hp e0)
      omega
  | succ fuel ih =>
    intro e0 he0 h t hhi hdef hmod3
    unfold checkPowNot3 at h
    by_cases h1 : MMAX < P * p ^ e0 * remMin
    · have hpow : p ^ e0 ≤ p ^ (e0 + t) := Nat.pow_le_pow_right hp (Nat.le_add_right e0 t)
      have : P * p ^ e0 * remMin ≤ P * p ^ (e0 + t) * remMin :=
        Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left P hpow)
      omega
    · rw [if_neg h1] at h
      by_cases h2 : A13_2 * (P * p ^ e0) ≤ S13 * (sigP * powSum p e0)
      · have hmon := powSum_ratio_mono (e0 := e0) hp t
        have hmul1 : (A13_2 * (P * p ^ e0)) * p ^ (e0 + t) ≤ (S13 * (sigP * powSum p e0)) * p ^ (e0 + t) :=
          Nat.mul_le_mul_right _ h2
        have hmul2 : (S13 * sigP) * (powSum p e0 * p ^ (e0 + t)) ≤ (S13 * sigP) * (powSum p (e0 + t) * p ^ e0) :=
          Nat.mul_le_mul_left _ hmon
        have hmul3 : (A13_2 * (P * p ^ (e0 + t))) * p ^ e0 ≤ (S13 * (sigP * powSum p (e0 + t))) * p ^ e0 := by
          calc (A13_2 * (P * p ^ (e0 + t))) * p ^ e0
              = (A13_2 * (P * p ^ e0)) * p ^ (e0 + t) := by ring
            _ ≤ (S13 * (sigP * powSum p e0)) * p ^ (e0 + t) := hmul1
            _ = (S13 * sigP) * (powSum p e0 * p ^ (e0 + t)) := by ring
            _ ≤ (S13 * sigP) * (powSum p (e0 + t) * p ^ e0) := hmul2
            _ = (S13 * (sigP * powSum p (e0 + t))) * p ^ e0 := by ring
        have := Nat.le_of_mul_le_mul_right hmul3 (pow_pos hp e0)
        omega
      · rw [if_neg h2, Bool.and_eq_true] at h
        cases t with
        | zero =>
          simp only [Nat.add_zero] at hmod3 ⊢
          have hne : (powSum p e0 % 3 == 0) = false := beq_false_of_ne hmod3
          simpa [hne] using h.1
        | succ t' =>
          have hstep : p ^ e0 * p = p ^ (e0 + 1) := (pow_succ p e0).symm
          have hright := h.2
          rw [hstep, ← powSum_succ] at hright
          have heq : e0 + (t' + 1) = (e0 + 1) + t' := by omega
          rw [heq] at hhi hdef hmod3 ⊢
          exact ih (e0 + 1) (by omega) hright t' hhi hdef hmod3

private def checkListNot3 (k : ℕ) (cont : List ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => false
  | p :: rest, P, sigP =>
    let mp := minProdAcc k (p :: rest) P
    if mp != 0 && decide (MMAX < mp) then true
    else
      let nr := minProdAcc k (p :: rest) 1
      let dr := ceilDenAcc k (p :: rest) 1
      if nr != 0 && decide (S13 * sigP * nr ≤ A13_2 * P * dr) then true
      else
        let remMin := minProdAcc (k - 1) rest 1
        if remMin == 0 then false
        else
          checkPowNot3 (fun P1 s1 => cont rest P1 s1) p P sigP remMin p (1 + p) 8 &&
          checkListNot3 k cont rest P sigP

private def checkSearchNot3 : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, _, _, _ => false
  | k + 2, ps, P, sigP => checkListNot3 (k + 2) (checkSearchNot3 (k + 1)) ps P sigP

private lemma checkSearchNot3_sound :
    ∀ (k : ℕ) (ps : List ℕ) (P sigP : ℕ) (fs : List (ℕ × ℕ)),
      1 ≤ P →
      primesComplete ps = true →
      (∀ q ∈ ps, 2 ≤ q) →
      checkSearchNot3 (k + 1) ps P sigP = true →
      fs.length = k + 1 →
      fs.Pairwise (fun x y => x.1 < y.1) →
      (∀ x ∈ fs, x.1.Prime ∧ 1 ≤ x.2) →
      (∀ a ∈ ps.head?, ∀ b ∈ (fs.map Prod.fst).head?, a ≤ b) →
      P * prodVal fs ≤ MMAX →
      (∀ pref suf, fs = pref ++ suf → suf ≠ [] →
        S13 * (sigP * sigVal pref) < A13_2 * (P * prodVal pref)) →
      (∀ x suf, fs = x :: suf → suf ≠ [] → powSum x.1 x.2 % 3 ≠ 0) →
      (∀ pref suf, fs = pref ++ suf → suf ≠ [] → ∀ y ∈ pref, powSum y.1 y.2 % 3 ≠ 0) →
      A13_2 * (P * prodVal fs) < S13 * (sigP * sigVal fs) →
      False := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ hchk; simp [checkSearchNot3] at hchk
  | succ k ihk =>
    intro ps P sigP fs hP hcomp hps2 hchk hlen hpw hfac hhead hhi hdef_pref hmod3_hd hmod3_all hab
    unfold checkSearchNot3 at hchk
    induction ps with
    | nil => simp [checkListNot3] at hchk
    | cons p rest ih =>
      unfold checkListNot3 at hchk
      dsimp only at hchk
      by_cases hpr : (minProdAcc (k + 2) (p :: rest) P != 0 &&
          decide (MMAX < minProdAcc (k + 2) (p :: rest) P)) = true
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hpr
        have hpslen : k + 2 ≤ (p :: rest).length := by
          by_contra! hlt
          exact hpr.1 (minProdAcc_zero_of_lt (k + 2) (p :: rest) P hlt)
        rw [minProdAcc_eq (k + 2) (p :: rest) P hpslen] at hpr
        have hpw' : (fs.map Prod.fst).Pairwise (· < ·) := by rw [List.pairwise_map]; exact hpw
        have hpr' : ∀ q ∈ fs.map Prod.fst, q.Prime := by
          intro q hq; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq; exact (hfac x hx).1
        have hfa := tail_bound_of_complete hcomp hpw' hpr' hhead
          (by simp only [List.length_map, hlen]; exact hpslen)
        rw [List.length_map, hlen, show k + 1 + 1 = k + 2 by omega] at hfa
        have hprod := prod_le_prodVal hfa (fun x hx => (hfac x hx).2)
        have := Nat.mul_le_mul_left P hprod
        omega
      · rw [if_neg hpr] at hchk
        by_cases hceil : (minProdAcc (k + 2) (p :: rest) 1 != 0 &&
            decide (S13 * sigP * minProdAcc (k + 2) (p :: rest) 1 ≤
              A13_2 * P * ceilDenAcc (k + 2) (p :: rest) 1)) = true
        · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hceil
          have hpslen : k + 2 ≤ (p :: rest).length := by
            by_contra! hlt
            exact hceil.1 (minProdAcc_zero_of_lt (k + 2) (p :: rest) 1 hlt)
          rw [minProdAcc_eq (k + 2) (p :: rest) 1 hpslen,
            ceilDenAcc_eq (k + 2) (p :: rest) 1 hpslen, one_mul, one_mul] at hceil
          have hpw' : (fs.map Prod.fst).Pairwise (· < ·) := by rw [List.pairwise_map]; exact hpw
          have hpr' : ∀ q ∈ fs.map Prod.fst, q.Prime := by
            intro q hq; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq; exact (hfac x hx).1
          have hfa := tail_bound_of_complete hcomp hpw' hpr' hhead
            (by simp only [List.length_map, hlen]; exact hpslen)
          rw [List.length_map, hlen, show k + 1 + 1 = k + 2 by omega] at hfa
          have hne : ((p :: rest).take (k + 2)) ≠ [] := by simp
          have hge2 : ∀ q ∈ (p :: rest).take (k + 2), 2 ≤ q :=
            fun q hq => hps2 q (List.mem_of_mem_take hq)
          have hlt := ceiling_list_lt hne hge2 hfa
          set nr := ((p :: rest).take (k + 2)).prod
          set dr := (((p :: rest).take (k + 2)).map (· - 1)).prod
          have hsigP_pos : 0 < sigP := by
            by_contra! h0
            have hs0 : sigP = 0 := by omega
            rw [hs0] at hab; simp at hab
          have h1 : (S13 * sigP) * (dr * sigVal fs) < (S13 * sigP) * (nr * prodVal fs) :=
            Nat.mul_lt_mul_of_pos_left hlt (by positivity)
          have h2 : (S13 * sigP * nr) * prodVal fs ≤ (A13_2 * P * dr) * prodVal fs :=
            Nat.mul_le_mul_right _ hceil.2
          have h3 : (S13 * (sigP * sigVal fs)) * dr < (A13_2 * (P * prodVal fs)) * dr := by
            calc (S13 * (sigP * sigVal fs)) * dr = (S13 * sigP) * (dr * sigVal fs) := by ring
              _ < (S13 * sigP) * (nr * prodVal fs) := h1
              _ = (S13 * sigP * nr) * prodVal fs := by ring
              _ ≤ (A13_2 * P * dr) * prodVal fs := h2
              _ = (A13_2 * (P * prodVal fs)) * dr := by ring
          have := Nat.lt_of_mul_lt_mul_right h3
          omega
        · rw [if_neg hceil] at hchk
          have hsubk : k + 2 - 1 = k + 1 := by omega
          rw [hsubk] at hchk
          have hrm_ne : minProdAcc (k + 1) rest 1 ≠ 0 := by
            intro h0; simp [h0] at hchk
          rw [if_neg (by simp [hrm_ne]), Bool.and_eq_true] at hchk
          cases fs with
          | nil => simp at hlen
          | cons x tail =>
            have htail_len : tail.length = k + 1 := by simpa using hlen
            have hx_ge : p ≤ x.1 := hhead p rfl x.1 rfl
            by_cases hx_eq : x.1 = p
            · have hrest_len : k + 1 ≤ rest.length := by
                by_contra! hlt
                exact hrm_ne (minProdAcc_zero_of_lt (k + 1) rest 1 hlt)
              have htail_head : ∀ a ∈ rest.head?, ∀ b ∈ (tail.map Prod.fst).head?, a ≤ b := by
                intro a ha b hb
                cases rest with
                | nil => simp at ha
                | cons p' rest' =>
                  cases tail with
                  | nil => simp at hb
                  | cons y tail' =>
                    simp only [List.head?_cons, List.map_cons, Option.mem_def, Option.some.injEq] at ha hb
                    subst ha; subst hb
                    have hlt : x.1 < y.1 := (List.pairwise_cons.mp hpw).1 y (by simp)
                    rw [hx_eq] at hlt
                    exact next_prime_ge hcomp (hfac y (by simp)).1 hlt
              have hremMin_le : minProdAcc (k + 1) rest 1 ≤ prodVal tail := by
                rw [minProdAcc_eq (k + 1) rest 1 hrest_len, one_mul]
                have hpw' : (tail.map Prod.fst).Pairwise (· < ·) := by
                  rw [List.pairwise_map]; exact (List.pairwise_cons.mp hpw).2
                have hpr' : ∀ q ∈ tail.map Prod.fst, q.Prime := by
                  intro q hq; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
                  exact (hfac y (by simp [hy])).1
                have hfa := tail_bound_of_complete (primesComplete_tail hcomp) hpw' hpr' htail_head
                  (by simp only [List.length_map, htail_len]; exact hrest_len)
                rw [List.length_map, htail_len] at hfa
                exact prod_le_prodVal hfa (fun y hy => (hfac y (by simp [hy])).2)
              have hxe : 1 ≤ x.2 := (hfac x (by simp)).2
              have hp_pos : 1 ≤ p := (hx_eq ▸ (hfac x (by simp)).1).pos
              have htail_ne : tail ≠ [] := by intro h0; simp [h0] at htail_len
              have hPpe_hi : P * p ^ (1 + (x.2 - 1)) * minProdAcc (k + 1) rest 1 ≤ MMAX := by
                have h1e : 1 + (x.2 - 1) = x.2 := by omega
                rw [h1e, ← hx_eq]
                have h1 : P * x.1 ^ x.2 * minProdAcc (k + 1) rest 1 ≤ P * x.1 ^ x.2 * prodVal tail :=
                  Nat.mul_le_mul_left _ hremMin_le
                have h2 : P * x.1 ^ x.2 * prodVal tail = P * prodVal (x :: tail) := by
                  rw [prodVal_cons]; ring
                exact (h1.trans_eq h2).trans hhi
              have hPpe_def : S13 * (sigP * powSum p (1 + (x.2 - 1))) < A13_2 * (P * p ^ (1 + (x.2 - 1))) := by
                have h1e : 1 + (x.2 - 1) = x.2 := by omega
                rw [h1e, ← hx_eq]
                simpa [sigVal, prodVal] using hdef_pref [x] tail rfl htail_ne
              have hx_mod3 : powSum p (1 + (x.2 - 1)) % 3 ≠ 0 := by
                have h1e : 1 + (x.2 - 1) = x.2 := by omega
                rw [h1e, ← hx_eq]
                exact hmod3_hd x tail rfl htail_ne
              have hcp : checkPowNot3 (fun P1 s1 => checkSearchNot3 (k + 1) rest P1 s1) p P sigP
                  (minProdAcc (k + 1) rest 1) (p ^ 1) (powSum p 1) 8 = true := by
                simpa only [pow_one, powSum_one] using hchk.1
              have hnxt := checkPowNot3_extract hp_pos 8 1 (by omega) hcp (x.2 - 1) hPpe_hi hPpe_def hx_mod3
              have h1e : 1 + (x.2 - 1) = x.2 := by omega
              rw [h1e] at hnxt
              exact ihk rest (P * p ^ x.2) (sigP * powSum p x.2) tail
                (Nat.mul_pos hP (pow_pos hp_pos _))
                (primesComplete_tail hcomp) (fun q hq => hps2 q (by simp [hq]))
                hnxt htail_len (List.pairwise_cons.mp hpw).2
                (fun y hy => hfac y (by simp [hy])) htail_head
                (by rw [mul_assoc, ← hx_eq, ← prodVal_cons]; exact hhi)
                (fun pref suf hts hsuf => by
                  have h := hdef_pref (x :: pref) suf (by rw [List.cons_append, hts]) hsuf
                  rw [sigVal_cons, prodVal_cons, hx_eq] at h
                  simpa only [mul_assoc] using h)
                (fun y suf hts hsuf => hmod3_all [x, y] suf (by simp [hts]) hsuf y (by simp))
                (fun pref suf hts hsuf y hy =>
                  hmod3_all (x :: pref) suf (by rw [List.cons_append, hts]) hsuf y (by simp [hy]))
                (by rw [mul_assoc, mul_assoc, ← hx_eq, ← prodVal_cons, ← sigVal_cons]; exact hab)
            · have hlt : p < x.1 := lt_of_le_of_ne hx_ge (Ne.symm hx_eq)
              cases rest with
              | nil => simp [checkListNot3] at hchk
              | cons p' rest' =>
                have hp'le : p' ≤ x.1 := next_prime_ge hcomp (hfac x (by simp)).1 hlt
                exact ih (primesComplete_tail hcomp) (fun q hq => hps2 q (by simp [hq]))
                  (fun a ha b hb => by
                    simp only [List.head?_cons, List.map_cons, Option.mem_def, Option.some.injEq] at ha hb
                    subst ha; subst hb; exact hp'le) hchk.2

private def checkFivePowNot3 (bPow bSig : ℕ) : ℕ → Bool
  | 0 =>
    let mp := minProdAcc 7 primesSmall bPow
    mp != 0 && decide (MMAX < mp)
  | fuel + 1 =>
    let mp := minProdAcc 7 primesSmall bPow
    if mp != 0 && decide (MMAX < mp) then true
    else (if bSig % 3 == 0 then true else checkSearchNot3 7 primesSmall bPow bSig) &&
      checkFivePowNot3 (bPow * 5) (bSig + bPow * 5) fuel

private lemma checkFivePowNot3_true : checkFivePowNot3 5 6 10 = true := by decide +kernel

private lemma checkFivePowNot3_sound :
    ∀ (fuel b0 : ℕ), 1 ≤ b0 →
      checkFivePowNot3 (5 ^ b0) (powSum 5 b0) fuel = true →
      ∀ (t : ℕ) (fs : List (ℕ × ℕ)),
        fs.length = 7 →
        fs.Pairwise (fun x y => x.1 < y.1) →
        (∀ x ∈ fs, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2) →
        5 ^ (b0 + t) * prodVal fs ≤ MMAX →
        powSum 5 (b0 + t) % 3 ≠ 0 →
        (∀ pref suf, fs = pref ++ suf → suf ≠ [] →
          S13 * (powSum 5 (b0 + t) * sigVal pref) < A13_2 * (5 ^ (b0 + t) * prodVal pref)) →
        (∀ pref suf, fs = pref ++ suf → suf ≠ [] → ∀ y ∈ pref, powSum y.1 y.2 % 3 ≠ 0) →
        A13_2 * (5 ^ (b0 + t) * prodVal fs) < S13 * (powSum 5 (b0 + t) * sigVal fs) →
        False := by
  intro fuel
  induction fuel with
  | zero =>
    intro b0 _ h t fs hlen hpw hfac hhi _ _ _ _
    unfold checkFivePowNot3 at h
    dsimp only at h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    have hpslen : 7 ≤ primesSmall.length := by decide
    rw [minProdAcc_eq 7 primesSmall (5 ^ b0) hpslen] at h
    have hhead : ∀ a ∈ primesSmall.head?, ∀ b ∈ (fs.map Prod.fst).head?, a ≤ b := by
      intro a ha b hb
      have ha11 : a = 11 := by simp [primesSmall] at ha; exact ha.symm
      subst ha11
      cases fs with
      | nil => simp at hb
      | cons x tl =>
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst hb; exact (hfac x (by simp)).2.1
    have hpw' : (fs.map Prod.fst).Pairwise (· < ·) := by rw [List.pairwise_map]; exact hpw
    have hpr' : ∀ q ∈ fs.map Prod.fst, q.Prime := by
      intro q hq; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq; exact (hfac x hx).1
    have hfa := tail_bound_of_complete primesSmall_complete hpw' hpr' hhead
      (by simp only [List.length_map, hlen]; exact hpslen)
    rw [List.length_map, hlen] at hfa
    have hprod := prod_le_prodVal hfa (fun x hx => (hfac x hx).2.2)
    have hpow : 5 ^ b0 ≤ 5 ^ (b0 + t) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right b0 t)
    have h1 : 5 ^ b0 * (primesSmall.take 7).prod ≤ 5 ^ (b0 + t) * prodVal fs :=
      Nat.mul_le_mul hpow hprod
    omega
  | succ fuel ih =>
    intro b0 hb0 h t fs hlen hpw hfac hhi hmod5 hdef_pref hmod_all hab
    unfold checkFivePowNot3 at h
    dsimp only at h
    have hhead : ∀ a ∈ primesSmall.head?, ∀ b ∈ (fs.map Prod.fst).head?, a ≤ b := by
      intro a ha b hb
      have ha11 : a = 11 := by simp [primesSmall] at ha; exact ha.symm
      subst ha11
      cases fs with
      | nil => simp at hb
      | cons x tl =>
        simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst hb; exact (hfac x (by simp)).2.1
    by_cases hpr : (minProdAcc 7 primesSmall (5 ^ b0) != 0 &&
        decide (MMAX < minProdAcc 7 primesSmall (5 ^ b0))) = true
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hpr
      have hpslen : 7 ≤ primesSmall.length := by decide
      rw [minProdAcc_eq 7 primesSmall (5 ^ b0) hpslen] at hpr
      have hpw' : (fs.map Prod.fst).Pairwise (· < ·) := by rw [List.pairwise_map]; exact hpw
      have hpr' : ∀ q ∈ fs.map Prod.fst, q.Prime := by
        intro q hq; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq; exact (hfac x hx).1
      have hfa := tail_bound_of_complete primesSmall_complete hpw' hpr' hhead
        (by simp only [List.length_map, hlen]; exact hpslen)
      rw [List.length_map, hlen] at hfa
      have hprod := prod_le_prodVal hfa (fun x hx => (hfac x hx).2.2)
      have hpow : 5 ^ b0 ≤ 5 ^ (b0 + t) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right b0 t)
      have h1 : 5 ^ b0 * (primesSmall.take 7).prod ≤ 5 ^ (b0 + t) * prodVal fs :=
        Nat.mul_le_mul hpow hprod
      omega
    · rw [if_neg hpr, Bool.and_eq_true] at h
      cases t with
      | zero =>
        simp only [Nat.add_zero] at hhi hmod5 hdef_pref hmod_all hab
        have hne : (powSum 5 b0 % 3 == 0) = false := beq_false_of_ne hmod5
        have hsearch : checkSearchNot3 7 primesSmall (5 ^ b0) (powSum 5 b0) = true := by
          simpa [hne] using h.1
        exact checkSearchNot3_sound 6 primesSmall (5 ^ b0) (powSum 5 b0) fs
          (pow_pos (by decide : 0 < 5) b0) primesSmall_complete primesSmall_ge2 hsearch hlen hpw
          (fun x hx => ⟨(hfac x hx).1, (hfac x hx).2.2⟩) hhead hhi hdef_pref
          (fun x suf hxs hsuf => hmod_all [x] suf (by simpa using hxs) hsuf x (by simp))
          hmod_all hab
      | succ t' =>
        have hstep : 5 ^ b0 * 5 = 5 ^ (b0 + 1) := (pow_succ 5 b0).symm
        have h2 := h.2
        rw [hstep, ← powSum_succ] at h2
        have hbt : b0 + (t' + 1) = (b0 + 1) + t' := by omega
        rw [hbt] at hhi hmod5 hdef_pref hab
        exact ih (b0 + 1) (by omega) h2 t' fs hlen hpw hfac hhi hmod5 hdef_pref hmod_all hab

/- Part 6: Direct premature-jump elimination for ALL j in {4..9} and final assembly -/

private lemma no_bad_prefix_step {n b P sigP pj : ℕ} {fs rem : List (ℕ × ℕ)}
    (hbound : n < 10 ^ 21) (hb : 1 ≤ b)
    (hP_eq : P = 3 ^ 13 * 5 ^ b * prodVal fs)
    (hsigP_eq : sigP = powSum 3 13 * powSum 5 b * sigVal fs)
    (hn_eq : n = P * prodVal rem)
    (hrem_fac : ∀ x ∈ rem, x.1.Prime ∧ 1 ≤ x.2)
    (hpj_le : ∀ x ∈ rem, pj ≤ x.1)
    (hpj_gt : 7 * sigP < 1496 * pj)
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
    have h1 := sixteen_le_nine_sigma_three_five 13 b (by decide) hb
    have h2 := prodVal_le_sigVal fs
    calc 16 * (3 ^ 13 * 5 ^ b * prodVal fs) = 16 * (3 ^ 13 * 5 ^ b) * prodVal fs := by ring
      _ ≤ 9 * (powSum 3 13 * powSum 5 b) * sigVal fs := Nat.mul_le_mul h1 h2
      _ = 9 * (powSum 3 13 * powSum 5 b * sigVal fs) := by ring
  have h112P : 112 * P < 13464 * pj := by omega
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
  have hpow_P : 112 ^ r * P ^ (r + 1) < 13464 ^ r * 10 ^ 21 := by
    have h1 : (112 * P) ^ r ≤ (13464 * pj) ^ r := Nat.pow_le_pow_left h112P.le r
    rw [mul_pow, mul_pow] at h1
    have h2 : P * (112 ^ r * P ^ r) ≤ P * (13464 ^ r * pj ^ r) := Nat.mul_le_mul_left P h1
    have h3 : 13464 ^ r * (P * pj ^ r) < 13464 ^ r * 10 ^ 21 :=
      Nat.mul_lt_mul_of_pos_left hP_pj_lt (by positivity)
    calc 112 ^ r * P ^ (r + 1) = P * (112 ^ r * P ^ r) := by rw [pow_succ']; ring
      _ ≤ P * (13464 ^ r * pj ^ r) := h2
      _ = 13464 ^ r * (P * pj ^ r) := by ring
      _ < 13464 ^ r * 10 ^ 21 := h3
  have h3a : (3 ^ 13 : ℕ) = 1594323 := by norm_num
  have h5b : 5 ≤ 5 ^ b := Nat.le_self_pow (by omega) 5
  have hfs11 : 11 ^ fs.length ≤ prodVal fs :=
    eleven_pow_le_prodVal (fun x hx => ⟨(hfs_fac x hx).2.1, (hfs_fac x hx).2.2⟩)
  have hP_lo : 7971615 * 11 ^ fs.length ≤ P := by
    rw [hP_eq, h3a]
    have h35 : 7971615 ≤ 1594323 * 5 ^ b := by nlinarith only [h5b]
    exact Nat.mul_le_mul h35 hfs11
  rcases hkr with ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 87687765 ^ 7 ≤ P ^ 7 := Nat.pow_le_pow_left (by omega) 7
    norm_num at h1 hpow_P; omega
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 964565415 ^ 6 ≤ P ^ 6 := Nat.pow_le_pow_left (by omega) 6
    norm_num at h1 hpow_P; omega
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 10610219565 ^ 5 ≤ P ^ 5 := Nat.pow_le_pow_left (by omega) 5
    norm_num at h1 hpow_P; omega
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 116712415215 ^ 4 ≤ P ^ 4 := Nat.pow_le_pow_left (by omega) 4
    norm_num at h1 hpow_P; omega
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 1283836567365 ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at h1 hpow_P; omega
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 14122202241015 ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left (by omega) 2
    norm_num at h1 hpow_P; omega

private lemma close_with_base_allInt {n b A lo : ℕ} {Bfs : List (ℕ × ℕ)}
    (hbound : n < 10 ^ 21) (ha : n.Abundant)
    (hb : 1 ≤ b) (hlo1 : 1 ≤ lo) (hlo80 : lo ≤ 80)
    (h135A : 135 ∣ A) (h3D : 3 ∣ sigma 1 n - 2 * n)
    (hA_ge : 7971615 ≤ A) (h16A : 16 * A ≤ 9 * sigma 1 A)
    (hcovA : CoversAll A.properDivisors lo (sigma 1 A - A - lo))
    (hA_form : ∃ Afs : List (ℕ × ℕ),
      A = 3 ^ 13 * 5 ^ b * prodVal Afs ∧
      sigma 1 A = powSum 3 13 * powSum 5 b * sigVal Afs ∧
      (Afs ++ Bfs).length = 7 ∧
      (Afs ++ Bfs).Pairwise (fun x y => x.1 < y.1) ∧
      (∀ x ∈ Afs ++ Bfs, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2))
    (hcop_AB : Nat.Coprime A (prodVal Bfs))
    (hn_eq : n = A * prodVal Bfs)
    (h8B : 8 * sigVal Bfs < 9 * prodVal Bfs)
    (hfirst : ∀ x tl, Bfs = x :: tl →
      (∃ Afs : List (ℕ × ℕ), A = 3 ^ 13 * 5 ^ b * prodVal Afs ∧ Afs = []) →
      lo * x.1 + lo ≤ (sigma 1 A - A - lo) + 1) :
    n.Pseudoperfect := by
  obtain ⟨Afs, hA_prod, hA_sig, hAB_len, hAB_pw, hAB_fac⟩ := hA_form
  have hA_pos : 0 < A := by omega
  set M := sigma 1 A - A - lo
  have hlo_le_M : lo ≤ M := by dsimp [M]; omega
  have h7sigA : 7 * sigma 1 A ≤ 17 * M := by dsimp [M]; omega
  have hB_pw : Bfs.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hAB_pw).2.1
  have hB_fac : ∀ x ∈ Bfs, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2 :=
    fun x hx => hAB_fac x (List.mem_append_right _ hx)
  have hlift_B : ∀ (pre suf : List (ℕ × ℕ)), Bfs = pre ++ suf →
      ∃ S ⊆ (A * prodVal pre).properDivisors, CoversAll S lo (M * sigVal pre) := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil =>
      intro _ _
      exact ⟨A.properDivisors, by simp [prodVal], by simpa [sigVal] using hcovA⟩
    | append_singleton pre x ih =>
      intro suf hsplit
      have hsplit' : Bfs = pre ++ (x :: suf) := by simpa [List.append_assoc] using hsplit
      obtain ⟨S, hS_sub, hS_cov⟩ := ih (x :: suf) hsplit'
      have hx_mem : x ∈ Bfs := by rw [hsplit']; simp
      have hxf := hB_fac x hx_mem
      have hcop_pre_x : Nat.Coprime (A * prodVal pre) x.1 := by
        apply Nat.Coprime.mul_left
        · have hdvd : x.1 ∣ prodVal Bfs := by
            rw [hsplit']; simp only [prodVal, List.map_append, List.map_cons,
              List.prod_append, List.prod_cons]
            exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self x.1 (by omega)) _) _
          exact hcop_AB.coprime_dvd_right hdvd
        · apply Nat.Coprime.symm
          apply coprime_of_lt_primes
          intro y hy
          have hy_lt : y.1 < x.1 := by
            rw [hsplit', List.pairwise_append] at hB_pw
            exact hB_pw.2.2 y hy x (by simp)
          exact (Nat.coprime_primes hxf.1 (hB_fac y (by rw [hsplit']; exact List.mem_append_left _ hy)).1).mpr
            (ne_of_gt hy_lt)
      have hstep_x : lo * x.1 + lo ≤ M * sigVal pre + 1 := by
        by_cases hpre0 : (Afs ++ pre).length = 0
        · have hAfs0 : Afs = [] := by
            rw [List.length_append] at hpre0
            exact List.eq_nil_of_length_eq_zero (by omega)
          have hpre_nil : pre = [] := by
            rw [List.length_append] at hpre0
            exact List.eq_nil_of_length_eq_zero (by omega)
          subst hpre_nil
          simp only [List.nil_append] at hsplit'
          simpa [sigVal] using hfirst x suf hsplit' ⟨Afs, hA_prod, hAfs0⟩
        · by_contra! hgt
          set P := A * prodVal pre
          set sigP := sigma 1 A * sigVal pre
          have hP_eq : P = 3 ^ 13 * 5 ^ b * prodVal (Afs ++ pre) := by
            dsimp [P]; rw [hA_prod]; simp [prodVal, List.map_append, List.prod_append, mul_assoc]
          have hsigP_eq : sigP = powSum 3 13 * powSum 5 b * sigVal (Afs ++ pre) := by
            dsimp [sigP]; rw [hA_sig]; simp [sigVal, List.map_append, List.prod_append, mul_assoc]
          have h7sigP : 7 * sigP < 1496 * x.1 := by
            have h1 : 7 * sigP ≤ 17 * (M * sigVal pre) := by
              dsimp [sigP]
              calc 7 * (sigma 1 A * sigVal pre) = (7 * sigma 1 A) * sigVal pre := by ring
                _ ≤ (17 * M) * sigVal pre := Nat.mul_le_mul_right _ h7sigA
                _ = 17 * (M * sigVal pre) := by ring
            have hlo_bound : lo * x.1 + lo ≤ 88 * x.1 := by
              have : lo * x.1 ≤ 80 * x.1 := Nat.mul_le_mul_right x.1 hlo80
              have hx11 : 11 ≤ x.1 := hxf.2.1
              omega
            omega
          set rem := x :: suf
          have hn_rem : n = P * prodVal rem := by
            rw [hn_eq, hsplit']; dsimp [P, rem]
            simp [prodVal, List.map_append, List.prod_append, mul_assoc]
          have hrem_fac : ∀ y ∈ rem, y.1.Prime ∧ 1 ≤ y.2 := by
            intro y hy
            have hf := hB_fac y (by rw [hsplit']; exact List.mem_append_right _ hy)
            exact ⟨hf.1, hf.2.2⟩
          have hx_le : ∀ y ∈ rem, x.1 ≤ y.1 := by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | h1
            · exact le_rfl
            · rw [hsplit', List.pairwise_append] at hB_pw
              exact le_of_lt ((List.pairwise_cons.mp hB_pw.2.1).1 y h1)
          have hlen_sum : (Afs ++ pre).length + rem.length = 7 := by
            have h1 : (Afs ++ Bfs).length = (Afs ++ pre).length + rem.length := by
              rw [hsplit', ← List.append_assoc, List.length_append]
            omega
          have hrem_len : 1 ≤ rem.length := by simp [rem]
          have hkr : ((Afs ++ pre).length = 1 ∧ rem.length = 6) ∨
              ((Afs ++ pre).length = 2 ∧ rem.length = 5) ∨
              ((Afs ++ pre).length = 3 ∧ rem.length = 4) ∨
              ((Afs ++ pre).length = 4 ∧ rem.length = 3) ∨
              ((Afs ++ pre).length = 5 ∧ rem.length = 2) ∨
              ((Afs ++ pre).length = 6 ∧ rem.length = 1) := by omega
          exact no_bad_prefix_step hbound hb hP_eq hsigP_eq hn_rem hrem_fac hx_le h7sigP
            (fun y hy => hAB_fac y (by rw [hsplit', ← List.append_assoc]; exact List.mem_append_left _ hy)) hkr
      have hlo_le_pre : lo ≤ M * sigVal pre := by
        have h1 : 1 ≤ sigVal pre := by
          have := prodVal_pos (fs := pre) (fun y hy => (hB_fac y (by rw [hsplit']; exact List.mem_append_left _ hy)).1.pos)
          have := prodVal_le_sigVal pre
          omega
        nlinarith only [hlo_le_M, h1]
      obtain ⟨S', hS'_sub, hS'_cov⟩ := coversAll_mul_prime_pow hxf.1 hcop_pre_x
        hlo1 hlo_le_pre hS_sub hS_cov hstep_x
      refine ⟨S', ?_, ?_⟩
      · simpa [prodVal, List.map_append, List.prod_append, mul_assoc] using hS'_sub
      · simpa [sigVal, List.map_append, List.prod_append, mul_assoc] using hS'_cov
  obtain ⟨Sn, hSn_sub, hSn_cov⟩ := hlift_B Bfs [] (by simp)
  rw [← hn_eq] at hSn_sub
  have hAb_n : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
  by_cases hD_le105 : sigma 1 n - 2 * n ≤ 105
  · obtain ⟨s, hs, hsum⟩ := covers3_135 (sigma 1 n - 2 * n) hD_le105 h3D
    have h135n : 135 ∣ n := h135A.trans ⟨prodVal Bfs, hn_eq⟩
    have h135_sub : (135 : ℕ).properDivisors ⊆ n.properDivisors := by
      intro d hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
      exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h135n, lt_of_lt_of_le hlt (Nat.le_of_dvd ha.pos h135n)⟩
    exact pseudo_of_excess ha.pos (hs.trans h135_sub) (by omega)
  · have hsig_n : sigma 1 n = sigma 1 A * sigVal Bfs := by
      rw [hn_eq, (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_AB,
        sigVal_eq_sigma_prodVal hB_pw (fun x hx => (hB_fac x hx).1)]
    have hD_le : sigma 1 n - 2 * n ≤ M * sigVal Bfs := by
      have hA_lo : (A + lo) * sigVal Bfs ≤ 2 * (A * prodVal Bfs) := by
        have h1 : 8 * ((A + lo) * sigVal Bfs) ≤ 9 * (A + lo) * prodVal Bfs := by
          have := Nat.mul_le_mul_left (A + lo) h8B.le
          calc 8 * ((A + lo) * sigVal Bfs) = (A + lo) * (8 * sigVal Bfs) := by ring
            _ ≤ (A + lo) * (9 * prodVal Bfs) := this
            _ = 9 * (A + lo) * prodVal Bfs := by ring
        have h2 : 9 * (A + lo) ≤ 16 * A := by omega
        have h3 : 9 * (A + lo) * prodVal Bfs ≤ 8 * (2 * (A * prodVal Bfs)) := by
          have := Nat.mul_le_mul_right (prodVal Bfs) h2
          calc 9 * (A + lo) * prodVal Bfs ≤ (16 * A) * prodVal Bfs := this
            _ = 8 * (2 * (A * prodVal Bfs)) := by ring
        exact Nat.le_of_mul_le_mul_left (h1.trans h3) (by decide)
      have hM_eq : M * sigVal Bfs = sigma 1 A * sigVal Bfs - (A + lo) * sigVal Bfs := by
        dsimp [M]
        rw [Nat.sub_sub, Nat.sub_mul]
      rw [hM_eq, hsig_n, hn_eq]
      omega
    obtain ⟨s, hs, hsum⟩ := hSn_cov (sigma 1 n - 2 * n) (by omega) hD_le
    exact pseudo_of_excess ha.pos (hs.trans hSn_sub) (by omega)

/- Part 7: Main theorem -/

private lemma aux_2254 {AA SS : ℕ} (h1 : 7971615 ≤ AA) (h2 : 16 * AA ≤ 9 * SS) :
    2254 ≤ SS - AA - 23 + 1 := by omega

private lemma main_solution (n : ℕ) (hbound : n < 10 ^ 21) (ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hcard : n.primeFactors.card = 9) (h5 : 5 ∣ n)
    (hnot7 : ¬ 7 ∣ n) (he3 : n.factorization 3 = 13) : n.Pseudoperfect := by
  have hn0 : n ≠ 0 := ha.pos.ne'
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  set ps := n.primeFactors.sort (· ≤ ·)
  have hps_len : ps.length = 9 := by simpa [ps, Finset.length_sort] using hcard
  have hps_pw : ps.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have hps_mem : ∀ p ∈ ps, p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 7 := by
    intro p hp
    have hmem := (Finset.mem_sort _).mp hp
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have hdvd := Nat.dvd_of_mem_primeFactors hmem
    refine ⟨hpr, hdvd, ?_, ?_⟩
    · rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hdvd)
    · rintro rfl; exact hnot7 hdvd
  rcases hps_eq : ps with _ | ⟨q1, _ | ⟨q2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | ⟨p9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [hps_eq] at hps_len
  rw [hps_eq] at hps_pw hps_mem
  have h3_in : 3 ∈ [q1, q2, p3, p4, p5, p6, p7, p8, p9] := by
    rw [← hps_eq]; exact (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨hp3, h3, hn0⟩)
  have h5_in : 5 ∈ [q1, q2, p3, p4, p5, p6, p7, p8, p9] := by
    rw [← hps_eq]; exact (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨hp5, h5, hn0⟩)
  have hq1_eq : q1 = 3 := by
    have hq1p := hps_mem q1 (by simp)
    have hq1_ge3 : 3 ≤ q1 := by have := hq1p.1.two_le; omega
    have hq1_le3 : q1 ≤ 3 := by
      rcases List.mem_cons.mp h3_in with rfl | htl
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hps_pw).1 3 htl)
    omega
  subst hq1_eq
  have hpw2 := (List.pairwise_cons.mp hps_pw).2
  have hq2_eq : q2 = 5 := by
    have h3_lt_q2 : 3 < q2 := (List.pairwise_cons.mp hps_pw).1 q2 (by simp)
    have hq2p := hps_mem q2 (by simp)
    have hq2_ge5 : 5 ≤ q2 := by
      by_contra! hlt; interval_cases q2; norm_num at hq2p
    have hq2_le5 : q2 ≤ 5 := by
      rcases List.mem_cons.mp h5_in with h | htl
      · omega
      · rcases List.mem_cons.mp htl with rfl | htl2
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hpw2).1 5 htl2)
    omega
  subst hq2_eq
  have hpw3 := (List.pairwise_cons.mp hpw2).2
  have hp3_ge11 : 11 ≤ p3 := by
    have h5_lt : 5 < p3 := (List.pairwise_cons.mp hpw2).1 p3 (by simp)
    have hp3p := hps_mem p3 (by simp)
    by_contra! hlt
    interval_cases p3 <;> first | omega | (have := hp3p.1; norm_num at this)
  set b := n.factorization 5
  have hb : 1 ≤ b := hp5.factorization_pos_of_dvd hn0 h5
  set tail7 : List (ℕ × ℕ) :=
    [(p3, n.factorization p3), (p4, n.factorization p4), (p5, n.factorization p5),
     (p6, n.factorization p6), (p7, n.factorization p7), (p8, n.factorization p8),
     (p9, n.factorization p9)]
  have htail7_pw : tail7.Pairwise (fun x y => x.1 < y.1) := by
    simpa [tail7, List.pairwise_map] using hpw3
  have htail7_fac : ∀ x ∈ tail7, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2 := by
    have hpw_u := hpw3
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw_u
    have hcheck : ∀ q, q ∈ [p3, p4, p5, p6, p7, p8, p9] → 11 ≤ q →
        q.Prime ∧ 11 ≤ q ∧ 1 ≤ n.factorization q := by
      intro q hq h11
      have hm := hps_mem q (by simp [hq])
      exact ⟨hm.1, h11, hm.1.factorization_pos_of_dvd hn0 hm.2.1⟩
    intro x hx
    simp only [tail7, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hcheck p3 (by simp) (by omega)
    · exact hcheck p4 (by simp) (by omega)
    · exact hcheck p5 (by simp) (by omega)
    · exact hcheck p6 (by simp) (by omega)
    · exact hcheck p7 (by simp) (by omega)
    · exact hcheck p8 (by simp) (by omega)
    · exact hcheck p9 (by simp) (by omega)
  set m := 5 ^ b * prodVal tail7
  have hn_eq : n = 3 ^ 13 * m := by
    have hprod := (Nat.prod_primeFactors_pow_factorization hn0).symm
    have hnodup : ps.Nodup := Finset.sort_nodup _ _
    have h1 : (ps.map fun p => p ^ n.factorization p).prod = n := by
      rw [← List.prod_toFinset _ hnodup, Finset.sort_toFinset]
      exact hprod
    rw [hps_eq] at h1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, he3, mul_one] at h1
    dsimp [m, tail7, prodVal, b]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linarith
  have hcop_5_t7 : Nat.Coprime (5 ^ b) (prodVal tail7) := by
    apply coprime_of_lt_primes
    intro x hx
    have hxf := htail7_fac x hx
    exact ((Nat.coprime_primes hp5 hxf.1).mpr (by omega)).pow_left b
  have hcop_3_m : Nat.Coprime 3 m := by
    dsimp [m]
    apply Nat.Coprime.mul_right ((by decide : Nat.Coprime 3 5).pow_right b)
    apply coprime_of_lt_primes
    intro x hx
    have hxf := htail7_fac x hx
    exact (Nat.coprime_primes hp3 hxf.1).mpr (by omega)
  have hsig_m : sigma 1 m = powSum 5 b * sigVal tail7 := by
    rw [show m = 5 ^ b * prodVal tail7 from rfl,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_5_t7,
      sigma_one_apply_prime_pow hp5,
      sigVal_eq_sigma_prodVal htail7_pw (fun x hx => (htail7_fac x hx).1)]
    rfl
  have hsig_n_eq : sigma 1 n = S13 * (powSum 5 b * sigVal tail7) := by
    rw [hn_eq, (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hcop_3_m.pow_left 13),
      sigma_3_13, hsig_m]
  have hm_hi : m ≤ MMAX := by
    by_contra! hgt
    have h1 : 3 ^ 13 * (MMAX + 1) ≤ n := by rw [hn_eq]; exact Nat.mul_le_mul_left _ hgt
    have h2 : 10 ^ 21 ≤ 3 ^ 13 * (MMAX + 1) := by decide +kernel
    exact not_lt_of_ge (h2.trans h1) hbound
  have hab_m : A13_2 * m < S13 * (powSum 5 b * sigVal tail7) := by
    have hAb : 2 * n < sigma 1 n := by
      rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
    rw [hsig_n_eq, hn_eq] at hAb
    have h2eq : 2 * (3 ^ 13 * m) = A13_2 * m := by norm_num; ring
    rw [h2eq] at hAb
    exact hAb
  have hdef_pref : ∀ pref suf, tail7 = pref ++ suf → suf ≠ [] →
      S13 * (powSum 5 b * sigVal pref) < A13_2 * (5 ^ b * prodVal pref) := by
    intro pref suf hsplit hsuf_ne
    set d := 3 ^ 13 * (5 ^ b * prodVal pref)
    have hprod_split : prodVal tail7 = prodVal pref * prodVal suf := by
      rw [hsplit]; simp [prodVal, List.map_append, List.prod_append]
    have hd_dvd : d ∣ n := ⟨prodVal suf, by rw [hn_eq]; dsimp [d, m]; rw [hprod_split]; ring⟩
    have hsuf_gt1 : 1 < prodVal suf := by
      obtain ⟨y, tl, hy⟩ := List.exists_cons_of_ne_nil hsuf_ne
      rw [hy, prodVal_cons]
      have hyf := htail7_fac y (by rw [hsplit, hy]; simp)
      have h2 : 2 ≤ y.1 ^ y.2 := hyf.1.two_le.trans (Nat.le_self_pow (by omega) y.1)
      have htl : 1 ≤ prodVal tl := prodVal_pos fun z hz => (htail7_fac z (by rw [hsplit, hy]; simp [hz])).1.pos
      nlinarith only [h2, htl]
    have hd_pos : 0 < d := by
      have hp_pos := prodVal_pos (fs := pref) fun z hz => (htail7_fac z (by rw [hsplit]; exact List.mem_append_left _ hz)).1.pos
      dsimp [d]; exact Nat.mul_pos (pow_pos (by decide : 0 < 3) 13) (Nat.mul_pos (pow_pos (by decide : 0 < 5) b) hp_pos)
    have hd_lt : d < n := by
      have hnd : n = d * prodVal suf := by rw [hn_eq]; dsimp [d, m]; rw [hprod_split]; ring
      rw [hnd]; nlinarith only [hd_pos, hsuf_gt1]
    have hdef_d := deficient_sigma hd_pos.ne' (hprim d (Nat.mem_properDivisors.mpr ⟨hd_dvd, hd_lt⟩))
    have hcop_5_p : Nat.Coprime (5 ^ b) (prodVal pref) := by
      apply coprime_of_lt_primes
      intro x hx
      have hxf := htail7_fac x (by rw [hsplit]; exact List.mem_append_left _ hx)
      exact ((Nat.coprime_primes hp5 hxf.1).mpr (by omega)).pow_left b
    have hcop_3_p : Nat.Coprime (3 ^ 13) (5 ^ b * prodVal pref) := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.mul_right ((by decide : Nat.Coprime 3 5).pow_right b)
      apply coprime_of_lt_primes
      intro x hx
      have hxf := htail7_fac x (by rw [hsplit]; exact List.mem_append_left _ hx)
      exact (Nat.coprime_primes hp3 hxf.1).mpr (by omega)
    have hpw_pref : pref.Pairwise (fun x y => x.1 < y.1) := by
      rw [hsplit, List.pairwise_append] at htail7_pw; exact htail7_pw.1
    have hpr_pref : ∀ x ∈ pref, x.1.Prime := fun x hx => (htail7_fac x (by rw [hsplit]; exact List.mem_append_left _ hx)).1
    rw [show d = 3 ^ 13 * (5 ^ b * prodVal pref) from rfl,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_3_p,
      sigma_3_13,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_5_p,
      sigma_one_apply_prime_pow hp5,
      ← sigVal_eq_sigma_prodVal hpw_pref hpr_pref] at hdef_d
    have h2eq : 2 * (3 ^ 13 * (5 ^ b * prodVal pref)) = A13_2 * (5 ^ b * prodVal pref) := by norm_num; ring
    rw [h2eq] at hdef_d
    exact hdef_d
  -- Step 1: 129-node kernel check forces 3 | sigma(n), hence 3 | (sigma 1 n - 2 * n)!
  have h3_sig_n : 3 ∣ sigma 1 n := by
    by_contra hnot3
    have hnot3_5 : powSum 5 b % 3 ≠ 0 := by
      intro h0
      rw [hsig_n_eq] at hnot3
      exact hnot3 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) _) _)
    have hnot3_all : ∀ pref suf, tail7 = pref ++ suf → suf ≠ [] → ∀ y ∈ pref, powSum y.1 y.2 % 3 ≠ 0 := by
      intro pref suf hsplit _ y hy h0
      have hy_t7 : y ∈ tail7 := by rw [hsplit]; exact List.mem_append_left _ hy
      have hdvd_y : powSum y.1 y.2 ∣ sigVal tail7 := by
        have hmem_map : powSum y.1 y.2 ∈ tail7.map (fun x => powSum x.1 x.2) :=
          List.mem_map.mpr ⟨y, hy_t7, rfl⟩
        exact List.dvd_prod hmem_map
      rw [hsig_n_eq] at hnot3
      exact hnot3 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((Nat.dvd_of_mod_eq_zero h0).trans hdvd_y) _) _)
    have hm_hi' : 5 ^ b * prodVal tail7 ≤ MMAX := hm_hi
    have hab_m' : A13_2 * (5 ^ b * prodVal tail7) < S13 * (powSum 5 b * sigVal tail7) := hab_m
    have hb_split : b = 1 + (b - 1) := by omega
    rw [hb_split] at hm_hi' hnot3_5 hdef_pref hab_m'
    exact checkFivePowNot3_sound 10 1 le_rfl (by simpa only [pow_one, powSum_one] using checkFivePowNot3_true)
      (b - 1) tail7 (by simp [tail7]) htail7_pw htail7_fac hm_hi' hnot3_5 hdef_pref hnot3_all hab_m'
  have h3_D : 3 ∣ sigma 1 n - 2 * n :=
    Nat.dvd_sub h3_sig_n (dvd_mul_of_dvd_right h3 2)
  -- Step 2: Deficiency of n/3 = 3^12 * m gives 8 * (powSum 5 b * sigVal tail7) < 9 * (5^b * prodVal tail7)
  have hdef12 : powSum 3 12 * (powSum 5 b * sigVal tail7) < 2 * (3 ^ 12 * m) := by
    have hm_pos : 0 < m :=
      Nat.mul_pos (pow_pos (by decide : 0 < 5) b) (prodVal_pos fun x hx => (htail7_fac x hx).1.pos)
    have hd_mem : 3 ^ 12 * m ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨3, by rw [hn_eq]; ring⟩, ?_⟩
      have hlt : 3 ^ 12 * m < 3 * (3 ^ 12 * m) := by nlinarith only [hm_pos]
      have heq : 3 * (3 ^ 12 * m) = n := by rw [hn_eq]; ring
      rwa [heq] at hlt
    have hdef := deficient_sigma (Nat.mul_pos (pow_pos (by decide : 0 < 3) 12) hm_pos).ne' (hprim _ hd_mem)
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hcop_3_m.pow_left 12),
      sigma_one_apply_prime_pow hp3, hsig_m] at hdef
    exact hdef
  have h8B_full : 8 * sigVal tail7 < 9 * prodVal tail7 := by
    have h16_12 := sixteen_le_nine_sigma_three_five 12 b (by decide) hb
    have h1 : 16 * (3 ^ 12 * 5 ^ b) * sigVal tail7 ≤ 9 * (powSum 3 12 * powSum 5 b) * sigVal tail7 :=
      Nat.mul_le_mul_right _ h16_12
    have h2 : 9 * (powSum 3 12 * (powSum 5 b * sigVal tail7)) < 9 * (2 * (3 ^ 12 * m)) :=
      Nat.mul_lt_mul_of_pos_left hdef12 (by decide)
    have h3 : (2 * (3 ^ 12 * 5 ^ b)) * (8 * sigVal tail7) < (2 * (3 ^ 12 * 5 ^ b)) * (9 * prodVal tail7) := by
      calc (2 * (3 ^ 12 * 5 ^ b)) * (8 * sigVal tail7) = 16 * (3 ^ 12 * 5 ^ b) * sigVal tail7 := by ring
        _ ≤ 9 * (powSum 3 12 * powSum 5 b) * sigVal tail7 := h1
        _ = 9 * (powSum 3 12 * (powSum 5 b * sigVal tail7)) := by ring
        _ < 9 * (2 * (3 ^ 12 * m)) := h2
        _ = (2 * (3 ^ 12 * 5 ^ b)) * (9 * prodVal tail7) := by dsimp [m]; ring
    exact Nat.lt_of_mul_lt_mul_left h3
  -- Step 3: Abundancy ceiling helper for tail7
  have hceil_contradict : ∀ (rs : List ℕ), rs.length = 7 →
      primesComplete rs = true →
      (∀ r ∈ rs, 2 ≤ r) →
      (∀ a0 ∈ rs.head?, a0 ≤ p3) →
      (powSum 3 13 * powSum 5 b) * rs.prod ≤ (2 * (3 ^ 13 * 5 ^ b)) * (rs.map (· - 1)).prod → False := by
    intro rs hlen hcomp hge2 hhd hle
    have hfa : List.Forall₂ (· ≤ ·) rs (tail7.map Prod.fst) := by
      have h := tail_bound_of_complete hcomp hpw3
        (fun q hq => (hps_mem q (by simp [hq])).1)
        (fun a0 ha0 c hc => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
          subst hc; exact hhd a0 ha0)
        (by simp [hlen])
      have htake : rs.take ([p3, p4, p5, p6, p7, p8, p9] : List ℕ).length = rs := by
        rw [List.take_of_length_le (by simp [hlen])]
      rw [htake] at h; exact h
    have hlt := ceiling_list_lt (by intro h0; simp [h0] at hlen) hge2 hfa
    have hAb : 2 * (3 ^ 13 * 5 ^ b * prodVal tail7) < powSum 3 13 * powSum 5 b * sigVal tail7 := by
      have hS : powSum 3 13 = S13 := by decide +kernel
      have hA : 2 * (3 ^ 13 * 5 ^ b * prodVal tail7) = A13_2 * m := by dsimp [m]; norm_num; ring
      rw [hS, hA]; simpa only [mul_assoc] using hab_m
    have h1 : (powSum 3 13 * powSum 5 b) * ((rs.map (· - 1)).prod * sigVal tail7) <
        (powSum 3 13 * powSum 5 b) * (rs.prod * prodVal tail7) :=
      Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos (powSum_pos 3 13) (powSum_pos 5 b))
    have h2 : (powSum 3 13 * powSum 5 b * rs.prod) * prodVal tail7 ≤
        (2 * (3 ^ 13 * 5 ^ b) * (rs.map (· - 1)).prod) * prodVal tail7 :=
      Nat.mul_le_mul_right _ hle
    have h3 : (powSum 3 13 * powSum 5 b * sigVal tail7) * (rs.map (· - 1)).prod <
        (2 * (3 ^ 13 * 5 ^ b * prodVal tail7)) * (rs.map (· - 1)).prod := by
      calc (powSum 3 13 * powSum 5 b * sigVal tail7) * (rs.map (· - 1)).prod
          = (powSum 3 13 * powSum 5 b) * ((rs.map (· - 1)).prod * sigVal tail7) := by ring
        _ < (powSum 3 13 * powSum 5 b) * (rs.prod * prodVal tail7) := h1
        _ = (powSum 3 13 * powSum 5 b * rs.prod) * prodVal tail7 := by ring
        _ ≤ (2 * (3 ^ 13 * 5 ^ b) * (rs.map (· - 1)).prod) * prodVal tail7 := h2
        _ = (2 * (3 ^ 13 * 5 ^ b * prodVal tail7)) * (rs.map (· - 1)).prod := by ring
    exact absurd (Nat.lt_of_mul_lt_mul_right h3) (not_lt_of_gt hAb)
  have h3_13_ceil : 2 * powSum 3 13 < 3 * 3 ^ 13 := by decide +kernel
  -- Step 4: Case split on b >= 2 vs b = 1
  by_cases hb2 : 2 ≤ b
  · -- Case 1: b >= 2, base A = 3^13 * 5^b, lo = 23
    have hp3_le97 : p3 ≤ 97 := by
      by_contra! hgt
      have hp3_101 : 101 ≤ p3 := by
        have hpr := (htail7_fac (p3, n.factorization p3) (by simp [tail7])).1
        by_contra! hlt
        interval_cases p3 <;> norm_num at hpr
      have h5b_ceil : 4 * powSum 5 b < 5 * 5 ^ b := by
        have h := powSum_mul_sub_one 5 b (by decide)
        rw [pow_succ'] at h
        have h54 : 5 - 1 = 4 := rfl
        rw [h54] at h
        linarith only [h]
      have h8_le : 8 * (powSum 3 13 * powSum 5 b) ≤ 15 * (3 ^ 13 * 5 ^ b) := by
        have hm := Nat.mul_le_mul h3_13_ceil.le h5b_ceil.le
        calc 8 * (powSum 3 13 * powSum 5 b) = (2 * powSum 3 13) * (4 * powSum 5 b) := by ring
          _ ≤ (3 * 3 ^ 13) * (5 * 5 ^ b) := hm
          _ = 15 * (3 ^ 13 * 5 ^ b) := by ring
      have hconst : 15 * ([101, 103, 107, 109, 113, 127, 131] : List ℕ).prod ≤
          16 * (([101, 103, 107, 109, 113, 127, 131] : List ℕ).map (· - 1)).prod := by decide +kernel
      have hle : (powSum 3 13 * powSum 5 b) * ([101, 103, 107, 109, 113, 127, 131] : List ℕ).prod ≤
          (2 * (3 ^ 13 * 5 ^ b)) * (([101, 103, 107, 109, 113, 127, 131] : List ℕ).map (· - 1)).prod := by
        have h1 := Nat.mul_le_mul_right ([101, 103, 107, 109, 113, 127, 131] : List ℕ).prod h8_le
        have h2 := Nat.mul_le_mul_left (3 ^ 13 * 5 ^ b) hconst
        have h3 : 8 * ((powSum 3 13 * powSum 5 b) * ([101, 103, 107, 109, 113, 127, 131] : List ℕ).prod) ≤
            8 * ((2 * (3 ^ 13 * 5 ^ b)) * (([101, 103, 107, 109, 113, 127, 131] : List ℕ).map (· - 1)).prod) := by
          calc _ = 8 * (powSum 3 13 * powSum 5 b) * ([101, 103, 107, 109, 113, 127, 131] : List ℕ).prod := by ring
            _ ≤ 15 * (3 ^ 13 * 5 ^ b) * ([101, 103, 107, 109, 113, 127, 131] : List ℕ).prod := h1
            _ = (3 ^ 13 * 5 ^ b) * (15 * ([101, 103, 107, 109, 113, 127, 131] : List ℕ).prod) := by ring
            _ ≤ (3 ^ 13 * 5 ^ b) * (16 * (([101, 103, 107, 109, 113, 127, 131] : List ℕ).map (· - 1)).prod) := h2
            _ = 8 * ((2 * (3 ^ 13 * 5 ^ b)) * (([101, 103, 107, 109, 113, 127, 131] : List ℕ).map (· - 1)).prod) := by ring
        exact Nat.le_of_mul_le_mul_left h3 (by decide)
      exact hceil_contradict [101, 103, 107, 109, 113, 127, 131] rfl (by decide +kernel) (by decide)
        (fun a0 ha0 => by simp at ha0; omega) hle
    have h135A : 135 ∣ 3 ^ 13 * 5 ^ b := by
      have h1 : 27 ∣ 3 ^ 13 := by rw [show (27 : ℕ) = 3 ^ 3 by norm_num]; exact pow_dvd_pow 3 (by decide)
      have h2 : 5 ∣ 5 ^ b := dvd_pow_self 5 (by omega)
      exact mul_dvd_mul h1 h2
    have hA_ge : 7971615 ≤ 3 ^ 13 * 5 ^ b := by
      have h3v : (3 ^ 13 : ℕ) = 1594323 := by norm_num
      have h5v : 5 ≤ 5 ^ b := Nat.le_self_pow (by omega) 5
      rw [h3v]; nlinarith only [h5v]
    have h16A : 16 * (3 ^ 13 * 5 ^ b) ≤ 9 * sigma 1 (3 ^ 13 * 5 ^ b) := by
      rw [sigma_three_pow_five_pow]; exact sixteen_le_nine_sigma_three_five 13 b (by decide) hb
    have hcop_AB : Nat.Coprime (3 ^ 13 * 5 ^ b) (prodVal tail7) := by
      apply coprime_of_lt_primes
      intro x hx
      have hxf := htail7_fac x hx
      apply Nat.Coprime.mul_left
      · exact ((Nat.coprime_primes hp3 hxf.1).mpr (by omega)).pow_left 13
      · exact ((Nat.coprime_primes hp5 hxf.1).mpr (by omega)).pow_left b
    exact close_with_base_allInt (A := 3 ^ 13 * 5 ^ b) (lo := 23) (Bfs := tail7)
      hbound ha hb (by decide) (by decide) h135A h3_D hA_ge h16A
      (coversAll_3_13_five_pow hb2)
      ⟨[], by simp [prodVal], by rw [sigma_three_pow_five_pow]; simp [sigVal],
        by simp [tail7], by simpa using htail7_pw, fun x hx => htail7_fac x hx⟩
      hcop_AB (by rw [hn_eq]; dsimp [m]; ring) h8B_full
      (fun x tl hxt _ => by
        have hxp3 : x.1 = p3 := by
          have := congrArg (fun l => (l.map Prod.fst).head?) hxt
          simpa [tail7] using this.symm
        have hA_val : 23 * x.1 + 23 ≤ 2254 := by rw [hxp3]; linarith only [hp3_le97]
        exact hA_val.trans (aux_2254 hA_ge h16A))
  · -- Case 2: b = 1, base A = 3^13 * 5 * p3^e3
    have hb1 : b = 1 := by omega
    rw [hb1, pow_one, powSum_one] at hceil_contradict
    have hp3_le53 : p3 ≤ 53 := by
      by_contra! hgt
      have hp3_59 : 59 ≤ p3 := by
        have hpr := (htail7_fac (p3, n.factorization p3) (by simp [tail7])).1
        by_contra! hlt
        interval_cases p3 <;> norm_num at hpr
      have hconst : 9 * ([59, 61, 67, 71, 73, 79, 83] : List ℕ).prod ≤
          10 * (([59, 61, 67, 71, 73, 79, 83] : List ℕ).map (· - 1)).prod := by decide +kernel
      have hle : (powSum 3 13 * (1 + 5)) * ([59, 61, 67, 71, 73, 79, 83] : List ℕ).prod ≤
          (2 * (3 ^ 13 * 5)) * (([59, 61, 67, 71, 73, 79, 83] : List ℕ).map (· - 1)).prod := by
        have h1 : powSum 3 13 * (1 + 5) ≤ 9 * 3 ^ 13 := by decide +kernel
        have h2 := Nat.mul_le_mul_right ([59, 61, 67, 71, 73, 79, 83] : List ℕ).prod h1
        have h3 := Nat.mul_le_mul_left (3 ^ 13) hconst
        calc (powSum 3 13 * (1 + 5)) * ([59, 61, 67, 71, 73, 79, 83] : List ℕ).prod
            ≤ (9 * 3 ^ 13) * ([59, 61, 67, 71, 73, 79, 83] : List ℕ).prod := h2
          _ = 3 ^ 13 * (9 * ([59, 61, 67, 71, 73, 79, 83] : List ℕ).prod) := by ring
          _ ≤ 3 ^ 13 * (10 * (([59, 61, 67, 71, 73, 79, 83] : List ℕ).map (· - 1)).prod) := h3
          _ = (2 * (3 ^ 13 * 5)) * (([59, 61, 67, 71, 73, 79, 83] : List ℕ).map (· - 1)).prod := by ring
      exact hceil_contradict [59, 61, 67, 71, 73, 79, 83] rfl (by decide +kernel) (by decide)
        (fun a0 ha0 => by simp at ha0; omega) hle
    set e3 := n.factorization p3
    have hp3_pr : p3.Prime := (htail7_fac (p3, e3) (by simp [tail7, e3])).1
    have he3_pos : 1 ≤ e3 := (htail7_fac (p3, e3) (by simp [tail7, e3])).2.2
    obtain ⟨lo, hlo1, hlo80, hcovA⟩ := coversAll_3_13_five_p_pow hp3_pr hp3_ge11 hp3_le53 he3_pos
    set A := 3 ^ 13 * 5 * p3 ^ e3
    set Bfs := [(p4, n.factorization p4), (p5, n.factorization p5), (p6, n.factorization p6),
      (p7, n.factorization p7), (p8, n.factorization p8), (p9, n.factorization p9)]
    have hBfs_sub : ∀ x ∈ Bfs, x ∈ tail7 := fun x hx => List.mem_cons_of_mem (p3, e3) hx
    have hcop_35_p3 : Nat.Coprime (3 ^ 13 * 5) (p3 ^ e3) :=
      (Nat.Coprime.mul_left (((Nat.coprime_primes hp3 hp3_pr).mpr (by omega)).pow_left 13)
        ((Nat.coprime_primes hp5 hp3_pr).mpr (by omega))).pow_right e3
    have hsigA : sigma 1 A = powSum 3 13 * powSum 5 1 * powSum p3 e3 := by
      change sigma 1 (3 ^ 13 * 5 * p3 ^ e3) = _
      rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_35_p3,
        show 3 ^ 13 * 5 = 3 ^ 13 * 5 ^ 1 by ring, sigma_three_pow_five_pow,
        sigma_one_apply_prime_pow hp3_pr]
      rfl
    have h135A : 135 ∣ A := by
      dsimp [A]; exact (show 135 ∣ 7971615 by decide).trans (dvd_mul_right _ _)
    have hA_ge : 7971615 ≤ A := by
      have hpe : 1 ≤ p3 ^ e3 := pow_pos hp3_pr.pos e3
      dsimp [A]; nlinarith only [hpe]
    have h16A : 16 * A ≤ 9 * sigma 1 A := by
      rw [hsigA]; dsimp [A]
      have h1 := sixteen_le_nine_sigma_three_five 13 1 (by decide) le_rfl
      have h2 : p3 ^ e3 ≤ powSum p3 e3 := by
        obtain ⟨k, hk⟩ : ∃ k, e3 = k + 1 := ⟨e3 - 1, by omega⟩
        rw [hk, powSum_succ]; omega
      calc 16 * (3 ^ 13 * 5 * p3 ^ e3) = 16 * (3 ^ 13 * 5 ^ 1) * p3 ^ e3 := by ring
        _ ≤ 9 * (powSum 3 13 * powSum 5 1) * powSum p3 e3 := Nat.mul_le_mul h1 h2
        _ = 9 * (powSum 3 13 * powSum 5 1 * powSum p3 e3) := by ring
    have hcop_AB : Nat.Coprime A (prodVal Bfs) := by
      apply coprime_of_lt_primes
      intro x hx
      have hxf := htail7_fac x (hBfs_sub x hx)
      have hx_gt3 : p3 < x.1 := by
        have h := htail7_pw
        have : tail7 = (p3, e3) :: Bfs := rfl
        rw [this] at h
        exact (List.pairwise_cons.mp h).1 x hx
      dsimp [A]
      refine Nat.Coprime.mul_left ?_ ?_
      · exact Nat.Coprime.mul_left (((Nat.coprime_primes hp3 hxf.1).mpr (by omega)).pow_left 13)
          ((Nat.coprime_primes hp5 hxf.1).mpr (by omega))
      · exact ((Nat.coprime_primes hp3_pr hxf.1).mpr (by omega)).pow_left e3
    have h8B_sub : 8 * sigVal Bfs < 9 * prodVal Bfs := by
      have hsplit_t : tail7 = (p3, e3) :: Bfs := rfl
      rw [hsplit_t, sigVal_cons, prodVal_cons] at h8B_full
      have hpe_le : p3 ^ e3 ≤ powSum p3 e3 := by
        obtain ⟨k, hk⟩ : ∃ k, e3 = k + 1 := ⟨e3 - 1, by omega⟩
        rw [hk, powSum_succ]; omega
      have h1 : p3 ^ e3 * (8 * sigVal Bfs) ≤ powSum p3 e3 * (8 * sigVal Bfs) :=
        Nat.mul_le_mul_right _ hpe_le
      have h2 : powSum p3 e3 * (8 * sigVal Bfs) < p3 ^ e3 * (9 * prodVal Bfs) := by
        calc powSum p3 e3 * (8 * sigVal Bfs) = 8 * (powSum p3 e3 * sigVal Bfs) := by ring
          _ < 9 * (p3 ^ e3 * prodVal Bfs) := h8B_full
          _ = p3 ^ e3 * (9 * prodVal Bfs) := by ring
      exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
    exact close_with_base_allInt (A := A) (lo := lo) (Bfs := Bfs)
      hbound ha hb hlo1 hlo80 h135A h3_D hA_ge h16A hcovA
      ⟨[(p3, e3)],
        by
          rw [hb1]; dsimp [A]
          simp only [prodVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one],
        by
          rw [hb1, hsigA]
          simp only [sigVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one],
        by simp [Bfs],
        by exact htail7_pw,
        fun x hx => htail7_fac x hx⟩
      hcop_AB
      (by
        rw [hn_eq]; dsimp [m, A, tail7, Bfs, prodVal, e3]
        rw [hb1, pow_one]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        ring)
      h8B_sub
      (fun _ _ _ ⟨Afs, hAeq, hA0⟩ => by
        subst hA0
        simp only [prodVal, List.map_nil, List.prod_nil, mul_one, hb1, pow_one] at hAeq
        dsimp [A] at hAeq
        have h11 : 11 ≤ p3 ^ e3 := hp3_ge11.trans (Nat.le_self_pow (by omega) p3)
        have h35 : 0 < 3 ^ 13 * 5 := Nat.mul_pos (pow_pos (by decide : 0 < 3) 13) (by decide)
        nlinarith only [hAeq, h11, h35])

end Erdos470Card9V3Eq13

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro n hbound ho ha hprim h3 hcard h5 hnot7 he3
  exact Erdos470Card9V3Eq13.main_solution n hbound ho ha hprim h3 hcard h5 hnot7 he3
