import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1

/-!
# Odd primitive abundant numbers below 10^21 with 8 prime factors, 5 | n, and v_3(n) in {15, 19}

Every odd primitive abundant number n < 10^21 with 8 distinct prime factors, 5 | n,
and n.factorization 3 in {15, 19} is pseudoperfect. Since 5 | sigma(3^a) for a in {15, 19}
and 5 | n, the excess sigma(n) - 2 * n is a multiple of 5 (in fact 10). We establish
CoversAll on base divisors A = 3^a * 5^b (for b >= 2, lifted from 675 = 3^3 * 5^2) and
A = 3^a * 5 * p3^e3 (for b = 1 and p3 <= 43, lifted from 405 * p3), convert to Covers5 via
divisibility by 135, lift across remaining prime powers (where premature jumps for j in {4..7}
are ruled out directly by 3^a >= 2187 without any tree search), and close p8 analytically.
-/

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H3
-- Credit: @para1lel

namespace Erdos470Card8V3Eq15Or19

open Finset ArithmeticFunction

/- Part 1: Subset-sum coverage primitives -/

private def CoversAll (S : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi → ∃ s ⊆ S, ∑ d ∈ s, d = x

private def Covers5 (S : Finset ℕ) (hi : ℕ) : Prop :=
  ∀ x, x ≤ hi → 5 ∣ x → ∃ s ⊆ S, ∑ d ∈ s, d = x

private lemma coversAll_mono {S T : Finset ℕ} {lo hi : ℕ}
    (h : CoversAll S lo hi) (hsub : S ⊆ T) : CoversAll T lo hi := by
  intro x hlo hhi
  obtain ⟨s, hs, hsum⟩ := h x hlo hhi
  exact ⟨s, hs.trans hsub, hsum⟩

private lemma covers5_mono {S T : Finset ℕ} {hi : ℕ}
    (h : Covers5 S hi) (hsub : S ⊆ T) : Covers5 T hi := by
  intro x hhi h5
  obtain ⟨s, hs, hsum⟩ := h x hhi h5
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

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow hp (i := 1)
  simpa [Finset.sum_range_succ, add_comm] using h

private lemma sigma_135 : sigma 1 135 = 240 := by decide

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
    have h1 : 3 ^ (j + 1 + 3) = 3 * 3 ^ (j + 3) := by rw [show j + 1 + 3 = (j + 3) + 1 by omega, pow_succ']
    have h2 : powSum 3 (j + 1 + 3) = 1 + 3 * powSum 3 (j + 3) := by
      have hrec : ∀ m, powSum 3 (m + 1) = 1 + 3 * powSum 3 m := by
        intro m
        induction m with
        | zero => simp [powSum_zero, powSum_one]
        | succ t iht =>
          calc powSum 3 (t + 2)
              = powSum 3 (t + 1) + 3 ^ (t + 2) := powSum_succ 3 (t + 1)
            _ = (1 + 3 * powSum 3 t) + 3 * 3 ^ (t + 1) := by rw [iht, pow_succ']
            _ = 1 + 3 * (powSum 3 t + 3 ^ (t + 1)) := by ring
            _ = 1 + 3 * powSum 3 (t + 1) := by rw [powSum_succ 3 t]
      simpa only [show j + 1 + 3 = (j + 3) + 1 by omega] using hrec (j + 3)
    rw [h1, h2]
    omega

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

/- Part 3: Covers5 for 135, CoversAll-to-Covers5 conversion, and CoversAll lifting -/

private def check135Mult5 : Bool :=
  let mask := subsetMask [1, 3, 5, 9, 15, 27, 45]
  (List.range 22).all fun k => mask.testBit (5 * k)

private lemma check135Mult5_true : check135Mult5 = true := by decide +kernel

private lemma covers5_135 : Covers5 (135 : ℕ).properDivisors 105 := by
  intro x hx h5
  obtain ⟨k, rfl⟩ := h5
  have hk : k < 22 := by omega
  have hbit : (subsetMask [1, 3, 5, 9, 15, 27, 45]).testBit (5 * k) = true := by
    have hall := List.all_eq_true.mp check135Mult5_true
    exact hall k (List.mem_range.mpr hk)
  obtain ⟨s, hs, hsum⟩ := testBit_subsetMask_spec (by decide) hbit
  refine ⟨s, hs.trans ?_, hsum⟩
  intro d hd
  rw [List.mem_toFinset] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma covers5_of_coversAll_and_135 {m lo : ℕ} (hm : 0 < m)
    (h135 : 135 ∣ m) (h5sig : 5 ∣ sigma 1 m) (hlo : lo ≤ 109)
    (hcov : CoversAll m.properDivisors lo (sigma 1 m - m - lo)) :
    Covers5 m.properDivisors (sigma 1 m - m) := by
  have h135_sub : (135 : ℕ).properDivisors ⊆ m.properDivisors := by
    intro d hd
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h135, lt_of_lt_of_le hlt (Nat.le_of_dvd hm h135)⟩
  have hcov_low : Covers5 m.properDivisors 105 := covers5_mono covers5_135 h135_sub
  intro x hx h5x
  by_cases h1 : x ≤ 105
  · exact hcov_low x h1 h5x
  · by_cases h2 : x ≤ sigma 1 m - m - lo
    · exact hcov x (by omega) h2
    · have h5L : 5 ∣ sigma 1 m - m := by
        have h5m : 5 ∣ m := (by decide : 5 ∣ 135).trans h135
        obtain ⟨u, hu⟩ := h5sig
        obtain ⟨v, hv⟩ := h5m
        exact ⟨u - v, by omega⟩
      have h5comp : 5 ∣ (sigma 1 m - m) - x := by
        obtain ⟨a, ha⟩ := h5L
        obtain ⟨b, hb⟩ := h5x
        exact ⟨a - b, by omega⟩
      have hcomp_le : (sigma 1 m - m) - x ≤ 105 := by
        obtain ⟨c, hc⟩ := h5comp
        omega
      obtain ⟨s, hs, hsum⟩ := hcov_low ((sigma 1 m - m) - x) hcomp_le h5comp
      refine ⟨m.properDivisors \ s, Finset.sdiff_subset, ?_⟩
      have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hs
      have htot : ∑ d ∈ m.properDivisors, d = sigma 1 m - m := by
        rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
        omega
      omega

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

/- Unified CoversAll lifting by a factor of 3: 3^j * C -> 3^(j+1) * C -/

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
    have hdvd : d ∣ m := (Nat.mem_properDivisors.mp hd).1
    have h3m : 3 ^ (j + 1) ∣ 3 ^ j * C := h3d.trans hdvd
    rw [pow_succ'] at h3m
    have h3C : 3 ∣ C := by
      rw [mul_comm 3] at h3m
      exact (Nat.mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 3) j)).mp h3m
    have := Nat.dvd_one.mp (hcop3.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h3C)
    omega
  -- Step 1: add 3^(j+1) * v for all v in C.properDivisors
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
  -- Step 2: add m = 3^j * C itself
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
      rw [Nat.mem_properDivisors]
      exact ⟨⟨5, by omega⟩, by omega⟩
    have hq_le : q ≤ ∑ v ∈ C.properDivisors, v :=
      Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hq_mem
    have h3m_le : 3 * m ≤ 5 * (3 ^ (j + 1) * ∑ v ∈ C.properDivisors, v) := by
      have h1 : 3 * m = 5 * (3 ^ (j + 1) * q) := by dsimp [m]; rw [hq, pow_succ']; ring
      rw [h1]
      exact Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left _ hq_le)
    dsimp [hi1]
    omega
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
    dsimp [hi1, H]
    omega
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

/- Base Case 1: CoversAll on 27 * 5^b (b >= 2), then lifted to 3^a * 5^b -/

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
    dsimp [H]
    omega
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

private lemma covers5_three_pow_five_pow {a b : ℕ} (ha : a = 15 ∨ a = 19) (hb : 2 ≤ b) :
    Covers5 (3 ^ a * 5 ^ b).properDivisors (sigma 1 (3 ^ a * 5 ^ b) - 3 ^ a * 5 ^ b) := by
  have hcov_27 : CoversAll (3 ^ 3 * 5 ^ b).properDivisors 23
      (sigma 1 (3 ^ 3 * 5 ^ b) - 3 ^ 3 * 5 ^ b - 23) := by
    obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
    have h3 : (3 ^ 3 : ℕ) = 27 := by norm_num
    rw [h3]
    clear hb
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
  have ha3 : 3 ≤ a := by rcases ha with rfl | rfl <;> omega
  have h135 : 135 ∣ 3 ^ a * 5 ^ b := by
    have h1 : 27 ∣ 3 ^ a := by
      have : 27 = 3 ^ 3 := by norm_num
      rw [this]; exact pow_dvd_pow 3 ha3
    have h2 : 5 ∣ 5 ^ b := dvd_pow_self 5 (by omega)
    exact mul_dvd_mul h1 h2
  have h5sig : 5 ∣ sigma 1 (3 ^ a * 5 ^ b) := by
    rw [sigma_three_pow_five_pow]
    have h5p : 5 ∣ powSum 3 a := by rcases ha with rfl | rfl <;> decide +kernel
    exact dvd_mul_of_dvd_left h5p _
  exact covers5_of_coversAll_and_135
    (Nat.mul_pos (pow_pos (by decide : 0 < 3) a) (pow_pos (by decide : 0 < 5) b))
    h135 h5sig (by omega) (hcov_a a ha3)

/- Base Case 2: CoversAll on 405 * p3 (10 primes p3 in {11..43}), lifted to 3^a * 5 * p3^e3 -/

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

private lemma allInt_lift_p3_405 {p lo : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hp43 : p ≤ 43)
    (hcop : Nat.Coprime 405 p) (hlo : lo ≤ 109) :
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
  have hc_le : c ≤ 43 * pf := by rw [hc_eq]; exact Nat.mul_le_mul_right pf hp43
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
  have hH_ge : 321 * pf ≤ H := by
    dsimp [H, m]; rw [hsig_m]; omega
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
    dsimp [H] at hlo_le ⊢
    omega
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

private lemma prime_in_11_43 {p : ℕ} (hp : p.Prime) (h1 : 11 ≤ p) (h2 : p ≤ 43) :
    p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 := by
  interval_cases p <;> first | decide | (norm_num at hp)

private lemma covers5_three_pow_five_p_pow {a p e : ℕ}
    (ha : a = 15 ∨ a = 19) (hp : p.Prime) (hp11 : 11 ≤ p) (hp43 : p ≤ 43) (he : 1 ≤ e) :
    Covers5 (3 ^ a * 5 * p ^ e).properDivisors
      (sigma 1 (3 ^ a * 5 * p ^ e) - 3 ^ a * 5 * p ^ e) := by
  have hpc := prime_in_11_43 hp hp11 hp43
  have hcop405 : Nat.Coprime 405 p := by
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hbase : ∃ lo ≤ 109, CoversAll (405 * p ^ 1).properDivisors lo
      (sigma 1 (405 * p ^ 1) - 405 * p ^ 1 - lo) := by
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨23, by omega, coversAll_405_11⟩
    · exact ⟨12, by omega, coversAll_405_13⟩
    · exact ⟨12, by omega, coversAll_405_17⟩
    · exact ⟨27, by omega, coversAll_405_19⟩
    · exact ⟨35, by omega, coversAll_405_23⟩
    · exact ⟨68, by omega, coversAll_405_29⟩
    · exact ⟨39, by omega, coversAll_405_31⟩
    · exact ⟨72, by omega, coversAll_405_37⟩
    · exact ⟨80, by omega, coversAll_405_41⟩
    · exact ⟨39, by omega, coversAll_405_43⟩
  obtain ⟨lo, hlo, hcov1⟩ := hbase
  have hcov_405_pe : CoversAll (3 ^ 4 * (5 * p ^ e)).properDivisors lo
      (sigma 1 (3 ^ 4 * (5 * p ^ e)) - 3 ^ 4 * (5 * p ^ e) - lo) := by
    have heq : 3 ^ 4 * (5 * p ^ e) = 405 * p ^ e := by ring
    rw [heq]
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    clear he heq
    induction k with
    | zero => simpa only [Nat.zero_add] using hcov1
    | succ j ih => exact allInt_lift_p3_405 hp hp11 hp43 hcop405 hlo (j + 1) (by omega) ih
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
            have := Nat.le_of_dvd (by omega) hr_dvd
            omega
          · have : r = p := (hp.eq_one_or_self_of_dvd r (hr_pr.dvd_of_dvd_pow hpr)).resolve_left hr_pr.ne_one
            have := Nat.le_of_dvd (by omega) hr_dvd
            omega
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
        allInt_lift_three (Nat.mul_pos (by decide) (pow_pos hp.pos e)) hcop3 h5C hC_prop hlo
          (s + 4) (by omega) ((by omega : 675 ≤ 1225).trans h1225) (Or.inr h1225) h16 ih
  have ha4 : 4 ≤ a := by rcases ha with rfl | rfl <;> omega
  have hcov_final := hcov_a a ha4
  rw [← mul_assoc] at hcov_final
  have h135 : 135 ∣ 3 ^ a * 5 * p ^ e := by
    have h1 : 27 ∣ 3 ^ a := by
      have : 27 = 3 ^ 3 := by norm_num
      rw [this]; exact pow_dvd_pow 3 (by omega)
    exact (mul_dvd_mul h1 dvd_rfl).trans (dvd_mul_right _ _)
  have h5sig : 5 ∣ sigma 1 (3 ^ a * 5 * p ^ e) := by
    have hcop_p : Nat.Coprime (3 ^ a * 5) (p ^ e) :=
      (Nat.Coprime.mul_left (((Nat.coprime_primes (by decide : Nat.Prime 3) hp).mpr (by omega)).pow_left _)
        ((Nat.coprime_primes (by decide : Nat.Prime 5) hp).mpr (by omega))).pow_right e
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_p,
      show 3 ^ a * 5 = 3 ^ a * 5 ^ 1 by ring, sigma_three_pow_five_pow]
    have h5p : 5 ∣ powSum 3 a := by rcases ha with rfl | rfl <;> decide +kernel
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5p _) _
  exact covers5_of_coversAll_and_135
    (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide : 0 < 3) a) (by decide)) (pow_pos hp.pos e))
    h135 h5sig hlo hcov_final

/- Part 4: Prime-power multiple-of-5 lifting -/

private lemma covers5_mul_add {S T : Finset ℕ} {M1 M2 q : ℕ}
    (h5M2 : 5 ∣ M2) (hq : 1 ≤ q)
    (hS : Covers5 S M1) (hT : Covers5 T M2)
    (hstep : 5 * q ≤ M1 + 5)
    (hdisj : Disjoint S (T.image (· * q))) :
    Covers5 (S ∪ T.image (· * q)) (M1 + M2 * q) := by
  intro x hhi h5x
  obtain ⟨m, rfl⟩ := h5x
  obtain ⟨K, rfl⟩ := h5M2
  set t := min (m / q) K
  have ht_le_K : t ≤ K := min_le_right _ _
  have ht_le_div : t ≤ m / q := min_le_left _ _
  have h5t_le : 5 * t ≤ 5 * K := by omega
  have h5tq_le : 5 * t * q ≤ 5 * m := by
    have h1 : t * q ≤ m := (Nat.mul_le_mul_right q ht_le_div).trans (Nat.div_mul_le_self m q)
    have h2 : 5 * t * q = 5 * (t * q) := by ring
    omega
  have hr_le : 5 * m - 5 * t * q ≤ M1 := by
    by_cases hcmp : m / q ≤ K
    · have ht_eq : t = m / q := min_eq_left hcmp
      rw [ht_eq]
      have hrem : m - m / q * q < q := by
        have h1 := Nat.div_add_mod m q
        have h2 := Nat.mod_lt m (by omega : 0 < q)
        have h3 : m / q * q = q * (m / q) := mul_comm _ _
        omega
      have hmul : 5 * (m / q) * q = 5 * (m / q * q) := by ring
      have hle : m / q * q ≤ m := Nat.div_mul_le_self m q
      omega
    · have ht_eq : t = K := min_eq_right (by omega)
      rw [ht_eq]
      omega
  have hr5 : 5 ∣ 5 * m - 5 * t * q := ⟨m - t * q, by
    have h1 : t * q ≤ m := (Nat.mul_le_mul_right q ht_le_div).trans (Nat.div_mul_le_self m q)
    have h2 : 5 * t * q = 5 * (t * q) := by ring
    omega⟩
  obtain ⟨s1, hs1, hsum1⟩ := hS (5 * m - 5 * t * q) hr_le hr5
  obtain ⟨s2, hs2, hsum2⟩ := hT (5 * t) h5t_le ⟨t, rfl⟩
  have hdisj12 : Disjoint s1 (s2.image (· * q)) :=
    Disjoint.mono hs1 (Finset.image_subset_image hs2) hdisj
  refine ⟨s1 ∪ s2.image (· * q), Finset.union_subset_union hs1 (Finset.image_subset_image hs2), ?_⟩
  rw [Finset.sum_union hdisj12, hsum1,
    Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right (by omega) h),
    ← Finset.sum_mul, hsum2]
  omega

private lemma covers5_mul_prime_pow {A q M e : ℕ} {S : Finset ℕ}
    (_hA : 0 < A) (hq : q.Prime) (hcop : Nat.Coprime A q) (h5M : 5 ∣ M)
    (hsub : S ⊆ A.properDivisors) (hcov : Covers5 S M) (hstep : 5 * q ≤ M + 5) :
    ∃ S' ⊆ (A * q ^ e).properDivisors, Covers5 S' (M * powSum q e) := by
  have hstep_pow : ∀ k : ℕ, 5 * q ^ (k + 1) ≤ M * powSum q k + 5 := by
    intro k
    induction k with
    | zero => simpa [powSum_zero] using hstep
    | succ k ih =>
      have h1 : 5 * q ^ (k + 1 + 1) = (5 * q ^ (k + 1)) * q := by rw [pow_succ]; ring
      have h2 : powSum q (k + 1) = 1 + q * powSum q k := by
        clear ih h1
        induction k with
        | zero => simp [powSum_zero, powSum_one]
        | succ j ihj =>
          calc powSum q (j + 2)
              = powSum q (j + 1) + q ^ (j + 2) := powSum_succ q (j + 1)
            _ = (1 + q * powSum q j) + q * q ^ (j + 1) := by rw [ihj, pow_succ']
            _ = 1 + q * (powSum q j + q ^ (j + 1)) := by ring
            _ = 1 + q * powSum q (j + 1) := by rw [powSum_succ q j]
      rw [h1, h2]
      have hmul : (5 * q ^ (k + 1)) * q ≤ (M * powSum q k + 5) * q :=
        Nat.mul_le_mul_right q ih
      nlinarith only [hmul, hstep]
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
    have hcov' := covers5_mul_add h5M (pow_pos hq.pos (k + 1)) hSk_cov hcov (hstep_pow k) hdisj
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

/- Part 5: List products, prime-tail ceilings, and direct premature-jump elimination -/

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

private lemma dvd_prodVal_of_mem {y : ℕ × ℕ} : ∀ {l : List (ℕ × ℕ)}, y ∈ l → y.1 ^ y.2 ∣ prodVal l
  | [], hy => by simp at hy
  | z :: tl, hy => by
    rw [prodVal_cons]
    rcases List.mem_cons.mp hy with rfl | ht
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (dvd_prodVal_of_mem ht) _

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

/- Direct premature-jump elimination: 3^a >= 2187 kills all j in {4..7} without any search! -/

private lemma no_bad_prefix_step {n a b P sigP pj : ℕ} {fs rem : List (ℕ × ℕ)}
    (hbound : n < 10 ^ 21) (ha7 : 7 ≤ a) (hb : 1 ≤ b)
    (hP_eq : P = 3 ^ a * 5 ^ b * prodVal fs)
    (hsigP_eq : sigP = powSum 3 a * powSum 5 b * sigVal fs)
    (hn_eq : n = P * prodVal rem)
    (hrem_fac : ∀ x ∈ rem, x.1.Prime ∧ 1 ≤ x.2)
    (hpj_le : ∀ x ∈ rem, pj ≤ x.1)
    (hpj_gt : 7 * sigP < 80 * pj)
    (hfs_fac : ∀ x ∈ fs, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2)
    (hkr : (fs.length = 1 ∧ rem.length = 5) ∨
           (fs.length = 2 ∧ rem.length = 4) ∨
           (fs.length = 3 ∧ rem.length = 3) ∨
           (fs.length = 4 ∧ rem.length = 2)) : False := by
  set r := rem.length
  have h16P : 16 * P ≤ 9 * sigP := by
    rw [hP_eq, hsigP_eq]
    have h1 := sixteen_le_nine_sigma_three_five a b (by omega) hb
    have h2 := prodVal_le_sigVal fs
    calc 16 * (3 ^ a * 5 ^ b * prodVal fs) = 16 * (3 ^ a * 5 ^ b) * prodVal fs := by ring
      _ ≤ 9 * (powSum 3 a * powSum 5 b) * sigVal fs := Nat.mul_le_mul h1 h2
      _ = 9 * (powSum 3 a * powSum 5 b * sigVal fs) := by ring
  have h7P : 7 * P < 45 * pj := by omega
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
  have hpow_P : 7 ^ r * P ^ (r + 1) < 45 ^ r * 10 ^ 21 := by
    have h1 : (7 * P) ^ r ≤ (45 * pj) ^ r := Nat.pow_le_pow_left h7P.le r
    rw [mul_pow, mul_pow] at h1
    have h2 : P * (7 ^ r * P ^ r) ≤ P * (45 ^ r * pj ^ r) := Nat.mul_le_mul_left P h1
    have h3 : 45 ^ r * (P * pj ^ r) < 45 ^ r * 10 ^ 21 :=
      Nat.mul_lt_mul_of_pos_left hP_pj_lt (by positivity)
    calc 7 ^ r * P ^ (r + 1) = P * (7 ^ r * P ^ r) := by rw [pow_succ']; ring
      _ ≤ P * (45 ^ r * pj ^ r) := h2
      _ = 45 ^ r * (P * pj ^ r) := by ring
      _ < 45 ^ r * 10 ^ 21 := h3
  have h3a : 2187 ≤ 3 ^ a := (by norm_num : 2187 ≤ 3 ^ 7).trans (Nat.pow_le_pow_right (by decide) ha7)
  have h5b : 5 ≤ 5 ^ b := Nat.le_self_pow (by omega) 5
  have hfs11 : 11 ^ fs.length ≤ prodVal fs :=
    eleven_pow_le_prodVal (fun x hx => ⟨(hfs_fac x hx).2.1, (hfs_fac x hx).2.2⟩)
  have hP_lo : 10935 * 11 ^ fs.length ≤ P := by
    rw [hP_eq]
    have h35 : 10935 ≤ 3 ^ a * 5 ^ b := by nlinarith only [h3a, h5b]
    exact Nat.mul_le_mul h35 hfs11
  rcases hkr with ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩ | ⟨hk, hr⟩
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 120285 ^ 6 ≤ P ^ 6 := Nat.pow_le_pow_left (by omega) 6
    norm_num at h1 hpow_P; omega
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 1323135 ^ 5 ≤ P ^ 5 := Nat.pow_le_pow_left (by omega) 5
    norm_num at h1 hpow_P; omega
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 14554485 ^ 4 ≤ P ^ 4 := Nat.pow_le_pow_left (by omega) 4
    norm_num at h1 hpow_P; omega
  · rw [hk] at hP_lo; rw [hr] at hpow_P
    have h1 : 160099335 ^ 3 ≤ P ^ 3 := Nat.pow_le_pow_left (by omega) 3
    norm_num at h1 hpow_P; omega

/- Part 6: Final assembly -/

private lemma close_with_base {n a b A : ℕ} {Bfs : List (ℕ × ℕ)} {p8 e8 : ℕ}
    (hbound : n < 10 ^ 21) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (ha1519 : a = 15 ∨ a = 19) (hb : 1 ≤ b)
    (h135A : 135 ∣ A) (h5sigA : 5 ∣ sigma 1 A) (h16A : 16 * A ≤ 9 * sigma 1 A)
    (hcovA : Covers5 A.properDivisors (sigma 1 A - A))
    (hA_form : ∃ Afs : List (ℕ × ℕ),
      A = 3 ^ a * 5 ^ b * prodVal Afs ∧
      sigma 1 A = powSum 3 a * powSum 5 b * sigVal Afs ∧
      (Afs ++ Bfs).length = 5 ∧
      (Afs ++ Bfs).Pairwise (fun x y => x.1 < y.1) ∧
      (∀ x ∈ Afs ++ Bfs, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2))
    (hp8 : p8.Prime) (he8 : 1 ≤ e8)
    (hp8_gt : ∀ x ∈ Bfs, x.1 < p8)
    (hcop_Ap8 : Nat.Coprime A p8)
    (hcop_AB : Nat.Coprime A (prodVal Bfs))
    (hn_eq : n = A * prodVal Bfs * p8 ^ e8)
    (hfirst : ∀ x tl, Bfs = x :: tl →
      (∃ Afs : List (ℕ × ℕ), A = 3 ^ a * 5 ^ b * prodVal Afs ∧ Afs = []) →
      5 * x.1 ≤ (sigma 1 A - A) + 5) :
    n.Pseudoperfect := by
  obtain ⟨Afs, hA_prod, hA_sig, hAB_len, hAB_pw, hAB_fac⟩ := hA_form
  have ha7 : 7 ≤ a := by rcases ha1519 with rfl | rfl <;> omega
  have hA_pos : 0 < A := by
    rw [hA_prod]
    have hAp := prodVal_pos (fs := Afs) (fun x hx => (hAB_fac x (List.mem_append_left _ hx)).1.pos)
    exact Nat.mul_pos (Nat.mul_pos (pow_pos (by decide : 0 < 3) a) (pow_pos (by decide : 0 < 5) b)) hAp
  have h5L : 5 ∣ sigma 1 A - A := by
    obtain ⟨u, hu⟩ := h5sigA
    obtain ⟨v, hv⟩ : 5 ∣ A := (by decide : 5 ∣ 135).trans h135A
    exact ⟨u - v, by omega⟩
  set L := sigma 1 A - A
  have h7sigA : 7 * sigma 1 A ≤ 16 * L := by
    have : A ≤ sigma 1 A := by
      rw [sigma_one_apply]
      exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
        (Nat.mem_divisors.mpr ⟨dvd_rfl, hA_pos.ne'⟩)
    dsimp [L]; omega
  have hB_pw : Bfs.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hAB_pw).2.1
  have hB_fac : ∀ x ∈ Bfs, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2 :=
    fun x hx => hAB_fac x (List.mem_append_right _ hx)
  have hlift_B : ∀ (pre suf : List (ℕ × ℕ)), Bfs = pre ++ suf →
      ∃ S ⊆ (A * prodVal pre).properDivisors, Covers5 S (L * sigVal pre) := by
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
      have hstep_x : 5 * x.1 ≤ L * sigVal pre + 5 := by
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
          have hP_eq : P = 3 ^ a * 5 ^ b * prodVal (Afs ++ pre) := by
            dsimp [P]; rw [hA_prod]; simp [prodVal, List.map_append, List.prod_append, mul_assoc]
          have hsigP_eq : sigP = powSum 3 a * powSum 5 b * sigVal (Afs ++ pre) := by
            dsimp [sigP]; rw [hA_sig]; simp [sigVal, List.map_append, List.prod_append, mul_assoc]
          have h7sigP : 7 * sigP < 80 * x.1 := by
            have : 7 * sigP ≤ 16 * (L * sigVal pre) := by
              dsimp [sigP]
              calc 7 * (sigma 1 A * sigVal pre) = (7 * sigma 1 A) * sigVal pre := by ring
                _ ≤ (16 * L) * sigVal pre := Nat.mul_le_mul_right _ h7sigA
                _ = 16 * (L * sigVal pre) := by ring
            omega
          set rem := (x :: suf) ++ [(p8, e8)]
          have hrem_def : rem = (x :: suf) ++ [(p8, e8)] := rfl
          have hn_rem : n = P * prodVal rem := by
            rw [hn_eq, hsplit', hrem_def]
            dsimp [P]
            simp [prodVal, List.map_append, List.prod_append, mul_assoc]
          have hrem_fac : ∀ y ∈ rem, y.1.Prime ∧ 1 ≤ y.2 := by
            intro y hy
            rw [hrem_def, List.mem_append, List.mem_singleton] at hy
            rcases hy with h1 | rfl
            · have hf := hB_fac y (by rw [hsplit']; exact List.mem_append_right _ h1); exact ⟨hf.1, hf.2.2⟩
            · exact ⟨hp8, he8⟩
          have hx_le : ∀ y ∈ rem, x.1 ≤ y.1 := by
            intro y hy
            rw [hrem_def, List.mem_append, List.mem_cons, List.mem_singleton] at hy
            rcases hy with (rfl | h1) | rfl
            · exact le_rfl
            · rw [hsplit', List.pairwise_append] at hB_pw
              exact le_of_lt ((List.pairwise_cons.mp hB_pw.2.1).1 y h1)
            · exact le_of_lt (hp8_gt x hx_mem)
          have hlen_sum : (Afs ++ pre).length + rem.length = 6 := by
            have h1 : (Afs ++ Bfs).length = (Afs ++ pre).length + (x :: suf).length := by
              rw [hsplit', ← List.append_assoc, List.length_append]
            rw [hrem_def]
            simp only [List.length_append, List.length_cons, List.length_nil] at h1 hAB_len ⊢
            omega
          have hrem_len : 2 ≤ rem.length := by
            rw [hrem_def, List.length_append, List.length_cons, List.length_singleton]
            omega
          have hkr : ((Afs ++ pre).length = 1 ∧ rem.length = 5) ∨
              ((Afs ++ pre).length = 2 ∧ rem.length = 4) ∨
              ((Afs ++ pre).length = 3 ∧ rem.length = 3) ∨
              ((Afs ++ pre).length = 4 ∧ rem.length = 2) := by omega
          exact no_bad_prefix_step hbound ha7 hb hP_eq hsigP_eq hn_rem
            hrem_fac hx_le h7sigP
            (fun y hy => hAB_fac y (by rw [hsplit', ← List.append_assoc]; exact List.mem_append_left _ hy)) hkr
      have hApre_pos : 0 < A * prodVal pre :=
        Nat.mul_pos hA_pos (prodVal_pos fun y hy => (hB_fac y (by rw [hsplit']; exact List.mem_append_left _ hy)).1.pos)
      obtain ⟨S', hS'_sub, hS'_cov⟩ := covers5_mul_prime_pow hApre_pos hxf.1 hcop_pre_x
        (dvd_mul_of_dvd_left h5L _) hS_sub hS_cov hstep_x
      refine ⟨S', ?_, ?_⟩
      · simpa [prodVal, List.map_append, List.prod_append, mul_assoc] using hS'_sub
      · simpa [sigVal, List.map_append, List.prod_append, mul_assoc] using hS'_cov
  obtain ⟨SP, hSP_sub, hSP_cov⟩ := hlift_B Bfs [] (by simp)
  set P := A * prodVal Bfs
  have hP_pos : 0 < P :=
    Nat.mul_pos hA_pos (prodVal_pos fun x hx => (hB_fac x hx).1.pos)
  have hcop_Pp8 : Nat.Coprime P p8 := by
    apply Nat.Coprime.mul_left hcop_Ap8
    apply Nat.Coprime.symm
    apply coprime_of_lt_primes
    intro y hy
    exact (Nat.coprime_primes hp8 (hB_fac y hy).1).mpr (ne_of_gt (hp8_gt y hy))
  have hsig_P : sigma 1 P = sigma 1 A * sigVal Bfs := by
    rw [show P = A * prodVal Bfs from rfl,
      (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_AB,
      sigVal_eq_sigma_prodVal hB_pw (fun x hx => (hB_fac x hx).1)]
  have hsig_n : sigma 1 n = sigma 1 P * powSum p8 e8 := by
    rw [hn_eq, (isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hcop_Pp8.pow_right e8),
      sigma_one_apply_prime_pow hp8]
    rfl
  have h5_D : 5 ∣ sigma 1 n - 2 * n := by
    have h5n : 5 ∣ n := ((by decide : 5 ∣ 135).trans h135A).trans
      ⟨prodVal Bfs * p8 ^ e8, by rw [hn_eq]; ring⟩
    have h5sig : 5 ∣ sigma 1 n := by
      rw [hsig_n, hsig_P]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5sigA _) _
    obtain ⟨u, hu⟩ := h5sig
    obtain ⟨v, hv⟩ := h5n
    exact ⟨u - 2 * v, by omega⟩
  have hAb_n : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
  by_cases hstep8 : 5 * p8 ≤ L * sigVal Bfs + 5
  · obtain ⟨Sn, hSn_sub, hSn_cov⟩ := covers5_mul_prime_pow hP_pos hp8 hcop_Pp8
      (dvd_mul_of_dvd_left h5L _) hSP_sub hSP_cov hstep8
    rw [← hn_eq] at hSn_sub
    set Bfull := prodVal Bfs * p8 ^ e8
    have hBfull_pos : 0 < Bfull :=
      Nat.mul_pos (prodVal_pos fun x hx => (hB_fac x hx).1.pos) (pow_pos hp8.pos _)
    have hBfull_mem : Bfull ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨A, by rw [hn_eq]; dsimp [Bfull]; ring⟩, ?_⟩
      have hA_gt1 : 1 < A := by
        have := Nat.le_of_dvd hA_pos h135A; omega
      have hnAB : n = A * Bfull := by rw [hn_eq]; dsimp [Bfull]; ring
      rw [hnAB]; nlinarith only [hA_gt1, hBfull_pos]
    have hBfull_def : sigma 1 Bfull < 2 * Bfull :=
      deficient_sigma hBfull_pos.ne' (hprim Bfull hBfull_mem)
    have hcop_Bp8 : Nat.Coprime (prodVal Bfs) (p8 ^ e8) := by
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      apply coprime_of_lt_primes
      intro y hy
      exact (Nat.coprime_primes hp8 (hB_fac y hy).1).mpr (ne_of_gt (hp8_gt y hy))
    have hsig_Bfull : sigma 1 Bfull = sigVal Bfs * powSum p8 e8 := by
      rw [show Bfull = prodVal Bfs * p8 ^ e8 from rfl,
        (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_Bp8,
        sigVal_eq_sigma_prodVal hB_pw (fun x hx => (hB_fac x hx).1),
        sigma_one_apply_prime_pow hp8]
      rfl
    have hD_le : sigma 1 n - 2 * n ≤ L * sigVal Bfs * powSum p8 e8 := by
      have h1 : A * sigma 1 Bfull < 2 * (A * Bfull) := by nlinarith only [hBfull_def, hA_pos]
      have hnAB : n = A * Bfull := by rw [hn_eq]; dsimp [Bfull]; ring
      have hsn : sigma 1 n = sigma 1 A * sigma 1 Bfull := by
        rw [hsig_n, hsig_P, hsig_Bfull]; ring
      have hA_le : A ≤ sigma 1 A := by
        rw [sigma_one_apply]
        exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
          (Nat.mem_divisors.mpr ⟨dvd_rfl, hA_pos.ne'⟩)
      have hL_eq : L * sigVal Bfs * powSum p8 e8 = sigma 1 A * sigma 1 Bfull - A * sigma 1 Bfull := by
        rw [mul_assoc, ← hsig_Bfull]
        calc L * sigma 1 Bfull = (sigma 1 A - A) * sigma 1 Bfull := rfl
          _ = sigma 1 A * sigma 1 Bfull - A * sigma 1 Bfull := Nat.sub_mul _ _ _
      rw [hL_eq, hsn, hnAB]
      omega
    obtain ⟨s, hs, hsum⟩ := hSn_cov (sigma 1 n - 2 * n) hD_le h5_D
    exact pseudo_of_excess ha.pos (hs.trans hSn_sub) (by omega)
  · push Not at hstep8
    have hP_mem : P ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors]
      have hp8_gt1 : 1 < p8 ^ e8 := lt_of_lt_of_le hp8.one_lt (Nat.le_self_pow (by omega) p8)
      exact ⟨⟨p8 ^ e8, by rw [hn_eq]⟩, by rw [hn_eq]; nlinarith only [hP_pos, hp8_gt1]⟩
    have hP_def : sigma 1 P < 2 * P := deficient_sigma hP_pos.ne' (hprim P hP_mem)
    set g := 2 * P - sigma 1 P
    have hg_pos : 1 ≤ g := by omega
    have h10g : 10 ∣ g := by
      have h2g : 2 ∣ g := by
        have h2sigP : 2 ∣ sigma 1 P := by
          rw [hsig_P, hA_sig]
          have h2a : 2 ∣ powSum 3 a := by rcases ha1519 with rfl | rfl <;> decide +kernel
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2a _) _) _
        obtain ⟨u, hu⟩ := h2sigP
        exact ⟨P - u, by omega⟩
      have h5g : 5 ∣ g := by
        have h5P : 5 ∣ P := ((by decide : 5 ∣ 135).trans h135A).trans ⟨prodVal Bfs, rfl⟩
        have h5sigP : 5 ∣ sigma 1 P := by
          rw [hsig_P]; exact dvd_mul_of_dvd_left h5sigA _
        obtain ⟨u, hu⟩ := h5P
        obtain ⟨v, hv⟩ := h5sigP
        exact ⟨2 * u - v, by omega⟩
      exact (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd h2g h5g
    have h7sigP : 7 * sigma 1 P < 80 * p8 := by
      have : 7 * sigma 1 P ≤ 16 * (L * sigVal Bfs) := by
        rw [hsig_P]
        calc 7 * (sigma 1 A * sigVal Bfs) = (7 * sigma 1 A) * sigVal Bfs := by ring
          _ ≤ (16 * L) * sigVal Bfs := Nat.mul_le_mul_right _ h7sigA
          _ = 16 * (L * sigVal Bfs) := by ring
      omega
    have h16P : 16 * P ≤ 9 * sigma 1 P := by
      rw [hsig_P, show P = A * prodVal Bfs from rfl]
      have hB_le : prodVal Bfs ≤ sigVal Bfs := prodVal_le_sigVal Bfs
      calc 16 * (A * prodVal Bfs) = 16 * A * prodVal Bfs := by ring
        _ ≤ 9 * sigma 1 A * sigVal Bfs := Nat.mul_le_mul h16A hB_le
        _ = 9 * (sigma 1 A * sigVal Bfs) := by ring
    have hgp8 : g * p8 < 2 * P := by
      have hceil := powSum_ceiling hp8.two_le (le_refl p8) (e := e8)
      have h1 : 2 * (P * p8 ^ e8) * (p8 - 1) < sigma 1 P * (powSum p8 e8 * (p8 - 1)) := by
        rw [hsig_n, hn_eq] at hAb_n
        have := Nat.mul_lt_mul_of_pos_right hAb_n (by have := hp8.two_le; omega : 0 < p8 - 1)
        linarith
      have h2 : sigma 1 P * ((p8 - 1) * powSum p8 e8) < sigma 1 P * (p8 * p8 ^ e8) :=
        Nat.mul_lt_mul_of_pos_left hceil (by omega)
      have h3 : (2 * P * (p8 - 1)) * p8 ^ e8 < (sigma 1 P * p8) * p8 ^ e8 := by
        calc (2 * P * (p8 - 1)) * p8 ^ e8 = 2 * (P * p8 ^ e8) * (p8 - 1) := by ring
          _ < sigma 1 P * (powSum p8 e8 * (p8 - 1)) := h1
          _ = sigma 1 P * ((p8 - 1) * powSum p8 e8) := by ring
          _ < sigma 1 P * (p8 * p8 ^ e8) := h2
          _ = (sigma 1 P * p8) * p8 ^ e8 := by ring
      have h4 : 2 * P * (p8 - 1) < sigma 1 P * p8 := Nat.lt_of_mul_lt_mul_right h3
      have h5 : 2 * P * (p8 - 1) + 2 * P = 2 * P * p8 := by
        have hp1 : p8 - 1 + 1 = p8 := by have := hp8.two_le; omega
        calc 2 * P * (p8 - 1) + 2 * P = 2 * P * (p8 - 1 + 1) := by ring
          _ = 2 * P * p8 := by rw [hp1]
      have h6 : g * p8 + sigma 1 P * p8 = 2 * P * p8 := by
        rw [← add_mul, Nat.sub_add_cancel hP_def.le]
      omega
    have hg10 : g = 10 := by
      obtain ⟨t, ht⟩ := h10g
      have ht_pos : 1 ≤ t := by omega
      have ht_lt : t < 2 := by
        by_contra! ht2
        have hg20 : 20 ≤ g := by omega
        have h1 : 20 * p8 < 2 * P := lt_of_le_of_lt (Nat.mul_le_mul_right p8 hg20) hgp8
        omega
      omega
    have he8_eq1 : e8 = 1 := by
      by_contra hne
      have he2 : 2 ≤ e8 := by omega
      have h5min : 11 ^ 5 ≤ prodVal (Afs ++ Bfs) := by
        have h := eleven_pow_le_prodVal (fun x hx => ⟨(hAB_fac x hx).2.1, (hAB_fac x hx).2.2⟩)
        rwa [hAB_len] at h
      have hP_ge : 1761092685 ≤ P := by
        have hP_full : P = 3 ^ a * 5 ^ b * prodVal (Afs ++ Bfs) := by
          dsimp [P]; rw [hA_prod]; simp [prodVal, List.map_append, List.prod_append, mul_assoc]
        rw [hP_full]
        have h3a : 2187 ≤ 3 ^ a := (by norm_num : 2187 ≤ 3 ^ 7).trans (Nat.pow_le_pow_right (by decide) ha7)
        have h5b : 5 ≤ 5 ^ b := Nat.le_self_pow (by omega) 5
        have h35 : 10935 ≤ 3 ^ a * 5 ^ b := by nlinarith only [h3a, h5b]
        norm_num at h5min
        nlinarith only [h35, h5min]
      have hp8_ge : 270000000 ≤ p8 := by omega
      have hsq : 270000000 ^ 2 ≤ p8 ^ e8 :=
        (Nat.pow_le_pow_left hp8_ge 2).trans (Nat.pow_le_pow_right hp8.pos he2)
      have hn_ge : 1761092685 * 270000000 ^ 2 ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul hP_ge hsq
      norm_num at hn_ge hbound
      omega
    have hD_le : sigma 1 n - 2 * n ≤ L * sigVal Bfs := by
      rw [hsig_n, hn_eq, he8_eq1, powSum_one, pow_one]
      have hsigP_eq : sigma 1 P = 2 * P - 10 := by omega
      have hD_eq : sigma 1 P * (1 + p8) - 2 * (P * p8) = 2 * P - 10 * p8 - 10 := by
        rw [hsigP_eq]
        have h2P : 10 ≤ 2 * P := by omega
        have hmul : (2 * P - 10) * (1 + p8) + 10 * (1 + p8) = 2 * P * (1 + p8) := by
          rw [← add_mul, Nat.sub_add_cancel h2P]
        have hexp1 : 2 * P * (1 + p8) = 2 * P + 2 * (P * p8) := by ring
        have hexp2 : 10 * (1 + p8) = 10 + 10 * p8 := by ring
        omega
      rw [hD_eq]
      have h7L : 7 * sigma 1 P ≤ 16 * (L * sigVal Bfs) := by
        rw [hsig_P]
        calc 7 * (sigma 1 A * sigVal Bfs) = (7 * sigma 1 A) * sigVal Bfs := by ring
          _ ≤ (16 * L) * sigVal Bfs := Nat.mul_le_mul_right _ h7sigA
          _ = 16 * (L * sigVal Bfs) := by ring
      omega
    obtain ⟨s, hs, hsum⟩ := hSP_cov (sigma 1 n - 2 * n) hD_le h5_D
    have hSP_n : SP ⊆ n.properDivisors := by
      intro d hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp (hSP_sub hd)
      exact Nat.mem_properDivisors.mpr ⟨hdvd.trans ⟨p8 ^ e8, by rw [hn_eq]⟩,
        lt_of_lt_of_le hlt (by rw [hn_eq]; exact Nat.le_mul_of_pos_right P (pow_pos hp8.pos _))⟩
    exact pseudo_of_excess ha.pos (hs.trans hSP_n) (by omega)

private lemma main_solution (n : ℕ) (hbound : n < 10 ^ 21) (ho : Odd n)
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3 : 3 ∣ n) (hcard : n.primeFactors.card = 8) (h5 : 5 ∣ n)
    (he3 : n.factorization 3 = 15 ∨ n.factorization 3 = 19) : n.Pseudoperfect := by
  have hn0 : n ≠ 0 := ha.pos.ne'
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  set a := n.factorization 3
  have ha1519 : a = 15 ∨ a = 19 := he3
  have ha3 : 3 ≤ a := by rcases ha1519 with h | h <;> omega
  have h27 : 27 ∣ n := (hp3.pow_dvd_iff_le_factorization (k := 3) hn0).mpr ha3
  have hnot7 : ¬ 7 ∣ n := by
    intro h7
    have h945 : 945 ∣ n :=
      (by decide : Nat.Coprime 27 35).mul_dvd_of_dvd_of_dvd h27
        ((by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd h5 h7)
    have hne : 945 ≠ n := fun h => by
      have h945_pf : (945 : ℕ).primeFactors = {3, 5, 7} := by
        have h1 : (945 : ℕ) = 3 ^ 3 * (5 * 7) := by norm_num
        rw [h1, Nat.primeFactors_mul (by decide) (by decide),
          Nat.primeFactors_mul (by decide) (by decide),
          Nat.primeFactors_pow 3 (by decide),
          hp3.primeFactors, hp5.primeFactors, (by decide : Nat.Prime 7).primeFactors]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      have : (945 : ℕ).primeFactors.card = 3 := by rw [h945_pf]; decide
      rw [h] at this; omega
    have hlt := lt_of_le_of_ne (Nat.le_of_dvd ha.pos h945) hne
    have hdef := hprim 945 (Nat.mem_properDivisors.mpr ⟨h945, hlt⟩)
    have hab945 : (945 : ℕ).Abundant := by decide +kernel
    exact ((Nat.deficient_iff_not_abundant_and_not_perfect (by decide)).mp hdef).1 hab945
  set ps := n.primeFactors.sort (· ≤ ·)
  have hps_len : ps.length = 8 := by simpa [ps, Finset.length_sort] using hcard
  have hps_pw : ps.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have hps_mem : ∀ p ∈ ps, p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 7 := by
    intro p hp
    have hmem := (Finset.mem_sort _).mp hp
    have hpr := Nat.prime_of_mem_primeFactors hmem
    have hdvd := Nat.dvd_of_mem_primeFactors hmem
    refine ⟨hpr, hdvd, ?_, ?_⟩
    · rintro rfl; exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hdvd)
    · rintro rfl; exact hnot7 hdvd
  rcases hps_eq : ps with _ | ⟨q1, _ | ⟨q2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, _ | ⟨p7, _ | ⟨p8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [hps_eq] at hps_len
  rw [hps_eq] at hps_pw hps_mem
  have h3_in : 3 ∈ [q1, q2, p3, p4, p5, p6, p7, p8] := by
    rw [← hps_eq]; exact (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨hp3, h3, hn0⟩)
  have h5_in : 5 ∈ [q1, q2, p3, p4, p5, p6, p7, p8] := by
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
  set tail6 : List (ℕ × ℕ) :=
    [(p3, n.factorization p3), (p4, n.factorization p4), (p5, n.factorization p5),
     (p6, n.factorization p6), (p7, n.factorization p7), (p8, n.factorization p8)]
  set tail5 : List (ℕ × ℕ) :=
    [(p3, n.factorization p3), (p4, n.factorization p4), (p5, n.factorization p5),
     (p6, n.factorization p6), (p7, n.factorization p7)]
  have htail5_sub : ∀ x ∈ tail5, x ∈ tail6 := fun x hx => List.mem_append_left _ hx
  have htail5_pw : tail5.Pairwise (fun x y => x.1 < y.1) := by
    have h6 : ([p3, p4, p5, p6, p7, p8] : List ℕ).Pairwise (· < ·) := hpw3
    have h5' : ([p3, p4, p5, p6, p7] : List ℕ).Pairwise (· < ·) := by
      have : [p3, p4, p5, p6, p7, p8] = [p3, p4, p5, p6, p7] ++ [p8] := rfl
      rw [this, List.pairwise_append] at h6
      exact h6.1
    simpa [tail5, List.pairwise_map] using h5'
  have htail6_pw : tail6.Pairwise (fun x y => x.1 < y.1) := by
    simpa [tail6, List.pairwise_map] using hpw3
  have htail6_fac : ∀ x ∈ tail6, x.1.Prime ∧ 11 ≤ x.1 ∧ 1 ≤ x.2 := by
    have hpw_u := hpw3
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpw_u
    have hcheck : ∀ q, q ∈ [p3, p4, p5, p6, p7, p8] → 11 ≤ q →
        q.Prime ∧ 11 ≤ q ∧ 1 ≤ n.factorization q := by
      intro q hq h11
      have hm := hps_mem q (by simp [hq])
      exact ⟨hm.1, h11, hm.1.factorization_pos_of_dvd hn0 hm.2.1⟩
    intro x hx
    simp only [tail6, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hcheck p3 (by simp) (by omega)
    · exact hcheck p4 (by simp) (by omega)
    · exact hcheck p5 (by simp) (by omega)
    · exact hcheck p6 (by simp) (by omega)
    · exact hcheck p7 (by simp) (by omega)
    · exact hcheck p8 (by simp) (by omega)
  have hn_full : n = 3 ^ a * 5 ^ b * prodVal tail6 := by
    have hprod := (Nat.prod_primeFactors_pow_factorization hn0).symm
    have hnodup : ps.Nodup := Finset.sort_nodup _ _
    have h1 : (ps.map fun p => p ^ n.factorization p).prod = n := by
      rw [← List.prod_toFinset _ hnodup, Finset.sort_toFinset]
      exact hprod
    rw [hps_eq] at h1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
    dsimp [tail6, prodVal, a, b]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    linarith
  have hcop_3_5_tail6 : Nat.Coprime (3 ^ a * 5 ^ b) (prodVal tail6) := by
    apply coprime_of_lt_primes
    intro x hx
    have hxf := htail6_fac x hx
    apply Nat.Coprime.mul_left
    · exact ((Nat.coprime_primes hp3 hxf.1).mpr (by omega)).pow_left a
    · exact ((Nat.coprime_primes hp5 hxf.1).mpr (by omega)).pow_left b
  have hsig_full : sigma 1 n = powSum 3 a * powSum 5 b * sigVal tail6 := by
    rw [hn_full, (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_3_5_tail6,
      sigma_three_pow_five_pow a b, sigVal_eq_sigma_prodVal htail6_pw (fun x hx => (htail6_fac x hx).1)]
  have hceil_contradict : ∀ (rs : List ℕ), rs.length = 6 →
      primesComplete rs = true →
      (∀ r ∈ rs, 2 ≤ r) →
      (∀ a0 ∈ rs.head?, a0 ≤ p3) →
      (powSum 3 a * powSum 5 b) * rs.prod ≤ (2 * (3 ^ a * 5 ^ b)) * (rs.map (· - 1)).prod → False := by
    intro rs hlen hcomp hge2 hhd hle
    have hfa : List.Forall₂ (· ≤ ·) rs (tail6.map Prod.fst) := by
      have h := tail_bound_of_complete hcomp hpw3
        (fun q hq => (hps_mem q (by simp [hq])).1)
        (fun a0 ha0 c hc => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
          subst hc; exact hhd a0 ha0)
        (by simp [hlen])
      have htake : rs.take ([p3, p4, p5, p6, p7, p8] : List ℕ).length = rs := by
        rw [List.take_of_length_le (by simp [hlen])]
      rw [htake] at h
      exact h
    have hlt := ceiling_list_lt (by intro h0; simp [h0] at hlen) hge2 hfa
    have hAb : 2 * n < sigma 1 n := by
      rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
    rw [hsig_full, hn_full] at hAb
    have h1 : (powSum 3 a * powSum 5 b) * ((rs.map (· - 1)).prod * sigVal tail6) <
        (powSum 3 a * powSum 5 b) * (rs.prod * prodVal tail6) :=
      Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos (powSum_pos 3 a) (powSum_pos 5 b))
    have h2 : (powSum 3 a * powSum 5 b * rs.prod) * prodVal tail6 ≤
        (2 * (3 ^ a * 5 ^ b) * (rs.map (· - 1)).prod) * prodVal tail6 :=
      Nat.mul_le_mul_right _ hle
    have h3 : (powSum 3 a * powSum 5 b * sigVal tail6) * (rs.map (· - 1)).prod <
        (2 * (3 ^ a * 5 ^ b * prodVal tail6)) * (rs.map (· - 1)).prod := by
      calc (powSum 3 a * powSum 5 b * sigVal tail6) * (rs.map (· - 1)).prod
          = (powSum 3 a * powSum 5 b) * ((rs.map (· - 1)).prod * sigVal tail6) := by ring
        _ < (powSum 3 a * powSum 5 b) * (rs.prod * prodVal tail6) := h1
        _ = (powSum 3 a * powSum 5 b * rs.prod) * prodVal tail6 := by ring
        _ ≤ (2 * (3 ^ a * 5 ^ b) * (rs.map (· - 1)).prod) * prodVal tail6 := h2
        _ = (2 * (3 ^ a * 5 ^ b * prodVal tail6)) * (rs.map (· - 1)).prod := by ring
    have := Nat.lt_of_mul_lt_mul_right h3
    omega
  have hp8_f := htail6_fac (p8, n.factorization p8) (by simp [tail6])
  have hp8_gt5 : ∀ x ∈ tail5, x.1 < p8 := by
    intro x hx
    have h := htail6_pw
    have : tail6 = tail5 ++ [(p8, n.factorization p8)] := rfl
    rw [this, List.pairwise_append] at h
    exact h.2.2 x hx (p8, n.factorization p8) (by simp)
  have hprod6_split : prodVal tail6 = prodVal tail5 * p8 ^ n.factorization p8 := by
    have : tail6 = tail5 ++ [(p8, n.factorization p8)] := rfl
    rw [this]; simp [prodVal, List.map_append, List.prod_append]
  have h3a_ceil : 2 * powSum 3 a < 3 * 3 ^ a := by
    have h := powSum_mul_sub_one 3 a (by decide)
    rw [pow_succ'] at h; omega
  have h5a_div : 5 ∣ powSum 3 a := by rcases ha1519 with h | h <;> rw [h] <;> decide +kernel
  by_cases hb2 : 2 ≤ b
  · -- Case 1: b >= 2, base A = 3^a * 5^b
    have hp3_le79 : p3 ≤ 79 := by
      by_contra! hgt
      have hp3_83 : 83 ≤ p3 := by
        have hpr := (htail6_fac (p3, n.factorization p3) (by simp [tail6])).1
        by_contra! hlt
        interval_cases p3 <;> norm_num at hpr
      have h5b_ceil : 4 * powSum 5 b < 5 * 5 ^ b := by
        have h := powSum_mul_sub_one 5 b (by decide)
        rw [pow_succ'] at h; omega
      have h8_le : 8 * (powSum 3 a * powSum 5 b) ≤ 15 * (3 ^ a * 5 ^ b) := by
        have hm := Nat.mul_le_mul h3a_ceil.le h5b_ceil.le
        calc 8 * (powSum 3 a * powSum 5 b) = (2 * powSum 3 a) * (4 * powSum 5 b) := by ring
          _ ≤ (3 * 3 ^ a) * (5 * 5 ^ b) := hm
          _ = 15 * (3 ^ a * 5 ^ b) := by ring
      have hconst : 15 * ([83, 89, 97, 101, 103, 107] : List ℕ).prod ≤
          16 * (([83, 89, 97, 101, 103, 107] : List ℕ).map (· - 1)).prod := by decide +kernel
      have hle : (powSum 3 a * powSum 5 b) * ([83, 89, 97, 101, 103, 107] : List ℕ).prod ≤
          (2 * (3 ^ a * 5 ^ b)) * (([83, 89, 97, 101, 103, 107] : List ℕ).map (· - 1)).prod := by
        have h1 := Nat.mul_le_mul_right ([83, 89, 97, 101, 103, 107] : List ℕ).prod h8_le
        have h2 := Nat.mul_le_mul_left (3 ^ a * 5 ^ b) hconst
        have h3 : 8 * ((powSum 3 a * powSum 5 b) * ([83, 89, 97, 101, 103, 107] : List ℕ).prod) ≤
            8 * ((2 * (3 ^ a * 5 ^ b)) * (([83, 89, 97, 101, 103, 107] : List ℕ).map (· - 1)).prod) := by
          calc 8 * ((powSum 3 a * powSum 5 b) * ([83, 89, 97, 101, 103, 107] : List ℕ).prod)
              = 8 * (powSum 3 a * powSum 5 b) * ([83, 89, 97, 101, 103, 107] : List ℕ).prod := by ring
            _ ≤ 15 * (3 ^ a * 5 ^ b) * ([83, 89, 97, 101, 103, 107] : List ℕ).prod := h1
            _ = (3 ^ a * 5 ^ b) * (15 * ([83, 89, 97, 101, 103, 107] : List ℕ).prod) := by ring
            _ ≤ (3 ^ a * 5 ^ b) * (16 * (([83, 89, 97, 101, 103, 107] : List ℕ).map (· - 1)).prod) := h2
            _ = 8 * ((2 * (3 ^ a * 5 ^ b)) * (([83, 89, 97, 101, 103, 107] : List ℕ).map (· - 1)).prod) := by ring
        exact Nat.le_of_mul_le_mul_left h3 (by decide)
      exact hceil_contradict [83, 89, 97, 101, 103, 107] rfl (by decide +kernel) (by decide)
        (fun a0 ha0 => by simp at ha0; omega) hle
    have h135A : 135 ∣ 3 ^ a * 5 ^ b := by
      have h1 : 27 ∣ 3 ^ a := by rw [show (27 : ℕ) = 3 ^ 3 by norm_num]; exact pow_dvd_pow 3 ha3
      have h2 : 5 ∣ 5 ^ b := dvd_pow_self 5 (by omega)
      exact mul_dvd_mul h1 h2
    have h5sigA : 5 ∣ sigma 1 (3 ^ a * 5 ^ b) := by
      rw [sigma_three_pow_five_pow]; exact dvd_mul_of_dvd_left h5a_div _
    have h16A : 16 * (3 ^ a * 5 ^ b) ≤ 9 * sigma 1 (3 ^ a * 5 ^ b) := by
      rw [sigma_three_pow_five_pow]; exact sixteen_le_nine_sigma_three_five a b ha3 hb
    have hL_ge : 400 ≤ sigma 1 (3 ^ a * 5 ^ b) - 3 ^ a * 5 ^ b := by
      have ha7 : 7 ≤ a := by rcases ha1519 with h | h <;> omega
      have h3a : 2187 ≤ 3 ^ a := (by norm_num : 2187 ≤ 3 ^ 7).trans (Nat.pow_le_pow_right (by decide) ha7)
      have h5b : 25 ≤ 5 ^ b := (by norm_num : 25 ≤ 5 ^ 2).trans (Nat.pow_le_pow_right (by decide) hb2)
      have hA_ge : 54675 ≤ 3 ^ a * 5 ^ b := by nlinarith only [h3a, h5b]
      omega
    have hcop_Ap8 : Nat.Coprime (3 ^ a * 5 ^ b) p8 := by
      apply Nat.Coprime.mul_left
      · exact ((Nat.coprime_primes hp3 hp8_f.1).mpr (by omega)).pow_left a
      · exact ((Nat.coprime_primes hp5 hp8_f.1).mpr (by omega)).pow_left b
    have hcop_AB : Nat.Coprime (3 ^ a * 5 ^ b) (prodVal tail5) := by
      apply coprime_of_lt_primes
      intro x hx
      have hxf := htail6_fac x (htail5_sub x hx)
      apply Nat.Coprime.mul_left
      · exact ((Nat.coprime_primes hp3 hxf.1).mpr (by omega)).pow_left a
      · exact ((Nat.coprime_primes hp5 hxf.1).mpr (by omega)).pow_left b
    exact close_with_base (A := 3 ^ a * 5 ^ b) (Bfs := tail5) hbound ha hprim ha1519 hb
      h135A h5sigA h16A (covers5_three_pow_five_pow ha1519 hb2)
      ⟨[], by simp [prodVal], by rw [sigma_three_pow_five_pow]; simp [sigVal],
        by simp [tail5], by simpa using htail5_pw,
        fun x hx => htail6_fac x (htail5_sub x hx)⟩
      hp8_f.1 hp8_f.2.2 hp8_gt5 hcop_Ap8 hcop_AB
      (by
        calc n = 3 ^ a * 5 ^ b * prodVal tail6 := hn_full
          _ = 3 ^ a * 5 ^ b * (prodVal tail5 * p8 ^ n.factorization p8) := by rw [hprod6_split]
          _ = 3 ^ a * 5 ^ b * prodVal tail5 * p8 ^ n.factorization p8 := by ring)
      (fun x tl hxt _ => by
        have : x.1 = p3 := by
          have := congrArg (fun l => (l.map Prod.fst).head?) hxt
          simpa [tail5] using this.symm
        omega)
  · -- Case 2: b = 1, base A = 3^a * 5 * p3^e3
    have hb1 : b = 1 := by omega
    rw [hb1, pow_one] at hn_full
    rw [hb1, powSum_one] at hsig_full
    rw [hb1, pow_one, powSum_one] at hceil_contradict
    have hp3_le43 : p3 ≤ 43 := by
      by_contra! hgt
      have hp3_47 : 47 ≤ p3 := by
        have hpr := (htail6_fac (p3, n.factorization p3) (by simp [tail6])).1
        by_contra! hlt
        interval_cases p3 <;> norm_num at hpr
      have hconst : 9 * ([47, 53, 59, 61, 67, 71] : List ℕ).prod ≤
          10 * (([47, 53, 59, 61, 67, 71] : List ℕ).map (· - 1)).prod := by decide +kernel
      have hle : (powSum 3 a * (1 + 5)) * ([47, 53, 59, 61, 67, 71] : List ℕ).prod ≤
          (2 * (3 ^ a * 5)) * (([47, 53, 59, 61, 67, 71] : List ℕ).map (· - 1)).prod := by
        have h1 : powSum 3 a * (1 + 5) ≤ 9 * 3 ^ a := by omega
        have h2 := Nat.mul_le_mul_right ([47, 53, 59, 61, 67, 71] : List ℕ).prod h1
        have h3 := Nat.mul_le_mul_left (3 ^ a) hconst
        calc (powSum 3 a * (1 + 5)) * ([47, 53, 59, 61, 67, 71] : List ℕ).prod
            ≤ (9 * 3 ^ a) * ([47, 53, 59, 61, 67, 71] : List ℕ).prod := h2
          _ = 3 ^ a * (9 * ([47, 53, 59, 61, 67, 71] : List ℕ).prod) := by ring
          _ ≤ 3 ^ a * (10 * (([47, 53, 59, 61, 67, 71] : List ℕ).map (· - 1)).prod) := h3
          _ = (2 * (3 ^ a * 5)) * (([47, 53, 59, 61, 67, 71] : List ℕ).map (· - 1)).prod := by ring
      exact hceil_contradict [47, 53, 59, 61, 67, 71] rfl (by decide +kernel) (by decide)
        (fun a0 ha0 => by simp at ha0; omega) hle
    set e3 := n.factorization p3
    have hp3_pr : p3.Prime := (htail6_fac (p3, e3) (by simp [tail6, e3])).1
    have he3_pos : 1 ≤ e3 := (htail6_fac (p3, e3) (by simp [tail6, e3])).2.2
    set A := 3 ^ a * 5 * p3 ^ e3
    set Bfs := [(p4, n.factorization p4), (p5, n.factorization p5),
      (p6, n.factorization p6), (p7, n.factorization p7)]
    have hBfs_sub5 : ∀ x ∈ Bfs, x ∈ tail5 := fun x hx => List.mem_cons_of_mem (p3, e3) hx
    have hcop_35_p3 : Nat.Coprime (3 ^ a * 5) (p3 ^ e3) :=
      (Nat.Coprime.mul_left (((Nat.coprime_primes hp3 hp3_pr).mpr (by omega)).pow_left a)
        ((Nat.coprime_primes hp5 hp3_pr).mpr (by omega))).pow_right e3
    have hsigA : sigma 1 A = powSum 3 a * powSum 5 1 * powSum p3 e3 := by
      dsimp [A]
      rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_35_p3,
        show 3 ^ a * 5 = 3 ^ a * 5 ^ 1 by ring, sigma_three_pow_five_pow,
        sigma_one_apply_prime_pow hp3_pr]
      rfl
    have h135A : 135 ∣ A := by
      have h1 : 27 ∣ 3 ^ a := by rw [show (27 : ℕ) = 3 ^ 3 by norm_num]; exact pow_dvd_pow 3 ha3
      dsimp [A]; exact (mul_dvd_mul h1 dvd_rfl).trans (dvd_mul_right _ _)
    have h5sigA : 5 ∣ sigma 1 A := by
      rw [hsigA]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5a_div _) _
    have h16A : 16 * A ≤ 9 * sigma 1 A := by
      rw [hsigA]; dsimp [A]
      have h1 := sixteen_le_nine_sigma_three_five a 1 ha3 le_rfl
      have h2 : p3 ^ e3 ≤ powSum p3 e3 := by
        obtain ⟨k, hk⟩ : ∃ k, e3 = k + 1 := ⟨e3 - 1, by omega⟩
        rw [hk, powSum_succ]; omega
      calc 16 * (3 ^ a * 5 * p3 ^ e3) = 16 * (3 ^ a * 5 ^ 1) * p3 ^ e3 := by ring
        _ ≤ 9 * (powSum 3 a * powSum 5 1) * powSum p3 e3 := Nat.mul_le_mul h1 h2
        _ = 9 * (powSum 3 a * powSum 5 1 * powSum p3 e3) := by ring
    have hcop_Ap8 : Nat.Coprime A p8 := by
      have hp8_gt3 : p3 < p8 := hp8_gt5 (p3, e3) (by simp [tail5, e3])
      dsimp [A]
      refine Nat.Coprime.mul_left ?_ ?_
      · exact Nat.Coprime.mul_left (((Nat.coprime_primes hp3 hp8_f.1).mpr (by omega)).pow_left a)
          ((Nat.coprime_primes hp5 hp8_f.1).mpr (by omega))
      · exact ((Nat.coprime_primes hp3_pr hp8_f.1).mpr (by omega)).pow_left e3
    have hcop_AB : Nat.Coprime A (prodVal Bfs) := by
      apply coprime_of_lt_primes
      intro x hx
      have hxf := htail6_fac x (htail5_sub x (hBfs_sub5 x hx))
      have hx_gt3 : p3 < x.1 := by
        have h := htail5_pw
        have : tail5 = (p3, e3) :: Bfs := rfl
        rw [this] at h
        exact (List.pairwise_cons.mp h).1 x hx
      dsimp [A]
      refine Nat.Coprime.mul_left ?_ ?_
      · exact Nat.Coprime.mul_left (((Nat.coprime_primes hp3 hxf.1).mpr (by omega)).pow_left a)
          ((Nat.coprime_primes hp5 hxf.1).mpr (by omega))
      · exact ((Nat.coprime_primes hp3_pr hxf.1).mpr (by omega)).pow_left e3
    exact close_with_base (A := A) (Bfs := Bfs) hbound ha hprim ha1519 hb
      h135A h5sigA h16A (covers5_three_pow_five_p_pow ha1519 hp3_pr hp3_ge11 hp3_le43 he3_pos)
      ⟨[(p3, e3)],
        by
          rw [hb1]; dsimp [A]
          simp only [prodVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one],
        by
          rw [hb1, hsigA]
          simp only [sigVal, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one],
        by simp [Bfs],
        by exact htail5_pw,
        fun x hx => htail6_fac x (htail5_sub x hx)⟩
      hp8_f.1 hp8_f.2.2 (fun x hx => hp8_gt5 x (hBfs_sub5 x hx))
      hcop_Ap8 hcop_AB
      (by
        calc n = 3 ^ a * 5 * prodVal tail6 := hn_full
          _ = 3 ^ a * 5 * (prodVal tail5 * p8 ^ n.factorization p8) := by rw [hprod6_split]
          _ = A * prodVal Bfs * p8 ^ n.factorization p8 := by
            dsimp [A, tail5, Bfs, prodVal, e3]
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
            ring)
      (fun _ _ _ ⟨Afs, hAeq, hA0⟩ => by
        subst hA0
        simp only [prodVal, List.map_nil, List.prod_nil, mul_one, hb1, pow_one] at hAeq
        dsimp [A] at hAeq
        have h11 : 11 ≤ p3 ^ e3 := hp3_ge11.trans (Nat.le_self_pow (by omega) p3)
        have h35 : 0 < 3 ^ a * 5 := Nat.mul_pos (pow_pos (by decide : 0 < 3) a) (by decide)
        nlinarith only [hAeq, h11, h35])

end Erdos470Card8V3Eq15Or19

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1.H3 := by
  intro n hbound ho ha hprim h3 hcard h5 he3
  exact Erdos470Card8V3Eq15Or19.main_solution n hbound ho ha hprim h3 hcard h5 he3
