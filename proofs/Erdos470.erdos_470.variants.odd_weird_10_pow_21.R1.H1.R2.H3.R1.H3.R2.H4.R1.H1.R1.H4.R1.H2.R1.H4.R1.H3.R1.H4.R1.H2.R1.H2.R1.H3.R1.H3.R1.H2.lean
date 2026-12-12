import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
Proof of H2 for Erdos problem 470 (odd weird numbers below 10^21):
  closes [(3, 4, true), (5, 2, true), (17, 2, true), (137, 1, false)] 139 4 (10 ^ 21)

Attribution:
- Mathematical background: Erdos problem 470 on odd weird numbers; computational search strategy
  of Wenjie Fang (There is no odd weird number below 10^21, arXiv:2207.12906).
- Defining reduction: R_Erdos470_..._R1_H2_R1_H2_R1_H3_R1_H3_R1.
- Formalization: self-contained Lean 4 proof adapting the proper-divisor interval-lifting
  and kernel-certified small-excess search framework from earlier checked bdolan02 Erdos 470 proofs.

Proof outline:
1. Composite exclusions yield 139 <= p1, 149 <= p2, 151 <= p3, 157 <= p4. Proper-divisor
   deficiency of M7 gives 78 * Delta < n where Delta = sigma(n) - 2 * n.
2. Proper divisors of 585225 = 3^4 * 5^2 * 17^2 cover [3, 6], [8, 10], and [12, 566320].
   Prime-power lifts across 137^e137, p1^a1, p2^a2, p3^a3, p4^a4 unconditionally cover [12, U]
   with 585225 * U = 566320 * n > 585225 * Delta, eliminating every Delta >= 12.
3. If all variable exponents were even then n >= 585225 * 137^2 * 139^2 * 149^2 * 151^2 * 157^2 > 10^21,
   so 2 | sigma(n) and hence 2 | Delta. Direct interval coverage of [3, 6] and [8, 10] on 585225
   leaves only Delta = 2.
4. For Delta = 2, none of 3, 5, 17, 137 divide sigma(n). Since 137 = 2 (mod 3), e137 is even,
   and size forces e137 = 2. Any raised tail exponent a_i >= 2 is ruled out directly by
   proper-divisor deficiency of n / p4^a4 or n / p3^a3. For a1 = a2 = a3 = a4 = 1,
   3, 5 not dividing p_i + 1 force p_i mod 30 in {1, 7, 13} (so 151 <= p1), and a single
   kernel-certified shard eliminates every remaining (p1, p2, p3, p4) tuple with Delta = 2.
-/

namespace Erdos470EightPrimeCut139H2

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Prime-power divisor sums and arithmetic helpers -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e * p + 1

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    rw [sigmaPE, ih, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ']
    simp [pow_succ]

private lemma sigmaPE_split (p k : ℕ) :
    sigmaPE p (k + 1) = p ^ (k + 1) + sigmaPE p k := by
  rw [sigmaPE_eq_sum, sigmaPE_eq_sum, Finset.sum_range_succ, add_comm]

private lemma pow_le_sigmaPE (p : ℕ) : ∀ e : ℕ, p ^ e ≤ sigmaPE p e
  | 0 => by simp [sigmaPE]
  | k + 1 => by rw [sigmaPE_split]; omega

private lemma sigmaPE_ge_a1_bound {p e B : ℕ} (he : 1 ≤ e) (hpB : p ≤ B) :
    p ^ e * (B + 1) ≤ sigmaPE p e * B := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have h1 : p ^ k * (p + 1) ≤ sigmaPE p (k + 1) := by
    rw [sigmaPE_split]
    have hpk : p ^ k ≤ sigmaPE p k := pow_le_sigmaPE p k
    have : p ^ k * (p + 1) = p ^ (k + 1) + p ^ k := by rw [pow_succ]; ring
    omega
  have h2 : p * (B + 1) ≤ (p + 1) * B := by
    have : p * (B + 1) = p * B + p := by ring
    have : (p + 1) * B = p * B + B := by ring
    omega
  calc p ^ (k + 1) * (B + 1) = p ^ k * (p * (B + 1)) := by rw [pow_succ]; ring
    _ ≤ p ^ k * ((p + 1) * B) := Nat.mul_le_mul_left _ h2
    _ = (p ^ k * (p + 1)) * B := by ring
    _ ≤ sigmaPE p (k + 1) * B := Nat.mul_le_mul_right B h1

private lemma sigmaPE_ge_a2_bound {p e B : ℕ} (he : 2 ≤ e) (hpB : p ≤ B) :
    p ^ e * (B ^ 2 + B + 1) ≤ sigmaPE p e * B ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
  have h1 : p ^ k * (p ^ 2 + p + 1) ≤ sigmaPE p (k + 2) := by
    rw [show k + 2 = k + 1 + 1 by rfl, sigmaPE_split, sigmaPE_split]
    have hpk : p ^ k ≤ sigmaPE p k := pow_le_sigmaPE p k
    have : p ^ k * (p ^ 2 + p + 1) = p ^ (k + 1 + 1) + p ^ (k + 1) + p ^ k := by
      rw [pow_succ, pow_succ]; ring
    omega
  have h2 : p ^ 2 * (B ^ 2 + B + 1) ≤ (p ^ 2 + p + 1) * B ^ 2 := by
    have ha : p ^ 2 * B ≤ p * B ^ 2 := by
      have : p ^ 2 * B = (p * B) * p := by ring
      have : p * B ^ 2 = (p * B) * B := by ring
      rw [‹p ^ 2 * B = (p * B) * p›, ‹p * B ^ 2 = (p * B) * B›]
      exact Nat.mul_le_mul_left _ hpB
    have hb : p ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hpB 2
    have hL : p ^ 2 * (B ^ 2 + B + 1) = p ^ 2 * B ^ 2 + p ^ 2 * B + p ^ 2 := by ring
    have hR : (p ^ 2 + p + 1) * B ^ 2 = p ^ 2 * B ^ 2 + p * B ^ 2 + B ^ 2 := by ring
    omega
  calc p ^ (k + 2) * (B ^ 2 + B + 1)
      = p ^ k * (p ^ 2 * (B ^ 2 + B + 1)) := by rw [pow_succ, pow_succ]; ring
    _ ≤ p ^ k * ((p ^ 2 + p + 1) * B ^ 2) := Nat.mul_le_mul_left _ h2
    _ = (p ^ k * (p ^ 2 + p + 1)) * B ^ 2 := by ring
    _ ≤ sigmaPE p (k + 2) * B ^ 2 := Nat.mul_le_mul_right _ h1

private lemma sigmaPE_mul_pred {p : ℕ} (hp : 1 ≤ p) :
    ∀ e : ℕ, (p - 1) * sigmaPE p e + 1 = p ^ (e + 1)
  | 0 => by simp [sigmaPE]; omega
  | e + 1 => by
    have ih := sigmaPE_mul_pred hp e
    rw [sigmaPE]
    have hmul : (p - 1) * (sigmaPE p e * p + 1) + 1 =
        ((p - 1) * sigmaPE p e + 1) * p := by
      have hp1 : p = (p - 1) + 1 := by omega
      calc (p - 1) * (sigmaPE p e * p + 1) + 1
          = (p - 1) * sigmaPE p e * p + ((p - 1) + 1) := by ring
        _ = (p - 1) * sigmaPE p e * p + p := by rw [← hp1]
        _ = ((p - 1) * sigmaPE p e + 1) * p := by ring
    rw [hmul, ih, ← pow_succ]

private lemma sigmaPE_lt_inf {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p ^ e * p := by
  have h := sigmaPE_mul_pred (by omega : 1 ≤ p) e
  have h1 : sigmaPE p e * (p - 1) + 1 = p ^ e * p := by
    calc sigmaPE p e * (p - 1) + 1 = (p - 1) * sigmaPE p e + 1 := by ring
      _ = p ^ (e + 1) := h
      _ = p ^ e * p := pow_succ p e
  omega

private lemma sigmaPE_lt_inf_ge (p q : ℕ) (hq : 2 ≤ q) (hqp : q ≤ p) (e : ℕ) :
    sigmaPE p e * (q - 1) < p ^ e * q := by
  have h1 : sigmaPE p e * (p - 1) < p ^ e * p := sigmaPE_lt_inf (by omega) e
  have h2 : p * (q - 1) ≤ (p - 1) * q := by
    have hp1 : 1 ≤ p := by omega
    have hq1 : 1 ≤ q := by omega
    zify [hp1, hq1]
    nlinarith only [hqp]
  have h3 : sigmaPE p e * (q - 1) * p < p ^ e * q * p := by
    calc sigmaPE p e * (q - 1) * p
        = sigmaPE p e * (p * (q - 1)) := by ring
      _ ≤ sigmaPE p e * ((p - 1) * q) := Nat.mul_le_mul_left _ h2
      _ = (sigmaPE p e * (p - 1)) * q := by ring
      _ < (p ^ e * p) * q := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = p ^ e * q * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sigmaPE_mod_two_of_odd {p : ℕ} (ho : Odd p) :
    ∀ e : ℕ, sigmaPE p e % 2 = (e + 1) % 2
  | 0 => by simp [sigmaPE]
  | e + 1 => by
    have ih := sigmaPE_mod_two_of_odd ho e
    rcases ho with ⟨k, rfl⟩
    rw [sigmaPE, Nat.add_mod, Nat.mul_mod, ih]
    have hk : (2 * k + 1) % 2 = 1 := by omega
    rw [hk]
    have h1 : ((e + 1) % 2 * 1 % 2 + 1 % 2) % 2 = ((e + 1) % 2 + 1) % 2 := by omega
    rw [h1]; omega

private lemma even_sigmaPE_of_odd_exp {p e : ℕ} (ho : Odd p) (he : e % 2 = 1) :
    2 ∣ sigmaPE p e := by
  have h := sigmaPE_mod_two_of_odd ho e
  exact Nat.dvd_of_mod_eq_zero (by omega)

private lemma sigmaPE_mod_three_of_mod2 {p : ℕ} (hp : p % 3 = 2) :
    ∀ e : ℕ, sigmaPE p e % 3 = if e % 2 = 0 then 1 else 0
  | 0 => by simp [sigmaPE]
  | e + 1 => by
    have ih := sigmaPE_mod_three_of_mod2 hp e
    rw [sigmaPE, Nat.add_mod, Nat.mul_mod, ih, hp]
    split_ifs <;> omega

private lemma three_dvd_sigmaPE_of_mod2_odd {p e : ℕ} (hp : p % 3 = 2) (he : e % 2 = 1) :
    3 ∣ sigmaPE p e := by
  have h := sigmaPE_mod_three_of_mod2 hp e
  have : sigmaPE p e % 3 = 0 := by rw [h]; split_ifs <;> omega
  exact Nat.dvd_of_mod_eq_zero this

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma coprime_list_prod_right {a : ℕ} :
    ∀ {L : List ℕ}, (∀ b ∈ L, a.Coprime b) → a.Coprime L.prod
  | [], _ => Nat.coprime_one_right a
  | b :: rest, h => by
    rw [List.prod_cons]
    exact (h b (List.mem_cons_self ..)).mul_right
      (coprime_list_prod_right (fun c hc => h c (List.mem_cons_of_mem _ hc)))

private lemma sum_divisors_pair_list :
    ∀ (L : List (ℕ × ℕ)), L.Pairwise (fun a b => a.1 < b.1) → (∀ x ∈ L, x.1.Prime) →
      ∑ d ∈ (L.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.divisors, d =
        (L.map fun (x : ℕ × ℕ) => sigmaPE x.1 x.2).prod
  | [], _, _ => by simp
  | (p, e) :: rest, hpw, hp => by
    rw [List.pairwise_cons] at hpw
    have hp0 : p.Prime := hp (p, e) (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.1.Prime := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have hcop : (p ^ e).Coprime (rest.map fun x => x.1 ^ x.2).prod := by
      apply Nat.Coprime.pow_left
      apply coprime_list_prod_right
      intro y hy
      rcases List.mem_map.mp hy with ⟨⟨q, eq⟩, hq, rfl⟩
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes hp0 (hrest (q, eq) hq)).mpr (ne_of_lt (hpw.1 (q, eq) hq))
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      hcop.sum_divisors_mul, sum_divisors_prime_pow_eq_sigmaPE hp0,
      sum_divisors_pair_list rest hpw.2 hrest]

private lemma pseudoperfect_of_complement {n : ℕ} (hnpos : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hTsub : T ⊆ n.properDivisors)
    (hTsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    have h1 : ∑ d ∈ n.divisors, d = ∑ d ∈ insert n n.properDivisors, d := by
      rw [Nat.insert_self_properDivisors hnpos.ne']
    rw [h1, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hnpos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hs := Finset.sum_sdiff (f := id) hTsub; simp only [id] at hs
  omega

private lemma prime_mod_ne_zero_of_lt {p q : ℕ} (hp : p.Prime) (hq1 : 1 < q) (hqp : q < p) :
    p % q ≠ 0 := by
  intro hmod
  have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl <;> omega

private lemma deficient_mul_left_a1 {M S p : ℕ} (hdef : S * (p + 1) < 2 * (M * p)) :
    S < 2 * M := by
  by_contra hge; push Not at hge
  have h1 : 2 * M * p ≤ S * p := Nat.mul_le_mul_right p hge
  have h2 : S * p ≤ S * (p + 1) := Nat.mul_le_mul_left S (Nat.le_succ p)
  have h3 : 2 * (M * p) = 2 * M * p := by ring
  linarith only [hdef, h1, h2, h3]

private lemma succ_mul_le_of_le {lo p : ℕ} (h : lo ≤ p) : (p + 1) * lo ≤ p * (lo + 1) := by
  have : (p + 1) * lo = p * lo + lo := by ring
  have : p * (lo + 1) = p * lo + p := by ring
  omega

/- ### Part 2: Proper-divisor interval coverage on 585225 = 81 * 25 * 289 and lifting -/

private def insertIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | h :: t => if iv.1 ≤ h.1 then iv :: h :: t else h :: insertIv iv t

private def coalesceGo (cur : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [cur]
  | h :: t =>
    if h.1 ≤ cur.2 + 1 then
      coalesceGo (cur.1, max cur.2 h.2) t
    else
      cur :: coalesceGo h t

private def coalesce : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | h :: t => coalesceGo h t

private def stepIvs (x : ℕ) (ivs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  coalesce (ivs.foldl (fun acc iv => insertIv (iv.1 + x, iv.2 + x) acc) ivs)

private def buildIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs x (buildIvs xs)

private def coversInterval (L : List ℕ) (lo hi : ℕ) : Bool :=
  (buildIvs L).any (fun iv => decide (iv.1 ≤ lo ∧ hi ≤ iv.2))

private def ValidIvs (L : List ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ S : List ℕ, S.Sublist L ∧ S.sum = t

private lemma validIvs_insertIv {L : List ℕ} {iv : ℕ × ℕ} {ivs : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ S : List ℕ, S.Sublist L ∧ S.sum = t)
    (hvalid : ValidIvs L ivs) :
    ValidIvs L (insertIv iv ivs) := by
  induction ivs with
  | nil =>
    intro a ha t ht1 ht2
    simp only [insertIv, List.mem_singleton] at ha
    subst ha; exact hiv t ht1 ht2
  | cons h tl ih =>
    intro a ha t ht1 ht2
    unfold insertIv at ha
    split_ifs at ha with hle
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact hiv t ht1 ht2
      · exact hvalid a ha' t ht1 ht2
    · rcases List.mem_cons.mp ha with rfl | ha'
      · exact hvalid a (by simp) t ht1 ht2
      · exact ih (fun b hb => hvalid b (by simp [hb])) a ha' t ht1 ht2

private lemma validIvs_coalesceGo {L : List ℕ} :
    ∀ (ivs : List (ℕ × ℕ)) (cur : ℕ × ℕ),
      (∀ t, cur.1 ≤ t → t ≤ cur.2 → ∃ S : List ℕ, S.Sublist L ∧ S.sum = t) →
      ValidIvs L ivs →
      ValidIvs L (coalesceGo cur ivs)
  | [], cur, hcur, _ => by
    intro a ha t ht1 ht2
    simp only [coalesceGo, List.mem_singleton] at ha
    subst ha; exact hcur t ht1 ht2
  | b :: tl, cur, hcur, hvalid => by
    unfold coalesceGo
    split_ifs with hov
    · refine validIvs_coalesceGo tl (cur.1, max cur.2 b.2) ?_ (fun c hc => hvalid c (by simp [hc]))
      intro t ht1 ht2
      by_cases h1 : t ≤ cur.2
      · exact hcur t ht1 h1
      · have ht_lo : b.1 ≤ t := by omega
        have ht_hi : t ≤ b.2 := by have := max_def cur.2 b.2; omega
        exact hvalid b (by simp) t ht_lo ht_hi
    · intro a ha t ht1 ht2
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hcur t ht1 ht2
      · exact validIvs_coalesceGo tl b (hvalid b (by simp))
          (fun c hc => hvalid c (by simp [hc])) a ha' t ht1 ht2

private lemma validIvs_coalesce {L : List ℕ} {ivs : List (ℕ × ℕ)} (h : ValidIvs L ivs) :
    ValidIvs L (coalesce ivs) := by
  cases ivs with
  | nil => intro a ha; simp [coalesce] at ha
  | cons hd tl =>
    exact validIvs_coalesceGo tl hd (h hd (by simp)) (fun c hc => h c (by simp [hc]))

private lemma validIvs_buildIvs : ∀ (L : List ℕ), ValidIvs L (buildIvs L)
  | [] => by
    intro a ha t ht1 ht2
    simp only [buildIvs, List.mem_singleton] at ha
    subst ha; exact ⟨[], List.Sublist.slnil, by simp; omega⟩
  | x :: xs => by
    have ih := validIvs_buildIvs xs
    have hlift : ∀ (l : List (ℕ × ℕ)) (acc : List (ℕ × ℕ)),
        ValidIvs xs l → ValidIvs (x :: xs) acc →
        ValidIvs (x :: xs) (l.foldl (fun a iv => insertIv (iv.1 + x, iv.2 + x) a) acc) := by
      intro l
      induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons iv tl ihl =>
        intro acc hl hacc
        refine ihl _ (fun c hc => hl c (by simp [hc])) (validIvs_insertIv ?_ hacc)
        intro t ht1 ht2
        obtain ⟨S, hSsub, hSsum⟩ := hl iv (by simp) (t - x) (by omega) (by omega)
        exact ⟨x :: S, List.Sublist.cons_cons x hSsub, by simp only [List.sum_cons]; omega⟩
    have hacc0 : ValidIvs (x :: xs) (buildIvs xs) := by
      intro iv hiv t ht1 ht2
      obtain ⟨S, hSsub, hSsum⟩ := ih iv hiv t ht1 ht2
      exact ⟨S, List.Sublist.cons x hSsub, hSsum⟩
    exact validIvs_coalesce (hlift (buildIvs xs) (buildIvs xs) ih hacc0)

private lemma finset_cover_of_coversInterval {L : List ℕ} {lo hi : ℕ}
    (hnd : L.Nodup) (hcov : coversInterval L lo hi = true) :
    ∀ t, lo ≤ t → t ≤ hi → ∃ T : Finset ℕ, T ⊆ L.toFinset ∧ ∑ d ∈ T, d = t := by
  unfold coversInterval at hcov
  rw [List.any_eq_true] at hcov
  obtain ⟨iv, hiv_mem, hiv_ok⟩ := hcov
  rw [decide_eq_true_eq] at hiv_ok
  intro t ht1 ht2
  obtain ⟨S, hSsub, hSsum⟩ := validIvs_buildIvs L iv hiv_mem t (le_trans hiv_ok.1 ht1) (le_trans ht2 hiv_ok.2)
  refine ⟨S.toFinset, fun x hx => List.mem_toFinset.mpr (hSsub.subset (List.mem_toFinset.mp hx)), ?_⟩
  rw [List.sum_toFinset _ (hnd.sublist hSsub)]; simpa using hSsum

private lemma properDivisors_subset_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    a.properDivisors ⊆ b.properDivisors := by
  intro d hd
  rcases Nat.mem_properDivisors.mp hd with ⟨hda, hda_lt⟩
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans hda hab, lt_of_lt_of_le hda_lt (Nat.le_of_dvd hb hab)⟩

private lemma cover_mul_prime_pow_succ {m q L U : ℕ}
    (hm : 0 < m) (hq : 2 ≤ q) (hL : 1 ≤ L) (hndvd : ¬ q ∣ m)
    (hU_lo : L + q * L ≤ U + 1)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ (k : ℕ) (t : ℕ), L ≤ t → t ≤ U * q ^ (k + 1) →
      ∃ T ⊆ (m * q ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t
  | 0, t, ht1, ht2 => by
    have hmq_pos : 0 < m * q := Nat.mul_pos hm (by omega)
    have hsub_m : m.properDivisors ⊆ (m * q).properDivisors :=
      properDivisors_subset_of_dvd hmq_pos ⟨q, rfl⟩
    by_cases hle : t ≤ U
    · obtain ⟨T, hTm, hTsum⟩ := hcov t ht1 hle
      exact ⟨T, by simpa [pow_one] using Finset.Subset.trans hTm hsub_m, hTsum⟩
    · set b := (t - L) / q
      set r := L + (t - L) % q
      have hqb_add : q * b + r = t := by
        have h1 := Nat.div_add_mod (t - L) q
        dsimp only [b, r]; omega
      have hr_lo : L ≤ r := Nat.le_add_right L _
      have hr_lt : r < L + q := by
        dsimp only [r]; have := Nat.mod_lt (t - L) (by omega : 0 < q); omega
      have hr_hi : r ≤ U := by
        have : q ≤ q * L := Nat.le_mul_of_pos_right q hL
        omega
      have hb_lo : L ≤ b := by
        have : q * L ≤ q * b := by
          have : q * L ≤ t - L := by omega
          have h1 : t - L = q * b + (t - L) % q := by omega
          have h2 : (t - L) % q < q := Nat.mod_lt (t - L) (by omega)
          have h3 : q * L < q * (b + 1) := by
            calc q * L ≤ t - L := this
              _ = q * b + (t - L) % q := h1
              _ < q * b + q := by omega
              _ = q * (b + 1) := by ring
          have hlt : L < b + 1 := Nat.lt_of_mul_lt_mul_left h3
          exact Nat.mul_le_mul_left q (by omega)
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have hb_hi : b ≤ U := by
        have hlt : q * b ≤ q * U := by
          have ht2' : t ≤ U * q := by simpa [pow_one] using ht2
          calc q * b ≤ t := by omega
            _ ≤ U * q := ht2'
            _ = q * U := mul_comm U q
        exact Nat.le_of_mul_le_mul_left hlt (by omega)
      obtain ⟨T1, hT1m, hT1sum⟩ := hcov r hr_lo hr_hi
      obtain ⟨T2, hT2m, hT2sum⟩ := hcov b hb_lo hb_hi
      let T2' := T2.image (· * q)
      have hT1_sub : T1 ⊆ (m * q).properDivisors := Finset.Subset.trans hT1m hsub_m
      have hT2'_sub : T2' ⊆ (m * q).properDivisors := by
        intro y hy
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
        rcases Nat.mem_properDivisors.mp (hT2m hd) with ⟨hdm, hdm_lt⟩
        exact Nat.mem_properDivisors.mpr
          ⟨Nat.mul_dvd_mul_right hdm q, Nat.mul_lt_mul_of_pos_right hdm_lt (by omega)⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy2
        have hdm : d * q ∣ m := (Nat.mem_properDivisors.mp (hT1m hy1)).1
        exact hndvd (dvd_trans ⟨d, mul_comm d q⟩ hdm)
      have hT2'_sum : ∑ y ∈ T2', y = q * b := by
        dsimp only [T2']
        rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h)]
        rw [← Finset.sum_mul, hT2sum, mul_comm]
      refine ⟨T1 ∪ T2', by simpa [pow_one] using Finset.union_subset hT1_sub hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum, hT2'_sum]; omega
  | k + 1, t, ht1, ht2 => by
    have ih := cover_mul_prime_pow_succ hm hq hL hndvd hU_lo hcov k
    have hqpow_pos : 0 < q ^ (k + 1) := pow_pos (by omega) (k + 1)
    have hmq_pos : 0 < m * q ^ (k + 2) := Nat.mul_pos hm (pow_pos (by omega) (k + 2))
    have hsub_m : m.properDivisors ⊆ (m * q ^ (k + 2)).properDivisors :=
      properDivisors_subset_of_dvd hmq_pos ⟨q ^ (k + 2), rfl⟩
    have hsub_prev : (m * q ^ (k + 1)).properDivisors ⊆ (m * q ^ (k + 2)).properDivisors :=
      properDivisors_subset_of_dvd hmq_pos ⟨q, by rw [pow_succ]; ring⟩
    by_cases hle : t ≤ U * q ^ (k + 1)
    · obtain ⟨T, hTm, hTsum⟩ := ih t ht1 hle
      exact ⟨T, Finset.Subset.trans hTm hsub_prev, hTsum⟩
    · set b := (t - L) / q
      set r := L + (t - L) % q
      have hqb_add : q * b + r = t := by
        have h1 := Nat.div_add_mod (t - L) q
        dsimp only [b, r]; omega
      have hr_lo : L ≤ r := Nat.le_add_right L _
      have hr_lt : r < L + q := by
        dsimp only [r]; have := Nat.mod_lt (t - L) (by omega : 0 < q); omega
      have hr_hi : r ≤ U := by
        have : q ≤ q * L := Nat.le_mul_of_pos_right q hL
        omega
      have hb_lo : L ≤ b := by
        have hUq_ge : U ≤ U * q ^ (k + 1) := Nat.le_mul_of_pos_right U hqpow_pos
        have h1 : q * L ≤ t - L := by omega
        have h2 : t - L = q * b + (t - L) % q := by omega
        have h3 : (t - L) % q < q := Nat.mod_lt (t - L) (by omega)
        have h4 : q * L < q * (b + 1) := by
          calc q * L ≤ t - L := h1
            _ = q * b + (t - L) % q := h2
            _ < q * b + q := by omega
            _ = q * (b + 1) := by ring
        have := Nat.lt_of_mul_lt_mul_left h4
        omega
      have hb_hi : b ≤ U * q ^ (k + 1) := by
        have hlt : q * b ≤ q * (U * q ^ (k + 1)) := by
          calc q * b ≤ t := by omega
            _ ≤ U * q ^ (k + 2) := ht2
            _ = q * (U * q ^ (k + 1)) := by rw [pow_succ]; ring
        exact Nat.le_of_mul_le_mul_left hlt (by omega)
      obtain ⟨T1, hT1m, hT1sum⟩ := hcov r hr_lo hr_hi
      obtain ⟨T2, hT2m, hT2sum⟩ := ih b hb_lo hb_hi
      let T2' := T2.image (· * q)
      have hT1_sub : T1 ⊆ (m * q ^ (k + 2)).properDivisors := Finset.Subset.trans hT1m hsub_m
      have hT2'_sub : T2' ⊆ (m * q ^ (k + 2)).properDivisors := by
        intro y hy
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
        rcases Nat.mem_properDivisors.mp (hT2m hd) with ⟨hdm, hdm_lt⟩
        have hmul_eq : m * q ^ (k + 1) * q = m * q ^ (k + 2) := by rw [pow_succ]; ring
        rw [← hmul_eq]
        exact Nat.mem_properDivisors.mpr
          ⟨Nat.mul_dvd_mul_right hdm q, Nat.mul_lt_mul_of_pos_right hdm_lt (by omega)⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy2
        have hdm : d * q ∣ m := (Nat.mem_properDivisors.mp (hT1m hy1)).1
        exact hndvd (dvd_trans ⟨d, mul_comm d q⟩ hdm)
      have hT2'_sum : ∑ y ∈ T2', y = q * b := by
        dsimp only [T2']
        rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h)]
        rw [← Finset.sum_mul, hT2sum, mul_comm]
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum, hT2'_sum]; omega

private lemma cover_mul_prime_pow {m q e L U : ℕ}
    (hm : 0 < m) (hq : 2 ≤ q) (he : 1 ≤ e) (hL : 1 ≤ L) (hndvd : ¬ q ∣ m)
    (hU_lo : L + q * L ≤ U + 1)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ U * q ^ e → ∃ T ⊆ (m * q ^ e).properDivisors, ∑ d ∈ T, d = t := by
  have heq : e = (e - 1) + 1 := by omega
  rw [heq]
  exact cover_mul_prime_pow_succ hm hq hL hndvd hU_lo hcov (e - 1)

private def divList585225Prop : List ℕ :=
  [195075, 117045, 65025, 39015, 34425, 23409, 21675, 13005, 11475, 7803, 7225, 6885, 4335, 3825, 2601, 2295, 2025, 1445, 1377, 1275, 867, 765, 675, 459, 425, 405, 289, 255, 225, 153, 135, 85, 81, 75, 51, 45, 27, 25, 17, 15, 9, 5, 3, 1]

private lemma divList585225Prop_nodup : divList585225Prop.Nodup := by decide +kernel

private lemma divList585225Prop_sub :
    ∀ d ∈ divList585225Prop, d ∈ (585225 : ℕ).properDivisors := by
  intro d hd
  have h : divList585225Prop.all (fun x => decide (x ∣ 585225 ∧ x < 585225)) = true := by decide +kernel
  rw [List.all_eq_true] at h
  exact Nat.mem_properDivisors.mpr (decide_eq_true_eq.mp (h d hd))

private lemma divList585225Prop_cov_3_6 : coversInterval divList585225Prop 3 6 = true := by
  decide +kernel

private lemma divList585225Prop_cov_8_10 : coversInterval divList585225Prop 8 10 = true := by
  decide +kernel

private lemma divList585225Prop_cov_main : coversInterval divList585225Prop 12 566320 = true := by
  decide +kernel

private lemma cov_585225_3_6 :
    ∀ t, 3 ≤ t → t ≤ 6 → ∃ T ⊆ (585225 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  obtain ⟨T, hT, hsum⟩ := finset_cover_of_coversInterval divList585225Prop_nodup divList585225Prop_cov_3_6 t ht1 ht2
  exact ⟨T, fun x hx => divList585225Prop_sub x (List.mem_toFinset.mp (hT hx)), hsum⟩

private lemma cov_585225_8_10 :
    ∀ t, 8 ≤ t → t ≤ 10 → ∃ T ⊆ (585225 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  obtain ⟨T, hT, hsum⟩ := finset_cover_of_coversInterval divList585225Prop_nodup divList585225Prop_cov_8_10 t ht1 ht2
  exact ⟨T, fun x hx => divList585225Prop_sub x (List.mem_toFinset.mp (hT hx)), hsum⟩

private lemma cov_585225_main :
    ∀ t, 12 ≤ t → t ≤ 566320 → ∃ T ⊆ (585225 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  obtain ⟨T, hT, hsum⟩ := finset_cover_of_coversInterval divList585225Prop_nodup divList585225Prop_cov_main t ht1 ht2
  exact ⟨T, fun x hx => divList585225Prop_sub x (List.mem_toFinset.mp (hT hx)), hsum⟩

private lemma not_dvd_mul_pow {q m p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p)
    (hm : ¬ q ∣ m) : ¬ q ∣ m * p ^ e := by
  intro hdvd
  rcases hq.dvd_mul.mp hdvd with h1 | h2
  · exact hm h1
  · exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h2))

private lemma delta_ge12_contradiction
    {e137 p1 p2 p3 p4 a1 a2 a3 a4 n S : ℕ}
    (he137 : 1 ≤ e137)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_139 : 139 ≤ p1) (hp2_149 : 149 ≤ p2) (hp3_151 : 151 ≤ p3) (hp4_157 : 157 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 585225 * 137 ^ e137 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hsig_eq : S = 1151557 * sigmaPE 137 e137 * sigmaPE p1 a1 *
      sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hS_eq : ∑ d ∈ n.divisors, d = S)
    (hweird : n.Weird)
    (hdef7 : 1151557 * sigmaPE 137 e137 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (585225 * 137 ^ e137 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hDelta_ge : 12 ≤ S - 2 * n) : False := by
  set M4 := 585225 * 137 ^ e137
  set M5 := M4 * p1 ^ a1
  set M6 := M5 * p2 ^ a2
  set M7 := M6 * p3 ^ a3
  set U4 := 566320 * 137 ^ e137
  set U5 := U4 * p1 ^ a1
  set U6 := U5 * p2 ^ a2
  set U7 := U6 * p3 ^ a3
  set U8 := U7 * p4 ^ a4
  have hM4_pos : 0 < M4 := mul_pos (by decide) (pow_pos (by decide) _)
  have hM5_pos : 0 < M5 := mul_pos hM4_pos (pow_pos hp1_p.pos _)
  have hM6_pos : 0 < M6 := mul_pos hM5_pos (pow_pos hp2_p.pos _)
  have hM7_pos : 0 < M7 := mul_pos hM6_pos (pow_pos hp3_p.pos _)
  have hn_pos : 0 < n := by rw [hn_eq]; exact mul_pos hM7_pos (pow_pos hp4_p.pos _)
  have h137_pow : 137 ≤ 137 ^ e137 := le_trans (by decide) (Nat.le_self_pow (by omega) 137)
  have hp1_pow : 139 ≤ p1 ^ a1 := le_trans hp1_139 (Nat.le_self_pow (by omega) p1)
  have hp2_pow : 149 ≤ p2 ^ a2 := le_trans hp2_149 (Nat.le_self_pow (by omega) p2)
  have hp3_pow : 151 ≤ p3 ^ a3 := le_trans hp3_151 (Nat.le_self_pow (by omega) p3)
  have hM4_lo : 80175825 ≤ M4 := by
    have := Nat.mul_le_mul_left 585225 h137_pow
    simpa [M4] using this
  have hM5_lo : 11144439675 ≤ M5 := by
    have := Nat.mul_le_mul hM4_lo hp1_pow
    simpa [M5] using this
  have hM6_lo : 1660521511575 ≤ M6 := by
    have := Nat.mul_le_mul hM5_lo hp2_pow
    simpa [M6] using this
  have hM7_lo : 250738748247825 ≤ M7 := by
    have := Nat.mul_le_mul hM6_lo hp3_pow
    simpa [M7] using this
  have hU4_lo : 77585840 ≤ U4 := by
    have := Nat.mul_le_mul_left 566320 h137_pow
    simpa [U4] using this
  have hU5_lo : 10784431760 ≤ U5 := by
    have := Nat.mul_le_mul hU4_lo hp1_pow
    simpa [U5] using this
  have hU6_lo : 1606880332240 ≤ U6 := by
    have := Nat.mul_le_mul hU5_lo hp2_pow
    simpa [U6] using this
  have hU7_lo : 242638930168240 ≤ U7 := by
    have := Nat.mul_le_mul hU6_lo hp3_pow
    simpa [U7] using this
  have hU8_rat : 585225 * U8 = 566320 * n := by
    dsimp only [U8, U7, U6, U5, U4]
    rw [hn_eq]; ring
  have hndvd_585225 : ∀ {q : ℕ}, q.Prime → 20 < q → ¬ q ∣ 585225 := by
    intro q hq hq20 hd
    have hfac : q ∣ 3 ^ 4 * 5 ^ 2 * 17 ^ 2 := by simpa using hd
    rcases hq.dvd_mul.mp hfac with h12 | h3
    · rcases hq.dvd_mul.mp h12 with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h1); omega
      · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h2); omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h3); omega
  have hndvd137 : ¬ 137 ∣ 585225 := hndvd_585225 (by decide) (by decide)
  have hndvd_p1 : ¬ p1 ∣ M4 :=
    not_dvd_mul_pow hp1_p (by decide) (by omega) (hndvd_585225 hp1_p (by omega))
  have hndvd_p2 : ¬ p2 ∣ M5 :=
    not_dvd_mul_pow hp2_p hp1_p (by omega)
      (not_dvd_mul_pow hp2_p (by decide) (by omega) (hndvd_585225 hp2_p (by omega)))
  have hndvd_p3 : ¬ p3 ∣ M6 :=
    not_dvd_mul_pow hp3_p hp2_p (by omega)
      (not_dvd_mul_pow hp3_p hp1_p (by omega)
        (not_dvd_mul_pow hp3_p (by decide) (by omega) (hndvd_585225 hp3_p (by omega))))
  have hndvd_p4 : ¬ p4 ∣ M7 :=
    not_dvd_mul_pow hp4_p hp3_p (by omega)
      (not_dvd_mul_pow hp4_p hp2_p (by omega)
        (not_dvd_mul_pow hp4_p hp1_p (by omega)
          (not_dvd_mul_pow hp4_p (by decide) (by omega) (hndvd_585225 hp4_p (by omega)))))
  have hcov4 : ∀ t, 12 ≤ t → t ≤ U4 → ∃ T ⊆ M4.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow (by decide) (by decide) he137 (by decide) hndvd137 (by decide) cov_585225_main
  have hp1_ub : p1 ≤ 1879 := by
    by_contra hgt; push Not at hgt
    have ha1' : 1880 ≤ p1 ^ a1 := le_trans hgt (Nat.le_self_pow (by omega) p1)
    have ha2' : 1880 ≤ p2 ^ a2 := le_trans (by omega : 1880 ≤ p2) (Nat.le_self_pow (by omega) p2)
    have ha3' : 1880 ≤ p3 ^ a3 := le_trans (by omega : 1880 ≤ p3) (Nat.le_self_pow (by omega) p3)
    have ha4' : 1880 ≤ p4 ^ a4 := le_trans (by omega : 1880 ≤ p4) (Nat.le_self_pow (by omega) p4)
    have hprod : 80175825 * 1880 * 1880 * 1880 * 1880 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM4_lo ha1') ha2') ha3') ha4'
    have hlim : LIMIT ≤ 80175825 * 1880 * 1880 * 1880 * 1880 := by norm_num [LIMIT]
    exact not_le_of_gt hn_lt (le_trans hlim hprod)
  have hcov5 : ∀ t, 12 ≤ t → t ≤ U5 → ∃ T ⊆ M5.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow hM4_pos (by omega) ha1 (by decide) hndvd_p1 (by omega) hcov4
  have hp2_ub : p2 ≤ 4476 := by
    by_contra hgt; push Not at hgt
    have ha2' : 4477 ≤ p2 ^ a2 := le_trans hgt (Nat.le_self_pow (by omega) p2)
    have ha3' : 4477 ≤ p3 ^ a3 := le_trans (by omega : 4477 ≤ p3) (Nat.le_self_pow (by omega) p3)
    have ha4' : 4477 ≤ p4 ^ a4 := le_trans (by omega : 4477 ≤ p4) (Nat.le_self_pow (by omega) p4)
    have hprod : 11144439675 * 4477 * 4477 * 4477 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_lo ha2') ha3') ha4'
    have hlim : LIMIT ≤ 11144439675 * 4477 * 4477 * 4477 := by norm_num [LIMIT]
    exact not_le_of_gt hn_lt (le_trans hlim hprod)
  have hcov6 : ∀ t, 12 ≤ t → t ≤ U6 → ∃ T ⊆ M6.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow hM5_pos (by omega) ha2 (by decide) hndvd_p2 (by omega) hcov5
  have hp3_ub : p3 ≤ 24540 := by
    by_contra hgt; push Not at hgt
    have ha3' : 24541 ≤ p3 ^ a3 := le_trans hgt (Nat.le_self_pow (by omega) p3)
    have ha4' : 24541 ≤ p4 ^ a4 := le_trans (by omega : 24541 ≤ p4) (Nat.le_self_pow (by omega) p4)
    have hprod : 1660521511575 * 24541 * 24541 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul hM6_lo ha3') ha4'
    have hlim : LIMIT ≤ 1660521511575 * 24541 * 24541 := by norm_num [LIMIT]
    exact not_le_of_gt hn_lt (le_trans hlim hprod)
  have hcov7 : ∀ t, 12 ≤ t → t ≤ U7 → ∃ T ⊆ M7.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow hM6_pos (by omega) ha3 (by decide) hndvd_p3 (by omega) hcov6
  have hp4_ub : p4 ≤ 3988214 := by
    by_contra hgt; push Not at hgt
    have ha4' : 3988215 ≤ p4 ^ a4 := le_trans hgt (Nat.le_self_pow (by omega) p4)
    have hprod : 250738748247825 * 3988215 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul hM7_lo ha4'
    have hlim : LIMIT ≤ 250738748247825 * 3988215 := by norm_num [LIMIT]
    exact not_le_of_gt hn_lt (le_trans hlim hprod)
  have hcov8 : ∀ t, 12 ≤ t → t ≤ U8 → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
    rw [hn_eq]
    exact cover_mul_prime_pow hM7_pos (by omega) ha4 (by decide) hndvd_p4 (by omega) hcov7
  have hDelta_lt : 78 * (S - 2 * n) < n := by
    have hsp4 : sigmaPE p4 a4 * 156 < p4 ^ a4 * 157 := sigmaPE_lt_inf_ge p4 157 (by decide) hp4_157 a4
    have hS156 : S * 156 < 314 * n := by
      rw [hsig_eq, hn_eq]
      set S7 := 1151557 * sigmaPE 137 e137 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
      calc S7 * sigmaPE p4 a4 * 156 = S7 * (sigmaPE p4 a4 * 156) := by ring
        _ ≤ S7 * (p4 ^ a4 * 157) := Nat.mul_le_mul_left _ (le_of_lt hsp4)
        _ = S7 * 157 * p4 ^ a4 := by ring
        _ < (2 * M7) * 157 * p4 ^ a4 := by
            have h1 : S7 * 157 < 2 * M7 * 157 := Nat.mul_lt_mul_of_pos_right hdef7 (by decide)
            exact Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp4_p.pos _)
        _ = 314 * (M7 * p4 ^ a4) := by ring
    omega
  have hDelta_le_U8 : S - 2 * n ≤ U8 := by omega
  obtain ⟨T, hTsub, hTsum⟩ := hcov8 (S - 2 * n) hDelta_ge hDelta_le_U8
  have hAb : 2 * n < ∑ d ∈ n.divisors, d := by
    have h1 := hweird.1
    unfold Nat.Abundant at h1
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      have hh : ∑ d ∈ n.divisors, d = ∑ d ∈ insert n n.properDivisors, d := by
        rw [Nat.insert_self_properDivisors hn_pos.ne']
      rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb hTsub (by rw [hS_eq]; exact hTsum))

/- ### Part 3: Even-excess proof and reduction to Delta = 2 -/

private lemma two_le_of_pos_even {e : ℕ} (h1 : 1 ≤ e) (h2 : e % 2 = 0) : 2 ≤ e := by omega

private lemma even_exp_of_not_two_dvd {p e : ℕ} (ho : Odd p) (hnd : ¬ 2 ∣ sigmaPE p e) :
    e % 2 = 0 :=
  (Nat.mod_two_eq_zero_or_one e).resolve_right fun h => hnd (even_sigmaPE_of_odd_exp ho h)

private lemma two_dvd_S
    {e137 p1 p2 p3 p4 a1 a2 a3 a4 n S : ℕ}
    (he137 : 1 ≤ e137)
    (hp1_139 : 139 ≤ p1) (hp2_149 : 149 ≤ p2) (hp3_151 : 151 ≤ p3) (hp4_157 : 157 ≤ p4)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3) (ho4 : Odd p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 585225 * 137 ^ e137 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hsig_eq : S = 1151557 * sigmaPE 137 e137 * sigmaPE p1 a1 *
      sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    2 ∣ S := by
  by_contra hndvd
  have hno : ∀ a b : ℕ, ¬ 2 ∣ a * b → ¬ 2 ∣ a ∧ ¬ 2 ∣ b := fun a b h =>
    ⟨fun ha => h (dvd_mul_of_dvd_left ha b), fun hb => h (dvd_mul_of_dvd_right hb a)⟩
  rw [hsig_eq] at hndvd
  obtain ⟨h5, hp4_nd⟩ := hno _ _ hndvd
  obtain ⟨h4, hp3_nd⟩ := hno _ _ h5
  obtain ⟨h3, hp2_nd⟩ := hno _ _ h4
  obtain ⟨h2, hp1_nd⟩ := hno _ _ h3
  obtain ⟨_, h137_nd⟩ := hno _ _ h2
  have he137_ev : e137 % 2 = 0 := even_exp_of_not_two_dvd ⟨68, by norm_num⟩ h137_nd
  have ha1_ev : a1 % 2 = 0 := even_exp_of_not_two_dvd ho1 hp1_nd
  have ha2_ev : a2 % 2 = 0 := even_exp_of_not_two_dvd ho2 hp2_nd
  have ha3_ev : a3 % 2 = 0 := even_exp_of_not_two_dvd ho3 hp3_nd
  have ha4_ev : a4 % 2 = 0 := even_exp_of_not_two_dvd ho4 hp4_nd
  have hge137 : 137 ^ 2 ≤ 137 ^ e137 :=
    Nat.pow_le_pow_right (by norm_num) (two_le_of_pos_even he137 he137_ev)
  have hgep1 : 139 ^ 2 ≤ p1 ^ a1 :=
    le_trans (Nat.pow_le_pow_left hp1_139 2)
      (Nat.pow_le_pow_right (le_trans (by norm_num : 1 ≤ 139) hp1_139) (two_le_of_pos_even ha1 ha1_ev))
  have hgep2 : 149 ^ 2 ≤ p2 ^ a2 :=
    le_trans (Nat.pow_le_pow_left hp2_149 2)
      (Nat.pow_le_pow_right (le_trans (by norm_num : 1 ≤ 149) hp2_149) (two_le_of_pos_even ha2 ha2_ev))
  have hgep3 : 151 ^ 2 ≤ p3 ^ a3 :=
    le_trans (Nat.pow_le_pow_left hp3_151 2)
      (Nat.pow_le_pow_right (le_trans (by norm_num : 1 ≤ 151) hp3_151) (two_le_of_pos_even ha3 ha3_ev))
  have hgep4 : 157 ^ 2 ≤ p4 ^ a4 :=
    le_trans (Nat.pow_le_pow_left hp4_157 2)
      (Nat.pow_le_pow_right (le_trans (by norm_num : 1 ≤ 157) hp4_157) (two_le_of_pos_even ha4 ha4_ev))
  have hprod : 585225 * 137 ^ 2 * 139 ^ 2 * 149 ^ 2 * 151 ^ 2 * 157 ^ 2 ≤ n := by
    rw [hn_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 585225 hge137) hgep1) hgep2) hgep3) hgep4
  have hbig : LIMIT ≤ 585225 * 137 ^ 2 * 139 ^ 2 * 149 ^ 2 * 151 ^ 2 * 157 ^ 2 := by norm_num [LIMIT]
  exact not_le_of_gt hn_lt (le_trans hbig hprod)

private lemma delta_eq_2
    {e137 p1 p2 p3 p4 a1 a2 a3 a4 n S : ℕ}
    (he137 : 1 ≤ e137)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3) (ho4 : Odd p4)
    (hp1_139 : 139 ≤ p1) (hp2_149 : 149 ≤ p2) (hp3_151 : 151 ≤ p3) (hp4_157 : 157 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 585225 * 137 ^ e137 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hsig_eq : S = 1151557 * sigmaPE 137 e137 * sigmaPE p1 a1 *
      sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hS_eq : ∑ d ∈ n.divisors, d = S)
    (hweird : n.Weird)
    (hdef7 : 1151557 * sigmaPE 137 e137 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (585225 * 137 ^ e137 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) :
    S - 2 * n = 2 := by
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by decide)
      (pow_pos (by decide) _)) (pow_pos hp1_p.pos _))
      (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _)) (pow_pos hp4_p.pos _)
  have hAb : 2 * n < ∑ d ∈ n.divisors, d := by
    have h1 := hweird.1
    unfold Nat.Abundant at h1
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      have hh : ∑ d ∈ n.divisors, d = ∑ d ∈ insert n n.properDivisors, d := by
        rw [Nat.insert_self_properDivisors hn_pos.ne']
      rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  have h2S : 2 ∣ S := two_dvd_S he137 hp1_139 hp2_149 hp3_151 hp4_157 ho1 ho2 ho3 ho4
    ha1 ha2 ha3 ha4 hn_lt hn_eq hsig_eq
  have hDelta_even : (S - 2 * n) % 2 = 0 := by rcases h2S with ⟨k, rfl⟩; omega
  have hDelta_pos : 0 < S - 2 * n := by omega
  have hDelta_lt12 : S - 2 * n < 12 := by
    by_contra hge; push Not at hge
    exact delta_ge12_contradiction he137 hp1_p hp2_p hp3_p hp4_p hp1_139 hp2_149 hp3_151 hp4_157
      hp12 hp23 hp34 ha1 ha2 ha3 ha4 hn_lt hn_eq hsig_eq hS_eq hweird hdef7 hge
  have h585225_dvd : 585225 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl 585225) _) _) _) _) _
  have hsub585225 : (585225 : ℕ).properDivisors ⊆ n.properDivisors :=
    properDivisors_subset_of_dvd hn_pos h585225_dvd
  have hnot_3_6 : ¬ (3 ≤ S - 2 * n ∧ S - 2 * n ≤ 6) := by
    rintro ⟨hlo, hhi⟩
    obtain ⟨T, hTsub, hTsum⟩ := cov_585225_3_6 (S - 2 * n) hlo hhi
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb (Finset.Subset.trans hTsub hsub585225)
      (by rw [hS_eq]; exact hTsum))
  have hnot_8_10 : ¬ (8 ≤ S - 2 * n ∧ S - 2 * n ≤ 10) := by
    rintro ⟨hlo, hhi⟩
    obtain ⟨T, hTsub, hTsum⟩ := cov_585225_8_10 (S - 2 * n) hlo hhi
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb (Finset.Subset.trans hTsub hsub585225)
      (by rw [hS_eq]; exact hTsum))
  omega

/- ### Part 4: Algebraic kill of raised exponents and kernel-certified elimination of Delta = 2 -/

private def M4C : ℕ := 10984088025
private def S4C : ℕ := 21772488199

private def okCand (x : ℕ) : Bool :=
  (x % 30 == 1 || x % 30 == 7 || x % 30 == 13) &&
  x % 7 != 0 && x % 11 != 0 && x % 13 != 0 && x % 17 != 0 &&
  x % 19 != 0 && x % 23 != 0 && x % 29 != 0 && x % 31 != 0 &&
  (x + 1) % 17 != 0 && (x + 1) % 137 != 0

private def nextM30 (x : ℕ) : ℕ :=
  let r := x % 30
  if r == 1 || r == 7 then x + 6 else x + 18

private def alignM30 (x : ℕ) : ℕ :=
  let r := x % 30
  if r ≤ 1 then x + (1 - r)
  else if r ≤ 7 then x + (7 - r)
  else if r ≤ 13 then x + (13 - r)
  else x + (31 - r)

private def checkP3Loop (M6 S6 p3hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p3 =>
    if p3hi < p3 then true
    else
      let ok :=
        if !okCand p3 then true
        else
          let M7 := M6 * p3
          let S7 := S6 * (p3 + 1)
          if 2 * M7 ≤ S7 then true
          else
            let D7 := 2 * M7 - S7
            if S7 ≤ D7 * (p3 + 6) + 1 then true
            else (S7 - 2) % D7 != 0
      ok && checkP3Loop M6 S6 p3hi fuel (nextM30 p3)

private def checkP2Loop (M5 S5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p2 =>
    if LIMIT ≤ M5 * p2 * (p2 + 6) * (p2 + 12) then true
    else if S5 * (p2 + 1) * (p2 + 7) * (p2 + 13) ≤ 2 * M5 * p2 * (p2 + 6) * (p2 + 12) then true
    else
      let ok :=
        if !okCand p2 then true
        else
          let M6 := M5 * p2
          let S6 := S5 * (p2 + 1)
          if 2 * M6 ≤ S6 then true
          else
            let D6 := 2 * M6 - S6
            let lo := alignM30 (max (nextM30 p2) (S6 / D6 + 1))
            let p3hi := min (Nat.sqrt (LIMIT / M6)) ((2 * S6) / D6 + 6)
            let guard :=
              LIMIT ≤ M6 * (p3hi + 1) * (p3hi + 7) ||
              S6 * (p3hi + 2) * (p3hi + 8) ≤ 2 * M6 * (p3hi + 1) * (p3hi + 7)
            guard && checkP3Loop M6 S6 p3hi 80 lo
      ok && checkP2Loop M5 S5 fuel (nextM30 p2)

private def checkP1Shard (hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p1 =>
    if hi < p1 then true
    else if LIMIT ≤ M4C * p1 * (p1 + 6) * (p1 + 12) * (p1 + 18) then true
    else if S4C * (p1 + 1) * (p1 + 7) * (p1 + 13) * (p1 + 19) ≤ 2 * M4C * p1 * (p1 + 6) * (p1 + 12) * (p1 + 18) then true
    else
      let ok :=
        if !okCand p1 then true
        else
          let M5 := M4C * p1
          let S5 := S4C * (p1 + 1)
          if 2 * M5 ≤ S5 then true
          else checkP2Loop M5 S5 80 (nextM30 p1)
      ok && checkP1Shard hi fuel (nextM30 p1)

private lemma ok_all : checkP1Shard 500 50 151 = true := by decide +kernel

private def GoodM30 (x : ℕ) : Prop := x % 30 = 1 ∨ x % 30 = 7 ∨ x % 30 = 13

private lemma nextM30_good {x : ℕ} (hx : GoodM30 x) : GoodM30 (nextM30 x) := by
  unfold nextM30 GoodM30 at *
  rcases hx with h | h | h <;> simp [h] <;> omega

private lemma nextM30_le_of_lt {x y : ℕ} (hx : GoodM30 x) (hy : GoodM30 y) (hlt : x < y) :
    nextM30 x ≤ y := by
  unfold nextM30 GoodM30 at *
  rcases hx with h1 | h1 | h1 <;> rcases hy with h2 | h2 | h2 <;> simp [h1] <;> omega

private lemma add6_le_of_lt_good {x y : ℕ} (hx : GoodM30 x) (hy : GoodM30 y) (hlt : x < y) :
    x + 6 ≤ y := by
  have h := nextM30_le_of_lt hx hy hlt
  unfold nextM30 at h; dsimp only at h
  split_ifs at h <;> omega

private lemma alignM30_spec {x y : ℕ} (hxy : x ≤ y) (hy : GoodM30 y) :
    alignM30 x ≤ y ∧ GoodM30 (alignM30 x) := by
  unfold alignM30 GoodM30 at *; dsimp only
  rcases hy with h | h | h <;> split_ifs <;> omega

private lemma p3_abundancy_stop_a1 {M6 S6 lo p3 p4 : ℕ}
    (hlo : 1 ≤ lo) (hlo_p3 : lo ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hstop : S6 * (lo + 1) * (lo + 7) ≤ 2 * M6 * lo * (lo + 6)) :
    S6 * (p3 + 1) * (p4 + 1) ≤ 2 * M6 * p3 * p4 := by
  have h1 : (p3 + 1) * lo ≤ p3 * (lo + 1) := succ_mul_le_of_le hlo_p3
  have h2 : (p4 + 1) * (lo + 6) ≤ p4 * (lo + 7) := succ_mul_le_of_le (by omega)
  have h12 : (p3 + 1) * (p4 + 1) * (lo * (lo + 6)) ≤ p3 * p4 * ((lo + 1) * (lo + 7)) := by
    calc (p3 + 1) * (p4 + 1) * (lo * (lo + 6))
        = ((p3 + 1) * lo) * ((p4 + 1) * (lo + 6)) := by ring
      _ ≤ (p3 * (lo + 1)) * (p4 * (lo + 7)) := Nat.mul_le_mul h1 h2
      _ = p3 * p4 * ((lo + 1) * (lo + 7)) := by ring
  have hmul : (S6 * (p3 + 1) * (p4 + 1)) * (lo * (lo + 6)) ≤
      (2 * M6 * p3 * p4) * (lo * (lo + 6)) := by
    calc (S6 * (p3 + 1) * (p4 + 1)) * (lo * (lo + 6))
        = S6 * ((p3 + 1) * (p4 + 1) * (lo * (lo + 6))) := by ring
      _ ≤ S6 * (p3 * p4 * ((lo + 1) * (lo + 7))) := Nat.mul_le_mul_left S6 h12
      _ = (S6 * (lo + 1) * (lo + 7)) * (p3 * p4) := by ring
      _ ≤ (2 * M6 * lo * (lo + 6)) * (p3 * p4) := Nat.mul_le_mul_right _ hstop
      _ = (2 * M6 * p3 * p4) * (lo * (lo + 6)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (mul_pos (by omega) (by omega))

private lemma p2_abundancy_stop_a1 {M5 S5 lo p2 p3 p4 : ℕ}
    (hlo : 1 ≤ lo) (hlo_p2 : lo ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hstop : S5 * (lo + 1) * (lo + 7) * (lo + 13) ≤ 2 * M5 * lo * (lo + 6) * (lo + 12)) :
    S5 * (p2 + 1) * (p3 + 1) * (p4 + 1) ≤ 2 * M5 * p2 * p3 * p4 := by
  have h1 : (p2 + 1) * lo ≤ p2 * (lo + 1) := succ_mul_le_of_le hlo_p2
  have h2 : (p3 + 1) * (lo + 6) ≤ p3 * (lo + 7) := succ_mul_le_of_le (by omega)
  have h3 : (p4 + 1) * (lo + 12) ≤ p4 * (lo + 13) := succ_mul_le_of_le (by omega)
  have h123 : (p2 + 1) * (p3 + 1) * (p4 + 1) * (lo * (lo + 6) * (lo + 12)) ≤
      p2 * p3 * p4 * ((lo + 1) * (lo + 7) * (lo + 13)) := by
    calc (p2 + 1) * (p3 + 1) * (p4 + 1) * (lo * (lo + 6) * (lo + 12))
        = ((p2 + 1) * lo) * ((p3 + 1) * (lo + 6)) * ((p4 + 1) * (lo + 12)) := by ring
      _ ≤ (p2 * (lo + 1)) * (p3 * (lo + 7)) * (p4 * (lo + 13)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = p2 * p3 * p4 * ((lo + 1) * (lo + 7) * (lo + 13)) := by ring
  have hmul : (S5 * (p2 + 1) * (p3 + 1) * (p4 + 1)) * (lo * (lo + 6) * (lo + 12)) ≤
      (2 * M5 * p2 * p3 * p4) * (lo * (lo + 6) * (lo + 12)) := by
    calc (S5 * (p2 + 1) * (p3 + 1) * (p4 + 1)) * (lo * (lo + 6) * (lo + 12))
        = S5 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (lo * (lo + 6) * (lo + 12))) := by ring
      _ ≤ S5 * (p2 * p3 * p4 * ((lo + 1) * (lo + 7) * (lo + 13))) := Nat.mul_le_mul_left S5 h123
      _ = (S5 * (lo + 1) * (lo + 7) * (lo + 13)) * (p2 * p3 * p4) := by ring
      _ ≤ (2 * M5 * lo * (lo + 6) * (lo + 12)) * (p2 * p3 * p4) := Nat.mul_le_mul_right _ hstop
      _ = (2 * M5 * p2 * p3 * p4) * (lo * (lo + 6) * (lo + 12)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (mul_pos (mul_pos (by omega) (by omega)) (by omega))

private lemma p1_abundancy_stop_a1 {M4 S4 lo p1 p2 p3 p4 : ℕ}
    (hlo : 1 ≤ lo) (hlo_p1 : lo ≤ p1) (hp12 : p1 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hstop : S4 * (lo + 1) * (lo + 7) * (lo + 13) * (lo + 19) ≤
      2 * M4 * lo * (lo + 6) * (lo + 12) * (lo + 18)) :
    S4 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) ≤ 2 * M4 * p1 * p2 * p3 * p4 := by
  have h1 : (p1 + 1) * lo ≤ p1 * (lo + 1) := succ_mul_le_of_le hlo_p1
  have h2 : (p2 + 1) * (lo + 6) ≤ p2 * (lo + 7) := succ_mul_le_of_le (by omega)
  have h3 : (p3 + 1) * (lo + 12) ≤ p3 * (lo + 13) := succ_mul_le_of_le (by omega)
  have h4 : (p4 + 1) * (lo + 18) ≤ p4 * (lo + 19) := succ_mul_le_of_le (by omega)
  have h1234 : (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (lo * (lo + 6) * (lo + 12) * (lo + 18)) ≤
      p1 * p2 * p3 * p4 * ((lo + 1) * (lo + 7) * (lo + 13) * (lo + 19)) := by
    calc (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (lo * (lo + 6) * (lo + 12) * (lo + 18))
        = ((p1 + 1) * lo) * ((p2 + 1) * (lo + 6)) * ((p3 + 1) * (lo + 12)) * ((p4 + 1) * (lo + 18)) := by ring
      _ ≤ (p1 * (lo + 1)) * (p2 * (lo + 7)) * (p3 * (lo + 13)) * (p4 * (lo + 19)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      _ = p1 * p2 * p3 * p4 * ((lo + 1) * (lo + 7) * (lo + 13) * (lo + 19)) := by ring
  have hmul : (S4 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) * (lo * (lo + 6) * (lo + 12) * (lo + 18)) ≤
      (2 * M4 * p1 * p2 * p3 * p4) * (lo * (lo + 6) * (lo + 12) * (lo + 18)) := by
    calc (S4 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) * (lo * (lo + 6) * (lo + 12) * (lo + 18))
        = S4 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (lo * (lo + 6) * (lo + 12) * (lo + 18))) := by ring
      _ ≤ S4 * (p1 * p2 * p3 * p4 * ((lo + 1) * (lo + 7) * (lo + 13) * (lo + 19))) :=
          Nat.mul_le_mul_left S4 h1234
      _ = (S4 * (lo + 1) * (lo + 7) * (lo + 13) * (lo + 19)) * (p1 * p2 * p3 * p4) := by ring
      _ ≤ (2 * M4 * lo * (lo + 6) * (lo + 12) * (lo + 18)) * (p1 * p2 * p3 * p4) :=
          Nat.mul_le_mul_right _ hstop
      _ = (2 * M4 * p1 * p2 * p3 * p4) * (lo * (lo + 6) * (lo + 12) * (lo + 18)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (mul_pos (mul_pos (mul_pos (by omega) (by omega)) (by omega)) (by omega))

private lemma goodM30_of_prime {p : ℕ} (hp : p.Prime) (hp10 : 10 < p)
    (h3p : ¬ 3 ∣ p + 1) (h5p : ¬ 5 ∣ p + 1) : GoodM30 p := by
  have h2 : p % 2 ≠ 0 := prime_mod_ne_zero_of_lt hp (by decide) (by omega)
  have h3 : p % 3 ≠ 0 := prime_mod_ne_zero_of_lt hp (by decide) (by omega)
  have h5 : p % 5 ≠ 0 := prime_mod_ne_zero_of_lt hp (by decide) (by omega)
  have h3' : (p + 1) % 3 ≠ 0 := fun h => h3p (Nat.dvd_of_mod_eq_zero h)
  have h5' : (p + 1) % 5 ≠ 0 := fun h => h5p (Nat.dvd_of_mod_eq_zero h)
  have hdiv : 30 * (p / 30) + p % 30 = p := Nat.div_add_mod p 30
  have hr : p % 30 < 30 := Nat.mod_lt p (by decide)
  unfold GoodM30
  generalize p % 30 = r at hdiv hr ⊢
  interval_cases r <;> simp <;> omega

private lemma okCand_of_prime {p : ℕ} (hp : p.Prime) (hp139 : 139 ≤ p)
    (hgood : GoodM30 p) (h17 : (p + 1) % 17 ≠ 0) (h137 : (p + 1) % 137 ≠ 0) :
    okCand p = true := by
  unfold okCand
  have hm30 : (p % 30 == 1 || p % 30 == 7 || p % 30 == 13) = true := by
    rcases hgood with h | h | h <;> simp [h]
  have hq : ∀ q, 1 < q → q < p → (p % q != 0) = true := fun q h1 h2 =>
    bne_iff_ne.mpr (prime_mod_ne_zero_of_lt hp h1 h2)
  simp only [hm30, hq 7 (by decide) (by omega), hq 11 (by decide) (by omega),
    hq 13 (by decide) (by omega), hq 17 (by decide) (by omega), hq 19 (by decide) (by omega),
    hq 23 (by decide) (by omega), hq 29 (by decide) (by omega), hq 31 (by decide) (by omega),
    bne_iff_ne.mpr h17, bne_iff_ne.mpr h137, Bool.and_self]

private lemma nextM30_pos (x : ℕ) : 1 ≤ nextM30 x := by
  unfold nextM30; dsimp only; split_ifs <;> omega

private lemma checkP3Loop_sound {M6 S6 p3 p4 p3hi : ℕ}
    (hp3_le_hi : p3 ≤ p3hi)
    (hp3_good : GoodM30 p3) (hp3_ok : okCand p3 = true)
    (hp34 : p3 + 6 ≤ p4)
    (hS7_lt : S6 * (p3 + 1) < 2 * (M6 * p3))
    (hEq : S6 * (p3 + 1) * (p4 + 1) = 2 * (M6 * p3) * p4 + 2) :
    ∀ (fuel lo : ℕ), lo ≤ p3 → GoodM30 lo →
      checkP3Loop M6 S6 p3hi fuel lo = true → False
  | 0, _, _, _, hok => by simp [checkP3Loop] at hok
  | fuel + 1, lo, hlo_le, hlo_good, hok => by
    unfold checkP3Loop at hok
    have hnot_gt : ¬ (p3hi < lo) := by omega
    simp only [hnot_gt, ↓reduceIte, Bool.and_eq_true] at hok
    by_cases heq : lo = p3
    · subst heq
      have hok1 := hok.1
      simp only [hp3_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
      have hc1 : ¬ (2 * (M6 * lo) ≤ S6 * (lo + 1)) := by omega
      simp only [hc1, ↓reduceIte] at hok1
      set M7 := M6 * lo
      set S7 := S6 * (lo + 1)
      set D7 := 2 * M7 - S7
      have hD7_eq : D7 * p4 + 2 = S7 := by
        have h1 : S7 * p4 + D7 * p4 = 2 * M7 * p4 := by
          rw [← add_mul]; congr 1; omega
        have h2 : S7 * p4 + S7 = 2 * M7 * p4 + 2 := by
          calc S7 * p4 + S7 = S7 * (p4 + 1) := by ring
            _ = 2 * M7 * p4 + 2 := hEq
        omega
      have hS7_gt : D7 * (lo + 6) + 1 < S7 := by
        have h1 : D7 * (lo + 6) ≤ D7 * p4 := Nat.mul_le_mul_left D7 hp34
        omega
      have hc2 : ¬ (S7 ≤ D7 * (lo + 6) + 1) := by omega
      simp only [hc2, ↓reduceIte, bne_iff_ne] at hok1
      exact hok1 (Nat.mod_eq_zero_of_dvd ⟨p4, by omega⟩)
    · exact checkP3Loop_sound hp3_le_hi hp3_good hp3_ok hp34 hS7_lt hEq
        fuel (nextM30 lo) (nextM30_le_of_lt hlo_good hp3_good (by omega))
        (nextM30_good hlo_good) hok.2

private lemma checkP2Loop_sound {M5 S5 p2 p3 p4 : ℕ}
    (hp2_good : GoodM30 p2) (hp3_good : GoodM30 p3)
    (hp2_ok : okCand p2 = true) (hp3_ok : okCand p3 = true)
    (hp23_lt : p2 < p3) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hS7_lt : S5 * (p2 + 1) * (p3 + 1) < 2 * (M5 * p2 * p3))
    (hn_lt : M5 * p2 * p3 * p4 < LIMIT)
    (hEq : S5 * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (M5 * p2 * p3) * p4 + 2) :
    ∀ (fuel lo : ℕ), 1 ≤ lo → lo ≤ p2 → GoodM30 lo →
      checkP2Loop M5 S5 fuel lo = true → False
  | 0, _, _, _, _, hok => by simp [checkP2Loop] at hok
  | fuel + 1, lo, hlo1, hlo_le, hlo_good, hok => by
    unfold checkP2Loop at hok
    have hnot_lim : ¬ (LIMIT ≤ M5 * lo * (lo + 6) * (lo + 12)) := by
      intro hlim
      have h1 : M5 * lo * (lo + 6) * (lo + 12) ≤ M5 * p2 * p3 * p4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M5 hlo_le) (by omega)) (by omega)
      omega
    have hnot_stop : ¬ (S5 * (lo + 1) * (lo + 7) * (lo + 13) ≤ 2 * M5 * lo * (lo + 6) * (lo + 12)) := by
      intro hstop
      have hab := p2_abundancy_stop_a1 hlo1 hlo_le hp23 hp34 hstop
      have hassoc : 2 * (M5 * p2 * p3) * p4 = 2 * M5 * p2 * p3 * p4 := by ring
      linarith only [hab, hEq, hassoc]
    simp only [hnot_lim, hnot_stop, ↓reduceIte, Bool.and_eq_true] at hok
    by_cases heq : lo = p2
    · subst heq
      have hok1 := hok.1
      simp only [hp2_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
      set M6 := M5 * lo
      set S6 := S5 * (lo + 1)
      have hS6_lt : S6 < 2 * M6 := deficient_mul_left_a1 hS7_lt
      have hc1 : ¬ (2 * M6 ≤ S6) := by omega
      simp only [hc1, ↓reduceIte, Bool.and_eq_true] at hok1
      set D6 := 2 * M6 - S6
      set p3lo := alignM30 (max (nextM30 lo) (S6 / D6 + 1))
      set p3hi := min (Nat.sqrt (LIMIT / M6)) ((2 * S6) / D6 + 6)
      have hp3_ge_div : S6 / D6 + 1 ≤ p3 := by
        have hSD : S6 < D6 * p3 := by
          have h1 : S6 * p3 + D6 * p3 = 2 * M6 * p3 := by rw [← add_mul]; congr 1; omega
          have h2 : S6 * p3 + S6 < 2 * M6 * p3 := by
            calc S6 * p3 + S6 = S6 * (p3 + 1) := by ring
              _ < 2 * (M6 * p3) := hS7_lt
              _ = 2 * M6 * p3 := by ring
          omega
        have hdiv : D6 * (S6 / D6) ≤ S6 := Nat.mul_div_le S6 D6
        have hlt : S6 / D6 < p3 := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hdiv hSD)
        omega
      have hlo_spec := alignM30_spec (max_le (nextM30_le_of_lt hlo_good hp3_good hp23_lt) hp3_ge_div) hp3_good
      have hp3_le_hi : p3 ≤ p3hi := by
        by_contra hgt; push Not at hgt
        have hg := hok1.1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hg
        rcases hg with hlim' | hstop'
        · have h1 : M6 * (p3hi + 1) * (p3hi + 7) ≤ M6 * p3 * p4 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left M6 hgt) (by omega)
          omega
        · have hab := p3_abundancy_stop_a1 (M6 := M6) (S6 := S6) (lo := p3hi + 1)
            (Nat.succ_pos p3hi) hgt hp34 (by simpa [show p3hi + 1 + 1 = p3hi + 2 by omega,
              show p3hi + 1 + 6 = p3hi + 7 by omega, show p3hi + 1 + 7 = p3hi + 8 by omega] using hstop')
          have hassoc : 2 * (M6 * p3) * p4 = 2 * M6 * p3 * p4 := by ring
          linarith only [hab, hEq, hassoc]
      exact checkP3Loop_sound hp3_le_hi hp3_good hp3_ok hp34 hS7_lt hEq
        80 p3lo hlo_spec.1 hlo_spec.2 hok1.2
    · exact checkP2Loop_sound hp2_good hp3_good hp2_ok hp3_ok hp23_lt hp23 hp34
        hS7_lt hn_lt hEq fuel (nextM30 lo) (nextM30_pos lo)
        (nextM30_le_of_lt hlo_good hp2_good (by omega)) (nextM30_good hlo_good) hok.2

private lemma checkP1Shard_sound {p1 p2 p3 p4 hi : ℕ}
    (hp1_le_hi : p1 ≤ hi)
    (hp1_good : GoodM30 p1) (hp2_good : GoodM30 p2) (hp3_good : GoodM30 p3)
    (hp1_ok : okCand p1 = true) (hp2_ok : okCand p2 = true) (hp3_ok : okCand p3 = true)
    (hp12_lt : p1 < p2) (hp23_lt : p2 < p3)
    (hp12 : p1 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hS7_lt : S4C * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (M4C * p1 * p2 * p3))
    (hn_lt : M4C * p1 * p2 * p3 * p4 < LIMIT)
    (hEq : S4C * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (M4C * p1 * p2 * p3) * p4 + 2) :
    ∀ (fuel lo : ℕ), 1 ≤ lo → lo ≤ p1 → GoodM30 lo →
      checkP1Shard hi fuel lo = true → False
  | 0, _, _, _, _, hok => by simp [checkP1Shard] at hok
  | fuel + 1, lo, hlo1, hlo_le, hlo_good, hok => by
    unfold checkP1Shard at hok
    have hnot_gt : ¬ (hi < lo) := by omega
    have hnot_lim : ¬ (LIMIT ≤ M4C * lo * (lo + 6) * (lo + 12) * (lo + 18)) := by
      intro hlim
      have h1 : M4C * lo * (lo + 6) * (lo + 12) * (lo + 18) ≤ M4C * p1 * p2 * p3 * p4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M4C hlo_le) (by omega)) (by omega)) (by omega)
      omega
    have hnot_stop : ¬ (S4C * (lo + 1) * (lo + 7) * (lo + 13) * (lo + 19) ≤
        2 * M4C * lo * (lo + 6) * (lo + 12) * (lo + 18)) := by
      intro hstop
      have hab := p1_abundancy_stop_a1 hlo1 hlo_le hp12 hp23 hp34 hstop
      have hassoc : 2 * (M4C * p1 * p2 * p3) * p4 = 2 * M4C * p1 * p2 * p3 * p4 := by ring
      linarith only [hab, hEq, hassoc]
    simp only [hnot_gt, hnot_lim, hnot_stop, ↓reduceIte, Bool.and_eq_true] at hok
    by_cases heq : lo = p1
    · subst heq
      have hok1 := hok.1
      simp only [hp1_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok1
      set M5 := M4C * lo
      set S5 := S4C * (lo + 1)
      have hS6_lt : S5 * (p2 + 1) < 2 * (M5 * p2) := deficient_mul_left_a1 hS7_lt
      have hS5_lt : S5 < 2 * M5 := deficient_mul_left_a1 hS6_lt
      have hc1 : ¬ (2 * M5 ≤ S5) := by omega
      simp only [hc1, ↓reduceIte] at hok1
      exact checkP2Loop_sound hp2_good hp3_good hp2_ok hp3_ok hp23_lt hp23 hp34
        hS7_lt hn_lt hEq 80 (nextM30 lo) (nextM30_pos lo)
        (nextM30_le_of_lt hlo_good hp2_good hp12_lt) (nextM30_good hlo_good) hok1
    · exact checkP1Shard_sound hp1_le_hi hp1_good hp2_good hp3_good hp1_ok hp2_ok hp3_ok
        hp12_lt hp23_lt hp12 hp23 hp34 hS7_lt hn_lt hEq
        fuel (nextM30 lo) (nextM30_pos lo)
        (nextM30_le_of_lt hlo_good hp1_good (by omega)) (nextM30_good hlo_good) hok.2

private lemma sq_tail_kill
    {q aq r1 ar1 r2 ar2 r3 ar3 : ℕ}
    (hq_lo : 139 ≤ q) (hr1_lo : 139 ≤ r1)
    (hr_prod : 139 * 149 * 151 ≤ r1 * r2 * r3)
    (hr12 : r1 < r2) (hr23 : r2 < r3)
    (haq : 2 ≤ aq) (har1 : 1 ≤ ar1) (har2 : 1 ≤ ar2) (har3 : 1 ≤ ar3)
    (hn_lt : M4C * q ^ aq * r1 ^ ar1 * r2 ^ ar2 * r3 ^ ar3 < LIMIT)
    (hdef : S4C * sigmaPE q aq * sigmaPE r1 ar1 * sigmaPE r2 ar2 <
      2 * (M4C * q ^ aq * r1 ^ ar1 * r2 ^ ar2)) : False := by
  have hq_le : q ≤ 170 := by
    by_contra hgt; push Not at hgt
    have hq2 : 171 ^ 2 ≤ q ^ aq :=
      le_trans (Nat.pow_le_pow_left (by omega : 171 ≤ q) 2) (Nat.pow_le_pow_right (by omega) haq)
    have hr1' : r1 ≤ r1 ^ ar1 := Nat.le_self_pow (by omega) r1
    have hr2' : r2 ≤ r2 ^ ar2 := Nat.le_self_pow (by omega) r2
    have hr3' : r3 ≤ r3 ^ ar3 := Nat.le_self_pow (by omega) r3
    have hprod : M4C * 171 ^ 2 * (139 * 149 * 151) ≤ M4C * q ^ aq * r1 ^ ar1 * r2 ^ ar2 * r3 ^ ar3 := by
      have hm1 : M4C * 171 ^ 2 ≤ M4C * q ^ aq := Nat.mul_le_mul_left M4C hq2
      have hm2 : 139 * 149 * 151 ≤ r1 ^ ar1 * r2 ^ ar2 * r3 ^ ar3 :=
        le_trans hr_prod (Nat.mul_le_mul (Nat.mul_le_mul hr1' hr2') hr3')
      have hm := Nat.mul_le_mul hm1 hm2
      simpa [mul_assoc] using hm
    have hbig : LIMIT ≤ M4C * 171 ^ 2 * (139 * 149 * 151) := by norm_num [LIMIT, M4C]
    exact not_le_of_gt hn_lt (le_trans hbig hprod)
  have hr1_le : r1 ≤ 167 := by
    by_contra hgt; push Not at hgt
    have hq2 : 139 ^ 2 ≤ q ^ aq :=
      le_trans (Nat.pow_le_pow_left hq_lo 2) (Nat.pow_le_pow_right (by omega) haq)
    have h1 : 168 ≤ r1 ^ ar1 := le_trans (by omega : 168 ≤ r1) (Nat.le_self_pow (by omega) r1)
    have h2 : 168 ≤ r2 ^ ar2 := le_trans (by omega : 168 ≤ r2) (Nat.le_self_pow (by omega) r2)
    have h3 : 168 ≤ r3 ^ ar3 := le_trans (by omega : 168 ≤ r3) (Nat.le_self_pow (by omega) r3)
    have hprod : M4C * 139 ^ 2 * 168 * 168 * 168 ≤ M4C * q ^ aq * r1 ^ ar1 * r2 ^ ar2 * r3 ^ ar3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M4C hq2) h1) h2) h3
    have hbig : LIMIT ≤ M4C * 139 ^ 2 * 168 * 168 * 168 := by norm_num [LIMIT, M4C]
    exact not_le_of_gt hn_lt (le_trans hbig hprod)
  have hr2_le : r2 ≤ 184 := by
    by_contra hgt; push Not at hgt
    have hq2 : 139 ^ 2 ≤ q ^ aq :=
      le_trans (Nat.pow_le_pow_left hq_lo 2) (Nat.pow_le_pow_right (by omega) haq)
    have h1 : 139 ≤ r1 ^ ar1 := le_trans hr1_lo (Nat.le_self_pow (by omega) r1)
    have h2 : 185 ≤ r2 ^ ar2 := le_trans (by omega : 185 ≤ r2) (Nat.le_self_pow (by omega) r2)
    have h3 : 185 ≤ r3 ^ ar3 := le_trans (by omega : 185 ≤ r3) (Nat.le_self_pow (by omega) r3)
    have hprod : M4C * 139 ^ 2 * 139 * 185 * 185 ≤ M4C * q ^ aq * r1 ^ ar1 * r2 ^ ar2 * r3 ^ ar3 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M4C hq2) h1) h2) h3
    have hbig : LIMIT ≤ M4C * 139 ^ 2 * 139 * 185 * 185 := by norm_num [LIMIT, M4C]
    exact not_le_of_gt hn_lt (le_trans hbig hprod)
  have hsq := sigmaPE_ge_a2_bound haq hq_le
  have hlin1 := sigmaPE_ge_a1_bound har1 hr1_le
  have hlin2 := sigmaPE_ge_a1_bound har2 hr2_le
  have hconst : 2 * M4C * (170 ^ 2 * 167 * 184) ≤ S4C * ((170 ^ 2 + 170 + 1) * 168 * 185) := by
    norm_num [M4C, S4C]
  have hge : 2 * (M4C * q ^ aq * r1 ^ ar1 * r2 ^ ar2) * (170 ^ 2 * 167 * 184) ≤
      (S4C * sigmaPE q aq * sigmaPE r1 ar1 * sigmaPE r2 ar2) * (170 ^ 2 * 167 * 184) := by
    calc 2 * (M4C * q ^ aq * r1 ^ ar1 * r2 ^ ar2) * (170 ^ 2 * 167 * 184)
        = (2 * M4C * (170 ^ 2 * 167 * 184)) * (q ^ aq * r1 ^ ar1 * r2 ^ ar2) := by ring
      _ ≤ (S4C * ((170 ^ 2 + 170 + 1) * 168 * 185)) * (q ^ aq * r1 ^ ar1 * r2 ^ ar2) :=
          Nat.mul_le_mul_right _ hconst
      _ = S4C * ((q ^ aq * (170 ^ 2 + 170 + 1)) * (r1 ^ ar1 * 168) * (r2 ^ ar2 * 185)) := by ring
      _ ≤ S4C * ((sigmaPE q aq * 170 ^ 2) * (sigmaPE r1 ar1 * 167) * (sigmaPE r2 ar2 * 184)) :=
          Nat.mul_le_mul_left S4C (Nat.mul_le_mul (Nat.mul_le_mul hsq hlin1) hlin2)
      _ = (S4C * sigmaPE q aq * sigmaPE r1 ar1 * sigmaPE r2 ar2) * (170 ^ 2 * 167 * 184) := by ring
  have hlt : (S4C * sigmaPE q aq * sigmaPE r1 ar1 * sigmaPE r2 ar2) * (170 ^ 2 * 167 * 184) <
      2 * (M4C * q ^ aq * r1 ^ ar1 * r2 ^ ar2) * (170 ^ 2 * 167 * 184) :=
    Nat.mul_lt_mul_of_pos_right hdef (by decide)
  exact not_le_of_gt hlt hge

private lemma delta2_contradiction
    {e137 p1 p2 p3 p4 a1 a2 a3 a4 n S : ℕ}
    (he137 : 1 ≤ e137)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_139 : 139 ≤ p1) (hp2_149 : 149 ≤ p2) (hp3_151 : 151 ≤ p3) (hp4_157 : 157 ≤ p4)
    (hp12_lt : p1 < p2) (hp23_lt : p2 < p3) (hp34_lt : p3 < p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 585225 * 137 ^ e137 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hsig_eq : S = 1151557 * sigmaPE 137 e137 * sigmaPE p1 a1 *
      sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hdef7 : 1151557 * sigmaPE 137 e137 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (585225 * 137 ^ e137 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hdef_no3 : 1151557 * sigmaPE 137 e137 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 <
      2 * (585225 * 137 ^ e137 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4))
    (hS_eq_delta : S = 2 * n + 2) : False := by
  have hnot_dvd_S : ∀ {q : ℕ}, q ∣ n → ¬ q ∣ 2 → ¬ q ∣ S := by
    intro q hqn hqd hqS
    have hq2n : q ∣ 2 * n := dvd_mul_of_dvd_right hqn 2
    rw [hS_eq_delta] at hqS
    exact hqd ((Nat.dvd_add_right hq2n).mp hqS)
  have h3_dvd_n : 3 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨195075, by decide⟩ _) _) _) _) _
  have h5_dvd_n : 5 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨117045, by decide⟩ _) _) _) _) _
  have h17_dvd_n : 17 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨34425, by decide⟩ _) _) _) _) _
  have h137_dvd_n : 137 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 137 (by omega)) _) _) _) _) _
  have h3_ndS : ¬ 3 ∣ S := hnot_dvd_S h3_dvd_n (by decide)
  have h5_ndS : ¬ 5 ∣ S := hnot_dvd_S h5_dvd_n (by decide)
  have h17_ndS : ¬ 17 ∣ S := hnot_dvd_S h17_dvd_n (by decide)
  have h137_ndS : ¬ 137 ∣ S := hnot_dvd_S h137_dvd_n (by decide)
  have he137_ev : e137 % 2 = 0 := by
    by_contra hodd
    have h3s : 3 ∣ sigmaPE 137 e137 := three_dvd_sigmaPE_of_mod2_odd (by decide) (by omega)
    apply h3_ndS; rw [hsig_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3s _) _) _) _) _
  have he137_eq : e137 = 2 := by
    by_contra hne
    have hge4 : 4 ≤ e137 := by omega
    have h137' : 137 ^ 4 ≤ 137 ^ e137 := Nat.pow_le_pow_right (by decide) hge4
    have hp1' : 139 ≤ p1 ^ a1 := le_trans hp1_139 (Nat.le_self_pow (by omega) p1)
    have hp2' : 149 ≤ p2 ^ a2 := le_trans hp2_149 (Nat.le_self_pow (by omega) p2)
    have hp3' : 151 ≤ p3 ^ a3 := le_trans hp3_151 (Nat.le_self_pow (by omega) p3)
    have hp4' : 157 ≤ p4 ^ a4 := le_trans hp4_157 (Nat.le_self_pow (by omega) p4)
    have hprod : 585225 * 137 ^ 4 * 139 * 149 * 151 * 157 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 585225 h137') hp1') hp2') hp3') hp4'
    have hbig : LIMIT ≤ 585225 * 137 ^ 4 * 139 * 149 * 151 * 157 := by norm_num [LIMIT]
    exact not_le_of_gt hn_lt (le_trans hbig hprod)
  subst he137_eq
  have hM4 : 585225 * 137 ^ 2 = M4C := by decide
  have hS4 : 1151557 * sigmaPE 137 2 = S4C := by decide
  rw [hM4] at hn_eq hdef7 hdef_no3
  rw [hS4] at hsig_eq hdef7 hdef_no3
  have hn_lt' : M4C * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT := by rwa [← hn_eq]
  have ha1_eq : a1 = 1 := by
    by_contra hne
    exact sq_tail_kill hp1_139 (by omega)
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega : 139 ≤ p2) (by omega : 149 ≤ p3)) (by omega : 151 ≤ p4))
      hp23_lt hp34_lt (by omega) ha2 ha3 ha4 hn_lt' hdef7
  have ha2_eq : a2 = 1 := by
    by_contra hne
    have hn2 : M4C * p2 ^ a2 * p1 ^ a1 * p3 ^ a3 * p4 ^ a4 < LIMIT := by
      simpa [show M4C * p2 ^ a2 * p1 ^ a1 * p3 ^ a3 * p4 ^ a4 =
        M4C * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring] using hn_lt'
    have hd2 : S4C * sigmaPE p2 a2 * sigmaPE p1 a1 * sigmaPE p3 a3 <
        2 * (M4C * p2 ^ a2 * p1 ^ a1 * p3 ^ a3) := by
      simpa [show S4C * sigmaPE p2 a2 * sigmaPE p1 a1 * sigmaPE p3 a3 =
        S4C * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 by ring,
        show M4C * p2 ^ a2 * p1 ^ a1 * p3 ^ a3 =
        M4C * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 by ring] using hdef7
    exact sq_tail_kill (by omega) hp1_139
      (Nat.mul_le_mul (Nat.mul_le_mul hp1_139 (by omega : 149 ≤ p3)) (by omega : 151 ≤ p4))
      (by omega) hp34_lt (by omega) ha1 ha3 ha4 hn2 hd2
  have ha3_eq : a3 = 1 := by
    by_contra hne
    have hn3 : M4C * p3 ^ a3 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4 < LIMIT := by
      simpa [show M4C * p3 ^ a3 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4 =
        M4C * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring] using hn_lt'
    have hd3 : S4C * sigmaPE p3 a3 * sigmaPE p1 a1 * sigmaPE p2 a2 <
        2 * (M4C * p3 ^ a3 * p1 ^ a1 * p2 ^ a2) := by
      simpa [show S4C * sigmaPE p3 a3 * sigmaPE p1 a1 * sigmaPE p2 a2 =
        S4C * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 by ring,
        show M4C * p3 ^ a3 * p1 ^ a1 * p2 ^ a2 =
        M4C * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 by ring] using hdef7
    exact sq_tail_kill (by omega) hp1_139
      (Nat.mul_le_mul (Nat.mul_le_mul hp1_139 hp2_149) (by omega : 151 ≤ p4))
      hp12_lt (by omega) (by omega) ha1 ha2 ha4 hn3 hd3
  have ha4_eq : a4 = 1 := by
    by_contra hne
    have hn4 : M4C * p4 ^ a4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT := by
      simpa [show M4C * p4 ^ a4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 =
        M4C * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 by ring] using hn_lt'
    have hd4 : S4C * sigmaPE p4 a4 * sigmaPE p1 a1 * sigmaPE p2 a2 <
        2 * (M4C * p4 ^ a4 * p1 ^ a1 * p2 ^ a2) := by
      simpa [show S4C * sigmaPE p4 a4 * sigmaPE p1 a1 * sigmaPE p2 a2 =
        S4C * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 by ring,
        show M4C * p4 ^ a4 * p1 ^ a1 * p2 ^ a2 =
        M4C * p1 ^ a1 * p2 ^ a2 * p4 ^ a4 by ring] using hdef_no3
    exact sq_tail_kill (by omega) hp1_139
      (Nat.mul_le_mul (Nat.mul_le_mul hp1_139 hp2_149) hp3_151)
      hp12_lt hp23_lt (by omega) ha1 ha2 ha3 hn4 hd4
  subst ha1_eq ha2_eq ha3_eq ha4_eq
  simp only [sigmaPE, pow_one, one_mul] at hsig_eq hdef7 hn_eq hn_lt'
  have hndvd_fac : ∀ {q a b : ℕ}, ¬ q ∣ a * b → ¬ q ∣ a ∧ ¬ q ∣ b := fun h =>
    ⟨fun ha => h (dvd_mul_of_dvd_left ha _), fun hb => h (dvd_mul_of_dvd_right hb _)⟩
  rw [hsig_eq] at h3_ndS h5_ndS h17_ndS h137_ndS
  have h3_p4 : ¬ 3 ∣ p4 + 1 := (hndvd_fac h3_ndS).2
  have h3_r3 := (hndvd_fac h3_ndS).1
  have h3_p3 : ¬ 3 ∣ p3 + 1 := (hndvd_fac h3_r3).2
  have h3_p2 : ¬ 3 ∣ p2 + 1 := (hndvd_fac (hndvd_fac h3_r3).1).2
  have h3_p1 : ¬ 3 ∣ p1 + 1 := (hndvd_fac (hndvd_fac (hndvd_fac h3_r3).1).1).2
  have h5_p4 : ¬ 5 ∣ p4 + 1 := (hndvd_fac h5_ndS).2
  have h5_r3 := (hndvd_fac h5_ndS).1
  have h5_p3 : ¬ 5 ∣ p3 + 1 := (hndvd_fac h5_r3).2
  have h5_p2 : ¬ 5 ∣ p2 + 1 := (hndvd_fac (hndvd_fac h5_r3).1).2
  have h5_p1 : ¬ 5 ∣ p1 + 1 := (hndvd_fac (hndvd_fac (hndvd_fac h5_r3).1).1).2
  have h17_r3 := (hndvd_fac h17_ndS).1
  have h17_p3 : (p3 + 1) % 17 ≠ 0 := fun h => (hndvd_fac h17_r3).2 (Nat.dvd_of_mod_eq_zero h)
  have h17_p2 : (p2 + 1) % 17 ≠ 0 := fun h => (hndvd_fac (hndvd_fac h17_r3).1).2 (Nat.dvd_of_mod_eq_zero h)
  have h17_p1 : (p1 + 1) % 17 ≠ 0 := fun h => (hndvd_fac (hndvd_fac (hndvd_fac h17_r3).1).1).2 (Nat.dvd_of_mod_eq_zero h)
  have h137_r3 := (hndvd_fac h137_ndS).1
  have h137_p3 : (p3 + 1) % 137 ≠ 0 := fun h => (hndvd_fac h137_r3).2 (Nat.dvd_of_mod_eq_zero h)
  have h137_p2 : (p2 + 1) % 137 ≠ 0 := fun h => (hndvd_fac (hndvd_fac h137_r3).1).2 (Nat.dvd_of_mod_eq_zero h)
  have h137_p1 : (p1 + 1) % 137 ≠ 0 := fun h => (hndvd_fac (hndvd_fac (hndvd_fac h137_r3).1).1).2 (Nat.dvd_of_mod_eq_zero h)
  have hp1_good : GoodM30 p1 := goodM30_of_prime hp1_p (by omega) h3_p1 h5_p1
  have hp2_good : GoodM30 p2 := goodM30_of_prime hp2_p (by omega) h3_p2 h5_p2
  have hp3_good : GoodM30 p3 := goodM30_of_prime hp3_p (by omega) h3_p3 h5_p3
  have hp4_good : GoodM30 p4 := goodM30_of_prime hp4_p (by omega) h3_p4 h5_p4
  have hp1_151 : 151 ≤ p1 := by unfold GoodM30 at hp1_good; omega
  have hp12 : p1 + 6 ≤ p2 := add6_le_of_lt_good hp1_good hp2_good hp12_lt
  have hp23 : p2 + 6 ≤ p3 := add6_le_of_lt_good hp2_good hp3_good hp23_lt
  have hp34 : p3 + 6 ≤ p4 := add6_le_of_lt_good hp3_good hp4_good hp34_lt
  have hEq' : S4C * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
      2 * (M4C * p1 * p2 * p3) * p4 + 2 := by
    rw [← hsig_eq, hS_eq_delta, hn_eq]; ring
  have hp1_le_500 : p1 ≤ 500 := by
    by_contra hgt; push Not at hgt
    have hstop : S4C * (501 + 1) * (501 + 7) * (501 + 13) * (501 + 19) ≤
        2 * M4C * 501 * (501 + 6) * (501 + 12) * (501 + 18) := by norm_num [M4C, S4C]
    have hab := p1_abundancy_stop_a1 (by decide) hgt hp12 hp23 hp34 hstop
    have hassoc : 2 * (M4C * p1 * p2 * p3) * p4 = 2 * M4C * p1 * p2 * p3 * p4 := by ring
    linarith only [hab, hEq', hassoc]
  have hp1_ok : okCand p1 = true := okCand_of_prime hp1_p hp1_139 hp1_good h17_p1 h137_p1
  have hp2_ok : okCand p2 = true := okCand_of_prime hp2_p (by omega) hp2_good h17_p2 h137_p2
  have hp3_ok : okCand p3 = true := okCand_of_prime hp3_p (by omega) hp3_good h17_p3 h137_p3
  exact checkP1Shard_sound hp1_le_500 hp1_good hp2_good hp3_good hp1_ok hp2_ok hp3_ok
    hp12_lt hp23_lt hp12 hp23 hp34 hdef7 hn_lt' hEq' 50 151 (by decide) hp1_151
    (by unfold GoodM30; omega) ok_all

/- ### Part 5: Assembly into the exact H2 declaration -/

private lemma tail_bounds {p1 p2 p3 p4 : ℕ}
    (hp2_p : p2.Prime) (hp4_p : p4.Prime)
    (ho2 : Odd p2) (ho4 : Odd p4)
    (hp1_139 : 139 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) :
    139 ≤ p1 ∧ 149 ≤ p2 ∧ 151 ≤ p3 ∧ 157 ≤ p4 := by
  rcases ho2 with ⟨k2, hk2⟩
  rcases ho4 with ⟨k4, hk4⟩
  have h149 : 149 ≤ p2 := by
    by_contra h; push Not at h
    have : p2 = 141 ∨ p2 = 143 ∨ p2 = 145 ∨ p2 = 147 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact (by norm_num : ¬ Nat.Prime 141) hp2_p
    · exact (by norm_num : ¬ Nat.Prime 143) hp2_p
    · exact (by norm_num : ¬ Nat.Prime 145) hp2_p
    · exact (by norm_num : ¬ Nat.Prime 147) hp2_p
  have h151 : 151 ≤ p3 := by omega
  have h157 : 157 ≤ p4 := by
    by_contra h; push Not at h
    have : p4 = 153 ∨ p4 = 155 := by omega
    rcases this with rfl | rfl
    · exact (by norm_num : ¬ Nat.Prime 153) hp4_p
    · exact (by norm_num : ¬ Nat.Prime 155) hp4_p
  exact ⟨hp1_139, h149, h151, h157⟩

private lemma core_contradiction
    {e137 p1 p2 p3 p4 a1 a2 a3 a4 n S : ℕ}
    (he137 : 1 ≤ e137)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3) (ho4 : Odd p4)
    (hp1_139 : 139 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 585225 * 137 ^ e137 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
    (hsig_eq : S = 1151557 * sigmaPE 137 e137 * sigmaPE p1 a1 *
      sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hS_eq : ∑ d ∈ n.divisors, d = S)
    (hweird : n.Weird)
    (hdef7 : 1151557 * sigmaPE 137 e137 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (585225 * 137 ^ e137 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hdef_no3 : 1151557 * sigmaPE 137 e137 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 <
      2 * (585225 * 137 ^ e137 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4)) : False := by
  obtain ⟨hp1_139', hp2_149, hp3_151, hp4_157⟩ :=
    tail_bounds hp2_p hp4_p ho2 ho4 hp1_139 hp12 hp23 hp34
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by decide)
      (pow_pos (by decide) _)) (pow_pos hp1_p.pos _))
      (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _)) (pow_pos hp4_p.pos _)
  have hAb : 2 * n < S := by
    have h1 := hweird.1
    unfold Nat.Abundant at h1
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      have hh : ∑ d ∈ n.divisors, d = ∑ d ∈ insert n n.properDivisors, d := by
        rw [Nat.insert_self_properDivisors hn_pos.ne']
      rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  have hdelta := delta_eq_2 he137 hp1_p hp2_p hp3_p hp4_p ho1 ho2 ho3 ho4
    hp1_139' hp2_149 hp3_151 hp4_157 hp12 hp23 hp34 ha1 ha2 ha3 ha4 hn_lt hn_eq hsig_eq hS_eq hweird hdef7
  exact delta2_contradiction he137 hp1_p hp2_p hp3_p hp4_p
    hp1_139' hp2_149 hp3_151 hp4_157 (by omega) (by omega) (by omega)
    ha1 ha2 ha3 ha4 hn_lt hn_eq hsig_eq hdef7 hdef_no3 (by omega)

private theorem h2_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro xs ys ⟨hxs, hys, hylen⟩ ⟨hallp, hpw⟩ n hn_lt hweird hdef
  rcases xs with _ | ⟨⟨q0, e0⟩, xs1⟩; · cases hxs
  rcases xs1 with _ | ⟨⟨q1, e1⟩, xs2⟩; · cases hxs; rename_i h; cases h
  rcases xs2 with _ | ⟨⟨q2, e2⟩, xs3⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h
  rcases xs3 with _ | ⟨⟨q3, e3⟩, xs4⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases xs4 with _ | ⟨_, _⟩
  swap
  · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩; · simp at hylen
  rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩; · simp at hylen
  rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩; · simp at hylen
  rcases ys3 with _ | ⟨⟨p4, a4⟩, ys4⟩; · simp at hylen
  rcases ys4 with _ | ⟨_, _⟩; swap; · simp at hylen
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, List.foldr_cons, List.foldr_nil] at hxs hys
  rcases hxs with ⟨⟨_, hq0, _, he0⟩, ⟨_, hq1, _, he1⟩, ⟨_, hq2, _, he2⟩, ⟨_, hq3, he3, _⟩, _⟩
  have he0' : e0 = 4 := (he0 True.intro).symm
  have he1' : e1 = 2 := (he1 True.intro).symm
  have he2' : e2 = 2 := (he2 True.intro).symm
  subst hq0 hq1 hq2 hq3 he0' he1' he2'
  rcases hys with ⟨hp1_139, _, hp1_p, ho1, ha1, hp12, _, hp2_p, ho2, ha2, hp23, _, hp3_p, ho3, ha3, hp34, _, hp4_p, ho4, ha4, _⟩
  let L8 : List (ℕ × ℕ) :=
    [(3, 4), (5, 2), (17, 2), (137, e3)] ++ [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]
  have hsig_raw := sum_divisors_pair_list L8 hpw hallp
  have hn_map : n = (L8.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := rfl
  have hn_eq : n = 585225 * 137 ^ e3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    rw [hn_map]; dsimp only [L8]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  have hS_eq : ∑ d ∈ n.divisors, d =
      1151557 * sigmaPE 137 e3 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [hn_map, hsig_raw]; dsimp only [L8]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, sigmaPE]
    ring
  have hdef7 : 1151557 * sigmaPE 137 e3 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (585225 * 137 ^ e3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    let L7 : List (ℕ × ℕ) := [(3, 4), (5, 2), (17, 2), (137, e3), (p1, a1), (p2, a2), (p3, a3)]
    have hsub7 : L7.Sublist L8 := by
      dsimp only [L7, L8]; simp only [List.cons_append, List.nil_append]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons_cons _ (List.Sublist.cons _ List.Sublist.slnil)))))))
    have hpw7 := hpw.sublist hsub7
    have hallp7 : ∀ x ∈ L7, x.1.Prime := fun x hx => hallp x (hsub7.subset hx)
    have hsig7 := sum_divisors_pair_list L7 hpw7 hallp7
    set M7 := (L7.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
    have hM7_eq : M7 = 585225 * 137 ^ e3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
      dsimp only [M7, L7]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hS7_eq : (L7.map fun (x : ℕ × ℕ) => sigmaPE x.1 x.2).prod =
        1151557 * sigmaPE 137 e3 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      dsimp only [L7]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]; ring
    have hM7_pos : 0 < M7 := by
      rw [hM7_eq]
      exact mul_pos (mul_pos (mul_pos (mul_pos (by decide)
        (pow_pos (by decide) _)) (pow_pos hp1_p.pos _))
        (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _)
    have hgt1 : 1 < p4 ^ a4 := lt_of_lt_of_le (by omega : 1 < p4) (Nat.le_self_pow (by omega) p4)
    have hmem : M7 ∈ n.properDivisors := Nat.mem_properDivisors.mpr
      ⟨⟨p4 ^ a4, by rw [hM7_eq, hn_eq]⟩, by rw [hn_eq, ← hM7_eq]; exact lt_mul_of_one_lt_right hM7_pos hgt1⟩
    have hd := hdef M7 hmem
    unfold Nat.Deficient at hd
    have hsplit : ∑ d ∈ M7.divisors, d = (∑ d ∈ M7.properDivisors, d) + M7 := by
      have hh : ∑ d ∈ M7.divisors, d = ∑ d ∈ insert M7 M7.properDivisors, d := by
        rw [Nat.insert_self_properDivisors hM7_pos.ne']
      rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    rw [hsig7, hS7_eq] at hsplit
    omega
  have hdef_no3 : 1151557 * sigmaPE 137 e3 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 <
      2 * (585225 * 137 ^ e3 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4) := by
    let L7' : List (ℕ × ℕ) := [(3, 4), (5, 2), (17, 2), (137, e3), (p1, a1), (p2, a2), (p4, a4)]
    have hsub7' : L7'.Sublist L8 := by
      dsimp only [L7', L8]; simp only [List.cons_append, List.nil_append]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.Sublist.cons _ (List.Sublist.cons_cons _ List.Sublist.slnil)))))))
    have hpw7' := hpw.sublist hsub7'
    have hallp7' : ∀ x ∈ L7', x.1.Prime := fun x hx => hallp x (hsub7'.subset hx)
    have hsig7' := sum_divisors_pair_list L7' hpw7' hallp7'
    set M7' := (L7'.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
    have hM7'_eq : M7' = 585225 * 137 ^ e3 * p1 ^ a1 * p2 ^ a2 * p4 ^ a4 := by
      dsimp only [M7', L7']; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hS7'_eq : (L7'.map fun (x : ℕ × ℕ) => sigmaPE x.1 x.2).prod =
        1151557 * sigmaPE 137 e3 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 := by
      dsimp only [L7']; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]; ring
    have hM7'_pos : 0 < M7' := by
      rw [hM7'_eq]
      exact mul_pos (mul_pos (mul_pos (mul_pos (by decide)
        (pow_pos (by decide) _)) (pow_pos hp1_p.pos _))
        (pow_pos hp2_p.pos _)) (pow_pos hp4_p.pos _)
    have hgt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega : 1 < p3) (Nat.le_self_pow (by omega) p3)
    have hmem : M7' ∈ n.properDivisors := Nat.mem_properDivisors.mpr
      ⟨⟨p3 ^ a3, by rw [hM7'_eq, hn_eq]; ring⟩,
        by rw [show n = M7' * p3 ^ a3 by rw [hM7'_eq, hn_eq]; ring]; exact lt_mul_of_one_lt_right hM7'_pos hgt1⟩
    have hd := hdef M7' hmem
    unfold Nat.Deficient at hd
    have hsplit : ∑ d ∈ M7'.divisors, d = (∑ d ∈ M7'.properDivisors, d) + M7' := by
      have hh : ∑ d ∈ M7'.divisors, d = ∑ d ∈ insert M7' M7'.properDivisors, d := by
        rw [Nat.insert_self_properDivisors hM7'_pos.ne']
      rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    rw [hsig7', hS7'_eq] at hsplit
    omega
  exact core_contradiction he3 hp1_p hp2_p hp3_p hp4_p ho1 ho2 ho3 ho4
    hp1_139 hp12 hp23 hp34 ha1 ha2 ha3 ha4 hn_lt hn_eq rfl hS_eq hweird hdef7 hdef_no3

end Erdos470EightPrimeCut139H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 :=
  Erdos470EightPrimeCut139H2.h2_proof
