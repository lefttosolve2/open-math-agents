import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H3.R1.H3.R1.H4.R1.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H3.R1.H3.R1.H4.R1
-- Credit: @bdolan02
-- Erdos Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction (blob 67be2db2a5f8843f6a68121abdd5448fdcd4e12d, extending the Erdos #470 box-closure framework);
-- self-contained Lean 4 proof unconditionally closing [(3, 1, true), (5, 3, false), (7, 1, true), (23, 1, false)] 225 4 (10^21),
-- inline-extending the verified 339-to-225 transfer framework (bdolan02) to the unconditional abundance cap p1 < 921
-- via [18, 59415] proper-divisor subset-sum coverage of M0 = 60375, coprime-seed prime-power lifts across 5^(e5-3),
-- 23^(e23-1), and p1^a1..p4^a4 for all Delta(n) >= 18, explicit 2-divisor sums for Delta(n) in {4, 6, 8, 10, 12, 16},
-- mod-3/5/7/23 pruning reducing Delta(n) in {2, 14} to squarefree tails over six even bases, size-only elimination
-- of (6, 4) and (10, 2), and parameterized binary-split mod-30 kernel deficiency elimination across (4, 2), (6, 2),
-- (4, 4), and (8, 2) over all 40 admissible first primes p1 in [241, 907].

/-!
# Unconditional Box Closure (`3^1, 5^(>=3), 7^1, 23^(>=1)` and Four Tail Primes `>= 225`) for Erdos #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2`:
`closes [(3, 1, true), (5, 3, false), (7, 1, true), (23, 1, false)] 225 4 (10 ^ 21)`.

## Proof structure
Every candidate has `n = 3 * 5^e5 * 7 * 23^e23 * p1^a1 * p2^a2 * p3^a3 * p4^a4 < 10^21` with
`e5 >= 3`, `e23 >= 1`, `a1, a2, a3, a4 >= 1`, and ordered odd primes `227 <= p1`, `229 <= p2`,
`233 <= p3`, `239 <= p4`.

1. **Unconditional abundance and size bounds:**
   `(4/3)*(5/4)*(8/7)*(23/22) = 460/231` implies `p1 < 921` and `2 * sigma(n) < 5 * n`, hence `2 * Delta(n) < n`.
   From `n < 10^21` and `M0 = 60375`, we obtain `p2 < 41787`, `p3 < 564470`, and `p4 < 1367494524`.
2. **Uniform coverage of all excesses `18 <= Delta(n) < n / 2`:**
   The 31 proper divisors of `M0 = 60375` cover `[18, 59415]` (seed `[1, 3, 5, 7, 15, 21, 23]` covers
   `[18, 57]` and greedy extension reaches `59415`). The coprime-seed prime-power lift extends `[18, U]`
   across `5^(e5-3)`, `23^(e23-1)`, and `p1^a1..p4^a4` (with `18 + 18 * 921 + 920 <= 59415`), reaching
   `U_final >= n / 2 > Delta(n)` and proving `n.Pseudoperfect`.
3. **Small even excesses `Delta(n) < 18`:**
   `4 | sigma(3) | sigma(n)` and odd `n` force `Delta(n) in {2, 4, 6, 8, 10, 12, 14, 16}`.
   Values `4, 6, 8, 10, 12, 16` are explicit 2-element sums from `{1, 3, 5, 7, 15}`.
   For `Delta(n) in {2, 14}`, mod 3 forces even `e5 >= 4`, even `e23 >= 2`, six surviving bases,
   `a1 + a2 + a3 + a4 <= 5`, and eliminates `a1 + a2 + a3 + a4 = 5` completely.
   Squarefree tails satisfy `p_i = 1 (mod 6)`, `p_i != 4 (mod 5)`, `p1 in P1_list` (40 primes in `[241, 907]`),
   and `p2 < 4995` (233 primes in 30 blocks). Bases `(6, 4)` and `(10, 2)` are eliminated by size-only checks;
   bases `(4, 4)`, `(8, 2)`, `(4, 2)`, and `(6, 2)` are eliminated by parameterized binary-split mod-30 kernel checks.
-/

namespace Erdos470Box225H2

/- ### Part 1: Divisor-sum identities, modular helpers, and prime lower bounds -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_mul_pred_lt (p e : ℕ) (hp : 2 ≤ p) :
    sigmaPE p e * (p - 1) < p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ k ih =>
    rw [sigmaPE, Nat.add_mul]
    have hpow : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1 + 1) := by
      have hp1 : 1 ≤ p := by omega
      zify [hp1]; ring
    omega

private lemma sigmaPE_strict_bound (p e : ℕ) (hp : 2 ≤ p) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_pred_lt p e hp
  rwa [pow_succ'] at h

private lemma sigmaPE_1 (p : ℕ) : sigmaPE p 1 = p + 1 := by
  simp [sigmaPE]; ring

private lemma sigmaPE_2 (p : ℕ) : sigmaPE p 2 = 1 + p + p * p := by
  simp [sigmaPE]; ring

private lemma sigmaPE_mod3_of_mod2 {p : ℕ} (hp : p % 3 = 2) :
    ∀ e : ℕ, (e % 2 = 0 → sigmaPE p e % 3 = 1) ∧ (e % 2 = 1 → sigmaPE p e % 3 = 0) := by
  intro e
  induction e with
  | zero =>
    constructor
    · intro _; rfl
    · intro h; omega
  | succ k ih =>
    have hpow : ∀ m : ℕ, (m % 2 = 0 → p ^ m % 3 = 1) ∧ (m % 2 = 1 → p ^ m % 3 = 2) := by
      intro m
      induction m with
      | zero => exact ⟨fun _ => rfl, fun h => by omega⟩
      | succ j ihj =>
        rw [pow_succ, Nat.mul_mod]
        constructor
        · intro hj
          have h1 := ihj.2 (by omega)
          rw [h1, hp]
        · intro hj
          have h0 := ihj.1 (by omega)
          rw [h0, hp]
    rw [sigmaPE]
    constructor
    · intro hk
      have h1 := ih.2 (by omega)
      have hp1 := (hpow (k + 1)).1 hk
      rw [Nat.add_mod, h1, hp1]
    · intro hk
      have h0 := ih.1 (by omega)
      have hp2 := (hpow (k + 1)).2 hk
      rw [Nat.add_mod, h0, hp2]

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

private lemma properDivisors_subset_of_dvd {m n : ℕ} (hn : 0 < n) (hdvd : m ∣ n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  rcases Nat.mem_properDivisors.mp hd with ⟨hdm, hlt⟩
  have hle : m ≤ n := Nat.le_of_dvd hn hdvd
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans hdm hdvd, lt_of_lt_of_le hlt hle⟩

private lemma sum_divisors_lt_of_deficient {m : ℕ} (hm_pos : 0 < m) (hdef : m.Deficient) :
    ∑ d ∈ m.divisors, d < 2 * m := by
  unfold Nat.Deficient at hdef
  have hsplit : ∑ d ∈ m.divisors, d = (∑ d ∈ m.properDivisors, d) + m := by
    have h1 : ∑ d ∈ m.divisors, d = ∑ d ∈ insert m m.properDivisors, d := by
      rw [Nat.insert_self_properDivisors hm_pos.ne']
    rw [h1, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  omega

private lemma prime_ge_227 {p : ℕ} (hp : p.Prime) (h : 225 ≤ p) : 227 ≤ p := by
  by_contra hlt
  have : p < 227 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_233 {p : ℕ} (hp : p.Prime) (h : 231 ≤ p) : 233 ≤ p := by
  by_contra hlt
  have : p < 233 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_239 {p : ℕ} (hp : p.Prime) (h : 235 ≤ p) : 239 ≤ p := by
  by_contra hlt
  have : p < 239 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma ratio_pred_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have hb : 2 ≤ b := le_trans ha hab
  zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
  nlinarith

/- ### Part 2: Seed coverage of `60375 = 3 * 5^3 * 7 * 23` and coprime-seed lift -/

private def canMake : List ℕ → ℕ → Bool
  | _, 0 => true
  | [], _ + 1 => false
  | d :: ds, t + 1 =>
    if d ≤ t + 1 then canMake ds (t + 1 - d) || canMake ds (t + 1)
    else canMake ds (t + 1)

private lemma canMake_sound : ∀ (l : List ℕ) (t : ℕ), l.Nodup → canMake l t = true →
    ∃ s ⊆ l.toFinset, ∑ x ∈ s, x = t
  | l, 0, _, _ => ⟨∅, Finset.empty_subset _, by simp⟩
  | [], _ + 1, _, h => by simp [canMake] at h
  | d :: ds, t + 1, hnd, h => by
    rw [List.nodup_cons] at hnd
    simp only [canMake] at h
    by_cases hle : d ≤ t + 1
    · rw [if_pos hle, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · obtain ⟨s, hs, hsum⟩ := canMake_sound ds (t + 1 - d) hnd.2 h1
        have hnotmem : d ∉ s := fun hd => hnd.1 (List.mem_toFinset.mp (hs hd))
        refine ⟨insert d s, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact List.mem_toFinset.mpr List.mem_cons_self
          · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hs hxs)))
        · rw [Finset.sum_insert hnotmem, hsum]; omega
      · obtain ⟨s, hs, hsum⟩ := canMake_sound ds (t + 1) hnd.2 h2
        refine ⟨s, fun x hx => List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hs hx))), hsum⟩
    · rw [if_neg hle] at h
      obtain ⟨s, hs, hsum⟩ := canMake_sound ds (t + 1) hnd.2 h
      refine ⟨s, fun x hx => List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hs hx))), hsum⟩

private def checkInterval (l : List ℕ) (L : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => canMake l (L + n) && checkInterval l L n

private lemma checkInterval_sound {l : List ℕ} {L : ℕ} (hnd : l.Nodup) :
    ∀ {n : ℕ}, checkInterval l L n = true →
      ∀ t, L ≤ t → t < L + n → ∃ s ⊆ l.toFinset, ∑ x ∈ s, x = t
  | 0, _, _, ht1, ht2 => by omega
  | n + 1, h, t, ht1, ht2 => by
    simp only [checkInterval, Bool.and_eq_true] at h
    by_cases heq : t = L + n
    · subst heq; exact canMake_sound l (L + n) hnd h.1
    · exact checkInterval_sound hnd h.2 t ht1 (by omega)

private def greedyCheck (L hi : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ≤ hi + 1 - L) && greedyCheck L (hi + d) ds

private lemma greedyCheck_sound {L : ℕ} :
    ∀ (ext : List ℕ) (S : Finset ℕ) (hi : ℕ),
      ext.Nodup → (∀ d ∈ ext, d ∉ S) → L ≤ hi →
      (∀ t, L ≤ t → t ≤ hi → ∃ T ⊆ S, ∑ x ∈ T, x = t) →
      greedyCheck L hi ext = true →
      ∀ t, L ≤ t → t ≤ hi + ext.sum → ∃ T ⊆ S ∪ ext.toFinset, ∑ x ∈ T, x = t
  | [], S, hi, _, _, _, hcov, _, t, ht1, ht2 => by
    simp only [List.sum_nil, add_zero] at ht2
    obtain ⟨T, hT, hs⟩ := hcov t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
  | d :: ds, S, hi, hnd, hdisj, hLhi, hcov, hchk, t, ht1, ht2 => by
    rw [List.nodup_cons] at hnd
    simp only [greedyCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hd_notS : d ∉ S := hdisj d List.mem_cons_self
    have hcov' : ∀ u, L ≤ u → u ≤ hi + d → ∃ T ⊆ insert d S, ∑ x ∈ T, x = u := by
      intro u hu1 hu2
      by_cases hle : u ≤ hi
      · obtain ⟨T, hT, hs⟩ := hcov u hu1 hle
        exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert d S), hs⟩
      · have hsub1 : L ≤ u - d := by omega
        have hsub2 : u - d ≤ hi := by omega
        obtain ⟨T, hT, hs⟩ := hcov (u - d) hsub1 hsub2
        have hd_notT : d ∉ T := fun hdT => hd_notS (hT hdT)
        refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
        rw [Finset.sum_insert hd_notT, hs]; omega
    have hdisj' : ∀ x ∈ ds, x ∉ insert d S := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hxS
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hxS
    have ht2' : t ≤ (hi + d) + ds.sum := by simp only [List.sum_cons] at ht2; omega
    obtain ⟨T, hT, hs⟩ := greedyCheck_sound ds (insert d S) (hi + d) hnd.2 hdisj' (by omega) hcov' hchk.2 t ht1 ht2'
    refine ⟨T, Finset.Subset.trans hT ?_, hs⟩
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_insert.mp hx1 with rfl | hxS
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
      · exact Finset.mem_union_left _ hxS
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp hx2)))

private def seedM0 : List ℕ := [1, 3, 5, 7, 15, 21, 23]
private def extM0 : List ℕ := [25, 35, 69, 75, 105, 115, 125, 161, 175, 345, 375, 483, 525, 575, 805, 875, 1725, 2415, 2625, 2875, 4025, 8625, 12075, 20125]

private lemma seedM0_sub : seedM0.toFinset ⊆ (60375 : ℕ).properDivisors := by
  intro x hx
  have hall : seedM0.all (fun y => decide (60375 % y == 0) && decide (y < 60375)) = true := by decide
  have h1 := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma extM0_sub : extM0.toFinset ⊆ (60375 : ℕ).properDivisors := by
  intro x hx
  have hall : extM0.all (fun y => decide (60375 % y == 0) && decide (y < 60375)) = true := by decide
  have h1 := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma cov_M0 : ∀ t, 18 ≤ t → t ≤ 59415 →
    ∃ T ⊆ (60375 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have hseed_nd : seedM0.Nodup := by decide
  have hext_nd : extM0.Nodup := by decide
  have hseed_cov : ∀ t, 18 ≤ t → t ≤ 57 → ∃ T ⊆ seedM0.toFinset, ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    exact checkInterval_sound hseed_nd (by decide : checkInterval seedM0 18 40 = true) t ht1 (by omega)
  have hdisj : ∀ d ∈ extM0, d ∉ seedM0.toFinset := by
    intro d hd hmem
    have hall : extM0.all (fun x => !seedM0.contains x) = true := by decide
    have h1 := List.all_eq_true.mp hall d hd
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
    exact h1 (List.mem_toFinset.mp hmem)
  have hchk : greedyCheck 18 57 extM0 = true := by decide
  have hsum : 57 + extM0.sum = 59415 := by decide
  intro t ht1 ht2
  obtain ⟨T, hT, hs⟩ := greedyCheck_sound extM0 seedM0.toFinset 57 hext_nd hdisj (by decide) hseed_cov hchk t ht1 (by omega)
  exact ⟨T, Finset.Subset.trans hT (Finset.union_subset seedM0_sub extM0_sub), hs⟩

private def seed483 : List ℕ := [1, 3, 7, 21, 23]
private def seed2625 : List ℕ := [1, 3, 5, 7, 15, 21, 25]

private lemma cov_seed483 : ∀ t, 21 ≤ t → t < 21 + 5 →
    ∃ T ⊆ (483 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have hnd : seed483.Nodup := by decide
  have hsub : seed483.toFinset ⊆ (483 : ℕ).properDivisors := by
    intro x hx
    have hall : seed483.all (fun y => decide (483 % y == 0) && decide (y < 483)) = true := by decide
    have h1 := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩
  intro t ht1 ht2
  obtain ⟨T, hT, hs⟩ := checkInterval_sound hnd (by decide : checkInterval seed483 21 5 = true) t ht1 ht2
  exact ⟨T, Finset.Subset.trans hT hsub, hs⟩

private lemma cov_seed2625 : ∀ t, 18 ≤ t → t < 18 + 23 →
    ∃ T ⊆ (2625 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have hnd : seed2625.Nodup := by decide
  have hsub : seed2625.toFinset ⊆ (2625 : ℕ).properDivisors := by
    intro x hx
    have hall : seed2625.all (fun y => decide (2625 % y == 0) && decide (y < 2625)) = true := by decide
    have h1 := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩
  intro t ht1 ht2
  obtain ⟨T, hT, hs⟩ := checkInterval_sound hnd (by decide : checkInterval seed2625 18 23 = true) t ht1 ht2
  exact ⟨T, Finset.Subset.trans hT hsub, hs⟩

private lemma cover_mul_coprime_seed_pow {m m0 q L0 L U : ℕ}
    (hm : 0 < m) (hq : 2 ≤ q) (hm0_dvd : m0 ∣ m) (hnd : ¬ q ∣ m0)
    (hstep : L0 + q * L + (q - 1) ≤ U)
    (hseed : ∀ t, L0 ≤ t → t < L0 + q → ∃ T ⊆ m0.properDivisors, ∑ d ∈ T, d = t)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ a : ℕ, ∀ t, L ≤ t → t ≤ U * q ^ a →
      ∃ T ⊆ (m * q ^ a).properDivisors, ∑ d ∈ T, d = t := by
  intro a
  induction a with
  | zero =>
    intro t ht1 ht2
    simpa only [pow_zero, mul_one] using hcov t ht1 (by simpa only [pow_zero, mul_one] using ht2)
  | succ k ih =>
    intro t ht1 ht2
    have hq_pos : 0 < q := by omega
    have hqk_pos : 0 < q ^ k := Nat.pow_pos hq_pos
    have hmq_pos : 0 < m * q ^ (k + 1) := Nat.mul_pos hm (Nat.pow_pos hq_pos)
    have hpow_eq : m * q ^ (k + 1) = (m * q ^ k) * q := by ring
    have hU_eq : U * q ^ (k + 1) = (U * q ^ k) * q := by ring
    by_cases hsmall : t ≤ U * q ^ k
    · obtain ⟨T, hT, hs⟩ := ih t ht1 hsmall
      exact ⟨T, Finset.Subset.trans hT (properDivisors_subset_of_dvd hmq_pos ⟨q, hpow_eq⟩), hs⟩
    · have hbig : L0 + q * L + (q - 1) ≤ t := by
        have hU_le : U ≤ U * q ^ k := Nat.le_mul_of_pos_right U hqk_pos
        omega
      set r := (t - L0) % q
      have hr_lt : r < q := Nat.mod_lt _ hq_pos
      set a0 := L0 + r
      have ha0_1 : L0 ≤ a0 := by omega
      have ha0_2 : a0 < L0 + q := by omega
      have hdiv : q ∣ (t - a0) := by
        have h1 : t - a0 = (t - L0) - r := by omega
        rw [h1]
        exact ⟨(t - L0) / q, by have := Nat.div_add_mod (t - L0) q; omega⟩
      set b := (t - a0) / q
      have hqb : q * b = t - a0 := Nat.mul_div_cancel' hdiv
      have hb1 : L ≤ b := by
        have hge : q * L ≤ q * b := by rw [hqb]; omega
        exact Nat.le_of_mul_le_mul_left hge hq_pos
      have hb2 : b ≤ U * q ^ k := by
        have : q * b ≤ q * (U * q ^ k) := by
          rw [hqb]
          calc t - a0 ≤ t := Nat.sub_le t a0
            _ ≤ (U * q ^ k) * q := by rwa [← hU_eq]
            _ = q * (U * q ^ k) := by ring
        exact Nat.le_of_mul_le_mul_left this hq_pos
      obtain ⟨T0, hT0, hs0⟩ := hseed a0 ha0_1 ha0_2
      obtain ⟨T1, hT1, hs1⟩ := ih b hb1 hb2
      have hT0_sub : T0 ⊆ (m * q ^ (k + 1)).properDivisors :=
        Finset.Subset.trans hT0 (properDivisors_subset_of_dvd hmq_pos (dvd_trans hm0_dvd ⟨q ^ (k + 1), rfl⟩))
      have hT1_sub : T1.image (q * ·) ⊆ (m * q ^ (k + 1)).properDivisors := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
        rcases Nat.mem_properDivisors.mp (hT1 hd) with ⟨hdvd, hlt⟩
        rw [hpow_eq]
        exact Nat.mem_properDivisors.mpr ⟨⟨(m * q ^ k) / d, by
          have := Nat.mul_div_cancel' hdvd
          calc (m * q ^ k) * q = q * (d * ((m * q ^ k) / d)) := by rw [this]; ring
            _ = q * d * ((m * q ^ k) / d) := by ring⟩, by nlinarith⟩
      have hdisj : Disjoint T0 (T1.image (q * ·)) := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        rcases Finset.mem_image.mp hx1 with ⟨d, _, rfl⟩
        rcases Nat.mem_properDivisors.mp (hT0 hx0) with ⟨hdvd, _⟩
        exact hnd (dvd_trans ⟨d, rfl⟩ hdvd)
      refine ⟨T0 ∪ T1.image (q * ·), Finset.union_subset hT0_sub hT1_sub, ?_⟩
      rw [Finset.sum_union hdisj, hs0, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hq_pos hxy),
          ← Finset.mul_sum, hs1, hqb]
      omega

private lemma close_small_even {n D : ℕ} (hn_pos : 0 < n) (hdvd : 60375 ∣ n)
    (hD : D = 4 ∨ D = 6 ∨ D = 8 ∨ D = 10 ∨ D = 12 ∨ D = 16) :
    ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = D := by
  have hsub : (60375 : ℕ).properDivisors ⊆ n.properDivisors := properDivisors_subset_of_dvd hn_pos hdvd
  have hmem : ∀ a b : ℕ, a ∈ (60375 : ℕ).properDivisors → b ∈ (60375 : ℕ).properDivisors →
      a ≠ b → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = a + b := by
    intro a b ha hb hne
    refine ⟨{a, b}, ?_, by rw [Finset.sum_pair hne]⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hsub ha
    · rcases Finset.mem_singleton.mp hx' with rfl; exact hsub hb
  rcases hD with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hmem 1 3 (by decide) (by decide) (by decide)
  · exact hmem 1 5 (by decide) (by decide) (by decide)
  · exact hmem 1 7 (by decide) (by decide) (by decide)
  · exact hmem 3 7 (by decide) (by decide) (by decide)
  · exact hmem 5 7 (by decide) (by decide) (by decide)
  · exact hmem 1 15 (by decide) (by decide) (by decide)

/- ### Part 3: Parameterized binary-split mod-30 kernel engine for `Delta(n) in {2, 14}` -/

private def allList {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => if f x then allList f xs else false

private lemma allList_sound {α : Type} {f : α → Bool} {l : List α} (h : allList f l = true) :
    ∀ x ∈ l, f x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a rest ih =>
    simp only [allList] at h
    split at h
    · rename_i ha
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact ha
      · exact ih h x hmem
    · simp at h

private def smallPrimes71 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

private def noSmallDiv71 (n : ℕ) : Bool :=
  allList (fun q => !Nat.beq (n % q) 0) smallPrimes71

private lemma noSmallDiv71_of_prime {p : ℕ} (hp : p.Prime) (h227 : 227 ≤ p) :
    noSmallDiv71 p = true := by
  have hall : allList (fun q => Nat.ble 2 q && Nat.blt q 227) smallPrimes71 = true := by decide
  have h1 : ∀ q ∈ smallPrimes71, (!Nat.beq (p % q) 0) = true := by
    intro q hq
    have hqb := allList_sound hall q hq
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hqb
    have hne : p % q ≠ 0 := by
      intro hmod
      have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases (Nat.dvd_prime hp).mp hdvd with hq1 | hqp <;> omega
    have hbeq : Nat.beq (p % q) 0 = false := by
      cases h : Nat.beq (p % q) 0
      · rfl
      · exact False.elim (hne (Nat.eq_of_beq_eq_true h))
    rw [hbeq]; rfl
  suffices ∀ l : List ℕ, (∀ q ∈ l, (!Nat.beq (p % q) 0) = true) →
      allList (fun q => !Nat.beq (p % q) 0) l = true from this smallPrimes71 h1
  intro l hl
  induction l with
  | nil => rfl
  | cons a rest ih =>
    unfold allList
    rw [if_pos (hl a List.mem_cons_self)]
    exact ih (fun q hq => hl q (List.mem_cons_of_mem a hq))

private def memNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: rest => if Nat.beq x y then true else memNat x rest

private lemma memNat_sound {x : ℕ} {l : List ℕ} (h : memNat x l = true) : x ∈ l := by
  induction l with
  | nil => simp [memNat] at h
  | cons y rest ih =>
    simp only [memNat] at h
    split at h
    · rename_i heq
      simp only [Nat.beq_eq] at heq
      subst heq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (ih h)

private def memBlocks (x : ℕ) : List (ℕ × ℕ × List ℕ) → Bool
  | [] => false
  | (f, l, blk) :: rest =>
    if Nat.ble f x && Nat.ble x l then memNat x blk else memBlocks x rest

private def checkStep6B5 (start : ℕ) (B : List (ℕ × ℕ × List ℕ)) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let n := start + 6 * k
    if noSmallDiv71 n && !Nat.beq (n % 5) 4 then
      if memBlocks n B then checkStep6B5 start B k else false
    else checkStep6B5 start B k

private def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => if Nat.blt a b then isSorted (b :: rest) else false

private lemma isSorted_pairwise : ∀ {L : List ℕ}, isSorted L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isSorted] at h
    split at h
    · rename_i hab
      simp only [Nat.blt_eq] at hab
      have hp := isSorted_pairwise h
      refine List.pairwise_cons.mpr ⟨?_, hp⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hcre
      · exact hab
      · exact lt_trans hab ((List.pairwise_cons.mp hp).1 c hcre)
    · simp at h

private def blocksOK : List (ℕ × ℕ × List ℕ) → Bool
  | [] => true
  | (f, l, blk) :: rest =>
    isSorted blk &&
    allList (fun x => Nat.ble f x && Nat.ble x l) blk &&
    allList (fun b => Nat.ble f b.1) rest &&
    blocksOK rest

private def inBlocks (x : ℕ) (B : List (ℕ × ℕ × List ℕ)) : Prop :=
  ∃ b ∈ B, x ∈ b.2.2

private lemma memBlocks_sound {x : ℕ} {B : List (ℕ × ℕ × List ℕ)}
    (h : memBlocks x B = true) : inBlocks x B := by
  induction B with
  | nil => simp [memBlocks] at h
  | cons b rest ih =>
    rcases b with ⟨f, l, blk⟩
    simp only [memBlocks] at h
    split at h
    · exact ⟨(f, l, blk), List.mem_cons_self, memNat_sound h⟩
    · rcases ih h with ⟨c, hc, hxc⟩
      exact ⟨c, List.mem_cons_of_mem _ hc, hxc⟩

private lemma checkStep6B5_sound {start : ℕ} {B : List (ℕ × ℕ × List ℕ)} :
    ∀ {steps : ℕ}, checkStep6B5 start B steps = true →
      ∀ k, k < steps → noSmallDiv71 (start + 6 * k) = true → (start + 6 * k) % 5 ≠ 4 →
        inBlocks (start + 6 * k) B
  | 0, _, _, hk, _, _ => by omega
  | s + 1, h, k, hk, hnsd, h5 => by
    simp only [checkStep6B5] at h
    by_cases hks : k = s
    · subst hks
      have hb5 : (!Nat.beq ((start + 6 * k) % 5) 4) = true := by
        cases hq : Nat.beq ((start + 6 * k) % 5) 4
        · rfl
        · exact False.elim (h5 (Nat.eq_of_beq_eq_true hq))
      rw [hnsd, hb5] at h; simp only [Bool.and_self, ↓reduceIte] at h
      split at h
      · rename_i hmem; exact memBlocks_sound hmem
      · simp at h
    · have hrec : checkStep6B5 start B s = true := by
        split at h
        · split at h
          · exact h
          · simp at h
        · exact h
      exact checkStep6B5_sound hrec k (by omega) hnsd h5

private lemma mem_blocks_of_checkStep6B5 {start steps p : ℕ} {B : List (ℕ × ℕ × List ℕ)}
    (hchk : checkStep6B5 start B steps = true)
    (hlo : start ≤ p) (hhi : p < start + 6 * steps)
    (hstart6 : start % 6 = 1) (hp6 : p % 6 = 1)
    (hnsd : noSmallDiv71 p = true) (h5 : p % 5 ≠ 4) : inBlocks p B := by
  have hk : (p - start) / 6 < steps := by omega
  have heq : start + 6 * ((p - start) / 6) = p := by omega
  rw [← heq]
  exact checkStep6B5_sound hchk ((p - start) / 6) hk (heq.symm ▸ hnsd) (heq.symm ▸ h5)

private lemma inBlocks_first_le {x f l : ℕ} {blk : List ℕ} {rest : List (ℕ × ℕ × List ℕ)}
    (hok : blocksOK ((f, l, blk) :: rest) = true)
    (hin : inBlocks x ((f, l, blk) :: rest)) : f ≤ x := by
  simp only [blocksOK, Bool.and_eq_true] at hok
  rcases hin with ⟨b, hb, hxb⟩
  rcases List.mem_cons.mp hb with rfl | hbrest
  · have h1 := allList_sound hok.1.1.2 x hxb
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    exact h1.1
  · have hfb := allList_sound hok.1.2 b hbrest
    simp only [Nat.ble_eq] at hfb
    have hrest_ok : blocksOK rest = true := hok.2
    have hbx : b.1 ≤ x := by
      clear hb hfb hok
      induction rest with
      | nil => cases hbrest
      | cons c cs ih =>
        simp only [blocksOK, Bool.and_eq_true] at hrest_ok
        rcases List.mem_cons.mp hbrest with rfl | hcs
        · have h1 := allList_sound hrest_ok.1.1.2 x hxb
          simp only [Bool.and_eq_true, Nat.ble_eq] at h1
          exact h1.1
        · exact ih hcs hrest_ok.2
    exact le_trans hfb hbx

private lemma delta_p3_mono {m2 s2 delta q p3 : ℕ} (hq_le : q ≤ p3)
    (hq_def : s2 * (q + 1) < 2 * (m2 * q))
    (hq_cut : s2 * (q + 1) - delta < (2 * (m2 * q) - s2 * (q + 1)) * (q + 6))
    (hp3_def : s2 * (p3 + 1) < 2 * (m2 * p3)) :
    s2 * (p3 + 1) - delta < (2 * (m2 * p3) - s2 * (p3 + 1)) * (p3 + 6) := by
  have h1 : s2 * (q + 1) < 2 * m2 * q := by linarith
  have h2 : s2 * (p3 + 1) < 2 * m2 * p3 := by linarith
  have hD2 : s2 < 2 * m2 := by nlinarith
  have hq_pos : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    subst hq0; omega
  have hdiff : 0 ≤ ((p3 : ℤ) - q) * (((2 * (m2 : ℤ) - s2) * ((p3 : ℤ) + q + 6) - 2 * s2)) := by
    have ha : (0 : ℤ) ≤ (p3 : ℤ) - q := by omega
    have hb : (0 : ℤ) < (2 * (m2 : ℤ) - s2) * q - s2 := by zify at h1; nlinarith
    have hc : (0 : ℤ) < (2 * (m2 : ℤ) - s2) * p3 - s2 := by zify at h2; nlinarith
    have hd : (0 : ℤ) ≤ (2 * (m2 : ℤ) - s2) * 6 := by zify at hD2; nlinarith
    have he : (2 * (m2 : ℤ) - s2) * ((p3 : ℤ) + q + 6) - 2 * s2 =
        ((2 * (m2 : ℤ) - s2) * p3 - s2) + ((2 * (m2 : ℤ) - s2) * q - s2) + (2 * (m2 : ℤ) - s2) * 6 := by ring
    nlinarith
  have hq_ineq : (s2 : ℤ) * (q + 1) - delta < (2 * (m2 : ℤ) * q - s2 * (q + 1)) * (q + 6) := by
    zify [show s2 * (q + 1) ≤ 2 * (m2 * q) by omega] at hq_cut
    by_cases hs2_ge : delta ≤ s2 * (q + 1)
    · zify [hs2_ge] at hq_cut; linarith
    · have hpos : (1 : ℤ) ≤ (2 * (m2 : ℤ) * q - s2 * (q + 1)) := by zify at h1; linarith
      have hs0 : (s2 : ℤ) * (q + 1) < delta := by
        have : s2 * (q + 1) < delta := by omega
        exact_mod_cast this
      nlinarith
  have hid : ((2 * (m2 : ℤ) * p3 - s2 * (p3 + 1)) * (p3 + 6) - (s2 * (p3 + 1) - delta)) -
      ((2 * (m2 : ℤ) * q - s2 * (q + 1)) * (q + 6) - (s2 * (q + 1) - delta)) =
      ((p3 : ℤ) - q) * ((2 * (m2 : ℤ) - s2) * ((p3 : ℤ) + q + 6) - 2 * s2) := by ring
  have hp3_ineq : (s2 : ℤ) * (p3 + 1) - delta < (2 * (m2 : ℤ) * p3 - s2 * (p3 + 1)) * (p3 + 6) := by
    linarith
  have hle1 : s2 * (p3 + 1) ≤ 2 * (m2 * p3) := by omega
  by_cases hs2p : delta ≤ s2 * (p3 + 1)
  · zify [hle1, hs2p]; linarith
  · have hpos : 1 ≤ 2 * (m2 * p3) - s2 * (p3 + 1) := by omega
    have h0 : s2 * (p3 + 1) - delta = 0 := by omega
    rw [h0]; nlinarith

private lemma ab_cut_p2_contra {m1 s1 q p2 p3 p4 : ℕ}
    (hq_pos : 0 < q) (hq_le : q ≤ p2) (hp3 : p2 + 6 ≤ p3) (hp4 : p2 + 12 ≤ p4)
    (hcut : s1 * (q + 1) * (q + 7) * (q + 13) ≤ 2 * (m1 * q) * (q + 6) * (q + 12))
    (hab : 2 * (m1 * p2 * p3 * p4) < s1 * (p2 + 1) * (p3 + 1) * (p4 + 1)) : False := by
  have h1 : (p2 + 1) * q ≤ (q + 1) * p2 := by nlinarith
  have h2 : (p3 + 1) * (q + 6) ≤ (q + 7) * p3 := by nlinarith
  have h3 : (p4 + 1) * (q + 12) ≤ (q + 13) * p4 := by nlinarith
  have h12 : (p2 + 1) * (p3 + 1) * (q * (q + 6)) ≤ (q + 1) * (q + 7) * (p2 * p3) := by
    calc (p2 + 1) * (p3 + 1) * (q * (q + 6))
        = ((p2 + 1) * q) * ((p3 + 1) * (q + 6)) := by ring
      _ ≤ ((q + 1) * p2) * ((q + 7) * p3) := Nat.mul_le_mul h1 h2
      _ = (q + 1) * (q + 7) * (p2 * p3) := by ring
  have h123 : (p2 + 1) * (p3 + 1) * (p4 + 1) * (q * (q + 6) * (q + 12)) ≤
      (q + 1) * (q + 7) * (q + 13) * (p2 * p3 * p4) := by
    calc (p2 + 1) * (p3 + 1) * (p4 + 1) * (q * (q + 6) * (q + 12))
        = ((p2 + 1) * (p3 + 1) * (q * (q + 6))) * ((p4 + 1) * (q + 12)) := by ring
      _ ≤ ((q + 1) * (q + 7) * (p2 * p3)) * ((q + 13) * p4) := Nat.mul_le_mul h12 h3
      _ = (q + 1) * (q + 7) * (q + 13) * (p2 * p3 * p4) := by ring
  have hpos : 0 < q * (q + 6) * (q + 12) := Nat.mul_pos (Nat.mul_pos hq_pos (by omega)) (by omega)
  have hmul : s1 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (q * (q + 6) * (q + 12)) ≤
      2 * (m1 * p2 * p3 * p4) * (q * (q + 6) * (q + 12)) := by
    calc s1 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (q * (q + 6) * (q + 12))
        = s1 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (q * (q + 6) * (q + 12))) := by ring
      _ ≤ s1 * ((q + 1) * (q + 7) * (q + 13) * (p2 * p3 * p4)) := Nat.mul_le_mul_left s1 h123
      _ = (s1 * (q + 1) * (q + 7) * (q + 13)) * (p2 * p3 * p4) := by ring
      _ ≤ (2 * (m1 * q) * (q + 6) * (q + 12)) * (p2 * p3 * p4) := Nat.mul_le_mul_right _ hcut
      _ = 2 * (m1 * p2 * p3 * p4) * (q * (q + 6) * (q + 12)) := by ring
  have hlt : 2 * (m1 * p2 * p3 * p4) * (q * (q + 6) * (q + 12)) <
      s1 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (q * (q + 6) * (q + 12)) :=
    Nat.mul_lt_mul_of_pos_right hab hpos
  omega

private def checkP3One (m2 s2 delta q : ℕ) : Bool :=
  if Nat.beq (q % 7) 0 || Nat.beq (q % 11) 0 || Nat.beq (q % 13) 0 then true
  else
    let m3 := m2 * q
    if Nat.ble 1000000000000000000000 (m3 * (q + 6)) then true
    else
      let s3 := s2 * (q + 1)
      if Nat.ble (2 * m3) s3 then true
      else
        let D3 := 2 * m3 - s3
        if Nat.blt (s3 - delta) (D3 * (q + 6)) then true
        else !Nat.beq ((s3 - delta) % D3) 0

private lemma checkP3One_sound {m2 s2 delta q : ℕ}
    (hnd7 : q % 7 ≠ 0) (hnd11 : q % 11 ≠ 0) (hnd13 : q % 13 ≠ 0)
    (hsz : m2 * q * (q + 6) < 1000000000000000000000)
    (hdef : s2 * (q + 1) < 2 * (m2 * q))
    (hcut : (2 * (m2 * q) - s2 * (q + 1)) * (q + 6) ≤ s2 * (q + 1) - delta)
    (hmod : (s2 * (q + 1) - delta) % (2 * (m2 * q) - s2 * (q + 1)) = 0)
    (hchk : checkP3One m2 s2 delta q = true) : False := by
  simp only [checkP3One] at hchk
  have h7f : Nat.beq (q % 7) 0 = false := by
    cases h : Nat.beq (q % 7) 0
    · rfl
    · exact False.elim (hnd7 (Nat.eq_of_beq_eq_true h))
  have h11f : Nat.beq (q % 11) 0 = false := by
    cases h : Nat.beq (q % 11) 0
    · rfl
    · exact False.elim (hnd11 (Nat.eq_of_beq_eq_true h))
  have h13f : Nat.beq (q % 13) 0 = false := by
    cases h : Nat.beq (q % 13) 0
    · rfl
    · exact False.elim (hnd13 (Nat.eq_of_beq_eq_true h))
  rw [h7f, h11f, h13f] at hchk
  simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hchk
  split at hchk
  · rename_i hbig; simp only [Nat.ble_eq] at hbig; omega
  · split at hchk
    · rename_i hnd; simp only [Nat.ble_eq] at hnd; omega
    · split at hchk
      · rename_i hcut'; simp only [Nat.blt_eq] at hcut'; omega
      · simp only [Bool.not_eq_true'] at hchk
        have hbeq : Nat.beq ((s2 * (q + 1) - delta) % (2 * (m2 * q) - s2 * (q + 1))) 0 = true :=
          Nat.beq_eq.mpr hmod
        rw [hbeq] at hchk; cases hchk

private def checkP3Bin30 (m2 s2 delta start : ℕ) : ℕ → Bool
  | 0 => checkP3One m2 s2 delta start && checkP3One m2 s2 delta (start + 6) && checkP3One m2 s2 delta (start + 12)
  | d + 1 =>
    let m3 := m2 * start
    if Nat.ble 1000000000000000000000 (m3 * (start + 6)) then true
    else
      let s3 := s2 * (start + 1)
      if Nat.blt s3 (2 * m3) && Nat.blt (s3 - delta) ((2 * m3 - s3) * (start + 6)) then true
      else checkP3Bin30 m2 s2 delta start d && checkP3Bin30 m2 s2 delta (start + 30 * 2 ^ d) d

private lemma checkP3Bin30_sound {m2 s2 delta p3 : ℕ}
    (hnd7 : p3 % 7 ≠ 0) (hnd11 : p3 % 11 ≠ 0) (hnd13 : p3 % 13 ≠ 0)
    (hsz : m2 * p3 * (p3 + 6) < 1000000000000000000000)
    (hdef : s2 * (p3 + 1) < 2 * (m2 * p3))
    (hcut : (2 * (m2 * p3) - s2 * (p3 + 1)) * (p3 + 6) ≤ s2 * (p3 + 1) - delta)
    (hmod : (s2 * (p3 + 1) - delta) % (2 * (m2 * p3) - s2 * (p3 + 1)) = 0)
    (hm30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13) :
    ∀ (d start : ℕ), start % 30 = 1 → start ≤ p3 → p3 < start + 30 * 2 ^ d →
      checkP3Bin30 m2 s2 delta start d = true → False := by
  intro d
  induction d with
  | zero =>
    intro start hs30 hlo hhi hchk
    simp only [checkP3Bin30, Bool.and_eq_true] at hchk
    have hcases : p3 = start ∨ p3 = start + 6 ∨ p3 = start + 12 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact checkP3One_sound hnd7 hnd11 hnd13 hsz hdef hcut hmod hchk.1.1
    · exact checkP3One_sound hnd7 hnd11 hnd13 hsz hdef hcut hmod hchk.1.2
    · exact checkP3One_sound hnd7 hnd11 hnd13 hsz hdef hcut hmod hchk.2
  | succ k ih =>
    intro start hs30 hlo hhi hchk
    simp only [checkP3Bin30] at hchk
    split at hchk
    · rename_i hbig
      simp only [Nat.ble_eq] at hbig
      have hle : m2 * start * (start + 6) ≤ m2 * p3 * (p3 + 6) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m2 hlo) (by omega)
      omega
    · split at hchk
      · rename_i hcutf
        simp only [Bool.and_eq_true, Nat.blt_eq] at hcutf
        have hcontra := delta_p3_mono hlo hcutf.1 hcutf.2 hdef
        omega
      · simp only [Bool.and_eq_true] at hchk
        have hmid_mod : (start + 30 * 2 ^ k) % 30 = 1 := by omega
        have h2pow : 30 * 2 ^ (k + 1) = 30 * 2 ^ k + 30 * 2 ^ k := by rw [pow_succ]; ring
        by_cases hlt : p3 < start + 30 * 2 ^ k
        · exact ih start hs30 hlo hlt hchk.1
        · exact ih (start + 30 * 2 ^ k) hmid_mod (by omega) (by omega) hchk.2

private def checkP3From (m2 s2 p2 delta d : ℕ) : Bool :=
  let D2 := 2 * m2 - s2
  let lo := max (p2 + 6) (s2 / D2 + 1)
  let start := ((lo - 1) / 30) * 30 + 1
  let endP := start + 30 * 2 ^ d
  let m3e := m2 * endP
  let s3e := s2 * (endP + 1)
  let endOK :=
    Nat.ble 1000000000000000000000 (m3e * (endP + 6)) ||
    (Nat.blt s3e (2 * m3e) && Nat.blt (s3e - delta) ((2 * m3e - s3e) * (endP + 6)))
  endOK && checkP3Bin30 m2 s2 delta start d

private lemma checkP3From_sound {m2 s2 p2 p3 delta d : ℕ}
    (hp23 : p2 + 6 ≤ p3)
    (hnd7 : p3 % 7 ≠ 0) (hnd11 : p3 % 11 ≠ 0) (hnd13 : p3 % 13 ≠ 0)
    (hsz : m2 * p3 * (p3 + 6) < 1000000000000000000000)
    (hdef2 : s2 < 2 * m2)
    (hdef3 : s2 * (p3 + 1) < 2 * (m2 * p3))
    (hcut : (2 * (m2 * p3) - s2 * (p3 + 1)) * (p3 + 6) ≤ s2 * (p3 + 1) - delta)
    (hmod : (s2 * (p3 + 1) - delta) % (2 * (m2 * p3) - s2 * (p3 + 1)) = 0)
    (hm30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hchk : checkP3From m2 s2 p2 delta d = true) : False := by
  simp only [checkP3From, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  set D2 := 2 * m2 - s2
  set lo := max (p2 + 6) (s2 / D2 + 1)
  set start := ((lo - 1) / 30) * 30 + 1
  set endP := start + 30 * 2 ^ d
  have hD2_pos : 0 < D2 := by omega
  have hs2_lt : s2 < D2 * p3 := by
    have : s2 * p3 + s2 < 2 * m2 * p3 := by linarith
    have hmul : D2 * p3 + s2 * p3 = 2 * m2 * p3 := by
      dsimp only [D2]; zify [show s2 ≤ 2 * m2 by omega]; ring
    omega
  have hdiv_lt : s2 / D2 < p3 := by
    have h1 := Nat.div_mul_le_self s2 D2
    have : D2 * (s2 / D2) < D2 * p3 := by linarith
    exact Nat.lt_of_mul_lt_mul_left this
  have hlo_le : lo ≤ p3 := max_le hp23 (by omega)
  have hlo_pos : 1 ≤ lo := le_trans (by omega : 1 ≤ p2 + 6) (le_max_left _ _)
  have hstart_le : start ≤ p3 := by omega
  have hstart30 : start % 30 = 1 := by omega
  by_cases hlt : p3 < endP
  · exact checkP3Bin30_sound hnd7 hnd11 hnd13 hsz hdef3 hcut hmod hm30 d start hstart30 hstart_le hlt hchk.2
  · have hge : endP ≤ p3 := Nat.le_of_not_lt hlt
    rcases hchk.1 with hbig | ⟨he_def, he_cut⟩
    · have hle : m2 * endP * (endP + 6) ≤ m2 * p3 * (p3 + 6) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m2 hge) (by omega)
      omega
    · have hcontra := delta_p3_mono hge he_def he_cut hdef3
      omega

private def checkP2List (m1 s1 p1 delta d : ℕ) : List ℕ → Bool
  | [] => true
  | p2 :: rest =>
    if Nat.ble p2 p1 then checkP2List m1 s1 p1 delta d rest
    else
      let m2 := m1 * p2
      if Nat.ble 1000000000000000000000 (m2 * (p2 + 6) * (p2 + 12)) then true
      else if Nat.ble (s1 * (p2 + 1) * (p2 + 7) * (p2 + 13)) (2 * m2 * (p2 + 6) * (p2 + 12)) then true
      else
        let s2 := s1 * (p2 + 1)
        if Nat.ble (2 * m2) s2 then checkP2List m1 s1 p1 delta d rest
        else if checkP3From m2 s2 p2 delta d then checkP2List m1 s1 p1 delta d rest
        else false

private lemma checkP2List_sound {m1 s1 p1 p2 p3 p4 delta d : ℕ}
    (hp12 : p1 < p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hnd7 : p3 % 7 ≠ 0) (hnd11 : p3 % 11 ≠ 0) (hnd13 : p3 % 13 ≠ 0)
    (hm30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hsz2 : m1 * p2 * (p2 + 6) * (p2 + 12) < 1000000000000000000000)
    (hsz3 : m1 * p2 * p3 * (p3 + 6) < 1000000000000000000000)
    (hab : 2 * (m1 * p2 * p3 * p4) < s1 * (p2 + 1) * (p3 + 1) * (p4 + 1))
    (hdef2 : s1 * (p2 + 1) < 2 * (m1 * p2))
    (hdef3 : s1 * (p2 + 1) * (p3 + 1) < 2 * (m1 * p2 * p3))
    (hcut : (2 * (m1 * p2 * p3) - s1 * (p2 + 1) * (p3 + 1)) * (p3 + 6) ≤ s1 * (p2 + 1) * (p3 + 1) - delta)
    (hmod : (s1 * (p2 + 1) * (p3 + 1) - delta) % (2 * (m1 * p2 * p3) - s1 * (p2 + 1) * (p3 + 1)) = 0) :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) → (∀ x ∈ L, 0 < x) → p2 ∈ L →
      checkP2List m1 s1 p1 delta d L = true → False
  | [], _, _, hmem, _ => by cases hmem
  | q :: rest, hpw, hposL, hmem, hchk => by
    rw [List.pairwise_cons] at hpw
    have hq_pos : 0 < q := hposL q List.mem_cons_self
    have hpos_rest : ∀ x ∈ rest, 0 < x := fun x hx => hposL x (List.mem_cons_of_mem q hx)
    have hq_le : q ≤ p2 := by
      rcases List.mem_cons.mp hmem with rfl | hmr
      · exact le_refl _
      · exact le_of_lt (hpw.1 p2 hmr)
    simp only [checkP2List] at hchk
    split at hchk
    · rename_i hle
      simp only [Nat.ble_eq] at hle
      rcases List.mem_cons.mp hmem with rfl | hmr
      · omega
      · exact checkP2List_sound hp12 hp23 hp34 hnd7 hnd11 hnd13 hm30 hsz2 hsz3 hab hdef2 hdef3 hcut hmod hpw.2 hpos_rest hmr hchk
    · split at hchk
      · rename_i hbig
        simp only [Nat.ble_eq] at hbig
        have hle : m1 * q * (q + 6) * (q + 12) ≤ m1 * p2 * (p2 + 6) * (p2 + 12) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m1 hq_le) (by omega)) (by omega)
        omega
      · split at hchk
        · rename_i habcut
          simp only [Nat.ble_eq] at habcut
          exact ab_cut_p2_contra hq_pos hq_le hp23 (by omega) habcut hab
        · split at hchk
          · rename_i hnd
            simp only [Nat.ble_eq] at hnd
            rcases List.mem_cons.mp hmem with rfl | hmr
            · omega
            · exact checkP2List_sound hp12 hp23 hp34 hnd7 hnd11 hnd13 hm30 hsz2 hsz3 hab hdef2 hdef3 hcut hmod hpw.2 hpos_rest hmr hchk
          · split at hchk
            · rename_i hfrom
              rcases List.mem_cons.mp hmem with rfl | hmr
              · exact checkP3From_sound hp23 hnd7 hnd11 hnd13 hsz3 hdef2 hdef3 hcut hmod hm30 hfrom
              · exact checkP2List_sound hp12 hp23 hp34 hnd7 hnd11 hnd13 hm30 hsz2 hsz3 hab hdef2 hdef3 hcut hmod hpw.2 hpos_rest hmr hchk
            · simp at hchk

private def checkP2Blocks (m1 s1 p1 delta d : ℕ) : List (ℕ × ℕ × List ℕ) → Bool
  | [] => true
  | (firstP, lastP, blk) :: rest =>
    if Nat.ble lastP p1 then checkP2Blocks m1 s1 p1 delta d rest
    else
      let m2f := m1 * firstP
      if Nat.ble 1000000000000000000000 (m2f * (firstP + 6) * (firstP + 12)) then true
      else if Nat.ble (s1 * (firstP + 1) * (firstP + 7) * (firstP + 13)) (2 * m2f * (firstP + 6) * (firstP + 12)) then true
      else if checkP2List m1 s1 p1 delta d blk then checkP2Blocks m1 s1 p1 delta d rest
      else false

private lemma checkP2Blocks_sound {m1 s1 p1 p2 p3 p4 delta d : ℕ}
    (hp12 : p1 < p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hnd7 : p3 % 7 ≠ 0) (hnd11 : p3 % 11 ≠ 0) (hnd13 : p3 % 13 ≠ 0)
    (hm30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hsz2 : m1 * p2 * (p2 + 6) * (p2 + 12) < 1000000000000000000000)
    (hsz3 : m1 * p2 * p3 * (p3 + 6) < 1000000000000000000000)
    (hab : 2 * (m1 * p2 * p3 * p4) < s1 * (p2 + 1) * (p3 + 1) * (p4 + 1))
    (hdef2 : s1 * (p2 + 1) < 2 * (m1 * p2))
    (hdef3 : s1 * (p2 + 1) * (p3 + 1) < 2 * (m1 * p2 * p3))
    (hcut : (2 * (m1 * p2 * p3) - s1 * (p2 + 1) * (p3 + 1)) * (p3 + 6) ≤ s1 * (p2 + 1) * (p3 + 1) - delta)
    (hmod : (s1 * (p2 + 1) * (p3 + 1) - delta) % (2 * (m1 * p2 * p3) - s1 * (p2 + 1) * (p3 + 1)) = 0) :
    ∀ {B2 : List (ℕ × ℕ × List ℕ)}, blocksOK B2 = true → (∀ b ∈ B2, 0 < b.1) →
      inBlocks p2 B2 → checkP2Blocks m1 s1 p1 delta d B2 = true → False
  | [], _, _, hin, _ => by rcases hin with ⟨_, hb, _⟩; cases hb
  | (f, l, blk) :: rest, hok, hposB, hin, hchk => by
    have hf_le : f ≤ p2 := inBlocks_first_le hok hin
    have hf_pos : 0 < f := hposB (f, l, blk) List.mem_cons_self
    have hpos_rest : ∀ b ∈ rest, 0 < b.1 := fun b hb => hposB b (List.mem_cons_of_mem _ hb)
    simp only [blocksOK, Bool.and_eq_true] at hok
    have hsort : blk.Pairwise (· < ·) := isSorted_pairwise hok.1.1.1
    have hblk_bnd : ∀ x ∈ blk, f ≤ x ∧ x ≤ l := by
      intro x hx
      have h1 := allList_sound hok.1.1.2 x hx
      simp only [Bool.and_eq_true, Nat.ble_eq] at h1
      exact h1
    have hblk_pos : ∀ x ∈ blk, 0 < x := fun x hx => lt_of_lt_of_le hf_pos (hblk_bnd x hx).1
    have hcases : p2 ∈ blk ∨ inBlocks p2 rest := by
      rcases hin with ⟨b, hb, hpb⟩
      rcases List.mem_cons.mp hb with rfl | hbrest
      · exact Or.inl hpb
      · exact Or.inr ⟨b, hbrest, hpb⟩
    simp only [checkP2Blocks] at hchk
    split at hchk
    · rename_i hlp1
      simp only [Nat.ble_eq] at hlp1
      rcases hcases with hmem | hrest
      · have := (hblk_bnd p2 hmem).2; omega
      · exact checkP2Blocks_sound hp12 hp23 hp34 hnd7 hnd11 hnd13 hm30 hsz2 hsz3 hab hdef2 hdef3 hcut hmod hok.2 hpos_rest hrest hchk
    · split at hchk
      · rename_i hbig
        simp only [Nat.ble_eq] at hbig
        have hle : m1 * f * (f + 6) * (f + 12) ≤ m1 * p2 * (p2 + 6) * (p2 + 12) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m1 hf_le) (by omega)) (by omega)
        omega
      · split at hchk
        · rename_i habcut
          simp only [Nat.ble_eq] at habcut
          exact ab_cut_p2_contra hf_pos hf_le hp23 (by omega) habcut hab
        · split at hchk
          · rename_i hblk_ok
            rcases hcases with hmem | hrest
            · exact checkP2List_sound hp12 hp23 hp34 hnd7 hnd11 hnd13 hm30 hsz2 hsz3 hab hdef2 hdef3 hcut hmod hsort hblk_pos hmem hblk_ok
            · exact checkP2Blocks_sound hp12 hp23 hp34 hnd7 hnd11 hnd13 hm30 hsz2 hsz3 hab hdef2 hdef3 hcut hmod hok.2 hpos_rest hrest hchk
          · simp at hchk

private def checkP1List (B sB delta d : ℕ) (B2 : List (ℕ × ℕ × List ℕ)) : List ℕ → Bool
  | [] => true
  | p1 :: rest =>
    if checkP2Blocks (B * p1) (sB * (p1 + 1)) p1 delta d B2 then checkP1List B sB delta d B2 rest else false

private lemma elim_p1_blocks {B sB p1 p2 p3 p4 delta d : ℕ} {B2 : List (ℕ × ℕ × List ℕ)}
    (hp12 : p1 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hm30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hnd7 : p3 % 7 ≠ 0) (hnd11 : p3 % 11 ≠ 0) (hnd13 : p3 % 13 ≠ 0)
    (hnlt : B * p1 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (B * p1 * p2 * p3 * p4) + delta)
    (hdef2 : sB * (p1 + 1) * (p2 + 1) < 2 * (B * p1 * p2))
    (hdef3 : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (B * p1 * p2 * p3))
    (hB2ok : blocksOK B2 = true) (hB2pos : ∀ b ∈ B2, 0 < b.1)
    (hp2B : inBlocks p2 B2)
    (hchk : checkP2Blocks (B * p1) (sB * (p1 + 1)) p1 delta d B2 = true)
    (hdelta : 0 < delta := by decide) : False := by
  have hsz2 : B * p1 * p2 * (p2 + 6) * (p2 + 12) < 1000000000000000000000 := by
    have hle : B * p1 * p2 * (p2 + 6) * (p2 + 12) ≤ B * p1 * p2 * p3 * p4 := by
      have h1 : (p2 + 6) * (p2 + 12) ≤ p3 * p4 := Nat.mul_le_mul hp23 (by omega)
      calc B * p1 * p2 * (p2 + 6) * (p2 + 12)
          = (B * p1 * p2) * ((p2 + 6) * (p2 + 12)) := by ring
        _ ≤ (B * p1 * p2) * (p3 * p4) := Nat.mul_le_mul_left _ h1
        _ = B * p1 * p2 * p3 * p4 := by ring
    omega
  have hsz3 : B * p1 * p2 * p3 * (p3 + 6) < 1000000000000000000000 := by
    have hle : B * p1 * p2 * p3 * (p3 + 6) ≤ B * p1 * p2 * p3 * p4 :=
      Nat.mul_le_mul_left _ hp34
    omega
  have hab : 2 * (B * p1 * p2 * p3 * p4) < sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
    rw [hsig]; omega
  set m3 := B * p1 * p2 * p3
  set s3 := sB * (p1 + 1) * (p2 + 1) * (p3 + 1)
  have hdelta_le_s3 : delta ≤ s3 := by
    have heq : s3 * p4 + s3 = 2 * m3 * p4 + delta := by
      calc s3 * p4 + s3 = s3 * (p4 + 1) := by ring
        _ = 2 * (m3 * p4) + delta := hsig
        _ = 2 * m3 * p4 + delta := by ring
    have : s3 * p4 ≤ 2 * m3 * p4 := Nat.mul_le_mul_right p4 (by omega)
    omega
  have hDp4 : (2 * m3 - s3) * p4 = s3 - delta := by
    have heq : s3 * p4 + s3 = 2 * m3 * p4 + delta := by
      calc s3 * p4 + s3 = s3 * (p4 + 1) := by ring
        _ = 2 * (m3 * p4) + delta := hsig
        _ = 2 * m3 * p4 + delta := by ring
    zify [show s3 ≤ 2 * m3 by omega, hdelta_le_s3]
    zify at heq
    linarith
  have hcut : (2 * m3 - s3) * (p3 + 6) ≤ s3 - delta := by
    calc (2 * m3 - s3) * (p3 + 6) ≤ (2 * m3 - s3) * p4 := Nat.mul_le_mul_left _ hp34
      _ = s3 - delta := hDp4
  have hmod : (s3 - delta) % (2 * m3 - s3) = 0 := by
    rw [← hDp4, Nat.mul_mod_right]
  exact checkP2Blocks_sound (by omega) hp23 hp34 hnd7 hnd11 hnd13 hm30 hsz2 hsz3 hab hdef2 hdef3 hcut hmod hB2ok hB2pos hp2B hchk

private lemma elim_p1_list {B sB p1 p2 p3 p4 delta d : ℕ} {B2 : List (ℕ × ℕ × List ℕ)} {L1 : List ℕ}
    (hp12 : p1 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hm30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hnd7 : p3 % 7 ≠ 0) (hnd11 : p3 % 11 ≠ 0) (hnd13 : p3 % 13 ≠ 0)
    (hnlt : B * p1 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (B * p1 * p2 * p3 * p4) + delta)
    (hdef2 : sB * (p1 + 1) * (p2 + 1) < 2 * (B * p1 * p2))
    (hdef3 : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (B * p1 * p2 * p3))
    (hB2ok : blocksOK B2 = true) (hB2pos : ∀ b ∈ B2, 0 < b.1)
    (hp2B : inBlocks p2 B2)
    (hp1L : p1 ∈ L1) (hchk : checkP1List B sB delta d B2 L1 = true)
    (hdelta : 0 < delta := by decide) : False := by
  induction L1 with
  | nil => cases hp1L
  | cons q rest ih =>
    simp only [checkP1List] at hchk
    split at hchk
    · rename_i hq
      rcases List.mem_cons.mp hp1L with rfl | hmr
      · exact elim_p1_blocks hp12 hp23 hp34 hm30 hnd7 hnd11 hnd13 hnlt hsig hdef2 hdef3 hB2ok hB2pos hp2B hq hdelta
      · exact ih hmr hchk
    · simp at hchk

-- Size-only checker for bases (6,4) and (10,2)
private def checkP2SizeList (m1 s1 p1 : ℕ) : List ℕ → Bool
  | [] => true
  | p2 :: rest =>
    if Nat.ble p2 p1 then checkP2SizeList m1 s1 p1 rest
    else
      let m2 := m1 * p2
      if Nat.ble 1000000000000000000000 (m2 * (p2 + 6) * (p2 + 12)) then true
      else
        let s2 := s1 * (p2 + 1)
        if Nat.ble (2 * m2) s2 then checkP2SizeList m1 s1 p1 rest
        else
          let lo := max (p2 + 6) (s2 / (2 * m2 - s2) + 1)
          if Nat.ble 1000000000000000000000 (m2 * lo * (lo + 6)) then checkP2SizeList m1 s1 p1 rest
          else false

private lemma checkP2SizeList_sound {m1 s1 p1 p2 p3 : ℕ}
    (hp12 : p1 < p2) (hp23 : p2 + 6 ≤ p3)
    (hsz2 : m1 * p2 * (p2 + 6) * (p2 + 12) < 1000000000000000000000)
    (hsz3 : m1 * p2 * p3 * (p3 + 6) < 1000000000000000000000)
    (hdef2 : s1 * (p2 + 1) < 2 * (m1 * p2))
    (hdef3 : s1 * (p2 + 1) * (p3 + 1) < 2 * (m1 * p2 * p3)) :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) → p2 ∈ L → checkP2SizeList m1 s1 p1 L = true → False
  | [], _, hmem, _ => by cases hmem
  | q :: rest, hpw, hmem, hchk => by
    rw [List.pairwise_cons] at hpw
    have hq_le : q ≤ p2 := by
      rcases List.mem_cons.mp hmem with rfl | hmr
      · exact le_refl _
      · exact le_of_lt (hpw.1 p2 hmr)
    simp only [checkP2SizeList] at hchk
    split at hchk
    · rename_i hle; simp only [Nat.ble_eq] at hle
      rcases List.mem_cons.mp hmem with rfl | hmr
      · omega
      · exact checkP2SizeList_sound hp12 hp23 hsz2 hsz3 hdef2 hdef3 hpw.2 hmr hchk
    · split at hchk
      · rename_i hbig; simp only [Nat.ble_eq] at hbig
        have hle : m1 * q * (q + 6) * (q + 12) ≤ m1 * p2 * (p2 + 6) * (p2 + 12) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m1 hq_le) (by omega)) (by omega)
        omega
      · split at hchk
        · rename_i hnd; simp only [Nat.ble_eq] at hnd
          rcases List.mem_cons.mp hmem with rfl | hmr
          · omega
          · exact checkP2SizeList_sound hp12 hp23 hsz2 hsz3 hdef2 hdef3 hpw.2 hmr hchk
        · split at hchk
          · rename_i hlo_big
            simp only [Nat.ble_eq] at hlo_big
            rcases List.mem_cons.mp hmem with rfl | hmr
            · set m2 := m1 * p2
              set s2 := s1 * (p2 + 1)
              set D2 := 2 * m2 - s2
              have hD2_pos : 0 < D2 := by omega
              have hs2_lt : s2 < D2 * p3 := by
                have : s2 * p3 + s2 < 2 * m2 * p3 := by linarith
                have hmul : D2 * p3 + s2 * p3 = 2 * m2 * p3 := by
                  dsimp only [D2]; zify [show s2 ≤ 2 * m2 by omega]; ring
                omega
              have hdiv_lt : s2 / D2 < p3 := by
                have h1 := Nat.div_mul_le_self s2 D2
                have : D2 * (s2 / D2) < D2 * p3 := by linarith
                exact Nat.lt_of_mul_lt_mul_left this
              have hlo_le : max (p2 + 6) (s2 / D2 + 1) ≤ p3 := max_le hp23 (by omega)
              have hle : m2 * max (p2 + 6) (s2 / D2 + 1) * (max (p2 + 6) (s2 / D2 + 1) + 6) ≤ m2 * p3 * (p3 + 6) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left m2 hlo_le) (by omega)
              omega
            · exact checkP2SizeList_sound hp12 hp23 hsz2 hsz3 hdef2 hdef3 hpw.2 hmr hchk
          · simp at hchk

private def checkBaseSizeOnly (B sB : ℕ) (L1 : List ℕ) (B2 : List (ℕ × ℕ × List ℕ)) : Bool :=
  allList (fun p1 => allList (fun b => checkP2SizeList (B * p1) (sB * (p1 + 1)) p1 b.2.2) B2) L1

private lemma checkBaseSizeOnly_sound {B sB p1 p2 p3 p4 : ℕ}
    {L1 : List ℕ} {B2 : List (ℕ × ℕ × List ℕ)}
    (hp12 : p1 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hnlt : B * p1 * p2 * p3 * p4 < 1000000000000000000000)
    (hdef2 : sB * (p1 + 1) * (p2 + 1) < 2 * (B * p1 * p2))
    (hdef3 : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (B * p1 * p2 * p3))
    (hp1L : p1 ∈ L1) (hB2ok : blocksOK B2 = true) (hp2B : inBlocks p2 B2)
    (hchk : checkBaseSizeOnly B sB L1 B2 = true) : False := by
  have hsz2 : B * p1 * p2 * (p2 + 6) * (p2 + 12) < 1000000000000000000000 := by
    have hle : B * p1 * p2 * (p2 + 6) * (p2 + 12) ≤ B * p1 * p2 * p3 * p4 := by
      have h1 : (p2 + 6) * (p2 + 12) ≤ p3 * p4 := Nat.mul_le_mul hp23 (by omega)
      calc B * p1 * p2 * (p2 + 6) * (p2 + 12)
          = (B * p1 * p2) * ((p2 + 6) * (p2 + 12)) := by ring
        _ ≤ (B * p1 * p2) * (p3 * p4) := Nat.mul_le_mul_left _ h1
        _ = B * p1 * p2 * p3 * p4 := by ring
    omega
  have hsz3 : B * p1 * p2 * p3 * (p3 + 6) < 1000000000000000000000 := by
    have hle : B * p1 * p2 * p3 * (p3 + 6) ≤ B * p1 * p2 * p3 * p4 :=
      Nat.mul_le_mul_left _ hp34
    omega
  have hp1_ok := allList_sound hchk p1 hp1L
  rcases hp2B with ⟨b, hb, hp2b⟩
  have hb_chk := allList_sound hp1_ok b hb
  have hsort : b.2.2.Pairwise (· < ·) := by
    clear hp1_ok hb_chk hchk
    induction B2 with
    | nil => cases hb
    | cons c cs ih =>
      simp only [blocksOK, Bool.and_eq_true] at hB2ok
      rcases List.mem_cons.mp hb with rfl | hcs
      · exact isSorted_pairwise hB2ok.1.1.1
      · exact ih hB2ok.2 hcs
  exact checkP2SizeList_sound (by omega) hp23 hsz2 hsz3 hdef2 hdef3 hsort hp2b hb_chk

/- ### Part 4: Prime tables (`P1_list`, `P2_blocks`) and kernel-verified elimination -/

private def P1_list : List ℕ := [241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907]

private def P2_b0 : ℕ × ℕ × List ℕ := (241, 337, [241, 271, 277, 283, 307, 313, 331, 337])
private def P2_b1 : ℕ × ℕ × List ℕ := (367, 487, [367, 373, 397, 421, 433, 457, 463, 487])
private def P2_b2 : ℕ × ℕ × List ℕ := (523, 613, [523, 541, 547, 571, 577, 601, 607, 613])
private def P2_b3 : ℕ × ℕ × List ℕ := (631, 751, [631, 643, 661, 673, 691, 727, 733, 751])
private def P2_b4 : ℕ × ℕ × List ℕ := (757, 907, [757, 787, 811, 823, 853, 877, 883, 907])
private def P2_b5 : ℕ × ℕ × List ℕ := (937, 1063, [937, 967, 991, 997, 1021, 1033, 1051, 1063])
private def P2_b6 : ℕ × ℕ × List ℕ := (1087, 1213, [1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213])
private def P2_b7 : ℕ × ℕ × List ℕ := (1231, 1381, [1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381])
private def P2_b8 : ℕ × ℕ × List ℕ := (1423, 1567, [1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567])
private def P2_b9 : ℕ × ℕ × List ℕ := (1597, 1741, [1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741])
private def P2_b10 : ℕ × ℕ × List ℕ := (1747, 1867, [1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867])
private def P2_b11 : ℕ × ℕ × List ℕ := (1873, 2053, [1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053])
private def P2_b12 : ℕ × ℕ × List ℕ := (2083, 2221, [2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221])
private def P2_b13 : ℕ × ℕ × List ℕ := (2251, 2371, [2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371])
private def P2_b14 : ℕ × ℕ × List ℕ := (2377, 2551, [2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551])
private def P2_b15 : ℕ × ℕ × List ℕ := (2557, 2707, [2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707])
private def P2_b16 : ℕ × ℕ × List ℕ := (2713, 2851, [2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851])
private def P2_b17 : ℕ × ℕ × List ℕ := (2857, 3061, [2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061])
private def P2_b18 : ℕ × ℕ × List ℕ := (3067, 3271, [3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271])
private def P2_b19 : ℕ × ℕ × List ℕ := (3301, 3391, [3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391])
private def P2_b20 : ℕ × ℕ × List ℕ := (3433, 3571, [3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571])
private def P2_b21 : ℕ × ℕ × List ℕ := (3583, 3691, [3583, 3607, 3613, 3631, 3637, 3643, 3673, 3691])
private def P2_b22 : ℕ × ℕ × List ℕ := (3697, 3877, [3697, 3727, 3733, 3793, 3823, 3847, 3853, 3877])
private def P2_b23 : ℕ × ℕ × List ℕ := (3907, 4051, [3907, 3931, 3943, 3967, 4003, 4021, 4027, 4051])
private def P2_b24 : ℕ × ℕ × List ℕ := (4057, 4243, [4057, 4093, 4111, 4153, 4177, 4201, 4231, 4243])
private def P2_b25 : ℕ × ℕ × List ℕ := (4261, 4441, [4261, 4273, 4297, 4327, 4357, 4363, 4423, 4441])
private def P2_b26 : ℕ × ℕ × List ℕ := (4447, 4597, [4447, 4483, 4507, 4513, 4561, 4567, 4591, 4597])
private def P2_b27 : ℕ × ℕ × List ℕ := (4603, 4801, [4603, 4621, 4651, 4657, 4663, 4723, 4783, 4801])
private def P2_b28 : ℕ × ℕ × List ℕ := (4813, 4987, [4813, 4831, 4861, 4903, 4933, 4951, 4957, 4987])
private def P2_b29 : ℕ × ℕ × List ℕ := (4993, 4993, [4993])
private def P2_blocks : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2, P2_b3, P2_b4, P2_b5, P2_b6, P2_b7, P2_b8, P2_b9, P2_b10, P2_b11, P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_blocks_ok : blocksOK P2_blocks = true := by decide

private lemma P2_blocks_pos : ∀ b ∈ P2_blocks, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_blocks = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma P2_mem_check_0 : checkStep6B5 241 P2_blocks 160 = true := by decide
private lemma P2_mem_check_1 : checkStep6B5 1201 P2_blocks 160 = true := by decide
private lemma P2_mem_check_2 : checkStep6B5 2161 P2_blocks 160 = true := by decide
private lemma P2_mem_check_3 : checkStep6B5 3121 P2_blocks 160 = true := by decide
private lemma P2_mem_check_4 : checkStep6B5 4081 P2_blocks 153 = true := by decide

private lemma mem_P1_of_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hm3 : p % 3 = 1) (hm5 : p % 5 ≠ 4) (hlo : 227 ≤ p) (hhi : p < 921) : p ∈ P1_list := by
  have hhp : p % 6 = 1 := by rcases hodd with ⟨a, rfl⟩; omega
  have hnsd : noSmallDiv71 p = true := noSmallDiv71_of_prime hp hlo
  have hchk : allList (fun k =>
      let n := 229 + 6 * k
      if noSmallDiv71 n && !Nat.beq (n % 5) 4 then memNat n P1_list else true) (List.range 116) = true := by decide
  have hk : (p - 229) / 6 < 116 := by omega
  have heq : 229 + 6 * ((p - 229) / 6) = p := by omega
  have h1 := allList_sound hchk ((p - 229) / 6) (List.mem_range.mpr hk)
  dsimp only at h1
  rw [heq, hnsd] at h1
  have hb5 : (!Nat.beq (p % 5) 4) = true := by
    cases h : Nat.beq (p % 5) 4
    · rfl
    · exact False.elim (hm5 (Nat.eq_of_beq_eq_true h))
  rw [hb5] at h1
  simp only [Bool.and_self, ↓reduceIte] at h1
  exact memNat_sound h1

private lemma mem_P2_of_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hm3 : p % 3 = 1) (hm5 : p % 5 ≠ 4) (hlo : 241 ≤ p) (hhi : p < 4995) : inBlocks p P2_blocks := by
  have hnsd : noSmallDiv71 p = true := noSmallDiv71_of_prime hp (by omega)
  have hp6 : p % 6 = 1 := by rcases hodd with ⟨a, rfl⟩; omega
  if h0 : p < 1201 then
    exact mem_blocks_of_checkStep6B5 P2_mem_check_0 hlo (by omega) (by decide) hp6 hnsd hm5
  else if h1 : p < 2161 then
    exact mem_blocks_of_checkStep6B5 P2_mem_check_1 (by omega) (by omega) (by decide) hp6 hnsd hm5
  else if h2 : p < 3121 then
    exact mem_blocks_of_checkStep6B5 P2_mem_check_2 (by omega) (by omega) (by decide) hp6 hnsd hm5
  else if h3 : p < 4081 then
    exact mem_blocks_of_checkStep6B5 P2_mem_check_3 (by omega) (by omega) (by decide) hp6 hnsd hm5
  else
    exact mem_blocks_of_checkStep6B5 P2_mem_check_4 (by omega) (by omega) (by decide) hp6 hnsd hm5

private lemma chk_size_6_4 : checkBaseSizeOnly 91822828125 182848284512 P1_list P2_blocks = true := by decide
private lemma chk_size_10_2 : checkBaseSizeOnly 108486328125 216015620576 P1_list P2_blocks = true := by decide

private lemma chk_4_4_d2 : checkP1List 3672913125 7311684512 2 3 P2_blocks P1_list = true := by decide
private lemma chk_4_4_d14 : checkP1List 3672913125 7311684512 14 3 P2_blocks P1_list = true := by decide
private lemma chk_8_2_d14 : checkP1List 4339453125 8640620576 14 1 P2_blocks P1_list = true := by decide

private def P1_4_2_b0 : List ℕ := [433]

private lemma chk_4_2_b0 : checkP1List 6943125 13820576 14 9 P2_blocks P1_4_2_b0 = true := by decide

private def P1_4_2_b1 : List ℕ := [457]

private lemma chk_4_2_b1 : checkP1List 6943125 13820576 14 9 P2_blocks P1_4_2_b1 = true := by decide

private def P1_4_2_b2 : List ℕ := [463]

private lemma chk_4_2_b2 : checkP1List 6943125 13820576 14 9 P2_blocks P1_4_2_b2 = true := by decide

private def P1_4_2_b3 : List ℕ := [487, 523]

private lemma chk_4_2_b3 : checkP1List 6943125 13820576 14 9 P2_blocks P1_4_2_b3 = true := by decide

private def P1_4_2_b4 : List ℕ := [541, 547, 571]

private lemma chk_4_2_b4 : checkP1List 6943125 13820576 14 9 P2_blocks P1_4_2_b4 = true := by decide

private def P1_4_2_b5 : List ℕ := [577, 601, 607, 613]

private lemma chk_4_2_b5 : checkP1List 6943125 13820576 14 9 P2_blocks P1_4_2_b5 = true := by decide

private def P1_4_2_b6 : List ℕ := [631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907]

private lemma chk_4_2_b6 : checkP1List 6943125 13820576 14 9 P2_blocks P1_4_2_b6 = true := by decide

private def P2_4_2_p241_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2, P2_b3, P2_b4, P2_b5, P2_b6, P2_b7, P2_b8, P2_b9, P2_b10]

private lemma P2_4_2_p241_g0_ok : blocksOK P2_4_2_p241_g0 = true := by decide

private lemma P2_4_2_p241_g0_pos : ∀ b ∈ P2_4_2_p241_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p241_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p241_g0 : checkP2Blocks 1673293125 3344579392 241 14 9 P2_4_2_p241_g0 = true := by decide

private def P2_4_2_p241_g1 : List (ℕ × ℕ × List ℕ) := [P2_b11]

private lemma P2_4_2_p241_g1_ok : blocksOK P2_4_2_p241_g1 = true := by decide

private lemma P2_4_2_p241_g1_pos : ∀ b ∈ P2_4_2_p241_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p241_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p241_g1 : checkP2Blocks 1673293125 3344579392 241 14 9 P2_4_2_p241_g1 = true := by decide

private def P2_4_2_p241_g2 : List (ℕ × ℕ × List ℕ) := [P2_b12]

private lemma P2_4_2_p241_g2_ok : blocksOK P2_4_2_p241_g2 = true := by decide

private lemma P2_4_2_p241_g2_pos : ∀ b ∈ P2_4_2_p241_g2, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p241_g2 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p241_g2 : checkP2Blocks 1673293125 3344579392 241 14 9 P2_4_2_p241_g2 = true := by decide

private def P2_4_2_p241_g3 : List (ℕ × ℕ × List ℕ) := [P2_b13]

private lemma P2_4_2_p241_g3_ok : blocksOK P2_4_2_p241_g3 = true := by decide

private lemma P2_4_2_p241_g3_pos : ∀ b ∈ P2_4_2_p241_g3, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p241_g3 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p241_g3 : checkP2Blocks 1673293125 3344579392 241 14 9 P2_4_2_p241_g3 = true := by decide

private def P2_4_2_p241_g4 : List (ℕ × ℕ × List ℕ) := [P2_b14]

private lemma P2_4_2_p241_g4_ok : blocksOK P2_4_2_p241_g4 = true := by decide

private lemma P2_4_2_p241_g4_pos : ∀ b ∈ P2_4_2_p241_g4, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p241_g4 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p241_g4 : checkP2Blocks 1673293125 3344579392 241 14 9 P2_4_2_p241_g4 = true := by decide

private def P2_4_2_p241_g5 : List (ℕ × ℕ × List ℕ) := [P2_b15]

private lemma P2_4_2_p241_g5_ok : blocksOK P2_4_2_p241_g5 = true := by decide

private lemma P2_4_2_p241_g5_pos : ∀ b ∈ P2_4_2_p241_g5, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p241_g5 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p241_g5 : checkP2Blocks 1673293125 3344579392 241 14 9 P2_4_2_p241_g5 = true := by decide

private def P2_4_2_p241_g6 : List (ℕ × ℕ × List ℕ) := [P2_b16]

private lemma P2_4_2_p241_g6_ok : blocksOK P2_4_2_p241_g6 = true := by decide

private lemma P2_4_2_p241_g6_pos : ∀ b ∈ P2_4_2_p241_g6, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p241_g6 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p241_g6 : checkP2Blocks 1673293125 3344579392 241 14 9 P2_4_2_p241_g6 = true := by decide

private def P2_4_2_p241_g7 : List (ℕ × ℕ × List ℕ) := [P2_b17]

private lemma P2_4_2_p241_g7_ok : blocksOK P2_4_2_p241_g7 = true := by decide

private lemma P2_4_2_p241_g7_pos : ∀ b ∈ P2_4_2_p241_g7, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p241_g7 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p241_g7 : checkP2Blocks 1673293125 3344579392 241 14 9 P2_4_2_p241_g7 = true := by decide

private def P2_4_2_p241_g8 : List (ℕ × ℕ × List ℕ) := [P2_b18]

private lemma P2_4_2_p241_g8_ok : blocksOK P2_4_2_p241_g8 = true := by decide

private lemma P2_4_2_p241_g8_pos : ∀ b ∈ P2_4_2_p241_g8, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p241_g8 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p241_g8 : checkP2Blocks 1673293125 3344579392 241 14 9 P2_4_2_p241_g8 = true := by decide

private def P2_4_2_p241_g9 : List (ℕ × ℕ × List ℕ) := [P2_b19, P2_b20]

private lemma P2_4_2_p241_g9_ok : blocksOK P2_4_2_p241_g9 = true := by decide

private lemma P2_4_2_p241_g9_pos : ∀ b ∈ P2_4_2_p241_g9, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p241_g9 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p241_g9 : checkP2Blocks 1673293125 3344579392 241 14 9 P2_4_2_p241_g9 = true := by decide

private def P2_4_2_p241_g10 : List (ℕ × ℕ × List ℕ) := [P2_b21, P2_b22]

private lemma P2_4_2_p241_g10_ok : blocksOK P2_4_2_p241_g10 = true := by decide

private lemma P2_4_2_p241_g10_pos : ∀ b ∈ P2_4_2_p241_g10, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p241_g10 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p241_g10 : checkP2Blocks 1673293125 3344579392 241 14 9 P2_4_2_p241_g10 = true := by decide

private def P2_4_2_p241_g11 : List (ℕ × ℕ × List ℕ) := [P2_b23, P2_b24, P2_b25, P2_b26, P2_b27]

private lemma P2_4_2_p241_g11_ok : blocksOK P2_4_2_p241_g11 = true := by decide

private lemma P2_4_2_p241_g11_pos : ∀ b ∈ P2_4_2_p241_g11, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p241_g11 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p241_g11 : checkP2Blocks 1673293125 3344579392 241 14 9 P2_4_2_p241_g11 = true := by decide

private def P2_4_2_p241_g12 : List (ℕ × ℕ × List ℕ) := [P2_b28, P2_b29]

private lemma P2_4_2_p241_g12_ok : blocksOK P2_4_2_p241_g12 = true := by decide

private lemma P2_4_2_p241_g12_pos : ∀ b ∈ P2_4_2_p241_g12, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p241_g12 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p241_g12 : checkP2Blocks 1673293125 3344579392 241 14 9 P2_4_2_p241_g12 = true := by decide

private lemma elim_4_2_p241 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 241 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 6943125 * 241 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 13820576 * (241 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (6943125 * 241 * p2 * p3 * p4) + 14)
    (hdef2 : 13820576 * (241 + 1) * (p2 + 1) < 2 * (6943125 * 241 * p2))
    (hdef3 : 13820576 * (241 + 1) * (p2 + 1) * (p3 + 1) < 2 * (6943125 * 241 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g0_ok P2_4_2_p241_g0_pos ⟨P2_b0, by simp [P2_4_2_p241_g0], hpb⟩ chk_4_2_p241_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g0_ok P2_4_2_p241_g0_pos ⟨P2_b1, by simp [P2_4_2_p241_g0], hpb⟩ chk_4_2_p241_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g0_ok P2_4_2_p241_g0_pos ⟨P2_b2, by simp [P2_4_2_p241_g0], hpb⟩ chk_4_2_p241_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g0_ok P2_4_2_p241_g0_pos ⟨P2_b3, by simp [P2_4_2_p241_g0], hpb⟩ chk_4_2_p241_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g0_ok P2_4_2_p241_g0_pos ⟨P2_b4, by simp [P2_4_2_p241_g0], hpb⟩ chk_4_2_p241_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g0_ok P2_4_2_p241_g0_pos ⟨P2_b5, by simp [P2_4_2_p241_g0], hpb⟩ chk_4_2_p241_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g0_ok P2_4_2_p241_g0_pos ⟨P2_b6, by simp [P2_4_2_p241_g0], hpb⟩ chk_4_2_p241_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g0_ok P2_4_2_p241_g0_pos ⟨P2_b7, by simp [P2_4_2_p241_g0], hpb⟩ chk_4_2_p241_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g0_ok P2_4_2_p241_g0_pos ⟨P2_b8, by simp [P2_4_2_p241_g0], hpb⟩ chk_4_2_p241_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g0_ok P2_4_2_p241_g0_pos ⟨P2_b9, by simp [P2_4_2_p241_g0], hpb⟩ chk_4_2_p241_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g0_ok P2_4_2_p241_g0_pos ⟨P2_b10, by simp [P2_4_2_p241_g0], hpb⟩ chk_4_2_p241_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g1_ok P2_4_2_p241_g1_pos ⟨P2_b11, by simp [P2_4_2_p241_g1], hpb⟩ chk_4_2_p241_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g2_ok P2_4_2_p241_g2_pos ⟨P2_b12, by simp [P2_4_2_p241_g2], hpb⟩ chk_4_2_p241_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g3_ok P2_4_2_p241_g3_pos ⟨P2_b13, by simp [P2_4_2_p241_g3], hpb⟩ chk_4_2_p241_g3
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g4_ok P2_4_2_p241_g4_pos ⟨P2_b14, by simp [P2_4_2_p241_g4], hpb⟩ chk_4_2_p241_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g5_ok P2_4_2_p241_g5_pos ⟨P2_b15, by simp [P2_4_2_p241_g5], hpb⟩ chk_4_2_p241_g5
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g6_ok P2_4_2_p241_g6_pos ⟨P2_b16, by simp [P2_4_2_p241_g6], hpb⟩ chk_4_2_p241_g6
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g7_ok P2_4_2_p241_g7_pos ⟨P2_b17, by simp [P2_4_2_p241_g7], hpb⟩ chk_4_2_p241_g7
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g8_ok P2_4_2_p241_g8_pos ⟨P2_b18, by simp [P2_4_2_p241_g8], hpb⟩ chk_4_2_p241_g8
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g9_ok P2_4_2_p241_g9_pos ⟨P2_b19, by simp [P2_4_2_p241_g9], hpb⟩ chk_4_2_p241_g9
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g9_ok P2_4_2_p241_g9_pos ⟨P2_b20, by simp [P2_4_2_p241_g9], hpb⟩ chk_4_2_p241_g9
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g10_ok P2_4_2_p241_g10_pos ⟨P2_b21, by simp [P2_4_2_p241_g10], hpb⟩ chk_4_2_p241_g10
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g10_ok P2_4_2_p241_g10_pos ⟨P2_b22, by simp [P2_4_2_p241_g10], hpb⟩ chk_4_2_p241_g10
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g11_ok P2_4_2_p241_g11_pos ⟨P2_b23, by simp [P2_4_2_p241_g11], hpb⟩ chk_4_2_p241_g11
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g11_ok P2_4_2_p241_g11_pos ⟨P2_b24, by simp [P2_4_2_p241_g11], hpb⟩ chk_4_2_p241_g11
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g11_ok P2_4_2_p241_g11_pos ⟨P2_b25, by simp [P2_4_2_p241_g11], hpb⟩ chk_4_2_p241_g11
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g11_ok P2_4_2_p241_g11_pos ⟨P2_b26, by simp [P2_4_2_p241_g11], hpb⟩ chk_4_2_p241_g11
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g11_ok P2_4_2_p241_g11_pos ⟨P2_b27, by simp [P2_4_2_p241_g11], hpb⟩ chk_4_2_p241_g11
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g12_ok P2_4_2_p241_g12_pos ⟨P2_b28, by simp [P2_4_2_p241_g12], hpb⟩ chk_4_2_p241_g12
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 241) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p241_g12_ok P2_4_2_p241_g12_pos ⟨P2_b29, by simp [P2_4_2_p241_g12], hpb⟩ chk_4_2_p241_g12

private def P2_4_2_p271_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2, P2_b3, P2_b4, P2_b5]

private lemma P2_4_2_p271_g0_ok : blocksOK P2_4_2_p271_g0 = true := by decide

private lemma P2_4_2_p271_g0_pos : ∀ b ∈ P2_4_2_p271_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p271_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p271_g0 : checkP2Blocks 1881586875 3759196672 271 14 9 P2_4_2_p271_g0 = true := by decide

private def P2_4_2_p271_g1 : List (ℕ × ℕ × List ℕ) := [P2_b6]

private lemma P2_4_2_p271_g1_ok : blocksOK P2_4_2_p271_g1 = true := by decide

private lemma P2_4_2_p271_g1_pos : ∀ b ∈ P2_4_2_p271_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p271_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p271_g1 : checkP2Blocks 1881586875 3759196672 271 14 9 P2_4_2_p271_g1 = true := by decide

private def P2_4_2_p271_g2 : List (ℕ × ℕ × List ℕ) := [P2_b7, P2_b8]

private lemma P2_4_2_p271_g2_ok : blocksOK P2_4_2_p271_g2 = true := by decide

private lemma P2_4_2_p271_g2_pos : ∀ b ∈ P2_4_2_p271_g2, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p271_g2 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p271_g2 : checkP2Blocks 1881586875 3759196672 271 14 9 P2_4_2_p271_g2 = true := by decide

private def P2_4_2_p271_g3 : List (ℕ × ℕ × List ℕ) := [P2_b9, P2_b10, P2_b11]

private lemma P2_4_2_p271_g3_ok : blocksOK P2_4_2_p271_g3 = true := by decide

private lemma P2_4_2_p271_g3_pos : ∀ b ∈ P2_4_2_p271_g3, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p271_g3 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p271_g3 : checkP2Blocks 1881586875 3759196672 271 14 9 P2_4_2_p271_g3 = true := by decide

private def P2_4_2_p271_g4 : List (ℕ × ℕ × List ℕ) := [P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_4_2_p271_g4_ok : blocksOK P2_4_2_p271_g4 = true := by decide

private lemma P2_4_2_p271_g4_pos : ∀ b ∈ P2_4_2_p271_g4, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p271_g4 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p271_g4 : checkP2Blocks 1881586875 3759196672 271 14 9 P2_4_2_p271_g4 = true := by decide

private lemma elim_4_2_p271 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 271 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 6943125 * 271 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 13820576 * (271 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (6943125 * 271 * p2 * p3 * p4) + 14)
    (hdef2 : 13820576 * (271 + 1) * (p2 + 1) < 2 * (6943125 * 271 * p2))
    (hdef3 : 13820576 * (271 + 1) * (p2 + 1) * (p3 + 1) < 2 * (6943125 * 271 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g0_ok P2_4_2_p271_g0_pos ⟨P2_b0, by simp [P2_4_2_p271_g0], hpb⟩ chk_4_2_p271_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g0_ok P2_4_2_p271_g0_pos ⟨P2_b1, by simp [P2_4_2_p271_g0], hpb⟩ chk_4_2_p271_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g0_ok P2_4_2_p271_g0_pos ⟨P2_b2, by simp [P2_4_2_p271_g0], hpb⟩ chk_4_2_p271_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g0_ok P2_4_2_p271_g0_pos ⟨P2_b3, by simp [P2_4_2_p271_g0], hpb⟩ chk_4_2_p271_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g0_ok P2_4_2_p271_g0_pos ⟨P2_b4, by simp [P2_4_2_p271_g0], hpb⟩ chk_4_2_p271_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g0_ok P2_4_2_p271_g0_pos ⟨P2_b5, by simp [P2_4_2_p271_g0], hpb⟩ chk_4_2_p271_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g1_ok P2_4_2_p271_g1_pos ⟨P2_b6, by simp [P2_4_2_p271_g1], hpb⟩ chk_4_2_p271_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g2_ok P2_4_2_p271_g2_pos ⟨P2_b7, by simp [P2_4_2_p271_g2], hpb⟩ chk_4_2_p271_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g2_ok P2_4_2_p271_g2_pos ⟨P2_b8, by simp [P2_4_2_p271_g2], hpb⟩ chk_4_2_p271_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g3_ok P2_4_2_p271_g3_pos ⟨P2_b9, by simp [P2_4_2_p271_g3], hpb⟩ chk_4_2_p271_g3
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g3_ok P2_4_2_p271_g3_pos ⟨P2_b10, by simp [P2_4_2_p271_g3], hpb⟩ chk_4_2_p271_g3
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g3_ok P2_4_2_p271_g3_pos ⟨P2_b11, by simp [P2_4_2_p271_g3], hpb⟩ chk_4_2_p271_g3
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g4_ok P2_4_2_p271_g4_pos ⟨P2_b12, by simp [P2_4_2_p271_g4], hpb⟩ chk_4_2_p271_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g4_ok P2_4_2_p271_g4_pos ⟨P2_b13, by simp [P2_4_2_p271_g4], hpb⟩ chk_4_2_p271_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g4_ok P2_4_2_p271_g4_pos ⟨P2_b14, by simp [P2_4_2_p271_g4], hpb⟩ chk_4_2_p271_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g4_ok P2_4_2_p271_g4_pos ⟨P2_b15, by simp [P2_4_2_p271_g4], hpb⟩ chk_4_2_p271_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g4_ok P2_4_2_p271_g4_pos ⟨P2_b16, by simp [P2_4_2_p271_g4], hpb⟩ chk_4_2_p271_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g4_ok P2_4_2_p271_g4_pos ⟨P2_b17, by simp [P2_4_2_p271_g4], hpb⟩ chk_4_2_p271_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g4_ok P2_4_2_p271_g4_pos ⟨P2_b18, by simp [P2_4_2_p271_g4], hpb⟩ chk_4_2_p271_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g4_ok P2_4_2_p271_g4_pos ⟨P2_b19, by simp [P2_4_2_p271_g4], hpb⟩ chk_4_2_p271_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g4_ok P2_4_2_p271_g4_pos ⟨P2_b20, by simp [P2_4_2_p271_g4], hpb⟩ chk_4_2_p271_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g4_ok P2_4_2_p271_g4_pos ⟨P2_b21, by simp [P2_4_2_p271_g4], hpb⟩ chk_4_2_p271_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g4_ok P2_4_2_p271_g4_pos ⟨P2_b22, by simp [P2_4_2_p271_g4], hpb⟩ chk_4_2_p271_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g4_ok P2_4_2_p271_g4_pos ⟨P2_b23, by simp [P2_4_2_p271_g4], hpb⟩ chk_4_2_p271_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g4_ok P2_4_2_p271_g4_pos ⟨P2_b24, by simp [P2_4_2_p271_g4], hpb⟩ chk_4_2_p271_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g4_ok P2_4_2_p271_g4_pos ⟨P2_b25, by simp [P2_4_2_p271_g4], hpb⟩ chk_4_2_p271_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g4_ok P2_4_2_p271_g4_pos ⟨P2_b26, by simp [P2_4_2_p271_g4], hpb⟩ chk_4_2_p271_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g4_ok P2_4_2_p271_g4_pos ⟨P2_b27, by simp [P2_4_2_p271_g4], hpb⟩ chk_4_2_p271_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g4_ok P2_4_2_p271_g4_pos ⟨P2_b28, by simp [P2_4_2_p271_g4], hpb⟩ chk_4_2_p271_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 271) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p271_g4_ok P2_4_2_p271_g4_pos ⟨P2_b29, by simp [P2_4_2_p271_g4], hpb⟩ chk_4_2_p271_g4

private def P2_4_2_p277_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2, P2_b3, P2_b4]

private lemma P2_4_2_p277_g0_ok : blocksOK P2_4_2_p277_g0 = true := by decide

private lemma P2_4_2_p277_g0_pos : ∀ b ∈ P2_4_2_p277_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p277_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p277_g0 : checkP2Blocks 1923245625 3842120128 277 14 9 P2_4_2_p277_g0 = true := by decide

private def P2_4_2_p277_g1 : List (ℕ × ℕ × List ℕ) := [P2_b5]

private lemma P2_4_2_p277_g1_ok : blocksOK P2_4_2_p277_g1 = true := by decide

private lemma P2_4_2_p277_g1_pos : ∀ b ∈ P2_4_2_p277_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p277_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p277_g1 : checkP2Blocks 1923245625 3842120128 277 14 9 P2_4_2_p277_g1 = true := by decide

private def P2_4_2_p277_g2 : List (ℕ × ℕ × List ℕ) := [P2_b6]

private lemma P2_4_2_p277_g2_ok : blocksOK P2_4_2_p277_g2 = true := by decide

private lemma P2_4_2_p277_g2_pos : ∀ b ∈ P2_4_2_p277_g2, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p277_g2 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p277_g2 : checkP2Blocks 1923245625 3842120128 277 14 9 P2_4_2_p277_g2 = true := by decide

private def P2_4_2_p277_g3 : List (ℕ × ℕ × List ℕ) := [P2_b7, P2_b8]

private lemma P2_4_2_p277_g3_ok : blocksOK P2_4_2_p277_g3 = true := by decide

private lemma P2_4_2_p277_g3_pos : ∀ b ∈ P2_4_2_p277_g3, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p277_g3 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p277_g3 : checkP2Blocks 1923245625 3842120128 277 14 9 P2_4_2_p277_g3 = true := by decide

private def P2_4_2_p277_g4 : List (ℕ × ℕ × List ℕ) := [P2_b9, P2_b10, P2_b11, P2_b12]

private lemma P2_4_2_p277_g4_ok : blocksOK P2_4_2_p277_g4 = true := by decide

private lemma P2_4_2_p277_g4_pos : ∀ b ∈ P2_4_2_p277_g4, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p277_g4 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p277_g4 : checkP2Blocks 1923245625 3842120128 277 14 9 P2_4_2_p277_g4 = true := by decide

private def P2_4_2_p277_g5 : List (ℕ × ℕ × List ℕ) := [P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_4_2_p277_g5_ok : blocksOK P2_4_2_p277_g5 = true := by decide

private lemma P2_4_2_p277_g5_pos : ∀ b ∈ P2_4_2_p277_g5, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p277_g5 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p277_g5 : checkP2Blocks 1923245625 3842120128 277 14 9 P2_4_2_p277_g5 = true := by decide

private lemma elim_4_2_p277 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 277 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 6943125 * 277 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 13820576 * (277 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (6943125 * 277 * p2 * p3 * p4) + 14)
    (hdef2 : 13820576 * (277 + 1) * (p2 + 1) < 2 * (6943125 * 277 * p2))
    (hdef3 : 13820576 * (277 + 1) * (p2 + 1) * (p3 + 1) < 2 * (6943125 * 277 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g0_ok P2_4_2_p277_g0_pos ⟨P2_b0, by simp [P2_4_2_p277_g0], hpb⟩ chk_4_2_p277_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g0_ok P2_4_2_p277_g0_pos ⟨P2_b1, by simp [P2_4_2_p277_g0], hpb⟩ chk_4_2_p277_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g0_ok P2_4_2_p277_g0_pos ⟨P2_b2, by simp [P2_4_2_p277_g0], hpb⟩ chk_4_2_p277_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g0_ok P2_4_2_p277_g0_pos ⟨P2_b3, by simp [P2_4_2_p277_g0], hpb⟩ chk_4_2_p277_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g0_ok P2_4_2_p277_g0_pos ⟨P2_b4, by simp [P2_4_2_p277_g0], hpb⟩ chk_4_2_p277_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g1_ok P2_4_2_p277_g1_pos ⟨P2_b5, by simp [P2_4_2_p277_g1], hpb⟩ chk_4_2_p277_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g2_ok P2_4_2_p277_g2_pos ⟨P2_b6, by simp [P2_4_2_p277_g2], hpb⟩ chk_4_2_p277_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g3_ok P2_4_2_p277_g3_pos ⟨P2_b7, by simp [P2_4_2_p277_g3], hpb⟩ chk_4_2_p277_g3
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g3_ok P2_4_2_p277_g3_pos ⟨P2_b8, by simp [P2_4_2_p277_g3], hpb⟩ chk_4_2_p277_g3
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g4_ok P2_4_2_p277_g4_pos ⟨P2_b9, by simp [P2_4_2_p277_g4], hpb⟩ chk_4_2_p277_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g4_ok P2_4_2_p277_g4_pos ⟨P2_b10, by simp [P2_4_2_p277_g4], hpb⟩ chk_4_2_p277_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g4_ok P2_4_2_p277_g4_pos ⟨P2_b11, by simp [P2_4_2_p277_g4], hpb⟩ chk_4_2_p277_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g4_ok P2_4_2_p277_g4_pos ⟨P2_b12, by simp [P2_4_2_p277_g4], hpb⟩ chk_4_2_p277_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g5_ok P2_4_2_p277_g5_pos ⟨P2_b13, by simp [P2_4_2_p277_g5], hpb⟩ chk_4_2_p277_g5
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g5_ok P2_4_2_p277_g5_pos ⟨P2_b14, by simp [P2_4_2_p277_g5], hpb⟩ chk_4_2_p277_g5
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g5_ok P2_4_2_p277_g5_pos ⟨P2_b15, by simp [P2_4_2_p277_g5], hpb⟩ chk_4_2_p277_g5
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g5_ok P2_4_2_p277_g5_pos ⟨P2_b16, by simp [P2_4_2_p277_g5], hpb⟩ chk_4_2_p277_g5
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g5_ok P2_4_2_p277_g5_pos ⟨P2_b17, by simp [P2_4_2_p277_g5], hpb⟩ chk_4_2_p277_g5
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g5_ok P2_4_2_p277_g5_pos ⟨P2_b18, by simp [P2_4_2_p277_g5], hpb⟩ chk_4_2_p277_g5
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g5_ok P2_4_2_p277_g5_pos ⟨P2_b19, by simp [P2_4_2_p277_g5], hpb⟩ chk_4_2_p277_g5
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g5_ok P2_4_2_p277_g5_pos ⟨P2_b20, by simp [P2_4_2_p277_g5], hpb⟩ chk_4_2_p277_g5
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g5_ok P2_4_2_p277_g5_pos ⟨P2_b21, by simp [P2_4_2_p277_g5], hpb⟩ chk_4_2_p277_g5
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g5_ok P2_4_2_p277_g5_pos ⟨P2_b22, by simp [P2_4_2_p277_g5], hpb⟩ chk_4_2_p277_g5
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g5_ok P2_4_2_p277_g5_pos ⟨P2_b23, by simp [P2_4_2_p277_g5], hpb⟩ chk_4_2_p277_g5
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g5_ok P2_4_2_p277_g5_pos ⟨P2_b24, by simp [P2_4_2_p277_g5], hpb⟩ chk_4_2_p277_g5
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g5_ok P2_4_2_p277_g5_pos ⟨P2_b25, by simp [P2_4_2_p277_g5], hpb⟩ chk_4_2_p277_g5
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g5_ok P2_4_2_p277_g5_pos ⟨P2_b26, by simp [P2_4_2_p277_g5], hpb⟩ chk_4_2_p277_g5
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g5_ok P2_4_2_p277_g5_pos ⟨P2_b27, by simp [P2_4_2_p277_g5], hpb⟩ chk_4_2_p277_g5
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g5_ok P2_4_2_p277_g5_pos ⟨P2_b28, by simp [P2_4_2_p277_g5], hpb⟩ chk_4_2_p277_g5
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 277) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p277_g5_ok P2_4_2_p277_g5_pos ⟨P2_b29, by simp [P2_4_2_p277_g5], hpb⟩ chk_4_2_p277_g5

private def P2_4_2_p283_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2, P2_b3, P2_b4]

private lemma P2_4_2_p283_g0_ok : blocksOK P2_4_2_p283_g0 = true := by decide

private lemma P2_4_2_p283_g0_pos : ∀ b ∈ P2_4_2_p283_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p283_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p283_g0 : checkP2Blocks 1964904375 3925043584 283 14 9 P2_4_2_p283_g0 = true := by decide

private def P2_4_2_p283_g1 : List (ℕ × ℕ × List ℕ) := [P2_b5]

private lemma P2_4_2_p283_g1_ok : blocksOK P2_4_2_p283_g1 = true := by decide

private lemma P2_4_2_p283_g1_pos : ∀ b ∈ P2_4_2_p283_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p283_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p283_g1 : checkP2Blocks 1964904375 3925043584 283 14 9 P2_4_2_p283_g1 = true := by decide

private def P2_4_2_p283_g2 : List (ℕ × ℕ × List ℕ) := [P2_b6, P2_b7]

private lemma P2_4_2_p283_g2_ok : blocksOK P2_4_2_p283_g2 = true := by decide

private lemma P2_4_2_p283_g2_pos : ∀ b ∈ P2_4_2_p283_g2, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p283_g2 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p283_g2 : checkP2Blocks 1964904375 3925043584 283 14 9 P2_4_2_p283_g2 = true := by decide

private def P2_4_2_p283_g3 : List (ℕ × ℕ × List ℕ) := [P2_b8, P2_b9, P2_b10, P2_b11]

private lemma P2_4_2_p283_g3_ok : blocksOK P2_4_2_p283_g3 = true := by decide

private lemma P2_4_2_p283_g3_pos : ∀ b ∈ P2_4_2_p283_g3, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p283_g3 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p283_g3 : checkP2Blocks 1964904375 3925043584 283 14 9 P2_4_2_p283_g3 = true := by decide

private def P2_4_2_p283_g4 : List (ℕ × ℕ × List ℕ) := [P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_4_2_p283_g4_ok : blocksOK P2_4_2_p283_g4 = true := by decide

private lemma P2_4_2_p283_g4_pos : ∀ b ∈ P2_4_2_p283_g4, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p283_g4 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p283_g4 : checkP2Blocks 1964904375 3925043584 283 14 9 P2_4_2_p283_g4 = true := by decide

private lemma elim_4_2_p283 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 283 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 6943125 * 283 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 13820576 * (283 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (6943125 * 283 * p2 * p3 * p4) + 14)
    (hdef2 : 13820576 * (283 + 1) * (p2 + 1) < 2 * (6943125 * 283 * p2))
    (hdef3 : 13820576 * (283 + 1) * (p2 + 1) * (p3 + 1) < 2 * (6943125 * 283 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g0_ok P2_4_2_p283_g0_pos ⟨P2_b0, by simp [P2_4_2_p283_g0], hpb⟩ chk_4_2_p283_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g0_ok P2_4_2_p283_g0_pos ⟨P2_b1, by simp [P2_4_2_p283_g0], hpb⟩ chk_4_2_p283_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g0_ok P2_4_2_p283_g0_pos ⟨P2_b2, by simp [P2_4_2_p283_g0], hpb⟩ chk_4_2_p283_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g0_ok P2_4_2_p283_g0_pos ⟨P2_b3, by simp [P2_4_2_p283_g0], hpb⟩ chk_4_2_p283_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g0_ok P2_4_2_p283_g0_pos ⟨P2_b4, by simp [P2_4_2_p283_g0], hpb⟩ chk_4_2_p283_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g1_ok P2_4_2_p283_g1_pos ⟨P2_b5, by simp [P2_4_2_p283_g1], hpb⟩ chk_4_2_p283_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g2_ok P2_4_2_p283_g2_pos ⟨P2_b6, by simp [P2_4_2_p283_g2], hpb⟩ chk_4_2_p283_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g2_ok P2_4_2_p283_g2_pos ⟨P2_b7, by simp [P2_4_2_p283_g2], hpb⟩ chk_4_2_p283_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g3_ok P2_4_2_p283_g3_pos ⟨P2_b8, by simp [P2_4_2_p283_g3], hpb⟩ chk_4_2_p283_g3
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g3_ok P2_4_2_p283_g3_pos ⟨P2_b9, by simp [P2_4_2_p283_g3], hpb⟩ chk_4_2_p283_g3
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g3_ok P2_4_2_p283_g3_pos ⟨P2_b10, by simp [P2_4_2_p283_g3], hpb⟩ chk_4_2_p283_g3
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g3_ok P2_4_2_p283_g3_pos ⟨P2_b11, by simp [P2_4_2_p283_g3], hpb⟩ chk_4_2_p283_g3
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g4_ok P2_4_2_p283_g4_pos ⟨P2_b12, by simp [P2_4_2_p283_g4], hpb⟩ chk_4_2_p283_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g4_ok P2_4_2_p283_g4_pos ⟨P2_b13, by simp [P2_4_2_p283_g4], hpb⟩ chk_4_2_p283_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g4_ok P2_4_2_p283_g4_pos ⟨P2_b14, by simp [P2_4_2_p283_g4], hpb⟩ chk_4_2_p283_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g4_ok P2_4_2_p283_g4_pos ⟨P2_b15, by simp [P2_4_2_p283_g4], hpb⟩ chk_4_2_p283_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g4_ok P2_4_2_p283_g4_pos ⟨P2_b16, by simp [P2_4_2_p283_g4], hpb⟩ chk_4_2_p283_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g4_ok P2_4_2_p283_g4_pos ⟨P2_b17, by simp [P2_4_2_p283_g4], hpb⟩ chk_4_2_p283_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g4_ok P2_4_2_p283_g4_pos ⟨P2_b18, by simp [P2_4_2_p283_g4], hpb⟩ chk_4_2_p283_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g4_ok P2_4_2_p283_g4_pos ⟨P2_b19, by simp [P2_4_2_p283_g4], hpb⟩ chk_4_2_p283_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g4_ok P2_4_2_p283_g4_pos ⟨P2_b20, by simp [P2_4_2_p283_g4], hpb⟩ chk_4_2_p283_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g4_ok P2_4_2_p283_g4_pos ⟨P2_b21, by simp [P2_4_2_p283_g4], hpb⟩ chk_4_2_p283_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g4_ok P2_4_2_p283_g4_pos ⟨P2_b22, by simp [P2_4_2_p283_g4], hpb⟩ chk_4_2_p283_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g4_ok P2_4_2_p283_g4_pos ⟨P2_b23, by simp [P2_4_2_p283_g4], hpb⟩ chk_4_2_p283_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g4_ok P2_4_2_p283_g4_pos ⟨P2_b24, by simp [P2_4_2_p283_g4], hpb⟩ chk_4_2_p283_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g4_ok P2_4_2_p283_g4_pos ⟨P2_b25, by simp [P2_4_2_p283_g4], hpb⟩ chk_4_2_p283_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g4_ok P2_4_2_p283_g4_pos ⟨P2_b26, by simp [P2_4_2_p283_g4], hpb⟩ chk_4_2_p283_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g4_ok P2_4_2_p283_g4_pos ⟨P2_b27, by simp [P2_4_2_p283_g4], hpb⟩ chk_4_2_p283_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g4_ok P2_4_2_p283_g4_pos ⟨P2_b28, by simp [P2_4_2_p283_g4], hpb⟩ chk_4_2_p283_g4
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 283) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p283_g4_ok P2_4_2_p283_g4_pos ⟨P2_b29, by simp [P2_4_2_p283_g4], hpb⟩ chk_4_2_p283_g4

private def P2_4_2_p307_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2, P2_b3]

private lemma P2_4_2_p307_g0_ok : blocksOK P2_4_2_p307_g0 = true := by decide

private lemma P2_4_2_p307_g0_pos : ∀ b ∈ P2_4_2_p307_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p307_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p307_g0 : checkP2Blocks 2131539375 4256737408 307 14 9 P2_4_2_p307_g0 = true := by decide

private def P2_4_2_p307_g1 : List (ℕ × ℕ × List ℕ) := [P2_b4, P2_b5]

private lemma P2_4_2_p307_g1_ok : blocksOK P2_4_2_p307_g1 = true := by decide

private lemma P2_4_2_p307_g1_pos : ∀ b ∈ P2_4_2_p307_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p307_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p307_g1 : checkP2Blocks 2131539375 4256737408 307 14 9 P2_4_2_p307_g1 = true := by decide

private def P2_4_2_p307_g2 : List (ℕ × ℕ × List ℕ) := [P2_b6, P2_b7, P2_b8, P2_b9, P2_b10, P2_b11, P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_4_2_p307_g2_ok : blocksOK P2_4_2_p307_g2 = true := by decide

private lemma P2_4_2_p307_g2_pos : ∀ b ∈ P2_4_2_p307_g2, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p307_g2 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p307_g2 : checkP2Blocks 2131539375 4256737408 307 14 9 P2_4_2_p307_g2 = true := by decide

private lemma elim_4_2_p307 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 307 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 6943125 * 307 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 13820576 * (307 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (6943125 * 307 * p2 * p3 * p4) + 14)
    (hdef2 : 13820576 * (307 + 1) * (p2 + 1) < 2 * (6943125 * 307 * p2))
    (hdef3 : 13820576 * (307 + 1) * (p2 + 1) * (p3 + 1) < 2 * (6943125 * 307 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g0_ok P2_4_2_p307_g0_pos ⟨P2_b0, by simp [P2_4_2_p307_g0], hpb⟩ chk_4_2_p307_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g0_ok P2_4_2_p307_g0_pos ⟨P2_b1, by simp [P2_4_2_p307_g0], hpb⟩ chk_4_2_p307_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g0_ok P2_4_2_p307_g0_pos ⟨P2_b2, by simp [P2_4_2_p307_g0], hpb⟩ chk_4_2_p307_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g0_ok P2_4_2_p307_g0_pos ⟨P2_b3, by simp [P2_4_2_p307_g0], hpb⟩ chk_4_2_p307_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g1_ok P2_4_2_p307_g1_pos ⟨P2_b4, by simp [P2_4_2_p307_g1], hpb⟩ chk_4_2_p307_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g1_ok P2_4_2_p307_g1_pos ⟨P2_b5, by simp [P2_4_2_p307_g1], hpb⟩ chk_4_2_p307_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b6, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b7, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b8, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b9, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b10, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b11, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b12, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b13, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b14, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b15, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b16, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b17, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b18, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b19, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b20, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b21, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b22, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b23, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b24, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b25, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b26, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b27, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b28, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 307) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p307_g2_ok P2_4_2_p307_g2_pos ⟨P2_b29, by simp [P2_4_2_p307_g2], hpb⟩ chk_4_2_p307_g2

private def P2_4_2_p313_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2, P2_b3]

private lemma P2_4_2_p313_g0_ok : blocksOK P2_4_2_p313_g0 = true := by decide

private lemma P2_4_2_p313_g0_pos : ∀ b ∈ P2_4_2_p313_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p313_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p313_g0 : checkP2Blocks 2173198125 4339660864 313 14 9 P2_4_2_p313_g0 = true := by decide

private def P2_4_2_p313_g1 : List (ℕ × ℕ × List ℕ) := [P2_b4, P2_b5]

private lemma P2_4_2_p313_g1_ok : blocksOK P2_4_2_p313_g1 = true := by decide

private lemma P2_4_2_p313_g1_pos : ∀ b ∈ P2_4_2_p313_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p313_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p313_g1 : checkP2Blocks 2173198125 4339660864 313 14 9 P2_4_2_p313_g1 = true := by decide

private def P2_4_2_p313_g2 : List (ℕ × ℕ × List ℕ) := [P2_b6, P2_b7, P2_b8, P2_b9, P2_b10, P2_b11, P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_4_2_p313_g2_ok : blocksOK P2_4_2_p313_g2 = true := by decide

private lemma P2_4_2_p313_g2_pos : ∀ b ∈ P2_4_2_p313_g2, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p313_g2 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p313_g2 : checkP2Blocks 2173198125 4339660864 313 14 9 P2_4_2_p313_g2 = true := by decide

private lemma elim_4_2_p313 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 313 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 6943125 * 313 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 13820576 * (313 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (6943125 * 313 * p2 * p3 * p4) + 14)
    (hdef2 : 13820576 * (313 + 1) * (p2 + 1) < 2 * (6943125 * 313 * p2))
    (hdef3 : 13820576 * (313 + 1) * (p2 + 1) * (p3 + 1) < 2 * (6943125 * 313 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g0_ok P2_4_2_p313_g0_pos ⟨P2_b0, by simp [P2_4_2_p313_g0], hpb⟩ chk_4_2_p313_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g0_ok P2_4_2_p313_g0_pos ⟨P2_b1, by simp [P2_4_2_p313_g0], hpb⟩ chk_4_2_p313_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g0_ok P2_4_2_p313_g0_pos ⟨P2_b2, by simp [P2_4_2_p313_g0], hpb⟩ chk_4_2_p313_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g0_ok P2_4_2_p313_g0_pos ⟨P2_b3, by simp [P2_4_2_p313_g0], hpb⟩ chk_4_2_p313_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g1_ok P2_4_2_p313_g1_pos ⟨P2_b4, by simp [P2_4_2_p313_g1], hpb⟩ chk_4_2_p313_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g1_ok P2_4_2_p313_g1_pos ⟨P2_b5, by simp [P2_4_2_p313_g1], hpb⟩ chk_4_2_p313_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b6, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b7, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b8, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b9, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b10, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b11, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b12, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b13, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b14, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b15, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b16, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b17, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b18, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b19, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b20, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b21, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b22, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b23, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b24, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b25, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b26, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b27, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b28, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 313) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p313_g2_ok P2_4_2_p313_g2_pos ⟨P2_b29, by simp [P2_4_2_p313_g2], hpb⟩ chk_4_2_p313_g2

private def P2_4_2_p331_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2]

private lemma P2_4_2_p331_g0_ok : blocksOK P2_4_2_p331_g0 = true := by decide

private lemma P2_4_2_p331_g0_pos : ∀ b ∈ P2_4_2_p331_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p331_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p331_g0 : checkP2Blocks 2298174375 4588431232 331 14 9 P2_4_2_p331_g0 = true := by decide

private def P2_4_2_p331_g1 : List (ℕ × ℕ × List ℕ) := [P2_b3, P2_b4]

private lemma P2_4_2_p331_g1_ok : blocksOK P2_4_2_p331_g1 = true := by decide

private lemma P2_4_2_p331_g1_pos : ∀ b ∈ P2_4_2_p331_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p331_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p331_g1 : checkP2Blocks 2298174375 4588431232 331 14 9 P2_4_2_p331_g1 = true := by decide

private def P2_4_2_p331_g2 : List (ℕ × ℕ × List ℕ) := [P2_b5, P2_b6, P2_b7, P2_b8, P2_b9, P2_b10, P2_b11, P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_4_2_p331_g2_ok : blocksOK P2_4_2_p331_g2 = true := by decide

private lemma P2_4_2_p331_g2_pos : ∀ b ∈ P2_4_2_p331_g2, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p331_g2 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p331_g2 : checkP2Blocks 2298174375 4588431232 331 14 9 P2_4_2_p331_g2 = true := by decide

private lemma elim_4_2_p331 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 331 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 6943125 * 331 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 13820576 * (331 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (6943125 * 331 * p2 * p3 * p4) + 14)
    (hdef2 : 13820576 * (331 + 1) * (p2 + 1) < 2 * (6943125 * 331 * p2))
    (hdef3 : 13820576 * (331 + 1) * (p2 + 1) * (p3 + 1) < 2 * (6943125 * 331 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g0_ok P2_4_2_p331_g0_pos ⟨P2_b0, by simp [P2_4_2_p331_g0], hpb⟩ chk_4_2_p331_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g0_ok P2_4_2_p331_g0_pos ⟨P2_b1, by simp [P2_4_2_p331_g0], hpb⟩ chk_4_2_p331_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g0_ok P2_4_2_p331_g0_pos ⟨P2_b2, by simp [P2_4_2_p331_g0], hpb⟩ chk_4_2_p331_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g1_ok P2_4_2_p331_g1_pos ⟨P2_b3, by simp [P2_4_2_p331_g1], hpb⟩ chk_4_2_p331_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g1_ok P2_4_2_p331_g1_pos ⟨P2_b4, by simp [P2_4_2_p331_g1], hpb⟩ chk_4_2_p331_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b5, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b6, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b7, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b8, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b9, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b10, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b11, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b12, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b13, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b14, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b15, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b16, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b17, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b18, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b19, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b20, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b21, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b22, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b23, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b24, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b25, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b26, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b27, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b28, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 331) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p331_g2_ok P2_4_2_p331_g2_pos ⟨P2_b29, by simp [P2_4_2_p331_g2], hpb⟩ chk_4_2_p331_g2

private def P2_4_2_p337_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2]

private lemma P2_4_2_p337_g0_ok : blocksOK P2_4_2_p337_g0 = true := by decide

private lemma P2_4_2_p337_g0_pos : ∀ b ∈ P2_4_2_p337_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p337_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p337_g0 : checkP2Blocks 2339833125 4671354688 337 14 9 P2_4_2_p337_g0 = true := by decide

private def P2_4_2_p337_g1 : List (ℕ × ℕ × List ℕ) := [P2_b3, P2_b4]

private lemma P2_4_2_p337_g1_ok : blocksOK P2_4_2_p337_g1 = true := by decide

private lemma P2_4_2_p337_g1_pos : ∀ b ∈ P2_4_2_p337_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p337_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p337_g1 : checkP2Blocks 2339833125 4671354688 337 14 9 P2_4_2_p337_g1 = true := by decide

private def P2_4_2_p337_g2 : List (ℕ × ℕ × List ℕ) := [P2_b5, P2_b6, P2_b7, P2_b8, P2_b9, P2_b10, P2_b11, P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_4_2_p337_g2_ok : blocksOK P2_4_2_p337_g2 = true := by decide

private lemma P2_4_2_p337_g2_pos : ∀ b ∈ P2_4_2_p337_g2, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p337_g2 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p337_g2 : checkP2Blocks 2339833125 4671354688 337 14 9 P2_4_2_p337_g2 = true := by decide

private lemma elim_4_2_p337 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 337 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 6943125 * 337 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 13820576 * (337 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (6943125 * 337 * p2 * p3 * p4) + 14)
    (hdef2 : 13820576 * (337 + 1) * (p2 + 1) < 2 * (6943125 * 337 * p2))
    (hdef3 : 13820576 * (337 + 1) * (p2 + 1) * (p3 + 1) < 2 * (6943125 * 337 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g0_ok P2_4_2_p337_g0_pos ⟨P2_b0, by simp [P2_4_2_p337_g0], hpb⟩ chk_4_2_p337_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g0_ok P2_4_2_p337_g0_pos ⟨P2_b1, by simp [P2_4_2_p337_g0], hpb⟩ chk_4_2_p337_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g0_ok P2_4_2_p337_g0_pos ⟨P2_b2, by simp [P2_4_2_p337_g0], hpb⟩ chk_4_2_p337_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g1_ok P2_4_2_p337_g1_pos ⟨P2_b3, by simp [P2_4_2_p337_g1], hpb⟩ chk_4_2_p337_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g1_ok P2_4_2_p337_g1_pos ⟨P2_b4, by simp [P2_4_2_p337_g1], hpb⟩ chk_4_2_p337_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b5, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b6, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b7, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b8, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b9, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b10, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b11, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b12, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b13, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b14, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b15, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b16, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b17, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b18, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b19, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b20, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b21, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b22, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b23, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b24, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b25, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b26, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b27, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b28, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 337) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p337_g2_ok P2_4_2_p337_g2_pos ⟨P2_b29, by simp [P2_4_2_p337_g2], hpb⟩ chk_4_2_p337_g2

private def P2_4_2_p367_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2]

private lemma P2_4_2_p367_g0_ok : blocksOK P2_4_2_p367_g0 = true := by decide

private lemma P2_4_2_p367_g0_pos : ∀ b ∈ P2_4_2_p367_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p367_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p367_g0 : checkP2Blocks 2548126875 5085971968 367 14 9 P2_4_2_p367_g0 = true := by decide

private def P2_4_2_p367_g1 : List (ℕ × ℕ × List ℕ) := [P2_b3, P2_b4, P2_b5, P2_b6, P2_b7, P2_b8, P2_b9, P2_b10, P2_b11, P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_4_2_p367_g1_ok : blocksOK P2_4_2_p367_g1 = true := by decide

private lemma P2_4_2_p367_g1_pos : ∀ b ∈ P2_4_2_p367_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p367_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p367_g1 : checkP2Blocks 2548126875 5085971968 367 14 9 P2_4_2_p367_g1 = true := by decide

private lemma elim_4_2_p367 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 367 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 6943125 * 367 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 13820576 * (367 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (6943125 * 367 * p2 * p3 * p4) + 14)
    (hdef2 : 13820576 * (367 + 1) * (p2 + 1) < 2 * (6943125 * 367 * p2))
    (hdef3 : 13820576 * (367 + 1) * (p2 + 1) * (p3 + 1) < 2 * (6943125 * 367 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g0_ok P2_4_2_p367_g0_pos ⟨P2_b0, by simp [P2_4_2_p367_g0], hpb⟩ chk_4_2_p367_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g0_ok P2_4_2_p367_g0_pos ⟨P2_b1, by simp [P2_4_2_p367_g0], hpb⟩ chk_4_2_p367_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g0_ok P2_4_2_p367_g0_pos ⟨P2_b2, by simp [P2_4_2_p367_g0], hpb⟩ chk_4_2_p367_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b3, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b4, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b5, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b6, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b7, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b8, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b9, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b10, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b11, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b12, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b13, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b14, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b15, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b16, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b17, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b18, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b19, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b20, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b21, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b22, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b23, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b24, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b25, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b26, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b27, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b28, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 367) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p367_g1_ok P2_4_2_p367_g1_pos ⟨P2_b29, by simp [P2_4_2_p367_g1], hpb⟩ chk_4_2_p367_g1

private def P2_4_2_p373_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2, P2_b3]

private lemma P2_4_2_p373_g0_ok : blocksOK P2_4_2_p373_g0 = true := by decide

private lemma P2_4_2_p373_g0_pos : ∀ b ∈ P2_4_2_p373_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p373_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p373_g0 : checkP2Blocks 2589785625 5168895424 373 14 9 P2_4_2_p373_g0 = true := by decide

private def P2_4_2_p373_g1 : List (ℕ × ℕ × List ℕ) := [P2_b4, P2_b5, P2_b6, P2_b7, P2_b8, P2_b9, P2_b10, P2_b11, P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_4_2_p373_g1_ok : blocksOK P2_4_2_p373_g1 = true := by decide

private lemma P2_4_2_p373_g1_pos : ∀ b ∈ P2_4_2_p373_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p373_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p373_g1 : checkP2Blocks 2589785625 5168895424 373 14 9 P2_4_2_p373_g1 = true := by decide

private lemma elim_4_2_p373 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 373 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 6943125 * 373 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 13820576 * (373 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (6943125 * 373 * p2 * p3 * p4) + 14)
    (hdef2 : 13820576 * (373 + 1) * (p2 + 1) < 2 * (6943125 * 373 * p2))
    (hdef3 : 13820576 * (373 + 1) * (p2 + 1) * (p3 + 1) < 2 * (6943125 * 373 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g0_ok P2_4_2_p373_g0_pos ⟨P2_b0, by simp [P2_4_2_p373_g0], hpb⟩ chk_4_2_p373_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g0_ok P2_4_2_p373_g0_pos ⟨P2_b1, by simp [P2_4_2_p373_g0], hpb⟩ chk_4_2_p373_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g0_ok P2_4_2_p373_g0_pos ⟨P2_b2, by simp [P2_4_2_p373_g0], hpb⟩ chk_4_2_p373_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g0_ok P2_4_2_p373_g0_pos ⟨P2_b3, by simp [P2_4_2_p373_g0], hpb⟩ chk_4_2_p373_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b4, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b5, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b6, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b7, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b8, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b9, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b10, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b11, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b12, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b13, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b14, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b15, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b16, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b17, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b18, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b19, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b20, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b21, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b22, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b23, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b24, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b25, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b26, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b27, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b28, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 373) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p373_g1_ok P2_4_2_p373_g1_pos ⟨P2_b29, by simp [P2_4_2_p373_g1], hpb⟩ chk_4_2_p373_g1

private def P2_4_2_p397_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2]

private lemma P2_4_2_p397_g0_ok : blocksOK P2_4_2_p397_g0 = true := by decide

private lemma P2_4_2_p397_g0_pos : ∀ b ∈ P2_4_2_p397_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p397_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p397_g0 : checkP2Blocks 2756420625 5500589248 397 14 9 P2_4_2_p397_g0 = true := by decide

private def P2_4_2_p397_g1 : List (ℕ × ℕ × List ℕ) := [P2_b3, P2_b4, P2_b5, P2_b6, P2_b7, P2_b8, P2_b9, P2_b10, P2_b11, P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_4_2_p397_g1_ok : blocksOK P2_4_2_p397_g1 = true := by decide

private lemma P2_4_2_p397_g1_pos : ∀ b ∈ P2_4_2_p397_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p397_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p397_g1 : checkP2Blocks 2756420625 5500589248 397 14 9 P2_4_2_p397_g1 = true := by decide

private lemma elim_4_2_p397 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 397 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 6943125 * 397 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 13820576 * (397 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (6943125 * 397 * p2 * p3 * p4) + 14)
    (hdef2 : 13820576 * (397 + 1) * (p2 + 1) < 2 * (6943125 * 397 * p2))
    (hdef3 : 13820576 * (397 + 1) * (p2 + 1) * (p3 + 1) < 2 * (6943125 * 397 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g0_ok P2_4_2_p397_g0_pos ⟨P2_b0, by simp [P2_4_2_p397_g0], hpb⟩ chk_4_2_p397_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g0_ok P2_4_2_p397_g0_pos ⟨P2_b1, by simp [P2_4_2_p397_g0], hpb⟩ chk_4_2_p397_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g0_ok P2_4_2_p397_g0_pos ⟨P2_b2, by simp [P2_4_2_p397_g0], hpb⟩ chk_4_2_p397_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b3, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b4, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b5, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b6, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b7, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b8, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b9, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b10, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b11, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b12, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b13, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b14, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b15, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b16, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b17, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b18, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b19, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b20, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b21, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b22, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b23, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b24, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b25, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b26, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b27, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b28, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 397) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p397_g1_ok P2_4_2_p397_g1_pos ⟨P2_b29, by simp [P2_4_2_p397_g1], hpb⟩ chk_4_2_p397_g1

private def P2_4_2_p421_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2, P2_b3]

private lemma P2_4_2_p421_g0_ok : blocksOK P2_4_2_p421_g0 = true := by decide

private lemma P2_4_2_p421_g0_pos : ∀ b ∈ P2_4_2_p421_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p421_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p421_g0 : checkP2Blocks 2923055625 5832283072 421 14 9 P2_4_2_p421_g0 = true := by decide

private def P2_4_2_p421_g1 : List (ℕ × ℕ × List ℕ) := [P2_b4, P2_b5, P2_b6, P2_b7, P2_b8, P2_b9, P2_b10, P2_b11, P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_4_2_p421_g1_ok : blocksOK P2_4_2_p421_g1 = true := by decide

private lemma P2_4_2_p421_g1_pos : ∀ b ∈ P2_4_2_p421_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_4_2_p421_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_4_2_p421_g1 : checkP2Blocks 2923055625 5832283072 421 14 9 P2_4_2_p421_g1 = true := by decide

private lemma elim_4_2_p421 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 421 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 6943125 * 421 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 13820576 * (421 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (6943125 * 421 * p2 * p3 * p4) + 14)
    (hdef2 : 13820576 * (421 + 1) * (p2 + 1) < 2 * (6943125 * 421 * p2))
    (hdef3 : 13820576 * (421 + 1) * (p2 + 1) * (p3 + 1) < 2 * (6943125 * 421 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g0_ok P2_4_2_p421_g0_pos ⟨P2_b0, by simp [P2_4_2_p421_g0], hpb⟩ chk_4_2_p421_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g0_ok P2_4_2_p421_g0_pos ⟨P2_b1, by simp [P2_4_2_p421_g0], hpb⟩ chk_4_2_p421_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g0_ok P2_4_2_p421_g0_pos ⟨P2_b2, by simp [P2_4_2_p421_g0], hpb⟩ chk_4_2_p421_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g0_ok P2_4_2_p421_g0_pos ⟨P2_b3, by simp [P2_4_2_p421_g0], hpb⟩ chk_4_2_p421_g0
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b4, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b5, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b6, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b7, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b8, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b9, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b10, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b11, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b12, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b13, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b14, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b15, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b16, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b17, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b18, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b19, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b20, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b21, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b22, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b23, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b24, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b25, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b26, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b27, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b28, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1
  · exact elim_p1_blocks (B := 6943125) (sB := 13820576) (p1 := 421) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_4_2_p421_g1_ok P2_4_2_p421_g1_pos ⟨P2_b29, by simp [P2_4_2_p421_g1], hpb⟩ chk_4_2_p421_g1

private lemma elim_base_4_2 {p1 p2 p3 p4 : ℕ}
    (hp1_mem : p1 ∈ P1_list) (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : p1 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 6943125 * p1 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 13820576 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (6943125 * p1 * p2 * p3 * p4) + 14)
    (hdef2 : 13820576 * (p1 + 1) * (p2 + 1) < 2 * (6943125 * p1 * p2))
    (hdef3 : 13820576 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (6943125 * p1 * p2 * p3)) : False := by
  simp only [P1_list, List.mem_cons, List.not_mem_nil, or_false] at hp1_mem
  rcases hp1_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_4_2_p241 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_4_2_p271 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_4_2_p277 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_4_2_p283 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_4_2_p307 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_4_2_p313 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_4_2_p331 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_4_2_p337 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_4_2_p367 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_4_2_p373 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_4_2_p397 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_4_2_p421 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b0]) chk_4_2_b0
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b1]) chk_4_2_b1
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b2]) chk_4_2_b2
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b3]) chk_4_2_b3
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b3]) chk_4_2_b3
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b4]) chk_4_2_b4
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b4]) chk_4_2_b4
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b4]) chk_4_2_b4
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b5]) chk_4_2_b5
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b5]) chk_4_2_b5
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b5]) chk_4_2_b5
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b5]) chk_4_2_b5
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b6]) chk_4_2_b6
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b6]) chk_4_2_b6
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b6]) chk_4_2_b6
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b6]) chk_4_2_b6
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b6]) chk_4_2_b6
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b6]) chk_4_2_b6
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b6]) chk_4_2_b6
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b6]) chk_4_2_b6
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b6]) chk_4_2_b6
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b6]) chk_4_2_b6
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b6]) chk_4_2_b6
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b6]) chk_4_2_b6
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b6]) chk_4_2_b6
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b6]) chk_4_2_b6
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b6]) chk_4_2_b6
  · exact elim_p1_list (B := 6943125) (sB := 13820576) (delta := 14) (d := 9) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_4_2_b6]) chk_4_2_b6

private def P1_6_2_b0 : List ℕ := [241, 271, 277]

private lemma chk_6_2_b0 : checkP1List 173578125 345620576 14 7 P2_blocks P1_6_2_b0 = true := by decide

private def P1_6_2_b1 : List ℕ := [283]

private lemma chk_6_2_b1 : checkP1List 173578125 345620576 14 7 P2_blocks P1_6_2_b1 = true := by decide

private def P1_6_2_b2 : List ℕ := [433]

private lemma chk_6_2_b2 : checkP1List 173578125 345620576 14 7 P2_blocks P1_6_2_b2 = true := by decide

private def P1_6_2_b3 : List ℕ := [457]

private lemma chk_6_2_b3 : checkP1List 173578125 345620576 14 7 P2_blocks P1_6_2_b3 = true := by decide

private def P1_6_2_b4 : List ℕ := [463]

private lemma chk_6_2_b4 : checkP1List 173578125 345620576 14 7 P2_blocks P1_6_2_b4 = true := by decide

private def P1_6_2_b5 : List ℕ := [487]

private lemma chk_6_2_b5 : checkP1List 173578125 345620576 14 7 P2_blocks P1_6_2_b5 = true := by decide

private def P1_6_2_b6 : List ℕ := [523]

private lemma chk_6_2_b6 : checkP1List 173578125 345620576 14 7 P2_blocks P1_6_2_b6 = true := by decide

private def P1_6_2_b7 : List ℕ := [541, 547]

private lemma chk_6_2_b7 : checkP1List 173578125 345620576 14 7 P2_blocks P1_6_2_b7 = true := by decide

private def P1_6_2_b8 : List ℕ := [571, 577]

private lemma chk_6_2_b8 : checkP1List 173578125 345620576 14 7 P2_blocks P1_6_2_b8 = true := by decide

private def P1_6_2_b9 : List ℕ := [601, 607, 613]

private lemma chk_6_2_b9 : checkP1List 173578125 345620576 14 7 P2_blocks P1_6_2_b9 = true := by decide

private def P1_6_2_b10 : List ℕ := [631, 643, 661, 673, 691, 727]

private lemma chk_6_2_b10 : checkP1List 173578125 345620576 14 7 P2_blocks P1_6_2_b10 = true := by decide

private def P1_6_2_b11 : List ℕ := [733, 751, 757, 787, 811, 823, 853, 877, 883, 907]

private lemma chk_6_2_b11 : checkP1List 173578125 345620576 14 7 P2_blocks P1_6_2_b11 = true := by decide

private def P2_6_2_p307_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2, P2_b3, P2_b4, P2_b5, P2_b6, P2_b7, P2_b8, P2_b9]

private lemma P2_6_2_p307_g0_ok : blocksOK P2_6_2_p307_g0 = true := by decide

private lemma P2_6_2_p307_g0_pos : ∀ b ∈ P2_6_2_p307_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_6_2_p307_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_6_2_p307_g0 : checkP2Blocks 53288484375 106451137408 307 14 7 P2_6_2_p307_g0 = true := by decide

private def P2_6_2_p307_g1 : List (ℕ × ℕ × List ℕ) := [P2_b10, P2_b11, P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_6_2_p307_g1_ok : blocksOK P2_6_2_p307_g1 = true := by decide

private lemma P2_6_2_p307_g1_pos : ∀ b ∈ P2_6_2_p307_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_6_2_p307_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_6_2_p307_g1 : checkP2Blocks 53288484375 106451137408 307 14 7 P2_6_2_p307_g1 = true := by decide

private lemma elim_6_2_p307 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 307 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 173578125 * 307 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 345620576 * (307 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (173578125 * 307 * p2 * p3 * p4) + 14)
    (hdef2 : 345620576 * (307 + 1) * (p2 + 1) < 2 * (173578125 * 307 * p2))
    (hdef3 : 345620576 * (307 + 1) * (p2 + 1) * (p3 + 1) < 2 * (173578125 * 307 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g0_ok P2_6_2_p307_g0_pos ⟨P2_b0, by simp [P2_6_2_p307_g0], hpb⟩ chk_6_2_p307_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g0_ok P2_6_2_p307_g0_pos ⟨P2_b1, by simp [P2_6_2_p307_g0], hpb⟩ chk_6_2_p307_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g0_ok P2_6_2_p307_g0_pos ⟨P2_b2, by simp [P2_6_2_p307_g0], hpb⟩ chk_6_2_p307_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g0_ok P2_6_2_p307_g0_pos ⟨P2_b3, by simp [P2_6_2_p307_g0], hpb⟩ chk_6_2_p307_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g0_ok P2_6_2_p307_g0_pos ⟨P2_b4, by simp [P2_6_2_p307_g0], hpb⟩ chk_6_2_p307_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g0_ok P2_6_2_p307_g0_pos ⟨P2_b5, by simp [P2_6_2_p307_g0], hpb⟩ chk_6_2_p307_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g0_ok P2_6_2_p307_g0_pos ⟨P2_b6, by simp [P2_6_2_p307_g0], hpb⟩ chk_6_2_p307_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g0_ok P2_6_2_p307_g0_pos ⟨P2_b7, by simp [P2_6_2_p307_g0], hpb⟩ chk_6_2_p307_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g0_ok P2_6_2_p307_g0_pos ⟨P2_b8, by simp [P2_6_2_p307_g0], hpb⟩ chk_6_2_p307_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g0_ok P2_6_2_p307_g0_pos ⟨P2_b9, by simp [P2_6_2_p307_g0], hpb⟩ chk_6_2_p307_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b10, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b11, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b12, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b13, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b14, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b15, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b16, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b17, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b18, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b19, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b20, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b21, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b22, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b23, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b24, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b25, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b26, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b27, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b28, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 307) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p307_g1_ok P2_6_2_p307_g1_pos ⟨P2_b29, by simp [P2_6_2_p307_g1], hpb⟩ chk_6_2_p307_g1

private def P2_6_2_p313_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2, P2_b3, P2_b4, P2_b5, P2_b6, P2_b7, P2_b8]

private lemma P2_6_2_p313_g0_ok : blocksOK P2_6_2_p313_g0 = true := by decide

private lemma P2_6_2_p313_g0_pos : ∀ b ∈ P2_6_2_p313_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_6_2_p313_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_6_2_p313_g0 : checkP2Blocks 54329953125 108524860864 313 14 7 P2_6_2_p313_g0 = true := by decide

private def P2_6_2_p313_g1 : List (ℕ × ℕ × List ℕ) := [P2_b9, P2_b10, P2_b11, P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_6_2_p313_g1_ok : blocksOK P2_6_2_p313_g1 = true := by decide

private lemma P2_6_2_p313_g1_pos : ∀ b ∈ P2_6_2_p313_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_6_2_p313_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_6_2_p313_g1 : checkP2Blocks 54329953125 108524860864 313 14 7 P2_6_2_p313_g1 = true := by decide

private lemma elim_6_2_p313 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 313 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 173578125 * 313 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 345620576 * (313 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (173578125 * 313 * p2 * p3 * p4) + 14)
    (hdef2 : 345620576 * (313 + 1) * (p2 + 1) < 2 * (173578125 * 313 * p2))
    (hdef3 : 345620576 * (313 + 1) * (p2 + 1) * (p3 + 1) < 2 * (173578125 * 313 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g0_ok P2_6_2_p313_g0_pos ⟨P2_b0, by simp [P2_6_2_p313_g0], hpb⟩ chk_6_2_p313_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g0_ok P2_6_2_p313_g0_pos ⟨P2_b1, by simp [P2_6_2_p313_g0], hpb⟩ chk_6_2_p313_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g0_ok P2_6_2_p313_g0_pos ⟨P2_b2, by simp [P2_6_2_p313_g0], hpb⟩ chk_6_2_p313_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g0_ok P2_6_2_p313_g0_pos ⟨P2_b3, by simp [P2_6_2_p313_g0], hpb⟩ chk_6_2_p313_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g0_ok P2_6_2_p313_g0_pos ⟨P2_b4, by simp [P2_6_2_p313_g0], hpb⟩ chk_6_2_p313_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g0_ok P2_6_2_p313_g0_pos ⟨P2_b5, by simp [P2_6_2_p313_g0], hpb⟩ chk_6_2_p313_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g0_ok P2_6_2_p313_g0_pos ⟨P2_b6, by simp [P2_6_2_p313_g0], hpb⟩ chk_6_2_p313_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g0_ok P2_6_2_p313_g0_pos ⟨P2_b7, by simp [P2_6_2_p313_g0], hpb⟩ chk_6_2_p313_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g0_ok P2_6_2_p313_g0_pos ⟨P2_b8, by simp [P2_6_2_p313_g0], hpb⟩ chk_6_2_p313_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b9, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b10, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b11, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b12, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b13, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b14, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b15, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b16, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b17, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b18, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b19, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b20, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b21, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b22, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b23, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b24, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b25, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b26, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b27, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b28, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 313) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p313_g1_ok P2_6_2_p313_g1_pos ⟨P2_b29, by simp [P2_6_2_p313_g1], hpb⟩ chk_6_2_p313_g1

private def P2_6_2_p331_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2, P2_b3, P2_b4, P2_b5, P2_b6, P2_b7]

private lemma P2_6_2_p331_g0_ok : blocksOK P2_6_2_p331_g0 = true := by decide

private lemma P2_6_2_p331_g0_pos : ∀ b ∈ P2_6_2_p331_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_6_2_p331_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_6_2_p331_g0 : checkP2Blocks 57454359375 114746031232 331 14 7 P2_6_2_p331_g0 = true := by decide

private def P2_6_2_p331_g1 : List (ℕ × ℕ × List ℕ) := [P2_b8, P2_b9, P2_b10, P2_b11, P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_6_2_p331_g1_ok : blocksOK P2_6_2_p331_g1 = true := by decide

private lemma P2_6_2_p331_g1_pos : ∀ b ∈ P2_6_2_p331_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_6_2_p331_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_6_2_p331_g1 : checkP2Blocks 57454359375 114746031232 331 14 7 P2_6_2_p331_g1 = true := by decide

private lemma elim_6_2_p331 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 331 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 173578125 * 331 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 345620576 * (331 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (173578125 * 331 * p2 * p3 * p4) + 14)
    (hdef2 : 345620576 * (331 + 1) * (p2 + 1) < 2 * (173578125 * 331 * p2))
    (hdef3 : 345620576 * (331 + 1) * (p2 + 1) * (p3 + 1) < 2 * (173578125 * 331 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g0_ok P2_6_2_p331_g0_pos ⟨P2_b0, by simp [P2_6_2_p331_g0], hpb⟩ chk_6_2_p331_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g0_ok P2_6_2_p331_g0_pos ⟨P2_b1, by simp [P2_6_2_p331_g0], hpb⟩ chk_6_2_p331_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g0_ok P2_6_2_p331_g0_pos ⟨P2_b2, by simp [P2_6_2_p331_g0], hpb⟩ chk_6_2_p331_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g0_ok P2_6_2_p331_g0_pos ⟨P2_b3, by simp [P2_6_2_p331_g0], hpb⟩ chk_6_2_p331_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g0_ok P2_6_2_p331_g0_pos ⟨P2_b4, by simp [P2_6_2_p331_g0], hpb⟩ chk_6_2_p331_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g0_ok P2_6_2_p331_g0_pos ⟨P2_b5, by simp [P2_6_2_p331_g0], hpb⟩ chk_6_2_p331_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g0_ok P2_6_2_p331_g0_pos ⟨P2_b6, by simp [P2_6_2_p331_g0], hpb⟩ chk_6_2_p331_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g0_ok P2_6_2_p331_g0_pos ⟨P2_b7, by simp [P2_6_2_p331_g0], hpb⟩ chk_6_2_p331_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b8, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b9, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b10, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b11, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b12, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b13, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b14, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b15, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b16, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b17, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b18, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b19, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b20, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b21, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b22, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b23, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b24, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b25, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b26, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b27, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b28, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 331) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p331_g1_ok P2_6_2_p331_g1_pos ⟨P2_b29, by simp [P2_6_2_p331_g1], hpb⟩ chk_6_2_p331_g1

private def P2_6_2_p337_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2, P2_b3, P2_b4, P2_b5, P2_b6, P2_b7]

private lemma P2_6_2_p337_g0_ok : blocksOK P2_6_2_p337_g0 = true := by decide

private lemma P2_6_2_p337_g0_pos : ∀ b ∈ P2_6_2_p337_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_6_2_p337_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_6_2_p337_g0 : checkP2Blocks 58495828125 116819754688 337 14 7 P2_6_2_p337_g0 = true := by decide

private def P2_6_2_p337_g1 : List (ℕ × ℕ × List ℕ) := [P2_b8, P2_b9, P2_b10, P2_b11, P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_6_2_p337_g1_ok : blocksOK P2_6_2_p337_g1 = true := by decide

private lemma P2_6_2_p337_g1_pos : ∀ b ∈ P2_6_2_p337_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_6_2_p337_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_6_2_p337_g1 : checkP2Blocks 58495828125 116819754688 337 14 7 P2_6_2_p337_g1 = true := by decide

private lemma elim_6_2_p337 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 337 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 173578125 * 337 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 345620576 * (337 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (173578125 * 337 * p2 * p3 * p4) + 14)
    (hdef2 : 345620576 * (337 + 1) * (p2 + 1) < 2 * (173578125 * 337 * p2))
    (hdef3 : 345620576 * (337 + 1) * (p2 + 1) * (p3 + 1) < 2 * (173578125 * 337 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g0_ok P2_6_2_p337_g0_pos ⟨P2_b0, by simp [P2_6_2_p337_g0], hpb⟩ chk_6_2_p337_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g0_ok P2_6_2_p337_g0_pos ⟨P2_b1, by simp [P2_6_2_p337_g0], hpb⟩ chk_6_2_p337_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g0_ok P2_6_2_p337_g0_pos ⟨P2_b2, by simp [P2_6_2_p337_g0], hpb⟩ chk_6_2_p337_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g0_ok P2_6_2_p337_g0_pos ⟨P2_b3, by simp [P2_6_2_p337_g0], hpb⟩ chk_6_2_p337_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g0_ok P2_6_2_p337_g0_pos ⟨P2_b4, by simp [P2_6_2_p337_g0], hpb⟩ chk_6_2_p337_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g0_ok P2_6_2_p337_g0_pos ⟨P2_b5, by simp [P2_6_2_p337_g0], hpb⟩ chk_6_2_p337_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g0_ok P2_6_2_p337_g0_pos ⟨P2_b6, by simp [P2_6_2_p337_g0], hpb⟩ chk_6_2_p337_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g0_ok P2_6_2_p337_g0_pos ⟨P2_b7, by simp [P2_6_2_p337_g0], hpb⟩ chk_6_2_p337_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b8, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b9, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b10, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b11, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b12, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b13, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b14, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b15, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b16, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b17, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b18, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b19, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b20, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b21, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b22, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b23, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b24, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b25, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b26, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b27, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b28, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 337) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p337_g1_ok P2_6_2_p337_g1_pos ⟨P2_b29, by simp [P2_6_2_p337_g1], hpb⟩ chk_6_2_p337_g1

private def P2_6_2_p367_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2, P2_b3, P2_b4, P2_b5, P2_b6]

private lemma P2_6_2_p367_g0_ok : blocksOK P2_6_2_p367_g0 = true := by decide

private lemma P2_6_2_p367_g0_pos : ∀ b ∈ P2_6_2_p367_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_6_2_p367_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_6_2_p367_g0 : checkP2Blocks 63703171875 127188371968 367 14 7 P2_6_2_p367_g0 = true := by decide

private def P2_6_2_p367_g1 : List (ℕ × ℕ × List ℕ) := [P2_b7, P2_b8, P2_b9, P2_b10, P2_b11, P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_6_2_p367_g1_ok : blocksOK P2_6_2_p367_g1 = true := by decide

private lemma P2_6_2_p367_g1_pos : ∀ b ∈ P2_6_2_p367_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_6_2_p367_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_6_2_p367_g1 : checkP2Blocks 63703171875 127188371968 367 14 7 P2_6_2_p367_g1 = true := by decide

private lemma elim_6_2_p367 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 367 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 173578125 * 367 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 345620576 * (367 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (173578125 * 367 * p2 * p3 * p4) + 14)
    (hdef2 : 345620576 * (367 + 1) * (p2 + 1) < 2 * (173578125 * 367 * p2))
    (hdef3 : 345620576 * (367 + 1) * (p2 + 1) * (p3 + 1) < 2 * (173578125 * 367 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g0_ok P2_6_2_p367_g0_pos ⟨P2_b0, by simp [P2_6_2_p367_g0], hpb⟩ chk_6_2_p367_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g0_ok P2_6_2_p367_g0_pos ⟨P2_b1, by simp [P2_6_2_p367_g0], hpb⟩ chk_6_2_p367_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g0_ok P2_6_2_p367_g0_pos ⟨P2_b2, by simp [P2_6_2_p367_g0], hpb⟩ chk_6_2_p367_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g0_ok P2_6_2_p367_g0_pos ⟨P2_b3, by simp [P2_6_2_p367_g0], hpb⟩ chk_6_2_p367_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g0_ok P2_6_2_p367_g0_pos ⟨P2_b4, by simp [P2_6_2_p367_g0], hpb⟩ chk_6_2_p367_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g0_ok P2_6_2_p367_g0_pos ⟨P2_b5, by simp [P2_6_2_p367_g0], hpb⟩ chk_6_2_p367_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g0_ok P2_6_2_p367_g0_pos ⟨P2_b6, by simp [P2_6_2_p367_g0], hpb⟩ chk_6_2_p367_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b7, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b8, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b9, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b10, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b11, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b12, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b13, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b14, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b15, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b16, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b17, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b18, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b19, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b20, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b21, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b22, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b23, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b24, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b25, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b26, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b27, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b28, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 367) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p367_g1_ok P2_6_2_p367_g1_pos ⟨P2_b29, by simp [P2_6_2_p367_g1], hpb⟩ chk_6_2_p367_g1

private def P2_6_2_p373_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2, P2_b3, P2_b4, P2_b5, P2_b6]

private lemma P2_6_2_p373_g0_ok : blocksOK P2_6_2_p373_g0 = true := by decide

private lemma P2_6_2_p373_g0_pos : ∀ b ∈ P2_6_2_p373_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_6_2_p373_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_6_2_p373_g0 : checkP2Blocks 64744640625 129262095424 373 14 7 P2_6_2_p373_g0 = true := by decide

private def P2_6_2_p373_g1 : List (ℕ × ℕ × List ℕ) := [P2_b7, P2_b8, P2_b9, P2_b10, P2_b11, P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_6_2_p373_g1_ok : blocksOK P2_6_2_p373_g1 = true := by decide

private lemma P2_6_2_p373_g1_pos : ∀ b ∈ P2_6_2_p373_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_6_2_p373_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_6_2_p373_g1 : checkP2Blocks 64744640625 129262095424 373 14 7 P2_6_2_p373_g1 = true := by decide

private lemma elim_6_2_p373 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 373 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 173578125 * 373 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 345620576 * (373 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (173578125 * 373 * p2 * p3 * p4) + 14)
    (hdef2 : 345620576 * (373 + 1) * (p2 + 1) < 2 * (173578125 * 373 * p2))
    (hdef3 : 345620576 * (373 + 1) * (p2 + 1) * (p3 + 1) < 2 * (173578125 * 373 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g0_ok P2_6_2_p373_g0_pos ⟨P2_b0, by simp [P2_6_2_p373_g0], hpb⟩ chk_6_2_p373_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g0_ok P2_6_2_p373_g0_pos ⟨P2_b1, by simp [P2_6_2_p373_g0], hpb⟩ chk_6_2_p373_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g0_ok P2_6_2_p373_g0_pos ⟨P2_b2, by simp [P2_6_2_p373_g0], hpb⟩ chk_6_2_p373_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g0_ok P2_6_2_p373_g0_pos ⟨P2_b3, by simp [P2_6_2_p373_g0], hpb⟩ chk_6_2_p373_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g0_ok P2_6_2_p373_g0_pos ⟨P2_b4, by simp [P2_6_2_p373_g0], hpb⟩ chk_6_2_p373_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g0_ok P2_6_2_p373_g0_pos ⟨P2_b5, by simp [P2_6_2_p373_g0], hpb⟩ chk_6_2_p373_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g0_ok P2_6_2_p373_g0_pos ⟨P2_b6, by simp [P2_6_2_p373_g0], hpb⟩ chk_6_2_p373_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b7, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b8, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b9, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b10, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b11, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b12, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b13, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b14, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b15, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b16, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b17, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b18, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b19, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b20, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b21, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b22, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b23, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b24, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b25, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b26, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b27, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b28, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 373) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p373_g1_ok P2_6_2_p373_g1_pos ⟨P2_b29, by simp [P2_6_2_p373_g1], hpb⟩ chk_6_2_p373_g1

private def P2_6_2_p397_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2, P2_b3, P2_b4, P2_b5, P2_b6]

private lemma P2_6_2_p397_g0_ok : blocksOK P2_6_2_p397_g0 = true := by decide

private lemma P2_6_2_p397_g0_pos : ∀ b ∈ P2_6_2_p397_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_6_2_p397_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_6_2_p397_g0 : checkP2Blocks 68910515625 137556989248 397 14 7 P2_6_2_p397_g0 = true := by decide

private def P2_6_2_p397_g1 : List (ℕ × ℕ × List ℕ) := [P2_b7, P2_b8, P2_b9, P2_b10, P2_b11, P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_6_2_p397_g1_ok : blocksOK P2_6_2_p397_g1 = true := by decide

private lemma P2_6_2_p397_g1_pos : ∀ b ∈ P2_6_2_p397_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_6_2_p397_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_6_2_p397_g1 : checkP2Blocks 68910515625 137556989248 397 14 7 P2_6_2_p397_g1 = true := by decide

private lemma elim_6_2_p397 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 397 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 173578125 * 397 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 345620576 * (397 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (173578125 * 397 * p2 * p3 * p4) + 14)
    (hdef2 : 345620576 * (397 + 1) * (p2 + 1) < 2 * (173578125 * 397 * p2))
    (hdef3 : 345620576 * (397 + 1) * (p2 + 1) * (p3 + 1) < 2 * (173578125 * 397 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g0_ok P2_6_2_p397_g0_pos ⟨P2_b0, by simp [P2_6_2_p397_g0], hpb⟩ chk_6_2_p397_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g0_ok P2_6_2_p397_g0_pos ⟨P2_b1, by simp [P2_6_2_p397_g0], hpb⟩ chk_6_2_p397_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g0_ok P2_6_2_p397_g0_pos ⟨P2_b2, by simp [P2_6_2_p397_g0], hpb⟩ chk_6_2_p397_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g0_ok P2_6_2_p397_g0_pos ⟨P2_b3, by simp [P2_6_2_p397_g0], hpb⟩ chk_6_2_p397_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g0_ok P2_6_2_p397_g0_pos ⟨P2_b4, by simp [P2_6_2_p397_g0], hpb⟩ chk_6_2_p397_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g0_ok P2_6_2_p397_g0_pos ⟨P2_b5, by simp [P2_6_2_p397_g0], hpb⟩ chk_6_2_p397_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g0_ok P2_6_2_p397_g0_pos ⟨P2_b6, by simp [P2_6_2_p397_g0], hpb⟩ chk_6_2_p397_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b7, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b8, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b9, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b10, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b11, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b12, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b13, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b14, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b15, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b16, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b17, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b18, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b19, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b20, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b21, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b22, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b23, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b24, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b25, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b26, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b27, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b28, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 397) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p397_g1_ok P2_6_2_p397_g1_pos ⟨P2_b29, by simp [P2_6_2_p397_g1], hpb⟩ chk_6_2_p397_g1

private def P2_6_2_p421_g0 : List (ℕ × ℕ × List ℕ) := [P2_b0, P2_b1, P2_b2, P2_b3, P2_b4, P2_b5, P2_b6]

private lemma P2_6_2_p421_g0_ok : blocksOK P2_6_2_p421_g0 = true := by decide

private lemma P2_6_2_p421_g0_pos : ∀ b ∈ P2_6_2_p421_g0, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_6_2_p421_g0 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_6_2_p421_g0 : checkP2Blocks 73076390625 145851883072 421 14 7 P2_6_2_p421_g0 = true := by decide

private def P2_6_2_p421_g1 : List (ℕ × ℕ × List ℕ) := [P2_b7, P2_b8, P2_b9, P2_b10, P2_b11, P2_b12, P2_b13, P2_b14, P2_b15, P2_b16, P2_b17, P2_b18, P2_b19, P2_b20, P2_b21, P2_b22, P2_b23, P2_b24, P2_b25, P2_b26, P2_b27, P2_b28, P2_b29]

private lemma P2_6_2_p421_g1_ok : blocksOK P2_6_2_p421_g1 = true := by decide

private lemma P2_6_2_p421_g1_pos : ∀ b ∈ P2_6_2_p421_g1, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_6_2_p421_g1 = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma chk_6_2_p421_g1 : checkP2Blocks 73076390625 145851883072 421 14 7 P2_6_2_p421_g1 = true := by decide

private lemma elim_6_2_p421 {p2 p3 p4 : ℕ}
    (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : 421 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 173578125 * 421 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 345620576 * (421 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (173578125 * 421 * p2 * p3 * p4) + 14)
    (hdef2 : 345620576 * (421 + 1) * (p2 + 1) < 2 * (173578125 * 421 * p2))
    (hdef3 : 345620576 * (421 + 1) * (p2 + 1) * (p3 + 1) < 2 * (173578125 * 421 * p2 * p3)) : False := by
  rcases hp2_mem with ⟨b, hb, hpb⟩
  simp only [P2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g0_ok P2_6_2_p421_g0_pos ⟨P2_b0, by simp [P2_6_2_p421_g0], hpb⟩ chk_6_2_p421_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g0_ok P2_6_2_p421_g0_pos ⟨P2_b1, by simp [P2_6_2_p421_g0], hpb⟩ chk_6_2_p421_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g0_ok P2_6_2_p421_g0_pos ⟨P2_b2, by simp [P2_6_2_p421_g0], hpb⟩ chk_6_2_p421_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g0_ok P2_6_2_p421_g0_pos ⟨P2_b3, by simp [P2_6_2_p421_g0], hpb⟩ chk_6_2_p421_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g0_ok P2_6_2_p421_g0_pos ⟨P2_b4, by simp [P2_6_2_p421_g0], hpb⟩ chk_6_2_p421_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g0_ok P2_6_2_p421_g0_pos ⟨P2_b5, by simp [P2_6_2_p421_g0], hpb⟩ chk_6_2_p421_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g0_ok P2_6_2_p421_g0_pos ⟨P2_b6, by simp [P2_6_2_p421_g0], hpb⟩ chk_6_2_p421_g0
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b7, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b8, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b9, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b10, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b11, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b12, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b13, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b14, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b15, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b16, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b17, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b18, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b19, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b20, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b21, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b22, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b23, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b24, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b25, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b26, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b27, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b28, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1
  · exact elim_p1_blocks (B := 173578125) (sB := 345620576) (p1 := 421) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_6_2_p421_g1_ok P2_6_2_p421_g1_pos ⟨P2_b29, by simp [P2_6_2_p421_g1], hpb⟩ chk_6_2_p421_g1

private lemma elim_base_6_2 {p1 p2 p3 p4 : ℕ}
    (hp1_mem : p1 ∈ P1_list) (hp2_mem : inBlocks p2 P2_blocks)
    (hp12 : p1 + 6 ≤ p2) (hp23 : p2 + 6 ≤ p3) (hp34 : p3 + 6 ≤ p4)
    (hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13)
    (hp3_nd7 : p3 % 7 ≠ 0) (hp3_nd11 : p3 % 11 ≠ 0) (hp3_nd13 : p3 % 13 ≠ 0)
    (hnlt : 173578125 * p1 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : 345620576 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (173578125 * p1 * p2 * p3 * p4) + 14)
    (hdef2 : 345620576 * (p1 + 1) * (p2 + 1) < 2 * (173578125 * p1 * p2))
    (hdef3 : 345620576 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (173578125 * p1 * p2 * p3)) : False := by
  simp only [P1_list, List.mem_cons, List.not_mem_nil, or_false] at hp1_mem
  rcases hp1_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b0]) chk_6_2_b0
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b0]) chk_6_2_b0
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b0]) chk_6_2_b0
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b1]) chk_6_2_b1
  · exact elim_6_2_p307 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_6_2_p313 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_6_2_p331 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_6_2_p337 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_6_2_p367 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_6_2_p373 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_6_2_p397 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_6_2_p421 hp2_mem hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b2]) chk_6_2_b2
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b3]) chk_6_2_b3
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b4]) chk_6_2_b4
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b5]) chk_6_2_b5
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b6]) chk_6_2_b6
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b7]) chk_6_2_b7
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b7]) chk_6_2_b7
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b8]) chk_6_2_b8
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b8]) chk_6_2_b8
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b9]) chk_6_2_b9
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b9]) chk_6_2_b9
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b9]) chk_6_2_b9
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b10]) chk_6_2_b10
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b10]) chk_6_2_b10
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b10]) chk_6_2_b10
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b10]) chk_6_2_b10
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b10]) chk_6_2_b10
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b10]) chk_6_2_b10
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b11]) chk_6_2_b11
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b11]) chk_6_2_b11
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b11]) chk_6_2_b11
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b11]) chk_6_2_b11
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b11]) chk_6_2_b11
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b11]) chk_6_2_b11
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b11]) chk_6_2_b11
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b11]) chk_6_2_b11
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b11]) chk_6_2_b11
  · exact elim_p1_list (B := 173578125) (sB := 345620576) (delta := 14) (d := 7) hp12 hp23 hp34 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hsig hdef2 hdef3 P2_blocks_ok P2_blocks_pos hp2_mem (by simp [P1_6_2_b11]) chk_6_2_b11

/- ### Part 5: Structural lemmas and assembly of `H2` -/

private lemma abund_upper_and_p1_lt {e5 e23 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1_ge : 227 ≤ p1) (hp2_ge : 229 ≤ p2) (hp3_ge : 233 ≤ p3) (hp4_ge : 239 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p1 < 921 ∧
    2 * (4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      5 * (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have hb5 := sigmaPE_strict_bound 5 e5 (by decide)
  have hb23 := sigmaPE_strict_bound 23 e23 (by decide)
  have hbp1 := sigmaPE_strict_bound p1 a1 (by omega)
  have hbp2 := sigmaPE_strict_bound p2 a2 (by omega)
  have hbp3 := sigmaPE_strict_bound p3 a3 (by omega)
  have hbp4 := sigmaPE_strict_bound p4 a4 (by omega)
  set n := 3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set S := 4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23 *
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hS_lt : S * (231 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) <
      460 * n * (p1 * p2 * p3 * p4) := by
    have hmul : (sigmaPE 5 e5 * (5 - 1)) * (sigmaPE 23 e23 * (23 - 1)) *
        (sigmaPE p1 a1 * (p1 - 1)) * (sigmaPE p2 a2 * (p2 - 1)) *
        (sigmaPE p3 a3 * (p3 - 1)) * (sigmaPE p4 a4 * (p4 - 1)) <
        (5 * 5 ^ e5) * (23 * 23 ^ e23) *
        (p1 * p1 ^ a1) * (p2 * p2 ^ a2) * (p3 * p3 ^ a3) * (p4 * p4 ^ a4) := by
      have h1 := Nat.mul_lt_mul_of_lt_of_lt hb5 hb23
      have h2 := Nat.mul_lt_mul_of_lt_of_lt h1 hbp1
      have h3 := Nat.mul_lt_mul_of_lt_of_lt h2 hbp2
      have h4 := Nat.mul_lt_mul_of_lt_of_lt h3 hbp3
      exact Nat.mul_lt_mul_of_lt_of_lt h4 hbp4
    have hmulc := Nat.mul_lt_mul_of_pos_left hmul (by decide : 0 < 3 * 7 * 32)
    have hEqL : 3 * 7 * 32 * ((sigmaPE 5 e5 * (5 - 1)) * (sigmaPE 23 e23 * (23 - 1)) *
        (sigmaPE p1 a1 * (p1 - 1)) * (sigmaPE p2 a2 * (p2 - 1)) *
        (sigmaPE p3 a3 * (p3 - 1)) * (sigmaPE p4 a4 * (p4 - 1))) =
        8 * (S * (231 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1))) := by simp only [S]; ring
    have hEqR : 3 * 7 * 32 * ((5 * 5 ^ e5) * (23 * 23 ^ e23) *
        (p1 * p1 ^ a1) * (p2 * p2 ^ a2) * (p3 * p3 ^ a3) * (p4 * p4 ^ a4)) =
        8 * (460 * n * (p1 * p2 * p3 * p4)) := by simp only [n]; ring
    rw [hEqL, hEqR] at hmulc
    exact Nat.lt_of_mul_lt_mul_left hmulc
  have h5 : 2 * S < 5 * n := by
    have hrat_base : p1 * p2 * p3 * p4 * (226 * 228 * 232 * 238) ≤
        (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (227 * 229 * 233 * 239) := by
      have r1 : p1 * 226 ≤ 227 * (p1 - 1) := ratio_pred_le (by decide : 2 ≤ 227) hp1_ge
      have r2 : p2 * 228 ≤ 229 * (p2 - 1) := ratio_pred_le (by decide : 2 ≤ 229) hp2_ge
      have r3 : p3 * 232 ≤ 233 * (p3 - 1) := ratio_pred_le (by decide : 2 ≤ 233) hp3_ge
      have r4 : p4 * 238 ≤ 239 * (p4 - 1) := ratio_pred_le (by decide : 2 ≤ 239) hp4_ge
      have r1234 := Nat.mul_le_mul (Nat.mul_le_mul r1 r2) (Nat.mul_le_mul r3 r4)
      linarith
    have hconst : 2 * 460 * (227 * 229 * 233 * 239) ≤ 5 * 231 * (226 * 228 * 232 * 238) := by decide
    have h1 : 2 * S * (231 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (226 * 228 * 232 * 238) <
        2 * (460 * n * (p1 * p2 * p3 * p4)) * (226 * 228 * 232 * 238) := by
      have := Nat.mul_lt_mul_of_pos_left hS_lt (by decide : 0 < 2)
      have := Nat.mul_lt_mul_of_pos_right this (by decide : 0 < 226 * 228 * 232 * 238)
      linarith
    have h2 : 2 * (460 * n * (p1 * p2 * p3 * p4)) * (226 * 228 * 232 * 238) ≤
        5 * n * (231 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (226 * 228 * 232 * 238) := by
      calc 2 * (460 * n * (p1 * p2 * p3 * p4)) * (226 * 228 * 232 * 238)
          = (2 * 460 * n) * (p1 * p2 * p3 * p4 * (226 * 228 * 232 * 238)) := by ring
        _ ≤ (2 * 460 * n) * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (227 * 229 * 233 * 239)) :=
            Nat.mul_le_mul_left _ hrat_base
        _ = (2 * 460 * (227 * 229 * 233 * 239)) * (n * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1))) := by ring
        _ ≤ (5 * 231 * (226 * 228 * 232 * 238)) * (n * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1))) :=
            Nat.mul_le_mul_right _ hconst
        _ = 5 * n * (231 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (226 * 228 * 232 * 238) := by ring
    have hlt_tot : (2 * S) * ((231 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (226 * 228 * 232 * 238)) <
        (5 * n) * ((231 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (226 * 228 * 232 * 238)) := by
      linarith
    exact Nat.lt_of_mul_lt_mul_right hlt_tot
  refine ⟨?_, h5⟩
  by_contra hge
  have hp1_921 : 921 ≤ p1 := Nat.le_of_not_lt hge
  have r1 : p1 * 920 ≤ 921 * (p1 - 1) := ratio_pred_le (by decide : 2 ≤ 921) hp1_921
  have r2 : p2 * 922 ≤ 923 * (p2 - 1) := ratio_pred_le (by decide : 2 ≤ 923) (by omega)
  have r3 : p3 * 924 ≤ 925 * (p3 - 1) := ratio_pred_le (by decide : 2 ≤ 925) (by omega)
  have r4 : p4 * 926 ≤ 927 * (p4 - 1) := ratio_pred_le (by decide : 2 ≤ 927) (by omega)
  have r1234 : p1 * p2 * p3 * p4 * (920 * 922 * 924 * 926) ≤
      (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (921 * 923 * 925 * 927) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul r1 r2) (Nat.mul_le_mul r3 r4)
    linarith
  have hconst : 460 * (921 * 923 * 925 * 927) ≤ 2 * 231 * (920 * 922 * 924 * 926) := by decide
  have h1 : 2 * n * (231 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (920 * 922 * 924 * 926) <
      S * (231 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (920 * 922 * 924 * 926) := by
    have hfac : 0 < (231 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (920 * 922 * 924 * 926) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)) (by omega)) (by decide)
    have := Nat.mul_lt_mul_of_pos_right hAb hfac
    linarith
  have h2 : S * (231 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (920 * 922 * 924 * 926) <
      460 * n * (p1 * p2 * p3 * p4) * (920 * 922 * 924 * 926) := by
    have := Nat.mul_lt_mul_of_pos_right hS_lt (by decide : 0 < 920 * 922 * 924 * 926)
    linarith
  have h3 : 460 * n * (p1 * p2 * p3 * p4) * (920 * 922 * 924 * 926) ≤
      2 * n * (231 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (920 * 922 * 924 * 926) := by
    calc 460 * n * (p1 * p2 * p3 * p4) * (920 * 922 * 924 * 926)
        = (460 * n) * (p1 * p2 * p3 * p4 * (920 * 922 * 924 * 926)) := by ring
      _ ≤ (460 * n) * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (921 * 923 * 925 * 927)) :=
          Nat.mul_le_mul_left _ r1234
      _ = (460 * (921 * 923 * 925 * 927)) * (n * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1))) := by ring
      _ ≤ (2 * 231 * (920 * 922 * 924 * 926)) * (n * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1))) :=
          Nat.mul_le_mul_right _ hconst
      _ = 2 * n * (231 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (920 * 922 * 924 * 926) := by ring
  omega

private lemma close_225_ge18 {e5 e23 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (he5 : 3 ≤ e5) (he23 : 1 ≤ e23)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp1_ge : 227 ≤ p1) (hp2_ge : 229 ≤ p2) (hp3_ge : 233 ≤ p3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp1_lt : p1 < 921)
    (hnlt : 3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < 1000000000000000000000)
    (hAb : 2 * (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      ∑ d ∈ (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d)
    (h5 : 2 * (∑ d ∈ (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d) <
      5 * (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
    (hge18 : 18 ≤ (∑ d ∈ (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d) -
      2 * (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) :
    (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).Pseudoperfect := by
  set k5 := e5 - 3
  set k23 := e23 - 1
  have hpow5 : 5 ^ e5 = 5 ^ 3 * 5 ^ k5 := by rw [← pow_add]; congr 1; omega
  have hpow23 : 23 ^ e23 = 23 * 23 ^ k23 := by
    have : 23 ^ e23 = 23 ^ 1 * 23 ^ k23 := by rw [← pow_add]; congr 1; omega
    simpa using this
  set m0 : ℕ := 60375
  set m1 : ℕ := m0 * 5 ^ k5
  set m2 : ℕ := m1 * 23 ^ k23
  set m3 : ℕ := m2 * p1 ^ a1
  set m4 : ℕ := m3 * p2 ^ a2
  set m5 : ℕ := m4 * p3 ^ a3
  set m6 : ℕ := m5 * p4 ^ a4
  have hn_eq : 3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 = m6 := by
    simp only [m6, m5, m4, m3, m2, m1, m0]
    rw [hpow5, hpow23]
    ring
  have hp1_pos : 0 < p1 := by omega
  have hp2_pos : 0 < p2 := by omega
  have hp3_pos : 0 < p3 := by omega
  have hp4_pos : 0 < p4 := by omega
  have hm0_le_m2 : 60375 ≤ m2 := by
    have h1 : 1 ≤ 5 ^ k5 := Nat.one_le_pow k5 5 (by decide)
    have h2 : 1 ≤ 23 ^ k23 := Nat.one_le_pow k23 23 (by decide)
    have : 1 ≤ 5 ^ k5 * 23 ^ k23 := Nat.mul_pos h1 h2
    calc 60375 = 60375 * 1 := by ring
      _ ≤ 60375 * (5 ^ k5 * 23 ^ k23) := Nat.mul_le_mul_left _ this
      _ = m2 := by simp only [m2, m1, m0]; ring
  have hp2_lt : p2 < 41787 := by
    by_contra hge
    have h2 : 41787 ≤ p2 := Nat.le_of_not_lt hge
    have hp1a : 227 ≤ p1 ^ a1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
    have hp2a : 41787 ≤ p2 ^ a2 := le_trans h2 (Nat.le_self_pow (by omega) p2)
    have hp3a : 41787 ≤ p3 ^ a3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
    have hp4a : 41787 ≤ p4 ^ a4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
    have hbig : 1000000000000000000000 ≤ m6 := by
      calc 1000000000000000000000 ≤ 60375 * 227 * 41787 * 41787 * 41787 := by decide
        _ ≤ m2 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm0_le_m2 hp1a) hp2a) hp3a) hp4a
        _ = m6 := by simp only [m6, m5, m4, m3]
    rw [hn_eq] at hnlt; omega
  have hp3_lt : p3 < 564470 := by
    by_contra hge
    have h3 : 564470 ≤ p3 := Nat.le_of_not_lt hge
    have hp1a : 227 ≤ p1 ^ a1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
    have hp2a : 229 ≤ p2 ^ a2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
    have hp3a : 564470 ≤ p3 ^ a3 := le_trans h3 (Nat.le_self_pow (by omega) p3)
    have hp4a : 564470 ≤ p4 ^ a4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
    have hbig : 1000000000000000000000 ≤ m6 := by
      calc 1000000000000000000000 ≤ 60375 * 227 * 229 * 564470 * 564470 := by decide
        _ ≤ m2 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm0_le_m2 hp1a) hp2a) hp3a) hp4a
        _ = m6 := by simp only [m6, m5, m4, m3]
    rw [hn_eq] at hnlt; omega
  have hp4_lt : p4 < 1367494524 := by
    by_contra hge
    have h4 : 1367494524 ≤ p4 := Nat.le_of_not_lt hge
    have hp1a : 227 ≤ p1 ^ a1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
    have hp2a : 229 ≤ p2 ^ a2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
    have hp3a : 233 ≤ p3 ^ a3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
    have hp4a : 1367494524 ≤ p4 ^ a4 := le_trans h4 (Nat.le_self_pow (by omega) p4)
    have hbig : 1000000000000000000000 ≤ m6 := by
      calc 1000000000000000000000 ≤ 60375 * 227 * 229 * 233 * 1367494524 := by decide
        _ ≤ m2 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm0_le_m2 hp1a) hp2a) hp3a) hp4a
        _ = m6 := by simp only [m6, m5, m4, m3]
    rw [hn_eq] at hnlt; omega
  set U0 : ℕ := 59415
  set U1 : ℕ := U0 * 5 ^ k5
  set U2 : ℕ := U1 * 23 ^ k23
  set U3 : ℕ := U2 * p1 ^ a1
  set U4 : ℕ := U3 * p2 ^ a2
  set U5 : ℕ := U4 * p3 ^ a3
  set U6 : ℕ := U5 * p4 ^ a4
  have hcov1 : ∀ t, 18 ≤ t → t ≤ U1 → ∃ T ⊆ m1.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_coprime_seed_pow (by decide) (by decide) (by decide : 483 ∣ m0) (by decide : ¬ 5 ∣ 483)
      (by decide) cov_seed483 cov_M0 k5
  have hm1_pos : 0 < m1 := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hU0_le_U1 : 59415 ≤ U1 := Nat.le_mul_of_pos_right U0 (Nat.pow_pos (by decide))
  have hcov2 : ∀ t, 18 ≤ t → t ≤ U2 → ∃ T ⊆ m2.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_coprime_seed_pow hm1_pos (by decide) (dvd_trans (by decide : 2625 ∣ m0) ⟨5 ^ k5, rfl⟩)
      (by decide : ¬ 23 ∣ 2625) (by omega) cov_seed2625 hcov1 k23
  have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (Nat.pow_pos (by decide))
  have hU1_le_U2 : U1 ≤ U2 := Nat.le_mul_of_pos_right U1 (Nat.pow_pos (by decide))
  have hnd_p : ∀ q : ℕ, q.Prime → 227 ≤ q → ¬ q ∣ m2 := by
    intro q hq hq227 hd
    have hq_not_m0 : ¬ q ∣ 60375 := by
      intro hd0
      have hm0_fac : 60375 = 3 * 5 ^ 3 * 7 * 23 := by decide
      rw [hm0_fac] at hd0
      rcases hq.dvd_mul.mp hd0 with h1 | h23
      · rcases hq.dvd_mul.mp h1 with h2 | h7
        · rcases hq.dvd_mul.mp h2 with h3 | h5
          · rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3 with hq1 | rfl <;> omega
          · rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h5) with hq1 | rfl <;> omega
        · rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp h7 with hq1 | rfl <;> omega
      · rcases (Nat.dvd_prime (by decide : Nat.Prime 23)).mp h23 with hq1 | rfl <;> omega
    have hd_fac : q ∣ m0 * 5 ^ k5 * 23 ^ k23 := hd
    rcases hq.dvd_mul.mp hd_fac with h1 | h23
    · rcases hq.dvd_mul.mp h1 with h0 | h5
      · exact hq_not_m0 h0
      · rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h5) with hq1 | rfl <;> omega
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 23)).mp (hq.dvd_of_dvd_pow h23) with hq1 | rfl <;> omega
  have hnd1 : ¬ p1 ∣ m2 := hnd_p p1 hp1 hp1_ge
  have hcov3 : ∀ t, 18 ≤ t → t ≤ U3 → ∃ T ⊆ m3.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_coprime_seed_pow hm2_pos (by omega) (dvd_refl m2) hnd1 (by omega)
      (fun t ht1 ht2 => hcov2 t ht1 (by omega)) hcov2 a1
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (Nat.pow_pos hp1_pos)
  have hU3_ge : 59415 * 227 ≤ U3 := by
    have : 227 ≤ p1 ^ a1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
    exact Nat.mul_le_mul (by omega) this
  have hnd2 : ¬ p2 ∣ m3 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with hm | hp1d
    · exact hnd_p p2 hp2 (by omega) hm
    · rcases (Nat.dvd_prime hp1).mp (hp2.dvd_of_dvd_pow hp1d) with h21 | h2e <;> omega
  have hcov4 : ∀ t, 18 ≤ t → t ≤ U4 → ∃ T ⊆ m4.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_coprime_seed_pow hm3_pos (by omega) (dvd_refl m3) hnd2 (by omega)
      (fun t ht1 ht2 => hcov3 t ht1 (by omega)) hcov3 a2
  have hm4_pos : 0 < m4 := Nat.mul_pos hm3_pos (Nat.pow_pos hp2_pos)
  have hU4_ge : 59415 * 227 * 229 ≤ U4 := by
    have : 229 ≤ p2 ^ a2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
    exact Nat.mul_le_mul hU3_ge this
  have hnd3 : ¬ p3 ∣ m4 := by
    intro hd
    rcases hp3.dvd_mul.mp hd with hm | hp2d
    · rcases hp3.dvd_mul.mp hm with hm' | hp1d
      · exact hnd_p p3 hp3 (by omega) hm'
      · rcases (Nat.dvd_prime hp1).mp (hp3.dvd_of_dvd_pow hp1d) with h31 | h3e <;> omega
    · rcases (Nat.dvd_prime hp2).mp (hp3.dvd_of_dvd_pow hp2d) with h31 | h3e <;> omega
  have hcov5 : ∀ t, 18 ≤ t → t ≤ U5 → ∃ T ⊆ m5.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_coprime_seed_pow hm4_pos (by omega) (dvd_refl m4) hnd3 (by omega)
      (fun t ht1 ht2 => hcov4 t ht1 (by omega)) hcov4 a3
  have hm5_pos : 0 < m5 := Nat.mul_pos hm4_pos (Nat.pow_pos hp3_pos)
  have hU5_ge : 59415 * 227 * 229 * 233 ≤ U5 := by
    have : 233 ≤ p3 ^ a3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
    exact Nat.mul_le_mul hU4_ge this
  have hnd4 : ¬ p4 ∣ m5 := by
    intro hd
    rcases hp4.dvd_mul.mp hd with hm | hp3d
    · rcases hp4.dvd_mul.mp hm with hm' | hp2d
      · rcases hp4.dvd_mul.mp hm' with hm'' | hp1d
        · exact hnd_p p4 hp4 (by omega) hm''
        · rcases (Nat.dvd_prime hp1).mp (hp4.dvd_of_dvd_pow hp1d) with h41 | h4e <;> omega
      · rcases (Nat.dvd_prime hp2).mp (hp4.dvd_of_dvd_pow hp2d) with h41 | h4e <;> omega
    · rcases (Nat.dvd_prime hp3).mp (hp4.dvd_of_dvd_pow hp3d) with h41 | h4e <;> omega
  have hcov6 : ∀ t, 18 ≤ t → t ≤ U6 → ∃ T ⊆ m6.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_coprime_seed_pow hm5_pos (by omega) (dvd_refl m5) hnd4 (by omega)
      (fun t ht1 ht2 => hcov5 t ht1 (by omega)) hcov5 a4
  have hm6_pos : 0 < m6 := Nat.mul_pos hm5_pos (Nat.pow_pos hp4_pos)
  have hU6_ge : m6 ≤ 2 * U6 := by
    have hmul : 60375 ≤ 2 * 59415 := by decide
    have := Nat.mul_le_mul_right (5 ^ k5 * 23 ^ k23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) hmul
    calc m6 = 60375 * (5 ^ k5 * 23 ^ k23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
            simp only [m6, m5, m4, m3, m2, m1, m0]; ring
      _ ≤ 2 * 59415 * (5 ^ k5 * 23 ^ k23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := this
      _ = 2 * U6 := by simp only [U6, U5, U4, U3, U2, U1, U0]; ring
  rw [hn_eq] at hAb h5 hge18 ⊢
  obtain ⟨T, hT, hTsum⟩ := hcov6 ((∑ d ∈ m6.divisors, d) - 2 * m6) hge18 (by omega)
  exact pseudoperfect_of_complement hm6_pos hAb hT hTsum

private lemma mod3_single_sq_contra {sB ps pa pb pc : ℕ}
    (hsB2 : sB % 3 = 2)
    (hps : ps.Prime) (hpa : pa.Prime) (hpb : pb.Prime) (hpc : pc.Prime)
    (h5s : 5 ≤ ps) (h5a : 5 ≤ pa) (h5b : 5 ≤ pb) (h5c : 5 ≤ pc)
    (hmod3 : (sB * (1 + ps + ps * ps) * (pa + 1) * (pb + 1) * (pc + 1)) % 3 = 2) : False := by
  have hnot3 : ¬ 3 ∣ sB * (1 + ps + ps * ps) * (pa + 1) * (pb + 1) * (pc + 1) := by omega
  have hprime_ne0 : ∀ q : ℕ, q.Prime → 5 ≤ q → q % 3 ≠ 0 := by
    intro q hq hq5 h0
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h0) with h31 | h3q <;> omega
  have hps_ne := hprime_ne0 ps hps h5s
  have hpa_ne := hprime_ne0 pa hpa h5a
  have hpb_ne := hprime_ne0 pb hpb h5b
  have hpc_ne := hprime_ne0 pc hpc h5c
  have hps2 : ps % 3 = 2 := by
    by_contra hc
    have hps1 : ps % 3 = 1 := by omega
    have h3s : 3 ∣ (1 + ps + ps * ps) := by
      have : (1 + ps + ps * ps) % 3 = 0 := by
        have hmul : (ps * ps) % 3 = ((ps % 3) * (ps % 3)) % 3 := Nat.mul_mod ps ps 3
        rw [hps1] at hmul; omega
      exact Nat.dvd_of_mod_eq_zero this
    rcases h3s with ⟨k, hk⟩
    apply hnot3; exact ⟨sB * k * (pa + 1) * (pb + 1) * (pc + 1), by rw [hk]; ring⟩
  have hpa1 : pa % 3 = 1 := by
    by_contra hc; apply hnot3
    rcases (show 3 ∣ pa + 1 by omega) with ⟨k, hk⟩
    exact ⟨sB * (1 + ps + ps * ps) * k * (pb + 1) * (pc + 1), by rw [hk]; ring⟩
  have hpb1 : pb % 3 = 1 := by
    by_contra hc; apply hnot3
    rcases (show 3 ∣ pb + 1 by omega) with ⟨k, hk⟩
    exact ⟨sB * (1 + ps + ps * ps) * (pa + 1) * k * (pc + 1), by rw [hk]; ring⟩
  have hpc1 : pc % 3 = 1 := by
    by_contra hc; apply hnot3
    rcases (show 3 ∣ pc + 1 by omega) with ⟨k, hk⟩
    exact ⟨sB * (1 + ps + ps * ps) * (pa + 1) * (pb + 1) * k, by rw [hk]; ring⟩
  have hsm : (1 + ps + ps * ps) % 3 = 1 := by
    have hmul : (ps * ps) % 3 = ((ps % 3) * (ps % 3)) % 3 := Nat.mul_mod ps ps 3
    rw [hps2] at hmul; omega
  have ham : (pa + 1) % 3 = 2 := by omega
  have hbm : (pb + 1) % 3 = 2 := by omega
  have hcm : (pc + 1) % 3 = 2 := by omega
  have hrem : (sB * (1 + ps + ps * ps) * (pa + 1) * (pb + 1) * (pc + 1)) % 3 =
      (((((sB % 3) * ((1 + ps + ps * ps) % 3)) % 3 * ((pa + 1) % 3)) % 3 * ((pb + 1) % 3)) % 3 * ((pc + 1) % 3)) % 3 := by
    simp [Nat.mul_mod]
  rw [hrem, hsB2, hsm, ham, hbm, hcm] at hmod3
  omega

private lemma mod30_of_mod3_1 {q : ℕ} (ho : Odd q) (h3 : q % 3 = 1) (h50 : q % 5 ≠ 0) (h54 : q % 5 ≠ 4) :
    q % 30 = 1 ∨ q % 30 = 7 ∨ q % 30 = 13 := by
  have h2 : q % 2 = 1 := by rcases ho with ⟨k, rfl⟩; omega
  have h2' : (q % 30) % 2 = 1 := by omega
  have h3' : (q % 30) % 3 = 1 := by omega
  have h50' : (q % 30) % 5 ≠ 0 := by omega
  have h54' : (q % 30) % 5 ≠ 4 := by omega
  have hlt : q % 30 < 30 := Nat.mod_lt q (by decide)
  generalize q % 30 = r at h2' h3' h50' h54' hlt ⊢
  interval_cases r <;> omega

private lemma close_225_d2_d14 {e5 e23 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (he5 : 3 ≤ e5) (he23 : 1 ≤ e23)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3) (ho4 : Odd p4)
    (h1 : 227 ≤ p1) (h2 : 229 ≤ p2) (h3 : 233 ≤ p3) (h4 : 239 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp1_lt : p1 < 921)
    (hnlt : 3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < 1000000000000000000000)
    (hD_cases : 4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
      2 * (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 2 ∨
      4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
      2 * (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 14)
    (hdef : ∀ d ∈ (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors,
      d.Deficient) : False := by
  set n := 3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set S := 4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23 *
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hS_mod3 : S % 3 = 2 := by
    have h3n : 3 ∣ n := ⟨5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by simp only [n]; ring⟩
    rcases h3n with ⟨k, hk⟩
    rcases hD_cases with h2e | h14e
    · rw [h2e, hk]; omega
    · rw [h14e, hk]; omega
  have hnot3S : ¬ 3 ∣ S := by omega
  have hnot5S : ¬ 5 ∣ S := by
    intro h5S
    have h5n : 5 ∣ n := by
      rcases dvd_pow_self 5 (by omega : e5 ≠ 0) with ⟨c, hc⟩
      exact ⟨3 * c * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by simp only [n]; rw [hc]; ring⟩
    rcases h5S with ⟨a, ha⟩; rcases h5n with ⟨b, hb⟩
    rcases hD_cases with h2e | h14e <;> omega
  have he5_even : e5 % 2 = 0 := by
    by_contra hne
    have h0 := (sigmaPE_mod3_of_mod2 (by decide : 5 % 3 = 2) e5).2 (by omega)
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨c, hc⟩
    exact hnot3S ⟨4 * c * 8 * sigmaPE 23 e23 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4,
      by simp only [S]; rw [hc]; ring⟩
  have he23_even : e23 % 2 = 0 := by
    by_contra hne
    have h0 := (sigmaPE_mod3_of_mod2 (by decide : 23 % 3 = 2) e23).2 (by omega)
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨c, hc⟩
    exact hnot3S ⟨4 * sigmaPE 5 e5 * 8 * c * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4,
      by simp only [S]; rw [hc]; ring⟩
  have he5_4 : 4 ≤ e5 := by omega
  have he23_2 : 2 ≤ e23 := by omega
  have hp1_a1 : 227 ≤ p1 ^ a1 := le_trans h1 (Nat.le_self_pow (by omega) p1)
  have hp2_a2 : 229 ≤ p2 ^ a2 := le_trans h2 (Nat.le_self_pow (by omega) p2)
  have hp3_a3 : 233 ≤ p3 ^ a3 := le_trans h3 (Nat.le_self_pow (by omega) p3)
  have hp4_a4 : 239 ≤ p4 ^ a4 := le_trans h4 (Nat.le_self_pow (by omega) p4)
  have htail_ge : 227 * 229 * 233 * 239 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_a1 hp2_a2) hp3_a3) hp4_a4
  have hB_ge : 6943125 ≤ 3 * 5 ^ e5 * 7 * 23 ^ e23 := by
    have h5p : 5 ^ 4 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) he5_4
    have h23p : 23 ^ 2 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) he23_2
    calc 6943125 = 3 * 5 ^ 4 * 7 * 23 ^ 2 := by decide
      _ ≤ 3 * 5 ^ e5 * 7 * 23 ^ e23 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right 7 (Nat.mul_le_mul_left 3 h5p)) h23p
  have he5_le10 : e5 ≤ 10 := by
    by_contra hgt
    have h12 : 12 ≤ e5 := by omega
    have h5p : 5 ^ 12 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) h12
    have h23p : 23 ^ 2 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) he23_2
    have hB : 3 * 5 ^ 12 * 7 * 23 ^ 2 ≤ 3 * 5 ^ e5 * 7 * 23 ^ e23 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 7 (Nat.mul_le_mul_left 3 h5p)) h23p
    have hbig : 1000000000000000000000 ≤ n := by
      calc 1000000000000000000000 ≤ (3 * 5 ^ 12 * 7 * 23 ^ 2) * (227 * 229 * 233 * 239) := by decide
        _ ≤ (3 * 5 ^ e5 * 7 * 23 ^ e23) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul hB htail_ge
        _ = n := by simp only [n]; ring
    omega
  have he23_le4 : e23 ≤ 4 := by
    by_contra hgt
    have h6 : 6 ≤ e23 := by omega
    have h5p : 5 ^ 4 ≤ 5 ^ e5 := Nat.pow_le_pow_right (by decide) he5_4
    have h23p : 23 ^ 6 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by decide) h6
    have hB : 3 * 5 ^ 4 * 7 * 23 ^ 6 ≤ 3 * 5 ^ e5 * 7 * 23 ^ e23 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 7 (Nat.mul_le_mul_left 3 h5p)) h23p
    have hbig : 1000000000000000000000 ≤ n := by
      calc 1000000000000000000000 ≤ (3 * 5 ^ 4 * 7 * 23 ^ 6) * (227 * 229 * 233 * 239) := by decide
        _ ≤ (3 * 5 ^ e5 * 7 * 23 ^ e23) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul hB htail_ge
        _ = n := by simp only [n]; ring
    omega
  have hpow_ex : ∀ p a b : ℕ, 1 ≤ a → 227 ≤ p → b ≤ p → 227 ^ (a - 1) * b ≤ p ^ a := by
    intro p a b ha hp hb
    have hsplit : p ^ a = p ^ (a - 1) * p := by rw [← pow_succ]; congr 1; omega
    rw [hsplit]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) hb
  have hsum_tail_le5 : a1 + a2 + a3 + a4 ≤ 5 := by
    by_contra hgt
    have h6 : 2 ≤ (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) := by omega
    have hpow_tot : 227 ^ 2 * (227 * 229 * 233 * 239) ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      have r1 := hpow_ex p1 a1 227 ha1 h1 h1
      have r2 := hpow_ex p2 a2 229 ha2 (by omega) h2
      have r3 := hpow_ex p3 a3 233 ha3 (by omega) h3
      have r4 := hpow_ex p4 a4 239 ha4 (by omega) h4
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3) r4
      have h227 : 227 ^ 2 ≤ 227 ^ ((a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1)) :=
        Nat.pow_le_pow_right (by decide) h6
      have hpow_eq : 227 ^ (a1 - 1) * 227 * (227 ^ (a2 - 1) * 229) * (227 ^ (a3 - 1) * 233) * (227 ^ (a4 - 1) * 239) =
          227 ^ ((a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1)) * (227 * 229 * 233 * 239) := by
        simp only [pow_add]; ring
      calc 227 ^ 2 * (227 * 229 * 233 * 239)
          ≤ 227 ^ ((a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1)) * (227 * 229 * 233 * 239) :=
            Nat.mul_le_mul_right _ h227
        _ = 227 ^ (a1 - 1) * 227 * (227 ^ (a2 - 1) * 229) * (227 ^ (a3 - 1) * 233) * (227 ^ (a4 - 1) * 239) :=
            hpow_eq.symm
        _ ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := hmul
    have hbig : 1000000000000000000000 ≤ n := by
      calc 1000000000000000000000 ≤ 6943125 * (227 ^ 2 * (227 * 229 * 233 * 239)) := by decide
        _ ≤ (3 * 5 ^ e5 * 7 * 23 ^ e23) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul hB_ge hpow_tot
        _ = n := by simp only [n]; ring
    omega
  by_cases hsqfree : a1 + a2 + a3 + a4 = 4
  · have ha1_1 : a1 = 1 := by omega
    have ha2_1 : a2 = 1 := by omega
    have ha3_1 : a3 = 1 := by omega
    have ha4_1 : a4 = 1 := by omega
    subst ha1_1; subst ha2_1; subst ha3_1; subst ha4_1
    have hn_sf : n = 3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 * p2 * p3 * p4 := by simp only [n, pow_one]
    have hS_sf : S = 4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
      simp only [S, sigmaPE_1]
    have hp_mod3 : ∀ q : ℕ, q.Prime → 5 ≤ q → (q + 1) ∣ S → q % 3 = 1 := by
      intro q hq hq5 hqS
      have hne0 : q % 3 ≠ 0 := by
        intro h0; rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h0) with h31 | h3q <;> omega
      by_contra hc
      have h3q : 3 ∣ (q + 1) := by omega
      exact hnot3S (dvd_trans h3q hqS)
    have hp_mod5 : ∀ q : ℕ, (q + 1) ∣ S → q % 5 ≠ 4 := by
      intro q hqS h4'
      have h5q : 5 ∣ (q + 1) := by omega
      exact hnot5S (dvd_trans h5q hqS)
    have hd1S : (p1 + 1) ∣ S := ⟨4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23 * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hS_sf]; ring⟩
    have hd2S : (p2 + 1) ∣ S := ⟨4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23 * (p1 + 1) * (p3 + 1) * (p4 + 1), by rw [hS_sf]; ring⟩
    have hd3S : (p3 + 1) ∣ S := ⟨4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23 * (p1 + 1) * (p2 + 1) * (p4 + 1), by rw [hS_sf]; ring⟩
    have hd4S : (p4 + 1) ∣ S := ⟨4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23 * (p1 + 1) * (p2 + 1) * (p3 + 1), by rw [hS_sf]; ring⟩
    have hm1_3 := hp_mod3 p1 hp1 (by omega) hd1S
    have hm2_3 := hp_mod3 p2 hp2 (by omega) hd2S
    have hm3_3 := hp_mod3 p3 hp3 (by omega) hd3S
    have hm4_3 := hp_mod3 p4 hp4 (by omega) hd4S
    have hm1_5 := hp_mod5 p1 hd1S
    have hm2_5 := hp_mod5 p2 hd2S
    have hm3_5 := hp_mod5 p3 hd3S
    have hp12_6 : p1 + 6 ≤ p2 := by rcases ho1 with ⟨a, rfl⟩; rcases ho2 with ⟨b, rfl⟩; omega
    have hp23_6 : p2 + 6 ≤ p3 := by rcases ho2 with ⟨a, rfl⟩; rcases ho3 with ⟨b, rfl⟩; omega
    have hp34_6 : p3 + 6 ≤ p4 := by rcases ho3 with ⟨a, rfl⟩; rcases ho4 with ⟨b, rfl⟩; omega
    have hp1_mem : p1 ∈ P1_list := mem_P1_of_prime hp1 ho1 hm1_3 hm1_5 h1 hp1_lt
    have hp1_241 : 241 ≤ p1 := by
      have hall : allList (fun x => Nat.ble 241 x) P1_list = true := by decide
      exact Nat.ble_eq.mp (allList_sound hall p1 hp1_mem)
    have hp3_nd : ∀ q : ℕ, q ∈ [5, 7, 11, 13] → p3 % q ≠ 0 := by
      intro q hq h0
      have hq_le : 2 ≤ q ∧ q < 233 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> omega
      rcases (Nat.dvd_prime hp3).mp (Nat.dvd_of_mod_eq_zero h0) with hq1 | hqp <;> omega
    have hp3_nd5 : p3 % 5 ≠ 0 := hp3_nd 5 (by decide)
    have hp3_nd7 : p3 % 7 ≠ 0 := hp3_nd 7 (by decide)
    have hp3_nd11 : p3 % 11 ≠ 0 := hp3_nd 11 (by decide)
    have hp3_nd13 : p3 % 13 ≠ 0 := hp3_nd 13 (by decide)
    have hp3_mod30 : p3 % 30 = 1 ∨ p3 % 30 = 7 ∨ p3 % 30 = 13 :=
      mod30_of_mod3_1 ho3 hm3_3 hp3_nd5 hm3_5
    have hpw2 : [(3, 1), (5, e5), (7, 1), (23, e23), (p1, 1), (p2, 1)].Pairwise (fun a b => a.1 < b.1) := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      repeat (first | constructor | (intro _ h; cases h) | omega)
    have hpw3 : [(3, 1), (5, e5), (7, 1), (23, e23), (p1, 1), (p2, 1), (p3, 1)].Pairwise (fun a b => a.1 < b.1) := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      repeat (first | constructor | (intro _ h; cases h) | omega)
    have hpr2 : ∀ x ∈ [(3, 1), (5, e5), (7, 1), (23, e23), (p1, 1), (p2, 1)], x.1.Prime := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · exact hp1
      · exact hp2
    have hpr3 : ∀ x ∈ [(3, 1), (5, e5), (7, 1), (23, e23), (p1, 1), (p2, 1), (p3, 1)], x.1.Prime := by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · dsimp only; decide
      · exact hp1
      · exact hp2
      · exact hp3
    have hB_pos : 0 < 3 * 5 ^ e5 * 7 * 23 ^ e23 := by omega
    have hm2_pos : 0 < 3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 * p2 :=
      Nat.mul_pos (Nat.mul_pos hB_pos (by omega)) (by omega)
    have hm3_pos : 0 < 3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 * p2 * p3 :=
      Nat.mul_pos hm2_pos (by omega)
    have hm2_mem : 3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 * p2 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, hn_sf]
      refine ⟨⟨p3 * p4, by ring⟩, ?_⟩
      have h34 : 1 < p3 * p4 := by have : 233 * 239 ≤ p3 * p4 := Nat.mul_le_mul h3 h4; omega
      calc 3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 * p2
          = (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 * p2) * 1 := by ring
        _ < (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 * p2) * (p3 * p4) := Nat.mul_lt_mul_of_pos_left h34 hm2_pos
        _ = 3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 * p2 * p3 * p4 := by ring
    have hm3_mem : 3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 * p2 * p3 ∈ n.properDivisors := by
      rw [Nat.mem_properDivisors, hn_sf]
      refine ⟨⟨p4, by ring⟩, ?_⟩
      have h4_1 : 1 < p4 := by omega
      calc 3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 * p2 * p3
          = (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 * p2 * p3) * 1 := by ring
        _ < (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 * p2 * p3) * p4 := Nat.mul_lt_mul_of_pos_left h4_1 hm3_pos
        _ = 3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 * p2 * p3 * p4 := by ring
    have hdef2_raw := sum_divisors_lt_of_deficient hm2_pos (hdef _ hm2_mem)
    have hdef3_raw := sum_divisors_lt_of_deficient hm3_pos (hdef _ hm3_mem)
    have hsum2 := sum_divisors_pair_list [(3, 1), (5, e5), (7, 1), (23, e23), (p1, 1), (p2, 1)] hpw2 hpr2
    have hsum3 := sum_divisors_pair_list [(3, 1), (5, e5), (7, 1), (23, e23), (p1, 1), (p2, 1), (p3, 1)] hpw3 hpr3
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one, sigmaPE_1] at hsum2 hsum3
    have hdef2 : 4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23 * (p1 + 1) * (p2 + 1) <
        2 * (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 * p2) := by
      have hmul_eq : 3 * (5 ^ e5 * (7 * (23 ^ e23 * (p1 * p2)))) =
          3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 * p2 := by ring
      have hsig_eq : (3 + 1) * (sigmaPE 5 e5 * ((7 + 1) * (sigmaPE 23 e23 * ((p1 + 1) * (p2 + 1))))) =
          4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23 * (p1 + 1) * (p2 + 1) := by ring
      rw [hmul_eq, hsig_eq] at hsum2; rw [← hsum2]; exact hdef2_raw
    have hdef3 : 4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23 * (p1 + 1) * (p2 + 1) * (p3 + 1) <
        2 * (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 * p2 * p3) := by
      have hmul_eq : 3 * (5 ^ e5 * (7 * (23 ^ e23 * (p1 * (p2 * p3))))) =
          3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 * p2 * p3 := by ring
      have hsig_eq : (3 + 1) * (sigmaPE 5 e5 * ((7 + 1) * (sigmaPE 23 e23 * ((p1 + 1) * ((p2 + 1) * (p3 + 1)))))) =
          4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23 * (p1 + 1) * (p2 + 1) * (p3 + 1) := by ring
      rw [hmul_eq, hsig_eq] at hsum3; rw [← hsum3]; exact hdef3_raw
    have he5_mem : e5 = 4 ∨ e5 = 6 ∨ e5 = 8 ∨ e5 = 10 := by omega
    have he23_mem : e23 = 2 ∨ e23 = 4 := by omega
    have hB_lt : ∀ B : ℕ, B * (227 * 229 * 233 * 239) ≥ 1000000000000000000000 →
        B * p1 * p2 * p3 * p4 < 1000000000000000000000 → False := by
      intro B hge hlt
      have hT : 227 * 229 * 233 * 239 ≤ p1 * p2 * p3 * p4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
      have : B * (227 * 229 * 233 * 239) ≤ B * (p1 * p2 * p3 * p4) := Nat.mul_le_mul_left B hT
      have : B * (p1 * p2 * p3 * p4) = B * p1 * p2 * p3 * p4 := by ring
      omega
    have hp2_lt_of_B : ∀ B : ℕ, 173578125 ≤ B →
        B * p1 * p2 * p3 * p4 < 1000000000000000000000 → p2 < 4995 := by
      intro B hB hlt
      by_contra hge
      have h2' : 4995 ≤ p2 := Nat.le_of_not_lt hge
      have hbig : 1000000000000000000000 ≤ B * p1 * p2 * p3 * p4 := by
        calc 1000000000000000000000 ≤ 173578125 * 241 * 4995 * 5001 * 5007 := by decide
          _ ≤ B * p1 * p2 * p3 * p4 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB hp1_241) h2') (by omega)) (by omega)
      omega
    have hd14_of_7 : ∀ B sB : ℕ, 7 ∣ B → 7 ∣ sB →
        (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (B * p1 * p2 * p3 * p4) + 2 ∨
         sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (B * p1 * p2 * p3 * p4) + 14) →
        sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (B * p1 * p2 * p3 * p4) + 14 := by
      intro B sB h7B h7s hD
      rcases hD with h2e | h14e
      · rcases h7B with ⟨kb, rfl⟩; rcases h7s with ⟨ks, rfl⟩
        have hL : 7 * ks * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
            7 * (ks * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := by ring
        have hR : 2 * (7 * kb * p1 * p2 * p3 * p4) + 2 = 7 * (2 * kb * p1 * p2 * p3 * p4) + 2 := by ring
        rw [hL, hR] at h2e; omega
      · exact h14e
    rw [hn_sf] at hnlt
    rw [hn_sf, hS_sf] at hD_cases
    rcases he23_mem with rfl | rfl
    · rcases he5_mem with rfl | rfl | rfl | rfl
      · -- (4, 2)
        have hD14 := hd14_of_7 _ _ (by decide) (by decide) hD_cases
        have hB42 : 3 * 5 ^ 4 * 7 * 23 ^ 2 = 6943125 := by decide
        have hsB42 : 4 * sigmaPE 5 4 * 8 * sigmaPE 23 2 = 13820576 := by decide
        rw [hB42, hsB42] at hD14 hdef2 hdef3
        rw [hB42] at hnlt
        have hp2_lt : p2 < 4995 := by
          by_contra hge
          have h2' : 4995 ≤ p2 := Nat.le_of_not_lt hge
          have hcut_p1 : 13820576 * (p1 + 1) * (4995 + 1) * (4995 + 7) * (4995 + 13) ≤
              2 * (6943125 * p1 * 4995) * (4995 + 6) * (4995 + 12) := by
            have h1' : (p1 + 1) * 241 ≤ 242 * p1 := by linarith [hp1_241]
            have hconst : 13820576 * 242 * 4996 * 5002 * 5008 ≤ 2 * 6943125 * 241 * 4995 * 5001 * 5007 := by decide
            have hmul : (13820576 * (p1 + 1) * (4995 + 1) * (4995 + 7) * (4995 + 13)) * 241 ≤
                (2 * (6943125 * p1 * 4995) * (4995 + 6) * (4995 + 12)) * 241 := by
              calc (13820576 * (p1 + 1) * (4995 + 1) * (4995 + 7) * (4995 + 13)) * 241
                  = (13820576 * 4996 * 5002 * 5008) * ((p1 + 1) * 241) := by ring
                _ ≤ (13820576 * 4996 * 5002 * 5008) * (242 * p1) := Nat.mul_le_mul_left _ h1'
                _ = (13820576 * 242 * 4996 * 5002 * 5008) * p1 := by ring
                _ ≤ (2 * 6943125 * 241 * 4995 * 5001 * 5007) * p1 := Nat.mul_le_mul_right _ hconst
                _ = (2 * (6943125 * p1 * 4995) * (4995 + 6) * (4995 + 12)) * 241 := by ring
            exact Nat.le_of_mul_le_mul_right hmul (by decide)
          have hhab : 2 * (6943125 * p1 * p2 * p3 * p4) <
              13820576 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by linarith [hD14]
          exact ab_cut_p2_contra (m1 := 6943125 * p1) (s1 := 13820576 * (p1 + 1)) (q := 4995) (p4 := p4)
            (by decide) h2' hp23_6 (by linarith [hp23_6, hp34_6]) hcut_p1 hhab
        have hp2_mem := mem_P2_of_prime hp2 ho2 hm2_3 hm2_5 (by linarith [hp1_241, hp12_6]) hp2_lt
        exact elim_base_4_2 hp1_mem hp2_mem hp12_6 hp23_6 hp34_6 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hD14 hdef2 hdef3
      · -- (6, 2)
        have hD14 := hd14_of_7 _ _ (by decide) (by decide) hD_cases
        have hB62 : 3 * 5 ^ 6 * 7 * 23 ^ 2 = 173578125 := by decide
        have hsB62 : 4 * sigmaPE 5 6 * 8 * sigmaPE 23 2 = 345620576 := by decide
        rw [hB62, hsB62] at hD14 hdef2 hdef3
        rw [hB62] at hnlt
        have hp2_lt := hp2_lt_of_B _ (by decide) hnlt
        have hp2_mem := mem_P2_of_prime hp2 ho2 hm2_3 hm2_5 (by linarith [hp1_241, hp12_6]) hp2_lt
        exact elim_base_6_2 hp1_mem hp2_mem hp12_6 hp23_6 hp34_6 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hD14 hdef2 hdef3
      · -- (8, 2)
        have hD14 := hd14_of_7 _ _ (by decide) (by decide) hD_cases
        have hB82 : 3 * 5 ^ 8 * 7 * 23 ^ 2 = 4339453125 := by decide
        have hsB82 : 4 * sigmaPE 5 8 * 8 * sigmaPE 23 2 = 8640620576 := by decide
        rw [hB82, hsB82] at hD14 hdef2 hdef3
        rw [hB82] at hnlt
        have hp2_lt := hp2_lt_of_B _ (by decide) hnlt
        have hp2_mem := mem_P2_of_prime hp2 ho2 hm2_3 hm2_5 (by linarith [hp1_241, hp12_6]) hp2_lt
        exact elim_p1_list (B := 4339453125) (sB := 8640620576) (delta := 14) (d := 1)
          hp12_6 hp23_6 hp34_6 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hD14 hdef2 hdef3
          P2_blocks_ok P2_blocks_pos hp2_mem hp1_mem chk_8_2_d14
      · -- (10, 2)
        have hB102 : 3 * 5 ^ 10 * 7 * 23 ^ 2 = 108486328125 := by decide
        have hsB102 : 4 * sigmaPE 5 10 * 8 * sigmaPE 23 2 = 216015620576 := by decide
        rw [hB102, hsB102] at hdef2 hdef3
        rw [hB102] at hnlt
        have hp2_lt := hp2_lt_of_B _ (by decide) hnlt
        have hp2_mem := mem_P2_of_prime hp2 ho2 hm2_3 hm2_5 (by linarith [hp1_241, hp12_6]) hp2_lt
        exact checkBaseSizeOnly_sound hp12_6 hp23_6 hp34_6 hnlt hdef2 hdef3 hp1_mem P2_blocks_ok hp2_mem chk_size_10_2
    · rcases he5_mem with rfl | rfl | rfl | rfl
      · -- (4, 4)
        have hB44 : 3 * 5 ^ 4 * 7 * 23 ^ 4 = 3672913125 := by decide
        have hsB44 : 4 * sigmaPE 5 4 * 8 * sigmaPE 23 4 = 7311684512 := by decide
        rw [hB44, hsB44] at hD_cases hdef2 hdef3
        rw [hB44] at hnlt
        have hp2_lt := hp2_lt_of_B _ (by decide) hnlt
        have hp2_mem := mem_P2_of_prime hp2 ho2 hm2_3 hm2_5 (by linarith [hp1_241, hp12_6]) hp2_lt
        rcases hD_cases with hD2 | hD14
        · exact elim_p1_list (B := 3672913125) (sB := 7311684512) (delta := 2) (d := 3)
            hp12_6 hp23_6 hp34_6 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hD2 hdef2 hdef3
            P2_blocks_ok P2_blocks_pos hp2_mem hp1_mem chk_4_4_d2
        · exact elim_p1_list (B := 3672913125) (sB := 7311684512) (delta := 14) (d := 3)
            hp12_6 hp23_6 hp34_6 hp3_mod30 hp3_nd7 hp3_nd11 hp3_nd13 hnlt hD14 hdef2 hdef3
            P2_blocks_ok P2_blocks_pos hp2_mem hp1_mem chk_4_4_d14
      · -- (6, 4)
        have hB64 : 3 * 5 ^ 6 * 7 * 23 ^ 4 = 91822828125 := by decide
        have hsB64 : 4 * sigmaPE 5 6 * 8 * sigmaPE 23 4 = 182848284512 := by decide
        rw [hB64, hsB64] at hdef2 hdef3
        rw [hB64] at hnlt
        have hp2_lt := hp2_lt_of_B _ (by decide) hnlt
        have hp2_mem := mem_P2_of_prime hp2 ho2 hm2_3 hm2_5 (by linarith [hp1_241, hp12_6]) hp2_lt
        exact checkBaseSizeOnly_sound hp12_6 hp23_6 hp34_6 hnlt hdef2 hdef3 hp1_mem P2_blocks_ok hp2_mem chk_size_6_4
      · exact hB_lt _ (by decide) hnlt
      · exact hB_lt _ (by decide) hnlt
  · -- Single raised tail exponent a1 + a2 + a3 + a4 = 5: killed completely by mod 3!
    have h4cases : (a1 = 2 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
        (a1 = 1 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 1) ∨
        (a1 = 1 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 1) ∨
        (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 2) := by omega
    set sB := 4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23
    have hsB2 : sB % 3 = 2 := by
      have h5m := (sigmaPE_mod3_of_mod2 (by decide : 5 % 3 = 2) e5).1 he5_even
      have h23m := (sigmaPE_mod3_of_mod2 (by decide : 23 % 3 = 2) e23).1 he23_even
      have hcalc : sB % 3 = ((((4 % 3) * (sigmaPE 5 e5 % 3)) % 3 * (8 % 3)) % 3 * (sigmaPE 23 e23 % 3)) % 3 := by
        simp only [sB]; simp [Nat.mul_mod]
      rw [hcalc, h5m, h23m]
    rcases h4cases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hS_eq : S = sB * (1 + p1 + p1 * p1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
        simp only [S, sB, sigmaPE_1, sigmaPE_2]
      rw [hS_eq] at hS_mod3
      exact mod3_single_sq_contra hsB2 hp1 hp2 hp3 hp4 (by omega) (by omega) (by omega) (by omega) hS_mod3
    · have hS_eq : S = sB * (1 + p2 + p2 * p2) * (p1 + 1) * (p3 + 1) * (p4 + 1) := by
        simp only [S, sB, sigmaPE_1, sigmaPE_2]; ring
      rw [hS_eq] at hS_mod3
      exact mod3_single_sq_contra hsB2 hp2 hp1 hp3 hp4 (by omega) (by omega) (by omega) (by omega) hS_mod3
    · have hS_eq : S = sB * (1 + p3 + p3 * p3) * (p1 + 1) * (p2 + 1) * (p4 + 1) := by
        simp only [S, sB, sigmaPE_1, sigmaPE_2]; ring
      rw [hS_eq] at hS_mod3
      exact mod3_single_sq_contra hsB2 hp3 hp1 hp2 hp4 (by omega) (by omega) (by omega) (by omega) hS_mod3
    · have hS_eq : S = sB * (1 + p4 + p4 * p4) * (p1 + 1) * (p2 + 1) * (p3 + 1) := by
        simp only [S, sB, sigmaPE_1, sigmaPE_2]; ring
      rw [hS_eq] at hS_mod3
      exact mod3_single_sq_contra hsB2 hp4 hp1 hp2 hp3 (by omega) (by omega) (by omega) (by omega) hS_mod3

private lemma close_225_h2 :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨hprimes, hpw⟩ n hnlt hweird hdef
  rcases xs with _ | ⟨x0, xs1⟩; · cases hxs
  rcases xs1 with _ | ⟨x1, xs2⟩; · cases hxs; rename_i _ h; cases h
  rcases xs2 with _ | ⟨x2, xs3⟩; · cases hxs; rename_i _ h; cases h; rename_i _ h; cases h
  rcases xs3 with _ | ⟨x3, xs4⟩
  · cases hxs; rename_i _ h; cases h; rename_i _ h; cases h; rename_i _ h; cases h
  rcases xs4 with _ | ⟨_, _⟩
  swap
  · cases hxs; rename_i _ h; cases h; rename_i _ h; cases h; rename_i _ h; cases h; rename_i _ h; cases h
  rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩; · simp at hys_len
  rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩; · simp at hys_len
  rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩; · simp at hys_len
  rcases ys3 with _ | ⟨⟨p4, a4⟩, ys4⟩; · simp at hys_len
  rcases ys4 with _ | ⟨_, _⟩; swap; · simp at hys_len
  rcases x0 with ⟨q3, e3⟩
  rcases x1 with ⟨q5, e5⟩
  rcases x2 with ⟨q7, e7⟩
  rcases x3 with ⟨q23, e23⟩
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hq3, _, he3_eq⟩, hxs⟩
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hq5, he5_ge, _⟩, hxs⟩
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hq7, _, he7_eq⟩, hxs⟩
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hq23, he23_ge, _⟩, _⟩
  dsimp only at hq3 he3_eq hq5 he5_ge hq7 he7_eq hq23 he23_ge
  have he3_1 : e3 = 1 := (he3_eq rfl).symm
  have he7_1 : e7 = 1 := (he7_eq rfl).symm
  subst hq3; subst he3_1; subst hq5; subst hq7; subst he7_1; subst hq23
  simp only [List.foldr_cons, List.foldr_nil] at hys_fold
  rcases hys_fold with ⟨hp1_225, _, hp1_pr, hp1_odd, ha1_pos,
    hp2_c, _, hp2_pr, hp2_odd, ha2_pos,
    hp3_c, _, hp3_pr, hp3_odd, ha3_pos,
    hp4_c, _, hp4_pr, hp4_odd, ha4_pos, _⟩
  have hp1_227 : 227 ≤ p1 := prime_ge_227 hp1_pr hp1_225
  have hp2_229 : 229 ≤ p2 := by omega
  have hp3_233 : 233 ≤ p3 := prime_ge_233 hp3_pr (by omega)
  have hp4_239 : 239 ≤ p4 := prime_ge_239 hp4_pr (by omega)
  have hn_list : n = (([(3, 1), (5, e5), (7, 1), (23, e23)] ++
      [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := rfl
  have hn_eq : n = 3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    rw [hn_list]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_one]
    ring
  have hsum_eq := sum_divisors_pair_list
    ([(3, 1), (5, e5), (7, 1), (23, e23)] ++ [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]) hpw hprimes
  rw [← hn_list] at hsum_eq
  rw [hn_eq] at hsum_eq hnlt hweird hdef
  have h1021 : (10 : ℕ) ^ 21 = 1000000000000000000000 := by decide
  rw [h1021] at hnlt
  have hsig_prod : (([(3, 1), (5, e5), (7, 1), (23, e23)] ++
      [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]).map fun (x : ℕ × ℕ) => sigmaPE x.1 x.2).prod =
      4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have h3s : sigmaPE 3 1 = 4 := by decide
    have h7s : sigmaPE 7 1 = 8 := by decide
    rw [h3s, h7s]; ring
  rw [hsig_prod] at hsum_eq
  have hnpos : 0 < 3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    have hp1p : 0 < p1 := by omega
    have hp2p : 0 < p2 := by omega
    have hp3p : 0 < p3 := by omega
    have hp4p : 0 < p4 := by omega
    positivity
  have hAb : 2 * (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      ∑ d ∈ (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d := by
    have hab0 := hweird.1
    unfold Nat.Abundant at hab0
    have hsplit : ∑ d ∈ (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d =
        (∑ d ∈ (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors, d) +
        (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
      have h1 : ∑ d ∈ (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d =
          ∑ d ∈ insert (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
            (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors, d := by
        rw [Nat.insert_self_properDivisors hnpos.ne']
      rw [h1, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  have hAb_sig : 2 * (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [← hsum_eq]; exact hAb
  obtain ⟨hp1_lt921, h5_sig⟩ := abund_upper_and_p1_lt hp1_227 hp2_229 hp3_233 hp4_239 hp2_c hp3_c hp4_c hAb_sig
  by_cases hge18 : 18 ≤ (∑ d ∈ (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d) -
      2 * (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
  · have h5 : 2 * (∑ d ∈ (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d) <
        5 * (3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
      rwa [hsum_eq]
    exact hweird.2 (close_225_ge18 he5_ge he23_ge ha1_pos ha2_pos ha3_pos ha4_pos
      hp1_pr hp2_pr hp3_pr hp4_pr hp1_227 hp2_229 hp3_233 hp2_c hp3_c hp4_c hp1_lt921 hnlt hAb h5 hge18)
  · set m := 3 * 5 ^ e5 * 7 * 23 ^ e23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
    set S := 4 * sigmaPE 5 e5 * 8 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
    have hodd_m : Odd m := by
      have h1 : Odd 3 := by decide
      have h2 : Odd (5 ^ e5) := (by decide : Odd 5).pow
      have h3 : Odd 7 := by decide
      have h4 : Odd (23 ^ e23) := (by decide : Odd 23).pow
      exact ((((((h1.mul h2).mul h3).mul h4).mul hp1_odd.pow).mul hp2_odd.pow).mul hp3_odd.pow).mul hp4_odd.pow
    have h4S : 4 ∣ S := ⟨sigmaPE 5 e5 * 8 * sigmaPE 23 e23 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by simp only [S]; ring⟩
    have hAb_S : 2 * m < S := hAb_sig
    have hlt18 : S - 2 * m < 18 := by rw [← hsum_eq]; omega
    have hD_all : (S = 2 * m + 2 ∨ S = 2 * m + 14) ∨
        (S - 2 * m = 4 ∨ S - 2 * m = 6 ∨ S - 2 * m = 8 ∨ S - 2 * m = 10 ∨ S - 2 * m = 12 ∨ S - 2 * m = 16) := by
      rcases hodd_m with ⟨k, hk⟩; rcases h4S with ⟨j, hj⟩; omega
    rcases hD_all with h214 | hsmall
    · exact close_225_d2_d14 he5_ge he23_ge ha1_pos ha2_pos ha3_pos ha4_pos
        hp1_pr hp2_pr hp3_pr hp4_pr hp1_odd hp2_odd hp3_odd hp4_odd
        hp1_227 hp2_229 hp3_233 hp4_239 hp2_c hp3_c hp4_c hp1_lt921 hnlt h214 hdef
    · have hM0_dvd : 60375 ∣ m := by
        have h5d : 5 ^ 3 ∣ 5 ^ e5 := Nat.pow_dvd_pow 5 he5_ge
        have h23d : 23 ∣ 23 ^ e23 := dvd_pow_self 23 (by omega)
        rcases h5d with ⟨c5, hc5⟩; rcases h23d with ⟨c23, hc23⟩
        refine ⟨c5 * c23 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, ?_⟩
        simp only [m]; rw [hc5, hc23]; ring
      obtain ⟨T, hT, hTsum⟩ := close_small_even hnpos hM0_dvd hsmall
      have hTsum' : ∑ d ∈ T, d = (∑ d ∈ m.divisors, d) - 2 * m := by rw [hTsum, hsum_eq]
      exact hweird.2 (pseudoperfect_of_complement hnpos hAb hT hTsum')

end Erdos470Box225H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 :=
  Erdos470Box225H2.close_225_h2
