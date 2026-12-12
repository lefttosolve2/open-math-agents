import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H3.R1.H2.R1.H3.R1.H3:
-- hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H3.R1.H2.R1.H3.R1
-- Credit: @bdolan02
-- Erdos Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction (blob d43371131ff70fedce64d0c7571008981bc3a66b, extending the Erdos #470 box-closure framework);
-- self-contained Lean 4 proof closing [(3, 4, false), (7, 1, true), (11, 2, false), (19, 1, false)] 213 4 (10^21)
-- via [7, 1271340] proper-divisor subset-sum coverage of M0 = 3^4 * 7 * 11^2 * 19 = 1303533, a unified coprime-seed
-- prime-power interval lift across 3^(e3-4), 11^(e11-2), 19^(e19-1), and p1^a1..p4^a4 for all Delta(n) >= 7,
-- mod-4/7/9/11 pruning of Delta(n) in {2, 6}, finite kernel check for the unique raised-tail base (6, 4, 1),
-- mod-3/9 elimination of Delta(n) = 2 and single-square (e11 = 3, e19 = 1), and chunked block-indexed kernel
-- deficiency elimination across the 14 surviving squarefree bases at Delta(n) = 6.

/-!
# Box Closure (`3^(>=4), 7^1, 11^(>=2), 19^(>=1)` and Four Tail Primes `>= 213`) for Erdos #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3`:
`closes [(3, 4, false), (7, 1, true), (11, 2, false), (19, 1, false)] 213 4 (10 ^ 21)`.

## Proof structure
Every candidate has `n = 3^e3 * 7 * 11^e11 * 19^e19 * p1^a1 * p2^a2 * p3^a3 * p4^a4 < 10^21` with
`e3 >= 4`, `e11 >= 2`, `e19 >= 1`, `a1, a2, a3, a4 >= 1`, and ordered odd primes
`223 <= p1`, `227 <= p2`, `229 <= p3`, `233 <= p4`.

1. **Unconditional abundance and size bounds:**
   Since `sigma(3^e3)/3^e3 < 3/2`, `sigma(7)/7 = 8/7`, `sigma(11^e11)/11^e11 < 11/10`,
   `sigma(19^e19)/19^e19 < 19/18`, and `sigma(p^a)/p^a < p/(p-1)`, their product is bounded by
   `(209/105) * (p1/(p1-1)) * ...`, yielding `p1 < 835` and `2 * sigma(n) < 5 * n`, hence `2 * Delta(n) < n`.
   From `n < 10^21` and `M0 = 1303533`, we also have `p2 < 15096`, `p3 < 123105`, and `p4 < 66177715`.
2. **Uniform coverage of all excesses `7 <= Delta(n) < n / 2`:**
   The 59 proper divisors of `M0 = 3^4 * 7 * 11^2 * 19 = 1303533` cover `[7, 1271340]`
   (seed `[1, 3, 7, 9, 11, 19, 21, 27]` covers `[7, 91]` and greedy extension across the remaining 51
   proper divisors reaches `1271340`). A single coprime-seed prime-power lift lemma extends `[7, U]` across
   `3^(e3-4)` (seed `[1, 7, 11, 19]` of `1463` covering `[18, 20]`), `11^(e11-2)` (seed of `10773` covering
   `[19, 29]`), `19^(e19-1)` (seed of `68607` covering `[7, 25]`), and then `p1^a1, p2^a2, p3^a3, p4^a4`,
   reaching `U_final >= n / 2 > Delta(n)` and proving `n.Pseudoperfect`.
3. **Small excesses `Delta(n) < 7`:**
   From `4 | sigma(7) | sigma(n)` and odd `n`, `Delta(n) in {2, 6}`.
   Exclusion of `7 | sigma(n)` and `11 | sigma(n)` rules out `e3 in {4, 5, 9, 11}` and `e11 in {2, 5}`,
   so `e3 >= 6`, `e11 >= 3`, `B >= 129049767`, forcing `e3 in {6, 7, 8, 10, 12, 13}`, `e11 in {3, 4, 6}`,
   `e19 in {1, 2, 3}`, `a1 + a2 + a3 + a4 <= 5`, `p2 < 3264`, and `p3 < 12373`.
   - For `a1 + a2 + a3 + a4 = 5`, size forces `e19 = 1` and `e11 in {3, 4}`. Mod 9 rules out `e11 = 3`,
     while `e11 = 4` forces `e3 = 6` and `p4 < 273` (11 primes, eliminated by direct kernel `decide`).
   - For squarefree tails (`a1 = a2 = a3 = a4 = 1`), `9 ∤ sigma(n)` and mod 3/9 eliminate `Delta(n) = 2`
     entirely and leave 14 bases at `Delta(n) = 6` (9 with `v3(sB) = 1` and all `p_i = 1 (mod 3)`; 5 with
     `v3(sB) = 0` and one `p_i = 2 (mod 9)` plus three `p_j = 1 (mod 3)`). Chunked block-indexed kernel
     `decide` rules out all 29 `(base, residue)` shards via primitive-abundance deficiency of `m3`.
-/

namespace Erdos470Box213H3

/- ### Part 1: Divisor-sum identities, complement pseudoperfectness, and prime lower bounds -/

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

private lemma sigmaPE_3_mod3 (e : ℕ) : sigmaPE 3 e % 3 = 1 := by
  induction e with
  | zero => rfl
  | succ k ih =>
    rw [sigmaPE]
    have hd : 3 ∣ 3 ^ (k + 1) := dvd_pow_self 3 (Nat.succ_ne_zero k)
    omega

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

private lemma prime_ge_223 {p : ℕ} (hp : p.Prime) (h : 213 ≤ p) : 223 ≤ p := by
  by_contra hlt
  have : p < 223 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_227 {p : ℕ} (hp : p.Prime) (h : 225 ≤ p) : 227 ≤ p := by
  by_contra hlt
  have : p < 227 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_229 {p : ℕ} (_hp : p.Prime) (h : 229 ≤ p) : 229 ≤ p := h

private lemma prime_ge_233 {p : ℕ} (hp : p.Prime) (h : 231 ≤ p) : 233 ≤ p := by
  by_contra hlt
  have : p < 233 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma ratio_pred_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have hb : 2 ≤ b := le_trans ha hab
  zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
  nlinarith

/- ### Part 2: Seed coverage of `1303533 = 3^4 * 7 * 11^2 * 19` and coprime-seed lift -/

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

private def seedM0 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 27]
private def extM0 : List ℕ := [33, 57, 63, 77, 81, 99, 121, 133, 171, 189, 209, 231, 297, 363, 399, 513, 567, 627, 693, 847, 891, 1089, 1197, 1463, 1539, 1881, 2079, 2299, 2541, 3267, 3591, 4389, 5643, 6237, 6897, 7623, 9801, 10773, 13167, 16093, 16929, 20691, 22869, 39501, 48279, 62073, 68607, 118503, 144837, 186219, 434511]

private lemma seedM0_sub : seedM0.toFinset ⊆ (1303533 : ℕ).properDivisors := by
  intro x hx
  have hall : seedM0.all (fun y => decide (1303533 % y == 0) && decide (y < 1303533)) = true := by decide
  have h1 := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma extM0_sub : extM0.toFinset ⊆ (1303533 : ℕ).properDivisors := by
  intro x hx
  have hall : extM0.all (fun y => decide (1303533 % y == 0) && decide (y < 1303533)) = true := by decide
  have h1 := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma cov_M0 : ∀ t, 7 ≤ t → t ≤ 1271340 →
    ∃ T ⊆ (1303533 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have hseed_nd : seedM0.Nodup := by decide
  have hext_nd : extM0.Nodup := by decide
  have hseed_cov : ∀ t, 7 ≤ t → t ≤ 91 → ∃ T ⊆ seedM0.toFinset, ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    exact checkInterval_sound hseed_nd (by decide : checkInterval seedM0 7 85 = true) t ht1 (by omega)
  have hdisj : ∀ d ∈ extM0, d ∉ seedM0.toFinset := by
    intro d hd hmem
    have hall : extM0.all (fun x => !seedM0.contains x) = true := by decide
    have h1 := List.all_eq_true.mp hall d hd
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
    exact h1 (List.mem_toFinset.mp hmem)
  have hchk : greedyCheck 7 91 extM0 = true := by decide
  have hsum : 91 + extM0.sum = 1271340 := by decide
  intro t ht1 ht2
  obtain ⟨T, hT, hs⟩ := greedyCheck_sound extM0 seedM0.toFinset 91 hext_nd hdisj (by decide) hseed_cov hchk t ht1 (by omega)
  exact ⟨T, Finset.Subset.trans hT (Finset.union_subset seedM0_sub extM0_sub), hs⟩

private def seed1463 : List ℕ := [1, 7, 11, 19]
private def seed10773 : List ℕ := [1, 3, 7, 9, 19, 21, 27, 57]
private def seed68607 : List ℕ := [1, 3, 7, 9, 11, 21, 27, 33]

private lemma cov_seed1463 : ∀ t, 18 ≤ t → t < 18 + 3 →
    ∃ T ⊆ (1463 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have hnd : seed1463.Nodup := by decide
  have hsub : seed1463.toFinset ⊆ (1463 : ℕ).properDivisors := by
    intro x hx
    have hall : seed1463.all (fun y => decide (1463 % y == 0) && decide (y < 1463)) = true := by decide
    have h1 := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩
  intro t ht1 ht2
  obtain ⟨T, hT, hs⟩ := checkInterval_sound hnd (by decide : checkInterval seed1463 18 3 = true) t ht1 ht2
  exact ⟨T, Finset.Subset.trans hT hsub, hs⟩

private lemma cov_seed10773 : ∀ t, 19 ≤ t → t < 19 + 11 →
    ∃ T ⊆ (10773 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have hnd : seed10773.Nodup := by decide
  have hsub : seed10773.toFinset ⊆ (10773 : ℕ).properDivisors := by
    intro x hx
    have hall : seed10773.all (fun y => decide (10773 % y == 0) && decide (y < 10773)) = true := by decide
    have h1 := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩
  intro t ht1 ht2
  obtain ⟨T, hT, hs⟩ := checkInterval_sound hnd (by decide : checkInterval seed10773 19 11 = true) t ht1 ht2
  exact ⟨T, Finset.Subset.trans hT hsub, hs⟩

private lemma cov_seed68607 : ∀ t, 7 ≤ t → t < 7 + 19 →
    ∃ T ⊆ (68607 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have hnd : seed68607.Nodup := by decide
  have hsub : seed68607.toFinset ⊆ (68607 : ℕ).properDivisors := by
    intro x hx
    have hall : seed68607.all (fun y => decide (68607 % y == 0) && decide (y < 68607)) = true := by decide
    have h1 := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩
  intro t ht1 ht2
  obtain ⟨T, hT, hs⟩ := checkInterval_sound hnd (by decide : checkInterval seed68607 7 19 = true) t ht1 ht2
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

/- ### Part 3: Block-indexed kernel verification engine for small excesses -/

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

private def smallPrimes113 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

private def noSmallDiv113 (n : ℕ) : Bool :=
  allList (fun q => !Nat.beq (n % q) 0) smallPrimes113

private lemma noSmallDiv113_of_prime {p : ℕ} (hp : p.Prime) (h223 : 223 ≤ p) :
    noSmallDiv113 p = true := by
  have hall : allList (fun q => Nat.ble 2 q && Nat.blt q 223) smallPrimes113 = true := by decide
  have h1 : ∀ q ∈ smallPrimes113, (!Nat.beq (p % q) 0) = true := by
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
      allList (fun q => !Nat.beq (p % q) 0) l = true from this smallPrimes113 h1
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

private def checkStep (step start : ℕ) (L : List ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let n := start + step * k
    if noSmallDiv113 n then
      if memNat n L then checkStep step start L k else false
    else checkStep step start L k

private lemma checkStep_sound {step start : ℕ} {L : List ℕ} :
    ∀ {steps : ℕ}, checkStep step start L steps = true →
      ∀ k, k < steps → noSmallDiv113 (start + step * k) = true → start + step * k ∈ L
  | 0, _, _, hk, _ => by omega
  | s + 1, h, k, hk, hnsd => by
    simp only [checkStep] at h
    by_cases hks : k = s
    · subst hks
      rw [hnsd] at h; simp only [↓reduceIte] at h
      split at h
      · rename_i hmem; exact memNat_sound hmem
      · simp at h
    · have hrec : checkStep step start L s = true := by
        split at h
        · split at h
          · exact h
          · simp at h
        · exact h
      exact checkStep_sound hrec k (by omega) hnsd

private lemma mem_of_checkStep {step start steps p rem : ℕ} {L : List ℕ}
    (hchk : checkStep step start L steps = true)
    (_hstep : 0 < step) (hlo : start ≤ p) (hhi : p < start + step * steps)
    (hstart : start % step = rem) (hp : p % step = rem)
    (hnsd : noSmallDiv113 p = true) : p ∈ L := by
  have hdvd : step ∣ (p - start) := by
    have h1 : (p - start) % step = 0 := by
      have hpa := Nat.div_add_mod p step
      have hsa := Nat.div_add_mod start step
      have hdiv_le : start / step ≤ p / step := Nat.div_le_div_right hlo
      have hsub : p - start = step * (p / step - start / step) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      rw [hsub, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero h1
  have heq : start + step * ((p - start) / step) = p := by
    have := Nat.mul_div_cancel' hdvd; omega
  have hk : (p - start) / step < steps := by
    have hlt : step * ((p - start) / step) < step * steps := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  rw [← heq]
  exact checkStep_sound hchk ((p - start) / step) hk (heq.symm ▸ hnsd)

private def memBlocks (x : ℕ) : List (ℕ × ℕ × List ℕ) → Bool
  | [] => false
  | (f, l, blk) :: rest =>
    if Nat.ble f x && Nat.ble x l then memNat x blk else memBlocks x rest

private def checkStepB (step start : ℕ) (B : List (ℕ × ℕ × List ℕ)) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let n := start + step * k
    if noSmallDiv113 n then
      if memBlocks n B then checkStepB step start B k else false
    else checkStepB step start B k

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

private lemma checkStepB_sound {step start : ℕ} {B : List (ℕ × ℕ × List ℕ)} :
    ∀ {steps : ℕ}, checkStepB step start B steps = true →
      ∀ k, k < steps → noSmallDiv113 (start + step * k) = true → inBlocks (start + step * k) B
  | 0, _, _, hk, _ => by omega
  | s + 1, h, k, hk, hnsd => by
    simp only [checkStepB] at h
    by_cases hks : k = s
    · subst hks
      rw [hnsd] at h; simp only [↓reduceIte] at h
      split at h
      · rename_i hmem; exact memBlocks_sound hmem
      · simp at h
    · have hrec : checkStepB step start B s = true := by
        split at h
        · split at h
          · exact h
          · simp at h
        · exact h
      exact checkStepB_sound hrec k (by omega) hnsd

private lemma mem_blocks_of_checkStepB {step start steps p rem : ℕ} {B : List (ℕ × ℕ × List ℕ)}
    (hchk : checkStepB step start B steps = true)
    (_hstep : 0 < step) (hlo : start ≤ p) (hhi : p < start + step * steps)
    (hstart : start % step = rem) (hp : p % step = rem)
    (hnsd : noSmallDiv113 p = true) : inBlocks p B := by
  have hdvd : step ∣ (p - start) := by
    have h1 : (p - start) % step = 0 := by
      have hpa := Nat.div_add_mod p step
      have hsa := Nat.div_add_mod start step
      have hdiv_le : start / step ≤ p / step := Nat.div_le_div_right hlo
      have hsub : p - start = step * (p / step - start / step) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      rw [hsub, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero h1
  have heq : start + step * ((p - start) / step) = p := by
    have := Nat.mul_div_cancel' hdvd; omega
  have hk : (p - start) / step < steps := by
    have hlt : step * ((p - start) / step) < step * steps := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  rw [← heq]
  exact checkStepB_sound hchk ((p - start) / step) hk (heq.symm ▸ hnsd)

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

private lemma delta6_p3_mono {m2 s2 q p3 : ℕ} (hq_le : q ≤ p3)
    (hq_def : s2 * (q + 1) < 2 * (m2 * q))
    (hq_cut : s2 * (q + 1) - 6 < (2 * (m2 * q) - s2 * (q + 1)) * (q + 2))
    (hp3_def : s2 * (p3 + 1) < 2 * (m2 * p3)) :
    s2 * (p3 + 1) - 6 < (2 * (m2 * p3) - s2 * (p3 + 1)) * (p3 + 2) := by
  have h1 : s2 * (q + 1) < 2 * m2 * q := by linarith
  have h2 : s2 * (p3 + 1) < 2 * m2 * p3 := by linarith
  have hD2 : s2 < 2 * m2 := by nlinarith
  have hq_pos : 1 ≤ q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    subst hq0; omega
  have hdiff : 0 ≤ ((p3 : ℤ) - q) * (((2 * (m2 : ℤ) - s2) * ((p3 : ℤ) + q + 2) - 2 * s2)) := by
    have ha : (0 : ℤ) ≤ (p3 : ℤ) - q := by omega
    have hb : (0 : ℤ) < (2 * (m2 : ℤ) - s2) * q - s2 := by zify at h1; nlinarith
    have hc : (0 : ℤ) < (2 * (m2 : ℤ) - s2) * p3 - s2 := by zify at h2; nlinarith
    have hd : (0 : ℤ) ≤ (2 * (m2 : ℤ) - s2) * 2 := by zify at hD2; nlinarith
    have he : (2 * (m2 : ℤ) - s2) * ((p3 : ℤ) + q + 2) - 2 * s2 =
        ((2 * (m2 : ℤ) - s2) * p3 - s2) + ((2 * (m2 : ℤ) - s2) * q - s2) + (2 * (m2 : ℤ) - s2) * 2 := by ring
    nlinarith
  have hq_ineq : (s2 : ℤ) * (q + 1) - 6 < (2 * (m2 : ℤ) * q - s2 * (q + 1)) * (q + 2) := by
    zify [show s2 * (q + 1) ≤ 2 * (m2 * q) by omega] at hq_cut
    by_cases hs2_ge : 6 ≤ s2 * (q + 1)
    · zify [hs2_ge] at hq_cut; linarith
    · have hpos : (1 : ℤ) ≤ (2 * (m2 : ℤ) * q - s2 * (q + 1)) := by zify at h1; linarith
      have hs0 : (s2 : ℤ) * (q + 1) ≤ 5 := by
        have : s2 * (q + 1) ≤ 5 := by omega
        exact_mod_cast this
      nlinarith
  have hid : ((2 * (m2 : ℤ) * p3 - s2 * (p3 + 1)) * (p3 + 2) - (s2 * (p3 + 1) - 6)) -
      ((2 * (m2 : ℤ) * q - s2 * (q + 1)) * (q + 2) - (s2 * (q + 1) - 6)) =
      ((p3 : ℤ) - q) * ((2 * (m2 : ℤ) - s2) * ((p3 : ℤ) + q + 2) - 2 * s2) := by ring
  have hp3_ineq : (s2 : ℤ) * (p3 + 1) - 6 < (2 * (m2 : ℤ) * p3 - s2 * (p3 + 1)) * (p3 + 2) := by
    linarith
  have hle1 : s2 * (p3 + 1) ≤ 2 * (m2 * p3) := by omega
  by_cases hs2p : 6 ≤ s2 * (p3 + 1)
  · zify [hle1, hs2p]; linarith
  · have hpos : 1 ≤ 2 * (m2 * p3) - s2 * (p3 + 1) := by omega
    have h0 : s2 * (p3 + 1) - 6 = 0 := by omega
    rw [h0]; nlinarith

private lemma def_mono_le {m s x y : ℕ} (hxy : x ≤ y) (hD : s < 2 * m)
    (hy : 2 * m * y ≤ s * (y + 1)) : 2 * m * x ≤ s * (x + 1) := by
  have : (2 * m - s) * x ≤ (2 * m - s) * y := Nat.mul_le_mul_left _ hxy
  zify [show s ≤ 2 * m by omega] at this hy ⊢
  nlinarith

private lemma ab_cut_p2_contra {m1 s1 q p2 p3 p4 : ℕ}
    (hq_pos : 0 < q) (hq_le : q ≤ p2) (hp3 : p2 + 2 ≤ p3) (hp4 : p2 + 4 ≤ p4)
    (hcut : s1 * (q + 1) * (q + 3) * (q + 5) ≤ 2 * (m1 * q) * (q + 2) * (q + 4))
    (hab : 2 * (m1 * p2 * p3 * p4) < s1 * (p2 + 1) * (p3 + 1) * (p4 + 1)) : False := by
  have h1 : (p2 + 1) * q ≤ (q + 1) * p2 := by nlinarith
  have h2 : (p3 + 1) * (q + 2) ≤ (q + 3) * p3 := by nlinarith
  have h3 : (p4 + 1) * (q + 4) ≤ (q + 5) * p4 := by nlinarith
  have h12 : (p2 + 1) * (p3 + 1) * (q * (q + 2)) ≤ (q + 1) * (q + 3) * (p2 * p3) := by
    calc (p2 + 1) * (p3 + 1) * (q * (q + 2))
        = ((p2 + 1) * q) * ((p3 + 1) * (q + 2)) := by ring
      _ ≤ ((q + 1) * p2) * ((q + 3) * p3) := Nat.mul_le_mul h1 h2
      _ = (q + 1) * (q + 3) * (p2 * p3) := by ring
  have h123 : (p2 + 1) * (p3 + 1) * (p4 + 1) * (q * (q + 2) * (q + 4)) ≤
      (q + 1) * (q + 3) * (q + 5) * (p2 * p3 * p4) := by
    calc (p2 + 1) * (p3 + 1) * (p4 + 1) * (q * (q + 2) * (q + 4))
        = ((p2 + 1) * (p3 + 1) * (q * (q + 2))) * ((p4 + 1) * (q + 4)) := by ring
      _ ≤ ((q + 1) * (q + 3) * (p2 * p3)) * ((q + 5) * p4) := Nat.mul_le_mul h12 h3
      _ = (q + 1) * (q + 3) * (q + 5) * (p2 * p3 * p4) := by ring
  have hpos : 0 < q * (q + 2) * (q + 4) := Nat.mul_pos (Nat.mul_pos hq_pos (by omega)) (by omega)
  have hmul : s1 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (q * (q + 2) * (q + 4)) ≤
      2 * (m1 * p2 * p3 * p4) * (q * (q + 2) * (q + 4)) := by
    calc s1 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (q * (q + 2) * (q + 4))
        = s1 * ((p2 + 1) * (p3 + 1) * (p4 + 1) * (q * (q + 2) * (q + 4))) := by ring
      _ ≤ s1 * ((q + 1) * (q + 3) * (q + 5) * (p2 * p3 * p4)) := Nat.mul_le_mul_left s1 h123
      _ = (s1 * (q + 1) * (q + 3) * (q + 5)) * (p2 * p3 * p4) := by ring
      _ ≤ (2 * (m1 * q) * (q + 2) * (q + 4)) * (p2 * p3 * p4) := Nat.mul_le_mul_right _ hcut
      _ = 2 * (m1 * p2 * p3 * p4) * (q * (q + 2) * (q + 4)) := by ring
  have hlt : 2 * (m1 * p2 * p3 * p4) * (q * (q + 2) * (q + 4)) <
      s1 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (q * (q + 2) * (q + 4)) :=
    Nat.mul_lt_mul_of_pos_right hab hpos
  omega

private def checkP3List (m2 s2 : ℕ) : List ℕ → Bool
  | [] => true
  | p3 :: rest =>
    let m3 := m2 * p3
    if Nat.ble 1000000000000000000000 (m3 * (p3 + 2)) then true
    else
      let s3 := s2 * (p3 + 1)
      if Nat.ble (2 * m3) s3 then checkP3List m2 s2 rest
      else
        let D3 := 2 * m3 - s3
        if Nat.blt (s3 - 6) (D3 * (p3 + 2)) then true
        else if Nat.beq ((s3 - 6) % D3) 0 then false
        else checkP3List m2 s2 rest

private lemma checkP3List_sound {m2 s2 p3 : ℕ}
    (hsz : m2 * p3 * (p3 + 2) < 1000000000000000000000)
    (hdef : s2 * (p3 + 1) < 2 * (m2 * p3))
    (hcut : (2 * (m2 * p3) - s2 * (p3 + 1)) * (p3 + 2) ≤ s2 * (p3 + 1) - 6)
    (hmod : (s2 * (p3 + 1) - 6) % (2 * (m2 * p3) - s2 * (p3 + 1)) = 0) :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) → p3 ∈ L → checkP3List m2 s2 L = true → False
  | [], _, hmem, _ => by cases hmem
  | q :: rest, hpw, hmem, hchk => by
    rw [List.pairwise_cons] at hpw
    have hq_le : q ≤ p3 := by
      rcases List.mem_cons.mp hmem with rfl | hmr
      · exact le_refl _
      · exact le_of_lt (hpw.1 p3 hmr)
    simp only [checkP3List] at hchk
    split at hchk
    · rename_i hbig
      simp only [Nat.ble_eq] at hbig
      have hle : m2 * q * (q + 2) ≤ m2 * p3 * (p3 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m2 hq_le) (by omega)
      omega
    · split at hchk
      · rename_i hnd
        simp only [Nat.ble_eq] at hnd
        have hne : p3 ≠ q := by intro heq; subst heq; omega
        rcases List.mem_cons.mp hmem with hEq | hmr
        · exact hne hEq
        · exact checkP3List_sound hsz hdef hcut hmod hpw.2 hmr hchk
      · rename_i hnd
        simp only [Nat.ble_eq, not_le] at hnd
        split at hchk
        · rename_i hcutq
          simp only [Nat.blt_eq] at hcutq
          have hcontra := delta6_p3_mono hq_le hnd hcutq hdef
          omega
        · split at hchk
          · simp at hchk
          · rename_i hmodq
            simp only [Nat.beq_eq] at hmodq
            rcases List.mem_cons.mp hmem with rfl | hmr
            · exact hmodq hmod
            · exact checkP3List_sound hsz hdef hcut hmod hpw.2 hmr hchk

private def checkP3Blocks (m2 s2 p2 : ℕ) : List (ℕ × ℕ × List ℕ) → Bool
  | [] => true
  | (firstP, lastP, blk) :: rest =>
    if Nat.ble lastP p2 then checkP3Blocks m2 s2 p2 rest
    else if Nat.ble (2 * m2 * lastP) (s2 * (lastP + 1)) then checkP3Blocks m2 s2 p2 rest
    else
      let m3f := m2 * firstP
      if Nat.ble 1000000000000000000000 (m3f * (firstP + 2)) then true
      else
        let s3f := s2 * (firstP + 1)
        if Nat.blt s3f (2 * m3f) && Nat.blt (s3f - 6) ((2 * m3f - s3f) * (firstP + 2)) then true
        else if checkP3List m2 s2 blk then checkP3Blocks m2 s2 p2 rest else false

private lemma checkP3Blocks_sound {m2 s2 p2 p3 : ℕ}
    (hp23 : p2 < p3) (hD2 : s2 < 2 * m2)
    (hsz : m2 * p3 * (p3 + 2) < 1000000000000000000000)
    (hdef : s2 * (p3 + 1) < 2 * (m2 * p3))
    (hcut : (2 * (m2 * p3) - s2 * (p3 + 1)) * (p3 + 2) ≤ s2 * (p3 + 1) - 6)
    (hmod : (s2 * (p3 + 1) - 6) % (2 * (m2 * p3) - s2 * (p3 + 1)) = 0) :
    ∀ {B : List (ℕ × ℕ × List ℕ)}, blocksOK B = true → inBlocks p3 B →
      checkP3Blocks m2 s2 p2 B = true → False
  | [], _, hin, _ => by rcases hin with ⟨_, hb, _⟩; cases hb
  | (f, l, blk) :: rest, hok, hin, hchk => by
    have hf_le : f ≤ p3 := inBlocks_first_le hok hin
    simp only [blocksOK, Bool.and_eq_true] at hok
    have hsort : blk.Pairwise (· < ·) := isSorted_pairwise hok.1.1.1
    have hblk_bnd : ∀ x ∈ blk, f ≤ x ∧ x ≤ l := by
      intro x hx
      have h1 := allList_sound hok.1.1.2 x hx
      simp only [Bool.and_eq_true, Nat.ble_eq] at h1
      exact h1
    have hcases : p3 ∈ blk ∨ inBlocks p3 rest := by
      rcases hin with ⟨b, hb, hpb⟩
      rcases List.mem_cons.mp hb with rfl | hbrest
      · exact Or.inl hpb
      · exact Or.inr ⟨b, hbrest, hpb⟩
    simp only [checkP3Blocks] at hchk
    split at hchk
    · rename_i hlp2
      simp only [Nat.ble_eq] at hlp2
      rcases hcases with hmem | hrest
      · have := (hblk_bnd p3 hmem).2; omega
      · exact checkP3Blocks_sound hp23 hD2 hsz hdef hcut hmod hok.2 hrest hchk
    · split at hchk
      · rename_i hldef
        simp only [Nat.ble_eq] at hldef
        rcases hcases with hmem | hrest
        · have hle := (hblk_bnd p3 hmem).2
          have hcontra := def_mono_le hle hD2 hldef
          have : 2 * (m2 * p3) = 2 * m2 * p3 := by ring
          omega
        · exact checkP3Blocks_sound hp23 hD2 hsz hdef hcut hmod hok.2 hrest hchk
      · split at hchk
        · rename_i hbig
          simp only [Nat.ble_eq] at hbig
          have hle : m2 * f * (f + 2) ≤ m2 * p3 * (p3 + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left m2 hf_le) (by omega)
          omega
        · split at hchk
          · rename_i hcutf
            simp only [Bool.and_eq_true, Nat.blt_eq] at hcutf
            have hcontra := delta6_p3_mono hf_le hcutf.1 hcutf.2 hdef
            omega
          · split at hchk
            · rename_i hblk_ok
              rcases hcases with hmem | hrest
              · exact checkP3List_sound hsz hdef hcut hmod hsort hmem hblk_ok
              · exact checkP3Blocks_sound hp23 hD2 hsz hdef hcut hmod hok.2 hrest hchk
            · simp at hchk

private def checkP2List (m1 s1 p1 : ℕ) (B3 : List (ℕ × ℕ × List ℕ)) : List ℕ → Bool
  | [] => true
  | p2 :: rest =>
    if Nat.ble p2 p1 then checkP2List m1 s1 p1 B3 rest
    else
      let m2 := m1 * p2
      if Nat.ble 1000000000000000000000 (m2 * (p2 + 2) * (p2 + 4)) then true
      else if Nat.ble (s1 * (p2 + 1) * (p2 + 3) * (p2 + 5)) (2 * m2 * (p2 + 2) * (p2 + 4)) then true
      else
        let s2 := s1 * (p2 + 1)
        if Nat.ble (2 * m2) s2 then checkP2List m1 s1 p1 B3 rest
        else if checkP3Blocks m2 s2 p2 B3 then checkP2List m1 s1 p1 B3 rest
        else false

private lemma checkP2List_sound {m1 s1 p1 p2 p3 p4 : ℕ} {B3 : List (ℕ × ℕ × List ℕ)}
    (hp12 : p1 < p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hsz2 : m1 * p2 * (p2 + 2) * (p2 + 4) < 1000000000000000000000)
    (hsz3 : m1 * p2 * p3 * (p3 + 2) < 1000000000000000000000)
    (hab : 2 * (m1 * p2 * p3 * p4) < s1 * (p2 + 1) * (p3 + 1) * (p4 + 1))
    (hdef2 : s1 * (p2 + 1) < 2 * (m1 * p2))
    (hdef3 : s1 * (p2 + 1) * (p3 + 1) < 2 * (m1 * p2 * p3))
    (hcut : (2 * (m1 * p2 * p3) - s1 * (p2 + 1) * (p3 + 1)) * (p3 + 2) ≤ s1 * (p2 + 1) * (p3 + 1) - 6)
    (hmod : (s1 * (p2 + 1) * (p3 + 1) - 6) % (2 * (m1 * p2 * p3) - s1 * (p2 + 1) * (p3 + 1)) = 0)
    (hB3ok : blocksOK B3 = true) (hp3B : inBlocks p3 B3) :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) → (∀ x ∈ L, 0 < x) → p2 ∈ L →
      checkP2List m1 s1 p1 B3 L = true → False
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
      · exact checkP2List_sound hp12 hp23 hp34 hsz2 hsz3 hab hdef2 hdef3 hcut hmod hB3ok hp3B hpw.2 hpos_rest hmr hchk
    · split at hchk
      · rename_i hbig
        simp only [Nat.ble_eq] at hbig
        have hle : m1 * q * (q + 2) * (q + 4) ≤ m1 * p2 * (p2 + 2) * (p2 + 4) :=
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
            · exact checkP2List_sound hp12 hp23 hp34 hsz2 hsz3 hab hdef2 hdef3 hcut hmod hB3ok hp3B hpw.2 hpos_rest hmr hchk
          · split at hchk
            · rename_i hblk
              rcases List.mem_cons.mp hmem with rfl | hmr
              · exact checkP3Blocks_sound (by omega) hdef2 hsz3 hdef3 hcut hmod hB3ok hp3B hblk
              · exact checkP2List_sound hp12 hp23 hp34 hsz2 hsz3 hab hdef2 hdef3 hcut hmod hB3ok hp3B hpw.2 hpos_rest hmr hchk
            · simp at hchk

private def checkP2Blocks (m1 s1 p1 : ℕ) (B3 : List (ℕ × ℕ × List ℕ)) : List (ℕ × ℕ × List ℕ) → Bool
  | [] => true
  | (firstP, lastP, blk) :: rest =>
    if Nat.ble lastP p1 then checkP2Blocks m1 s1 p1 B3 rest
    else
      let m2f := m1 * firstP
      if Nat.ble 1000000000000000000000 (m2f * (firstP + 2) * (firstP + 4)) then true
      else if Nat.ble (s1 * (firstP + 1) * (firstP + 3) * (firstP + 5)) (2 * m2f * (firstP + 2) * (firstP + 4)) then true
      else if checkP2List m1 s1 p1 B3 blk then checkP2Blocks m1 s1 p1 B3 rest
      else false

private lemma checkP2Blocks_sound {m1 s1 p1 p2 p3 p4 : ℕ} {B3 : List (ℕ × ℕ × List ℕ)}
    (hp12 : p1 < p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hsz2 : m1 * p2 * (p2 + 2) * (p2 + 4) < 1000000000000000000000)
    (hsz3 : m1 * p2 * p3 * (p3 + 2) < 1000000000000000000000)
    (hab : 2 * (m1 * p2 * p3 * p4) < s1 * (p2 + 1) * (p3 + 1) * (p4 + 1))
    (hdef2 : s1 * (p2 + 1) < 2 * (m1 * p2))
    (hdef3 : s1 * (p2 + 1) * (p3 + 1) < 2 * (m1 * p2 * p3))
    (hcut : (2 * (m1 * p2 * p3) - s1 * (p2 + 1) * (p3 + 1)) * (p3 + 2) ≤ s1 * (p2 + 1) * (p3 + 1) - 6)
    (hmod : (s1 * (p2 + 1) * (p3 + 1) - 6) % (2 * (m1 * p2 * p3) - s1 * (p2 + 1) * (p3 + 1)) = 0)
    (hB3ok : blocksOK B3 = true) (hp3B : inBlocks p3 B3) :
    ∀ {B2 : List (ℕ × ℕ × List ℕ)}, blocksOK B2 = true → (∀ b ∈ B2, 0 < b.1) →
      inBlocks p2 B2 → checkP2Blocks m1 s1 p1 B3 B2 = true → False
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
      · exact checkP2Blocks_sound hp12 hp23 hp34 hsz2 hsz3 hab hdef2 hdef3 hcut hmod hB3ok hp3B hok.2 hpos_rest hrest hchk
    · split at hchk
      · rename_i hbig
        simp only [Nat.ble_eq] at hbig
        have hle : m1 * f * (f + 2) * (f + 4) ≤ m1 * p2 * (p2 + 2) * (p2 + 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m1 hf_le) (by omega)) (by omega)
        omega
      · split at hchk
        · rename_i habcut
          simp only [Nat.ble_eq] at habcut
          exact ab_cut_p2_contra hf_pos hf_le hp23 (by omega) habcut hab
        · split at hchk
          · rename_i hblk_ok
            rcases hcases with hmem | hrest
            · exact checkP2List_sound hp12 hp23 hp34 hsz2 hsz3 hab hdef2 hdef3 hcut hmod hB3ok hp3B hsort hblk_pos hmem hblk_ok
            · exact checkP2Blocks_sound hp12 hp23 hp34 hsz2 hsz3 hab hdef2 hdef3 hcut hmod hB3ok hp3B hok.2 hpos_rest hrest hchk
          · simp at hchk

private def checkP1List (B sB : ℕ) (B2 B3 : List (ℕ × ℕ × List ℕ)) : List ℕ → Bool
  | [] => true
  | p1 :: rest =>
    let m1 := B * p1
    let s1 := sB * (p1 + 1)
    if checkP2Blocks m1 s1 p1 B3 B2 then checkP1List B sB B2 B3 rest else false

private lemma checkP1List_sound {B sB p1 p2 p3 p4 : ℕ}
    {B2 B3 : List (ℕ × ℕ × List ℕ)}
    (hp12 : p1 < p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hsz2 : B * p1 * p2 * (p2 + 2) * (p2 + 4) < 1000000000000000000000)
    (hsz3 : B * p1 * p2 * p3 * (p3 + 2) < 1000000000000000000000)
    (hab : 2 * (B * p1 * p2 * p3 * p4) < sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1))
    (hdef2 : sB * (p1 + 1) * (p2 + 1) < 2 * (B * p1 * p2))
    (hdef3 : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (B * p1 * p2 * p3))
    (hcut : (2 * (B * p1 * p2 * p3) - sB * (p1 + 1) * (p2 + 1) * (p3 + 1)) * (p3 + 2) ≤ sB * (p1 + 1) * (p2 + 1) * (p3 + 1) - 6)
    (hmod : (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) - 6) % (2 * (B * p1 * p2 * p3) - sB * (p1 + 1) * (p2 + 1) * (p3 + 1)) = 0)
    (hB2ok : blocksOK B2 = true) (hB2pos : ∀ b ∈ B2, 0 < b.1) (hp2B : inBlocks p2 B2)
    (hB3ok : blocksOK B3 = true) (hp3B : inBlocks p3 B3) :
    ∀ {L : List ℕ}, p1 ∈ L → checkP1List B sB B2 B3 L = true → False
  | [], hmem, _ => by cases hmem
  | q :: rest, hmem, hchk => by
    simp only [checkP1List] at hchk
    split at hchk
    · rename_i hq
      rcases List.mem_cons.mp hmem with rfl | hmr
      · exact checkP2Blocks_sound hp12 hp23 hp34 hsz2 hsz3 hab hdef2 hdef3 hcut hmod hB3ok hp3B hB2ok hB2pos hp2B hq
      · exact checkP1List_sound hp12 hp23 hp34 hsz2 hsz3 hab hdef2 hdef3 hcut hmod hB2ok hB2pos hp2B hB3ok hp3B hmr hchk
    · simp at hchk

/- ### Part 4: Prime tables, single-square check, and 29 Delta(n) = 6 shard verifications -/

private def sqPrimes271 : List ℕ := [223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271]

private lemma sqPrimes271_mem_check : checkStep 2 223 sqPrimes271 25 = true := by decide

private lemma mem_sqPrimes271_of_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hlo : 223 ≤ p) (hhi : p < 273) : p ∈ sqPrimes271 := by
  have hnsd : noSmallDiv113 p = true := noSmallDiv113_of_prime hp hlo
  have hp2 : p % 2 = 1 := by rcases hodd with ⟨a, rfl⟩; omega
  exact mem_of_checkStep sqPrimes271_mem_check (by decide) hlo (by omega) (by decide) hp2 hnsd

private def checkSqTuple (p1 p2 p3 p4 : ℕ) : Bool :=
  let B := 1419547437
  let sB := 2816442400
  let ok1 :=
    let m := B * (p1 * p1) * p2 * p3 * p4
    let s := sB * (1 + p1 + p1 * p1) * (p2 + 1) * (p3 + 1) * (p4 + 1)
    Nat.ble 1000000000000000000000 m || (!Nat.beq s (2 * m + 2) && !Nat.beq s (2 * m + 6))
  let ok2 :=
    let m := B * p1 * (p2 * p2) * p3 * p4
    let s := sB * (p1 + 1) * (1 + p2 + p2 * p2) * (p3 + 1) * (p4 + 1)
    Nat.ble 1000000000000000000000 m || (!Nat.beq s (2 * m + 2) && !Nat.beq s (2 * m + 6))
  let ok3 :=
    let m := B * p1 * p2 * (p3 * p3) * p4
    let s := sB * (p1 + 1) * (p2 + 1) * (1 + p3 + p3 * p3) * (p4 + 1)
    Nat.ble 1000000000000000000000 m || (!Nat.beq s (2 * m + 2) && !Nat.beq s (2 * m + 6))
  let ok4 :=
    let m := B * p1 * p2 * p3 * (p4 * p4)
    let s := sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (1 + p4 + p4 * p4)
    Nat.ble 1000000000000000000000 m || (!Nat.beq s (2 * m + 2) && !Nat.beq s (2 * m + 6))
  ok1 && ok2 && ok3 && ok4

private def checkSqAll : Bool :=
  allList (fun p1 =>
    allList (fun p2 =>
      if Nat.blt p1 p2 then
        allList (fun p3 =>
          if Nat.blt p2 p3 then
            allList (fun p4 =>
              if Nat.blt p3 p4 then checkSqTuple p1 p2 p3 p4 else true) sqPrimes271
          else true) sqPrimes271
      else true) sqPrimes271) sqPrimes271

private lemma checkSqAll_ok : checkSqAll = true := by decide

private lemma sq641_ok {p1 p2 p3 p4 : ℕ}
    (h1 : p1 ∈ sqPrimes271) (h2 : p2 ∈ sqPrimes271) (h3 : p3 ∈ sqPrimes271) (h4 : p4 ∈ sqPrimes271)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) :
    checkSqTuple p1 p2 p3 p4 = true := by
  have ha1 := allList_sound checkSqAll_ok p1 h1
  have ha2 := allList_sound ha1 p2 h2
  have hb12 : Nat.blt p1 p2 = true := Nat.blt_eq.mpr h12
  rw [hb12, if_pos rfl] at ha2
  have ha3 := allList_sound ha2 p3 h3
  have hb23 : Nat.blt p2 p3 = true := Nat.blt_eq.mpr h23
  rw [hb23, if_pos rfl] at ha3
  have ha4 := allList_sound ha3 p4 h4
  have hb34 : Nat.blt p3 p4 = true := Nat.blt_eq.mpr h34
  rw [hb34, if_pos rfl] at ha4
  exact ha4

private def P1_1_c0 : List ℕ := [223, 229, 241, 271, 277, 283, 307, 313]
private def P1_1_c1 : List ℕ := [331, 337, 349, 367, 373, 379, 397, 409]
private def P1_1_c2 : List ℕ := [421, 433, 439, 457, 463, 487, 499, 523]
private def P1_1_c3 : List ℕ := [541, 547, 571, 577, 601, 607, 613, 619]
private def P1_1_c4 : List ℕ := [631, 643, 661, 673, 691, 709, 727, 733]
private def P1_1_c5 : List ℕ := [739, 751, 757, 769, 787, 811, 823, 829]
private def P1_1_chunks : List (List ℕ) := [P1_1_c0, P1_1_c1, P1_1_c2, P1_1_c3, P1_1_c4, P1_1_c5]
private def P1_1 : List ℕ := P1_1_chunks.flatten

private def P1_2_c0 : List ℕ := [227, 263, 281, 317, 353, 389, 443, 461]
private def P1_2_c1 : List ℕ := [479, 569, 587, 641, 659, 677, 821]
private def P1_2_chunks : List (List ℕ) := [P1_2_c0, P1_2_c1]
private def P1_2 : List ℕ := P1_2_chunks.flatten

private def P2_1_blocks : List (ℕ × ℕ × List ℕ) := [
  (223, 409, [223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409]),
  (421, 619, [421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619]),
  (631, 829, [631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829]),
  (853, 1063, [853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063]),
  (1069, 1297, [1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297]),
  (1303, 1549, [1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549]),
  (1567, 1759, [1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759]),
  (1777, 2017, [1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017]),
  (2029, 2281, [2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281]),
  (2287, 2551, [2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551]),
  (2557, 2791, [2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791]),
  (2797, 3079, [2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079]),
  (3109, 3259, [3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259]),
]

private def P2_2_blocks : List (ℕ × ℕ × List ℕ) := [
  (227, 839, [227, 263, 281, 317, 353, 389, 443, 461, 479, 569, 587, 641, 659, 677, 821, 839]),
  (857, 1451, [857, 911, 929, 947, 983, 1019, 1091, 1109, 1163, 1181, 1217, 1289, 1307, 1361, 1433, 1451]),
  (1487, 2207, [1487, 1523, 1559, 1613, 1667, 1721, 1811, 1847, 1901, 1973, 2027, 2063, 2081, 2099, 2153, 2207]),
  (2243, 2801, [2243, 2297, 2333, 2351, 2423, 2441, 2459, 2477, 2531, 2549, 2621, 2657, 2693, 2711, 2729, 2801]),
  (2819, 3251, [2819, 2837, 2909, 2927, 2963, 2999, 3089, 3251]),
]

private def P3_1_blocks : List (ℕ × ℕ × List ℕ) := [
  (223, 409, [223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409]),
  (421, 619, [421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619]),
  (631, 829, [631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829]),
  (853, 1063, [853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063]),
  (1069, 1297, [1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297]),
  (1303, 1549, [1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549]),
  (1567, 1759, [1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759]),
  (1777, 2017, [1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017]),
  (2029, 2281, [2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281]),
  (2287, 2551, [2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551]),
  (2557, 2791, [2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791]),
  (2797, 3079, [2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079]),
  (3109, 3331, [3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331]),
  (3343, 3571, [3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571]),
  (3583, 3823, [3583, 3607, 3613, 3631, 3637, 3643, 3673, 3691, 3697, 3709, 3727, 3733, 3739, 3769, 3793, 3823]),
  (3847, 4099, [3847, 3853, 3877, 3889, 3907, 3919, 3931, 3943, 3967, 4003, 4021, 4027, 4051, 4057, 4093, 4099]),
  (4111, 4363, [4111, 4129, 4153, 4159, 4177, 4201, 4219, 4231, 4243, 4261, 4273, 4297, 4327, 4339, 4357, 4363]),
  (4423, 4651, [4423, 4441, 4447, 4483, 4507, 4513, 4519, 4549, 4561, 4567, 4591, 4597, 4603, 4621, 4639, 4651]),
  (4657, 4957, [4657, 4663, 4723, 4729, 4759, 4783, 4789, 4801, 4813, 4831, 4861, 4903, 4909, 4933, 4951, 4957]),
  (4969, 5209, [4969, 4987, 4993, 4999, 5011, 5023, 5059, 5077, 5101, 5107, 5113, 5119, 5167, 5179, 5197, 5209]),
  (5227, 5527, [5227, 5233, 5281, 5323, 5347, 5407, 5413, 5419, 5431, 5437, 5443, 5449, 5479, 5503, 5521, 5527]),
  (5557, 5779, [5557, 5563, 5569, 5581, 5623, 5641, 5647, 5653, 5659, 5683, 5689, 5701, 5737, 5743, 5749, 5779]),
  (5791, 6079, [5791, 5821, 5827, 5839, 5851, 5857, 5869, 5881, 5923, 5953, 6007, 6037, 6043, 6067, 6073, 6079]),
  (6091, 6361, [6091, 6121, 6133, 6151, 6163, 6199, 6211, 6217, 6229, 6247, 6271, 6277, 6301, 6337, 6343, 6361]),
  (6367, 6619, [6367, 6373, 6379, 6397, 6421, 6427, 6451, 6469, 6481, 6529, 6547, 6553, 6571, 6577, 6607, 6619]),
  (6637, 6883, [6637, 6661, 6673, 6679, 6691, 6703, 6709, 6733, 6763, 6781, 6793, 6823, 6829, 6841, 6871, 6883]),
  (6907, 7219, [6907, 6949, 6961, 6967, 6991, 6997, 7027, 7039, 7057, 7069, 7129, 7159, 7177, 7207, 7213, 7219]),
  (7237, 7537, [7237, 7243, 7297, 7309, 7321, 7333, 7351, 7369, 7393, 7411, 7417, 7459, 7477, 7489, 7507, 7537]),
  (7549, 7759, [7549, 7561, 7573, 7591, 7603, 7621, 7639, 7669, 7681, 7687, 7699, 7717, 7723, 7741, 7753, 7759]),
  (7789, 8161, [7789, 7867, 7873, 7879, 7927, 7933, 7951, 7963, 7993, 8011, 8017, 8053, 8059, 8089, 8101, 8161]),
  (8167, 8389, [8167, 8179, 8191, 8209, 8221, 8233, 8263, 8269, 8287, 8293, 8311, 8317, 8329, 8353, 8377, 8389]),
  (8419, 8677, [8419, 8431, 8443, 8461, 8467, 8521, 8527, 8539, 8563, 8581, 8599, 8623, 8629, 8641, 8647, 8677]),
  (8689, 8929, [8689, 8707, 8713, 8719, 8731, 8737, 8761, 8779, 8803, 8821, 8839, 8863, 8887, 8893, 8923, 8929]),
  (8941, 9181, [8941, 8971, 9001, 9007, 9013, 9043, 9049, 9067, 9091, 9103, 9109, 9127, 9133, 9151, 9157, 9181]),
  (9187, 9463, [9187, 9199, 9241, 9277, 9283, 9319, 9337, 9343, 9349, 9391, 9397, 9403, 9421, 9433, 9439, 9463]),
  (9511, 9781, [9511, 9547, 9601, 9613, 9619, 9631, 9643, 9649, 9661, 9679, 9697, 9721, 9733, 9739, 9769, 9781]),
  (9787, 10069, [9787, 9811, 9817, 9829, 9859, 9871, 9883, 9901, 9907, 9931, 9949, 9967, 9973, 10009, 10039, 10069]),
  (10093, 10429, [10093, 10099, 10111, 10141, 10159, 10177, 10243, 10267, 10273, 10303, 10321, 10333, 10357, 10369, 10399, 10429]),
  (10453, 10723, [10453, 10459, 10477, 10501, 10513, 10531, 10567, 10597, 10627, 10639, 10651, 10657, 10663, 10687, 10711, 10723]),
  (10729, 11047, [10729, 10753, 10771, 10789, 10831, 10837, 10861, 10867, 10891, 10903, 10909, 10939, 10957, 10987, 10993, 11047]),
  (11059, 11311, [11059, 11071, 11083, 11113, 11119, 11131, 11149, 11161, 11173, 11197, 11239, 11251, 11257, 11287, 11299, 11311]),
  (11317, 11677, [11317, 11329, 11353, 11383, 11437, 11443, 11467, 11491, 11497, 11503, 11527, 11551, 11587, 11593, 11617, 11677]),
  (11689, 11959, [11689, 11701, 11719, 11731, 11743, 11779, 11821, 11827, 11833, 11839, 11863, 11887, 11923, 11941, 11953, 11959]),
  (11971, 12301, [11971, 12007, 12037, 12043, 12049, 12073, 12097, 12109, 12157, 12163, 12211, 12241, 12253, 12277, 12289, 12301]),
  (12343, 12343, [12343]),
]

private def P3_2_blocks : List (ℕ × ℕ × List ℕ) := [
  (227, 839, [227, 263, 281, 317, 353, 389, 443, 461, 479, 569, 587, 641, 659, 677, 821, 839]),
  (857, 1451, [857, 911, 929, 947, 983, 1019, 1091, 1109, 1163, 1181, 1217, 1289, 1307, 1361, 1433, 1451]),
  (1487, 2207, [1487, 1523, 1559, 1613, 1667, 1721, 1811, 1847, 1901, 1973, 2027, 2063, 2081, 2099, 2153, 2207]),
  (2243, 2801, [2243, 2297, 2333, 2351, 2423, 2441, 2459, 2477, 2531, 2549, 2621, 2657, 2693, 2711, 2729, 2801]),
  (2819, 3593, [2819, 2837, 2909, 2927, 2963, 2999, 3089, 3251, 3323, 3359, 3413, 3449, 3467, 3539, 3557, 3593]),
  (3701, 4547, [3701, 3719, 3863, 3881, 3917, 3989, 4007, 4079, 4133, 4241, 4259, 4349, 4421, 4457, 4493, 4547]),
  (4583, 5501, [4583, 4637, 4673, 4691, 4799, 4817, 4871, 4889, 4943, 5051, 5087, 5231, 5303, 5393, 5483, 5501]),
  (5519, 6311, [5519, 5573, 5591, 5717, 5807, 5843, 5861, 5879, 5897, 5987, 6113, 6131, 6203, 6221, 6257, 6311]),
  (6329, 7103, [6329, 6473, 6491, 6563, 6581, 6599, 6653, 6689, 6761, 6779, 6833, 6869, 6959, 6977, 7013, 7103]),
  (7121, 7949, [7121, 7193, 7211, 7229, 7247, 7283, 7481, 7499, 7517, 7589, 7607, 7643, 7823, 7841, 7877, 7949]),
  (8039, 8867, [8039, 8093, 8111, 8147, 8219, 8237, 8273, 8291, 8363, 8543, 8597, 8669, 8741, 8831, 8849, 8867]),
  (9011, 9677, [9011, 9029, 9137, 9173, 9209, 9227, 9281, 9371, 9461, 9479, 9497, 9533, 9551, 9587, 9623, 9677]),
  (9749, 10487, [9749, 9767, 9803, 9839, 9857, 9929, 10037, 10091, 10163, 10181, 10253, 10271, 10289, 10343, 10433, 10487]),
  (10559, 11351, [10559, 10613, 10631, 10667, 10739, 10847, 10883, 10937, 10973, 11027, 11117, 11171, 11243, 11261, 11279, 11351]),
  (11369, 12251, [11369, 11423, 11549, 11621, 11657, 11783, 11801, 11909, 11927, 11981, 12071, 12107, 12143, 12161, 12197, 12251]),
  (12269, 12323, [12269, 12323]),
]

private lemma P2_1_blocks_ok : blocksOK P2_1_blocks = true := by decide
private lemma P2_2_blocks_ok : blocksOK P2_2_blocks = true := by decide
private lemma P3_1_blocks_ok : blocksOK P3_1_blocks = true := by decide
private lemma P3_2_blocks_ok : blocksOK P3_2_blocks = true := by decide

private lemma P2_1_blocks_pos : ∀ b ∈ P2_1_blocks, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_1_blocks = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma P2_2_blocks_pos : ∀ b ∈ P2_2_blocks, 0 < b.1 := by
  have h : allList (fun b => Nat.blt 0 b.1) P2_2_blocks = true := by decide
  intro b hb; exact Nat.blt_eq.mp (allList_sound h b hb)

private lemma P1_1_mem_check : checkStep 6 223 P1_1 102 = true := by decide
private lemma P1_2_mem_check : checkStep 18 227 P1_2 34 = true := by decide

private lemma P2_1_mem_check_0 : checkStepB 6 223 P2_1_blocks 169 = true := by decide
private lemma P2_1_mem_check_1 : checkStepB 6 1237 P2_1_blocks 169 = true := by decide
private lemma P2_1_mem_check_2 : checkStepB 6 2251 P2_1_blocks 169 = true := by decide
private lemma P2_2_mem_check_0 : checkStepB 18 227 P2_2_blocks 169 = true := by decide
private lemma P3_1_mem_check_0 : checkStepB 6 223 P3_1_blocks 160 = true := by decide
private lemma P3_1_mem_check_1 : checkStepB 6 1183 P3_1_blocks 160 = true := by decide
private lemma P3_1_mem_check_2 : checkStepB 6 2143 P3_1_blocks 160 = true := by decide
private lemma P3_1_mem_check_3 : checkStepB 6 3103 P3_1_blocks 160 = true := by decide
private lemma P3_1_mem_check_4 : checkStepB 6 4063 P3_1_blocks 160 = true := by decide
private lemma P3_1_mem_check_5 : checkStepB 6 5023 P3_1_blocks 160 = true := by decide
private lemma P3_1_mem_check_6 : checkStepB 6 5983 P3_1_blocks 160 = true := by decide
private lemma P3_1_mem_check_7 : checkStepB 6 6943 P3_1_blocks 160 = true := by decide
private lemma P3_1_mem_check_8 : checkStepB 6 7903 P3_1_blocks 160 = true := by decide
private lemma P3_1_mem_check_9 : checkStepB 6 8863 P3_1_blocks 160 = true := by decide
private lemma P3_1_mem_check_10 : checkStepB 6 9823 P3_1_blocks 160 = true := by decide
private lemma P3_1_mem_check_11 : checkStepB 6 10783 P3_1_blocks 160 = true := by decide
private lemma P3_1_mem_check_12 : checkStepB 6 11743 P3_1_blocks 105 = true := by decide
private lemma P3_2_mem_check_0 : checkStepB 18 227 P3_2_blocks 135 = true := by decide
private lemma P3_2_mem_check_1 : checkStepB 18 2657 P3_2_blocks 135 = true := by decide
private lemma P3_2_mem_check_2 : checkStepB 18 5087 P3_2_blocks 135 = true := by decide
private lemma P3_2_mem_check_3 : checkStepB 18 7517 P3_2_blocks 135 = true := by decide
private lemma P3_2_mem_check_4 : checkStepB 18 9947 P3_2_blocks 135 = true := by decide

private lemma mem_P1_1_of_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hm : p % 3 = 1) (hlo : 223 ≤ p) (hhi : p < 835) : p ∈ P1_1 := by
  have hnsd : noSmallDiv113 p = true := noSmallDiv113_of_prime hp hlo
  have hp6 : p % 6 = 1 := by rcases hodd with ⟨a, rfl⟩; omega
  exact mem_of_checkStep P1_1_mem_check (by decide) hlo (by omega) (by decide) hp6 hnsd

private lemma mem_P1_2_of_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hm : p % 9 = 2) (hlo : 223 ≤ p) (hhi : p < 835) : p ∈ P1_2 := by
  have hnsd : noSmallDiv113 p = true := noSmallDiv113_of_prime hp hlo
  have hp18 : p % 18 = 11 := by rcases hodd with ⟨a, rfl⟩; omega
  have hlo2 : 227 ≤ p := by omega
  exact mem_of_checkStep P1_2_mem_check (by decide) hlo2 (by omega) (by decide) hp18 hnsd

private lemma mem_P2_1_of_prime {p : ℕ} (hp : p.Prime) (_hodd : Odd p)
    (hm : p % 6 = 1) (hlo : 223 ≤ p) (hhi : p < 3264) : inBlocks p P2_1_blocks := by
  have hnsd : noSmallDiv113 p = true := noSmallDiv113_of_prime hp (by omega)
  if h0 : p < 1237 then
    exact mem_blocks_of_checkStepB P2_1_mem_check_0 (by decide) hlo (by omega) (by decide) hm hnsd
  else if h1 : p < 2251 then
    exact mem_blocks_of_checkStepB P2_1_mem_check_1 (by decide) (by omega) (by omega) (by decide) hm hnsd
  else
    exact mem_blocks_of_checkStepB P2_1_mem_check_2 (by decide) (by omega) (by omega) (by decide) hm hnsd

private lemma mem_P2_2_of_prime {p : ℕ} (hp : p.Prime) (_hodd : Odd p)
    (hm : p % 18 = 11) (hlo : 227 ≤ p) (hhi : p < 3264) : inBlocks p P2_2_blocks := by
  have hnsd : noSmallDiv113 p = true := noSmallDiv113_of_prime hp (by omega)
  exact mem_blocks_of_checkStepB P2_2_mem_check_0 (by decide) hlo (by omega) (by decide) hm hnsd

private lemma mem_P3_1_of_prime {p : ℕ} (hp : p.Prime) (_hodd : Odd p)
    (hm : p % 6 = 1) (hlo : 223 ≤ p) (hhi : p < 12373) : inBlocks p P3_1_blocks := by
  have hnsd : noSmallDiv113 p = true := noSmallDiv113_of_prime hp (by omega)
  if h0 : p < 1183 then
    exact mem_blocks_of_checkStepB P3_1_mem_check_0 (by decide) hlo (by omega) (by decide) hm hnsd
  else if h1 : p < 2143 then
    exact mem_blocks_of_checkStepB P3_1_mem_check_1 (by decide) (by omega) (by omega) (by decide) hm hnsd
  else if h2 : p < 3103 then
    exact mem_blocks_of_checkStepB P3_1_mem_check_2 (by decide) (by omega) (by omega) (by decide) hm hnsd
  else if h3 : p < 4063 then
    exact mem_blocks_of_checkStepB P3_1_mem_check_3 (by decide) (by omega) (by omega) (by decide) hm hnsd
  else if h4 : p < 5023 then
    exact mem_blocks_of_checkStepB P3_1_mem_check_4 (by decide) (by omega) (by omega) (by decide) hm hnsd
  else if h5 : p < 5983 then
    exact mem_blocks_of_checkStepB P3_1_mem_check_5 (by decide) (by omega) (by omega) (by decide) hm hnsd
  else if h6 : p < 6943 then
    exact mem_blocks_of_checkStepB P3_1_mem_check_6 (by decide) (by omega) (by omega) (by decide) hm hnsd
  else if h7 : p < 7903 then
    exact mem_blocks_of_checkStepB P3_1_mem_check_7 (by decide) (by omega) (by omega) (by decide) hm hnsd
  else if h8 : p < 8863 then
    exact mem_blocks_of_checkStepB P3_1_mem_check_8 (by decide) (by omega) (by omega) (by decide) hm hnsd
  else if h9 : p < 9823 then
    exact mem_blocks_of_checkStepB P3_1_mem_check_9 (by decide) (by omega) (by omega) (by decide) hm hnsd
  else if h10 : p < 10783 then
    exact mem_blocks_of_checkStepB P3_1_mem_check_10 (by decide) (by omega) (by omega) (by decide) hm hnsd
  else if h11 : p < 11743 then
    exact mem_blocks_of_checkStepB P3_1_mem_check_11 (by decide) (by omega) (by omega) (by decide) hm hnsd
  else
    exact mem_blocks_of_checkStepB P3_1_mem_check_12 (by decide) (by omega) (by omega) (by decide) hm hnsd

private lemma mem_P3_2_of_prime {p : ℕ} (hp : p.Prime) (_hodd : Odd p)
    (hm : p % 18 = 11) (hlo : 227 ≤ p) (hhi : p < 12373) : inBlocks p P3_2_blocks := by
  have hnsd : noSmallDiv113 p = true := noSmallDiv113_of_prime hp (by omega)
  if h0 : p < 2657 then
    exact mem_blocks_of_checkStepB P3_2_mem_check_0 (by decide) hlo (by omega) (by decide) hm hnsd
  else if h1 : p < 5087 then
    exact mem_blocks_of_checkStepB P3_2_mem_check_1 (by decide) (by omega) (by omega) (by decide) hm hnsd
  else if h2 : p < 7517 then
    exact mem_blocks_of_checkStepB P3_2_mem_check_2 (by decide) (by omega) (by omega) (by decide) hm hnsd
  else if h3 : p < 9947 then
    exact mem_blocks_of_checkStepB P3_2_mem_check_3 (by decide) (by omega) (by omega) (by decide) hm hnsd
  else
    exact mem_blocks_of_checkStepB P3_2_mem_check_4 (by decide) (by omega) (by omega) (by decide) hm hnsd

private lemma checkP1_1_of_chunks {B sB : ℕ} {B2 B3 : List (ℕ × ℕ × List ℕ)}
    (h0 : checkP1List B sB B2 B3 P1_1_c0 = true)
    (h1 : checkP1List B sB B2 B3 P1_1_c1 = true)
    (h2 : checkP1List B sB B2 B3 P1_1_c2 = true)
    (h3 : checkP1List B sB B2 B3 P1_1_c3 = true)
    (h4 : checkP1List B sB B2 B3 P1_1_c4 = true)
    (h5 : checkP1List B sB B2 B3 P1_1_c5 = true) :
    ∀ c ∈ P1_1_chunks, checkP1List B sB B2 B3 c = true := by
  intro c hc
  simp only [P1_1_chunks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

private lemma checkP1_2_of_chunks {B sB : ℕ} {B2 B3 : List (ℕ × ℕ × List ℕ)}
    (h0 : checkP1List B sB B2 B3 P1_2_c0 = true)
    (h1 : checkP1List B sB B2 B3 P1_2_c1 = true) :
    ∀ c ∈ P1_2_chunks, checkP1List B sB B2 B3 c = true := by
  intro c hc
  simp only [P1_2_chunks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact h0
  · exact h1

private lemma shard_6_3_1_c0 : checkP1List 129049767 256024320 P2_1_blocks P3_1_blocks P1_1_c0 = true := by decide
private lemma shard_6_3_1_c1 : checkP1List 129049767 256024320 P2_1_blocks P3_1_blocks P1_1_c1 = true := by decide
private lemma shard_6_3_1_c2 : checkP1List 129049767 256024320 P2_1_blocks P3_1_blocks P1_1_c2 = true := by decide
private lemma shard_6_3_1_c3 : checkP1List 129049767 256024320 P2_1_blocks P3_1_blocks P1_1_c3 = true := by decide
private lemma shard_6_3_1_c4 : checkP1List 129049767 256024320 P2_1_blocks P3_1_blocks P1_1_c4 = true := by decide
private lemma shard_6_3_1_c5 : checkP1List 129049767 256024320 P2_1_blocks P3_1_blocks P1_1_c5 = true := by decide
private lemma shard_6_3_1 : ∀ c ∈ P1_1_chunks, checkP1List 129049767 256024320 P2_1_blocks P3_1_blocks c = true :=
  checkP1_1_of_chunks shard_6_3_1_c0 shard_6_3_1_c1 shard_6_3_1_c2 shard_6_3_1_c3 shard_6_3_1_c4 shard_6_3_1_c5
private lemma shard_7_3_1_c0 : checkP1List 387149301 768307200 P2_1_blocks P3_1_blocks P1_1_c0 = true := by decide
private lemma shard_7_3_1_c1 : checkP1List 387149301 768307200 P2_1_blocks P3_1_blocks P1_1_c1 = true := by decide
private lemma shard_7_3_1_c2 : checkP1List 387149301 768307200 P2_1_blocks P3_1_blocks P1_1_c2 = true := by decide
private lemma shard_7_3_1_c3 : checkP1List 387149301 768307200 P2_1_blocks P3_1_blocks P1_1_c3 = true := by decide
private lemma shard_7_3_1_c4 : checkP1List 387149301 768307200 P2_1_blocks P3_1_blocks P1_1_c4 = true := by decide
private lemma shard_7_3_1_c5 : checkP1List 387149301 768307200 P2_1_blocks P3_1_blocks P1_1_c5 = true := by decide
private lemma shard_7_3_1 : ∀ c ∈ P1_1_chunks, checkP1List 387149301 768307200 P2_1_blocks P3_1_blocks c = true :=
  checkP1_1_of_chunks shard_7_3_1_c0 shard_7_3_1_c1 shard_7_3_1_c2 shard_7_3_1_c3 shard_7_3_1_c4 shard_7_3_1_c5
private lemma shard_8_3_1_c0 : checkP1List 1161447903 2305155840 P2_1_blocks P3_1_blocks P1_1_c0 = true := by decide
private lemma shard_8_3_1_c1 : checkP1List 1161447903 2305155840 P2_1_blocks P3_1_blocks P1_1_c1 = true := by decide
private lemma shard_8_3_1_c2 : checkP1List 1161447903 2305155840 P2_1_blocks P3_1_blocks P1_1_c2 = true := by decide
private lemma shard_8_3_1_c3 : checkP1List 1161447903 2305155840 P2_1_blocks P3_1_blocks P1_1_c3 = true := by decide
private lemma shard_8_3_1_c4 : checkP1List 1161447903 2305155840 P2_1_blocks P3_1_blocks P1_1_c4 = true := by decide
private lemma shard_8_3_1_c5 : checkP1List 1161447903 2305155840 P2_1_blocks P3_1_blocks P1_1_c5 = true := by decide
private lemma shard_8_3_1 : ∀ c ∈ P1_1_chunks, checkP1List 1161447903 2305155840 P2_1_blocks P3_1_blocks c = true :=
  checkP1_1_of_chunks shard_8_3_1_c0 shard_8_3_1_c1 shard_8_3_1_c2 shard_8_3_1_c3 shard_8_3_1_c4 shard_8_3_1_c5
private lemma shard_10_3_1_c0 : checkP1List 10453031127 20747339520 P2_1_blocks P3_1_blocks P1_1_c0 = true := by decide
private lemma shard_10_3_1_c1 : checkP1List 10453031127 20747339520 P2_1_blocks P3_1_blocks P1_1_c1 = true := by decide
private lemma shard_10_3_1_c2 : checkP1List 10453031127 20747339520 P2_1_blocks P3_1_blocks P1_1_c2 = true := by decide
private lemma shard_10_3_1_c3 : checkP1List 10453031127 20747339520 P2_1_blocks P3_1_blocks P1_1_c3 = true := by decide
private lemma shard_10_3_1_c4 : checkP1List 10453031127 20747339520 P2_1_blocks P3_1_blocks P1_1_c4 = true := by decide
private lemma shard_10_3_1_c5 : checkP1List 10453031127 20747339520 P2_1_blocks P3_1_blocks P1_1_c5 = true := by decide
private lemma shard_10_3_1 : ∀ c ∈ P1_1_chunks, checkP1List 10453031127 20747339520 P2_1_blocks P3_1_blocks c = true :=
  checkP1_1_of_chunks shard_10_3_1_c0 shard_10_3_1_c1 shard_10_3_1_c2 shard_10_3_1_c3 shard_10_3_1_c4 shard_10_3_1_c5
private lemma shard_12_3_1 : checkP1List 94077280143 186726992640 P2_1_blocks P3_1_blocks P1_1 = true := by decide
private lemma shard_13_3_1 : checkP1List 282231840429 560181212160 P2_1_blocks P3_1_blocks P1_1 = true := by decide
private lemma shard_6_4_2 : checkP1List 26971401303 53653227720 P2_1_blocks P3_1_blocks P1_1 = true := by decide
private lemma shard_7_4_2 : checkP1List 80914203909 161008771200 P2_1_blocks P3_1_blocks P1_1 = true := by decide
private lemma shard_8_4_2 : checkP1List 242742611727 483075401640 P2_1_blocks P3_1_blocks P1_1 = true := by decide
private lemma shard_6_4_1_p1_c0 : checkP1List 1419547437 2816442400 P2_1_blocks P3_1_blocks P1_2_c0 = true := by decide
private lemma shard_6_4_1_p1_c1 : checkP1List 1419547437 2816442400 P2_1_blocks P3_1_blocks P1_2_c1 = true := by decide
private lemma shard_6_4_1_p1 : ∀ c ∈ P1_2_chunks, checkP1List 1419547437 2816442400 P2_1_blocks P3_1_blocks c = true :=
  checkP1_2_of_chunks shard_6_4_1_p1_c0 shard_6_4_1_p1_c1
private lemma shard_6_4_1_p2_c0 : checkP1List 1419547437 2816442400 P2_2_blocks P3_1_blocks P1_1_c0 = true := by decide
private lemma shard_6_4_1_p2_c1 : checkP1List 1419547437 2816442400 P2_2_blocks P3_1_blocks P1_1_c1 = true := by decide
private lemma shard_6_4_1_p2_c2 : checkP1List 1419547437 2816442400 P2_2_blocks P3_1_blocks P1_1_c2 = true := by decide
private lemma shard_6_4_1_p2_c3 : checkP1List 1419547437 2816442400 P2_2_blocks P3_1_blocks P1_1_c3 = true := by decide
private lemma shard_6_4_1_p2_c4 : checkP1List 1419547437 2816442400 P2_2_blocks P3_1_blocks P1_1_c4 = true := by decide
private lemma shard_6_4_1_p2_c5 : checkP1List 1419547437 2816442400 P2_2_blocks P3_1_blocks P1_1_c5 = true := by decide
private lemma shard_6_4_1_p2 : ∀ c ∈ P1_1_chunks, checkP1List 1419547437 2816442400 P2_2_blocks P3_1_blocks c = true :=
  checkP1_1_of_chunks shard_6_4_1_p2_c0 shard_6_4_1_p2_c1 shard_6_4_1_p2_c2 shard_6_4_1_p2_c3 shard_6_4_1_p2_c4 shard_6_4_1_p2_c5
private lemma shard_6_4_1_p3_c0 : checkP1List 1419547437 2816442400 P2_1_blocks P3_2_blocks P1_1_c0 = true := by decide
private lemma shard_6_4_1_p3_c1 : checkP1List 1419547437 2816442400 P2_1_blocks P3_2_blocks P1_1_c1 = true := by decide
private lemma shard_6_4_1_p3_c2 : checkP1List 1419547437 2816442400 P2_1_blocks P3_2_blocks P1_1_c2 = true := by decide
private lemma shard_6_4_1_p3_c3 : checkP1List 1419547437 2816442400 P2_1_blocks P3_2_blocks P1_1_c3 = true := by decide
private lemma shard_6_4_1_p3_c4 : checkP1List 1419547437 2816442400 P2_1_blocks P3_2_blocks P1_1_c4 = true := by decide
private lemma shard_6_4_1_p3_c5 : checkP1List 1419547437 2816442400 P2_1_blocks P3_2_blocks P1_1_c5 = true := by decide
private lemma shard_6_4_1_p3 : ∀ c ∈ P1_1_chunks, checkP1List 1419547437 2816442400 P2_1_blocks P3_2_blocks c = true :=
  checkP1_1_of_chunks shard_6_4_1_p3_c0 shard_6_4_1_p3_c1 shard_6_4_1_p3_c2 shard_6_4_1_p3_c3 shard_6_4_1_p3_c4 shard_6_4_1_p3_c5
private lemma shard_6_4_1_p4_c0 : checkP1List 1419547437 2816442400 P2_1_blocks P3_1_blocks P1_1_c0 = true := by decide
private lemma shard_6_4_1_p4_c1 : checkP1List 1419547437 2816442400 P2_1_blocks P3_1_blocks P1_1_c1 = true := by decide
private lemma shard_6_4_1_p4_c2 : checkP1List 1419547437 2816442400 P2_1_blocks P3_1_blocks P1_1_c2 = true := by decide
private lemma shard_6_4_1_p4_c3 : checkP1List 1419547437 2816442400 P2_1_blocks P3_1_blocks P1_1_c3 = true := by decide
private lemma shard_6_4_1_p4_c4 : checkP1List 1419547437 2816442400 P2_1_blocks P3_1_blocks P1_1_c4 = true := by decide
private lemma shard_6_4_1_p4_c5 : checkP1List 1419547437 2816442400 P2_1_blocks P3_1_blocks P1_1_c5 = true := by decide
private lemma shard_6_4_1_p4 : ∀ c ∈ P1_1_chunks, checkP1List 1419547437 2816442400 P2_1_blocks P3_1_blocks c = true :=
  checkP1_1_of_chunks shard_6_4_1_p4_c0 shard_6_4_1_p4_c1 shard_6_4_1_p4_c2 shard_6_4_1_p4_c3 shard_6_4_1_p4_c4 shard_6_4_1_p4_c5
private lemma shard_7_4_1_p1_c0 : checkP1List 4258642311 8451904000 P2_1_blocks P3_1_blocks P1_2_c0 = true := by decide
private lemma shard_7_4_1_p1_c1 : checkP1List 4258642311 8451904000 P2_1_blocks P3_1_blocks P1_2_c1 = true := by decide
private lemma shard_7_4_1_p1 : ∀ c ∈ P1_2_chunks, checkP1List 4258642311 8451904000 P2_1_blocks P3_1_blocks c = true :=
  checkP1_2_of_chunks shard_7_4_1_p1_c0 shard_7_4_1_p1_c1
private lemma shard_7_4_1_p2_c0 : checkP1List 4258642311 8451904000 P2_2_blocks P3_1_blocks P1_1_c0 = true := by decide
private lemma shard_7_4_1_p2_c1 : checkP1List 4258642311 8451904000 P2_2_blocks P3_1_blocks P1_1_c1 = true := by decide
private lemma shard_7_4_1_p2_c2 : checkP1List 4258642311 8451904000 P2_2_blocks P3_1_blocks P1_1_c2 = true := by decide
private lemma shard_7_4_1_p2_c3 : checkP1List 4258642311 8451904000 P2_2_blocks P3_1_blocks P1_1_c3 = true := by decide
private lemma shard_7_4_1_p2_c4 : checkP1List 4258642311 8451904000 P2_2_blocks P3_1_blocks P1_1_c4 = true := by decide
private lemma shard_7_4_1_p2_c5 : checkP1List 4258642311 8451904000 P2_2_blocks P3_1_blocks P1_1_c5 = true := by decide
private lemma shard_7_4_1_p2 : ∀ c ∈ P1_1_chunks, checkP1List 4258642311 8451904000 P2_2_blocks P3_1_blocks c = true :=
  checkP1_1_of_chunks shard_7_4_1_p2_c0 shard_7_4_1_p2_c1 shard_7_4_1_p2_c2 shard_7_4_1_p2_c3 shard_7_4_1_p2_c4 shard_7_4_1_p2_c5
private lemma shard_7_4_1_p3_c0 : checkP1List 4258642311 8451904000 P2_1_blocks P3_2_blocks P1_1_c0 = true := by decide
private lemma shard_7_4_1_p3_c1 : checkP1List 4258642311 8451904000 P2_1_blocks P3_2_blocks P1_1_c1 = true := by decide
private lemma shard_7_4_1_p3_c2 : checkP1List 4258642311 8451904000 P2_1_blocks P3_2_blocks P1_1_c2 = true := by decide
private lemma shard_7_4_1_p3_c3 : checkP1List 4258642311 8451904000 P2_1_blocks P3_2_blocks P1_1_c3 = true := by decide
private lemma shard_7_4_1_p3_c4 : checkP1List 4258642311 8451904000 P2_1_blocks P3_2_blocks P1_1_c4 = true := by decide
private lemma shard_7_4_1_p3_c5 : checkP1List 4258642311 8451904000 P2_1_blocks P3_2_blocks P1_1_c5 = true := by decide
private lemma shard_7_4_1_p3 : ∀ c ∈ P1_1_chunks, checkP1List 4258642311 8451904000 P2_1_blocks P3_2_blocks c = true :=
  checkP1_1_of_chunks shard_7_4_1_p3_c0 shard_7_4_1_p3_c1 shard_7_4_1_p3_c2 shard_7_4_1_p3_c3 shard_7_4_1_p3_c4 shard_7_4_1_p3_c5
private lemma shard_7_4_1_p4_c0 : checkP1List 4258642311 8451904000 P2_1_blocks P3_1_blocks P1_1_c0 = true := by decide
private lemma shard_7_4_1_p4_c1 : checkP1List 4258642311 8451904000 P2_1_blocks P3_1_blocks P1_1_c1 = true := by decide
private lemma shard_7_4_1_p4_c2 : checkP1List 4258642311 8451904000 P2_1_blocks P3_1_blocks P1_1_c2 = true := by decide
private lemma shard_7_4_1_p4_c3 : checkP1List 4258642311 8451904000 P2_1_blocks P3_1_blocks P1_1_c3 = true := by decide
private lemma shard_7_4_1_p4_c4 : checkP1List 4258642311 8451904000 P2_1_blocks P3_1_blocks P1_1_c4 = true := by decide
private lemma shard_7_4_1_p4_c5 : checkP1List 4258642311 8451904000 P2_1_blocks P3_1_blocks P1_1_c5 = true := by decide
private lemma shard_7_4_1_p4 : ∀ c ∈ P1_1_chunks, checkP1List 4258642311 8451904000 P2_1_blocks P3_1_blocks c = true :=
  checkP1_1_of_chunks shard_7_4_1_p4_c0 shard_7_4_1_p4_c1 shard_7_4_1_p4_c2 shard_7_4_1_p4_c3 shard_7_4_1_p4_c4 shard_7_4_1_p4_c5
private lemma shard_8_4_1_p1 : checkP1List 12775926933 25358288800 P2_1_blocks P3_1_blocks P1_2 = true := by decide
private lemma shard_8_4_1_p2 : checkP1List 12775926933 25358288800 P2_2_blocks P3_1_blocks P1_1 = true := by decide
private lemma shard_8_4_1_p3 : checkP1List 12775926933 25358288800 P2_1_blocks P3_2_blocks P1_1 = true := by decide
private lemma shard_8_4_1_p4_c0 : checkP1List 12775926933 25358288800 P2_1_blocks P3_1_blocks P1_1_c0 = true := by decide
private lemma shard_8_4_1_p4_c1 : checkP1List 12775926933 25358288800 P2_1_blocks P3_1_blocks P1_1_c1 = true := by decide
private lemma shard_8_4_1_p4_c2 : checkP1List 12775926933 25358288800 P2_1_blocks P3_1_blocks P1_1_c2 = true := by decide
private lemma shard_8_4_1_p4_c3 : checkP1List 12775926933 25358288800 P2_1_blocks P3_1_blocks P1_1_c3 = true := by decide
private lemma shard_8_4_1_p4_c4 : checkP1List 12775926933 25358288800 P2_1_blocks P3_1_blocks P1_1_c4 = true := by decide
private lemma shard_8_4_1_p4_c5 : checkP1List 12775926933 25358288800 P2_1_blocks P3_1_blocks P1_1_c5 = true := by decide
private lemma shard_8_4_1_p4 : ∀ c ∈ P1_1_chunks, checkP1List 12775926933 25358288800 P2_1_blocks P3_1_blocks c = true :=
  checkP1_1_of_chunks shard_8_4_1_p4_c0 shard_8_4_1_p4_c1 shard_8_4_1_p4_c2 shard_8_4_1_p4_c3 shard_8_4_1_p4_c4 shard_8_4_1_p4_c5
private lemma shard_10_4_1_p1 : checkP1List 114983342397 228234906400 P2_1_blocks P3_1_blocks P1_2 = true := by decide
private lemma shard_10_4_1_p2 : checkP1List 114983342397 228234906400 P2_2_blocks P3_1_blocks P1_1 = true := by decide
private lemma shard_10_4_1_p3 : checkP1List 114983342397 228234906400 P2_1_blocks P3_2_blocks P1_1 = true := by decide
private lemma shard_10_4_1_p4 : checkP1List 114983342397 228234906400 P2_1_blocks P3_1_blocks P1_1 = true := by decide
private lemma shard_6_6_1_p1 : checkP1List 171765239877 340791628960 P2_1_blocks P3_1_blocks P1_2 = true := by decide
private lemma shard_6_6_1_p2 : checkP1List 171765239877 340791628960 P2_2_blocks P3_1_blocks P1_1 = true := by decide
private lemma shard_6_6_1_p3 : checkP1List 171765239877 340791628960 P2_1_blocks P3_2_blocks P1_1 = true := by decide
private lemma shard_6_6_1_p4 : checkP1List 171765239877 340791628960 P2_1_blocks P3_1_blocks P1_1 = true := by decide

/- ### Part 5: Modular helpers and primitive-abundance small-excess elimination -/

private lemma mod9_of_v3_1_all1 {sB p1 p2 p3 p4 : ℕ}
    (hsB3 : 3 ∣ sB) (hsB9 : ¬ 9 ∣ sB)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h1 : 223 ≤ p1) (h2 : 227 ≤ p2) (h3 : 229 ≤ p3) (h4 : 233 ≤ p4)
    (hmod9 : (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 9 = 6) :
    (sB / 3) % 3 = 2 ∧ p1 % 3 = 1 ∧ p2 % 3 = 1 ∧ p3 % 3 = 1 ∧ p4 % 3 = 1 := by
  have hnot9 : ¬ 9 ∣ sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by omega
  rcases hsB3 with ⟨t, rfl⟩
  have ht_ne : t % 3 ≠ 0 := by intro h0; apply hsB9; exact ⟨t / 3, by omega⟩
  have hprime_ne0 : ∀ q : ℕ, q.Prime → 5 ≤ q → q % 3 ≠ 0 := by
    intro q hq hq5 h0
    have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hq).mp hd with h31 | h3q <;> omega
  have h1ne := hprime_ne0 p1 hp1 (by omega)
  have h2ne := hprime_ne0 p2 hp2 (by omega)
  have h3ne := hprime_ne0 p3 hp3 (by omega)
  have h4ne := hprime_ne0 p4 hp4 (by omega)
  have hp1_1 : p1 % 3 = 1 := by
    by_contra hc
    have h3 : 3 ∣ (p1 + 1) := by omega
    rcases h3 with ⟨k, hk⟩
    apply hnot9
    refine ⟨t * k * (p2 + 1) * (p3 + 1) * (p4 + 1), ?_⟩
    rw [hk]; ring
  have hp2_1 : p2 % 3 = 1 := by
    by_contra hc
    have h3 : 3 ∣ (p2 + 1) := by omega
    rcases h3 with ⟨k, hk⟩
    apply hnot9
    refine ⟨t * (p1 + 1) * k * (p3 + 1) * (p4 + 1), ?_⟩
    rw [hk]; ring
  have hp3_1 : p3 % 3 = 1 := by
    by_contra hc
    have h3 : 3 ∣ (p3 + 1) := by omega
    rcases h3 with ⟨k, hk⟩
    apply hnot9
    refine ⟨t * (p1 + 1) * (p2 + 1) * k * (p4 + 1), ?_⟩
    rw [hk]; ring
  have hp4_1 : p4 % 3 = 1 := by
    by_contra hc
    have h3 : 3 ∣ (p4 + 1) := by omega
    rcases h3 with ⟨k, hk⟩
    apply hnot9
    refine ⟨t * (p1 + 1) * (p2 + 1) * (p3 + 1) * k, ?_⟩
    rw [hk]; ring
  have hprod : (t * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 3 = 2 := by
    have hmul : 3 * t * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
        3 * (t * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := by ring
    rw [hmul] at hmod9
    omega
  have hrem : (t * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 3 = t % 3 := by
    have h1m : (p1 + 1) % 3 = 2 := by omega
    have h2m : (p2 + 1) % 3 = 2 := by omega
    have h3m : (p3 + 1) % 3 = 2 := by omega
    have h4m : (p4 + 1) % 3 = 2 := by omega
    have hcalc : (t * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 3 =
        (((((t % 3) * ((p1 + 1) % 3)) % 3 * ((p2 + 1) % 3)) % 3 * ((p3 + 1) % 3)) % 3 * ((p4 + 1) % 3)) % 3 := by
      simp [Nat.mul_mod]
    rw [hcalc, h1m, h2m, h3m, h4m]
    omega
  have hdiv : (3 * t) / 3 = t := by omega
  rw [hdiv]
  exact ⟨by omega, hp1_1, hp2_1, hp3_1, hp4_1⟩

private lemma mod9_of_v3_0_single2 {sB p1 p2 p3 p4 : ℕ}
    (hsB1 : sB % 3 = 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h1 : 223 ≤ p1) (h2 : 227 ≤ p2) (h3 : 229 ≤ p3) (h4 : 233 ≤ p4)
    (hmod9 : (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 9 = 6) :
    (p1 % 9 = 2 ∧ p2 % 3 = 1 ∧ p3 % 3 = 1 ∧ p4 % 3 = 1) ∨
    (p1 % 3 = 1 ∧ p2 % 9 = 2 ∧ p3 % 3 = 1 ∧ p4 % 3 = 1) ∨
    (p1 % 3 = 1 ∧ p2 % 3 = 1 ∧ p3 % 9 = 2 ∧ p4 % 3 = 1) ∨
    (p1 % 3 = 1 ∧ p2 % 3 = 1 ∧ p3 % 3 = 1 ∧ p4 % 9 = 2) := by
  have hprime_ne0 : ∀ q : ℕ, q.Prime → 5 ≤ q → q % 3 ≠ 0 := by
    intro q hq hq5 h0
    have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hq).mp hd with h31 | h3q <;> omega
  have h1ne := hprime_ne0 p1 hp1 (by omega)
  have h2ne := hprime_ne0 p2 hp2 (by omega)
  have h3ne := hprime_ne0 p3 hp3 (by omega)
  have h4ne := hprime_ne0 p4 hp4 (by omega)
  have hnot9 : ¬ 9 ∣ sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by omega
  have hcalc : (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 9 =
      (((((sB % 9) * ((p1 + 1) % 9)) % 9 * ((p2 + 1) % 9)) % 9 * ((p3 + 1) % 9)) % 9 * ((p4 + 1) % 9)) % 9 := by
    simp [Nat.mul_mod]
  have hsB9 : sB % 9 = 1 ∨ sB % 9 = 4 ∨ sB % 9 = 7 := by omega
  have h1_cases : p1 % 3 = 1 ∨ p1 % 3 = 2 := by omega
  have h2_cases : p2 % 3 = 1 ∨ p2 % 3 = 2 := by omega
  have h3_cases : p3 % 3 = 1 ∨ p3 % 3 = 2 := by omega
  have h4_cases : p4 % 3 = 1 ∨ p4 % 3 = 2 := by omega
  have h9_of_2 : ∀ q : ℕ, q % 3 = 2 → q % 9 = 2 ∨ q % 9 = 5 ∨ q % 9 = 8 := by intro q hq; omega
  have hmod9_eq : (((((sB % 9) * ((p1 + 1) % 9)) % 9 * ((p2 + 1) % 9)) % 9 * ((p3 + 1) % 9)) % 9 * ((p4 + 1) % 9)) % 9 = 6 := by
    rw [← hcalc]; exact hmod9
  have h9_1 : ∀ q : ℕ, q % 3 = 1 → (q + 1) % 9 = 2 ∨ (q + 1) % 9 = 5 ∨ (q + 1) % 9 = 8 := by intro q hq; omega
  by_cases c1 : p1 % 3 = 2
  · have c2 : p2 % 3 = 1 := by
      by_contra h2n; have h22 : p2 % 3 = 2 := by omega
      apply hnot9; rcases (show 3 ∣ p1 + 1 by omega) with ⟨k1, hk1⟩; rcases (show 3 ∣ p2 + 1 by omega) with ⟨k2, hk2⟩
      exact ⟨sB * k1 * k2 * (p3 + 1) * (p4 + 1), by rw [hk1, hk2]; ring⟩
    have c3 : p3 % 3 = 1 := by
      by_contra h3n; have h32 : p3 % 3 = 2 := by omega
      apply hnot9; rcases (show 3 ∣ p1 + 1 by omega) with ⟨k1, hk1⟩; rcases (show 3 ∣ p3 + 1 by omega) with ⟨k3, hk3⟩
      exact ⟨sB * k1 * (p2 + 1) * k3 * (p4 + 1), by rw [hk1, hk3]; ring⟩
    have c4 : p4 % 3 = 1 := by
      by_contra h4n; have h42 : p4 % 3 = 2 := by omega
      apply hnot9; rcases (show 3 ∣ p1 + 1 by omega) with ⟨k1, hk1⟩; rcases (show 3 ∣ p4 + 1 by omega) with ⟨k4, hk4⟩
      exact ⟨sB * k1 * (p2 + 1) * (p3 + 1) * k4, by rw [hk1, hk4]; ring⟩
    left; refine ⟨?_, c2, c3, c4⟩
    rcases h9_of_2 p1 c1 with hp19 | hp19 | hp19
    · exact hp19
    · exfalso
      have hprod3 : ((sB * ((p1 + 1) / 3) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 3) = 2 := by
        have hmul : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
            3 * (sB * ((p1 + 1) / 3) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := by
          have : 3 * ((p1 + 1) / 3) = p1 + 1 := by omega
          calc sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)
              = sB * (3 * ((p1 + 1) / 3)) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by rw [this]
            _ = 3 * (sB * ((p1 + 1) / 3) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := by ring
        rw [hmul] at hmod9; omega
      have hq3 : ((p1 + 1) / 3) % 3 = 2 := by omega
      have h2m : (p2 + 1) % 3 = 2 := by omega
      have h3m : (p3 + 1) % 3 = 2 := by omega
      have h4m : (p4 + 1) % 3 = 2 := by omega
      have hrem : (sB * ((p1 + 1) / 3) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 3 =
          (((((sB % 3) * (((p1 + 1) / 3) % 3)) % 3 * ((p2 + 1) % 3)) % 3 * ((p3 + 1) % 3)) % 3 * ((p4 + 1) % 3)) % 3 := by
        simp [Nat.mul_mod]
      rw [hrem, hsB1, hq3, h2m, h3m, h4m] at hprod3; omega
    · exfalso; apply hnot9
      rcases (show 9 ∣ p1 + 1 by omega) with ⟨k1, hk1⟩
      exact ⟨sB * k1 * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hk1]; ring⟩
  · have c1' : p1 % 3 = 1 := by omega
    by_cases c2 : p2 % 3 = 2
    · have c3 : p3 % 3 = 1 := by
        by_contra h3n; apply hnot9
        rcases (show 3 ∣ p2 + 1 by omega) with ⟨k2, hk2⟩; rcases (show 3 ∣ p3 + 1 by omega) with ⟨k3, hk3⟩
        exact ⟨sB * (p1 + 1) * k2 * k3 * (p4 + 1), by rw [hk2, hk3]; ring⟩
      have c4 : p4 % 3 = 1 := by
        by_contra h4n; apply hnot9
        rcases (show 3 ∣ p2 + 1 by omega) with ⟨k2, hk2⟩; rcases (show 3 ∣ p4 + 1 by omega) with ⟨k4, hk4⟩
        exact ⟨sB * (p1 + 1) * k2 * (p3 + 1) * k4, by rw [hk2, hk4]; ring⟩
      right; left; refine ⟨c1', ?_, c3, c4⟩
      rcases h9_of_2 p2 c2 with hp29 | hp29 | hp29
      · exact hp29
      · exfalso
        have hprod3 : ((sB * (p1 + 1) * ((p2 + 1) / 3) * (p3 + 1) * (p4 + 1)) % 3) = 2 := by
          have hmul : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
              3 * (sB * (p1 + 1) * ((p2 + 1) / 3) * (p3 + 1) * (p4 + 1)) := by
            have : 3 * ((p2 + 1) / 3) = p2 + 1 := by omega
            calc sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)
                = sB * (p1 + 1) * (3 * ((p2 + 1) / 3)) * (p3 + 1) * (p4 + 1) := by rw [this]
              _ = 3 * (sB * (p1 + 1) * ((p2 + 1) / 3) * (p3 + 1) * (p4 + 1)) := by ring
          rw [hmul] at hmod9; omega
        have h1m : (p1 + 1) % 3 = 2 := by omega
        have hq3 : ((p2 + 1) / 3) % 3 = 2 := by omega
        have h3m : (p3 + 1) % 3 = 2 := by omega
        have h4m : (p4 + 1) % 3 = 2 := by omega
        have hrem : (sB * (p1 + 1) * ((p2 + 1) / 3) * (p3 + 1) * (p4 + 1)) % 3 =
            (((((sB % 3) * ((p1 + 1) % 3)) % 3 * (((p2 + 1) / 3) % 3)) % 3 * ((p3 + 1) % 3)) % 3 * ((p4 + 1) % 3)) % 3 := by
          simp [Nat.mul_mod]
        rw [hrem, hsB1, h1m, hq3, h3m, h4m] at hprod3; omega
      · exfalso; apply hnot9
        rcases (show 9 ∣ p2 + 1 by omega) with ⟨k2, hk2⟩
        exact ⟨sB * (p1 + 1) * k2 * (p3 + 1) * (p4 + 1), by rw [hk2]; ring⟩
    · have c2' : p2 % 3 = 1 := by omega
      by_cases c3 : p3 % 3 = 2
      · have c4 : p4 % 3 = 1 := by
          by_contra h4n; apply hnot9
          rcases (show 3 ∣ p3 + 1 by omega) with ⟨k3, hk3⟩; rcases (show 3 ∣ p4 + 1 by omega) with ⟨k4, hk4⟩
          exact ⟨sB * (p1 + 1) * (p2 + 1) * k3 * k4, by rw [hk3, hk4]; ring⟩
        right; right; left; refine ⟨c1', c2', ?_, c4⟩
        rcases h9_of_2 p3 c3 with hp39 | hp39 | hp39
        · exact hp39
        · exfalso
          have hprod3 : ((sB * (p1 + 1) * (p2 + 1) * ((p3 + 1) / 3) * (p4 + 1)) % 3) = 2 := by
            have hmul : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
                3 * (sB * (p1 + 1) * (p2 + 1) * ((p3 + 1) / 3) * (p4 + 1)) := by
              have : 3 * ((p3 + 1) / 3) = p3 + 1 := by omega
              calc sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)
                  = sB * (p1 + 1) * (p2 + 1) * (3 * ((p3 + 1) / 3)) * (p4 + 1) := by rw [this]
                _ = 3 * (sB * (p1 + 1) * (p2 + 1) * ((p3 + 1) / 3) * (p4 + 1)) := by ring
            rw [hmul] at hmod9; omega
          have h1m : (p1 + 1) % 3 = 2 := by omega
          have h2m : (p2 + 1) % 3 = 2 := by omega
          have hq3 : ((p3 + 1) / 3) % 3 = 2 := by omega
          have h4m : (p4 + 1) % 3 = 2 := by omega
          have hrem : (sB * (p1 + 1) * (p2 + 1) * ((p3 + 1) / 3) * (p4 + 1)) % 3 =
              (((((sB % 3) * ((p1 + 1) % 3)) % 3 * ((p2 + 1) % 3)) % 3 * (((p3 + 1) / 3) % 3)) % 3 * ((p4 + 1) % 3)) % 3 := by
            simp [Nat.mul_mod]
          rw [hrem, hsB1, h1m, h2m, hq3, h4m] at hprod3; omega
        · exfalso; apply hnot9
          rcases (show 9 ∣ p3 + 1 by omega) with ⟨k3, hk3⟩
          exact ⟨sB * (p1 + 1) * (p2 + 1) * k3 * (p4 + 1), by rw [hk3]; ring⟩
      · have c3' : p3 % 3 = 1 := by omega
        have c4 : p4 % 3 = 2 := by
          by_contra h4n
          have c4' : p4 % 3 = 1 := by omega
          have h3zero : (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 3 = 0 := by omega
          have hrem : (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 3 =
              (((((sB % 3) * ((p1 + 1) % 3)) % 3 * ((p2 + 1) % 3)) % 3 * ((p3 + 1) % 3)) % 3 * ((p4 + 1) % 3)) % 3 := by
            simp [Nat.mul_mod]
          have h1m : (p1 + 1) % 3 = 2 := by omega
          have h2m : (p2 + 1) % 3 = 2 := by omega
          have h3m : (p3 + 1) % 3 = 2 := by omega
          have h4m : (p4 + 1) % 3 = 2 := by omega
          rw [hrem, hsB1, h1m, h2m, h3m, h4m] at h3zero; omega
        right; right; right; refine ⟨c1', c2', c3', ?_⟩
        rcases h9_of_2 p4 c4 with hp49 | hp49 | hp49
        · exact hp49
        · exfalso
          have hprod3 : ((sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * ((p4 + 1) / 3)) % 3) = 2 := by
            have hmul : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
                3 * (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * ((p4 + 1) / 3)) := by
              have : 3 * ((p4 + 1) / 3) = p4 + 1 := by omega
              calc sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)
                  = sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (3 * ((p4 + 1) / 3)) := by rw [this]
                _ = 3 * (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * ((p4 + 1) / 3)) := by ring
            rw [hmul] at hmod9; omega
          have h1m : (p1 + 1) % 3 = 2 := by omega
          have h2m : (p2 + 1) % 3 = 2 := by omega
          have h3m : (p3 + 1) % 3 = 2 := by omega
          have hq3 : ((p4 + 1) / 3) % 3 = 2 := by omega
          have hrem : (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * ((p4 + 1) / 3)) % 3 =
              (((((sB % 3) * ((p1 + 1) % 3)) % 3 * ((p2 + 1) % 3)) % 3 * ((p3 + 1) % 3)) % 3 * (((p4 + 1) / 3) % 3)) % 3 := by
            simp [Nat.mul_mod]
          rw [hrem, hsB1, h1m, h2m, h3m, hq3] at hprod3; omega
        · exfalso; apply hnot9
          rcases (show 9 ∣ p4 + 1 by omega) with ⟨k4, hk4⟩
          exact ⟨sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * k4, by rw [hk4]; ring⟩

private lemma mod3_no_delta2_of_v3_0 {sB p1 p2 p3 p4 : ℕ}
    (hsB1 : sB % 3 = 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h1 : 223 ≤ p1) (h2 : 227 ≤ p2) (h3 : 229 ≤ p3) (h4 : 233 ≤ p4)
    (hmod3 : (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 3 = 2) : False := by
  have hprime_ne0 : ∀ q : ℕ, q.Prime → 5 ≤ q → q % 3 ≠ 0 := by
    intro q hq hq5 h0
    have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hq).mp hd with h31 | h3q <;> omega
  have h1ne := hprime_ne0 p1 hp1 (by omega)
  have h2ne := hprime_ne0 p2 hp2 (by omega)
  have h3ne := hprime_ne0 p3 hp3 (by omega)
  have h4ne := hprime_ne0 p4 hp4 (by omega)
  have hnot3 : ¬ 3 ∣ sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by omega
  have hp1_1 : p1 % 3 = 1 := by
    by_contra hc; apply hnot3
    rcases (show 3 ∣ p1 + 1 by omega) with ⟨k, hk⟩
    exact ⟨sB * k * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hk]; ring⟩
  have hp2_1 : p2 % 3 = 1 := by
    by_contra hc; apply hnot3
    rcases (show 3 ∣ p2 + 1 by omega) with ⟨k, hk⟩
    exact ⟨sB * (p1 + 1) * k * (p3 + 1) * (p4 + 1), by rw [hk]; ring⟩
  have hp3_1 : p3 % 3 = 1 := by
    by_contra hc; apply hnot3
    rcases (show 3 ∣ p3 + 1 by omega) with ⟨k, hk⟩
    exact ⟨sB * (p1 + 1) * (p2 + 1) * k * (p4 + 1), by rw [hk]; ring⟩
  have hp4_1 : p4 % 3 = 1 := by
    by_contra hc; apply hnot3
    rcases (show 3 ∣ p4 + 1 by omega) with ⟨k, hk⟩
    exact ⟨sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * k, by rw [hk]; ring⟩
  have h1m : (p1 + 1) % 3 = 2 := by omega
  have h2m : (p2 + 1) % 3 = 2 := by omega
  have h3m : (p3 + 1) % 3 = 2 := by omega
  have h4m : (p4 + 1) % 3 = 2 := by omega
  have hrem : (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 3 =
      (((((sB % 3) * ((p1 + 1) % 3)) % 3 * ((p2 + 1) % 3)) % 3 * ((p3 + 1) % 3)) % 3 * ((p4 + 1) % 3)) % 3 := by
    simp [Nat.mul_mod]
  rw [hrem, hsB1, h1m, h2m, h3m, h4m] at hmod3
  omega

private lemma mod9_single_sq_contra {sB ps pa pb pc : ℕ}
    (hsB3 : 3 ∣ sB) (hsB9 : ¬ 9 ∣ sB) (hsB_div : (sB / 3) % 3 = 2)
    (hps : ps.Prime) (hpa : pa.Prime) (hpb : pb.Prime) (hpc : pc.Prime)
    (h5s : 5 ≤ ps) (h5a : 5 ≤ pa) (h5b : 5 ≤ pb) (h5c : 5 ≤ pc)
    (hmod9 : (sB * (1 + ps + ps * ps) * (pa + 1) * (pb + 1) * (pc + 1)) % 9 = 6) : False := by
  have hnot9 : ¬ 9 ∣ sB * (1 + ps + ps * ps) * (pa + 1) * (pb + 1) * (pc + 1) := by omega
  rcases hsB3 with ⟨t, rfl⟩
  have ht2 : t % 3 = 2 := by
    have hdiv : (3 * t) / 3 = t := by omega
    rw [hdiv] at hsB_div
    exact hsB_div
  have hprime_ne0 : ∀ q : ℕ, q.Prime → 5 ≤ q → q % 3 ≠ 0 := by
    intro q hq hq5 h0
    have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hq).mp hd with h31 | h3q <;> omega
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
        rw [hps1] at hmul
        omega
      exact Nat.dvd_of_mod_eq_zero this
    rcases h3s with ⟨k, hk⟩
    apply hnot9
    exact ⟨t * k * (pa + 1) * (pb + 1) * (pc + 1), by rw [hk]; ring⟩
  have hpa1 : pa % 3 = 1 := by
    by_contra hc; apply hnot9
    rcases (show 3 ∣ pa + 1 by omega) with ⟨k, hk⟩
    exact ⟨t * (1 + ps + ps * ps) * k * (pb + 1) * (pc + 1), by rw [hk]; ring⟩
  have hpb1 : pb % 3 = 1 := by
    by_contra hc; apply hnot9
    rcases (show 3 ∣ pb + 1 by omega) with ⟨k, hk⟩
    exact ⟨t * (1 + ps + ps * ps) * (pa + 1) * k * (pc + 1), by rw [hk]; ring⟩
  have hpc1 : pc % 3 = 1 := by
    by_contra hc; apply hnot9
    rcases (show 3 ∣ pc + 1 by omega) with ⟨k, hk⟩
    exact ⟨t * (1 + ps + ps * ps) * (pa + 1) * (pb + 1) * k, by rw [hk]; ring⟩
  have hprod : (t * (1 + ps + ps * ps) * (pa + 1) * (pb + 1) * (pc + 1)) % 3 = 2 := by
    have hmul : 3 * t * (1 + ps + ps * ps) * (pa + 1) * (pb + 1) * (pc + 1) =
        3 * (t * (1 + ps + ps * ps) * (pa + 1) * (pb + 1) * (pc + 1)) := by ring
    rw [hmul] at hmod9; omega
  have hsm : (1 + ps + ps * ps) % 3 = 1 := by
    have hmul : (ps * ps) % 3 = ((ps % 3) * (ps % 3)) % 3 := Nat.mul_mod ps ps 3
    rw [hps2] at hmul
    omega
  have ham : (pa + 1) % 3 = 2 := by omega
  have hbm : (pb + 1) % 3 = 2 := by omega
  have hcm : (pc + 1) % 3 = 2 := by omega
  have hrem : (t * (1 + ps + ps * ps) * (pa + 1) * (pb + 1) * (pc + 1)) % 3 =
      (((((t % 3) * ((1 + ps + ps * ps) % 3)) % 3 * ((pa + 1) % 3)) % 3 * ((pb + 1) % 3)) % 3 * ((pc + 1) % 3)) % 3 := by
    simp [Nat.mul_mod]
  rw [hrem, ht2, hsm, ham, hbm, hcm] at hprod
  omega

private lemma elim_sqfree_delta6_shard {B sB p1 p2 p3 p4 : ℕ}
    {B2 B3 : List (ℕ × ℕ × List ℕ)} {L1 : List ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hnlt : B * p1 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (B * p1 * p2 * p3 * p4) + 6)
    (hdef2 : sB * (p1 + 1) * (p2 + 1) < 2 * (B * p1 * p2))
    (hdef3 : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (B * p1 * p2 * p3))
    (hB2ok : blocksOK B2 = true) (hB2pos : ∀ b ∈ B2, 0 < b.1) (hp2B : inBlocks p2 B2)
    (hB3ok : blocksOK B3 = true) (hp3B : inBlocks p3 B3)
    (hp1L : p1 ∈ L1) (hchk : checkP1List B sB B2 B3 L1 = true) : False := by
  have hsz2 : B * p1 * p2 * (p2 + 2) * (p2 + 4) < 1000000000000000000000 := by
    have hle : B * p1 * p2 * (p2 + 2) * (p2 + 4) ≤ B * p1 * p2 * p3 * p4 := by
      have h1 : (p2 + 2) * (p2 + 4) ≤ p3 * p4 := Nat.mul_le_mul hp23 (by omega)
      calc B * p1 * p2 * (p2 + 2) * (p2 + 4)
          = (B * p1 * p2) * ((p2 + 2) * (p2 + 4)) := by ring
        _ ≤ (B * p1 * p2) * (p3 * p4) := Nat.mul_le_mul_left _ h1
        _ = B * p1 * p2 * p3 * p4 := by ring
    omega
  have hsz3 : B * p1 * p2 * p3 * (p3 + 2) < 1000000000000000000000 := by
    have hle : B * p1 * p2 * p3 * (p3 + 2) ≤ B * p1 * p2 * p3 * p4 :=
      Nat.mul_le_mul_left _ hp34
    omega
  have hab : 2 * (B * p1 * p2 * p3 * p4) < sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by omega
  set m3 := B * p1 * p2 * p3
  set s3 := sB * (p1 + 1) * (p2 + 1) * (p3 + 1)
  have hDp4 : (2 * m3 - s3) * p4 = s3 - 6 := by
    have heq : s3 * p4 + s3 = 2 * m3 * p4 + 6 := by
      calc s3 * p4 + s3 = s3 * (p4 + 1) := by ring
        _ = 2 * (m3 * p4) + 6 := hsig
        _ = 2 * m3 * p4 + 6 := by ring
    zify [show s3 ≤ 2 * m3 by omega, show 6 ≤ s3 by
      have : 2 * m3 * p4 ≥ s3 * p4 := by nlinarith
      omega]
    zify at heq
    linarith
  have hcut : (2 * m3 - s3) * (p3 + 2) ≤ s3 - 6 := by
    calc (2 * m3 - s3) * (p3 + 2) ≤ (2 * m3 - s3) * p4 := Nat.mul_le_mul_left _ hp34
      _ = s3 - 6 := hDp4
  have hmod : (s3 - 6) % (2 * m3 - s3) = 0 := by
    rw [← hDp4, Nat.mul_mod_right]
  exact checkP1List_sound (by omega) hp23 hp34 hsz2 hsz3 hab hdef2 hdef3 hcut hmod
    hB2ok hB2pos hp2B hB3ok hp3B hp1L hchk

private lemma elim_v3_1_chunked {B sB p1 p2 p3 p4 : ℕ}
    (hsB3 : 3 ∣ sB) (hsB9 : ¬ 9 ∣ sB)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3)
    (h1 : 223 ≤ p1) (h2 : 227 ≤ p2) (h3 : 229 ≤ p3) (h4 : 233 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp1_lt : p1 < 835) (hp2_lt : p2 < 3264) (hp3_lt : p3 < 12373)
    (hnlt : B * p1 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (B * p1 * p2 * p3 * p4) + 6)
    (hB9 : 9 ∣ B)
    (hdef2 : sB * (p1 + 1) * (p2 + 1) < 2 * (B * p1 * p2))
    (hdef3 : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (B * p1 * p2 * p3))
    (hchk : ∀ c ∈ P1_1_chunks, checkP1List B sB P2_1_blocks P3_1_blocks c = true) : False := by
  have hmod9 : (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 9 = 6 := by
    rw [hsig]; rcases hB9 with ⟨k, rfl⟩
    have : 2 * (9 * k * p1 * p2 * p3 * p4) + 6 = 9 * (2 * k * p1 * p2 * p3 * p4) + 6 := by ring
    rw [this]; omega
  obtain ⟨_, hm1, hm2, hm3, _⟩ := mod9_of_v3_1_all1 hsB3 hsB9 hp1 hp2 hp3 hp4 h1 h2 h3 h4 hmod9
  have hp1_mem : p1 ∈ P1_1 := mem_P1_1_of_prime hp1 ho1 hm1 h1 hp1_lt
  obtain ⟨c, hc_mem, hp1_c⟩ := List.mem_flatten.mp hp1_mem
  have hp2_mem : inBlocks p2 P2_1_blocks :=
    mem_P2_1_of_prime hp2 ho2 (by rcases ho2 with ⟨a, rfl⟩; omega) (by omega) hp2_lt
  have hp3_mem : inBlocks p3 P3_1_blocks :=
    mem_P3_1_of_prime hp3 ho3 (by rcases ho3 with ⟨a, rfl⟩; omega) (by omega) hp3_lt
  exact elim_sqfree_delta6_shard hp12 hp23 hp34 hnlt hsig hdef2 hdef3
    P2_1_blocks_ok P2_1_blocks_pos hp2_mem P3_1_blocks_ok hp3_mem hp1_c (hchk c hc_mem)

private lemma elim_v3_1_direct {B sB p1 p2 p3 p4 : ℕ}
    (hsB3 : 3 ∣ sB) (hsB9 : ¬ 9 ∣ sB)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3)
    (h1 : 223 ≤ p1) (h2 : 227 ≤ p2) (h3 : 229 ≤ p3) (h4 : 233 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp1_lt : p1 < 835) (hp2_lt : p2 < 3264) (hp3_lt : p3 < 12373)
    (hnlt : B * p1 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (B * p1 * p2 * p3 * p4) + 6)
    (hB9 : 9 ∣ B)
    (hdef2 : sB * (p1 + 1) * (p2 + 1) < 2 * (B * p1 * p2))
    (hdef3 : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (B * p1 * p2 * p3))
    (hchk : checkP1List B sB P2_1_blocks P3_1_blocks P1_1 = true) : False := by
  have hmod9 : (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 9 = 6 := by
    rw [hsig]; rcases hB9 with ⟨k, rfl⟩
    have : 2 * (9 * k * p1 * p2 * p3 * p4) + 6 = 9 * (2 * k * p1 * p2 * p3 * p4) + 6 := by ring
    rw [this]; omega
  obtain ⟨_, hm1, hm2, hm3, _⟩ := mod9_of_v3_1_all1 hsB3 hsB9 hp1 hp2 hp3 hp4 h1 h2 h3 h4 hmod9
  have hp1_mem : p1 ∈ P1_1 := mem_P1_1_of_prime hp1 ho1 hm1 h1 hp1_lt
  have hp2_mem : inBlocks p2 P2_1_blocks :=
    mem_P2_1_of_prime hp2 ho2 (by rcases ho2 with ⟨a, rfl⟩; omega) (by omega) hp2_lt
  have hp3_mem : inBlocks p3 P3_1_blocks :=
    mem_P3_1_of_prime hp3 ho3 (by rcases ho3 with ⟨a, rfl⟩; omega) (by omega) hp3_lt
  exact elim_sqfree_delta6_shard hp12 hp23 hp34 hnlt hsig hdef2 hdef3
    P2_1_blocks_ok P2_1_blocks_pos hp2_mem P3_1_blocks_ok hp3_mem hp1_mem hchk

private lemma elim_v3_0_chunked {B sB p1 p2 p3 p4 : ℕ}
    (hsB1 : sB % 3 = 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3)
    (h1 : 223 ≤ p1) (h2 : 227 ≤ p2) (h3 : 229 ≤ p3) (h4 : 233 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp1_lt : p1 < 835) (hp2_lt : p2 < 3264) (hp3_lt : p3 < 12373)
    (hnlt : B * p1 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (B * p1 * p2 * p3 * p4) + 6)
    (hB9 : 9 ∣ B)
    (hdef2 : sB * (p1 + 1) * (p2 + 1) < 2 * (B * p1 * p2))
    (hdef3 : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (B * p1 * p2 * p3))
    (hc1 : ∀ c ∈ P1_2_chunks, checkP1List B sB P2_1_blocks P3_1_blocks c = true)
    (hc2 : ∀ c ∈ P1_1_chunks, checkP1List B sB P2_2_blocks P3_1_blocks c = true)
    (hc3 : ∀ c ∈ P1_1_chunks, checkP1List B sB P2_1_blocks P3_2_blocks c = true)
    (hc4 : ∀ c ∈ P1_1_chunks, checkP1List B sB P2_1_blocks P3_1_blocks c = true) : False := by
  have hmod9 : (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 9 = 6 := by
    rw [hsig]; rcases hB9 with ⟨k, rfl⟩
    have : 2 * (9 * k * p1 * p2 * p3 * p4) + 6 = 9 * (2 * k * p1 * p2 * p3 * p4) + 6 := by ring
    rw [this]; omega
  rcases mod9_of_v3_0_single2 hsB1 hp1 hp2 hp3 hp4 h1 h2 h3 h4 hmod9 with
    ⟨hm1, hm2, hm3, _⟩ | ⟨hm1, hm2, hm3, _⟩ | ⟨hm1, hm2, hm3, _⟩ | ⟨hm1, hm2, hm3, _⟩
  · obtain ⟨c, hc, hp1c⟩ := List.mem_flatten.mp (mem_P1_2_of_prime hp1 ho1 hm1 h1 hp1_lt)
    exact elim_sqfree_delta6_shard hp12 hp23 hp34 hnlt hsig hdef2 hdef3
      P2_1_blocks_ok P2_1_blocks_pos (mem_P2_1_of_prime hp2 ho2 (by rcases ho2 with ⟨a, rfl⟩; omega) (by omega) hp2_lt)
      P3_1_blocks_ok (mem_P3_1_of_prime hp3 ho3 (by rcases ho3 with ⟨a, rfl⟩; omega) (by omega) hp3_lt)
      hp1c (hc1 c hc)
  · obtain ⟨c, hc, hp1c⟩ := List.mem_flatten.mp (mem_P1_1_of_prime hp1 ho1 hm1 h1 hp1_lt)
    exact elim_sqfree_delta6_shard hp12 hp23 hp34 hnlt hsig hdef2 hdef3
      P2_2_blocks_ok P2_2_blocks_pos (mem_P2_2_of_prime hp2 ho2 (by rcases ho2 with ⟨a, rfl⟩; omega) (by omega) hp2_lt)
      P3_1_blocks_ok (mem_P3_1_of_prime hp3 ho3 (by rcases ho3 with ⟨a, rfl⟩; omega) (by omega) hp3_lt)
      hp1c (hc2 c hc)
  · obtain ⟨c, hc, hp1c⟩ := List.mem_flatten.mp (mem_P1_1_of_prime hp1 ho1 hm1 h1 hp1_lt)
    exact elim_sqfree_delta6_shard hp12 hp23 hp34 hnlt hsig hdef2 hdef3
      P2_1_blocks_ok P2_1_blocks_pos (mem_P2_1_of_prime hp2 ho2 (by rcases ho2 with ⟨a, rfl⟩; omega) (by omega) hp2_lt)
      P3_2_blocks_ok (mem_P3_2_of_prime hp3 ho3 (by rcases ho3 with ⟨a, rfl⟩; omega) (by omega) hp3_lt)
      hp1c (hc3 c hc)
  · obtain ⟨c, hc, hp1c⟩ := List.mem_flatten.mp (mem_P1_1_of_prime hp1 ho1 hm1 h1 hp1_lt)
    exact elim_sqfree_delta6_shard hp12 hp23 hp34 hnlt hsig hdef2 hdef3
      P2_1_blocks_ok P2_1_blocks_pos (mem_P2_1_of_prime hp2 ho2 (by rcases ho2 with ⟨a, rfl⟩; omega) (by omega) hp2_lt)
      P3_1_blocks_ok (mem_P3_1_of_prime hp3 ho3 (by rcases ho3 with ⟨a, rfl⟩; omega) (by omega) hp3_lt)
      hp1c (hc4 c hc)

private lemma elim_v3_0_mixed {B sB p1 p2 p3 p4 : ℕ}
    (hsB1 : sB % 3 = 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3)
    (h1 : 223 ≤ p1) (h2 : 227 ≤ p2) (h3 : 229 ≤ p3) (h4 : 233 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp1_lt : p1 < 835) (hp2_lt : p2 < 3264) (hp3_lt : p3 < 12373)
    (hnlt : B * p1 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (B * p1 * p2 * p3 * p4) + 6)
    (hB9 : 9 ∣ B)
    (hdef2 : sB * (p1 + 1) * (p2 + 1) < 2 * (B * p1 * p2))
    (hdef3 : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (B * p1 * p2 * p3))
    (hc1 : checkP1List B sB P2_1_blocks P3_1_blocks P1_2 = true)
    (hc2 : checkP1List B sB P2_2_blocks P3_1_blocks P1_1 = true)
    (hc3 : checkP1List B sB P2_1_blocks P3_2_blocks P1_1 = true)
    (hc4 : ∀ c ∈ P1_1_chunks, checkP1List B sB P2_1_blocks P3_1_blocks c = true) : False := by
  have hmod9 : (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 9 = 6 := by
    rw [hsig]; rcases hB9 with ⟨k, rfl⟩
    have : 2 * (9 * k * p1 * p2 * p3 * p4) + 6 = 9 * (2 * k * p1 * p2 * p3 * p4) + 6 := by ring
    rw [this]; omega
  rcases mod9_of_v3_0_single2 hsB1 hp1 hp2 hp3 hp4 h1 h2 h3 h4 hmod9 with
    ⟨hm1, hm2, hm3, _⟩ | ⟨hm1, hm2, hm3, _⟩ | ⟨hm1, hm2, hm3, _⟩ | ⟨hm1, hm2, hm3, _⟩
  · exact elim_sqfree_delta6_shard hp12 hp23 hp34 hnlt hsig hdef2 hdef3
      P2_1_blocks_ok P2_1_blocks_pos (mem_P2_1_of_prime hp2 ho2 (by rcases ho2 with ⟨a, rfl⟩; omega) (by omega) hp2_lt)
      P3_1_blocks_ok (mem_P3_1_of_prime hp3 ho3 (by rcases ho3 with ⟨a, rfl⟩; omega) (by omega) hp3_lt)
      (mem_P1_2_of_prime hp1 ho1 hm1 h1 hp1_lt) hc1
  · exact elim_sqfree_delta6_shard hp12 hp23 hp34 hnlt hsig hdef2 hdef3
      P2_2_blocks_ok P2_2_blocks_pos (mem_P2_2_of_prime hp2 ho2 (by rcases ho2 with ⟨a, rfl⟩; omega) (by omega) hp2_lt)
      P3_1_blocks_ok (mem_P3_1_of_prime hp3 ho3 (by rcases ho3 with ⟨a, rfl⟩; omega) (by omega) hp3_lt)
      (mem_P1_1_of_prime hp1 ho1 hm1 h1 hp1_lt) hc2
  · exact elim_sqfree_delta6_shard hp12 hp23 hp34 hnlt hsig hdef2 hdef3
      P2_1_blocks_ok P2_1_blocks_pos (mem_P2_1_of_prime hp2 ho2 (by rcases ho2 with ⟨a, rfl⟩; omega) (by omega) hp2_lt)
      P3_2_blocks_ok (mem_P3_2_of_prime hp3 ho3 (by rcases ho3 with ⟨a, rfl⟩; omega) (by omega) hp3_lt)
      (mem_P1_1_of_prime hp1 ho1 hm1 h1 hp1_lt) hc3
  · obtain ⟨c, hc, hp1c⟩ := List.mem_flatten.mp (mem_P1_1_of_prime hp1 ho1 hm1 h1 hp1_lt)
    exact elim_sqfree_delta6_shard hp12 hp23 hp34 hnlt hsig hdef2 hdef3
      P2_1_blocks_ok P2_1_blocks_pos (mem_P2_1_of_prime hp2 ho2 (by rcases ho2 with ⟨a, rfl⟩; omega) (by omega) hp2_lt)
      P3_1_blocks_ok (mem_P3_1_of_prime hp3 ho3 (by rcases ho3 with ⟨a, rfl⟩; omega) (by omega) hp3_lt)
      hp1c (hc4 c hc)

private lemma elim_v3_0_direct {B sB p1 p2 p3 p4 : ℕ}
    (hsB1 : sB % 3 = 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3)
    (h1 : 223 ≤ p1) (h2 : 227 ≤ p2) (h3 : 229 ≤ p3) (h4 : 233 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp1_lt : p1 < 835) (hp2_lt : p2 < 3264) (hp3_lt : p3 < 12373)
    (hnlt : B * p1 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (B * p1 * p2 * p3 * p4) + 6)
    (hB9 : 9 ∣ B)
    (hdef2 : sB * (p1 + 1) * (p2 + 1) < 2 * (B * p1 * p2))
    (hdef3 : sB * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (B * p1 * p2 * p3))
    (hc1 : checkP1List B sB P2_1_blocks P3_1_blocks P1_2 = true)
    (hc2 : checkP1List B sB P2_2_blocks P3_1_blocks P1_1 = true)
    (hc3 : checkP1List B sB P2_1_blocks P3_2_blocks P1_1 = true)
    (hc4 : checkP1List B sB P2_1_blocks P3_1_blocks P1_1 = true) : False := by
  have hmod9 : (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 9 = 6 := by
    rw [hsig]; rcases hB9 with ⟨k, rfl⟩
    have : 2 * (9 * k * p1 * p2 * p3 * p4) + 6 = 9 * (2 * k * p1 * p2 * p3 * p4) + 6 := by ring
    rw [this]; omega
  rcases mod9_of_v3_0_single2 hsB1 hp1 hp2 hp3 hp4 h1 h2 h3 h4 hmod9 with
    ⟨hm1, hm2, hm3, _⟩ | ⟨hm1, hm2, hm3, _⟩ | ⟨hm1, hm2, hm3, _⟩ | ⟨hm1, hm2, hm3, _⟩
  · exact elim_sqfree_delta6_shard hp12 hp23 hp34 hnlt hsig hdef2 hdef3
      P2_1_blocks_ok P2_1_blocks_pos (mem_P2_1_of_prime hp2 ho2 (by rcases ho2 with ⟨a, rfl⟩; omega) (by omega) hp2_lt)
      P3_1_blocks_ok (mem_P3_1_of_prime hp3 ho3 (by rcases ho3 with ⟨a, rfl⟩; omega) (by omega) hp3_lt)
      (mem_P1_2_of_prime hp1 ho1 hm1 h1 hp1_lt) hc1
  · exact elim_sqfree_delta6_shard hp12 hp23 hp34 hnlt hsig hdef2 hdef3
      P2_2_blocks_ok P2_2_blocks_pos (mem_P2_2_of_prime hp2 ho2 (by rcases ho2 with ⟨a, rfl⟩; omega) (by omega) hp2_lt)
      P3_1_blocks_ok (mem_P3_1_of_prime hp3 ho3 (by rcases ho3 with ⟨a, rfl⟩; omega) (by omega) hp3_lt)
      (mem_P1_1_of_prime hp1 ho1 hm1 h1 hp1_lt) hc2
  · exact elim_sqfree_delta6_shard hp12 hp23 hp34 hnlt hsig hdef2 hdef3
      P2_1_blocks_ok P2_1_blocks_pos (mem_P2_1_of_prime hp2 ho2 (by rcases ho2 with ⟨a, rfl⟩; omega) (by omega) hp2_lt)
      P3_2_blocks_ok (mem_P3_2_of_prime hp3 ho3 (by rcases ho3 with ⟨a, rfl⟩; omega) (by omega) hp3_lt)
      (mem_P1_1_of_prime hp1 ho1 hm1 h1 hp1_lt) hc3
  · exact elim_sqfree_delta6_shard hp12 hp23 hp34 hnlt hsig hdef2 hdef3
      P2_1_blocks_ok P2_1_blocks_pos (mem_P2_1_of_prime hp2 ho2 (by rcases ho2 with ⟨a, rfl⟩; omega) (by omega) hp2_lt)
      P3_1_blocks_ok (mem_P3_1_of_prime hp3 ho3 (by rcases ho3 with ⟨a, rfl⟩; omega) (by omega) hp3_lt)
      (mem_P1_1_of_prime hp1 ho1 hm1 h1 hp1_lt) hc4

/- ### Part 6: Main structural lemmas and assembly of `H3` -/

private lemma abund_upper_and_p1_lt {e3 e11 e19 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1_ge : 223 ≤ p1) (hp2_ge : 227 ≤ p2) (hp3_ge : 229 ≤ p3) (hp4_ge : 233 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p1 < 837 ∧
    2 * (sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      5 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have hb3 := sigmaPE_strict_bound 3 e3 (by decide)
  have hb11 := sigmaPE_strict_bound 11 e11 (by decide)
  have hb19 := sigmaPE_strict_bound 19 e19 (by decide)
  have hbp1 := sigmaPE_strict_bound p1 a1 (by omega)
  have hbp2 := sigmaPE_strict_bound p2 a2 (by omega)
  have hbp3 := sigmaPE_strict_bound p3 a3 (by omega)
  have hbp4 := sigmaPE_strict_bound p4 a4 (by omega)
  have hS_lt : (sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
        (105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) <
      209 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (p1 * p2 * p3 * p4) := by
    have hmul : (sigmaPE 3 e3 * (3 - 1)) * (sigmaPE 11 e11 * (11 - 1)) * (sigmaPE 19 e19 * (19 - 1)) *
        (sigmaPE p1 a1 * (p1 - 1)) * (sigmaPE p2 a2 * (p2 - 1)) *
        (sigmaPE p3 a3 * (p3 - 1)) * (sigmaPE p4 a4 * (p4 - 1)) <
        (3 * 3 ^ e3) * (11 * 11 ^ e11) * (19 * 19 ^ e19) *
        (p1 * p1 ^ a1) * (p2 * p2 ^ a2) * (p3 * p3 ^ a3) * (p4 * p4 ^ a4) := by
      have h1 := Nat.mul_lt_mul_of_lt_of_lt hb3 hb11
      have h2 := Nat.mul_lt_mul_of_lt_of_lt h1 hb19
      have h3 := Nat.mul_lt_mul_of_lt_of_lt h2 hbp1
      have h4 := Nat.mul_lt_mul_of_lt_of_lt h3 hbp2
      have h5 := Nat.mul_lt_mul_of_lt_of_lt h4 hbp3
      exact Nat.mul_lt_mul_of_lt_of_lt h5 hbp4
    have hmul8 := Nat.mul_lt_mul_of_pos_left hmul (by decide : 0 < 8)
    have hmul7 := Nat.mul_lt_mul_of_pos_left hmul8 (by decide : 0 < 7)
    have hEqL : 7 * (8 * ((sigmaPE 3 e3 * (3 - 1)) * (sigmaPE 11 e11 * (11 - 1)) *
        (sigmaPE 19 e19 * (19 - 1)) * (sigmaPE p1 a1 * (p1 - 1)) * (sigmaPE p2 a2 * (p2 - 1)) *
        (sigmaPE p3 a3 * (p3 - 1)) * (sigmaPE p4 a4 * (p4 - 1)))) =
        24 * ((sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
          (105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1))) := by ring
    have hEqR : 7 * (8 * ((3 * 3 ^ e3) * (11 * 11 ^ e11) * (19 * 19 ^ e19) *
        (p1 * p1 ^ a1) * (p2 * p2 ^ a2) * (p3 * p3 ^ a3) * (p4 * p4 ^ a4))) =
        24 * (209 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
          (p1 * p2 * p3 * p4)) := by ring
    rw [hEqL, hEqR] at hmul7
    exact Nat.lt_of_mul_lt_mul_left hmul7
  have hrat_base : p1 * p2 * p3 * p4 * (222 * 226 * 228 * 232) ≤
      (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (223 * 227 * 229 * 233) := by
    have r1 : p1 * 222 ≤ 223 * (p1 - 1) := ratio_pred_le (by decide : 2 ≤ 223) hp1_ge
    have r2 : p2 * 226 ≤ 227 * (p2 - 1) := ratio_pred_le (by decide : 2 ≤ 227) hp2_ge
    have r3 : p3 * 228 ≤ 229 * (p3 - 1) := ratio_pred_le (by decide : 2 ≤ 229) hp3_ge
    have r4 : p4 * 232 ≤ 233 * (p4 - 1) := ratio_pred_le (by decide : 2 ≤ 233) hp4_ge
    have r12 := Nat.mul_le_mul r1 r2
    have r34 := Nat.mul_le_mul r3 r4
    have r1234 := Nat.mul_le_mul r12 r34
    linarith
  have h5 : 2 * (sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      5 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
    set n := 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
    set S := sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
    have hconst : 2 * 209 * (223 * 227 * 229 * 233) ≤ 5 * 105 * (222 * 226 * 228 * 232) := by decide
    have h1 : 2 * S * (105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (222 * 226 * 228 * 232) <
        2 * (209 * n * (p1 * p2 * p3 * p4)) * (222 * 226 * 228 * 232) := by
      have := Nat.mul_lt_mul_of_pos_left hS_lt (by decide : 0 < 2)
      have := Nat.mul_lt_mul_of_pos_right this (by decide : 0 < 222 * 226 * 228 * 232)
      linarith
    have h2 : 2 * (209 * n * (p1 * p2 * p3 * p4)) * (222 * 226 * 228 * 232) ≤
        5 * n * (105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (222 * 226 * 228 * 232) := by
      calc 2 * (209 * n * (p1 * p2 * p3 * p4)) * (222 * 226 * 228 * 232)
          = (2 * 209 * n) * (p1 * p2 * p3 * p4 * (222 * 226 * 228 * 232)) := by ring
        _ ≤ (2 * 209 * n) * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (223 * 227 * 229 * 233)) :=
            Nat.mul_le_mul_left _ hrat_base
        _ = (2 * 209 * (223 * 227 * 229 * 233)) * (n * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1))) := by ring
        _ ≤ (5 * 105 * (222 * 226 * 228 * 232)) * (n * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1))) :=
            Nat.mul_le_mul_right _ hconst
        _ = 5 * n * (105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (222 * 226 * 228 * 232) := by ring
    have hlt_tot : (2 * S) * ((105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (222 * 226 * 228 * 232)) <
        (5 * n) * ((105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (222 * 226 * 228 * 232)) := by
      linarith
    exact Nat.lt_of_mul_lt_mul_right hlt_tot
  refine ⟨?_, h5⟩
  by_contra hge
  have hp1_837 : 837 ≤ p1 := Nat.le_of_not_lt hge
  have r1 : p1 * 836 ≤ 837 * (p1 - 1) := ratio_pred_le (by decide : 2 ≤ 837) hp1_837
  have r2 : p2 * 838 ≤ 839 * (p2 - 1) := ratio_pred_le (by decide : 2 ≤ 839) (by omega)
  have r3 : p3 * 840 ≤ 841 * (p3 - 1) := ratio_pred_le (by decide : 2 ≤ 841) (by omega)
  have r4 : p4 * 842 ≤ 843 * (p4 - 1) := ratio_pred_le (by decide : 2 ≤ 843) (by omega)
  have r1234 : p1 * p2 * p3 * p4 * (836 * 838 * 840 * 842) ≤
      (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (837 * 839 * 841 * 843) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul r1 r2) (Nat.mul_le_mul r3 r4)
    linarith
  set n := 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set S := sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 *
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hconst : 209 * (837 * 839 * 841 * 843) ≤ 2 * 105 * (836 * 838 * 840 * 842) := by decide
  have h1 : 2 * n * (105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (836 * 838 * 840 * 842) <
      S * (105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (836 * 838 * 840 * 842) := by
    have hfac : 0 < (105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (836 * 838 * 840 * 842) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)) (by omega)) (by omega)) (by decide)
    have := Nat.mul_lt_mul_of_pos_right hAb hfac
    linarith
  have h2 : S * (105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (836 * 838 * 840 * 842) <
      209 * n * (p1 * p2 * p3 * p4) * (836 * 838 * 840 * 842) := by
    have := Nat.mul_lt_mul_of_pos_right hS_lt (by decide : 0 < 836 * 838 * 840 * 842)
    linarith
  have h3 : 209 * n * (p1 * p2 * p3 * p4) * (836 * 838 * 840 * 842) ≤
      2 * n * (105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (836 * 838 * 840 * 842) := by
    calc 209 * n * (p1 * p2 * p3 * p4) * (836 * 838 * 840 * 842)
        = (209 * n) * (p1 * p2 * p3 * p4 * (836 * 838 * 840 * 842)) := by ring
      _ ≤ (209 * n) * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (837 * 839 * 841 * 843)) :=
          Nat.mul_le_mul_left _ r1234
      _ = (209 * (837 * 839 * 841 * 843)) * (n * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1))) := by ring
      _ ≤ (2 * 105 * (836 * 838 * 840 * 842)) * (n * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1))) :=
          Nat.mul_le_mul_right _ hconst
      _ = 2 * n * (105 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (836 * 838 * 840 * 842) := by ring
  omega

private lemma close_213_ge7 {e3 e11 e19 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (he3 : 4 ≤ e3) (he11 : 2 ≤ e11) (he19 : 1 ≤ e19)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp1_ge : 223 ≤ p1) (hp2_ge : 227 ≤ p2) (hp3_ge : 229 ≤ p3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp1_lt : p1 < 835)
    (hnlt : 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < 1000000000000000000000)
    (hAb : 2 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      ∑ d ∈ (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d)
    (h5 : 2 * (∑ d ∈ (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d) <
      5 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
    (hge7 : 7 ≤ (∑ d ∈ (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d) -
      2 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) :
    (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).Pseudoperfect := by
  set k3 := e3 - 4
  set k11 := e11 - 2
  set k19 := e19 - 1
  have hpow3 : 3 ^ e3 = 3 ^ 4 * 3 ^ k3 := by rw [← pow_add]; congr 1; omega
  have hpow11 : 11 ^ e11 = 11 ^ 2 * 11 ^ k11 := by rw [← pow_add]; congr 1; omega
  have hpow19 : 19 ^ e19 = 19 * 19 ^ k19 := by
    have : 19 ^ e19 = 19 ^ 1 * 19 ^ k19 := by rw [← pow_add]; congr 1; omega
    simpa using this
  set m0 : ℕ := 1303533
  set m1 : ℕ := m0 * 3 ^ k3
  set m2 : ℕ := m1 * 11 ^ k11
  set m3 : ℕ := m2 * 19 ^ k19
  set m4 : ℕ := m3 * p1 ^ a1
  set m5 : ℕ := m4 * p2 ^ a2
  set m6 : ℕ := m5 * p3 ^ a3
  set m7 : ℕ := m6 * p4 ^ a4
  have hn_eq : 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 = m7 := by
    simp only [m7, m6, m5, m4, m3, m2, m1, m0]
    rw [hpow3, hpow11, hpow19]
    ring
  have hp1_pos : 0 < p1 := by omega
  have hp2_pos : 0 < p2 := by omega
  have hp3_pos : 0 < p3 := by omega
  have hp4_pos : 0 < p4 := by omega
  have hm0_le_m3 : 1303533 ≤ m3 := by
    have h1 : 1 ≤ 3 ^ k3 := Nat.one_le_pow k3 3 (by decide)
    have h2 : 1 ≤ 11 ^ k11 := Nat.one_le_pow k11 11 (by decide)
    have h3 : 1 ≤ 19 ^ k19 := Nat.one_le_pow k19 19 (by decide)
    have : 1 ≤ 3 ^ k3 * 11 ^ k11 * 19 ^ k19 := Nat.mul_pos (Nat.mul_pos h1 h2) h3
    calc 1303533 = 1303533 * 1 := by ring
      _ ≤ 1303533 * (3 ^ k3 * 11 ^ k11 * 19 ^ k19) := Nat.mul_le_mul_left _ this
      _ = m3 := by simp only [m3, m2, m1, m0]; ring
  have hp2_lt : p2 < 15096 := by
    by_contra hge
    have h2 : 15096 ≤ p2 := Nat.le_of_not_lt hge
    have hp1a : 223 ≤ p1 ^ a1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
    have hp2a : 15096 ≤ p2 ^ a2 := le_trans h2 (Nat.le_self_pow (by omega) p2)
    have hp3a : 15096 ≤ p3 ^ a3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
    have hp4a : 15096 ≤ p4 ^ a4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
    have hbig : 1000000000000000000000 ≤ m7 := by
      calc 1000000000000000000000 ≤ 1303533 * 223 * 15096 * 15096 * 15096 := by decide
        _ ≤ m3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm0_le_m3 hp1a) hp2a) hp3a) hp4a
        _ = m7 := by simp only [m7, m6, m5, m4]
    rw [hn_eq] at hnlt; omega
  have hp3_lt : p3 < 123105 := by
    by_contra hge
    have h3 : 123105 ≤ p3 := Nat.le_of_not_lt hge
    have hp1a : 223 ≤ p1 ^ a1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
    have hp2a : 227 ≤ p2 ^ a2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
    have hp3a : 123105 ≤ p3 ^ a3 := le_trans h3 (Nat.le_self_pow (by omega) p3)
    have hp4a : 123105 ≤ p4 ^ a4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
    have hbig : 1000000000000000000000 ≤ m7 := by
      calc 1000000000000000000000 ≤ 1303533 * 223 * 227 * 123105 * 123105 := by decide
        _ ≤ m3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm0_le_m3 hp1a) hp2a) hp3a) hp4a
        _ = m7 := by simp only [m7, m6, m5, m4]
    rw [hn_eq] at hnlt; omega
  have hp4_lt : p4 < 66177715 := by
    by_contra hge
    have h4 : 66177715 ≤ p4 := Nat.le_of_not_lt hge
    have hp1a : 223 ≤ p1 ^ a1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
    have hp2a : 227 ≤ p2 ^ a2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
    have hp3a : 229 ≤ p3 ^ a3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
    have hp4a : 66177715 ≤ p4 ^ a4 := le_trans h4 (Nat.le_self_pow (by omega) p4)
    have hbig : 1000000000000000000000 ≤ m7 := by
      calc 1000000000000000000000 ≤ 1303533 * 223 * 227 * 229 * 66177715 := by decide
        _ ≤ m3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm0_le_m3 hp1a) hp2a) hp3a) hp4a
        _ = m7 := by simp only [m7, m6, m5, m4]
    rw [hn_eq] at hnlt; omega
  set U0 : ℕ := 1271340
  set U1 : ℕ := U0 * 3 ^ k3
  set U2 : ℕ := U1 * 11 ^ k11
  set U3 : ℕ := U2 * 19 ^ k19
  set U4 : ℕ := U3 * p1 ^ a1
  set U5 : ℕ := U4 * p2 ^ a2
  set U6 : ℕ := U5 * p3 ^ a3
  set U7 : ℕ := U6 * p4 ^ a4
  have hcov1 : ∀ t, 7 ≤ t → t ≤ U1 → ∃ T ⊆ m1.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_coprime_seed_pow (by decide) (by decide) (by decide : 1463 ∣ m0) (by decide : ¬ 3 ∣ 1463)
      (by decide) cov_seed1463 cov_M0 k3
  have hm1_pos : 0 < m1 := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hU0_le_U1 : 1271340 ≤ U1 := Nat.le_mul_of_pos_right U0 (Nat.pow_pos (by decide))
  have hcov2 : ∀ t, 7 ≤ t → t ≤ U2 → ∃ T ⊆ m2.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_coprime_seed_pow hm1_pos (by decide) (dvd_trans (by decide : 10773 ∣ m0) ⟨3 ^ k3, rfl⟩)
      (by decide : ¬ 11 ∣ 10773) (by omega) cov_seed10773 hcov1 k11
  have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (Nat.pow_pos (by decide))
  have hU1_le_U2 : U1 ≤ U2 := Nat.le_mul_of_pos_right U1 (Nat.pow_pos (by decide))
  have hcov3 : ∀ t, 7 ≤ t → t ≤ U3 → ∃ T ⊆ m3.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_coprime_seed_pow hm2_pos (by decide)
      (dvd_trans (by decide : 68607 ∣ m0) (dvd_trans ⟨3 ^ k3, rfl⟩ ⟨11 ^ k11, rfl⟩))
      (by decide : ¬ 19 ∣ 68607) (by omega) cov_seed68607 hcov2 k19
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (Nat.pow_pos (by decide))
  have hU2_le_U3 : U2 ≤ U3 := Nat.le_mul_of_pos_right U2 (Nat.pow_pos (by decide))
  have hnd_p : ∀ q : ℕ, q.Prime → 223 ≤ q → ¬ q ∣ m3 := by
    intro q hq hq223 hd
    have hq_not_m0 : ¬ q ∣ 1303533 := by
      intro hd0
      have hle : q ≤ 19 := by
        have hm0_fac : 1303533 = 3 ^ 4 * 7 * 11 ^ 2 * 19 := by decide
        rw [hm0_fac] at hd0
        rcases hq.dvd_mul.mp hd0 with h1 | h19
        · rcases hq.dvd_mul.mp h1 with h2 | h11
          · rcases hq.dvd_mul.mp h2 with h3 | h7
            · have := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h3)
              rcases this with hq1 | rfl <;> omega
            · have := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp h7
              rcases this with hq1 | rfl <;> omega
          · have := (Nat.dvd_prime (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow h11)
            rcases this with hq1 | rfl <;> omega
        · have := (Nat.dvd_prime (by decide : Nat.Prime 19)).mp h19
          rcases this with hq1 | rfl <;> omega
      omega
    have hd_fac : q ∣ m0 * 3 ^ k3 * 11 ^ k11 * 19 ^ k19 := hd
    rcases hq.dvd_mul.mp hd_fac with h1 | h19
    · rcases hq.dvd_mul.mp h1 with h2 | h11
      · rcases hq.dvd_mul.mp h2 with h0 | h3
        · exact hq_not_m0 h0
        · have := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h3)
          rcases this with hq1 | rfl <;> omega
      · have := (Nat.dvd_prime (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow h11)
        rcases this with hq1 | rfl <;> omega
    · have := (Nat.dvd_prime (by decide : Nat.Prime 19)).mp (hq.dvd_of_dvd_pow h19)
      rcases this with hq1 | rfl <;> omega
  have hnd1 : ¬ p1 ∣ m3 := hnd_p p1 hp1 hp1_ge
  have hcov4 : ∀ t, 7 ≤ t → t ≤ U4 → ∃ T ⊆ m4.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_coprime_seed_pow hm3_pos (by omega) (dvd_refl m3) hnd1 (by omega)
      (fun t ht1 ht2 => hcov3 t ht1 (by omega)) hcov3 a1
  have hm4_pos : 0 < m4 := Nat.mul_pos hm3_pos (Nat.pow_pos hp1_pos)
  have hU4_ge : 1271340 * 223 ≤ U4 := by
    have : 223 ≤ p1 ^ a1 := le_trans hp1_ge (Nat.le_self_pow (by omega) p1)
    exact Nat.mul_le_mul (by omega) this
  have hnd2 : ¬ p2 ∣ m4 := by
    intro hd
    rcases hp2.dvd_mul.mp hd with hm | hp1d
    · exact hnd_p p2 hp2 (by omega) hm
    · have := (Nat.dvd_prime hp1).mp (hp2.dvd_of_dvd_pow hp1d)
      rcases this with h21 | h2e <;> omega
  have hcov5 : ∀ t, 7 ≤ t → t ≤ U5 → ∃ T ⊆ m5.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_coprime_seed_pow hm4_pos (by omega) (dvd_refl m4) hnd2 (by omega)
      (fun t ht1 ht2 => hcov4 t ht1 (by omega)) hcov4 a2
  have hm5_pos : 0 < m5 := Nat.mul_pos hm4_pos (Nat.pow_pos hp2_pos)
  have hU5_ge : 1271340 * 223 * 227 ≤ U5 := by
    have : 227 ≤ p2 ^ a2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
    exact Nat.mul_le_mul hU4_ge this
  have hnd3 : ¬ p3 ∣ m5 := by
    intro hd
    rcases hp3.dvd_mul.mp hd with hm | hp2d
    · rcases hp3.dvd_mul.mp hm with hm' | hp1d
      · exact hnd_p p3 hp3 (by omega) hm'
      · have := (Nat.dvd_prime hp1).mp (hp3.dvd_of_dvd_pow hp1d)
        rcases this with h31 | h3e <;> omega
    · have := (Nat.dvd_prime hp2).mp (hp3.dvd_of_dvd_pow hp2d)
      rcases this with h31 | h3e <;> omega
  have hcov6 : ∀ t, 7 ≤ t → t ≤ U6 → ∃ T ⊆ m6.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_coprime_seed_pow hm5_pos (by omega) (dvd_refl m5) hnd3 (by omega)
      (fun t ht1 ht2 => hcov5 t ht1 (by omega)) hcov5 a3
  have hm6_pos : 0 < m6 := Nat.mul_pos hm5_pos (Nat.pow_pos hp3_pos)
  have hU6_ge : 1271340 * 223 * 227 * 229 ≤ U6 := by
    have : 229 ≤ p3 ^ a3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
    exact Nat.mul_le_mul hU5_ge this
  have hnd4 : ¬ p4 ∣ m6 := by
    intro hd
    rcases hp4.dvd_mul.mp hd with hm | hp3d
    · rcases hp4.dvd_mul.mp hm with hm' | hp2d
      · rcases hp4.dvd_mul.mp hm' with hm'' | hp1d
        · exact hnd_p p4 hp4 (by omega) hm''
        · have := (Nat.dvd_prime hp1).mp (hp4.dvd_of_dvd_pow hp1d)
          rcases this with h41 | h4e <;> omega
      · have := (Nat.dvd_prime hp2).mp (hp4.dvd_of_dvd_pow hp2d)
        rcases this with h41 | h4e <;> omega
    · have := (Nat.dvd_prime hp3).mp (hp4.dvd_of_dvd_pow hp3d)
      rcases this with h41 | h4e <;> omega
  have hcov7 : ∀ t, 7 ≤ t → t ≤ U7 → ∃ T ⊆ m7.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_coprime_seed_pow hm6_pos (by omega) (dvd_refl m6) hnd4 (by omega)
      (fun t ht1 ht2 => hcov6 t ht1 (by omega)) hcov6 a4
  have hm7_pos : 0 < m7 := Nat.mul_pos hm6_pos (Nat.pow_pos hp4_pos)
  have hU7_ge : m7 ≤ 2 * U7 := by
    have hmul : 1303533 ≤ 2 * 1271340 := by decide
    have := Nat.mul_le_mul_right (3 ^ k3 * 11 ^ k11 * 19 ^ k19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) hmul
    calc m7 = 1303533 * (3 ^ k3 * 11 ^ k11 * 19 ^ k19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
            simp only [m7, m6, m5, m4, m3, m2, m1, m0]; ring
      _ ≤ 2 * 1271340 * (3 ^ k3 * 11 ^ k11 * 19 ^ k19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := this
      _ = 2 * U7 := by simp only [U7, U6, U5, U4, U3, U2, U1, U0]; ring
  rw [hn_eq] at hAb h5 hge7 ⊢
  obtain ⟨T, hT, hTsum⟩ := hcov7 ((∑ d ∈ m7.divisors, d) - 2 * m7) hge7 (by omega)
  exact pseudoperfect_of_complement hm7_pos hAb hT hTsum

private lemma close_213_sqfree_delta6 {e3 e11 e19 p1 p2 p3 p4 : ℕ}
    (he3_mem : e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 10 ∨ e3 = 12 ∨ e3 = 13)
    (he11_mem : e11 = 3 ∨ e11 = 4 ∨ e11 = 6)
    (he19_mem : e19 = 1 ∨ e19 = 2 ∨ e19 = 3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3)
    (h1 : 223 ≤ p1) (h2 : 227 ≤ p2) (h3 : 229 ≤ p3) (h4 : 233 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp1_lt : p1 < 835) (hp2_lt : p2 < 3264) (hp3_lt : p3 < 12373)
    (hnlt : 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2 * p3 * p4 < 1000000000000000000000)
    (hsig : sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
      2 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2 * p3 * p4) + 6)
    (hdef2 : sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 * (p1 + 1) * (p2 + 1) <
      2 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2))
    (hdef3 : sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 * (p1 + 1) * (p2 + 1) * (p3 + 1) <
      2 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2 * p3)) : False := by
  have hTmin : 223 * 227 * 229 * 233 ≤ p1 * p2 * p3 * p4 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
  have hB_lt : ∀ B : ℕ, B * (223 * 227 * 229 * 233) ≥ 1000000000000000000000 →
      B * p1 * p2 * p3 * p4 < 1000000000000000000000 → False := by
    intro B hge hlt
    have : B * (223 * 227 * 229 * 233) ≤ B * (p1 * p2 * p3 * p4) := Nat.mul_le_mul_left B hTmin
    have : B * (p1 * p2 * p3 * p4) = B * p1 * p2 * p3 * p4 := by ring
    omega
  have hnot9_B : ∀ B sB : ℕ, 9 ∣ B → 9 ∣ sB →
      sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (B * p1 * p2 * p3 * p4) + 6 → False := by
    intro B sB hB9 hsB9 hEq
    rcases hB9 with ⟨kb, rfl⟩; rcases hsB9 with ⟨ks, rfl⟩
    have hL : 9 * ks * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) =
        9 * (ks * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) := by ring
    have hR : 2 * (9 * kb * p1 * p2 * p3 * p4) + 6 = 9 * (2 * kb * p1 * p2 * p3 * p4) + 6 := by ring
    rw [hL, hR] at hEq; omega
  have hv3_1_rem1 : ∀ B sB : ℕ, 9 ∣ B → 3 ∣ sB → ¬ 9 ∣ sB → (sB / 3) % 3 = 1 →
      sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = 2 * (B * p1 * p2 * p3 * p4) + 6 → False := by
    intro B sB hB9 hsB3 hsB9 hrem1 hEq
    have hmod9 : (sB * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 9 = 6 := by
      rw [hEq]; rcases hB9 with ⟨k, rfl⟩
      have : 2 * (9 * k * p1 * p2 * p3 * p4) + 6 = 9 * (2 * k * p1 * p2 * p3 * p4) + 6 := by ring
      rw [this]; omega
    have h2 := (mod9_of_v3_1_all1 hsB3 hsB9 hp1 hp2 hp3 hp4 h1 h2 h3 h4 hmod9).1
    omega
  rcases he11_mem with rfl | rfl | rfl
  · rcases he19_mem with rfl | rfl | rfl
    · rcases he3_mem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact elim_v3_1_chunked (by decide) (by decide) hp1 hp2 hp3 hp4 ho1 ho2 ho3 h1 h2 h3 h4 hp12 hp23 hp34 hp1_lt hp2_lt hp3_lt hnlt hsig (by decide) hdef2 hdef3 shard_6_3_1
      · exact elim_v3_1_chunked (by decide) (by decide) hp1 hp2 hp3 hp4 ho1 ho2 ho3 h1 h2 h3 h4 hp12 hp23 hp34 hp1_lt hp2_lt hp3_lt hnlt hsig (by decide) hdef2 hdef3 shard_7_3_1
      · exact elim_v3_1_chunked (by decide) (by decide) hp1 hp2 hp3 hp4 ho1 ho2 ho3 h1 h2 h3 h4 hp12 hp23 hp34 hp1_lt hp2_lt hp3_lt hnlt hsig (by decide) hdef2 hdef3 shard_8_3_1
      · exact elim_v3_1_chunked (by decide) (by decide) hp1 hp2 hp3 hp4 ho1 ho2 ho3 h1 h2 h3 h4 hp12 hp23 hp34 hp1_lt hp2_lt hp3_lt hnlt hsig (by decide) hdef2 hdef3 shard_10_3_1
      · exact elim_v3_1_direct (by decide) (by decide) hp1 hp2 hp3 hp4 ho1 ho2 ho3 h1 h2 h3 h4 hp12 hp23 hp34 hp1_lt hp2_lt hp3_lt hnlt hsig (by decide) hdef2 hdef3 shard_12_3_1
      · exact elim_v3_1_direct (by decide) (by decide) hp1 hp2 hp3 hp4 ho1 ho2 ho3 h1 h2 h3 h4 hp12 hp23 hp34 hp1_lt hp2_lt hp3_lt hnlt hsig (by decide) hdef2 hdef3 shard_13_3_1
    · rcases he3_mem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnot9_B _ _ (by decide) (by decide) hsig
      · exact hnot9_B _ _ (by decide) (by decide) hsig
      · exact hnot9_B _ _ (by decide) (by decide) hsig
      · exact hnot9_B _ _ (by decide) (by decide) hsig
      · exact hB_lt _ (by decide) hnlt
      · exact hB_lt _ (by decide) hnlt
    · rcases he3_mem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hv3_1_rem1 _ _ (by decide) (by decide) (by decide) (by decide) hsig
      · exact hv3_1_rem1 _ _ (by decide) (by decide) (by decide) (by decide) hsig
      · exact hB_lt _ (by decide) hnlt
      · exact hB_lt _ (by decide) hnlt
      · exact hB_lt _ (by decide) hnlt
      · exact hB_lt _ (by decide) hnlt
  · rcases he19_mem with rfl | rfl | rfl
    · rcases he3_mem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact elim_v3_0_chunked (by decide) hp1 hp2 hp3 hp4 ho1 ho2 ho3 h1 h2 h3 h4 hp12 hp23 hp34 hp1_lt hp2_lt hp3_lt hnlt hsig (by decide) hdef2 hdef3 shard_6_4_1_p1 shard_6_4_1_p2 shard_6_4_1_p3 shard_6_4_1_p4
      · exact elim_v3_0_chunked (by decide) hp1 hp2 hp3 hp4 ho1 ho2 ho3 h1 h2 h3 h4 hp12 hp23 hp34 hp1_lt hp2_lt hp3_lt hnlt hsig (by decide) hdef2 hdef3 shard_7_4_1_p1 shard_7_4_1_p2 shard_7_4_1_p3 shard_7_4_1_p4
      · exact elim_v3_0_mixed (by decide) hp1 hp2 hp3 hp4 ho1 ho2 ho3 h1 h2 h3 h4 hp12 hp23 hp34 hp1_lt hp2_lt hp3_lt hnlt hsig (by decide) hdef2 hdef3 shard_8_4_1_p1 shard_8_4_1_p2 shard_8_4_1_p3 shard_8_4_1_p4
      · exact elim_v3_0_direct (by decide) hp1 hp2 hp3 hp4 ho1 ho2 ho3 h1 h2 h3 h4 hp12 hp23 hp34 hp1_lt hp2_lt hp3_lt hnlt hsig (by decide) hdef2 hdef3 shard_10_4_1_p1 shard_10_4_1_p2 shard_10_4_1_p3 shard_10_4_1_p4
      · exact hB_lt _ (by decide) hnlt
      · exact hB_lt _ (by decide) hnlt
    · rcases he3_mem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact elim_v3_1_direct (by decide) (by decide) hp1 hp2 hp3 hp4 ho1 ho2 ho3 h1 h2 h3 h4 hp12 hp23 hp34 hp1_lt hp2_lt hp3_lt hnlt hsig (by decide) hdef2 hdef3 shard_6_4_2
      · exact elim_v3_1_direct (by decide) (by decide) hp1 hp2 hp3 hp4 ho1 ho2 ho3 h1 h2 h3 h4 hp12 hp23 hp34 hp1_lt hp2_lt hp3_lt hnlt hsig (by decide) hdef2 hdef3 shard_7_4_2
      · exact elim_v3_1_direct (by decide) (by decide) hp1 hp2 hp3 hp4 ho1 ho2 ho3 h1 h2 h3 h4 hp12 hp23 hp34 hp1_lt hp2_lt hp3_lt hnlt hsig (by decide) hdef2 hdef3 shard_8_4_2
      · exact hB_lt _ (by decide) hnlt
      · exact hB_lt _ (by decide) hnlt
      · exact hB_lt _ (by decide) hnlt
    · rcases he3_mem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hB_lt _ (by decide) hnlt
      · exact hB_lt _ (by decide) hnlt
      · exact hB_lt _ (by decide) hnlt
      · exact hB_lt _ (by decide) hnlt
      · exact hB_lt _ (by decide) hnlt
      · exact hB_lt _ (by decide) hnlt
  · rcases he19_mem with rfl | rfl | rfl
    · rcases he3_mem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact elim_v3_0_direct (by decide) hp1 hp2 hp3 hp4 ho1 ho2 ho3 h1 h2 h3 h4 hp12 hp23 hp34 hp1_lt hp2_lt hp3_lt hnlt hsig (by decide) hdef2 hdef3 shard_6_6_1_p1 shard_6_6_1_p2 shard_6_6_1_p3 shard_6_6_1_p4
      · exact hB_lt _ (by decide) hnlt
      · exact hB_lt _ (by decide) hnlt
      · exact hB_lt _ (by decide) hnlt
      · exact hB_lt _ (by decide) hnlt
      · exact hB_lt _ (by decide) hnlt
    · rcases he3_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hB_lt _ (by decide) hnlt
    · rcases he3_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hB_lt _ (by decide) hnlt

private lemma close_213_lt7_raised {e3 e11 e19 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (he3_6 : 6 ≤ e3) (he11_3 : 3 ≤ e11) (he19 : 1 ≤ e19) (he11_mem : e11 = 3 ∨ e11 = 4 ∨ e11 = 6)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hsum5 : a1 + a2 + a3 + a4 = 5)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3) (ho4 : Odd p4)
    (h1 : 223 ≤ p1) (h2 : 227 ≤ p2) (h3 : 229 ≤ p3) (h4 : 233 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hnlt : 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < 1000000000000000000000)
    (hD_cases : sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
      2 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 2 ∨
      sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
      2 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 6) : False := by
  set n := 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set S := sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 *
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hpow_ex : ∀ p a b : ℕ, 1 ≤ a → 223 ≤ p → b ≤ p → 223 ^ (a - 1) * b ≤ p ^ a := by
    intro p a b ha hp hb
    have hsplit : p ^ a = p ^ (a - 1) * p := by rw [← pow_succ]; congr 1; omega
    rw [hsplit]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) hb
  have htail_223 : 223 * (223 * 227 * 229 * 233) ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    have r1 := hpow_ex p1 a1 223 ha1 h1 h1
    have r2 := hpow_ex p2 a2 227 ha2 (by omega) h2
    have r3 := hpow_ex p3 a3 229 ha3 (by omega) h3
    have r4 := hpow_ex p4 a4 233 ha4 (by omega) h4
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3) r4
    have h1sum : (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) = 1 := by omega
    have hpow_eq : 223 ^ (a1 - 1) * 223 * (223 ^ (a2 - 1) * 227) * (223 ^ (a3 - 1) * 229) * (223 ^ (a4 - 1) * 233) =
        223 ^ ((a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1)) * (223 * 227 * 229 * 233) := by
      simp only [pow_add]; ring
    rw [hpow_eq, h1sum, pow_one] at hmul
    exact hmul
  have he19_1 : e19 = 1 := by
    by_contra hne
    have h2' : 2 ≤ e19 := by omega
    have hbig : 1000000000000000000000 ≤ n := by
      have h1' : 3 ^ 6 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3_6
      have h2'' : 11 ^ 3 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) he11_3
      have h3' : 19 ^ 2 ≤ 19 ^ e19 := Nat.pow_le_pow_right (by decide) h2'
      have hB : 3 ^ 6 * 7 * 11 ^ 3 * 19 ^ 2 ≤ 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h1') h2'') h3'
      calc 1000000000000000000000 ≤ (3 ^ 6 * 7 * 11 ^ 3 * 19 ^ 2) * (223 * (223 * 227 * 229 * 233)) := by decide
        _ ≤ (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul hB htail_223
        _ = n := by simp only [n]; ring
    omega
  have he11_34 : e11 = 3 ∨ e11 = 4 := by
    rcases he11_mem with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      have hbig : 1000000000000000000000 ≤ n := by
        have h1' : 3 ^ 6 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3_6
        have hB : 3 ^ 6 * 7 * 11 ^ 6 * 19 ≤ 3 ^ e3 * 7 * 11 ^ 6 * 19 ^ e19 := by
          rw [he19_1, pow_one]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 7 h1'))
        calc 1000000000000000000000 ≤ (3 ^ 6 * 7 * 11 ^ 6 * 19) * (223 * (223 * 227 * 229 * 233)) := by decide
          _ ≤ (3 ^ e3 * 7 * 11 ^ 6 * 19 ^ e19) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul hB htail_223
          _ = n := by simp only [n]; ring
      omega
  subst he19_1
  have h4cases : (a1 = 2 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1) ∨
      (a1 = 1 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 1) ∨
      (a1 = 1 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 1) ∨
      (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 2) := by omega
  rcases he11_34 with rfl | rfl
  · have h3S : 3 ∣ S := by
      have h3_11 : 3 ∣ sigmaPE 11 3 := by decide
      rcases h3_11 with ⟨c, hc⟩
      exact ⟨sigmaPE 3 e3 * 8 * c * sigmaPE 19 1 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4,
        by simp only [S]; rw [hc]; ring⟩
    have h3n : 3 ∣ n := by
      have : 3 ∣ 3 ^ e3 := dvd_pow_self 3 (by omega)
      rcases this with ⟨c, hc⟩
      exact ⟨c * 7 * 11 ^ 3 * 19 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by simp only [n]; rw [hc]; ring⟩
    have hD6 : S = 2 * n + 6 := by
      rcases hD_cases with hD2 | hD6
      · rcases h3S with ⟨a, ha⟩; rcases h3n with ⟨b, hb⟩; omega
      · exact hD6
    have h9n : 9 ∣ n := by
      have : 9 ∣ 3 ^ e3 := dvd_trans (by decide : 9 ∣ 3 ^ 6) (Nat.pow_dvd_pow 3 he3_6)
      rcases this with ⟨c, hc⟩
      exact ⟨c * 7 * 11 ^ 3 * 19 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by simp only [n]; rw [hc]; ring⟩
    have hS_mod9 : S % 9 = 6 := by
      rw [hD6]; rcases h9n with ⟨k, hk⟩; rw [hk]; omega
    set sB := sigmaPE 3 e3 * 8 * sigmaPE 11 3 * sigmaPE 19 1
    have hsB3 : 3 ∣ sB := by
      have h3_11 : 3 ∣ sigmaPE 11 3 := by decide
      rcases h3_11 with ⟨c, hc⟩
      exact ⟨sigmaPE 3 e3 * 8 * c * sigmaPE 19 1, by simp only [sB]; rw [hc]; ring⟩
    have hsB_div : (sB / 3) % 3 = 2 := by
      have h11_eq : sigmaPE 11 3 = 3 * 488 := by decide
      have h19_eq : sigmaPE 19 1 = 20 := by decide
      have hsB_eq : sB = 3 * (sigmaPE 3 e3 * 8 * 488 * 20) := by
        simp only [sB, h11_eq, h19_eq]; ring
      have hdiv : sB / 3 = sigmaPE 3 e3 * 8 * 488 * 20 := by rw [hsB_eq]; omega
      rw [hdiv]
      have h3m := sigmaPE_3_mod3 e3
      have hcalc : (sigmaPE 3 e3 * 8 * 488 * 20) % 3 =
          ((((sigmaPE 3 e3 % 3) * (8 % 3)) % 3 * (488 % 3)) % 3 * (20 % 3)) % 3 := by
        simp [Nat.mul_mod]
      rw [hcalc, h3m]
    have hsB9 : ¬ 9 ∣ sB := by
      intro h9; rcases h9 with ⟨k, hk⟩
      have : (9 * k / 3) % 3 = 0 := by omega
      rw [← hk] at this; omega
    rcases h4cases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hS_eq : S = sB * (1 + p1 + p1 * p1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
        simp only [S, sB, sigmaPE_1, sigmaPE_2]
      rw [hS_eq] at hS_mod9
      exact mod9_single_sq_contra hsB3 hsB9 hsB_div hp1 hp2 hp3 hp4 (by omega) (by omega) (by omega) (by omega) hS_mod9
    · have hS_eq : S = sB * (1 + p2 + p2 * p2) * (p1 + 1) * (p3 + 1) * (p4 + 1) := by
        simp only [S, sB, sigmaPE_1, sigmaPE_2]; ring
      rw [hS_eq] at hS_mod9
      exact mod9_single_sq_contra hsB3 hsB9 hsB_div hp2 hp1 hp3 hp4 (by omega) (by omega) (by omega) (by omega) hS_mod9
    · have hS_eq : S = sB * (1 + p3 + p3 * p3) * (p1 + 1) * (p2 + 1) * (p4 + 1) := by
        simp only [S, sB, sigmaPE_1, sigmaPE_2]; ring
      rw [hS_eq] at hS_mod9
      exact mod9_single_sq_contra hsB3 hsB9 hsB_div hp3 hp1 hp2 hp4 (by omega) (by omega) (by omega) (by omega) hS_mod9
    · have hS_eq : S = sB * (1 + p4 + p4 * p4) * (p1 + 1) * (p2 + 1) * (p3 + 1) := by
        simp only [S, sB, sigmaPE_1, sigmaPE_2]; ring
      rw [hS_eq] at hS_mod9
      exact mod9_single_sq_contra hsB3 hsB9 hsB_div hp4 hp1 hp2 hp3 (by omega) (by omega) (by omega) (by omega) hS_mod9
  · have he3_eq6 : e3 = 6 := by
      by_contra hne
      have h7 : 7 ≤ e3 := by omega
      have hbig : 1000000000000000000000 ≤ n := by
        have h1' : 3 ^ 7 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) h7
        have hB : 3 ^ 7 * 7 * 11 ^ 4 * 19 ≤ 3 ^ e3 * 7 * 11 ^ 4 * 19 ^ 1 := by
          rw [pow_one]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 7 h1'))
        calc 1000000000000000000000 ≤ (3 ^ 7 * 7 * 11 ^ 4 * 19) * (223 * (223 * 227 * 229 * 233)) := by decide
          _ ≤ (3 ^ e3 * 7 * 11 ^ 4 * 19 ^ 1) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul hB htail_223
          _ = n := by simp only [n]; ring
      omega
    subst he3_eq6
    have hp4_lt273 : p4 < 273 := by
      by_contra hge
      have h273 : 273 ≤ p4 := Nat.le_of_not_lt hge
      have htail_big : 223 * (223 * 227 * 229 * 273) ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        have r1 := hpow_ex p1 a1 223 ha1 h1 h1
        have r2 := hpow_ex p2 a2 227 ha2 (by omega) h2
        have r3 := hpow_ex p3 a3 229 ha3 (by omega) h3
        have r4 := hpow_ex p4 a4 273 ha4 (by omega) h273
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3) r4
        have h1sum : (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) = 1 := by omega
        have hpow_eq : 223 ^ (a1 - 1) * 223 * (223 ^ (a2 - 1) * 227) * (223 ^ (a3 - 1) * 229) * (223 ^ (a4 - 1) * 273) =
            223 ^ ((a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1)) * (223 * 227 * 229 * 273) := by
          simp only [pow_add]; ring
        rw [hpow_eq, h1sum, pow_one] at hmul
        exact hmul
      have hbig : 1000000000000000000000 ≤ n := by
        calc 1000000000000000000000 ≤ 1419547437 * (223 * (223 * 227 * 229 * 273)) := by decide
          _ ≤ 1419547437 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left _ htail_big
          _ = n := by simp only [n]; ring
      omega
    have hm1 := mem_sqPrimes271_of_prime hp1 ho1 h1 (by omega)
    have hm2 := mem_sqPrimes271_of_prime hp2 ho2 (by omega) (by omega)
    have hm3 := mem_sqPrimes271_of_prime hp3 ho3 (by omega) (by omega)
    have hm4 := mem_sqPrimes271_of_prime hp4 ho4 (by omega) hp4_lt273
    have hok := sq641_ok hm1 hm2 hm3 hm4 (by omega) (by omega) (by omega)
    simp only [checkSqTuple, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq] at hok
    have hsB_eq : sigmaPE 3 6 * 8 * sigmaPE 11 4 * (19 + 1) = 2816442400 := by decide
    have hne_beq : ∀ {a b : ℕ}, Nat.beq a b = false → a ≠ b := by
      intro a b h heq; subst heq; simp at h
    rcases h4cases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have hn_e : n = 1419547437 * (p1 * p1) * p2 * p3 * p4 := by
        simp only [n, pow_one, sq]; ring
      have hS_e : S = 2816442400 * (1 + p1 + p1 * p1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
        simp only [S, sigmaPE_1, sigmaPE_2]; rw [hsB_eq]
      rcases hok.1.1.1 with hge | ⟨hne2, hne6⟩
      · rw [hn_e] at hnlt; omega
      · rw [hn_e, hS_e] at hD_cases; rcases hD_cases with h2e | h6e <;> [exact hne_beq hne2 h2e; exact hne_beq hne6 h6e]
    · have hn_e : n = 1419547437 * p1 * (p2 * p2) * p3 * p4 := by
        simp only [n, pow_one, sq]; ring
      have hS_e : S = 2816442400 * (p1 + 1) * (1 + p2 + p2 * p2) * (p3 + 1) * (p4 + 1) := by
        simp only [S, sigmaPE_1, sigmaPE_2]; rw [hsB_eq]
      rcases hok.1.1.2 with hge | ⟨hne2, hne6⟩
      · rw [hn_e] at hnlt; omega
      · rw [hn_e, hS_e] at hD_cases; rcases hD_cases with h2e | h6e <;> [exact hne_beq hne2 h2e; exact hne_beq hne6 h6e]
    · have hn_e : n = 1419547437 * p1 * p2 * (p3 * p3) * p4 := by
        simp only [n, pow_one, sq]; ring
      have hS_e : S = 2816442400 * (p1 + 1) * (p2 + 1) * (1 + p3 + p3 * p3) * (p4 + 1) := by
        simp only [S, sigmaPE_1, sigmaPE_2]; rw [hsB_eq]
      rcases hok.1.2 with hge | ⟨hne2, hne6⟩
      · rw [hn_e] at hnlt; omega
      · rw [hn_e, hS_e] at hD_cases; rcases hD_cases with h2e | h6e <;> [exact hne_beq hne2 h2e; exact hne_beq hne6 h6e]
    · have hn_e : n = 1419547437 * p1 * p2 * p3 * (p4 * p4) := by
        simp only [n, pow_one, sq]; ring
      have hS_e : S = 2816442400 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (1 + p4 + p4 * p4) := by
        simp only [S, sigmaPE_1, sigmaPE_2]; rw [hsB_eq]
      rcases hok.2 with hge | ⟨hne2, hne6⟩
      · rw [hn_e] at hnlt; omega
      · rw [hn_e, hS_e] at hD_cases; rcases hD_cases with h2e | h6e <;> [exact hne_beq hne2 h2e; exact hne_beq hne6 h6e]

private lemma sum_divisors_lt_of_deficient {m : ℕ} (hm_pos : 0 < m) (hdef : m.Deficient) :
    ∑ d ∈ m.divisors, d < 2 * m := by
  unfold Nat.Deficient at hdef
  have hsplit : ∑ d ∈ m.divisors, d = (∑ d ∈ m.properDivisors, d) + m := by
    have h1 : ∑ d ∈ m.divisors, d = ∑ d ∈ insert m m.properDivisors, d := by
      rw [Nat.insert_self_properDivisors hm_pos.ne']
    rw [h1, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  omega

private lemma close_213_lt7 {e3 e11 e19 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (he3 : 4 ≤ e3) (he11 : 2 ≤ e11) (he19 : 1 ≤ e19)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3) (ho4 : Odd p4)
    (h1 : 223 ≤ p1) (h2 : 227 ≤ p2) (h3 : 229 ≤ p3) (h4 : 233 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp1_lt : p1 < 835)
    (hnlt : 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < 1000000000000000000000)
    (hAb : 2 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hlt7 : sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
      2 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) < 7)
    (hdef : ∀ d ∈ (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors,
      d.Deficient) : False := by
  set n := 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set S := sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 *
    sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hodd_n : Odd n := by
    have ho3p : Odd (3 ^ e3) := (by decide : Odd 3).pow
    have ho7 : Odd 7 := by decide
    have ho11p : Odd (11 ^ e11) := (by decide : Odd 11).pow
    have ho19p : Odd (19 ^ e19) := (by decide : Odd 19).pow
    exact ((((((ho3p.mul ho7).mul ho11p).mul ho19p).mul ho1.pow).mul ho2.pow).mul ho3.pow).mul ho4.pow
  have h4S : 4 ∣ S := by
    refine ⟨sigmaPE 3 e3 * 2 * sigmaPE 11 e11 * sigmaPE 19 e19 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, ?_⟩
    simp only [S]; ring
  have hD_cases : S = 2 * n + 2 ∨ S = 2 * n + 6 := by
    rcases hodd_n with ⟨k, hk⟩
    rcases h4S with ⟨j, hj⟩
    omega
  have hnot7S : ¬ 7 ∣ S := by
    intro h7S
    have h7n : 7 ∣ n := ⟨3 ^ e3 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by simp only [n]; ring⟩
    rcases h7S with ⟨a, ha⟩; rcases h7n with ⟨b, hb⟩; omega
  have hnot11S : ¬ 11 ∣ S := by
    intro h11S
    have h11n : 11 ∣ n := by
      have : 11 ∣ 11 ^ e11 := dvd_pow_self 11 (by omega)
      rcases this with ⟨c, hc⟩
      refine ⟨3 ^ e3 * 7 * c * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, ?_⟩
      simp only [n]; rw [hc]; ring
    rcases h11S with ⟨a, ha⟩; rcases h11n with ⟨b, hb⟩; omega
  have hnot9S : ¬ 9 ∣ S := by
    intro h9S
    have h9n : 9 ∣ n := by
      have h34 : 3 ^ 4 ∣ 3 ^ e3 := Nat.pow_dvd_pow 3 he3
      have h93 : 9 ∣ 3 ^ e3 := dvd_trans (by decide : 9 ∣ 3 ^ 4) h34
      rcases h93 with ⟨c, hc⟩
      refine ⟨c * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, ?_⟩
      simp only [n]; rw [hc]; ring
    rcases h9S with ⟨a, ha⟩; rcases h9n with ⟨b, hb⟩; omega
  have hnot7_e3 : ¬ 7 ∣ sigmaPE 3 e3 := fun hd => hnot7S (by
    rcases hd with ⟨c, hc⟩
    exact ⟨c * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4,
      by simp only [S]; rw [hc]; ring⟩)
  have hnot11_e3 : ¬ 11 ∣ sigmaPE 3 e3 := fun hd => hnot11S (by
    rcases hd with ⟨c, hc⟩
    exact ⟨c * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4,
      by simp only [S]; rw [hc]; ring⟩)
  have hnot7_e11 : ¬ 7 ∣ sigmaPE 11 e11 := fun hd => hnot7S (by
    rcases hd with ⟨c, hc⟩
    exact ⟨sigmaPE 3 e3 * 8 * c * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4,
      by simp only [S]; rw [hc]; ring⟩)
  have he3_ne4 : e3 ≠ 4 := fun h => hnot11_e3 (by subst h; decide)
  have he3_ne5 : e3 ≠ 5 := fun h => hnot7_e3 (by subst h; decide)
  have he3_ne9 : e3 ≠ 9 := fun h => hnot11_e3 (by subst h; decide)
  have he3_ne11 : e3 ≠ 11 := fun h => hnot7_e3 (by subst h; decide)
  have he11_ne2 : e11 ≠ 2 := fun h => hnot7_e11 (by subst h; decide)
  have he11_ne5 : e11 ≠ 5 := fun h => hnot7_e11 (by subst h; decide)
  have he3_6 : 6 ≤ e3 := by omega
  have he11_3 : 3 ≤ e11 := by omega
  have hp1_a1 : 223 ≤ p1 ^ a1 := le_trans h1 (Nat.le_self_pow (by omega) p1)
  have hp2_a2 : 227 ≤ p2 ^ a2 := le_trans h2 (Nat.le_self_pow (by omega) p2)
  have hp3_a3 : 229 ≤ p3 ^ a3 := le_trans h3 (Nat.le_self_pow (by omega) p3)
  have hp4_a4 : 233 ≤ p4 ^ a4 := le_trans h4 (Nat.le_self_pow (by omega) p4)
  have htail_ge : 223 * 227 * 229 * 233 ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_a1 hp2_a2) hp3_a3) hp4_a4
  have hB_ge : 129049767 ≤ 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 := by
    have h1' : 3 ^ 6 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3_6
    have h2' : 11 ^ 3 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) he11_3
    have h3' : 19 ^ 1 ≤ 19 ^ e19 := Nat.pow_le_pow_right (by decide) he19
    calc 129049767 = 3 ^ 6 * 7 * 11 ^ 3 * 19 ^ 1 := by decide
      _ ≤ 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h1') h2') h3'
  have he3_le13 : e3 ≤ 13 := by
    by_contra hgt
    have h14 : 14 ≤ e3 := by omega
    have hbig : 1000000000000000000000 ≤ n := by
      have h1' : 3 ^ 14 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) h14
      have h2' : 11 ^ 3 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) he11_3
      have h3' : 19 ^ 1 ≤ 19 ^ e19 := Nat.pow_le_pow_right (by decide) he19
      have hB : 3 ^ 14 * 7 * 11 ^ 3 * 19 ^ 1 ≤ 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h1') h2') h3'
      calc 1000000000000000000000 ≤ (3 ^ 14 * 7 * 11 ^ 3 * 19 ^ 1) * (223 * 227 * 229 * 233) := by decide
        _ ≤ (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul hB htail_ge
        _ = n := by simp only [n]; ring
    omega
  have he11_le6 : e11 ≤ 6 := by
    by_contra hgt
    have h7 : 7 ≤ e11 := by omega
    have hbig : 1000000000000000000000 ≤ n := by
      have h1' : 3 ^ 6 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3_6
      have h2' : 11 ^ 7 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) h7
      have h3' : 19 ^ 1 ≤ 19 ^ e19 := Nat.pow_le_pow_right (by decide) he19
      have hB : 3 ^ 6 * 7 * 11 ^ 7 * 19 ^ 1 ≤ 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h1') h2') h3'
      calc 1000000000000000000000 ≤ (3 ^ 6 * 7 * 11 ^ 7 * 19 ^ 1) * (223 * 227 * 229 * 233) := by decide
        _ ≤ (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul hB htail_ge
        _ = n := by simp only [n]; ring
    omega
  have he19_le3 : e19 ≤ 3 := by
    by_contra hgt
    have h4' : 4 ≤ e19 := by omega
    have hbig : 1000000000000000000000 ≤ n := by
      have h1' : 3 ^ 6 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3_6
      have h2' : 11 ^ 3 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) he11_3
      have h3' : 19 ^ 4 ≤ 19 ^ e19 := Nat.pow_le_pow_right (by decide) h4'
      have hB : 3 ^ 6 * 7 * 11 ^ 3 * 19 ^ 4 ≤ 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h1') h2') h3'
      calc 1000000000000000000000 ≤ (3 ^ 6 * 7 * 11 ^ 3 * 19 ^ 4) * (223 * 227 * 229 * 233) := by decide
        _ ≤ (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul hB htail_ge
        _ = n := by simp only [n]; ring
    omega
  have he3_mem : e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 10 ∨ e3 = 12 ∨ e3 = 13 := by omega
  have he11_mem : e11 = 3 ∨ e11 = 4 ∨ e11 = 6 := by omega
  have he19_mem : e19 = 1 ∨ e19 = 2 ∨ e19 = 3 := by omega
  have hp2_lt : p2 < 3264 := by
    by_contra hge
    have h2' : 3264 ≤ p2 := Nat.le_of_not_lt hge
    have hbig : 1000000000000000000000 ≤ n := by
      have h2a : 3264 ≤ p2 ^ a2 := le_trans h2' (Nat.le_self_pow (by omega) p2)
      have h3a : 3264 ≤ p3 ^ a3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
      have h4a : 3264 ≤ p4 ^ a4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
      calc 1000000000000000000000 ≤ 129049767 * (223 * 3264 * 3264 * 3264) := by decide
        _ ≤ (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
            Nat.mul_le_mul hB_ge (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_a1 h2a) h3a) h4a)
        _ = n := by simp only [n]; ring
    omega
  have hp3_lt : p3 < 12373 := by
    by_contra hge
    have h3' : 12373 ≤ p3 := Nat.le_of_not_lt hge
    have hbig : 1000000000000000000000 ≤ n := by
      have h3a : 12373 ≤ p3 ^ a3 := le_trans h3' (Nat.le_self_pow (by omega) p3)
      have h4a : 12373 ≤ p4 ^ a4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
      calc 1000000000000000000000 ≤ 129049767 * (223 * 227 * 12373 * 12373) := by decide
        _ ≤ (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
            Nat.mul_le_mul hB_ge (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_a1 hp2_a2) h3a) h4a)
        _ = n := by simp only [n]; ring
    omega
  -- Tail exponent sum <= 5
  have hpow_ex : ∀ p a b : ℕ, 1 ≤ a → 223 ≤ p → b ≤ p → 223 ^ (a - 1) * b ≤ p ^ a := by
    intro p a b ha hp hb
    have hsplit : p ^ a = p ^ (a - 1) * p := by rw [← pow_succ]; congr 1; omega
    rw [hsplit]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hp _) hb
  have hsum_tail_le5 : a1 + a2 + a3 + a4 ≤ 5 := by
    by_contra hgt
    have h6 : 2 ≤ (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) := by omega
    have hpow_tot : 223 ^ 2 * (223 * 227 * 229 * 233) ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      have r1 := hpow_ex p1 a1 223 ha1 h1 h1
      have r2 := hpow_ex p2 a2 227 ha2 (by omega) h2
      have r3 := hpow_ex p3 a3 229 ha3 (by omega) h3
      have r4 := hpow_ex p4 a4 233 ha4 (by omega) h4
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3) r4
      have h223 : 223 ^ 2 ≤ 223 ^ ((a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1)) :=
        Nat.pow_le_pow_right (by decide) h6
      have hpow_eq : 223 ^ (a1 - 1) * 223 * (223 ^ (a2 - 1) * 227) * (223 ^ (a3 - 1) * 229) * (223 ^ (a4 - 1) * 233) =
          223 ^ ((a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1)) * (223 * 227 * 229 * 233) := by
        simp only [pow_add]; ring
      calc 223 ^ 2 * (223 * 227 * 229 * 233)
          ≤ 223 ^ ((a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1)) * (223 * 227 * 229 * 233) :=
            Nat.mul_le_mul_right _ h223
        _ = 223 ^ (a1 - 1) * 223 * (223 ^ (a2 - 1) * 227) * (223 ^ (a3 - 1) * 229) * (223 ^ (a4 - 1) * 233) :=
            hpow_eq.symm
        _ ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := hmul
    have hbig : 1000000000000000000000 ≤ n := by
      calc 1000000000000000000000 ≤ 129049767 * (223 ^ 2 * (223 * 227 * 229 * 233)) := by decide
        _ ≤ (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul hB_ge hpow_tot
        _ = n := by simp only [n]; ring
    omega
  by_cases hsqfree : a1 + a2 + a3 + a4 = 4
  · have ha1_1 : a1 = 1 := by omega
    have ha2_1 : a2 = 1 := by omega
    have ha3_1 : a3 = 1 := by omega
    have ha4_1 : a4 = 1 := by omega
    subst ha1_1; subst ha2_1; subst ha3_1; subst ha4_1
    have hn_sf : n = 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2 * p3 * p4 := by
      simp only [n, pow_one]
    have hS_sf : S = sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
      simp only [S, sigmaPE_1]
    rcases hD_cases with hD2 | hD6
    · -- Delta(n) = 2: killed purely by mod 3!
      have hnot3S : ¬ 3 ∣ S := by
        intro h3S
        have h3n : 3 ∣ n := by
          have : 3 ∣ 3 ^ e3 := dvd_pow_self 3 (by omega)
          rcases this with ⟨c, hc⟩
          exact ⟨c * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2 * p3 * p4, by rw [hn_sf, hc]; ring⟩
        rcases h3S with ⟨a, ha⟩; rcases h3n with ⟨b, hb⟩; omega
      have hnot3_11 : ¬ 3 ∣ sigmaPE 11 e11 := fun hd => hnot3S (by
        rcases hd with ⟨c, hc⟩
        exact ⟨sigmaPE 3 e3 * 8 * c * sigmaPE 19 e19 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1),
          by rw [hS_sf, hc]; ring⟩)
      have hnot3_19 : ¬ 3 ∣ sigmaPE 19 e19 := fun hd => hnot3S (by
        rcases hd with ⟨c, hc⟩
        exact ⟨sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * c * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1),
          by rw [hS_sf, hc]; ring⟩)
      have he11_ne3 : e11 ≠ 3 := fun h => hnot3_11 (by subst h; decide)
      have he19_ne2 : e19 ≠ 2 := fun h => hnot3_19 (by subst h; decide)
      have he11_46 : e11 = 4 ∨ e11 = 6 := by omega
      have he19_1 : e19 = 1 := by
        by_contra hne
        have h19_3 : e19 = 3 := by omega
        subst h19_3
        have hbig : 1000000000000000000000 ≤ n := by
          have h1' : 3 ^ 6 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3_6
          have h2' : 11 ^ 4 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by decide) (by omega)
          have hB : 3 ^ 6 * 7 * 11 ^ 4 * 19 ^ 3 ≤ 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right 7 h1') h2')
          have hT : 223 * 227 * 229 * 233 ≤ p1 * p2 * p3 * p4 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
          calc 1000000000000000000000 ≤ (3 ^ 6 * 7 * 11 ^ 4 * 19 ^ 3) * (223 * 227 * 229 * 233) := by decide
            _ ≤ (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ 3) * (p1 * p2 * p3 * p4) := Nat.mul_le_mul hB hT
            _ = n := by rw [hn_sf]; ring
        omega
      subst he19_1
      have hsB_mod3 : (sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 1) % 3 = 1 := by
        have h3m := sigmaPE_3_mod3 e3
        have h11m : sigmaPE 11 e11 % 3 = 1 := by rcases he11_46 with rfl | rfl <;> decide
        have h19m : sigmaPE 19 1 % 3 = 2 := by decide
        have hcalc : (sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 1) % 3 =
            ((((sigmaPE 3 e3 % 3) * (8 % 3)) % 3 * (sigmaPE 11 e11 % 3)) % 3 * (sigmaPE 19 1 % 3)) % 3 := by
          simp [Nat.mul_mod]
        rw [hcalc, h3m, h11m, h19m]
      have hS_mod3 : (sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 1 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1)) % 3 = 2 := by
        rw [← hS_sf, hD2]
        have h3n : 3 ∣ n := by
          have : 3 ∣ 3 ^ e3 := dvd_pow_self 3 (by omega)
          rcases this with ⟨c, hc⟩
          exact ⟨c * 7 * 11 ^ e11 * 19 * p1 * p2 * p3 * p4, by rw [hn_sf, hc]; ring⟩
        rcases h3n with ⟨k, hk⟩; rw [hk]; omega
      exact mod3_no_delta2_of_v3_0 hsB_mod3 hp1 hp2 hp3 hp4 h1 h2 h3 h4 hS_mod3
    · -- Delta(n) = 6: extract m2 and m3 deficiency from hdef and dispatch to close_213_sqfree_delta6!
      have hpw2 : [(3, e3), (7, 1), (11, e11), (19, e19), (p1, 1), (p2, 1)].Pairwise (fun a b => a.1 < b.1) := by
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        repeat (first | constructor | (intro _ h; cases h) | omega)
      have hpw3 : [(3, e3), (7, 1), (11, e11), (19, e19), (p1, 1), (p2, 1), (p3, 1)].Pairwise (fun a b => a.1 < b.1) := by
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        repeat (first | constructor | (intro _ h; cases h) | omega)
      have hpr2 : ∀ x ∈ [(3, e3), (7, 1), (11, e11), (19, e19), (p1, 1), (p2, 1)], x.1.Prime := by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only; decide
        · dsimp only; decide
        · dsimp only; decide
        · dsimp only; decide
        · exact hp1
        · exact hp2
      have hpr3 : ∀ x ∈ [(3, e3), (7, 1), (11, e11), (19, e19), (p1, 1), (p2, 1), (p3, 1)], x.1.Prime := by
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
      have hB_pos : 0 < 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 := by omega
      have hm2_pos : 0 < 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2 :=
        Nat.mul_pos (Nat.mul_pos hB_pos (by omega)) (by omega)
      have hm3_pos : 0 < 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2 * p3 :=
        Nat.mul_pos hm2_pos (by omega)
      have hm2_mem : 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2 ∈ n.properDivisors := by
        rw [Nat.mem_properDivisors, hn_sf]
        refine ⟨⟨p3 * p4, by ring⟩, ?_⟩
        have h34 : 1 < p3 * p4 := by
          have : 229 * 233 ≤ p3 * p4 := Nat.mul_le_mul h3 h4
          omega
        calc 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2
            = (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2) * 1 := by ring
          _ < (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2) * (p3 * p4) := Nat.mul_lt_mul_of_pos_left h34 hm2_pos
          _ = 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2 * p3 * p4 := by ring
      have hm3_mem : 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2 * p3 ∈ n.properDivisors := by
        rw [Nat.mem_properDivisors, hn_sf]
        refine ⟨⟨p4, by ring⟩, ?_⟩
        have h4_1 : 1 < p4 := by omega
        calc 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2 * p3
            = (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2 * p3) * 1 := by ring
          _ < (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2 * p3) * p4 := Nat.mul_lt_mul_of_pos_left h4_1 hm3_pos
          _ = 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2 * p3 * p4 := by ring
      have hdef2_raw := sum_divisors_lt_of_deficient hm2_pos (hdef _ hm2_mem)
      have hdef3_raw := sum_divisors_lt_of_deficient hm3_pos (hdef _ hm3_mem)
      have hsum2 := sum_divisors_pair_list [(3, e3), (7, 1), (11, e11), (19, e19), (p1, 1), (p2, 1)] hpw2 hpr2
      have hsum3 := sum_divisors_pair_list [(3, e3), (7, 1), (11, e11), (19, e19), (p1, 1), (p2, 1), (p3, 1)] hpw3 hpr3
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one, sigmaPE_1] at hsum2 hsum3
      have hdef2 : sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 * (p1 + 1) * (p2 + 1) <
          2 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2) := by
        have hmul_eq : 3 ^ e3 * (7 * (11 ^ e11 * (19 ^ e19 * (p1 * p2)))) =
            3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2 := by ring
        have hsig_eq : sigmaPE 3 e3 * ((7 + 1) * (sigmaPE 11 e11 * (sigmaPE 19 e19 * ((p1 + 1) * (p2 + 1))))) =
            sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 * (p1 + 1) * (p2 + 1) := by ring
        rw [hmul_eq, hsig_eq] at hsum2
        rw [← hsum2]; exact hdef2_raw
      have hdef3 : sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 * (p1 + 1) * (p2 + 1) * (p3 + 1) <
          2 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2 * p3) := by
        have hmul_eq : 3 ^ e3 * (7 * (11 ^ e11 * (19 ^ e19 * (p1 * (p2 * p3))))) =
            3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 * p2 * p3 := by ring
        have hsig_eq : sigmaPE 3 e3 * ((7 + 1) * (sigmaPE 11 e11 * (sigmaPE 19 e19 * ((p1 + 1) * ((p2 + 1) * (p3 + 1)))))) =
            sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 * (p1 + 1) * (p2 + 1) * (p3 + 1) := by ring
        rw [hmul_eq, hsig_eq] at hsum3
        rw [← hsum3]; exact hdef3_raw
      rw [hn_sf] at hnlt
      rw [hn_sf, hS_sf] at hD6
      exact close_213_sqfree_delta6 he3_mem he11_mem he19_mem hp1 hp2 hp3 hp4 ho1 ho2 ho3
        h1 h2 h3 h4 hp12 hp23 hp34 hp1_lt hp2_lt hp3_lt hnlt hD6 hdef2 hdef3
  · exact close_213_lt7_raised he3_6 he11_3 he19 he11_mem ha1 ha2 ha3 ha4 (by omega)
      hp1 hp2 hp3 hp4 ho1 ho2 ho3 ho4 h1 h2 h3 h4 hp12 hp23 hp34 hnlt hD_cases

private lemma close_213_h3 :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  rcases x1 with ⟨q7, e7⟩
  rcases x2 with ⟨q11, e11⟩
  rcases x3 with ⟨q19, e19⟩
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hq3, he3_ge, _⟩, hxs⟩
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hq7, _, he7_eq⟩, hxs⟩
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hq11, he11_ge, _⟩, hxs⟩
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hq19, he19_ge, _⟩, _⟩
  dsimp only at hq3 he3_ge hq7 he7_eq hq11 he11_ge hq19 he19_ge
  have he7_1 : e7 = 1 := (he7_eq rfl).symm
  subst hq3; subst hq7; subst he7_1; subst hq11; subst hq19
  simp only [List.foldr_cons, List.foldr_nil] at hys_fold
  rcases hys_fold with ⟨hp1_213, _, hp1_pr, hp1_odd, ha1_pos,
    hp2_c, _, hp2_pr, hp2_odd, ha2_pos,
    hp3_c, _, hp3_pr, hp3_odd, ha3_pos,
    hp4_c, _, hp4_pr, hp4_odd, ha4_pos, _⟩
  have hp1_223 : 223 ≤ p1 := prime_ge_223 hp1_pr hp1_213
  have hp2_227 : 227 ≤ p2 := prime_ge_227 hp2_pr (by omega)
  have hp3_229 : 229 ≤ p3 := prime_ge_229 hp3_pr (by omega)
  have hp4_233 : 233 ≤ p4 := prime_ge_233 hp4_pr (by omega)
  have hn_list : n = (([(3, e3), (7, 1), (11, e11), (19, e19)] ++
      [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := rfl
  have hn_eq : n = 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    rw [hn_list]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_one]
    ring
  have hsum_eq := sum_divisors_pair_list
    ([(3, e3), (7, 1), (11, e11), (19, e19)] ++ [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]) hpw hprimes
  rw [← hn_list] at hsum_eq
  rw [hn_eq] at hsum_eq hnlt hweird hdef
  have h1021 : (10 : ℕ) ^ 21 = 1000000000000000000000 := by decide
  rw [h1021] at hnlt
  have hsig_prod : (([(3, e3), (7, 1), (11, e11), (19, e19)] ++
      [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]).map fun (x : ℕ × ℕ) => sigmaPE x.1 x.2).prod =
      sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have h7s : sigmaPE 7 1 = 8 := by decide
    rw [h7s]; ring
  rw [hsig_prod] at hsum_eq
  have hAb : 2 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      ∑ d ∈ (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d := by
    have hab0 := hweird.1
    unfold Nat.Abundant at hab0
    have hnpos : 0 < 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      have hp1p : 0 < p1 := by omega
      have hp2p : 0 < p2 := by omega
      have hp3p : 0 < p3 := by omega
      have hp4p : 0 < p4 := by omega
      positivity
    have hsplit : ∑ d ∈ (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d =
        (∑ d ∈ (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors, d) +
        (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
      have h1 : ∑ d ∈ (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d =
          ∑ d ∈ insert (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
            (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors, d := by
        rw [Nat.insert_self_properDivisors hnpos.ne']
      rw [h1, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  have hAb_sig : 2 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rwa [← hsum_eq]
  obtain ⟨hp1_lt837, h5_sig⟩ := abund_upper_and_p1_lt hp1_223 hp2_227 hp3_229 hp4_233 hp2_c hp3_c hp4_c hAb_sig
  have hp1_lt : p1 < 835 := by
    by_contra hge
    have hcases : p1 = 835 ∨ p1 = 836 := by omega
    rcases hcases with rfl | rfl <;> norm_num at hp1_pr
  by_cases hge7 : 7 ≤ (∑ d ∈ (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d) -
      2 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
  · have h5 : 2 * (∑ d ∈ (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d) <
        5 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
      rwa [hsum_eq]
    exact hweird.2 (close_213_ge7 he3_ge he11_ge he19_ge ha1_pos ha2_pos ha3_pos ha4_pos
      hp1_pr hp2_pr hp3_pr hp4_pr hp1_223 hp2_227 hp3_229 hp2_c hp3_c hp4_c hp1_lt hnlt hAb h5 hge7)
  · have hlt7 : sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 -
        2 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) < 7 := by
      rw [← hsum_eq]; omega
    exact close_213_lt7 he3_ge he11_ge he19_ge ha1_pos ha2_pos ha3_pos ha4_pos
      hp1_pr hp2_pr hp3_pr hp4_pr hp1_odd hp2_odd hp3_odd hp4_odd
      hp1_223 hp2_227 hp3_229 hp4_233 hp2_c hp3_c hp4_c hp1_lt hnlt hAb_sig hlt7 hdef

end Erdos470Box213H3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 :=
  Erdos470Box213H3.close_213_h3
