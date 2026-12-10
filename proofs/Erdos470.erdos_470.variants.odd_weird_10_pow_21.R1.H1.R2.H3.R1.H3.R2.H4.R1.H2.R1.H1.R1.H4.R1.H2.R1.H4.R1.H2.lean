import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1
-- Credit: @bdolan02
-- Erdos Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction (blob ba011a835641560e41e1ced04b8c2dbcc203d823, extending the Erdos #470 box-closure framework);
-- self-contained Lean 4 proof closing [(3, 5, false), (7, 1, true), (11, 1, true), (19, 1, true), (79, 1, false)] 399 3 (10^21)
-- via direct [7, 343364] divisor-sum coverage of 3^5 * 7 * 11 * 19, general prime-power interval lifts across 3^(e3-5), 79^e79,
-- and p1^a1, p2^a2, p3^a3, congruence Delta(n) = 6 (mod 12), mod-9 and (7, 11)-divisibility pruning of Delta(n) = 6,
-- and finite kernel-checked elimination of the 15 residual raised-exponent (e3, e79, a1, a2, a3) branches for Delta(n) = 6.

/-!
# Box Closure (`3^(>=5), 7, 11, 19, 79^(>=1)` and Three Tail Primes `>= 399`) for Erdos #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2`:
`closes [(3, 5, false), (7, 1, true), (11, 1, true), (19, 1, true), (79, 1, false)] 399 3 (10 ^ 21)`.

## Proof structure
Every candidate has `n = 3^e3 * 7 * 11 * 19 * 79^e79 * p1^a1 * p2^a2 * p3^a3 < 10^21` with
`e3 >= 5`, `e79 >= 1`, `a1, a2, a3 >= 1`, and ordered odd primes `401 <= p1`, `409 <= p2`, `419 <= p3`.

1. **Abundance and size bounds:**
   Using `(p - 1) * sigma(p^a) < p * p^a`, abundance `sigma(n) > 2 * n` forces `p1 < 967` and `p2 < 3279`;
   `n < 10^21` forces `p3 < 217097404`; and `2 * sigma(n) < 5 * n` gives `2 * Delta(n) < n`.
2. **Coverage of all excesses `7 <= Delta(n) < n / 2`:**
   The 47 proper divisors of `3^5 * 7 * 11 * 19 = 355509` cover `[7, 343364]` (seed `[1, 3, 7, 9, 11, 19, 21, 27]`
   covers `[7, 91]` and greedy extension across the remaining 39 proper divisors reaches `343364`).
   An induction on `e3 - 5` using residue shifts `0, 1, 8` (from `1, 7`) lifts to `[7, 3^(e3-5) * 343364]`,
   and a general prime-power lift lemma lifts across `79^e79`, `p1^a1`, `p2^a2`, `p3^a3` to
   `U5 = 3^(e3-5) * 343364 * 79^e79 * p1^a1 * p2^a2 * p3^a3 >= n / 2 > Delta(n)`, yielding `n.Pseudoperfect`.
3. **Exclusion of `Delta(n) < 7`:**
   `4 | sigma(7) | sigma(n)` with odd `n` gives `Delta(n) = 2 (mod 4)`, and `3 | sigma(11)` with `3 | n` gives
   `3 | Delta(n)`, forcing `Delta(n) = 6`. Then `9 | n` forces `(sigma(n) / 3) = 2 (mod 3)`, while `7 | sigma(3^5), sigma(3^11)`
   and `11 | sigma(3^9), sigma(3^14)` rule out `e3 in {5, 9, 11, 14}`. Together with `n < 10^21`, this leaves
   only 15 raised-exponent tuples `(e3, e79, a1, a2, a3)` (all squarefree-tail `e79 = 1` or `e79 = 4` cases are
   killed directly by mod 9). For each of the 15 residual tuples, primitive-abundance deficiency of `n / p3^a3`
   (and `n / p3` when `a3 = 2`) determines `p3` algebraically from `(e3, p1, p2)`, and chunked kernel `decide`
   checks rule out every `(e3, p1, p2)` pair.
-/

namespace Erdos470Box399H2


/- ### Part 1: Divisor-sum identities, complement pseudoperfectness, and abundance bounds -/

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

private lemma succ_mul_le_of_le {b p : ℕ} (hbp : b ≤ p) :
    (p + 1) * b ≤ p * (b + 1) := by
  have h1 : (p + 1) * b = p * b + b := by ring
  have h2 : p * (b + 1) = p * b + p := by ring
  omega


private lemma properDivisors_subset_of_dvd {m n : ℕ} (hn : 0 < n) (hdvd : m ∣ n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  rcases Nat.mem_properDivisors.mp hd with ⟨hdm, hlt⟩
  have hle : m ≤ n := Nat.le_of_dvd hn hdvd
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans hdm hdvd, lt_of_lt_of_le hlt hle⟩


/- ### Part 2: Geometric divisor-sum bounds and prime lower bounds -/

private lemma sigmaPE_mul_pred (p a : ℕ) (hp : 1 ≤ p) :
    (p - 1) * sigmaPE p a + 1 = p ^ (a + 1) := by
  induction a with
  | zero => simp [sigmaPE]; omega
  | succ k ih =>
    have hstep : sigmaPE p (k + 1) = sigmaPE p k + p ^ (k + 1) := rfl
    rw [hstep]
    have hpow : p ^ (k + 1 + 1) = p * p ^ (k + 1) := by rw [pow_succ']
    zify [hp] at ih hpow ⊢
    linarith [show ((p : ℤ) - 1) * ((sigmaPE p k : ℤ) + (p : ℤ) ^ (k + 1)) + 1 =
      (((p : ℤ) - 1) * (sigmaPE p k : ℤ) + 1) + ((p : ℤ) - 1) * (p : ℤ) ^ (k + 1) by ring]

private lemma sigmaPE_lt_geo {p a : ℕ} (hp : 2 ≤ p) :
    (p - 1) * sigmaPE p a < p * p ^ a := by
  have h := sigmaPE_mul_pred p a (by omega)
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_lt_bound {p b a : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) :
    (b - 1) * sigmaPE p a < b * p ^ a := by
  have h1 : (p - 1) * sigmaPE p a < p * p ^ a := sigmaPE_lt_geo (by omega)
  have h2 : (b - 1) * p ≤ b * (p - 1) := by zify [show 1 ≤ b by omega, show 1 ≤ p by omega]; nlinarith
  have h3 : (b - 1) * p * sigmaPE p a ≤ b * ((p - 1) * sigmaPE p a) := by
    calc (b - 1) * p * sigmaPE p a ≤ b * (p - 1) * sigmaPE p a := Nat.mul_le_mul_right _ h2
      _ = b * ((p - 1) * sigmaPE p a) := by ring
  have h4 : b * ((p - 1) * sigmaPE p a) < b * (p * p ^ a) :=
    Nat.mul_lt_mul_of_pos_left h1 (by omega)
  have h5 : p * ((b - 1) * sigmaPE p a) < p * (b * p ^ a) := by
    calc p * ((b - 1) * sigmaPE p a) = (b - 1) * p * sigmaPE p a := by ring
      _ < b * (p * p ^ a) := lt_of_le_of_lt h3 h4
      _ = p * (b * p ^ a) := by ring
  exact Nat.lt_of_mul_lt_mul_left h5

private lemma sigmaPE_three_mod3 (e : ℕ) : sigmaPE 3 e % 3 = 1 := by
  induction e with
  | zero => decide
  | succ k ih =>
    have hstep : sigmaPE 3 (k + 1) = sigmaPE 3 k + 3 * 3 ^ k := by
      change sigmaPE 3 k + 3 ^ (k + 1) = sigmaPE 3 k + 3 * 3 ^ k
      rw [pow_succ']
    rw [hstep]; omega

private lemma prime_ge_401 {p : ℕ} (hp : p.Prime) (h : 399 ≤ p) : 401 ≤ p := by
  by_contra hlt
  have : p < 401 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_409 {p : ℕ} (hp : p.Prime) (h : 403 ≤ p) : 409 ≤ p := by
  by_contra hlt
  have : p < 409 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_419 {p : ℕ} (hp : p.Prime) (h : 411 ≤ p) : 419 ≤ p := by
  by_contra hlt
  have : p < 419 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_409_mod1 {p : ℕ} (hp : p.Prime) (h : 401 ≤ p) (hm : p % 3 = 1) : 409 ≤ p := by
  by_contra hlt
  have : p < 409 := Nat.lt_of_not_ge hlt
  interval_cases p <;> first | omega | norm_num at hp

private lemma prime_ge_421_mod1 {p : ℕ} (hp : p.Prime) (h : 411 ≤ p) (hm : p % 3 = 1) : 421 ≤ p := by
  by_contra hlt
  have : p < 421 := Nat.lt_of_not_ge hlt
  interval_cases p <;> first | omega | norm_num at hp

private lemma prime_ge_433_mod1 {p : ℕ} (hp : p.Prime) (h : 423 ≤ p) (hm : p % 3 = 1) : 433 ≤ p := by
  by_contra hlt
  have : p < 433 := Nat.lt_of_not_ge hlt
  interval_cases p <;> first | omega | norm_num at hp

/- ### Part 3: Seed coverage of `355509 = 3^5 * 7 * 11 * 19` and general prime-power lifts -/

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

private def seed355509 : List ℕ := [1, 3, 7, 9, 11, 19, 21, 27]
private def ext355509 : List ℕ := [33, 57, 63, 77, 81, 99, 133, 171, 189, 209, 231, 243, 297, 399, 513, 567, 627, 693, 891, 1197, 1463, 1539, 1701, 1881, 2079, 2673, 3591, 4389, 4617, 5643, 6237, 10773, 13167, 16929, 18711, 32319, 39501, 50787, 118503]

private lemma seed355509_sub : seed355509.toFinset ⊆ (355509 : ℕ).properDivisors := by
  intro x hx
  have hall : seed355509.all (fun y => decide (355509 % y == 0) && decide (y < 355509)) = true := by decide
  have h1 := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma ext355509_sub : ext355509.toFinset ⊆ (355509 : ℕ).properDivisors := by
  intro x hx
  have hall : ext355509.all (fun y => decide (355509 % y == 0) && decide (y < 355509)) = true := by decide
  have h1 := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma cov_355509 : ∀ t, 7 ≤ t → t ≤ 343364 →
    ∃ T ⊆ (355509 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  have hseed_nd : seed355509.Nodup := by decide
  have hext_nd : ext355509.Nodup := by decide
  have hseed_cov : ∀ t, 7 ≤ t → t ≤ 91 → ∃ T ⊆ seed355509.toFinset, ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    exact checkInterval_sound hseed_nd (by decide : checkInterval seed355509 7 85 = true) t ht1 (by omega)
  have hdisj : ∀ d ∈ ext355509, d ∉ seed355509.toFinset := by
    intro d hd hmem
    have hall : ext355509.all (fun x => !seed355509.contains x) = true := by decide
    have h1 := List.all_eq_true.mp hall d hd
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
    exact h1 (List.mem_toFinset.mp hmem)
  have hchk : greedyCheck 7 91 ext355509 = true := by decide
  have hsum : 91 + ext355509.sum = 343364 := by decide
  intro t ht1 ht2
  obtain ⟨T, hT, hs⟩ := greedyCheck_sound ext355509 seed355509.toFinset 91 hext_nd hdisj (by decide) hseed_cov hchk t ht1 (by omega)
  exact ⟨T, Finset.Subset.trans hT (Finset.union_subset seed355509_sub ext355509_sub), hs⟩

-- Lift [7, U] across multiplication by 3 (using residue shifts 0, 1, 8 from {1, 7})
private lemma cover_mul_three {m U : ℕ} (hm : 0 < m) (h7m : 7 ∣ m) (h29 : 29 ≤ U)
    (hcov : ∀ t, 7 ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ t, 7 ≤ t → t ≤ 3 * U → ∃ T ⊆ (3 * m).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  have h3m_pos : 0 < 3 * m := by omega
  by_cases hsmall : t < 29
  · obtain ⟨T, hT, hs⟩ := hcov t ht1 (by omega)
    exact ⟨T, Finset.Subset.trans hT (properDivisors_subset_of_dvd h3m_pos ⟨3, by ring⟩), hs⟩
  · have hge29 : 29 ≤ t := by omega
    have h7_le_m : 7 ≤ m := Nat.le_of_dvd hm h7m
    have h1_mem : 1 ∈ (3 * m).properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _, by omega⟩
    have h7_mem : 7 ∈ (3 * m).properDivisors :=
      Nat.mem_properDivisors.mpr ⟨dvd_trans h7m ⟨3, by ring⟩, by omega⟩
    have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod with hr0 | hr1 | hr2
    · set b := t / 3
      have hb1 : 7 ≤ b := by omega
      have hb2 : b ≤ U := by omega
      obtain ⟨T1, hT1, hs1⟩ := hcov b hb1 hb2
      refine ⟨T1.image (3 * ·), ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
        rcases Nat.mem_properDivisors.mp (hT1 hd) with ⟨hdvd, hlt⟩
        exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left 3 hdvd, by omega⟩
      · rw [Finset.sum_image (fun x _ y _ hxy => by omega), ← Finset.mul_sum, hs1]; omega
    · set b := (t - 1) / 3
      have hb1 : 7 ≤ b := by omega
      have hb2 : b ≤ U := by omega
      obtain ⟨T1, hT1, hs1⟩ := hcov b hb1 hb2
      have h1_not : 1 ∉ T1.image (3 * ·) := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨d, _, hd⟩; omega
      refine ⟨insert 1 (T1.image (3 * ·)), ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h1_mem
        · rcases Finset.mem_image.mp hx' with ⟨d, hd, rfl⟩
          rcases Nat.mem_properDivisors.mp (hT1 hd) with ⟨hdvd, hlt⟩
          exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left 3 hdvd, by omega⟩
      · rw [Finset.sum_insert h1_not, Finset.sum_image (fun x _ y _ hxy => by omega), ← Finset.mul_sum, hs1]; omega
    · set b := (t - 8) / 3
      have hb1 : 7 ≤ b := by omega
      have hb2 : b ≤ U := by omega
      obtain ⟨T1, hT1, hs1⟩ := hcov b hb1 hb2
      have h1_not : 1 ∉ insert 7 (T1.image (3 * ·)) := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with h17 | hmem'
        · omega
        · rcases Finset.mem_image.mp hmem' with ⟨d, _, hd⟩; omega
      have h7_not : 7 ∉ T1.image (3 * ·) := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨d, _, hd⟩; omega
      refine ⟨insert 1 (insert 7 (T1.image (3 * ·))), ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact h1_mem
        · rcases Finset.mem_insert.mp hx1 with rfl | hx2
          · exact h7_mem
          · rcases Finset.mem_image.mp hx2 with ⟨d, hd, rfl⟩
            rcases Nat.mem_properDivisors.mp (hT1 hd) with ⟨hdvd, hlt⟩
            exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left 3 hdvd, by omega⟩
      · rw [Finset.sum_insert h1_not, Finset.sum_insert h7_not,
            Finset.sum_image (fun x _ y _ hxy => by omega), ← Finset.mul_sum, hs1]; omega

private lemma cover_mul_three_pow (k : ℕ) :
    ∀ t, 7 ≤ t → t ≤ 3 ^ k * 343364 →
      ∃ T ⊆ (3 ^ k * 355509).properDivisors, ∑ d ∈ T, d = t := by
  induction k with
  | zero =>
    intro t ht1 ht2
    simpa only [pow_zero, one_mul] using cov_355509 t ht1 (by simpa only [pow_zero, one_mul] using ht2)
  | succ j ih =>
    intro t ht1 ht2
    have hm : 0 < 3 ^ j * 355509 := by positivity
    have h7m : 7 ∣ 3 ^ j * 355509 := dvd_mul_of_dvd_right (by decide : 7 ∣ 355509) _
    have h29 : 29 ≤ 3 ^ j * 343364 := by
      have : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
      nlinarith
    have heq1 : 3 ^ (j + 1) * 343364 = 3 * (3 ^ j * 343364) := by ring
    have heq2 : 3 ^ (j + 1) * 355509 = 3 * (3 ^ j * 355509) := by ring
    rw [heq1] at ht2
    rw [heq2]
    exact cover_mul_three hm h7m h29 ih t ht1 ht2

-- General prime-power lift: if m.properDivisors covers [L, U] and q ∤ m with L + q*L + q ≤ U,
-- then (m * q^a).properDivisors covers [L, U * q^a] for every a : ℕ.
private lemma cover_mul_prime_pow {m q L U : ℕ} (hm : 0 < m) (hq : 2 ≤ q) (hL : 0 < L)
    (hnd : ¬ q ∣ m) (hstep : L + q * L + q ≤ U)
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
    have hmq_pos : 0 < m * q ^ (k + 1) := by positivity
    have hpow_eq : m * q ^ (k + 1) = (m * q ^ k) * q := by ring
    have hU_eq : U * q ^ (k + 1) = (U * q ^ k) * q := by ring
    by_cases hsmall : t ≤ U * q ^ k
    · obtain ⟨T, hT, hs⟩ := ih t ht1 hsmall
      exact ⟨T, Finset.Subset.trans hT (properDivisors_subset_of_dvd hmq_pos ⟨q, hpow_eq⟩), hs⟩
    · have hbig : L + q * L + q ≤ t := by
        have hU_le : U ≤ U * q ^ k := Nat.le_mul_of_pos_right U hqk_pos
        omega
      set r := (t - L) % q
      have hr_lt : r < q := Nat.mod_lt _ hq_pos
      set a0 := L + r
      have ha0_1 : L ≤ a0 := by omega
      have ha0_2 : a0 ≤ U := by omega
      have hdiv : q ∣ (t - a0) := by
        have h1 : t - a0 = (t - L) - r := by omega
        rw [h1]
        exact ⟨(t - L) / q, by have := Nat.div_add_mod (t - L) q; omega⟩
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
      obtain ⟨T0, hT0, hs0⟩ := hcov a0 ha0_1 ha0_2
      obtain ⟨T1, hT1, hs1⟩ := ih b hb1 hb2
      have hT0_sub : T0 ⊆ (m * q ^ (k + 1)).properDivisors :=
        Finset.Subset.trans hT0 (properDivisors_subset_of_dvd hmq_pos ⟨q ^ (k + 1), rfl⟩)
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

/- ### Part 4: Chunked kernel checks excluding `Delta(n) = 6` in the 15 residual raised-exponent cases -/

private def allList {α : Type} (f : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => if f x then allList f xs else false

private lemma allList_sound {α : Type} {f : α → Bool} {l : List α} (h : allList f l = true) :
    ∀ x ∈ l, f x = true := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    simp only [allList] at h
    split at h
    · rename_i hfa
      intro x hx
      rcases List.mem_cons.mp hx with rfl | ht
      · exact hfa
      · exact ih h x ht
    · cases h

private def inList (n : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => if n == x then true else inList n xs

private lemma inList_sound {n : ℕ} : ∀ {l : List ℕ}, inList n l = true → n ∈ l
  | [], h => by simp [inList] at h
  | x :: xs, h => by
    simp only [inList] at h
    split at h
    · rename_i heq
      simp only [beq_iff_eq] at heq; subst heq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (inList_sound h)

private def inChunks (n : ℕ) : List (List ℕ) → Bool
  | [] => false
  | c :: cs => if inList n c then true else inChunks n cs

private lemma inChunks_sound {n : ℕ} : ∀ {cs : List (List ℕ)}, inChunks n cs = true → ∃ c ∈ cs, n ∈ c
  | [], h => by simp [inChunks] at h
  | c :: cs, h => by
    simp only [inChunks] at h
    split at h
    · rename_i hc
      exact ⟨c, List.mem_cons_self, inList_sound hc⟩
    · obtain ⟨c', hc', hmem⟩ := inChunks_sound h
      exact ⟨c', List.mem_cons_of_mem c hc', hmem⟩

private def smallDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private def noSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => if n % d == 0 then false else noSmallDiv n ds

private lemma noSmallDiv_of_prime {p : ℕ} (hp : p.Prime) (hgt : 53 < p) :
    noSmallDiv p smallDivs = true := by
  have hgen : ∀ l : List ℕ, (∀ d ∈ l, 2 ≤ d ∧ d ≤ 53) → noSmallDiv p l = true := by
    intro l hl
    induction l with
    | nil => rfl
    | cons d ds ih =>
      simp only [noSmallDiv]
      have hd := hl d List.mem_cons_self
      have hndvd : ¬ d ∣ p := by
        intro hdp
        rcases hp.eq_one_or_self_of_dvd d hdp with rfl | rfl <;> omega
      have hmod : (p % d == 0) = false := by
        simp only [beq_eq_false_iff_ne]
        intro h0; exact hndvd (Nat.dvd_of_mod_eq_zero h0)
      rw [hmod]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (fun x hx => hl x (List.mem_cons_of_mem d hx))
  exact hgen smallDivs (by decide)

private def allBlock (f : ℕ → Bool) (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => if f (start + k) then allBlock f start k else false

private lemma allBlock_sound {f : ℕ → Bool} {start : ℕ} :
    ∀ {n : ℕ}, allBlock f start n = true → ∀ r < n, f (start + r) = true
  | 0, _, _, hr => by omega
  | k + 1, h, r, hr => by
    simp only [allBlock] at h
    split at h
    · rename_i hfk
      by_cases heq : r = k
      · subst heq; exact hfk
      · exact allBlock_sound h r (by omega)
    · cases h

private def allBlocks (f : ℕ → Bool) (step : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 => if allBlock f (b * step) step then allBlocks f step b else false

private lemma allBlocks_sound {f : ℕ → Bool} {step : ℕ} (hstep : 0 < step) :
    ∀ {nb : ℕ}, allBlocks f step nb = true → ∀ n < nb * step, f n = true
  | 0, _, _, hn => by omega
  | b + 1, h, n, hn => by
    simp only [allBlocks] at h
    split at h
    · rename_i hblk
      by_cases hlt : n < b * step
      · exact allBlocks_sound hstep h n hlt
      · have hr : n - b * step < step := by
          have : (b + 1) * step = b * step + step := by ring
          omega
        have := allBlock_sound hblk (n - b * step) hr
        have heq : b * step + (n - b * step) = n := by omega
        rwa [heq] at this
    · cases h

private def P1_1_chunks : List (List ℕ) :=
  [
   [409, 421, 433, 439, 457, 463, 487, 499],
   [523, 541, 547, 571, 577, 601, 607, 613],
   [619, 631, 643, 661, 673, 691, 709, 727],
   [733, 739, 751, 757, 769, 787, 811, 823],
   [829, 853, 859, 877, 883, 907, 919, 937]
  ]

private def P1_2_chunks : List (List ℕ) :=
  [
   [401, 419, 431, 443, 449, 461, 467, 479],
   [491, 503, 509, 521, 557, 563, 569, 587],
   [593, 599, 617, 641, 647, 653, 659, 677],
   [683, 701, 719, 743, 761, 773, 797, 809],
   [821, 827, 839, 857, 863, 881, 887, 911],
   [929, 941, 947, 953]
  ]

private def P2_1_chunks : List (List ℕ) :=
  [
   [409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613],
   [619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823],
   [829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051],
   [1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291],
   [1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543],
   [1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753],
   [1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011],
   [2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269],
   [2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539],
   [2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767],
   [2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067],
   [3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271]
  ]

private def P2_2_chunks : List (List ℕ) :=
  [
   [419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 563, 569, 587, 593],
   [599, 617, 641, 647, 653, 659, 677, 683, 701, 719, 743, 761, 773, 797, 809, 821],
   [827, 839, 857, 863, 881, 887, 911, 929, 941, 947, 953, 971, 977, 983, 1013, 1019],
   [1031, 1049, 1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187, 1193, 1217, 1223, 1229, 1259],
   [1277, 1283, 1289, 1301, 1307, 1319, 1361, 1367, 1373, 1409, 1427, 1433, 1439, 1451, 1481, 1487],
   [1493, 1499, 1511, 1523, 1553, 1559, 1571, 1583, 1601, 1607, 1613, 1619, 1637, 1667, 1697, 1709],
   [1721, 1733, 1787, 1811, 1823, 1847, 1871, 1877, 1889, 1901, 1907, 1913, 1931, 1949, 1973, 1979],
   [1997, 2003, 2027, 2039, 2063, 2069, 2081, 2087, 2099, 2111, 2129, 2141, 2153, 2207, 2213, 2237],
   [2243, 2267, 2273, 2297, 2309, 2333, 2339, 2351, 2357, 2381, 2393, 2399, 2411, 2417, 2423, 2441],
   [2447, 2459, 2477, 2531, 2543, 2549, 2579, 2591, 2609, 2621, 2633, 2657, 2663, 2687, 2693, 2699],
   [2711, 2729, 2741, 2753, 2777, 2789, 2801, 2819, 2837, 2843, 2861, 2879, 2897, 2903, 2909, 2927],
   [2939, 2957, 2963, 2969, 2999, 3011, 3023, 3041, 3083, 3089, 3119, 3137, 3167, 3191, 3203, 3209],
   [3221, 3251, 3257]
  ]

private lemma mem_P1_1 {p : ℕ} (hp : p.Prime) (h1 : 401 ≤ p) (h2 : p < 967) (hm : p % 3 = 1) :
    ∃ c ∈ P1_1_chunks, p ∈ c := by
  have hall : allBlocks (fun n =>
      !(decide (401 ≤ n) && decide (n < 967) && decide (n % 3 = 1) && noSmallDiv n smallDivs) ||
      inChunks n P1_1_chunks) 64 16 = true := by decide
  have hfn := allBlocks_sound (by decide) hall p (by omega)
  have hns : noSmallDiv p smallDivs = true := noSmallDiv_of_prime hp (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, hns, h1, h2, hm, not_true_eq_false,
    Bool.true_eq_false, or_self, false_or] at hfn
  exact inChunks_sound hfn

private lemma mem_P1_2 {p : ℕ} (hp : p.Prime) (h1 : 401 ≤ p) (h2 : p < 967) (hm : p % 3 = 2) :
    ∃ c ∈ P1_2_chunks, p ∈ c := by
  have hall : allBlocks (fun n =>
      !(decide (401 ≤ n) && decide (n < 967) && decide (n % 3 = 2) && noSmallDiv n smallDivs) ||
      inChunks n P1_2_chunks) 64 16 = true := by decide
  have hfn := allBlocks_sound (by decide) hall p (by omega)
  have hns : noSmallDiv p smallDivs = true := noSmallDiv_of_prime hp (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, hns, h1, h2, hm, not_true_eq_false,
    Bool.true_eq_false, or_self, false_or] at hfn
  exact inChunks_sound hfn

private lemma mem_P2_1 {p : ℕ} (hp : p.Prime) (h1 : 409 ≤ p) (h2 : p < 3279) (hm : p % 3 = 1) :
    ∃ c ∈ P2_1_chunks, p ∈ c := by
  have hall : allBlocks (fun n =>
      !(decide (409 ≤ n) && decide (n < 3279) && decide (n % 3 = 1) && noSmallDiv n smallDivs) ||
      inChunks n P2_1_chunks) 64 52 = true := by decide
  have hfn := allBlocks_sound (by decide) hall p (by omega)
  have hns : noSmallDiv p smallDivs = true := noSmallDiv_of_prime hp (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, hns, h1, h2, hm, not_true_eq_false,
    Bool.true_eq_false, or_self, false_or] at hfn
  exact inChunks_sound hfn

private lemma mem_P2_2 {p : ℕ} (hp : p.Prime) (h1 : 409 ≤ p) (h2 : p < 3279) (hm : p % 3 = 2) :
    ∃ c ∈ P2_2_chunks, p ∈ c := by
  have hall : allBlocks (fun n =>
      !(decide (409 ≤ n) && decide (n < 3279) && decide (n % 3 = 2) && noSmallDiv n smallDivs) ||
      inChunks n P2_2_chunks) 64 52 = true := by decide
  have hfn := allBlocks_sound (by decide) hall p (by omega)
  have hns : noSmallDiv p smallDivs = true := noSmallDiv_of_prime hp (by omega)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, hns, h1, h2, hm, not_true_eq_false,
    Bool.true_eq_false, or_self, false_or] at hfn
  exact inChunks_sound hfn

-- Unified checker for a3 = 1 cases (e79 = 3, a1 = 2, a2 = 2)
private def checkOne_a3eq1 (a2 m1 s1 p1 p2 : ℕ) : Bool :=
  if p2 ≤ p1 then true
  else
    let m2 := if a2 == 2 then m1 * p2 * p2 else m1 * p2
    if 10 ^ 21 ≤ m2 * (p2 + 2) then true
    else
      let s2 := if a2 == 2 then s1 * (p2 * p2 + p2 + 1) else s1 * (p2 + 1)
      if 2 * m2 ≤ s2 then true
      else if s2 * (p2 + 3) ≤ 2 * m2 * (p2 + 2) then true
      else (s2 - 6) % (2 * m2 - s2) != 0

private def checkP1_a3eq1 (a1 a2 m0 s0 : ℕ) (L2 : List (List ℕ)) (p1 : ℕ) : Bool :=
  let m1 := if a1 == 2 then m0 * p1 * p1 else m0 * p1
  let p2min := p1 + 2
  let m1_min := if a2 == 2 then m1 * p2min * p2min * (p1 + 4) else m1 * p2min * (p1 + 4)
  if 10 ^ 21 ≤ m1_min then true
  else
    let s1 := if a1 == 2 then s0 * (p1 * p1 + p1 + 1) else s0 * (p1 + 1)
    allList (allList (checkOne_a3eq1 a2 m1 s1 p1)) L2

-- Checker for a3 = 2 case (e79 = 1, a1 = 1, a2 = 1)
private def checkOne_a3eq2 (m1 s1 p1 p2 : ℕ) : Bool :=
  if p2 ≤ p1 then true
  else
    let m2 := m1 * p2
    let p3m := p2 + 2
    if 10 ^ 21 ≤ m2 * p3m * p3m then true
    else
      let s2 := s1 * (p2 + 1)
      if 2 * m2 ≤ s2 then true
      else if s2 * (p3m * p3m + p3m + 1) ≤ 2 * m2 * p3m * p3m then true
      else
        let A := 2 * m2 - s2
        let q := s2 / A + 1
        A * q * q != s2 * q + (s2 - 6)

private def checkP1_a3eq2 (m0 s0 : ℕ) (p1 : ℕ) : Bool :=
  let m1 := m0 * p1
  if 10 ^ 21 ≤ m1 * (p1 + 2) * (p1 + 4) * (p1 + 4) then true
  else
    let s1 := s0 * (p1 + 1)
    allList (allList (checkOne_a3eq2 m1 s1 p1)) P2_1_chunks

-- 15 kernel-checked shards
private lemma shard_e79_3_e6 :
    allList (allList (checkP1_a3eq1 1 1 (3 ^ 6 * 7 * 11 * 19 * 79 ^ 3) (1093 * 8 * 12 * 20 * 499360) P2_1_chunks)) P1_1_chunks = true := by decide
private lemma shard_e79_3_e7 :
    allList (allList (checkP1_a3eq1 1 1 (3 ^ 7 * 7 * 11 * 19 * 79 ^ 3) (3280 * 8 * 12 * 20 * 499360) P2_1_chunks)) P1_1_chunks = true := by decide
private lemma shard_e79_3_e8 :
    allList (allList (checkP1_a3eq1 1 1 (3 ^ 8 * 7 * 11 * 19 * 79 ^ 3) (9841 * 8 * 12 * 20 * 499360) P2_1_chunks)) P1_1_chunks = true := by decide

private lemma shard_a1_2_e6 :
    allList (allList (checkP1_a3eq1 2 1 (3 ^ 6 * 7 * 11 * 19 * 79) (1093 * 8 * 12 * 20 * 80) P2_1_chunks)) P1_2_chunks = true := by decide
private lemma shard_a1_2_e7 :
    allList (allList (checkP1_a3eq1 2 1 (3 ^ 7 * 7 * 11 * 19 * 79) (3280 * 8 * 12 * 20 * 80) P2_1_chunks)) P1_2_chunks = true := by decide
private lemma shard_a1_2_e8 :
    allList (allList (checkP1_a3eq1 2 1 (3 ^ 8 * 7 * 11 * 19 * 79) (9841 * 8 * 12 * 20 * 80) P2_1_chunks)) P1_2_chunks = true := by decide
private lemma shard_a1_2_e10 :
    allList (allList (checkP1_a3eq1 2 1 (3 ^ 10 * 7 * 11 * 19 * 79) (88573 * 8 * 12 * 20 * 80) P2_1_chunks)) P1_2_chunks = true := by decide

private lemma shard_a2_2_e6 :
    allList (allList (checkP1_a3eq1 1 2 (3 ^ 6 * 7 * 11 * 19 * 79) (1093 * 8 * 12 * 20 * 80) P2_2_chunks)) P1_1_chunks = true := by decide
private lemma shard_a2_2_e7 :
    allList (allList (checkP1_a3eq1 1 2 (3 ^ 7 * 7 * 11 * 19 * 79) (3280 * 8 * 12 * 20 * 80) P2_2_chunks)) P1_1_chunks = true := by decide
private lemma shard_a2_2_e8 :
    allList (allList (checkP1_a3eq1 1 2 (3 ^ 8 * 7 * 11 * 19 * 79) (9841 * 8 * 12 * 20 * 80) P2_2_chunks)) P1_1_chunks = true := by decide
private lemma shard_a2_2_e10 :
    allList (allList (checkP1_a3eq1 1 2 (3 ^ 10 * 7 * 11 * 19 * 79) (88573 * 8 * 12 * 20 * 80) P2_2_chunks)) P1_1_chunks = true := by decide

private lemma shard_a3_2_e6 :
    allList (allList (checkP1_a3eq2 (3 ^ 6 * 7 * 11 * 19 * 79) (1093 * 8 * 12 * 20 * 80))) P1_1_chunks = true := by decide
private lemma shard_a3_2_e7 :
    allList (allList (checkP1_a3eq2 (3 ^ 7 * 7 * 11 * 19 * 79) (3280 * 8 * 12 * 20 * 80))) P1_1_chunks = true := by decide
private lemma shard_a3_2_e8 :
    allList (allList (checkP1_a3eq2 (3 ^ 8 * 7 * 11 * 19 * 79) (9841 * 8 * 12 * 20 * 80))) P1_1_chunks = true := by decide
private lemma shard_a3_2_e10 :
    allList (allList (checkP1_a3eq2 (3 ^ 10 * 7 * 11 * 19 * 79) (88573 * 8 * 12 * 20 * 80))) P1_1_chunks = true := by decide

-- Soundness bridges from the shard booleans to False
private lemma reject_a3eq1 {a1 a2 m0 s0 p1 p2 p3 : ℕ} {L1 L2 : List (List ℕ)}
    (hchk : allList (allList (checkP1_a3eq1 a1 a2 m0 s0 L2)) L1 = true)
    (hp1_mem : ∃ c ∈ L1, p1 ∈ c) (hp2_mem : ∃ c ∈ L2, p2 ∈ c)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (_ha1 : a1 = 1 ∨ a1 = 2) (ha2 : a2 = 1 ∨ a2 = 2)
    (hm2_eq : let m1 := if a1 == 2 then m0 * p1 * p1 else m0 * p1
              let m2 := if a2 == 2 then m1 * p2 * p2 else m1 * p2
              m2 * p3 < 10 ^ 21)
    (hs2_def : let m1 := if a1 == 2 then m0 * p1 * p1 else m0 * p1
               let m2 := if a2 == 2 then m1 * p2 * p2 else m1 * p2
               let s1 := if a1 == 2 then s0 * (p1 * p1 + p1 + 1) else s0 * (p1 + 1)
               let s2 := if a2 == 2 then s1 * (p2 * p2 + p2 + 1) else s1 * (p2 + 1)
               s2 < 2 * m2 ∧ s2 * (p3 + 1) = 2 * (m2 * p3) + 6) : False := by
  obtain ⟨c1, hc1, hp1c⟩ := hp1_mem
  obtain ⟨c2, hc2, hp2c⟩ := hp2_mem
  have h1 := allList_sound (allList_sound hchk c1 hc1) p1 hp1c
  set m1 := if a1 == 2 then m0 * p1 * p1 else m0 * p1
  set m2 := if a2 == 2 then m1 * p2 * p2 else m1 * p2
  set s1 := if a1 == 2 then s0 * (p1 * p1 + p1 + 1) else s0 * (p1 + 1)
  set s2 := if a2 == 2 then s1 * (p2 * p2 + p2 + 1) else s1 * (p2 + 1)
  have hm2_lt : m2 * (p2 + 2) < 10 ^ 21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left m2 hp23) hm2_eq
  have hm1_min_lt : (if a2 == 2 then m1 * (p1 + 2) * (p1 + 2) * (p1 + 4) else m1 * (p1 + 2) * (p1 + 4)) < 10 ^ 21 := by
    rcases ha2 with rfl | rfl
    · simp only [beq_iff_eq, OfNat.one_ne_ofNat, ↓reduceIte] at m2 hm2_lt ⊢
      have hle : m1 * (p1 + 2) * (p1 + 4) ≤ m1 * p2 * (p2 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m1 hp12) (by omega)
      exact lt_of_le_of_lt hle hm2_lt
    · simp only [beq_self_eq_true, ↓reduceIte] at m2 hm2_lt ⊢
      have hle : m1 * (p1 + 2) * (p1 + 2) * (p1 + 4) ≤ m1 * p2 * p2 * (p2 + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m1 hp12) hp12) (by omega)
      exact lt_of_le_of_lt hle hm2_lt
  simp only [checkP1_a3eq1] at h1
  have hnot1 : ¬ (10 ^ 21 ≤ if a2 == 2 then m1 * (p1 + 2) * (p1 + 2) * (p1 + 4) else m1 * (p1 + 2) * (p1 + 4)) := by omega
  change (if 10 ^ 21 ≤ (if a2 == 2 then m1 * (p1 + 2) * (p1 + 2) * (p1 + 4) else m1 * (p1 + 2) * (p1 + 4)) then true
    else allList (allList (checkOne_a3eq1 a2 m1 s1 p1)) L2) = true at h1
  rw [if_neg hnot1] at h1
  have h2 := allList_sound (allList_sound h1 c2 hc2) p2 hp2c
  simp only [checkOne_a3eq1] at h2
  have hnot_le : ¬ (p2 ≤ p1) := by omega
  rw [if_neg hnot_le] at h2
  change (if 10 ^ 21 ≤ m2 * (p2 + 2) then true else
    if 2 * m2 ≤ s2 then true else
    if s2 * (p2 + 3) ≤ 2 * m2 * (p2 + 2) then true else
    (s2 - 6) % (2 * m2 - s2) != 0) = true at h2
  have hnot2 : ¬ (10 ^ 21 ≤ m2 * (p2 + 2)) := by omega
  have hnot3 : ¬ (2 * m2 ≤ s2) := by omega
  have h1_lt : s2 < 2 * m2 := hs2_def.1
  have h2_eq : s2 * (p3 + 1) = 2 * (m2 * p3) + 6 := hs2_def.2
  have hs2_ab : 2 * m2 * (p2 + 2) < s2 * (p2 + 3) := by
    have hgt : 2 * m2 * p3 < s2 * (p3 + 1) := by linarith [h2_eq]
    have hmul : (2 * m2 * p3) * (p2 + 2) < (s2 * (p3 + 1)) * (p2 + 2) :=
      Nat.mul_lt_mul_of_pos_right hgt (by omega)
    have hmono : (p3 + 1) * (p2 + 2) ≤ p3 * (p2 + 3) := by nlinarith
    have hstep : (2 * m2 * (p2 + 2)) * p3 < (s2 * (p2 + 3)) * p3 := by
      calc (2 * m2 * (p2 + 2)) * p3 = (2 * m2 * p3) * (p2 + 2) := by ring
        _ < (s2 * (p3 + 1)) * (p2 + 2) := hmul
        _ = s2 * ((p3 + 1) * (p2 + 2)) := by ring
        _ ≤ s2 * (p3 * (p2 + 3)) := Nat.mul_le_mul_left s2 hmono
        _ = (s2 * (p2 + 3)) * p3 := by ring
    exact Nat.lt_of_mul_lt_mul_right hstep
  have hnot4 : ¬ (s2 * (p2 + 3) ≤ 2 * m2 * (p2 + 2)) := by omega
  rw [if_neg hnot2, if_neg hnot3, if_neg hnot4] at h2
  simp only [bne_iff_ne, ne_eq] at h2
  have hA_eq : (2 * m2 - s2) + s2 = 2 * m2 := Nat.sub_add_cancel (le_of_lt h1_lt)
  have h6 : 6 ≤ s2 := by nlinarith [h1_lt, h2_eq]
  have hs6 : (s2 - 6) + 6 = s2 := Nat.sub_add_cancel h6
  have hdiv : (2 * m2 - s2) * p3 = s2 - 6 := by nlinarith [hA_eq, h2_eq, hs6]
  have hmod0 : (s2 - 6) % (2 * m2 - s2) = 0 := by
    rw [← hdiv, Nat.mul_mod_right]
  exact h2 hmod0

private lemma reject_a3eq2 {m0 s0 p1 p2 p3 : ℕ}
    (hchk : allList (allList (checkP1_a3eq2 m0 s0)) P1_1_chunks = true)
    (hp1_mem : ∃ c ∈ P1_1_chunks, p1 ∈ c) (hp2_mem : ∃ c ∈ P2_1_chunks, p2 ∈ c)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_lt : m0 * p1 * p2 * (p3 * p3) < 10 ^ 21)
    (hm2_def : s0 * (p1 + 1) * (p2 + 1) < 2 * (m0 * p1 * p2))
    (hm3_def : s0 * (p1 + 1) * (p2 + 1) * (p3 + 1) < 2 * (m0 * p1 * p2 * p3))
    (hsig_eq : s0 * (p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) = 2 * (m0 * p1 * p2 * (p3 * p3)) + 6) : False := by
  obtain ⟨c1, hc1, hp1c⟩ := hp1_mem
  obtain ⟨c2, hc2, hp2c⟩ := hp2_mem
  have h1 := allList_sound (allList_sound hchk c1 hc1) p1 hp1c
  set m1 := m0 * p1
  set m2 := m1 * p2
  set s1 := s0 * (p1 + 1)
  set s2 := s1 * (p2 + 1)
  have hm2_lt : m2 * (p2 + 2) * (p2 + 2) < 10 ^ 21 := by
    have hle : m2 * (p2 + 2) * (p2 + 2) ≤ m2 * (p3 * p3) := by
      have : (p2 + 2) * (p2 + 2) ≤ p3 * p3 := Nat.mul_le_mul hp23 hp23
      calc m2 * (p2 + 2) * (p2 + 2) = m2 * ((p2 + 2) * (p2 + 2)) := by ring
        _ ≤ m2 * (p3 * p3) := Nat.mul_le_mul_left m2 this
    exact lt_of_le_of_lt hle hn_lt
  have hm1_lt : m1 * (p1 + 2) * (p1 + 4) * (p1 + 4) < 10 ^ 21 := by
    have hle : m1 * (p1 + 2) * (p1 + 4) * (p1 + 4) ≤ m1 * p2 * (p2 + 2) * (p2 + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m1 hp12) (by omega)) (by omega)
    exact lt_of_le_of_lt hle hm2_lt
  simp only [checkP1_a3eq2] at h1
  have hnot1 : ¬ (10 ^ 21 ≤ m1 * (p1 + 2) * (p1 + 4) * (p1 + 4)) := by omega
  change (if 10 ^ 21 ≤ m1 * (p1 + 2) * (p1 + 4) * (p1 + 4) then true
    else allList (allList (checkOne_a3eq2 m1 s1 p1)) P2_1_chunks) = true at h1
  rw [if_neg hnot1] at h1
  have h2 := allList_sound (allList_sound h1 c2 hc2) p2 hp2c
  simp only [checkOne_a3eq2] at h2
  have hnot_le : ¬ (p2 ≤ p1) := by omega
  rw [if_neg hnot_le] at h2
  change (if 10 ^ 21 ≤ m2 * (p2 + 2) * (p2 + 2) then true else
    if 2 * m2 ≤ s2 then true else
    if s2 * ((p2 + 2) * (p2 + 2) + (p2 + 2) + 1) ≤ 2 * m2 * (p2 + 2) * (p2 + 2) then true else
    let A := 2 * m2 - s2
    let q := s2 / A + 1
    A * q * q != s2 * q + (s2 - 6)) = true at h2
  have hnot2 : ¬ (10 ^ 21 ≤ m2 * (p2 + 2) * (p2 + 2)) := by omega
  have hnot3 : ¬ (2 * m2 ≤ s2) := by omega
  have hs2_ab : 2 * m2 * (p2 + 2) * (p2 + 2) < s2 * ((p2 + 2) * (p2 + 2) + (p2 + 2) + 1) := by
    have hmul : (2 * m2 * (p3 * p3)) * ((p2 + 2) * (p2 + 2)) <
        (s2 * (p3 * p3 + p3 + 1)) * ((p2 + 2) * (p2 + 2)) := by
      have hp22_pos : 0 < (p2 + 2) * (p2 + 2) := by positivity
      have hgt : 2 * m2 * (p3 * p3) < s2 * (p3 * p3 + p3 + 1) := by nlinarith [hsig_eq]
      exact Nat.mul_lt_mul_of_pos_right hgt hp22_pos
    have hmono : (p3 * p3 + p3 + 1) * ((p2 + 2) * (p2 + 2)) ≤
        (p3 * p3) * ((p2 + 2) * (p2 + 2) + (p2 + 2) + 1) := by
      have hdiff : (p3 * p3 + p3 + 1) * ((p2 + 2) * (p2 + 2)) +
          (p3 - (p2 + 2)) * (p3 * (p2 + 2) + p3 + (p2 + 2)) =
          (p3 * p3) * ((p2 + 2) * (p2 + 2) + (p2 + 2) + 1) := by
        zify [hp23]; ring
      omega
    have hstep : (2 * m2 * (p2 + 2) * (p2 + 2)) * (p3 * p3) <
        (s2 * ((p2 + 2) * (p2 + 2) + (p2 + 2) + 1)) * (p3 * p3) := by
      calc (2 * m2 * (p2 + 2) * (p2 + 2)) * (p3 * p3)
          = (2 * m2 * (p3 * p3)) * ((p2 + 2) * (p2 + 2)) := by ring
        _ < (s2 * (p3 * p3 + p3 + 1)) * ((p2 + 2) * (p2 + 2)) := hmul
        _ = s2 * ((p3 * p3 + p3 + 1) * ((p2 + 2) * (p2 + 2))) := by ring
        _ ≤ s2 * ((p3 * p3) * ((p2 + 2) * (p2 + 2) + (p2 + 2) + 1)) := Nat.mul_le_mul_left s2 hmono
        _ = (s2 * ((p2 + 2) * (p2 + 2) + (p2 + 2) + 1)) * (p3 * p3) := by ring
    exact Nat.lt_of_mul_lt_mul_right hstep
  have hnot4 : ¬ (s2 * ((p2 + 2) * (p2 + 2) + (p2 + 2) + 1) ≤ 2 * m2 * (p2 + 2) * (p2 + 2)) := by omega
  rw [if_neg hnot2, if_neg hnot3, if_neg hnot4] at h2
  dsimp only at h2
  simp only [bne_iff_ne, ne_eq] at h2
  set A := 2 * m2 - s2
  have hA_pos : 0 < A := by omega
  have hA_eq : A + s2 = 2 * m2 := Nat.sub_add_cancel (le_of_lt hm2_def)
  have h6 : 6 ≤ s2 := by
    have hle1 : s2 * p3 + s2 + 1 ≤ 2 * m2 * p3 := by linarith [hm3_def]
    have hle2 : (s2 * p3 + s2 + 1) * p3 ≤ (2 * m2 * p3) * p3 := Nat.mul_le_mul_right p3 hle1
    have hr1 : (s2 * p3 + s2 + 1) * p3 = s2 * (p3 * p3) + s2 * p3 + p3 := by ring
    have hr2 : (2 * m2 * p3) * p3 = 2 * (m2 * (p3 * p3)) := by ring
    have hr3 : s2 * (p3 * p3 + p3 + 1) = s2 * (p3 * p3) + s2 * p3 + s2 := by ring
    linarith [hsig_eq]
  have hs6 : (s2 - 6) + 6 = s2 := Nat.sub_add_cancel h6
  have hAp3_gt : s2 < A * p3 := by
    have hmulA : A * p3 + s2 * p3 = 2 * (m2 * p3) := by
      calc A * p3 + s2 * p3 = (A + s2) * p3 := by ring
        _ = (2 * m2) * p3 := by rw [hA_eq]
        _ = 2 * (m2 * p3) := by ring
    have hr : s2 * (p3 + 1) = s2 * p3 + s2 := by ring
    linarith [hm3_def]
  have hquad : A * p3 * p3 = s2 * p3 + (s2 - 6) := by
    have hmulA2 : A * p3 * p3 + s2 * (p3 * p3) = 2 * (m2 * (p3 * p3)) := by
      calc A * p3 * p3 + s2 * (p3 * p3) = (A + s2) * (p3 * p3) := by ring
        _ = (2 * m2) * (p3 * p3) := by rw [hA_eq]
        _ = 2 * (m2 * (p3 * p3)) := by ring
    have hr3 : s2 * (p3 * p3 + p3 + 1) = s2 * (p3 * p3) + s2 * p3 + s2 := by ring
    linarith [hsig_eq, hs6]
  have hAp3_lt : A * p3 < s2 + A := by
    have hsub : (A * p3 - s2) + s2 = A * p3 := Nat.sub_add_cancel (le_of_lt hAp3_gt)
    have hmul : (A * p3 - s2) * p3 = s2 - 6 := by
      have hmulS : (A * p3 - s2) * p3 + s2 * p3 = A * p3 * p3 := by
        calc (A * p3 - s2) * p3 + s2 * p3 = ((A * p3 - s2) + s2) * p3 := by ring
          _ = (A * p3) * p3 := by rw [hsub]
      linarith [hquad]
    have hlt_mul : (A * p3 - s2) * p3 < A * p3 := by omega
    have : A * p3 - s2 < A := Nat.lt_of_mul_lt_mul_right hlt_mul
    omega
  have hp3_eq : p3 = s2 / A + 1 := by
    have hdm := Nat.div_add_mod s2 A
    have hmlt := Nat.mod_lt s2 hA_pos
    have hmul_succ : A * (s2 / A + 1) = A * (s2 / A) + A := by ring
    have hge : A * (s2 / A + 1) ≤ A * p3 := by
      by_contra hlt
      have hle_div : A * p3 ≤ A * (s2 / A) := by
        have hstep : p3 ≤ s2 / A := by
          by_contra hgt
          have : s2 / A + 1 ≤ p3 := by omega
          have := Nat.mul_le_mul_left A this
          omega
        exact Nat.mul_le_mul_left A hstep
      omega
    have hle : A * p3 ≤ A * (s2 / A + 1) := by
      have hlt_add : A * p3 < A * (s2 / A + 2) := by
        have hmul2 : A * (s2 / A + 2) = A * (s2 / A) + A + A := by ring
        omega
      have hlt_p3 : p3 < s2 / A + 2 := Nat.lt_of_mul_lt_mul_left hlt_add
      exact Nat.mul_le_mul_left A (by omega)
    exact Nat.eq_of_mul_eq_mul_left hA_pos (le_antisymm hle hge)
  rw [← hp3_eq] at h2
  exact h2 hquad

/- ### Part 5: Modular closure lemmas for `Delta(n) >= 7` and `Delta(n) = 6` -/

private lemma dvd3_of_mod3_zero {x y : ℕ} (h : x % 3 = 0) (hd : x ∣ y) : y % 3 = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero h) hd)

private lemma mod3_mul3_eq (a b c : ℕ) :
    (a * b * c) % 3 = ((a % 3) * (b % 3) * (c % 3)) % 3 := by
  have h1 : (a * b * c) % 3 = (((a * b) % 3) * (c % 3)) % 3 := Nat.mul_mod (a * b) c 3
  have h2 : (a * b) % 3 = ((a % 3) * (b % 3)) % 3 := Nat.mul_mod a b 3
  have h3 : ((a % 3) * (b % 3) * (c % 3)) % 3 = (((a % 3) * (b % 3)) % 3 * ((c % 3) % 3)) % 3 :=
    Nat.mul_mod ((a % 3) * (b % 3)) (c % 3) 3
  rw [h1, h2, h3, Nat.mod_mod]

private lemma mod3_mul4_eq (a b c d : ℕ) :
    (a * b * c * d) % 3 = ((a % 3) * (b % 3) * (c % 3) * (d % 3)) % 3 := by
  have h1 : (a * b * c * d) % 3 = (((a * b * c) % 3) * (d % 3)) % 3 := Nat.mul_mod (a * b * c) d 3
  have h2 : (a * b * c) % 3 = ((a % 3) * (b % 3) * (c % 3)) % 3 := mod3_mul3_eq a b c
  have h3 : ((a % 3) * (b % 3) * (c % 3) * (d % 3)) % 3 =
      (((a % 3) * (b % 3) * (c % 3)) % 3 * ((d % 3) % 3)) % 3 :=
    Nat.mul_mod ((a % 3) * (b % 3) * (c % 3)) (d % 3) 3
  rw [h1, h2, h3, Nat.mod_mod]

private lemma sigmaPE_mod3_cases {p a : ℕ} (hp : p.Prime) (hgt : 3 < p)
    (ha : a = 1 ∨ a = 2 ∨ a = 3) (hnd : sigmaPE p a % 3 ≠ 0) :
    (a = 1 ∧ p % 3 = 1 ∧ sigmaPE p a % 3 = 2) ∨
    (a = 2 ∧ p % 3 = 2 ∧ sigmaPE p a % 3 = 1) ∨
    (a = 3 ∧ p % 3 = 1 ∧ sigmaPE p a % 3 = 1) := by
  have hp3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have hne0 : p % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    omega
  rcases ha with rfl | rfl | rfl
  · have hs : sigmaPE p 1 = p + 1 := by simp [sigmaPE]; ring
    rw [hs] at hnd ⊢
    rcases hp3 with h1 | h2
    · exact Or.inl ⟨rfl, h1, by omega⟩
    · omega
  · have hs : sigmaPE p 2 = p * p + p + 1 := by simp [sigmaPE]; ring
    rw [hs] at hnd ⊢
    have hpm : (p * p) % 3 = ((p % 3) * (p % 3)) % 3 := Nat.mul_mod p p 3
    rcases hp3 with h1 | h2
    · rw [h1] at hpm; omega
    · rw [h2] at hpm; exact Or.inr (Or.inl ⟨rfl, h2, by omega⟩)
  · have hs : sigmaPE p 3 = p * p * p + p * p + p + 1 := by simp [sigmaPE]; ring
    rw [hs] at hnd ⊢
    have hpm2 : (p * p) % 3 = ((p % 3) * (p % 3)) % 3 := Nat.mul_mod p p 3
    have hpm3 : (p * p * p) % 3 = (((p * p) % 3) * (p % 3)) % 3 := Nat.mul_mod (p * p) p 3
    rcases hp3 with h1 | h2
    · rw [h1] at hpm2 hpm3; simp only [hpm2] at hpm3; exact Or.inr (Or.inr ⟨rfl, h1, by omega⟩)
    · rw [h2] at hpm2 hpm3; simp only [hpm2] at hpm3; omega

private lemma deficient_sum_divisors {d : ℕ} (hd_pos : 0 < d) (hdef : d.Deficient) :
    ∑ x ∈ d.divisors, x < 2 * d := by
  have hsplit : ∑ x ∈ d.divisors, x = (∑ x ∈ d.properDivisors, x) + d := by
    rw [← Nat.insert_self_properDivisors hd_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  have hlt : ∑ x ∈ d.properDivisors, x < d := hdef
  omega

private lemma hm2_def_of_proper
    {e3 e79 p1 p2 p3 a1 a2 a3 n : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_401 : 401 ≤ p1) (hp12 : p1 + 2 ≤ p2) (ha3 : 0 < a3)
    (hn_eq : n = 3 ^ e3 * 7 * 11 * 19 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigmaPE 3 e3 * 8 * 12 * 20 * sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (3 ^ e3 * 7 * 11 * 19 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2) := by
  set m2 := 3 ^ e3 * 7 * 11 * 19 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2
  set L := [(3, e3), (7, 1), (11, 1), (19, 1), (79, e79), (p1, a1), (p2, a2)]
  have hLp : ∀ x ∈ L, x.1.Prime := by
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact hp1
    · exact hp2
  have hLpw : L.Pairwise (fun x y => x.1 < y.1) := by
    simp only [L, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, and_true, forall_eq, forall_eq_or_imp, false_implies]
    repeat (first | constructor | omega | intro _; trivial)
  have hsig_m2 := sum_divisors_pair_list L hLpw hLp
  have hprod_m2 : (L.map fun (p, e) => p ^ e).prod = m2 := by
    dsimp only [m2]; simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  rw [hprod_m2] at hsig_m2
  have hs_eq : ∑ d ∈ m2.divisors, d =
      sigmaPE 3 e3 * 8 * 12 * 20 * sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    rw [hsig_m2]
    simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have h7s : sigmaPE 7 1 = 8 := by decide
    have h11s : sigmaPE 11 1 = 12 := by decide
    have h19s : sigmaPE 19 1 = 20 := by decide
    rw [h7s, h11s, h19s]; ring
  have hm2_pos : 0 < m2 := by
    have hp1_pos := hp1.pos; have hp2_pos := hp2.pos; dsimp only [m2]; positivity
  have hpow3_ge2 : 2 ≤ p3 ^ a3 := le_trans hp3.two_le (by simpa using Nat.pow_le_pow_right hp3.pos ha3)
  have hm2_mem : m2 ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨p3 ^ a3, by rw [hn_eq]⟩, by
      rw [hn_eq]
      exact lt_of_lt_of_le (by omega : m2 < m2 * 2) (Nat.mul_le_mul_left m2 hpow3_ge2)⟩
  rw [← hs_eq]
  exact deficient_sum_divisors hm2_pos (hdef m2 hm2_mem)

private lemma hm3_def_of_proper
    {e3 p1 p2 p3 n : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_401 : 401 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hn_eq : n = 3 ^ e3 * 7 * 11 * 19 * 79 ^ 1 * p1 ^ 1 * p2 ^ 1 * p3 ^ 2)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigmaPE 3 e3 * 8 * 12 * 20 * 80 * (p1 + 1) * (p2 + 1) * (p3 + 1) <
      2 * (3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p2 * p3) := by
  set m3 := 3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p2 * p3
  set L := [(3, e3), (7, 1), (11, 1), (19, 1), (79, 1), (p1, 1), (p2, 1), (p3, 1)]
  have hLp : ∀ x ∈ L, x.1.Prime := by
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact hp1
    · exact hp2
    · exact hp3
  have hLpw : L.Pairwise (fun x y => x.1 < y.1) := by
    simp only [L, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, and_true, forall_eq, forall_eq_or_imp, false_implies]
    repeat (first | constructor | omega | intro _; trivial)
  have hsig_m3 := sum_divisors_pair_list L hLpw hLp
  have hprod_m3 : (L.map fun (p, e) => p ^ e).prod = m3 := by
    dsimp only [m3]; simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  rw [hprod_m3] at hsig_m3
  have hs_eq : ∑ d ∈ m3.divisors, d =
      sigmaPE 3 e3 * 8 * 12 * 20 * 80 * (p1 + 1) * (p2 + 1) * (p3 + 1) := by
    rw [hsig_m3]
    simp only [L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have h7s : sigmaPE 7 1 = 8 := by decide
    have h11s : sigmaPE 11 1 = 12 := by decide
    have h19s : sigmaPE 19 1 = 20 := by decide
    have h79s : sigmaPE 79 1 = 80 := by decide
    have h1s : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
    rw [h7s, h11s, h19s, h79s, h1s, h1s, h1s]; ring
  have hm3_pos : 0 < m3 := by
    have hp1_pos := hp1.pos; have hp2_pos := hp2.pos; have hp3_pos := hp3.pos
    dsimp only [m3]; positivity
  have hm3_eq_n : n = m3 * p3 := by rw [hn_eq]; dsimp only [m3]; ring
  have hm3_mem : m3 ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨p3, hm3_eq_n⟩, by
      rw [hm3_eq_n]
      exact lt_of_lt_of_le (by omega : m3 < m3 * 2) (Nat.mul_le_mul_left m3 hp3.two_le)⟩
  rw [← hs_eq]
  exact deficient_sum_divisors hm3_pos (hdef m3 hm3_mem)

private lemma close_399_ge7
    {e3 e79 p1 p2 p3 a1 a2 a3 n : ℕ}
    (he3 : 5 ≤ e3) (he79 : 1 ≤ e79)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_401 : 401 ≤ p1) (hp2_409 : 409 ≤ p2) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp1_hi : p1 < 967) (hp2_hi : p2 < 3279) (hp3_hi : p3 < 217097404)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (_ha3 : 0 < a3)
    (hn_eq : n = 3 ^ e3 * 7 * 11 * 19 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_pos : 0 < n) (hAb_div : 2 * n < ∑ d ∈ n.divisors, d)
    (h2Δ_lt_n : 2 * ((∑ d ∈ n.divisors, d) - 2 * n) < n)
    (hge7 : 7 ≤ (∑ d ∈ n.divisors, d) - 2 * n)
    (hweird : n.Weird) : False := by
  have hpow79 : 79 ≤ 79 ^ e79 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 79) he79
  have hpow1 : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1.pos ha1
  have hpow2 : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2.pos ha2
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  set k := e3 - 5
  have he3_eq : e3 = k + 5 := by omega
  set M1 := 3 ^ k * 355509
  set M2 := M1 * 79 ^ e79
  set M3 := M2 * p1 ^ a1
  set M4 := M3 * p2 ^ a2
  have hM1_eq : M1 = 3 ^ e3 * 7 * 11 * 19 := by
    dsimp only [M1]; rw [he3_eq, pow_add]; ring
  have hM1_pos : 0 < M1 := by dsimp only [M1]; positivity
  have hM2_pos : 0 < M2 := by dsimp only [M2]; positivity
  have hM3_pos : 0 < M3 := by dsimp only [M3]; positivity
  have hM4_pos : 0 < M4 := by dsimp only [M4]; positivity
  have hcov1 : ∀ t, 7 ≤ t → t ≤ 3 ^ k * 343364 → ∃ T ⊆ M1.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_three_pow k
  have hU1_ge : 343364 ≤ 3 ^ k * 343364 := by
    have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    nlinarith
  have hnd_M1 : ∀ q : ℕ, q.Prime → 19 < q → ¬ q ∣ M1 := by
    intro q hq hgt hd
    rw [hM1_eq] at hd
    rcases hq.dvd_mul.mp hd with h1 | h19
    · rcases hq.dvd_mul.mp h1 with h2 | h11
      · rcases hq.dvd_mul.mp h2 with h3 | h7
        · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h3); omega
        · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h7; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h11; omega
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h19; omega
  have hnd79 : ¬ 79 ∣ M1 := hnd_M1 79 (by norm_num) (by decide)
  have hcov2 : ∀ t, 7 ≤ t → t ≤ (3 ^ k * 343364) * 79 ^ e79 → ∃ T ⊆ M2.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow hM1_pos (by decide) (by decide) hnd79 (by omega) hcov1 e79
  have hU2_ge : 27125756 ≤ (3 ^ k * 343364) * 79 ^ e79 := by
    have : 343364 * 79 ≤ (3 ^ k * 343364) * 79 ^ e79 := Nat.mul_le_mul hU1_ge hpow79
    omega
  have hndp1 : ¬ p1 ∣ M2 := by
    intro hd; rcases hp1.dvd_mul.mp hd with h1 | h2
    · exact hnd_M1 p1 hp1 (by omega) h1
    · have := (Nat.prime_dvd_prime_iff_eq hp1 (by norm_num)).mp (hp1.dvd_of_dvd_pow h2); omega
  have hcov3 : ∀ t, 7 ≤ t → t ≤ (3 ^ k * 343364) * 79 ^ e79 * p1 ^ a1 → ∃ T ⊆ M3.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow hM2_pos (by omega) (by decide) hndp1 (by omega) hcov2 a1
  have hU3_ge : 10877428156 ≤ (3 ^ k * 343364) * 79 ^ e79 * p1 ^ a1 := by
    have : 27125756 * 401 ≤ (3 ^ k * 343364) * 79 ^ e79 * p1 ^ a1 :=
      Nat.mul_le_mul hU2_ge (le_trans hp1_401 hpow1)
    omega
  have hndp2 : ¬ p2 ∣ M3 := by
    intro hd; rcases hp2.dvd_mul.mp hd with h1 | h2
    · rcases hp2.dvd_mul.mp h1 with h1a | h1b
      · exact hnd_M1 p2 hp2 (by omega) h1a
      · have := (Nat.prime_dvd_prime_iff_eq hp2 (by norm_num)).mp (hp2.dvd_of_dvd_pow h1b); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp2 hp1).mp (hp2.dvd_of_dvd_pow h2); omega
  have hcov4 : ∀ t, 7 ≤ t → t ≤ (3 ^ k * 343364) * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 →
      ∃ T ⊆ M4.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow hM3_pos (by omega) (by decide) hndp2 (by omega) hcov3 a2
  have hU4_ge : 4448868115804 ≤ (3 ^ k * 343364) * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 := by
    have : 10877428156 * 409 ≤ (3 ^ k * 343364) * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 :=
      Nat.mul_le_mul hU3_ge (le_trans hp2_409 hpow2)
    omega
  have hndp3 : ¬ p3 ∣ M4 := by
    intro hd; rcases hp3.dvd_mul.mp hd with h1 | h2
    · rcases hp3.dvd_mul.mp h1 with h1a | h1b
      · rcases hp3.dvd_mul.mp h1a with h1a1 | h1a2
        · exact hnd_M1 p3 hp3 (by omega) h1a1
        · have := (Nat.prime_dvd_prime_iff_eq hp3 (by norm_num)).mp (hp3.dvd_of_dvd_pow h1a2); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp3 hp1).mp (hp3.dvd_of_dvd_pow h1b); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp3 hp2).mp (hp3.dvd_of_dvd_pow h2); omega
  have hcov5 : ∀ t, 7 ≤ t → t ≤ (3 ^ k * 343364) * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 →
      ∃ T ⊆ (M4 * p3 ^ a3).properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow hM4_pos (by omega) (by decide) hndp3 (by omega) hcov4 a3
  have hM4p3 : M4 * p3 ^ a3 = n := by
    dsimp only [M4, M3, M2]; rw [hM1_eq, hn_eq]
  have hΔ_le : Δ ≤ (3 ^ k * 343364) * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    have hratio : n ≤ 2 * ((3 ^ k * 343364) * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
      rw [← hM4p3]
      dsimp only [M4, M3, M2, M1]
      have h1 : (355509 : ℕ) ≤ 2 * 343364 := by decide
      have hmul := Nat.mul_le_mul_right (3 ^ k * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) h1
      calc 3 ^ k * 355509 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
          = 355509 * (3 ^ k * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
        _ ≤ (2 * 343364) * (3 ^ k * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := hmul
        _ = 2 * ((3 ^ k * 343364) * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
    omega
  obtain ⟨T, hT, hs⟩ := hcov5 Δ hge7 hΔ_le
  rw [hM4p3] at hT
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)

private lemma close_case_B
    {e3 p1 p2 p3 n : ℕ}
    (he3_cases : e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 10)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_401 : 401 ≤ p1) (hp2_409 : 409 ≤ p2) (hp1_hi : p1 < 967) (hp2_hi : p2 < 3279)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp1m : p1 % 3 = 2) (hp2m : p2 % 3 = 1)
    (hn_eq : n = 3 ^ e3 * 7 * 11 * 19 * 79 ^ 1 * p1 ^ 2 * p2 ^ 1 * p3 ^ 1)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      sigmaPE 3 e3 * 8 * 12 * 20 * sigmaPE 79 1 * sigmaPE p1 2 * sigmaPE p2 1 * sigmaPE p3 1)
    (hn_lt : n < 10 ^ 21) (hsig_2n6 : ∑ d ∈ n.divisors, d = 2 * n + 6)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hm1_mem := mem_P1_2 hp1 hp1_401 hp1_hi hp1m
  have hm2_mem := mem_P2_1 hp2 hp2_409 hp2_hi hp2m
  have hm2_def0 := hm2_def_of_proper hp1 hp2 hp3 hp1_401 hp12 (by decide) hn_eq hdef
  have h79s : sigmaPE 79 1 = 80 := by decide
  have h1s : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
  have h2s : sigmaPE p1 2 = p1 * p1 + p1 + 1 := by simp [sigmaPE]; ring
  have hm2_def : sigmaPE 3 e3 * 8 * 12 * 20 * 80 * (p1 * p1 + p1 + 1) * (p2 + 1) <
      2 * (3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p1 * p2) := by
    rw [h79s, h2s, h1s] at hm2_def0
    have hr : 3 ^ e3 * 7 * 11 * 19 * 79 ^ 1 * p1 ^ 2 * p2 ^ 1 =
        3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p1 * p2 := by ring
    rwa [hr] at hm2_def0
  have hn_lt' : 3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p1 * p2 * p3 < 10 ^ 21 := by
    have heq : 3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p1 * p2 * p3 = n := by rw [hn_eq]; ring
    rwa [heq]
  have hsig_2n6' : sigmaPE 3 e3 * 8 * 12 * 20 * 80 * (p1 * p1 + p1 + 1) * (p2 + 1) * (p3 + 1) =
      2 * (3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p1 * p2 * p3) + 6 := by
    rw [hsig_eq, h79s, h2s, h1s, h1s, hn_eq] at hsig_2n6
    linarith [show 3 ^ e3 * 7 * 11 * 19 * 79 ^ 1 * p1 ^ 2 * p2 ^ 1 * p3 ^ 1 =
      3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p1 * p2 * p3 by ring]
  rcases he3_cases with rfl | rfl | rfl | rfl
  · have hs3 : sigmaPE 3 6 = 1093 := by decide
    rw [hs3] at hm2_def hsig_2n6'
    exact reject_a3eq1 shard_a1_2_e6 hm1_mem hm2_mem hp12 hp23 (Or.inr rfl) (Or.inl rfl) hn_lt' ⟨hm2_def, hsig_2n6'⟩
  · have hs3 : sigmaPE 3 7 = 3280 := by decide
    rw [hs3] at hm2_def hsig_2n6'
    exact reject_a3eq1 shard_a1_2_e7 hm1_mem hm2_mem hp12 hp23 (Or.inr rfl) (Or.inl rfl) hn_lt' ⟨hm2_def, hsig_2n6'⟩
  · have hs3 : sigmaPE 3 8 = 9841 := by decide
    rw [hs3] at hm2_def hsig_2n6'
    exact reject_a3eq1 shard_a1_2_e8 hm1_mem hm2_mem hp12 hp23 (Or.inr rfl) (Or.inl rfl) hn_lt' ⟨hm2_def, hsig_2n6'⟩
  · have hs3 : sigmaPE 3 10 = 88573 := by decide
    rw [hs3] at hm2_def hsig_2n6'
    exact reject_a3eq1 shard_a1_2_e10 hm1_mem hm2_mem hp12 hp23 (Or.inr rfl) (Or.inl rfl) hn_lt' ⟨hm2_def, hsig_2n6'⟩

private lemma close_case_C
    {e3 p1 p2 p3 n : ℕ}
    (he3_cases : e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 10)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_401 : 401 ≤ p1) (hp2_409 : 409 ≤ p2) (hp1_hi : p1 < 967) (hp2_hi : p2 < 3279)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp1m : p1 % 3 = 1) (hp2m : p2 % 3 = 2)
    (hn_eq : n = 3 ^ e3 * 7 * 11 * 19 * 79 ^ 1 * p1 ^ 1 * p2 ^ 2 * p3 ^ 1)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      sigmaPE 3 e3 * 8 * 12 * 20 * sigmaPE 79 1 * sigmaPE p1 1 * sigmaPE p2 2 * sigmaPE p3 1)
    (hn_lt : n < 10 ^ 21) (hsig_2n6 : ∑ d ∈ n.divisors, d = 2 * n + 6)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hm1_mem := mem_P1_1 hp1 hp1_401 hp1_hi hp1m
  have hm2_mem := mem_P2_2 hp2 hp2_409 hp2_hi hp2m
  have hm2_def0 := hm2_def_of_proper hp1 hp2 hp3 hp1_401 hp12 (by decide) hn_eq hdef
  have h79s : sigmaPE 79 1 = 80 := by decide
  have h1s : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
  have h2s : sigmaPE p2 2 = p2 * p2 + p2 + 1 := by simp [sigmaPE]; ring
  have hm2_def : sigmaPE 3 e3 * 8 * 12 * 20 * 80 * (p1 + 1) * (p2 * p2 + p2 + 1) <
      2 * (3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p2 * p2) := by
    rw [h79s, h1s, h2s] at hm2_def0
    have hr : 3 ^ e3 * 7 * 11 * 19 * 79 ^ 1 * p1 ^ 1 * p2 ^ 2 =
        3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p2 * p2 := by ring
    rwa [hr] at hm2_def0
  have hn_lt' : 3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p2 * p2 * p3 < 10 ^ 21 := by
    have heq : 3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p2 * p2 * p3 = n := by rw [hn_eq]; ring
    rwa [heq]
  have hsig_2n6' : sigmaPE 3 e3 * 8 * 12 * 20 * 80 * (p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1) =
      2 * (3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p2 * p2 * p3) + 6 := by
    rw [hsig_eq, h79s, h1s, h2s, h1s, hn_eq] at hsig_2n6
    linarith [show 3 ^ e3 * 7 * 11 * 19 * 79 ^ 1 * p1 ^ 1 * p2 ^ 2 * p3 ^ 1 =
      3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p2 * p2 * p3 by ring]
  rcases he3_cases with rfl | rfl | rfl | rfl
  · have hs3 : sigmaPE 3 6 = 1093 := by decide
    rw [hs3] at hm2_def hsig_2n6'
    exact reject_a3eq1 shard_a2_2_e6 hm1_mem hm2_mem hp12 hp23 (Or.inl rfl) (Or.inr rfl) hn_lt' ⟨hm2_def, hsig_2n6'⟩
  · have hs3 : sigmaPE 3 7 = 3280 := by decide
    rw [hs3] at hm2_def hsig_2n6'
    exact reject_a3eq1 shard_a2_2_e7 hm1_mem hm2_mem hp12 hp23 (Or.inl rfl) (Or.inr rfl) hn_lt' ⟨hm2_def, hsig_2n6'⟩
  · have hs3 : sigmaPE 3 8 = 9841 := by decide
    rw [hs3] at hm2_def hsig_2n6'
    exact reject_a3eq1 shard_a2_2_e8 hm1_mem hm2_mem hp12 hp23 (Or.inl rfl) (Or.inr rfl) hn_lt' ⟨hm2_def, hsig_2n6'⟩
  · have hs3 : sigmaPE 3 10 = 88573 := by decide
    rw [hs3] at hm2_def hsig_2n6'
    exact reject_a3eq1 shard_a2_2_e10 hm1_mem hm2_mem hp12 hp23 (Or.inl rfl) (Or.inr rfl) hn_lt' ⟨hm2_def, hsig_2n6'⟩

private lemma close_case_D
    {e3 p1 p2 p3 n : ℕ}
    (he3_cases : e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 10)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_401 : 401 ≤ p1) (hp2_409 : 409 ≤ p2) (hp1_hi : p1 < 967) (hp2_hi : p2 < 3279)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp1m : p1 % 3 = 1) (hp2m : p2 % 3 = 1)
    (hn_eq : n = 3 ^ e3 * 7 * 11 * 19 * 79 ^ 1 * p1 ^ 1 * p2 ^ 1 * p3 ^ 2)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      sigmaPE 3 e3 * 8 * 12 * 20 * sigmaPE 79 1 * sigmaPE p1 1 * sigmaPE p2 1 * sigmaPE p3 2)
    (hn_lt : n < 10 ^ 21) (hsig_2n6 : ∑ d ∈ n.divisors, d = 2 * n + 6)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hm1_mem := mem_P1_1 hp1 hp1_401 hp1_hi hp1m
  have hm2_mem := mem_P2_1 hp2 hp2_409 hp2_hi hp2m
  have hm2_def0 := hm2_def_of_proper hp1 hp2 hp3 hp1_401 hp12 (by decide) hn_eq hdef
  have hm3_def := hm3_def_of_proper hp1 hp2 hp3 hp1_401 hp12 hp23 hn_eq hdef
  have h79s : sigmaPE 79 1 = 80 := by decide
  have h1s : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
  have h2s : sigmaPE p3 2 = p3 * p3 + p3 + 1 := by simp [sigmaPE]; ring
  have hm2_def : sigmaPE 3 e3 * 8 * 12 * 20 * 80 * (p1 + 1) * (p2 + 1) <
      2 * (3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p2) := by
    rw [h79s, h1s, h1s] at hm2_def0
    have hr : 3 ^ e3 * 7 * 11 * 19 * 79 ^ 1 * p1 ^ 1 * p2 ^ 1 =
        3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p2 := by ring
    rwa [hr] at hm2_def0
  have hn_lt' : 3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p2 * (p3 * p3) < 10 ^ 21 := by
    have heq : 3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p2 * (p3 * p3) = n := by rw [hn_eq]; ring
    rwa [heq]
  have hsig_2n6' : sigmaPE 3 e3 * 8 * 12 * 20 * 80 * (p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) =
      2 * (3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p2 * (p3 * p3)) + 6 := by
    rw [hsig_eq, h79s, h1s, h1s, h2s, hn_eq] at hsig_2n6
    linarith [show 3 ^ e3 * 7 * 11 * 19 * 79 ^ 1 * p1 ^ 1 * p2 ^ 1 * p3 ^ 2 =
      3 ^ e3 * 7 * 11 * 19 * 79 * p1 * p2 * (p3 * p3) by ring]
  rcases he3_cases with rfl | rfl | rfl | rfl
  · have hs3 : sigmaPE 3 6 = 1093 := by decide
    rw [hs3] at hm2_def hm3_def hsig_2n6'
    exact reject_a3eq2 shard_a3_2_e6 hm1_mem hm2_mem hp12 hp23 hn_lt' hm2_def hm3_def hsig_2n6'
  · have hs3 : sigmaPE 3 7 = 3280 := by decide
    rw [hs3] at hm2_def hm3_def hsig_2n6'
    exact reject_a3eq2 shard_a3_2_e7 hm1_mem hm2_mem hp12 hp23 hn_lt' hm2_def hm3_def hsig_2n6'
  · have hs3 : sigmaPE 3 8 = 9841 := by decide
    rw [hs3] at hm2_def hm3_def hsig_2n6'
    exact reject_a3eq2 shard_a3_2_e8 hm1_mem hm2_mem hp12 hp23 hn_lt' hm2_def hm3_def hsig_2n6'
  · have hs3 : sigmaPE 3 10 = 88573 := by decide
    rw [hs3] at hm2_def hm3_def hsig_2n6'
    exact reject_a3eq2 shard_a3_2_e10 hm1_mem hm2_mem hp12 hp23 hn_lt' hm2_def hm3_def hsig_2n6'

private lemma close_delta6_e79_1
    {e3 p1 p2 p3 a1 a2 a3 n : ℕ}
    (he3_ge6 : 6 ≤ e3) (he3_ne9 : e3 ≠ 9) (he3_ne11 : e3 ≠ 11)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_401 : 401 ≤ p1) (hp2_409 : 409 ≤ p2) (hp3_419 : 419 ≤ p3)
    (hp1_hi : p1 < 967) (hp2_hi : p2 < 3279)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hmod1 : (a1 = 1 ∧ p1 % 3 = 1 ∧ sigmaPE p1 a1 % 3 = 2) ∨
      (a1 = 2 ∧ p1 % 3 = 2 ∧ sigmaPE p1 a1 % 3 = 1) ∨
      (a1 = 3 ∧ p1 % 3 = 1 ∧ sigmaPE p1 a1 % 3 = 1))
    (hmod2 : (a2 = 1 ∧ p2 % 3 = 1 ∧ sigmaPE p2 a2 % 3 = 2) ∨
      (a2 = 2 ∧ p2 % 3 = 2 ∧ sigmaPE p2 a2 % 3 = 1) ∨
      (a2 = 3 ∧ p2 % 3 = 1 ∧ sigmaPE p2 a2 % 3 = 1))
    (hmod3 : (a3 = 1 ∧ p3 % 3 = 1 ∧ sigmaPE p3 a3 % 3 = 2) ∨
      (a3 = 2 ∧ p3 % 3 = 2 ∧ sigmaPE p3 a3 % 3 = 1) ∨
      (a3 = 3 ∧ p3 % 3 = 1 ∧ sigmaPE p3 a3 % 3 = 1))
    (hmod3_prod : (sigmaPE 79 1 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) % 3 = 2)
    (hn_eq : n = 3 ^ e3 * 7 * 11 * 19 * 79 ^ 1 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      sigmaPE 3 e3 * 8 * 12 * 20 * sigmaPE 79 1 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < 10 ^ 21) (hsig_2n6 : ∑ d ∈ n.divisors, d = 2 * n + 6)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hpow3_6 : 3 ^ 6 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3_ge6
  have hpow1 : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1.pos ha1
  have hpow2 : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2.pos ha2
  have hpow3p : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3.pos ha3
  have h79_m3 : sigmaPE 79 1 % 3 = 2 := by decide
  have hprod_tail : (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) % 3 = 1 := by
    have h1 : (sigmaPE 79 1 * (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)) % 3 = 2 := by
      simpa only [mul_assoc] using hmod3_prod
    rw [Nat.mul_mod, h79_m3] at h1
    omega
  have hno_cube : (409 ≤ p1) → (421 ≤ p2) → (433 ≤ p3) →
      (a1 = 3 ∨ a2 = 3 ∨ a3 = 3) → False := by
    intro h1 h2 h3 hcub
    have h10 : 10 ^ 21 ≤ 3 ^ 6 * 7 * 11 * 19 * 79 * 409 ^ 3 * 421 * 433 := by norm_num
    rcases hcub with rfl | rfl | rfl
    · have hlb : 3 ^ 6 * 7 * 11 * 19 * 79 * 409 ^ 3 * 421 * 433 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 hpow3_6)))
          (by decide : 79 ≤ 79 ^ 1)) (Nat.pow_le_pow_left h1 3)) (le_trans h2 hpow2)) (le_trans h3 hpow3p)
      omega
    · have hlb : 3 ^ 6 * 7 * 11 * 19 * 79 * 409 * 421 ^ 3 * 433 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 hpow3_6)))
          (by decide : 79 ≤ 79 ^ 1)) (le_trans h1 hpow1)) (Nat.pow_le_pow_left h2 3)) (le_trans h3 hpow3p)
      have hcmp : 3 ^ 6 * 7 * 11 * 19 * 79 * 409 ^ 3 * 421 * 433 ≤
          3 ^ 6 * 7 * 11 * 19 * 79 * 409 * 421 ^ 3 * 433 := by norm_num
      omega
    · have hlb : 3 ^ 6 * 7 * 11 * 19 * 79 * 409 * 421 * 433 ^ 3 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 hpow3_6)))
          (by decide : 79 ≤ 79 ^ 1)) (le_trans h1 hpow1)) (le_trans h2 hpow2)) (Nat.pow_le_pow_left h3 3)
      have hcmp : 3 ^ 6 * 7 * 11 * 19 * 79 * 409 ^ 3 * 421 * 433 ≤
          3 ^ 6 * 7 * 11 * 19 * 79 * 409 * 421 * 433 ^ 3 := by norm_num
      omega
  have hnot_all_ge2 : ¬ (2 ≤ a1 ∧ 2 ≤ a2 ∧ 2 ≤ a3) := by
    intro ⟨h1, h2, h3⟩
    have hlb : 3 ^ 6 * 7 * 11 * 19 * 79 * 401 ^ 2 * 409 ^ 2 * 419 ^ 2 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 hpow3_6)))
        (by decide : 79 ≤ 79 ^ 1)) (le_trans (Nat.pow_le_pow_left hp1_401 2) (Nat.pow_le_pow_right hp1.pos h1)))
        (le_trans (Nat.pow_le_pow_left hp2_409 2) (Nat.pow_le_pow_right hp2.pos h2)))
        (le_trans (Nat.pow_le_pow_left hp3_419 2) (Nat.pow_le_pow_right hp3.pos h3))
    have h10 : 10 ^ 21 ≤ 3 ^ 6 * 7 * 11 * 19 * 79 * 401 ^ 2 * 409 ^ 2 * 419 ^ 2 := by norm_num
    omega
  have he3_small_sq : (2 ≤ a1 ∨ 2 ≤ a2 ∨ 2 ≤ a3) → e3 = 6 ∨ e3 = 7 ∨ e3 = 8 ∨ e3 = 10 := by
    intro hsq
    have hle11 : e3 ≤ 11 := by
      by_contra hgt
      have h3_12 : 3 ^ 12 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) (by omega)
      have h10 : 10 ^ 21 ≤ 3 ^ 12 * 7 * 11 * 19 * 79 * 401 ^ 2 * 409 * 419 := by norm_num
      rcases hsq with h1 | h2 | h3
      · have hlb : 3 ^ 12 * 7 * 11 * 19 * 79 * 401 ^ 2 * 409 * 419 ≤ n := by
          rw [hn_eq]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 h3_12)))
            (by decide : 79 ≤ 79 ^ 1)) (le_trans (Nat.pow_le_pow_left hp1_401 2) (Nat.pow_le_pow_right hp1.pos h1)))
            (le_trans hp2_409 hpow2)) (le_trans hp3_419 hpow3p)
        omega
      · have hlb : 3 ^ 12 * 7 * 11 * 19 * 79 * 401 * 409 ^ 2 * 419 ≤ n := by
          rw [hn_eq]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 h3_12)))
            (by decide : 79 ≤ 79 ^ 1)) (le_trans hp1_401 hpow1))
            (le_trans (Nat.pow_le_pow_left hp2_409 2) (Nat.pow_le_pow_right hp2.pos h2)))
            (le_trans hp3_419 hpow3p)
        have hcmp : 3 ^ 12 * 7 * 11 * 19 * 79 * 401 ^ 2 * 409 * 419 ≤
            3 ^ 12 * 7 * 11 * 19 * 79 * 401 * 409 ^ 2 * 419 := by norm_num
        omega
      · have hlb : 3 ^ 12 * 7 * 11 * 19 * 79 * 401 * 409 * 419 ^ 2 ≤ n := by
          rw [hn_eq]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 h3_12)))
            (by decide : 79 ≤ 79 ^ 1)) (le_trans hp1_401 hpow1)) (le_trans hp2_409 hpow2))
            (le_trans (Nat.pow_le_pow_left hp3_419 2) (Nat.pow_le_pow_right hp3.pos h3))
        have hcmp : 3 ^ 12 * 7 * 11 * 19 * 79 * 401 ^ 2 * 409 * 419 ≤
            3 ^ 12 * 7 * 11 * 19 * 79 * 401 * 409 * 419 ^ 2 := by norm_num
        omega
    omega
  rw [mod3_mul3_eq] at hprod_tail
  rcases hmod1 with ⟨rfl, hp1m, hs1m⟩ | ⟨rfl, hp1m, hs1m⟩ | ⟨rfl, hp1m, hs1m⟩ <;>
  rcases hmod2 with ⟨rfl, hp2m, hs2m⟩ | ⟨rfl, hp2m, hs2m⟩ | ⟨rfl, hp2m, hs2m⟩ <;>
  rcases hmod3 with ⟨rfl, hp3m, hs3m⟩ | ⟨rfl, hp3m, hs3m⟩ | ⟨rfl, hp3m, hs3m⟩
  · rw [hs1m, hs2m, hs3m] at hprod_tail; simp at hprod_tail
  · exact close_case_D (he3_small_sq (Or.inr (Or.inr le_rfl))) hp1 hp2 hp3 hp1_401 hp2_409 hp1_hi hp2_hi
      hp12 hp23 hp1m hp2m hn_eq hsig_eq hn_lt hsig_2n6 hdef
  · have h1 := prime_ge_409_mod1 hp1 hp1_401 hp1m
    have h2 := prime_ge_421_mod1 hp2 (by omega) hp2m
    have h3 := prime_ge_433_mod1 hp3 (by omega) hp3m
    exact hno_cube h1 h2 h3 (Or.inr (Or.inr rfl))
  · exact close_case_C (he3_small_sq (Or.inr (Or.inl le_rfl))) hp1 hp2 hp3 hp1_401 hp2_409 hp1_hi hp2_hi
      hp12 hp23 hp1m hp2m hn_eq hsig_eq hn_lt hsig_2n6 hdef
  · rw [hs1m, hs2m, hs3m] at hprod_tail; simp at hprod_tail
  · rw [hs1m, hs2m, hs3m] at hprod_tail; simp at hprod_tail
  · have h1 := prime_ge_409_mod1 hp1 hp1_401 hp1m
    have h2 := prime_ge_421_mod1 hp2 (by omega) hp2m
    have h3 := prime_ge_433_mod1 hp3 (by omega) hp3m
    exact hno_cube h1 h2 h3 (Or.inr (Or.inl rfl))
  · rw [hs1m, hs2m, hs3m] at hprod_tail; simp at hprod_tail
  · rw [hs1m, hs2m, hs3m] at hprod_tail; simp at hprod_tail
  · exact close_case_B (he3_small_sq (Or.inl le_rfl)) hp1 hp2 hp3 hp1_401 hp2_409 hp1_hi hp2_hi
      hp12 hp23 hp1m hp2m hn_eq hsig_eq hn_lt hsig_2n6 hdef
  · rw [hs1m, hs2m, hs3m] at hprod_tail; simp at hprod_tail
  · rw [hs1m, hs2m, hs3m] at hprod_tail; simp at hprod_tail
  · rw [hs1m, hs2m, hs3m] at hprod_tail; simp at hprod_tail
  · exact hnot_all_ge2 ⟨by decide, by decide, by decide⟩
  · exact hnot_all_ge2 ⟨by decide, by decide, by decide⟩
  · rw [hs1m, hs2m, hs3m] at hprod_tail; simp at hprod_tail
  · exact hnot_all_ge2 ⟨by decide, by decide, by decide⟩
  · exact hnot_all_ge2 ⟨by decide, by decide, by decide⟩
  · have h1 := prime_ge_409_mod1 hp1 hp1_401 hp1m
    have h2 := prime_ge_421_mod1 hp2 (by omega) hp2m
    have h3 := prime_ge_433_mod1 hp3 (by omega) hp3m
    exact hno_cube h1 h2 h3 (Or.inl rfl)
  · rw [hs1m, hs2m, hs3m] at hprod_tail; simp at hprod_tail
  · rw [hs1m, hs2m, hs3m] at hprod_tail; simp at hprod_tail
  · rw [hs1m, hs2m, hs3m] at hprod_tail; simp at hprod_tail
  · exact hnot_all_ge2 ⟨by decide, by decide, by decide⟩
  · exact hnot_all_ge2 ⟨by decide, by decide, by decide⟩
  · rw [hs1m, hs2m, hs3m] at hprod_tail; simp at hprod_tail
  · exact hnot_all_ge2 ⟨by decide, by decide, by decide⟩
  · exact hnot_all_ge2 ⟨by decide, by decide, by decide⟩

private lemma close_delta6_e79_3
    {e3 p1 p2 p3 a1 a2 a3 n : ℕ}
    (he3_ge6 : 6 ≤ e3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_401 : 401 ≤ p1) (hp2_409 : 409 ≤ p2) (hp3_419 : 419 ≤ p3)
    (hp1_hi : p1 < 967) (hp2_hi : p2 < 3279)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hmod1 : (a1 = 1 ∧ p1 % 3 = 1 ∧ sigmaPE p1 a1 % 3 = 2) ∨
      (a1 = 2 ∧ p1 % 3 = 2 ∧ sigmaPE p1 a1 % 3 = 1) ∨
      (a1 = 3 ∧ p1 % 3 = 1 ∧ sigmaPE p1 a1 % 3 = 1))
    (hmod2 : (a2 = 1 ∧ p2 % 3 = 1 ∧ sigmaPE p2 a2 % 3 = 2) ∨
      (a2 = 2 ∧ p2 % 3 = 2 ∧ sigmaPE p2 a2 % 3 = 1) ∨
      (a2 = 3 ∧ p2 % 3 = 1 ∧ sigmaPE p2 a2 % 3 = 1))
    (hmod3 : (a3 = 1 ∧ p3 % 3 = 1 ∧ sigmaPE p3 a3 % 3 = 2) ∨
      (a3 = 2 ∧ p3 % 3 = 2 ∧ sigmaPE p3 a3 % 3 = 1) ∨
      (a3 = 3 ∧ p3 % 3 = 1 ∧ sigmaPE p3 a3 % 3 = 1))
    (hn_eq : n = 3 ^ e3 * 7 * 11 * 19 * 79 ^ 3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      sigmaPE 3 e3 * 8 * 12 * 20 * sigmaPE 79 3 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < 10 ^ 21) (hsig_2n6 : ∑ d ∈ n.divisors, d = 2 * n + 6)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hpow3_6 : 3 ^ 6 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3_ge6
  have hpow1 : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1.pos ha1
  have hpow2 : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2.pos ha2
  have hpow3p : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3.pos ha3
  have hsq_free : a1 = 1 ∧ a2 = 1 ∧ a3 = 1 := by
    have h10 : 10 ^ 21 ≤ 3 ^ 6 * 7 * 11 * 19 * 79 ^ 3 * 401 ^ 2 * 409 * 419 := by norm_num
    refine ⟨?_, ?_, ?_⟩
    · by_contra hne
      have hlb : 3 ^ 6 * 7 * 11 * 19 * 79 ^ 3 * 401 ^ 2 * 409 * 419 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 hpow3_6)))
          le_rfl) (le_trans (Nat.pow_le_pow_left hp1_401 2) (Nat.pow_le_pow_right hp1.pos (by omega))))
          (le_trans hp2_409 hpow2)) (le_trans hp3_419 hpow3p)
      omega
    · by_contra hne
      have hlb : 3 ^ 6 * 7 * 11 * 19 * 79 ^ 3 * 401 * 409 ^ 2 * 419 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 hpow3_6)))
          le_rfl) (le_trans hp1_401 hpow1))
          (le_trans (Nat.pow_le_pow_left hp2_409 2) (Nat.pow_le_pow_right hp2.pos (by omega))))
          (le_trans hp3_419 hpow3p)
      have hcmp : 3 ^ 6 * 7 * 11 * 19 * 79 ^ 3 * 401 ^ 2 * 409 * 419 ≤
          3 ^ 6 * 7 * 11 * 19 * 79 ^ 3 * 401 * 409 ^ 2 * 419 := by norm_num
      omega
    · by_contra hne
      have hlb : 3 ^ 6 * 7 * 11 * 19 * 79 ^ 3 * 401 * 409 * 419 ^ 2 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 hpow3_6)))
          le_rfl) (le_trans hp1_401 hpow1)) (le_trans hp2_409 hpow2))
          (le_trans (Nat.pow_le_pow_left hp3_419 2) (Nat.pow_le_pow_right hp3.pos (by omega)))
      have hcmp : 3 ^ 6 * 7 * 11 * 19 * 79 ^ 3 * 401 ^ 2 * 409 * 419 ≤
          3 ^ 6 * 7 * 11 * 19 * 79 ^ 3 * 401 * 409 * 419 ^ 2 := by norm_num
      omega
  rcases hsq_free with ⟨rfl, rfl, rfl⟩
  rcases hmod1 with ⟨_, hp1m, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> try omega
  rcases hmod2 with ⟨_, hp2m, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> try omega
  rcases hmod3 with ⟨_, hp3m, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> try omega
  have h1_409 := prime_ge_409_mod1 hp1 hp1_401 hp1m
  have h2_421 := prime_ge_421_mod1 hp2 (by omega) hp2m
  have h3_433 := prime_ge_433_mod1 hp3 (by omega) hp3m
  have he3_le8 : e3 ≤ 8 := by
    by_contra hgt
    have h3_9 : 3 ^ 9 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) (by omega)
    have hlb : 3 ^ 9 * 7 * 11 * 19 * 79 ^ 3 * 409 * 421 * 433 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 h3_9)))
        le_rfl) (by simpa using h1_409)) (by simpa using h2_421)) (by simpa using h3_433)
    have h10 : 10 ^ 21 ≤ 3 ^ 9 * 7 * 11 * 19 * 79 ^ 3 * 409 * 421 * 433 := by norm_num
    omega
  have hm1_mem := mem_P1_1 hp1 hp1_401 hp1_hi hp1m
  have hm2_mem := mem_P2_1 hp2 hp2_409 hp2_hi hp2m
  have hm2_def0 := hm2_def_of_proper hp1 hp2 hp3 hp1_401 hp12 (by decide) hn_eq hdef
  have h79s : sigmaPE 79 3 = 499360 := by decide
  have h1s : ∀ q, sigmaPE q 1 = q + 1 := fun q => by simp [sigmaPE]; ring
  have hm2_def : sigmaPE 3 e3 * 8 * 12 * 20 * 499360 * (p1 + 1) * (p2 + 1) <
      2 * (3 ^ e3 * 7 * 11 * 19 * 79 ^ 3 * p1 * p2) := by
    rw [h79s, h1s, h1s] at hm2_def0
    have hr : 3 ^ e3 * 7 * 11 * 19 * 79 ^ 3 * p1 ^ 1 * p2 ^ 1 =
        3 ^ e3 * 7 * 11 * 19 * 79 ^ 3 * p1 * p2 := by ring
    rwa [hr] at hm2_def0
  have hn_lt' : 3 ^ e3 * 7 * 11 * 19 * 79 ^ 3 * p1 * p2 * p3 < 10 ^ 21 := by
    have heq : 3 ^ e3 * 7 * 11 * 19 * 79 ^ 3 * p1 * p2 * p3 = n := by rw [hn_eq]; ring
    rwa [heq]
  have hsig_2n6' : sigmaPE 3 e3 * 8 * 12 * 20 * 499360 * (p1 + 1) * (p2 + 1) * (p3 + 1) =
      2 * (3 ^ e3 * 7 * 11 * 19 * 79 ^ 3 * p1 * p2 * p3) + 6 := by
    rw [hsig_eq, h79s, h1s, h1s, h1s, hn_eq] at hsig_2n6
    linarith [show 3 ^ e3 * 7 * 11 * 19 * 79 ^ 3 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1 =
      3 ^ e3 * 7 * 11 * 19 * 79 ^ 3 * p1 * p2 * p3 by ring]
  have he3_cases : e3 = 6 ∨ e3 = 7 ∨ e3 = 8 := by omega
  rcases he3_cases with rfl | rfl | rfl
  · have hs3 : sigmaPE 3 6 = 1093 := by decide
    rw [hs3] at hm2_def hsig_2n6'
    exact reject_a3eq1 shard_e79_3_e6 hm1_mem hm2_mem hp12 hp23 (Or.inl rfl) (Or.inl rfl) hn_lt' ⟨hm2_def, hsig_2n6'⟩
  · have hs3 : sigmaPE 3 7 = 3280 := by decide
    rw [hs3] at hm2_def hsig_2n6'
    exact reject_a3eq1 shard_e79_3_e7 hm1_mem hm2_mem hp12 hp23 (Or.inl rfl) (Or.inl rfl) hn_lt' ⟨hm2_def, hsig_2n6'⟩
  · have hs3 : sigmaPE 3 8 = 9841 := by decide
    rw [hs3] at hm2_def hsig_2n6'
    exact reject_a3eq1 shard_e79_3_e8 hm1_mem hm2_mem hp12 hp23 (Or.inl rfl) (Or.inl rfl) hn_lt' ⟨hm2_def, hsig_2n6'⟩

private lemma close_delta6_e79_4
    {e3 p1 p2 p3 a1 a2 a3 n : ℕ}
    (he3_ge6 : 6 ≤ e3)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_401 : 401 ≤ p1) (hp2_409 : 409 ≤ p2) (hp3_419 : 419 ≤ p3)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hmod1 : (a1 = 1 ∧ p1 % 3 = 1 ∧ sigmaPE p1 a1 % 3 = 2) ∨
      (a1 = 2 ∧ p1 % 3 = 2 ∧ sigmaPE p1 a1 % 3 = 1) ∨
      (a1 = 3 ∧ p1 % 3 = 1 ∧ sigmaPE p1 a1 % 3 = 1))
    (hmod2 : (a2 = 1 ∧ p2 % 3 = 1 ∧ sigmaPE p2 a2 % 3 = 2) ∨
      (a2 = 2 ∧ p2 % 3 = 2 ∧ sigmaPE p2 a2 % 3 = 1) ∨
      (a2 = 3 ∧ p2 % 3 = 1 ∧ sigmaPE p2 a2 % 3 = 1))
    (hmod3 : (a3 = 1 ∧ p3 % 3 = 1 ∧ sigmaPE p3 a3 % 3 = 2) ∨
      (a3 = 2 ∧ p3 % 3 = 2 ∧ sigmaPE p3 a3 % 3 = 1) ∨
      (a3 = 3 ∧ p3 % 3 = 1 ∧ sigmaPE p3 a3 % 3 = 1))
    (hmod3_prod : (sigmaPE 79 4 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) % 3 = 2)
    (hn_eq : n = 3 ^ e3 * 7 * 11 * 19 * 79 ^ 4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hn_lt : n < 10 ^ 21) : False := by
  have hpow3_6 : 3 ^ 6 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3_ge6
  have hpow1 : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1.pos ha1
  have hpow2 : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2.pos ha2
  have hpow3p : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3.pos ha3
  have hsq_free : a1 = 1 ∧ a2 = 1 ∧ a3 = 1 := by
    have h10 : 10 ^ 21 ≤ 3 ^ 6 * 7 * 11 * 19 * 79 ^ 4 * 401 ^ 2 * 409 * 419 := by norm_num
    refine ⟨?_, ?_, ?_⟩
    · by_contra hne
      have hlb : 3 ^ 6 * 7 * 11 * 19 * 79 ^ 4 * 401 ^ 2 * 409 * 419 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 hpow3_6)))
          le_rfl) (le_trans (Nat.pow_le_pow_left hp1_401 2) (Nat.pow_le_pow_right hp1.pos (by omega))))
          (le_trans hp2_409 hpow2)) (le_trans hp3_419 hpow3p)
      omega
    · by_contra hne
      have hlb : 3 ^ 6 * 7 * 11 * 19 * 79 ^ 4 * 401 * 409 ^ 2 * 419 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 hpow3_6)))
          le_rfl) (le_trans hp1_401 hpow1))
          (le_trans (Nat.pow_le_pow_left hp2_409 2) (Nat.pow_le_pow_right hp2.pos (by omega))))
          (le_trans hp3_419 hpow3p)
      have hcmp : 3 ^ 6 * 7 * 11 * 19 * 79 ^ 4 * 401 ^ 2 * 409 * 419 ≤
          3 ^ 6 * 7 * 11 * 19 * 79 ^ 4 * 401 * 409 ^ 2 * 419 := by norm_num
      omega
    · by_contra hne
      have hlb : 3 ^ 6 * 7 * 11 * 19 * 79 ^ 4 * 401 * 409 * 419 ^ 2 ≤ n := by
        rw [hn_eq]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 hpow3_6)))
          le_rfl) (le_trans hp1_401 hpow1)) (le_trans hp2_409 hpow2))
          (le_trans (Nat.pow_le_pow_left hp3_419 2) (Nat.pow_le_pow_right hp3.pos (by omega)))
      have hcmp : 3 ^ 6 * 7 * 11 * 19 * 79 ^ 4 * 401 ^ 2 * 409 * 419 ≤
          3 ^ 6 * 7 * 11 * 19 * 79 ^ 4 * 401 * 409 * 419 ^ 2 := by norm_num
      omega
  rcases hsq_free with ⟨rfl, rfl, rfl⟩
  rcases hmod1 with ⟨_, _, hs1m⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> try omega
  rcases hmod2 with ⟨_, _, hs2m⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> try omega
  rcases hmod3 with ⟨_, _, hs3m⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> try omega
  have h79_m3 : sigmaPE 79 4 % 3 = 2 := by decide
  rw [mod3_mul4_eq, h79_m3, hs1m, hs2m, hs3m] at hmod3_prod
  simp at hmod3_prod

private lemma close_399_lt7
    {e3 e79 p1 p2 p3 a1 a2 a3 n : ℕ}
    (he3 : 5 ≤ e3) (he79 : 1 ≤ e79)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_401 : 401 ≤ p1) (hp2_409 : 409 ≤ p2) (hp3_419 : 419 ≤ p3)
    (hp1_hi : p1 < 967) (hp2_hi : p2 < 3279)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hn_eq : n = 3 ^ e3 * 7 * 11 * 19 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      sigmaPE 3 e3 * 8 * 12 * 20 * sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < 10 ^ 21) (hAb_div : 2 * n < ∑ d ∈ n.divisors, d)
    (hlt7 : ¬ 7 ≤ (∑ d ∈ n.divisors, d) - 2 * n)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hpow3 : 3 ^ 5 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3
  have hpow79 : 79 ≤ 79 ^ e79 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 79) he79
  have hpow1 : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1.pos ha1
  have hpow2 : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2.pos ha2
  have hpow3p : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3.pos ha3
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]
    exact ⟨sigmaPE 3 e3 * 2 * 12 * 20 * sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have hn_odd : Odd n := by
    rw [hn_eq]
    have h3o : Odd (3 ^ e3) := Odd.pow (by decide)
    have h79o : Odd (79 ^ e79) := Odd.pow (by decide)
    have hp1o : Odd (p1 ^ a1) := Odd.pow (hp1.odd_of_ne_two (by omega))
    have hp2o : Odd (p2 ^ a2) := Odd.pow (hp2.odd_of_ne_two (by omega))
    have hp3o : Odd (p3 ^ a3) := Odd.pow (hp3.odd_of_ne_two (by omega))
    exact ((((((h3o.mul (by decide)).mul (by decide)).mul (by decide)).mul h79o).mul hp1o).mul hp2o).mul hp3o
  have h3_sig : 3 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]
    exact ⟨sigmaPE 3 e3 * 8 * 4 * 20 * sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have h9_n : 9 ∣ n := by
    rw [hn_eq]
    have h32 : 9 ∣ 3 ^ e3 := by
      have : e3 = (e3 - 2) + 2 := by omega
      rw [this, pow_add]; exact ⟨3 ^ (e3 - 2), by ring⟩
    rcases h32 with ⟨c, hc⟩
    exact ⟨c * 7 * 11 * 19 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hc]; ring⟩
  have hsig_2n6 : ∑ d ∈ n.divisors, d = 2 * n + 6 := by
    rcases h4_sig with ⟨k4, hk4⟩
    rcases hn_odd with ⟨ko, hko⟩
    rcases h3_sig with ⟨k3, hk3⟩
    rcases h9_n with ⟨k9, hk9⟩
    omega
  have h7_ndvd : ¬ 7 ∣ sigmaPE 3 e3 := by
    intro hd
    have h7s : 7 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      rcases hd with ⟨c, hc⟩
      exact ⟨c * 8 * 12 * 20 * sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hc]; ring⟩
    have h7n : 7 ∣ n := by
      rw [hn_eq]; exact ⟨3 ^ e3 * 11 * 19 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by ring⟩
    rcases h7s with ⟨a, ha⟩; rcases h7n with ⟨b, hb⟩; omega
  have h11_ndvd : ¬ 11 ∣ sigmaPE 3 e3 := by
    intro hd
    have h11s : 11 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      rcases hd with ⟨c, hc⟩
      exact ⟨c * 8 * 12 * 20 * sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hc]; ring⟩
    have h11n : 11 ∣ n := by
      rw [hn_eq]; exact ⟨3 ^ e3 * 7 * 19 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by ring⟩
    rcases h11s with ⟨a, ha⟩; rcases h11n with ⟨b, hb⟩; omega
  have he3_ne5 : e3 ≠ 5 := fun h => h7_ndvd (by subst h; decide)
  have he3_ne9 : e3 ≠ 9 := fun h => h11_ndvd (by subst h; decide)
  have he3_ne11 : e3 ≠ 11 := fun h => h7_ndvd (by subst h; decide)
  have he3_ge6 : 6 ≤ e3 := by omega
  have hpow3_6 : 3 ^ 6 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3_ge6
  have hmod3_prod : (sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) % 3 = 2 := by
    have hsig_div3 : (sigmaPE 3 e3 * 640 * (sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)) % 3 = 2 := by
      rcases h9_n with ⟨k9, hk9⟩
      have h3mul : 3 * (sigmaPE 3 e3 * 640 * (sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)) =
          3 * (6 * k9 + 2) := by
        have : ∑ d ∈ n.divisors, d = 3 * (6 * k9 + 2) := by omega
        rw [hsig_eq] at this
        linarith
      have hcancel := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3mul
      omega
    rw [Nat.mul_mod, Nat.mul_mod (sigmaPE 3 e3) 640, sigmaPE_three_mod3 e3] at hsig_div3
    norm_num at hsig_div3
    exact hsig_div3
  have he79_le4 : e79 ≤ 4 := by
    by_contra hgt
    have h79_5 : 79 ^ 5 ≤ 79 ^ e79 := Nat.pow_le_pow_right (by decide) (by omega)
    have hlb : 3 ^ 5 * 7 * 11 * 19 * 79 ^ 5 * 401 * 409 * 419 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 hpow3)))
        h79_5) (le_trans hp1_401 hpow1)) (le_trans hp2_409 hpow2)) (le_trans hp3_419 hpow3p)
    have h10 : 10 ^ 21 ≤ 3 ^ 5 * 7 * 11 * 19 * 79 ^ 5 * 401 * 409 * 419 := by norm_num
    omega
  have he79_ne2 : e79 ≠ 2 := by
    intro h; subst h
    have h0 : (sigmaPE 79 2 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) % 3 = 0 :=
      dvd3_of_mod3_zero (by decide : sigmaPE 79 2 % 3 = 0)
        ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    omega
  have ha1_le3 : a1 ≤ 3 := by
    by_contra hgt
    have h4 : 401 ^ 4 ≤ p1 ^ a1 :=
      le_trans (Nat.pow_le_pow_left hp1_401 4) (Nat.pow_le_pow_right hp1.pos (by omega))
    have hlb : 3 ^ 6 * 7 * 11 * 19 * 79 * 401 ^ 4 * 409 * 419 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 hpow3_6)))
        hpow79) h4) (le_trans hp2_409 hpow2)) (le_trans hp3_419 hpow3p)
    have h10 : 10 ^ 21 ≤ 3 ^ 6 * 7 * 11 * 19 * 79 * 401 ^ 4 * 409 * 419 := by norm_num
    omega
  have ha2_le3 : a2 ≤ 3 := by
    by_contra hgt
    have h4 : 401 ^ 4 ≤ p2 ^ a2 :=
      le_trans (Nat.pow_le_pow_left (by omega : 401 ≤ p2) 4) (Nat.pow_le_pow_right hp2.pos (by omega))
    have hlb : 3 ^ 6 * 7 * 11 * 19 * 79 * 401 * 401 ^ 4 * 419 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 hpow3_6)))
        hpow79) (le_trans hp1_401 hpow1)) h4) (le_trans hp3_419 hpow3p)
    have h10 : 10 ^ 21 ≤ 3 ^ 6 * 7 * 11 * 19 * 79 * 401 * 401 ^ 4 * 419 := by norm_num
    omega
  have ha3_le3 : a3 ≤ 3 := by
    by_contra hgt
    have h4 : 401 ^ 4 ≤ p3 ^ a3 :=
      le_trans (Nat.pow_le_pow_left (by omega : 401 ≤ p3) 4) (Nat.pow_le_pow_right hp3.pos (by omega))
    have hlb : 3 ^ 6 * 7 * 11 * 19 * 79 * 401 * 409 * 401 ^ 4 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 hpow3_6)))
        hpow79) (le_trans hp1_401 hpow1)) (le_trans hp2_409 hpow2)) h4
    have h10 : 10 ^ 21 ≤ 3 ^ 6 * 7 * 11 * 19 * 79 * 401 * 409 * 401 ^ 4 := by norm_num
    omega
  have hnz1 : sigmaPE p1 a1 % 3 ≠ 0 := by
    intro h0
    have hzero : (sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) % 3 = 0 :=
      dvd3_of_mod3_zero h0 ⟨sigmaPE 79 e79 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
    omega
  have hnz2 : sigmaPE p2 a2 % 3 ≠ 0 := by
    intro h0
    have hzero : (sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) % 3 = 0 :=
      dvd3_of_mod3_zero h0 ⟨sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p3 a3, by ring⟩
    omega
  have hnz3 : sigmaPE p3 a3 % 3 ≠ 0 := by
    intro h0
    have hzero : (sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) % 3 = 0 :=
      dvd3_of_mod3_zero h0 ⟨sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2, by ring⟩
    omega
  have hmod1 := sigmaPE_mod3_cases hp1 (by omega) (by omega) hnz1
  have hmod2 := sigmaPE_mod3_cases hp2 (by omega) (by omega) hnz2
  have hmod3 := sigmaPE_mod3_cases hp3 (by omega) (by omega) hnz3
  have he79_cases : e79 = 1 ∨ e79 = 3 ∨ e79 = 4 := by omega
  rcases he79_cases with rfl | rfl | rfl
  · exact close_delta6_e79_1 he3_ge6 he3_ne9 he3_ne11 hp1 hp2 hp3 hp1_401 hp2_409 hp3_419
      hp1_hi hp2_hi hp12 hp23 ha1 ha2 ha3 hmod1 hmod2 hmod3 hmod3_prod hn_eq hsig_eq hn_lt hsig_2n6 hdef
  · exact close_delta6_e79_3 he3_ge6 hp1 hp2 hp3 hp1_401 hp2_409 hp3_419
      hp1_hi hp2_hi hp12 hp23 ha1 ha2 ha3 hmod1 hmod2 hmod3 hn_eq hsig_eq hn_lt hsig_2n6 hdef
  · exact close_delta6_e79_4 he3_ge6 hp1 hp2 hp3 hp1_401 hp2_409 hp3_419
      ha1 ha2 ha3 hmod1 hmod2 hmod3 hmod3_prod hn_eq hn_lt

private lemma close_399_h2
    {e3 e79 p1 p2 p3 a1 a2 a3 n : ℕ}
    (he3 : 5 ≤ e3) (he79 : 1 ≤ e79)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime)
    (hp1_399 : 399 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hn_eq : n = 3 ^ e3 * 7 * 11 * 19 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
    (hsig_eq : ∑ d ∈ n.divisors, d =
      sigmaPE 3 e3 * 8 * 12 * 20 * sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hn_lt : n < 10 ^ 21) (hweird : n.Weird)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have hp1_401 : 401 ≤ p1 := prime_ge_401 hp1 hp1_399
  have hp2_409 : 409 ≤ p2 := prime_ge_409 hp2 (by omega)
  have hp3_419 : 419 ≤ p3 := prime_ge_419 hp3 (by omega)
  have hn_pos : 0 < n := by rw [hn_eq]; positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hgeo_prod : ∀ b1 b2 b3 : ℕ, 2 ≤ b1 → b1 ≤ p1 → 2 ≤ b2 → b2 ≤ p2 → 2 ≤ b3 → b3 ≤ p3 →
      (∑ d ∈ n.divisors, d) * (2 * 7 * 11 * 19 * 78 * (b1 - 1) * (b2 - 1) * (b3 - 1)) <
      n * (3 * 8 * 12 * 20 * 79 * b1 * b2 * b3) := by
    intro b1 b2 b3 hb1 h1 hb2 h2 hb3 h3
    have h3g : 2 * sigmaPE 3 e3 < 3 * 3 ^ e3 := sigmaPE_lt_geo (p := 3) (by decide)
    have h79g : 78 * sigmaPE 79 e79 < 79 * 79 ^ e79 := sigmaPE_lt_geo (p := 79) (by decide)
    have hp1g : (b1 - 1) * sigmaPE p1 a1 < b1 * p1 ^ a1 := sigmaPE_lt_bound hb1 h1
    have hp2g : (b2 - 1) * sigmaPE p2 a2 < b2 * p2 ^ a2 := sigmaPE_lt_bound hb2 h2
    have hp3g : (b3 - 1) * sigmaPE p3 a3 < b3 * p3 ^ a3 := sigmaPE_lt_bound hb3 h3
    have hmul5 : (2 * sigmaPE 3 e3) * (78 * sigmaPE 79 e79) * ((b1 - 1) * sigmaPE p1 a1) *
        ((b2 - 1) * sigmaPE p2 a2) * ((b3 - 1) * sigmaPE p3 a3) <
        (3 * 3 ^ e3) * (79 * 79 ^ e79) * (b1 * p1 ^ a1) * (b2 * p2 ^ a2) * (b3 * p3 ^ a3) := by
      have hsp_pos : ∀ p a : ℕ, 0 < sigmaPE p a := fun p a => by
        induction a with
        | zero => simp [sigmaPE]
        | succ k ih => change 0 < sigmaPE p k + p ^ (k + 1); omega
      have hA := Nat.mul_lt_mul_of_lt_of_le' h3g (le_of_lt h79g) (Nat.mul_pos (by decide) (hsp_pos 79 e79))
      have hB := Nat.mul_lt_mul_of_lt_of_le' hA (le_of_lt hp1g) (Nat.mul_pos (by omega) (hsp_pos p1 a1))
      have hC := Nat.mul_lt_mul_of_lt_of_le' hB (le_of_lt hp2g) (Nat.mul_pos (by omega) (hsp_pos p2 a2))
      exact Nat.mul_lt_mul_of_lt_of_le' hC (le_of_lt hp3g) (Nat.mul_pos (by omega) (hsp_pos p3 a3))
    have hmul_pos : 0 < 7 * 11 * 19 * (8 * 12 * 20) := by decide
    have hfull := Nat.mul_lt_mul_of_pos_left hmul5 hmul_pos
    rw [hsig_eq, hn_eq]
    calc (sigmaPE 3 e3 * 8 * 12 * 20 * sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
            (2 * 7 * 11 * 19 * 78 * (b1 - 1) * (b2 - 1) * (b3 - 1))
        = (7 * 11 * 19 * (8 * 12 * 20)) * ((2 * sigmaPE 3 e3) * (78 * sigmaPE 79 e79) *
            ((b1 - 1) * sigmaPE p1 a1) * ((b2 - 1) * sigmaPE p2 a2) * ((b3 - 1) * sigmaPE p3 a3)) := by ring
      _ < (7 * 11 * 19 * (8 * 12 * 20)) * ((3 * 3 ^ e3) * (79 * 79 ^ e79) *
            (b1 * p1 ^ a1) * (b2 * p2 ^ a2) * (b3 * p3 ^ a3)) := hfull
      _ = (3 ^ e3 * 7 * 11 * 19 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
            (3 * 8 * 12 * 20 * 79 * b1 * b2 * b3) := by ring
  have hp1_hi : p1 < 967 := by
    by_contra hge
    have hlt := hgeo_prod 967 969 971 (by decide) (by omega) (by decide) (by omega) (by decide) (by omega)
    have hconst : 3 * 8 * 12 * 20 * 79 * 967 * 969 * 971 ≤
        2 * (2 * 7 * 11 * 19 * 78 * (967 - 1) * (969 - 1) * (971 - 1)) := by norm_num
    have h2 : (2 * n) * (2 * 7 * 11 * 19 * 78 * (967 - 1) * (969 - 1) * (971 - 1)) <
        (∑ d ∈ n.divisors, d) * (2 * 7 * 11 * 19 * 78 * (967 - 1) * (969 - 1) * (971 - 1)) :=
      Nat.mul_lt_mul_of_pos_right hAb_div (by decide)
    have h3 : n * (3 * 8 * 12 * 20 * 79 * 967 * 969 * 971) ≤
        (2 * n) * (2 * 7 * 11 * 19 * 78 * (967 - 1) * (969 - 1) * (971 - 1)) := by
      calc n * (3 * 8 * 12 * 20 * 79 * 967 * 969 * 971)
          ≤ n * (2 * (2 * 7 * 11 * 19 * 78 * (967 - 1) * (969 - 1) * (971 - 1))) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (2 * 7 * 11 * 19 * 78 * (967 - 1) * (969 - 1) * (971 - 1)) := by ring
    omega
  have hp2_hi : p2 < 3279 := by
    by_contra hge
    have hlt := hgeo_prod 401 3279 3281 (by decide) hp1_401 (by decide) (by omega) (by decide) (by omega)
    have hconst : 3 * 8 * 12 * 20 * 79 * 401 * 3279 * 3281 ≤
        2 * (2 * 7 * 11 * 19 * 78 * (401 - 1) * (3279 - 1) * (3281 - 1)) := by norm_num
    have h2 : (2 * n) * (2 * 7 * 11 * 19 * 78 * (401 - 1) * (3279 - 1) * (3281 - 1)) <
        (∑ d ∈ n.divisors, d) * (2 * 7 * 11 * 19 * 78 * (401 - 1) * (3279 - 1) * (3281 - 1)) :=
      Nat.mul_lt_mul_of_pos_right hAb_div (by decide)
    have h3 : n * (3 * 8 * 12 * 20 * 79 * 401 * 3279 * 3281) ≤
        (2 * n) * (2 * 7 * 11 * 19 * 78 * (401 - 1) * (3279 - 1) * (3281 - 1)) := by
      calc n * (3 * 8 * 12 * 20 * 79 * 401 * 3279 * 3281)
          ≤ n * (2 * (2 * 7 * 11 * 19 * 78 * (401 - 1) * (3279 - 1) * (3281 - 1))) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (2 * 7 * 11 * 19 * 78 * (401 - 1) * (3279 - 1) * (3281 - 1)) := by ring
    omega
  have hpow3 : 3 ^ 5 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3
  have hpow79 : 79 ≤ 79 ^ e79 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 79) he79
  have hpow1 : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1.pos ha1
  have hpow2 : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2.pos ha2
  have hpow3p : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3.pos ha3
  have hp3_hi : p3 < 217097404 := by
    by_contra hge
    have hlb : 3 ^ 5 * 7 * 11 * 19 * 79 * 401 * 409 * 217097404 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right 19 (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_right 7 hpow3)))
        hpow79) (le_trans hp1_401 hpow1)) (le_trans hp2_409 hpow2)) (le_trans (by omega : 217097404 ≤ p3) hpow3p)
    have h10 : 10 ^ 21 ≤ 3 ^ 5 * 7 * 11 * 19 * 79 * 401 * 409 * 217097404 := by norm_num
    omega
  have h2Δ_lt_n : 2 * ((∑ d ∈ n.divisors, d) - 2 * n) < n := by
    have hlt := hgeo_prod 401 409 419 (by decide) hp1_401 (by decide) hp2_409 (by decide) hp3_419
    have hconst : 2 * (3 * 8 * 12 * 20 * 79 * 401 * 409 * 419) <
        5 * (2 * 7 * 11 * 19 * 78 * (401 - 1) * (409 - 1) * (419 - 1)) := by norm_num
    have hmul : (2 * ∑ d ∈ n.divisors, d) * (2 * 7 * 11 * 19 * 78 * (401 - 1) * (409 - 1) * (419 - 1)) <
        (5 * n) * (2 * 7 * 11 * 19 * 78 * (401 - 1) * (409 - 1) * (419 - 1)) := by
      calc (2 * ∑ d ∈ n.divisors, d) * (2 * 7 * 11 * 19 * 78 * (401 - 1) * (409 - 1) * (419 - 1))
          = 2 * ((∑ d ∈ n.divisors, d) * (2 * 7 * 11 * 19 * 78 * (401 - 1) * (409 - 1) * (419 - 1))) := by ring
        _ < 2 * (n * (3 * 8 * 12 * 20 * 79 * 401 * 409 * 419)) := Nat.mul_lt_mul_of_pos_left hlt (by decide)
        _ = n * (2 * (3 * 8 * 12 * 20 * 79 * 401 * 409 * 419)) := by ring
        _ < n * (5 * (2 * 7 * 11 * 19 * 78 * (401 - 1) * (409 - 1) * (419 - 1))) := Nat.mul_lt_mul_of_pos_left hconst hn_pos
        _ = (5 * n) * (2 * 7 * 11 * 19 * 78 * (401 - 1) * (409 - 1) * (419 - 1)) := by ring
    have h2 : 2 * (∑ d ∈ n.divisors, d) < 5 * n := Nat.lt_of_mul_lt_mul_right hmul
    omega
  by_cases hge7 : 7 ≤ (∑ d ∈ n.divisors, d) - 2 * n
  · exact close_399_ge7 he3 he79 hp1 hp2 hp3 hp1_401 hp2_409 hp12 hp23 hp1_hi hp2_hi hp3_hi
      ha1 ha2 ha3 hn_eq hn_pos hAb_div h2Δ_lt_n hge7 hweird
  · exact close_399_lt7 he3 he79 hp1 hp2 hp3 hp1_401 hp2_409 hp3_419 hp1_hi hp2_hi hp12 hp23
      ha1 ha2 ha3 hn_eq hsig_eq hn_lt hAb_div hge7 hdef

private theorem h2_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro xs ys ⟨hslots, htail, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hdef
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨x1, e3⟩, xs1, hx1, h1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h1 with ⟨⟨x2, e7⟩, xs2, hx2, h2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h2 with ⟨⟨x3, e11⟩, xs3, hx3, h3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h3 with ⟨⟨x4, e19⟩, xs4, hx4, h4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h4 with ⟨⟨x5, e79⟩, xs5, hx5, h5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp h5 with rfl
  have hx1_eq : x1 = 3 := hx1.2.1.symm
  have he3_lo : 5 ≤ e3 := hx1.2.2.1
  have hx2_eq : x2 = 7 := hx2.2.1.symm
  have he7_eq : e7 = 1 := (hx2.2.2.2 rfl).symm
  have hx3_eq : x3 = 11 := hx3.2.1.symm
  have he11_eq : e11 = 1 := (hx3.2.2.2 rfl).symm
  have hx4_eq : x4 = 19 := hx4.2.1.symm
  have he19_eq : e19 = 1 := (hx4.2.2.2 rfl).symm
  have hx5_eq : x5 = 79 := hx5.2.1.symm
  have he79_lo : 1 ≤ e79 := hx5.2.2.1
  subst hx1_eq; subst hx2_eq; subst he7_eq; subst hx3_eq; subst he11_eq
  subst hx4_eq; subst he19_eq; subst hx5_eq
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨hp1_399, _, hp1_p, _, ha1_pos, hp12, _, hp2_p, _, ha2_pos, hp23, _, hp3_p, _, ha3_pos, _⟩ := htail
  have hn_eq : n = 3 ^ e3 * 7 * 11 * 19 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      sigmaPE 3 e3 * 8 * 12 * 20 * sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have hsig := sum_divisors_pair_list _ hpw hprimes
    change ∑ d ∈ n.divisors, d = _ at hsig
    rw [hsig]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have h7s : sigmaPE 7 1 = 8 := by decide
    have h11s : sigmaPE 11 1 = 12 := by decide
    have h19s : sigmaPE 19 1 = 20 := by decide
    rw [h7s, h11s, h19s]; ring
  exact close_399_h2 he3_lo he79_lo hp1_p hp2_p hp3_p hp1_399 hp12 hp23
    ha1_pos ha2_pos ha3_pos hn_eq hsig_eq hn_lt hweird hdef

end Erdos470Box399H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 :=
  Erdos470Box399H2.h2_proof
