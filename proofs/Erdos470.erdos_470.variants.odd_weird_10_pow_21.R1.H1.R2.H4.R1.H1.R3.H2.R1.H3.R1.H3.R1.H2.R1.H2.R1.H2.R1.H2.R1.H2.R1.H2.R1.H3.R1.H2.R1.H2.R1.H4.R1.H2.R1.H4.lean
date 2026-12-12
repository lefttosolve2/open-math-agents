import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/-!
Proof of H4 for Erdos problem 470 (odd weird numbers below 10^21):
  closes [(3, 4, false), (7, 1, true), (17, 2, true), (19, 1, false), (43, 1, false)] 83 5 (10 ^ 21)

Attribution:
- Mathematical background: Erdos problem 470 on odd weird numbers; computational search strategy
  of Wenjie Fang (There is no odd weird number below 10^21, arXiv:2207.12906).
- Defining reduction: R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.
- Formalization: self-contained Lean 4 proof adapting the proper-divisor interval-lifting,
  residue-lifting, and kernel-certified small-excess search framework from earlier checked
  bdolan02 Erdos 470 proofs.

Proof outline:
1. Composite exclusions yield 83 <= p1, 89 <= p2, 97 <= p3, 101 <= p4, 103 <= p5.
   Proper-divisor deficiency of M9 = n / p5^a5 gives 51 * Delta < n where Delta = sigma(n) - 2 * n.
2. Proper divisors of 3213 = 3^3 * 7 * 17 cover [24, 2523] as well as 10 = 1+9, 18 = 1+17,
   and 22 = 1+21. Residue lifts across 3^(e3 - 3) (using divisors of 119 = 7 * 17) and 17
   (using divisors of 189 = 27 * 7), followed by prime-power lifts across 19^e19, 43^e43, and
   p1^a1, ..., p5^a5 unconditionally cover [24, U] with 3213 * U = 2523 * n > 3213 * Delta,
   eliminating every Delta >= 24.
3. Since 4 | 8 = sigma(7) divides sigma(n) and n is odd, Delta = 2 (mod 4). Direct coverage of
   10, 18, and 22 on 3213 leaves Delta in {2, 6, 14}.
4. Size bounds below 10^21 enforce e3 <= 10, e19 <= 3, e43 <= 2, p4 < 3250, and
   (a1 - 1) + ... + (a5 - 1) < 2 (at most one squared tail prime, active only when
   M5 * P5_MIN * 83 < 10^21).
5. Precomputed strictly-sorted admissible prime lists up to 3250 (certified complete by
   59^2 = 3481 > 3250) and six kernel-verified shards exhaustively eliminate all remaining
   prefix exponents and 5-tail prime tuples (both all-unit and single-square tail patterns)
   via modular, deficiency, and exact last-prime divisibility checks.
-/

namespace Erdos470TenPrimeCut83_17SqH4

private def LIMIT : ℕ := 10 ^ 21
private def P5_MIN : ℕ := 83 * 89 * 97 * 101 * 103
private def M5_0 : ℕ := 81 * 7 * 289 * 19 * 43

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

private lemma prime_not_dvd_pow_of_lt {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hlt : p < q) :
    ¬ q ∣ p ^ e := by
  intro h
  have hd : q ∣ p := hq.dvd_of_dvd_pow h
  rcases hp.eq_one_or_self_of_dvd q hd with h1 | h2
  · exact hq.ne_one h1
  · omega

private lemma prime_not_dvd_mul {q a b : ℕ} (hq : q.Prime) (ha : ¬ q ∣ a) (hb : ¬ q ∣ b) :
    ¬ q ∣ a * b := fun h =>
  (hq.dvd_mul.mp h).elim ha hb

private lemma mod3_eq_one_of_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h3 : ¬ 3 ∣ p + 1) :
    p % 3 = 1 := by
  have h3p : p % 3 ≠ 0 := prime_mod_ne_zero_of_lt hp (by decide) hp3
  have h3' : (p + 1) % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  omega

private lemma mod6_eq_five_of_prime_sq {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (h3 : ¬ 3 ∣ q * q + q + 1) : q % 6 = 5 := by
  have h2 : q % 2 ≠ 0 := prime_mod_ne_zero_of_lt hq (by decide) (by omega)
  have h3q : q % 3 ≠ 0 := prime_mod_ne_zero_of_lt hq (by decide) hq3
  have hq3_ne1 : q % 3 ≠ 1 := by
    intro h1
    apply h3
    apply Nat.dvd_of_mod_eq_zero
    have : (q * q + q + 1) % 3 = ((q % 3) * (q % 3) + q % 3 + 1) % 3 := by
      simp [Nat.add_mod, Nat.mul_mod]
    rw [this, h1]
  have hdiv : 6 * (q / 6) + q % 6 = q := Nat.div_add_mod q 6
  have hr : q % 6 < 6 := Nat.mod_lt q (by decide)
  generalize q % 6 = r at hdiv hr ⊢
  interval_cases r <;> omega

private lemma add_step_q_le {st x y : ℕ} (hst : st = 2 ∨ st = 6)
    (hx : x % st = if st = 2 then 1 else 5) (hy : y % st = if st = 2 then 1 else 5)
    (hlt : x < y) : x + st ≤ y := by
  rcases hst with rfl | rfl <;> simp at hx hy <;> omega

private lemma eq_add_of_sub_eq_of_lt {a b c : ℕ} (hlt : b < a) (h : a - b = c) : a = b + c := by omega

private lemma delta_of_mod4_lt24 {n S k4 kn : ℕ}
    (hAb : 2 * n < S) (hlt24 : S - 2 * n < 24)
    (hk4 : S = 4 * k4) (hkn : n = 2 * kn + 1)
    (hne10 : S - 2 * n ≠ 10) (hne18 : S - 2 * n ≠ 18) (hne22 : S - 2 * n ≠ 22) :
    S - 2 * n = 2 ∨ S - 2 * n = 6 ∨ S - 2 * n = 14 := by omega

private lemma not_dvd_S_of_eq {q n S D : ℕ} (hqn : q ∣ n) (hS : S = 2 * n + D) (hqD : ¬ q ∣ D) :
    ¬ q ∣ S := by
  intro hqS
  apply hqD
  have hq2n : q ∣ 2 * n := dvd_mul_of_dvd_right hqn 2
  have : D = S - 2 * n := by omega
  rw [this]
  exact Nat.dvd_sub hqS hq2n

private lemma not_dvd_rhs_of_mul_not_dvd {p q a b S : ℕ}
    (hpa : p ∣ a) (hpq : ¬ p * q ∣ S) (hd : a * b ∣ S) : ¬ q ∣ b := by
  intro hqb
  exact hpq (dvd_trans (Nat.mul_dvd_mul hpa hqb) hd)

private lemma p2_ge_89 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h85 : 85 ≤ p) : 89 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, rfl⟩
  have hk : k = 42 ∨ k = 43 := by omega
  rcases hk with rfl | rfl
  · exact (by norm_num : ¬ Nat.Prime (2 * 42 + 1)) hp
  · exact (by norm_num : ¬ Nat.Prime (2 * 43 + 1)) hp

private lemma p3_ge_97 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h91 : 91 ≤ p) : 97 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, rfl⟩
  have hk : k = 45 ∨ k = 46 ∨ k = 47 := by omega
  rcases hk with rfl | rfl | rfl
  · exact (by norm_num : ¬ Nat.Prime (2 * 45 + 1)) hp
  · exact (by norm_num : ¬ Nat.Prime (2 * 46 + 1)) hp
  · exact (by norm_num : ¬ Nat.Prime (2 * 47 + 1)) hp

private lemma p4_ge_101 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h99 : 99 ≤ p) : 101 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, rfl⟩
  have hk : k = 49 := by omega
  subst hk; exact (by norm_num : ¬ Nat.Prime (2 * 49 + 1)) hp

private lemma mem_4_10 {e : ℕ} (h1 : 4 ≤ e) (h2 : e ≤ 10) :
    e ∈ ([4, 5, 6, 7, 8, 9, 10] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_1_3 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 3) :
    e ∈ ([1, 2, 3] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_1_2 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 2) :
    e ∈ ([1, 2] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_range'_of_le : ∀ {s n x : ℕ}, s ≤ x → x < s + n → x ∈ List.range' s n
  | _, 0, _, h1, h2 => by omega
  | s, n + 1, x, h1, h2 => by
    simp only [List.range', List.mem_cons]
    by_cases hx : x = s
    · exact Or.inl hx
    · exact Or.inr (mem_range'_of_le (by omega) (by omega))

private lemma exp_cases_5 {a1 a2 a3 a4 a5 : ℕ}
    (h1 : 1 ≤ a1) (h2 : 1 ≤ a2) (h3 : 1 ≤ a3) (h4 : 1 ≤ a4) (h5 : 1 ≤ a5)
    (hsum : (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) + (a5 - 1) < 2) :
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1) ∨
    (a1 = 2 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1) ∨
    (a1 = 1 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 1 ∧ a5 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 2 ∧ a5 = 1) ∨
    (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 2) := by
  by_cases c1 : a1 = 2
  · subst c1; exact Or.inr (Or.inl ⟨rfl, by omega, by omega, by omega, by omega⟩)
  · by_cases c2 : a2 = 2
    · subst c2; exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl, by omega, by omega, by omega⟩))
    · by_cases c3 : a3 = 2
      · subst c3; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl, by omega, by omega⟩)))
      · by_cases c4 : a4 = 2
        · subst c4; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, rfl, by omega⟩))))
        · by_cases c5 : a5 = 2
          · subst c5; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega, rfl⟩))))
          · exact Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩

/- ### Part 2: Proper-divisor interval coverage on 3213 = 27 * 7 * 17 and lifting -/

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

private lemma cover_mul_res {q B_base Rmax L m U : ℕ} (f : ℕ → Finset ℕ)
    (hq : 0 < q) (hm : 0 < m) (hB : B_base ∣ m) (hU : L * q + Rmax ≤ U)
    (hspec : ∀ r < q,
      (∀ d ∈ f r, d ∣ B_base ∧ d < B_base ∧ ¬ q ∣ d) ∧
      (∑ d ∈ f r, d) ≤ Rmax ∧ (∑ d ∈ f r, d) % q = r)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ t, L ≤ t → t ≤ U * q → ∃ T ⊆ (m * q).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases hle : t ≤ U
  · obtain ⟨T, hT, hsum⟩ := hcov t ht1 hle
    exact ⟨T, Finset.Subset.trans hT (properDivisors_subset_of_dvd (Nat.mul_pos hm hq) ⟨q, rfl⟩), hsum⟩
  · set T1 := f (t % q)
    set u := ∑ d ∈ T1, d
    have hs := hspec (t % q) (Nat.mod_lt t hq)
    have hu_le : u ≤ Rmax := hs.2.1
    have hu_mod : u % q = t % q := hs.2.2
    have htu_dvd : q ∣ t - u := by
      have : (t - u) % q = 0 := by
        have h1 : (t - u) + u = t := by omega
        have h2 : ((t - u) % q + t % q) % q = t % q := by
          calc ((t - u) % q + t % q) % q = ((t - u) % q + u % q) % q := by rw [hu_mod]
            _ = ((t - u) + u) % q := (Nat.add_mod _ _ _).symm
            _ = t % q := by rw [h1]
        have ha : (t - u) % q < q := Nat.mod_lt _ hq
        have hb : t % q < q := Nat.mod_lt _ hq
        by_cases hge : q ≤ (t - u) % q + t % q
        · have hlt' : (t - u) % q + t % q - q < q := by omega
          have heq' : ((t - u) % q + t % q) % q = (t - u) % q + t % q - q := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt']
          rw [heq'] at h2; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
      exact Nat.dvd_of_mod_eq_zero this
    set b := (t - u) / q
    have hqb : q * b = t - u := Nat.mul_div_cancel' htu_dvd
    have hb_lo : L ≤ b := by
      have : q * L ≤ q * b := by
        have hmul : q * L = L * q := mul_comm q L
        omega
      exact Nat.le_of_mul_le_mul_left this hq
    have hb_hi : b ≤ U := by
      have : q * b ≤ q * U := by rw [hqb, mul_comm]; exact le_trans (Nat.sub_le t u) ht2
      exact Nat.le_of_mul_le_mul_left this hq
    obtain ⟨T2, hT2m, hT2sum⟩ := hcov b hb_lo hb_hi
    let T2' := T2.image (· * q)
    have hT1_sub : T1 ⊆ (m * q).properDivisors := by
      intro d hd
      have hspec_d := hs.1 d hd
      have hdm : d ∣ m := dvd_trans hspec_d.1 hB
      have hB_le_m : B_base ≤ m := Nat.le_of_dvd hm hB
      have hdm_lt : d < m * q := lt_of_lt_of_le (lt_of_lt_of_le hspec_d.2.1 hB_le_m)
        (Nat.le_mul_of_pos_right m hq)
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hdm q, hdm_lt⟩
    have hT2'_sub : T2' ⊆ (m * q).properDivisors := by
      intro y hy
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
      rcases Nat.mem_properDivisors.mp (hT2m hd) with ⟨hdm, hdm_lt⟩
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_right hdm q, Nat.mul_lt_mul_of_pos_right hdm_lt hq⟩
    have hdisj : Disjoint T1 T2' := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hy2
      exact (hs.1 (d * q) hy1).2.2 ⟨d, mul_comm d q⟩
    have hT2'_sum : ∑ y ∈ T2', y = q * b := by
      dsimp only [T2']
      rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right hq h)]
      rw [← Finset.sum_mul, hT2sum, mul_comm]
    refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub hT2'_sub, ?_⟩
    rw [Finset.sum_union hdisj, hT2'_sum]; omega

private lemma cover_mul_res_pow {q B_base Rmax L m U : ℕ} (f : ℕ → Finset ℕ)
    (hq : 0 < q) (hm : 0 < m) (hB : B_base ∣ m) (hU : L * q + Rmax ≤ U)
    (hspec : ∀ r < q,
      (∀ d ∈ f r, d ∣ B_base ∧ d < B_base ∧ ¬ q ∣ d) ∧
      (∑ d ∈ f r, d) ≤ Rmax ∧ (∑ d ∈ f r, d) % q = r)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∀ t, L ≤ t → t ≤ U * q ^ k → ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cover_mul_res_pow f hq hm hB hU hspec hcov k
    have hmk_pos : 0 < m * q ^ k := Nat.mul_pos hm (pow_pos hq k)
    have hB_mk : B_base ∣ m * q ^ k := dvd_mul_of_dvd_left hB _
    have hUk : L * q + Rmax ≤ U * q ^ k :=
      le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hq k))
    have hstep := cover_mul_res f hq hmk_pos hB_mk hUk hspec ih
    intro t ht1 ht2
    have hmul_m : m * q ^ k * q = m * q ^ (k + 1) := by rw [pow_succ]; ring
    have hmul_U : U * q ^ k * q = U * q ^ (k + 1) := by rw [pow_succ]; ring
    rw [← hmul_m]
    exact hstep t ht1 (by rw [hmul_U]; exact ht2)

private def divList3213Prop : List ℕ :=
  [1071, 459, 357, 189, 153, 119, 63, 51, 27, 21, 17, 9, 7, 3, 1]

private lemma divList3213Prop_nodup : divList3213Prop.Nodup := by decide
private lemma divList3213Prop_sub : ∀ d ∈ divList3213Prop, d ∣ 3213 ∧ d < 3213 := by decide
private lemma cov_24_2523 : coversInterval divList3213Prop 24 2523 = true := by decide +kernel

private lemma cover_3213_24_2523 :
    ∀ t, 24 ≤ t → t ≤ 2523 → ∃ T ⊆ (3213 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  obtain ⟨T, hTsub, hTsum⟩ := finset_cover_of_coversInterval divList3213Prop_nodup cov_24_2523 t ht1 ht2
  refine ⟨T, fun d hd => ?_, hTsum⟩
  exact Nat.mem_properDivisors.mpr (divList3213Prop_sub d (List.mem_toFinset.mp (hTsub hd)))

private def res3F : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {1}
  | _ => {1, 7}

private def res17F : ℕ → Finset ℕ
  | 0 => ∅ | 1 => {1} | 2 => {3, 7, 9} | 3 => {3} | 4 => {1, 3}
  | 5 => {1, 21} | 6 => {3, 7, 9, 21} | 7 => {7} | 8 => {1, 7}
  | 9 => {9} | 10 => {3, 7} | 11 => {1, 3, 7} | 12 => {3, 9}
  | 13 => {1, 3, 9} | 14 => {3, 7, 21} | 15 => {1, 3, 7, 21} | _ => {7, 9}

private lemma res3F_spec : ∀ r < 3,
    (∀ d ∈ res3F r, d ∣ 119 ∧ d < 119 ∧ ¬ 3 ∣ d) ∧
    (∑ d ∈ res3F r, d) ≤ 8 ∧ (∑ d ∈ res3F r, d) % 3 = r := by decide

private lemma res17F_spec : ∀ r < 17,
    (∀ d ∈ res17F r, d ∣ 189 ∧ d < 189 ∧ ¬ 17 ∣ d) ∧
    (∑ d ∈ res17F r, d) ≤ 40 ∧ (∑ d ∈ res17F r, d) % 17 = r := by decide

/- ### Part 3: Unconditional elimination of Delta >= 24, 10, 18, 22 and reduction to Delta in {2, 6, 14} -/

private lemma delta_eq_2_6_14
    {e3 e19 e43 p1 p2 p3 p4 p5 a1 a2 a3 a4 a5 n S : ℕ}
    (he3 : 4 ≤ e3) (he19 : 1 ≤ e19) (he43 : 1 ≤ e43)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3) (ho4 : Odd p4) (ho5 : Odd p5)
    (hp1_83 : 83 ≤ p1) (hp2_89 : 89 ≤ p2) (hp3_97 : 97 ≤ p3)
    (hp4_101 : 101 ≤ p4) (hp5_103 : 103 ≤ p5)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hsig_eq : S = sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hS_eq : ∑ d ∈ n.divisors, d = S)
    (hweird : n.Weird)
    (hdef9 : sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) :
    S - 2 * n = 2 ∨ S - 2 * n = 6 ∨ S - 2 * n = 14 := by
  have hM3_eq : 3 ^ e3 * 7 * 289 = 3213 * 3 ^ (e3 - 3) * 17 := by
    have h3s : 3 ^ e3 = 27 * 3 ^ (e3 - 3) := by
      calc 3 ^ e3 = 3 ^ 3 * 3 ^ (e3 - 3) := by rw [← pow_add, Nat.add_sub_of_le (le_trans (by decide) he3)]
        _ = 27 * 3 ^ (e3 - 3) := by norm_num
    rw [h3s]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
      (pow_pos (by decide) _) (by decide)) (by decide)) (pow_pos (by decide) _))
      (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _))
      (pow_pos hp3_p.pos _)) (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)
  have hAb : 2 * n < S := by
    have h1 := hweird.1
    unfold Nat.Abundant at h1
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      have hh : ∑ d ∈ n.divisors, d = ∑ d ∈ insert n n.properDivisors, d := by
        rw [Nat.insert_self_properDivisors hn_pos.ne']
      rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  have h51Δ : 51 * (S - 2 * n) < n := by
    set M9 := 3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
    set S9 := sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
    have hsp5 : sigmaPE p5 a5 * 102 < p5 ^ a5 * 103 :=
      sigmaPE_lt_inf_ge p5 103 (by decide) hp5_103 a5
    have hS9_pos : 0 < S9 := by
      have hpos : ∀ p e, 0 < sigmaPE p e := fun p e => by
        cases e <;> simp [sigmaPE]
      exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
        (hpos 3 e3) (by decide)) (by decide)) (hpos 19 e19)) (hpos 43 e43))
        (hpos p1 a1)) (hpos p2 a2)) (hpos p3 a3)) (hpos p4 a4)
    have h102 : S * 102 < 2 * n * 103 := by
      calc S * 102 = S9 * (sigmaPE p5 a5 * 102) := by rw [hsig_eq]; ring
        _ < S9 * (p5 ^ a5 * 103) := Nat.mul_lt_mul_of_pos_left hsp5 hS9_pos
        _ < (2 * M9) * (p5 ^ a5 * 103) :=
            Nat.mul_lt_mul_of_pos_right hdef9 (mul_pos (pow_pos hp5_p.pos _) (by decide))
        _ = 2 * n * 103 := by rw [hn_eq]; ring
    have hsub : 2 * n + (S - 2 * n) = S := by omega
    linarith only [h102, hsub]
  -- Size lower bound on M5 and upper bounds on p1..p5 from n < 10^21
  have hM5_ge : M5_0 ≤ 3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43 := by
    have h3 : 81 ≤ 3 ^ e3 := calc 81 = 3 ^ 4 := by norm_num
      _ ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 289 (Nat.mul_le_mul_right 7 h3))
      (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he19) 19))
      (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he43) 43)
    simpa [M5_0] using h1
  have hp1_pow : p1 ≤ p1 ^ a1 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha1) p1
  have hp2_pow : p2 ≤ p2 ^ a2 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha2) p2
  have hp3_pow : p3 ≤ p3 ^ a3 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha3) p3
  have hp4_pow : p4 ≤ p4 ^ a4 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha4) p4
  have hp5_pow : p5 ≤ p5 ^ a5 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha5) p5
  have hp_le_104000 : ∀ q, M5_0 * 83 * 89 * 97 * 101 * q < LIMIT → q < 104000 := by
    intro q hq; dsimp only [M5_0, LIMIT] at hq; omega
  have hp1_lt : p1 < 104000 := by
    apply hp_le_104000
    have hle : M5_0 * 83 * 89 * 97 * 101 * p1 ≤ n := by
      rw [hn_eq]
      have h2 := le_trans hp2_89 hp2_pow
      have h3 := le_trans hp3_97 hp3_pow
      have h4 := le_trans hp4_101 hp4_pow
      have h5 := le_trans (by omega : 83 ≤ p5) hp5_pow
      calc M5_0 * 83 * 89 * 97 * 101 * p1
          = M5_0 * p1 * 89 * 97 * 101 * 83 := by ring
        _ ≤ 3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge hp1_pow) h2) h3) h4) h5
    exact lt_of_le_of_lt hle hn_lt
  have hp2_lt : p2 < 104000 := by
    apply hp_le_104000
    have hle : M5_0 * 83 * 89 * 97 * 101 * p2 ≤ n := by
      rw [hn_eq]
      have h1 := le_trans hp1_83 hp1_pow
      have h3 := le_trans hp3_97 hp3_pow
      have h4 := le_trans hp4_101 hp4_pow
      have h5 := le_trans (by omega : 89 ≤ p5) hp5_pow
      calc M5_0 * 83 * 89 * 97 * 101 * p2
          = M5_0 * 83 * p2 * 97 * 101 * 89 := by ring
        _ ≤ 3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge h1) hp2_pow) h3) h4) h5
    exact lt_of_le_of_lt hle hn_lt
  have hp3_lt : p3 < 104000 := by
    apply hp_le_104000
    have hle : M5_0 * 83 * 89 * 97 * 101 * p3 ≤ n := by
      rw [hn_eq]
      have h1 := le_trans hp1_83 hp1_pow
      have h2 := le_trans hp2_89 hp2_pow
      have h4 := le_trans hp4_101 hp4_pow
      have h5 := le_trans (by omega : 97 ≤ p5) hp5_pow
      calc M5_0 * 83 * 89 * 97 * 101 * p3
          = M5_0 * 83 * 89 * p3 * 101 * 97 := by ring
        _ ≤ 3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge h1) h2) hp3_pow) h4) h5
    exact lt_of_le_of_lt hle hn_lt
  have hp4_lt : p4 < 104000 := by
    apply hp_le_104000
    have hle : M5_0 * 83 * 89 * 97 * 101 * p4 ≤ n := by
      rw [hn_eq]
      have h1 := le_trans hp1_83 hp1_pow
      have h2 := le_trans hp2_89 hp2_pow
      have h3 := le_trans hp3_97 hp3_pow
      have h5 := le_trans (by omega : 101 ≤ p5) hp5_pow
      calc M5_0 * 83 * 89 * 97 * 101 * p4
          = M5_0 * 83 * 89 * 97 * p4 * 101 := by ring
        _ ≤ 3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge h1) h2) h3) hp4_pow) h5
    exact lt_of_le_of_lt hle hn_lt
  have hp5_lt : p5 < 104000 := by
    apply hp_le_104000
    have hle : M5_0 * 83 * 89 * 97 * 101 * p5 ≤ n := by
      rw [hn_eq]
      have h1 := le_trans hp1_83 hp1_pow
      have h2 := le_trans hp2_89 hp2_pow
      have h3 := le_trans hp3_97 hp3_pow
      have h4 := le_trans hp4_101 hp4_pow
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge h1) h2) h3) h4) hp5_pow
    exact lt_of_le_of_lt hle hn_lt
  -- Chain interval lifts from 3213 = 27 * 7 * 17 to n
  have hcov_m1 := cover_mul_res_pow res3F (by decide) (by decide : 0 < 3213)
    (by decide : 119 ∣ 3213) (by decide : 24 * 3 + 8 ≤ 2523) res3F_spec cover_3213_24_2523 (e3 - 3)
  set m1 := 3213 * 3 ^ (e3 - 3)
  set U1 := 2523 * 3 ^ (e3 - 3)
  have hm1_pos : 0 < m1 := mul_pos (by decide) (pow_pos (by decide) _)
  have hU1_ge : 2523 * 3 ≤ U1 := Nat.mul_le_mul_left 2523 (Nat.le_self_pow (by omega) 3)
  have hcov_m2 := cover_mul_res res17F (by decide : 0 < 17) hm1_pos
    (dvd_mul_of_dvd_left (by decide : 189 ∣ 3213) _)
    (by linarith only [hU1_ge] : 24 * 17 + 40 ≤ U1) res17F_spec hcov_m1
  set m2 := m1 * 17
  set U2 := U1 * 17
  have hm2_pos : 0 < m2 := mul_pos hm1_pos (by decide)
  have hU2_ge : 2523 * 3 * 17 ≤ U2 := Nat.mul_le_mul_right 17 hU1_ge
  have hndvd19 : ¬ 19 ∣ m2 := by
    have hp19 : Nat.Prime 19 := by decide
    exact prime_not_dvd_mul hp19
      (prime_not_dvd_mul hp19 (by decide : ¬ 19 ∣ 3213) (prime_not_dvd_pow_of_lt hp19 (by decide) (by decide)))
      (by decide : ¬ 19 ∣ 17)
  have hcov_m3 := cover_mul_prime_pow hm2_pos (by decide : 2 ≤ 19) he19 (by decide : 1 ≤ 24) hndvd19
    (by linarith only [hU2_ge] : 24 + 19 * 24 ≤ U2 + 1) hcov_m2
  set m3 := m2 * 19 ^ e19
  set U3 := U2 * 19 ^ e19
  have hm3_pos : 0 < m3 := mul_pos hm2_pos (pow_pos (by decide) _)
  have hU3_ge : 2523 * 3 * 17 * 19 ≤ U3 :=
    Nat.mul_le_mul hU2_ge (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he19) 19)
  have hndvd43 : ¬ 43 ∣ m3 := by
    have hp43 : Nat.Prime 43 := by decide
    exact prime_not_dvd_mul hp43
      (prime_not_dvd_mul hp43
        (prime_not_dvd_mul hp43 (by decide : ¬ 43 ∣ 3213) (prime_not_dvd_pow_of_lt hp43 (by decide) (by decide)))
        (by decide : ¬ 43 ∣ 17))
      (prime_not_dvd_pow_of_lt hp43 (by decide) (by decide))
  have hcov_m4 := cover_mul_prime_pow hm3_pos (by decide : 2 ≤ 43) he43 (by decide : 1 ≤ 24) hndvd43
    (by linarith only [hU3_ge] : 24 + 43 * 24 ≤ U3 + 1) hcov_m3
  set m4 := m3 * 43 ^ e43
  set U4 := U3 * 43 ^ e43
  have hm4_pos : 0 < m4 := mul_pos hm3_pos (pow_pos (by decide) _)
  have hU4_ge : 2523 * 3 * 17 * 19 * 43 ≤ U4 :=
    Nat.mul_le_mul hU3_ge (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he43) 43)
  have hndvd_pref : ∀ {q : ℕ}, q.Prime → 43 < q → ¬ q ∣ m4 := by
    intro q hq hq43
    have h3213 : ¬ q ∣ 3213 := by
      have hfac : (3213 : ℕ) = 3 ^ 3 * 7 * 17 := by norm_num
      rw [hfac]
      exact prime_not_dvd_mul hq (prime_not_dvd_mul hq
        (prime_not_dvd_pow_of_lt hq (by decide) (by omega))
        (by simpa [pow_one] using prime_not_dvd_pow_of_lt hq (by decide) (by omega) (e := 1)))
        (by simpa [pow_one] using prime_not_dvd_pow_of_lt hq (by decide) (by omega) (e := 1))
    exact prime_not_dvd_mul hq (prime_not_dvd_mul hq (prime_not_dvd_mul hq
      (prime_not_dvd_mul hq h3213 (prime_not_dvd_pow_of_lt hq (by decide) (by omega)))
      (by simpa [pow_one] using prime_not_dvd_pow_of_lt hq (by decide) (by omega) (e := 1)))
      (prime_not_dvd_pow_of_lt hq (by decide) (by omega)))
      (prime_not_dvd_pow_of_lt hq (by decide) (by omega))
  have hcov_m5 := cover_mul_prime_pow hm4_pos (by omega : 2 ≤ p1) ha1 (by decide : 1 ≤ 24)
    (hndvd_pref hp1_p (by omega)) (by linarith only [hU4_ge, hp1_lt] : 24 + p1 * 24 ≤ U4 + 1) hcov_m4
  set m5 := m4 * p1 ^ a1
  set U5 := U4 * p1 ^ a1
  have hm5_pos : 0 < m5 := mul_pos hm4_pos (pow_pos hp1_p.pos _)
  have hU5_ge : U4 ≤ U5 := Nat.le_mul_of_pos_right U4 (pow_pos hp1_p.pos _)
  have hndvd_p2 : ¬ p2 ∣ m5 :=
    prime_not_dvd_mul hp2_p (hndvd_pref hp2_p (by omega)) (prime_not_dvd_pow_of_lt hp2_p hp1_p (by omega))
  have hcov_m6 := cover_mul_prime_pow hm5_pos (by omega : 2 ≤ p2) ha2 (by decide : 1 ≤ 24)
    hndvd_p2 (by linarith only [hU4_ge, hU5_ge, hp2_lt] : 24 + p2 * 24 ≤ U5 + 1) hcov_m5
  set m6 := m5 * p2 ^ a2
  set U6 := U5 * p2 ^ a2
  have hm6_pos : 0 < m6 := mul_pos hm5_pos (pow_pos hp2_p.pos _)
  have hU6_ge : U5 ≤ U6 := Nat.le_mul_of_pos_right U5 (pow_pos hp2_p.pos _)
  have hndvd_p3 : ¬ p3 ∣ m6 :=
    prime_not_dvd_mul hp3_p (prime_not_dvd_mul hp3_p (hndvd_pref hp3_p (by omega))
      (prime_not_dvd_pow_of_lt hp3_p hp1_p (by omega))) (prime_not_dvd_pow_of_lt hp3_p hp2_p (by omega))
  have hcov_m7 := cover_mul_prime_pow hm6_pos (by omega : 2 ≤ p3) ha3 (by decide : 1 ≤ 24)
    hndvd_p3 (by linarith only [hU4_ge, hU5_ge, hU6_ge, hp3_lt] : 24 + p3 * 24 ≤ U6 + 1) hcov_m6
  set m7 := m6 * p3 ^ a3
  set U7 := U6 * p3 ^ a3
  have hm7_pos : 0 < m7 := mul_pos hm6_pos (pow_pos hp3_p.pos _)
  have hU7_ge : U6 ≤ U7 := Nat.le_mul_of_pos_right U6 (pow_pos hp3_p.pos _)
  have hndvd_p4 : ¬ p4 ∣ m7 :=
    prime_not_dvd_mul hp4_p (prime_not_dvd_mul hp4_p (prime_not_dvd_mul hp4_p (hndvd_pref hp4_p (by omega))
      (prime_not_dvd_pow_of_lt hp4_p hp1_p (by omega))) (prime_not_dvd_pow_of_lt hp4_p hp2_p (by omega)))
      (prime_not_dvd_pow_of_lt hp4_p hp3_p (by omega))
  have hcov_m8 := cover_mul_prime_pow hm7_pos (by omega : 2 ≤ p4) ha4 (by decide : 1 ≤ 24)
    hndvd_p4 (by linarith only [hU4_ge, hU5_ge, hU6_ge, hU7_ge, hp4_lt] : 24 + p4 * 24 ≤ U7 + 1) hcov_m7
  set m8 := m7 * p4 ^ a4
  set U8 := U7 * p4 ^ a4
  have hm8_pos : 0 < m8 := mul_pos hm7_pos (pow_pos hp4_p.pos _)
  have hU8_ge : U7 ≤ U8 := Nat.le_mul_of_pos_right U7 (pow_pos hp4_p.pos _)
  have hndvd_p5 : ¬ p5 ∣ m8 :=
    prime_not_dvd_mul hp5_p (prime_not_dvd_mul hp5_p (prime_not_dvd_mul hp5_p
      (prime_not_dvd_mul hp5_p (hndvd_pref hp5_p (by omega))
        (prime_not_dvd_pow_of_lt hp5_p hp1_p (by omega)))
      (prime_not_dvd_pow_of_lt hp5_p hp2_p (by omega)))
      (prime_not_dvd_pow_of_lt hp5_p hp3_p (by omega)))
      (prime_not_dvd_pow_of_lt hp5_p hp4_p (by omega))
  have hcov_n := cover_mul_prime_pow hm8_pos (by omega : 2 ≤ p5) ha5 (by decide : 1 ≤ 24)
    hndvd_p5 (by linarith only [hU4_ge, hU5_ge, hU6_ge, hU7_ge, hU8_ge, hp5_lt] : 24 + p5 * 24 ≤ U8 + 1) hcov_m8
  have hm9_eq_n : m8 * p5 ^ a5 = n := by
    dsimp only [m8, m7, m6, m5, m4, m3, m2, m1]
    rw [hn_eq, hM3_eq]
  have hUn_eq : 3213 * (U8 * p5 ^ a5) = 2523 * n := by
    rw [← hm9_eq_n]; dsimp only [U8, U7, U6, U5, U4, U3, U2, U1, m8, m7, m6, m5, m4, m3, m2, m1]; ring
  have hΔ_lt24 : S - 2 * n < 24 := by
    by_contra hge24; push Not at hge24
    have hΔ_le_Un : S - 2 * n ≤ U8 * p5 ^ a5 := by
      have h1 : 3213 * (S - 2 * n) ≤ 3213 * (U8 * p5 ^ a5) := by
        rw [hUn_eq]; linarith only [h51Δ]
      exact Nat.le_of_mul_le_mul_left h1 (by decide)
    obtain ⟨T, hTsub, hTsum⟩ := hcov_n (S - 2 * n) hge24 hΔ_le_Un
    rw [hm9_eq_n] at hTsub
    exact hweird.2 (pseudoperfect_of_complement hn_pos (by rw [hS_eq]; exact hAb) hTsub (by rw [hS_eq]; exact hTsum))
  have h4_dvd_S : ∃ k4, S = 4 * k4 := by
    refine ⟨sigmaPE 3 e3 * 2 * 307 * sigmaPE 19 e19 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, ?_⟩
    rw [hsig_eq]; ring
  have hodd_n : Odd n := by
    rw [hn_eq]
    exact (((((((((Odd.pow (by decide : Odd 3)).mul (by decide : Odd 7)).mul
      (by decide : Odd 289)).mul (Odd.pow (by decide : Odd 19))).mul
      (Odd.pow (by decide : Odd 43))).mul (Odd.pow ho1)).mul (Odd.pow ho2)).mul
      (Odd.pow ho3)).mul (Odd.pow ho4)).mul (Odd.pow ho5)
  have h3213_dvd : 3213 ∣ n := by
    refine ⟨3 ^ (e3 - 3) * 17 * 19 ^ e19 * 43 ^ e43 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    rw [hn_eq, hM3_eq]; ring
  have hkill_pair : ∀ (a b : ℕ), a ∣ 3213 → a < 3213 → b ∣ 3213 → b < 3213 → a ≠ b →
      S - 2 * n ≠ a + b := by
    intro a b ha1' ha2' hb1' hb2' hab heq
    have hTsub : ({a, b} : Finset ℕ) ⊆ (3213 : ℕ).properDivisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨ha1', ha2'⟩
      · exact Nat.mem_properDivisors.mpr ⟨hb1', hb2'⟩
    have hTsum : ∑ d ∈ ({a, b} : Finset ℕ), d = S - 2 * n := by
      rw [Finset.sum_pair hab, heq]
    exact hweird.2 (pseudoperfect_of_complement hn_pos (by rw [hS_eq]; exact hAb)
      (Finset.Subset.trans hTsub (properDivisors_subset_of_dvd hn_pos h3213_dvd))
      (by rw [hS_eq]; exact hTsum))
  have hne10 : S - 2 * n ≠ 10 := hkill_pair 1 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hne18 : S - 2 * n ≠ 18 := hkill_pair 1 17 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hne22 : S - 2 * n ≠ 22 := hkill_pair 1 21 (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases h4_dvd_S with ⟨k4, hk4⟩
  rcases hodd_n with ⟨kn, hkn⟩
  exact delta_of_mod4_lt24 hAb hΔ_lt24 hk4 hkn hne10 hne18 hne22

/- ### Part 4: Precomputed admissible prime lists and kernel-certified search for Delta in {2, 6, 14} -/

private def P_m1 : List ℕ := [
  97, 103, 109, 127, 139, 157, 163, 181, 193, 199, 211, 223, 229, 241, 277, 283,
  307, 313, 331, 337, 349, 367, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523,
  541, 547, 571, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757,
  769, 787, 811, 823, 829, 853, 877, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033,
  1039, 1051, 1069, 1093, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1297, 1303,
  1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567,
  1579, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1723, 1741, 1753, 1759, 1777, 1783, 1789, 1831,
  1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2113, 2131, 2137,
  2143, 2161, 2179, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2341, 2347, 2371, 2377, 2383, 2389,
  2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2647, 2671, 2677, 2683, 2689, 2707, 2713,
  2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2917, 2953, 2971, 3019, 3037, 3049, 3061,
  3067, 3079, 3109, 3121, 3163, 3169, 3187, 3217
]

private def P_no7 : List ℕ := [
  89, 103, 107, 109, 127, 131, 137, 149, 157, 163, 173, 179, 191, 193, 197, 199,
  211, 229, 233, 239, 241, 263, 269, 277, 281, 283, 311, 313, 317, 331, 337, 347,
  353, 359, 367, 383, 389, 397, 401, 409, 421, 431, 439, 443, 449, 457, 463, 467,
  479, 487, 491, 499, 521, 523, 541, 547, 557, 563, 571, 593, 599, 613, 617, 619,
  631, 641, 647, 653, 659, 661, 673, 677, 691, 701, 709, 719, 733, 739, 743, 751,
  757, 761, 787, 809, 821, 823, 827, 829, 857, 863, 877, 887, 907, 919, 929, 941,
  947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1033, 1039, 1051, 1061, 1069, 1093,
  1097, 1103, 1109, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1229, 1237,
  1249, 1277, 1279, 1283, 1297, 1303, 1307, 1319, 1321, 1327, 1361, 1373, 1381, 1409, 1423, 1429,
  1433, 1439, 1447, 1451, 1453, 1459, 1471, 1487, 1489, 1493, 1499, 1523, 1531, 1543, 1549, 1559,
  1571, 1579, 1583, 1601, 1607, 1613, 1619, 1621, 1627, 1657, 1663, 1667, 1669, 1697, 1723, 1741,
  1753, 1759, 1783, 1787, 1789, 1811, 1831, 1867, 1871, 1873, 1877, 1879, 1901, 1907, 1913, 1933,
  1949, 1951, 1979, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2053, 2069, 2081, 2083, 2087, 2111,
  2129, 2131, 2137, 2143, 2153, 2161, 2179, 2207, 2213, 2221, 2237, 2251, 2269, 2273, 2287, 2293,
  2297, 2333, 2339, 2341, 2347, 2357, 2371, 2377, 2381, 2383, 2389, 2399, 2411, 2417, 2423, 2437,
  2441, 2459, 2467, 2473, 2503, 2521, 2531, 2539, 2543, 2551, 2557, 2591, 2593, 2609, 2633, 2647,
  2657, 2663, 2671, 2677, 2683, 2689, 2693, 2699, 2707, 2711, 2713, 2731, 2741, 2749, 2767, 2777,
  2789, 2791, 2797, 2801, 2803, 2819, 2833, 2843, 2851, 2857, 2861, 2879, 2903, 2909, 2917, 2927,
  2969, 2971, 2999, 3011, 3019, 3041, 3049, 3061, 3067, 3083, 3089, 3109, 3119, 3137, 3167, 3169,
  3187, 3203, 3209, 3217, 3221
]

private def P_m1_no7 : List ℕ := [
  103, 109, 127, 157, 163, 193, 199, 211, 229, 241, 277, 283, 313, 331, 337, 367,
  397, 409, 421, 439, 457, 463, 487, 499, 523, 541, 547, 571, 613, 619, 631, 661,
  673, 691, 709, 733, 739, 751, 757, 787, 823, 829, 877, 907, 919, 967, 991, 997,
  1009, 1033, 1039, 1051, 1069, 1093, 1123, 1129, 1153, 1171, 1201, 1213, 1237, 1249, 1279, 1297,
  1303, 1321, 1327, 1381, 1423, 1429, 1447, 1453, 1459, 1471, 1489, 1531, 1543, 1549, 1579, 1621,
  1627, 1657, 1663, 1669, 1723, 1741, 1753, 1759, 1783, 1789, 1831, 1867, 1873, 1879, 1933, 1951,
  1993, 1999, 2011, 2017, 2053, 2083, 2131, 2137, 2143, 2161, 2179, 2221, 2251, 2269, 2287, 2293,
  2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2647,
  2671, 2677, 2683, 2689, 2707, 2713, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2917,
  2971, 3019, 3049, 3061, 3067, 3109, 3169, 3187, 3217
]

private def okCand (p : ℕ) : Bool :=
  p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0 &&
  p % 13 != 0 && p % 17 != 0 && p % 19 != 0 && p % 23 != 0 && p % 29 != 0 &&
  p % 31 != 0 && p % 37 != 0 && p % 41 != 0 && p % 43 != 0 && p % 47 != 0 && p % 53 != 0

private def badV3 (D S : ℕ) : Bool :=
  (D == 6 && S % 9 == 0) || (D != 6 && S % 3 == 0)

private def nextV3Cap (D : ℕ) (v3Cap : Bool) (S : ℕ) : Bool :=
  v3Cap || (D == 6 && S % 3 == 0)

private def getPList (v3Cap no7 : Bool) : List ℕ :=
  if v3Cap then (if no7 then P_m1_no7 else P_m1) else P_no7

private def checkP5 (M9 S9 D p4 : ℕ) (v3Cap no7 : Bool) : Bool :=
  if S9 ≤ D then true
  else
    let A := 2 * M9 - S9
    let B := S9 - D
    if B % A != 0 then true
    else
      let p5 := B / A
      if p5 ≤ p4 || LIMIT ≤ M9 * p5 then true
      else
        let s5 := p5 + 1
        if (v3Cap && s5 % 3 == 0) || (no7 && s5 % 7 == 0) ||
           s5 % 17 == 0 || s5 % 19 == 0 || s5 % 43 == 0 ||
           badV3 D (S9 * s5) || !okCand p5 then true
        else false

private def checkP4List (M8 S8 D p4_lo : ℕ) (v3Cap no7 : Bool) : List ℕ → Bool
  | [] => true
  | p4 :: rest =>
    if p4 ≤ p4_lo then checkP4List M8 S8 D p4_lo v3Cap no7 rest
    else if LIMIT ≤ M8 * p4 * (p4 + 2) || S8 * (p4 + 1) * (p4 + 1) ≤ 2 * M8 * p4 * p4 then true
    else
      let M9 := M8 * p4
      let S9 := S8 * (p4 + 1)
      let ok :=
        if badV3 D S9 || 2 * M9 ≤ S9 then true
        else checkP5 M9 S9 D p4 (nextV3Cap D v3Cap S9) no7
      ok && checkP4List M8 S8 D p4_lo v3Cap no7 rest

private def checkP3List (M7 S7 D p2 : ℕ) (v3Cap no7 : Bool) : List ℕ → Bool
  | [] => true
  | p3 :: rest =>
    if p3 ≤ p2 then checkP3List M7 S7 D p2 v3Cap no7 rest
    else if LIMIT ≤ M7 * p3 * (p3 + 2) * (p3 + 4) ||
            S7 * (p3 + 1) * (p3 + 1) * (p3 + 1) ≤ 2 * M7 * p3 * p3 * p3 then true
    else
      let M8 := M7 * p3
      let S8 := S7 * (p3 + 1)
      let ok :=
        if badV3 D S8 || 2 * M8 ≤ S8 then true
        else
          let vc := nextV3Cap D v3Cap S8
          let p4_lo := max p3 (S8 / (2 * M8 - S8))
          checkP4List M8 S8 D p4_lo vc no7 (getPList vc no7)
      ok && checkP3List M7 S7 D p2 v3Cap no7 rest

private def checkP2List (M6 S6 D p1 : ℕ) (v3Cap no7 : Bool) : List ℕ → Bool
  | [] => true
  | p2 :: rest =>
    if p2 ≤ p1 then checkP2List M6 S6 D p1 v3Cap no7 rest
    else if LIMIT ≤ M6 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6) ||
            S6 * (p2 + 1) * (p2 + 1) * (p2 + 1) * (p2 + 1) ≤ 2 * M6 * p2 * p2 * p2 * p2 then true
    else
      let M7 := M6 * p2
      let S7 := S6 * (p2 + 1)
      let ok :=
        if badV3 D S7 then true
        else
          let vc := nextV3Cap D v3Cap S7
          checkP3List M7 S7 D p2 vc no7 (getPList vc no7)
      ok && checkP2List M6 S6 D p1 v3Cap no7 rest

private def checkP1List (M5 S5 D : ℕ) (v3Cap no7 : Bool) : List ℕ → Bool
  | [] => true
  | p1 :: rest =>
    if LIMIT ≤ M5 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) ||
       S5 * (p1 + 1) * (p1 + 1) * (p1 + 1) * (p1 + 1) * (p1 + 1) ≤ 2 * M5 * p1 * p1 * p1 * p1 * p1 then true
    else
      let M6 := M5 * p1
      let S6 := S5 * (p1 + 1)
      let ok :=
        if badV3 D S6 then true
        else
          let vc := nextV3Cap D v3Cap S6
          checkP2List M6 S6 D p1 vc no7 (getPList vc no7)
      ok && checkP1List M5 S5 D v3Cap no7 rest

private def checkOneSqLoop (M5 S5 D st : ℕ) (v3Cap no7 : Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, q =>
    if LIMIT ≤ M5 * q * q * 83 * 85 * 87 * 89 then true
    else
      let sq := q * q + q + 1
      let ok :=
        if okCand q && (!v3Cap || sq % 3 != 0) && (!no7 || sq % 7 != 0) &&
           sq % 17 != 0 && sq % 19 != 0 && sq % 43 != 0 then
          let M6 := M5 * q * q
          let S6 := S5 * sq
          if badV3 D S6 then true
          else
            let vc := nextV3Cap D v3Cap S6
            checkP2List M6 S6 D 0 vc no7 (getPList vc no7)
        else true
      ok && checkOneSqLoop M5 S5 D st v3Cap no7 fuel (q + st)

private def checkPrefixA1 (e3 e19 e43 D : ℕ) : Bool :=
  let M5 := 3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43
  if LIMIT ≤ M5 * P5_MIN then true
  else
    let S5 := sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 43 e43
    if S5 % 17 == 0 || S5 % 19 == 0 || S5 % 43 == 0 || S5 % 27 == 0 then true
    else if (D == 2 && (S5 % 3 == 0 || S5 % 7 == 0)) ||
            (D == 6 && (S5 % 9 == 0 || S5 % 7 == 0)) ||
            (D == 14 && S5 % 3 == 0) then true
    else
      let no7 := D != 14
      let v3Cap0 := (D != 6) || (S5 % 3 == 0)
      checkP1List M5 S5 D v3Cap0 no7 (getPList v3Cap0 no7)

private def checkPrefix1Sq (e3 e19 e43 D : ℕ) : Bool :=
  let M5 := 3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43
  if LIMIT ≤ M5 * P5_MIN * 83 then true
  else
    let S5 := sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 43 e43
    if S5 % 17 == 0 || S5 % 19 == 0 || S5 % 43 == 0 || S5 % 27 == 0 then true
    else if (D == 2 && (S5 % 3 == 0 || S5 % 7 == 0)) ||
            (D == 6 && (S5 % 9 == 0 || S5 % 7 == 0)) ||
            (D == 14 && S5 % 3 == 0) then true
    else
      let no7 := D != 14
      let v3Cap0 := (D != 6) || (S5 % 3 == 0)
      let st := if v3Cap0 then 6 else 2
      checkOneSqLoop M5 S5 D st v3Cap0 no7 160 83

private def checkAllA1 (D : ℕ) : Bool :=
  [4, 5, 6, 7, 8, 9, 10].all fun e3 =>
    [1, 2, 3].all fun e19 =>
      [1, 2].all fun e43 =>
        checkPrefixA1 e3 e19 e43 D

private def checkAll1Sq (D : ℕ) : Bool :=
  [4, 5, 6, 7, 8, 9, 10].all fun e3 =>
    [1, 2, 3].all fun e19 =>
      [1, 2].all fun e43 =>
        checkPrefix1Sq e3 e19 e43 D

private def checkComplete (L : List ℕ) (v3Cap no7 : Bool) : Bool :=
  (List.range' 83 3167).all fun k =>
    if okCand k && (!v3Cap || k % 3 == 1) && (!no7 || (k + 1) % 7 != 0) &&
       (k + 1) % 17 != 0 && (k + 1) % 19 != 0 && (k + 1) % 43 != 0 then
      k ∈ L
    else true

private def isSortedLt : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isSortedLt (b :: t)

private lemma P_m1_sorted : isSortedLt P_m1 = true := by decide +kernel
private lemma P_no7_sorted : isSortedLt P_no7 = true := by decide +kernel
private lemma P_m1_no7_sorted : isSortedLt P_m1_no7 = true := by decide +kernel
private lemma comp_m1 : checkComplete P_m1 true false = true := by decide +kernel
private lemma comp_no7 : checkComplete P_no7 false true = true := by decide +kernel
private lemma comp_m1_no7 : checkComplete P_m1_no7 true true = true := by decide +kernel
private lemma ok_d2_a1 : checkAllA1 2 = true := by decide +kernel
private lemma ok_d2_1sq : checkAll1Sq 2 = true := by decide +kernel
private lemma ok_d6_1sq : checkAll1Sq 6 = true := by decide +kernel
private lemma ok_d14_1sq : checkAll1Sq 14 = true := by decide +kernel
private lemma ok_d6_a1 : checkAllA1 6 = true := by decide +kernel
private lemma ok_d14_a1 : checkAllA1 14 = true := by decide +kernel

/- ### Part 5: Soundness of prime-list membership and small-excess checkers -/

private lemma okCand_of_prime_ge_83 {p : ℕ} (hp : p.Prime) (h83 : 83 ≤ p) : okCand p = true := by
  unfold okCand
  simp only [Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨prime_mod_ne_zero_of_lt hp (by decide) (by omega),
    prime_mod_ne_zero_of_lt hp (by decide) (by omega)⟩,
    prime_mod_ne_zero_of_lt hp (by decide) (by omega)⟩,
    prime_mod_ne_zero_of_lt hp (by decide) (by omega)⟩,
    prime_mod_ne_zero_of_lt hp (by decide) (by omega)⟩,
    prime_mod_ne_zero_of_lt hp (by decide) (by omega)⟩,
    prime_mod_ne_zero_of_lt hp (by decide) (by omega)⟩,
    prime_mod_ne_zero_of_lt hp (by decide) (by omega)⟩,
    prime_mod_ne_zero_of_lt hp (by decide) (by omega)⟩,
    prime_mod_ne_zero_of_lt hp (by decide) (by omega)⟩,
    prime_mod_ne_zero_of_lt hp (by decide) (by omega)⟩,
    prime_mod_ne_zero_of_lt hp (by decide) (by omega)⟩,
    prime_mod_ne_zero_of_lt hp (by decide) (by omega)⟩,
    prime_mod_ne_zero_of_lt hp (by decide) (by omega)⟩,
    prime_mod_ne_zero_of_lt hp (by decide) (by omega)⟩,
    prime_mod_ne_zero_of_lt hp (by decide) (by omega)⟩

private lemma pairwise_of_isSortedLt : ∀ {L : List ℕ}, isSortedLt L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    unfold isSortedLt at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_of_isSortedLt h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ih⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 (ih.1 x hx')

private lemma getPList_pairwise (v3Cap no7 : Bool) : (getPList v3Cap no7).Pairwise (· < ·) := by
  cases v3Cap <;> cases no7 <;> simp only [getPList, ite_true, Bool.false_eq_true, ite_false]
  · exact pairwise_of_isSortedLt P_no7_sorted
  · exact pairwise_of_isSortedLt P_no7_sorted
  · exact pairwise_of_isSortedLt P_m1_sorted
  · exact pairwise_of_isSortedLt P_m1_no7_sorted

private lemma all_pos_of_all {L : List ℕ} (h : L.all (fun x => decide (0 < x)) = true) :
    ∀ x ∈ L, 0 < x := by
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

private lemma P_m1_all_pos : P_m1.all (fun x => decide (0 < x)) = true := by decide +kernel
private lemma P_no7_all_pos : P_no7.all (fun x => decide (0 < x)) = true := by decide +kernel
private lemma P_m1_no7_all_pos : P_m1_no7.all (fun x => decide (0 < x)) = true := by decide +kernel

private lemma getPList_pos (v3Cap no7 : Bool) : ∀ x ∈ getPList v3Cap no7, 0 < x := by
  cases v3Cap <;> cases no7 <;> simp only [getPList, ite_true, Bool.false_eq_true, ite_false]
  · exact all_pos_of_all P_no7_all_pos
  · exact all_pos_of_all P_no7_all_pos
  · exact all_pos_of_all P_m1_all_pos
  · exact all_pos_of_all P_m1_no7_all_pos

private lemma mem_of_checkComplete {L : List ℕ} {v3Cap no7 : Bool}
    (hcomp : checkComplete L v3Cap no7 = true) {p : ℕ}
    (hp : p.Prime) (h83 : 83 ≤ p) (hlt : p < 3250)
    (h3 : v3Cap = true → ¬ 3 ∣ p + 1) (h7 : no7 = true → ¬ 7 ∣ p + 1)
    (h17 : (p + 1) % 17 ≠ 0) (h19 : (p + 1) % 19 ≠ 0) (h43 : (p + 1) % 43 ≠ 0) :
    p ∈ L := by
  unfold checkComplete at hcomp
  rw [List.all_eq_true] at hcomp
  have hmem_r : p ∈ List.range' 83 3167 := mem_range'_of_le h83 (by omega)
  have h := hcomp p hmem_r
  have hcond : (okCand p && (!v3Cap || p % 3 == 1) && (!no7 || (p + 1) % 7 != 0) &&
      (p + 1) % 17 != 0 && (p + 1) % 19 != 0 && (p + 1) % 43 != 0) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨okCand_of_prime_ge_83 hp h83, ?_⟩, ?_⟩, h17⟩, h19⟩, h43⟩
    · cases v3Cap with
      | false => exact Or.inl rfl
      | true => exact Or.inr (mod3_eq_one_of_prime hp (by omega) (h3 rfl))
    · cases no7 with
      | false => exact Or.inl rfl
      | true => exact Or.inr (fun hm => h7 rfl (Nat.dvd_of_mod_eq_zero hm))
  rw [hcond, if_pos rfl] at h
  exact decide_eq_true_eq.mp h

private lemma mem_getPList {v3Cap no7 : Bool} (hvalid : v3Cap = true ∨ no7 = true) {p : ℕ}
    (hp : p.Prime) (h83 : 83 ≤ p) (hlt : p < 3250)
    (h3 : v3Cap = true → ¬ 3 ∣ p + 1) (h7 : no7 = true → ¬ 7 ∣ p + 1)
    (h17 : (p + 1) % 17 ≠ 0) (h19 : (p + 1) % 19 ≠ 0) (h43 : (p + 1) % 43 ≠ 0) :
    p ∈ getPList v3Cap no7 := by
  cases v3Cap <;> cases no7
  · simp at hvalid
  · exact mem_of_checkComplete comp_no7 hp h83 hlt h3 h7 h17 h19 h43
  · exact mem_of_checkComplete comp_m1 hp h83 hlt h3 h7 h17 h19 h43
  · exact mem_of_checkComplete comp_m1_no7 hp h83 hlt h3 h7 h17 h19 h43

private lemma badV3_false_of_ndvd {D S Sfull : ℕ} (hd : S ∣ Sfull)
    (h9 : D = 6 → ¬ 9 ∣ Sfull) (h3 : D ≠ 6 → ¬ 3 ∣ Sfull) :
    badV3 D S = false := by
  unfold badV3
  cases h : ((D == 6 && S % 9 == 0) || (D != 6 && S % 3 == 0)) with
  | false => rfl
  | true =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    rcases h with ⟨rfl, hm⟩ | ⟨hne, hm⟩
    · exact False.elim (h9 rfl (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hd))
    · exact False.elim (h3 hne (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hd))

private lemma nextV3Cap_sound {D S x Sfull : ℕ} {v3Cap : Bool}
    (hd : S * x ∣ Sfull)
    (hprev : v3Cap = true → ¬ 3 ∣ x)
    (h9 : D = 6 → ¬ 9 ∣ Sfull) :
    nextV3Cap D v3Cap S = true → ¬ 3 ∣ x := by
  unfold nextV3Cap
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  intro h
  rcases h with hv | ⟨rfl, hm⟩
  · exact hprev hv
  · exact not_dvd_rhs_of_mul_not_dvd (Nat.dvd_of_mod_eq_zero hm)
      (by simpa [show (3 : ℕ) * 3 = 9 by decide] using h9 rfl) hd

private lemma checkP5_sound {M9 S9 D p4 p5 : ℕ} {v3Cap no7 : Bool}
    (hok : checkP5 M9 S9 D p4 v3Cap no7 = true)
    (hp5 : p5.Prime) (hp5_83 : 83 ≤ p5) (hp45 : p4 < p5)
    (hlim : M9 * p5 < LIMIT) (hdef9 : S9 < 2 * M9)
    (heq : S9 * (p5 + 1) = 2 * (M9 * p5) + D)
    (h3 : v3Cap = true → ¬ 3 ∣ p5 + 1) (h7 : no7 = true → ¬ 7 ∣ p5 + 1)
    (h17 : (p5 + 1) % 17 ≠ 0) (h19 : (p5 + 1) % 19 ≠ 0) (h43 : (p5 + 1) % 43 ≠ 0)
    (hbad : badV3 D (S9 * (p5 + 1)) = false) : False := by
  have hA_pos : 0 < 2 * M9 - S9 := by omega
  have hmul : (2 * M9 - S9) * p5 + D = S9 := by
    have h1 : (2 * M9 - S9) * p5 + S9 * p5 = 2 * M9 * p5 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef9)]
    have h2 : S9 * p5 + S9 = 2 * M9 * p5 + D := by
      calc S9 * p5 + S9 = S9 * (p5 + 1) := by ring
        _ = 2 * (M9 * p5) + D := heq
        _ = 2 * M9 * p5 + D := by ring
    omega
  have hS9_gt_D : ¬ S9 ≤ D := by
    have hp5_pos : 0 < p5 := by omega
    have hprod : 0 < (2 * M9 - S9) * p5 := Nat.mul_pos hA_pos hp5_pos
    omega
  have hBA : S9 - D = (2 * M9 - S9) * p5 := by omega
  have hmod : (S9 - D) % (2 * M9 - S9) = 0 := by rw [hBA, Nat.mul_mod_right]
  have hdiv : (S9 - D) / (2 * M9 - S9) = p5 := by rw [hBA, Nat.mul_div_cancel_left p5 hA_pos]
  unfold checkP5 at hok
  rw [if_neg hS9_gt_D] at hok
  dsimp only at hok
  have hmod_f : ((S9 - D) % (2 * M9 - S9) != 0) = false := by simp [hmod]
  rw [hmod_f, if_neg (by decide)] at hok
  rw [hdiv] at hok
  rw [if_neg (by simp [Nat.not_le.mpr hp45, Nat.not_le.mpr hlim])] at hok
  have hv3_f : (v3Cap && (p5 + 1) % 3 == 0) = false := by
    cases v3Cap with
    | false => rfl
    | true =>
      have : (p5 + 1) % 3 ≠ 0 := fun h => h3 rfl (Nat.dvd_of_mod_eq_zero h)
      simp [this]
  have h7_f : (no7 && (p5 + 1) % 7 == 0) = false := by
    cases no7 with
    | false => rfl
    | true =>
      have : (p5 + 1) % 7 ≠ 0 := fun h => h7 rfl (Nat.dvd_of_mod_eq_zero h)
      simp [this]
  have hokC : okCand p5 = true := okCand_of_prime_ge_83 hp5 hp5_83
  simp [hv3_f, h7_f, hbad, hokC, h17, h19, h43] at hok

private lemma checkP4List_sound {M8 S8 D p4_lo : ℕ} {v3Cap no7 : Bool} :
    ∀ (L : List ℕ), L.Pairwise (· < ·) → (∀ x ∈ L, 0 < x) →
      checkP4List M8 S8 D p4_lo v3Cap no7 L = true →
      ∀ {p4 p5 Sfull : ℕ},
        p4 ∈ L → p4_lo < p4 → p5.Prime → 83 ≤ p5 → p4 + 2 ≤ p5 →
        M8 * p4 * p5 < LIMIT →
        S8 * (p4 + 1) * (p5 + 1) = 2 * (M8 * p4 * p5) + D →
        2 * (M8 * p4 * p5) < S8 * (p4 + 1) * (p5 + 1) →
        S8 * (p4 + 1) < 2 * (M8 * p4) →
        S8 * (p4 + 1) * (p5 + 1) ∣ Sfull →
        (D = 6 → ¬ 9 ∣ Sfull) → (D ≠ 6 → ¬ 3 ∣ Sfull) →
        (v3Cap = true → ¬ 3 ∣ p5 + 1) → (no7 = true → ¬ 7 ∣ p5 + 1) →
        (p5 + 1) % 17 ≠ 0 → (p5 + 1) % 19 ≠ 0 → (p5 + 1) % 43 ≠ 0 →
        False
  | [], _, _, _, _, _, _ => by intro hmem; simp at hmem
  | x :: rest, hpw, hpos, hok, p4, p5, Sfull => by
    intro hmem hlo hp5 hp5_83 hp45 hlim heq hAb hdef9 hdS h9 h3f h3_5 h7_5 h17_5 h19_5 h43_5
    rw [List.pairwise_cons] at hpw
    have hx_pos : 0 < x := hpos x (List.mem_cons_self ..)
    have hrest_pos : ∀ y ∈ rest, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
    unfold checkP4List at hok
    by_cases hskip : x ≤ p4_lo
    · rw [if_pos hskip] at hok
      have hmem' : p4 ∈ rest := (List.mem_cons.mp hmem).resolve_left (by omega)
      exact checkP4List_sound rest hpw.2 hrest_pos hok hmem' hlo hp5 hp5_83 hp45 hlim heq hAb
        hdef9 hdS h9 h3f h3_5 h7_5 h17_5 h19_5 h43_5
    · rw [if_neg hskip] at hok
      have hx_le : x ≤ p4 := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact le_refl _
        · exact le_of_lt (hpw.1 p4 hr)
      have hnot_lim : ¬ LIMIT ≤ M8 * x * (x + 2) := by
        have h1 : M8 * x * (x + 2) ≤ M8 * p4 * p5 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left M8 hx_le) (by omega)
        omega
      have hnot_ab : ¬ S8 * (x + 1) * (x + 1) ≤ 2 * M8 * x * x := by
        intro hab
        have h4 := succ_mul_le_of_le hx_le
        have h5 := succ_mul_le_of_le (by omega : x ≤ p5)
        have hlt : 2 * (M8 * p4 * p5) * (x * x) < S8 * (p4 + 1) * (p5 + 1) * (x * x) :=
          Nat.mul_lt_mul_of_pos_right hAb (Nat.mul_pos hx_pos hx_pos)
        have hle : S8 * (p4 + 1) * (p5 + 1) * (x * x) ≤ 2 * (M8 * p4 * p5) * (x * x) := by
          calc S8 * (p4 + 1) * (p5 + 1) * (x * x)
              = S8 * ((p4 + 1) * x) * ((p5 + 1) * x) := by ring
            _ ≤ S8 * (p4 * (x + 1)) * (p5 * (x + 1)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left S8 h4) h5
            _ = (S8 * (x + 1) * (x + 1)) * (p4 * p5) := by ring
            _ ≤ (2 * M8 * x * x) * (p4 * p5) := Nat.mul_le_mul_right _ hab
            _ = 2 * (M8 * p4 * p5) * (x * x) := by ring
        omega
      rw [if_neg (by simp [hnot_lim, hnot_ab])] at hok
      dsimp only at hok
      rw [Bool.and_eq_true] at hok
      rcases hok with ⟨hok_here, hok_next⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hbad9 : badV3 D (S8 * (p4 + 1)) = false :=
          badV3_false_of_ndvd (dvd_trans (dvd_mul_right _ _) hdS) h9 h3f
        have hbad10 : badV3 D (S8 * (p4 + 1) * (p5 + 1)) = false :=
          badV3_false_of_ndvd hdS h9 h3f
        have hdef9_f : ¬ 2 * (M8 * p4) ≤ S8 * (p4 + 1) := Nat.not_le.mpr hdef9
        rw [if_neg (by simp [hbad9, hdef9_f])] at hok_here
        exact checkP5_sound hok_here hp5 hp5_83 (by omega) hlim hdef9 heq
          (nextV3Cap_sound hdS h3_5 h9) h7_5 h17_5 h19_5 h43_5 hbad10
      · exact checkP4List_sound rest hpw.2 hrest_pos hok_next hmem' hlo hp5 hp5_83 hp45 hlim heq hAb
          hdef9 hdS h9 h3f h3_5 h7_5 h17_5 h19_5 h43_5

private lemma checkP3List_sound {M7 S7 D p2 : ℕ} {v3Cap no7 : Bool}
    (hvalid : v3Cap = true ∨ no7 = true) :
    ∀ (L : List ℕ), L.Pairwise (· < ·) → (∀ x ∈ L, 0 < x) →
      checkP3List M7 S7 D p2 v3Cap no7 L = true →
      ∀ {p3 p4 p5 Sfull : ℕ},
        p3 ∈ L → p2 < p3 → p4.Prime → p5.Prime →
        83 ≤ p4 → p4 < 3250 → 83 ≤ p5 → p3 + 2 ≤ p4 → p4 + 2 ≤ p5 →
        M7 * p3 * p4 * p5 < LIMIT →
        S7 * (p3 + 1) * (p4 + 1) * (p5 + 1) = 2 * (M7 * p3 * p4 * p5) + D →
        2 * (M7 * p3 * p4 * p5) < S7 * (p3 + 1) * (p4 + 1) * (p5 + 1) →
        S7 * (p3 + 1) * (p4 + 1) < 2 * (M7 * p3 * p4) →
        S7 * (p3 + 1) * (p4 + 1) * (p5 + 1) ∣ Sfull →
        (D = 6 → ¬ 9 ∣ Sfull) → (D ≠ 6 → ¬ 3 ∣ Sfull) →
        (v3Cap = true → ¬ 3 ∣ p4 + 1) → (v3Cap = true → ¬ 3 ∣ p5 + 1) →
        (no7 = true → ¬ 7 ∣ p4 + 1) → (no7 = true → ¬ 7 ∣ p5 + 1) →
        (p4 + 1) % 17 ≠ 0 → (p4 + 1) % 19 ≠ 0 → (p4 + 1) % 43 ≠ 0 →
        (p5 + 1) % 17 ≠ 0 → (p5 + 1) % 19 ≠ 0 → (p5 + 1) % 43 ≠ 0 →
        False
  | [], _, _, _, _, _, _, _ => by intro hmem; simp at hmem
  | x :: rest, hpw, hpos, hok, p3, p4, p5, Sfull => by
    intro hmem hlo hp4 hp5 hp4_83 hp4_lt hp5_83 hp34 hp45 hlim heq hAb hdef9 hdS
      h9 h3f h3_4 h3_5 h7_4 h7_5 h17_4 h19_4 h43_4 h17_5 h19_5 h43_5
    rw [List.pairwise_cons] at hpw
    have hx_pos : 0 < x := hpos x (List.mem_cons_self ..)
    have hrest_pos : ∀ y ∈ rest, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
    unfold checkP3List at hok
    by_cases hskip : x ≤ p2
    · rw [if_pos hskip] at hok
      have hmem' : p3 ∈ rest := (List.mem_cons.mp hmem).resolve_left (by omega)
      exact checkP3List_sound hvalid rest hpw.2 hrest_pos hok hmem' hlo hp4 hp5 hp4_83 hp4_lt hp5_83
        hp34 hp45 hlim heq hAb hdef9 hdS h9 h3f h3_4 h3_5 h7_4 h7_5 h17_4 h19_4 h43_4 h17_5 h19_5 h43_5
    · rw [if_neg hskip] at hok
      have hx_le : x ≤ p3 := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact le_refl _
        · exact le_of_lt (hpw.1 p3 hr)
      have hnot_lim : ¬ LIMIT ≤ M7 * x * (x + 2) * (x + 4) := by
        have h1 : M7 * x * (x + 2) * (x + 4) ≤ M7 * p3 * p4 * p5 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M7 hx_le) (by omega)) (by omega)
        omega
      have hnot_ab : ¬ S7 * (x + 1) * (x + 1) * (x + 1) ≤ 2 * M7 * x * x * x := by
        intro hab
        have h3 := succ_mul_le_of_le hx_le
        have h4 := succ_mul_le_of_le (by omega : x ≤ p4)
        have h5 := succ_mul_le_of_le (by omega : x ≤ p5)
        have hlt : 2 * (M7 * p3 * p4 * p5) * (x * x * x) <
            S7 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (x * x * x) :=
          Nat.mul_lt_mul_of_pos_right hAb (mul_pos (mul_pos hx_pos hx_pos) hx_pos)
        have hle : S7 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (x * x * x) ≤
            2 * (M7 * p3 * p4 * p5) * (x * x * x) := by
          calc S7 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (x * x * x)
              = S7 * ((p3 + 1) * x) * ((p4 + 1) * x) * ((p5 + 1) * x) := by ring
            _ ≤ S7 * (p3 * (x + 1)) * (p4 * (x + 1)) * (p5 * (x + 1)) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left S7 h3) h4) h5
            _ = (S7 * (x + 1) * (x + 1) * (x + 1)) * (p3 * p4 * p5) := by ring
            _ ≤ (2 * M7 * x * x * x) * (p3 * p4 * p5) := Nat.mul_le_mul_right _ hab
            _ = 2 * (M7 * p3 * p4 * p5) * (x * x * x) := by ring
        omega
      rw [if_neg (by simp [hnot_lim, hnot_ab])] at hok
      dsimp only at hok
      rw [Bool.and_eq_true] at hok
      rcases hok with ⟨hok_here, hok_next⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hdef8 : S7 * (p3 + 1) < 2 * (M7 * p3) := deficient_mul_left_a1 hdef9
        have hbad8 : badV3 D (S7 * (p3 + 1)) = false :=
          badV3_false_of_ndvd (dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hdS) h9 h3f
        have hdef8_f : ¬ 2 * (M7 * p3) ≤ S7 * (p3 + 1) := Nat.not_le.mpr hdef8
        rw [if_neg (by simp [hbad8, hdef8_f])] at hok_here
        set vc := nextV3Cap D v3Cap (S7 * (p3 + 1))
        have hvalid' : vc = true ∨ no7 = true := by
          rcases hvalid with h | h
          · exact Or.inl (by simp [vc, nextV3Cap, h])
          · exact Or.inr h
        have h3_4' : vc = true → ¬ 3 ∣ p4 + 1 :=
          nextV3Cap_sound (dvd_trans (dvd_mul_right _ _) hdS) h3_4 h9
        have h3_5' : vc = true → ¬ 3 ∣ p5 + 1 :=
          nextV3Cap_sound (dvd_trans ⟨p4 + 1, by ring⟩ hdS) h3_5 h9
        have hp4_mem : p4 ∈ getPList vc no7 :=
          mem_getPList hvalid' hp4 hp4_83 hp4_lt h3_4' h7_4 h17_4 h19_4 h43_4
        have hdiv_lt : S7 * (p3 + 1) / (2 * (M7 * p3) - S7 * (p3 + 1)) < p4 := by
          apply Nat.div_lt_of_lt_mul
          have h1 : (2 * (M7 * p3) - S7 * (p3 + 1)) * p4 + S7 * (p3 + 1) * p4 = 2 * (M7 * p3) * p4 := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef8)]
          have h2 : S7 * (p3 + 1) * p4 + S7 * (p3 + 1) < 2 * (M7 * p3) * p4 := by
            calc S7 * (p3 + 1) * p4 + S7 * (p3 + 1) = S7 * (p3 + 1) * (p4 + 1) := by ring
              _ < 2 * (M7 * p3 * p4) := hdef9
              _ = 2 * (M7 * p3) * p4 := by ring
          omega
        have hp4_lo_lt : max p3 (S7 * (p3 + 1) / (2 * (M7 * p3) - S7 * (p3 + 1))) < p4 :=
          max_lt (by omega) hdiv_lt
        exact checkP4List_sound (getPList vc no7) (getPList_pairwise vc no7) (getPList_pos vc no7)
          hok_here hp4_mem hp4_lo_lt hp5 hp5_83 hp45 hlim heq hAb hdef9 hdS h9 h3f h3_5' h7_5 h17_5 h19_5 h43_5
      · exact checkP3List_sound hvalid rest hpw.2 hrest_pos hok_next hmem' hlo hp4 hp5 hp4_83 hp4_lt hp5_83
          hp34 hp45 hlim heq hAb hdef9 hdS h9 h3f h3_4 h3_5 h7_4 h7_5 h17_4 h19_4 h43_4 h17_5 h19_5 h43_5

private lemma checkP2List_sound {M6 S6 D p1 : ℕ} {v3Cap no7 : Bool}
    (hvalid : v3Cap = true ∨ no7 = true) :
    ∀ (L : List ℕ), L.Pairwise (· < ·) → (∀ x ∈ L, 0 < x) →
      checkP2List M6 S6 D p1 v3Cap no7 L = true →
      ∀ {p2 p3 p4 p5 Sfull : ℕ},
        p2 ∈ L → p1 < p2 → p3.Prime → p4.Prime → p5.Prime →
        83 ≤ p3 → p3 < 3250 → 83 ≤ p4 → p4 < 3250 → 83 ≤ p5 →
        p2 + 2 ≤ p3 → p3 + 2 ≤ p4 → p4 + 2 ≤ p5 →
        M6 * p2 * p3 * p4 * p5 < LIMIT →
        S6 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) = 2 * (M6 * p2 * p3 * p4 * p5) + D →
        2 * (M6 * p2 * p3 * p4 * p5) < S6 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) →
        S6 * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (M6 * p2 * p3 * p4) →
        S6 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) ∣ Sfull →
        (D = 6 → ¬ 9 ∣ Sfull) → (D ≠ 6 → ¬ 3 ∣ Sfull) →
        (v3Cap = true → ¬ 3 ∣ p3 + 1) → (v3Cap = true → ¬ 3 ∣ p4 + 1) → (v3Cap = true → ¬ 3 ∣ p5 + 1) →
        (no7 = true → ¬ 7 ∣ p3 + 1) → (no7 = true → ¬ 7 ∣ p4 + 1) → (no7 = true → ¬ 7 ∣ p5 + 1) →
        (p3 + 1) % 17 ≠ 0 → (p3 + 1) % 19 ≠ 0 → (p3 + 1) % 43 ≠ 0 →
        (p4 + 1) % 17 ≠ 0 → (p4 + 1) % 19 ≠ 0 → (p4 + 1) % 43 ≠ 0 →
        (p5 + 1) % 17 ≠ 0 → (p5 + 1) % 19 ≠ 0 → (p5 + 1) % 43 ≠ 0 →
        False
  | [], _, _, _, _, _, _, _, _ => by intro hmem; simp at hmem
  | x :: rest, hpw, hpos, hok, p2, p3, p4, p5, Sfull => by
    intro hmem hlo hp3 hp4 hp5 hp3_83 hp3_lt hp4_83 hp4_lt hp5_83 hp23 hp34 hp45
      hlim heq hAb hdef9 hdS h9 h3f h3_3 h3_4 h3_5 h7_3 h7_4 h7_5
      h17_3 h19_3 h43_3 h17_4 h19_4 h43_4 h17_5 h19_5 h43_5
    rw [List.pairwise_cons] at hpw
    have hx_pos : 0 < x := hpos x (List.mem_cons_self ..)
    have hrest_pos : ∀ y ∈ rest, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
    unfold checkP2List at hok
    by_cases hskip : x ≤ p1
    · rw [if_pos hskip] at hok
      have hmem' : p2 ∈ rest := (List.mem_cons.mp hmem).resolve_left (by omega)
      exact checkP2List_sound hvalid rest hpw.2 hrest_pos hok hmem' hlo hp3 hp4 hp5
        hp3_83 hp3_lt hp4_83 hp4_lt hp5_83 hp23 hp34 hp45 hlim heq hAb hdef9 hdS h9 h3f
        h3_3 h3_4 h3_5 h7_3 h7_4 h7_5 h17_3 h19_3 h43_3 h17_4 h19_4 h43_4 h17_5 h19_5 h43_5
    · rw [if_neg hskip] at hok
      have hx_le : x ≤ p2 := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact le_refl _
        · exact le_of_lt (hpw.1 p2 hr)
      have hnot_lim : ¬ LIMIT ≤ M6 * x * (x + 2) * (x + 4) * (x + 6) := by
        have h1 : M6 * x * (x + 2) * (x + 4) * (x + 6) ≤ M6 * p2 * p3 * p4 * p5 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M6 hx_le)
            (by omega)) (by omega)) (by omega)
        omega
      have hnot_ab : ¬ S6 * (x + 1) * (x + 1) * (x + 1) * (x + 1) ≤ 2 * M6 * x * x * x * x := by
        intro hab
        have h2 := succ_mul_le_of_le hx_le
        have h3 := succ_mul_le_of_le (by omega : x ≤ p3)
        have h4 := succ_mul_le_of_le (by omega : x ≤ p4)
        have h5 := succ_mul_le_of_le (by omega : x ≤ p5)
        have hlt : 2 * (M6 * p2 * p3 * p4 * p5) * (x * x * x * x) <
            S6 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (x * x * x * x) :=
          Nat.mul_lt_mul_of_pos_right hAb (mul_pos (mul_pos (mul_pos hx_pos hx_pos) hx_pos) hx_pos)
        have hle : S6 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (x * x * x * x) ≤
            2 * (M6 * p2 * p3 * p4 * p5) * (x * x * x * x) := by
          calc S6 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (x * x * x * x)
              = S6 * ((p2 + 1) * x) * ((p3 + 1) * x) * ((p4 + 1) * x) * ((p5 + 1) * x) := by ring
            _ ≤ S6 * (p2 * (x + 1)) * (p3 * (x + 1)) * (p4 * (x + 1)) * (p5 * (x + 1)) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left S6 h2) h3) h4) h5
            _ = (S6 * (x + 1) * (x + 1) * (x + 1) * (x + 1)) * (p2 * p3 * p4 * p5) := by ring
            _ ≤ (2 * M6 * x * x * x * x) * (p2 * p3 * p4 * p5) := Nat.mul_le_mul_right _ hab
            _ = 2 * (M6 * p2 * p3 * p4 * p5) * (x * x * x * x) := by ring
        omega
      rw [if_neg (by simp [hnot_lim, hnot_ab])] at hok
      dsimp only at hok
      rw [Bool.and_eq_true] at hok
      rcases hok with ⟨hok_here, hok_next⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hbad7 : badV3 D (S6 * (p2 + 1)) = false :=
          badV3_false_of_ndvd (dvd_trans ⟨(p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩ hdS) h9 h3f
        rw [hbad7, if_neg (by decide)] at hok_here
        set vc := nextV3Cap D v3Cap (S6 * (p2 + 1))
        have hvalid' : vc = true ∨ no7 = true := by
          rcases hvalid with h | h
          · exact Or.inl (by simp [vc, nextV3Cap, h])
          · exact Or.inr h
        have h3_3' : vc = true → ¬ 3 ∣ p3 + 1 :=
          nextV3Cap_sound (dvd_trans ⟨(p4 + 1) * (p5 + 1), by ring⟩ hdS) h3_3 h9
        have h3_4' : vc = true → ¬ 3 ∣ p4 + 1 :=
          nextV3Cap_sound (dvd_trans ⟨(p3 + 1) * (p5 + 1), by ring⟩ hdS) h3_4 h9
        have h3_5' : vc = true → ¬ 3 ∣ p5 + 1 :=
          nextV3Cap_sound (dvd_trans ⟨(p3 + 1) * (p4 + 1), by ring⟩ hdS) h3_5 h9
        have hp3_mem : p3 ∈ getPList vc no7 :=
          mem_getPList hvalid' hp3 hp3_83 hp3_lt h3_3' h7_3 h17_3 h19_3 h43_3
        exact checkP3List_sound hvalid' (getPList vc no7) (getPList_pairwise vc no7) (getPList_pos vc no7)
          hok_here hp3_mem (by omega) hp4 hp5 hp4_83 hp4_lt hp5_83 hp34 hp45 hlim heq hAb hdef9 hdS
          h9 h3f h3_4' h3_5' h7_4 h7_5 h17_4 h19_4 h43_4 h17_5 h19_5 h43_5
      · exact checkP2List_sound hvalid rest hpw.2 hrest_pos hok_next hmem' hlo hp3 hp4 hp5
          hp3_83 hp3_lt hp4_83 hp4_lt hp5_83 hp23 hp34 hp45 hlim heq hAb hdef9 hdS h9 h3f
          h3_3 h3_4 h3_5 h7_3 h7_4 h7_5 h17_3 h19_3 h43_3 h17_4 h19_4 h43_4 h17_5 h19_5 h43_5

private lemma checkP1List_sound {M5 S5 D : ℕ} {v3Cap no7 : Bool}
    (hvalid : v3Cap = true ∨ no7 = true) :
    ∀ (L : List ℕ), L.Pairwise (· < ·) → (∀ x ∈ L, 0 < x) →
      checkP1List M5 S5 D v3Cap no7 L = true →
      ∀ {p1 p2 p3 p4 p5 Sfull : ℕ},
        p1 ∈ L → p2.Prime → p3.Prime → p4.Prime → p5.Prime →
        83 ≤ p2 → p2 < 3250 → 83 ≤ p3 → p3 < 3250 → 83 ≤ p4 → p4 < 3250 → 83 ≤ p5 →
        p1 + 2 ≤ p2 → p2 + 2 ≤ p3 → p3 + 2 ≤ p4 → p4 + 2 ≤ p5 →
        M5 * p1 * p2 * p3 * p4 * p5 < LIMIT →
        S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) =
          2 * (M5 * p1 * p2 * p3 * p4 * p5) + D →
        2 * (M5 * p1 * p2 * p3 * p4 * p5) <
          S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) →
        S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (M5 * p1 * p2 * p3 * p4) →
        S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) ∣ Sfull →
        (D = 6 → ¬ 9 ∣ Sfull) → (D ≠ 6 → ¬ 3 ∣ Sfull) →
        (v3Cap = true → ¬ 3 ∣ p2 + 1) → (v3Cap = true → ¬ 3 ∣ p3 + 1) →
        (v3Cap = true → ¬ 3 ∣ p4 + 1) → (v3Cap = true → ¬ 3 ∣ p5 + 1) →
        (no7 = true → ¬ 7 ∣ p2 + 1) → (no7 = true → ¬ 7 ∣ p3 + 1) →
        (no7 = true → ¬ 7 ∣ p4 + 1) → (no7 = true → ¬ 7 ∣ p5 + 1) →
        (p2 + 1) % 17 ≠ 0 → (p2 + 1) % 19 ≠ 0 → (p2 + 1) % 43 ≠ 0 →
        (p3 + 1) % 17 ≠ 0 → (p3 + 1) % 19 ≠ 0 → (p3 + 1) % 43 ≠ 0 →
        (p4 + 1) % 17 ≠ 0 → (p4 + 1) % 19 ≠ 0 → (p4 + 1) % 43 ≠ 0 →
        (p5 + 1) % 17 ≠ 0 → (p5 + 1) % 19 ≠ 0 → (p5 + 1) % 43 ≠ 0 →
        False
  | [], _, _, _, _, _, _, _, _, _ => by intro hmem; simp at hmem
  | x :: rest, hpw, hpos, hok, p1, p2, p3, p4, p5, Sfull => by
    intro hmem hp2 hp3 hp4 hp5 hp2_83 hp2_lt hp3_83 hp3_lt hp4_83 hp4_lt hp5_83
      hp12 hp23 hp34 hp45 hlim heq hAb hdef9 hdS h9 h3f
      h3_2 h3_3 h3_4 h3_5 h7_2 h7_3 h7_4 h7_5
      h17_2 h19_2 h43_2 h17_3 h19_3 h43_3 h17_4 h19_4 h43_4 h17_5 h19_5 h43_5
    rw [List.pairwise_cons] at hpw
    have hx_pos : 0 < x := hpos x (List.mem_cons_self ..)
    have hrest_pos : ∀ y ∈ rest, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
    have hx_le : x ≤ p1 := by
      rcases List.mem_cons.mp hmem with rfl | hr
      · exact le_refl _
      · exact le_of_lt (hpw.1 p1 hr)
    have hnot_lim : ¬ LIMIT ≤ M5 * x * (x + 2) * (x + 4) * (x + 6) * (x + 8) := by
      have h1 : M5 * x * (x + 2) * (x + 4) * (x + 6) * (x + 8) ≤ M5 * p1 * p2 * p3 * p4 * p5 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M5 hx_le)
          (by omega)) (by omega)) (by omega)) (by omega)
      omega
    have hnot_ab : ¬ S5 * (x + 1) * (x + 1) * (x + 1) * (x + 1) * (x + 1) ≤
        2 * M5 * x * x * x * x * x := by
      intro hab
      have h1 := succ_mul_le_of_le hx_le
      have h2 := succ_mul_le_of_le (by omega : x ≤ p2)
      have h3 := succ_mul_le_of_le (by omega : x ≤ p3)
      have h4 := succ_mul_le_of_le (by omega : x ≤ p4)
      have h5 := succ_mul_le_of_le (by omega : x ≤ p5)
      have hlt : 2 * (M5 * p1 * p2 * p3 * p4 * p5) * (x * x * x * x * x) <
          S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (x * x * x * x * x) :=
        Nat.mul_lt_mul_of_pos_right hAb
          (mul_pos (mul_pos (mul_pos (mul_pos hx_pos hx_pos) hx_pos) hx_pos) hx_pos)
      have hle : S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (x * x * x * x * x) ≤
          2 * (M5 * p1 * p2 * p3 * p4 * p5) * (x * x * x * x * x) := by
        calc S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (x * x * x * x * x)
            = S5 * ((p1 + 1) * x) * ((p2 + 1) * x) * ((p3 + 1) * x) * ((p4 + 1) * x) * ((p5 + 1) * x) := by ring
          _ ≤ S5 * (p1 * (x + 1)) * (p2 * (x + 1)) * (p3 * (x + 1)) * (p4 * (x + 1)) * (p5 * (x + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left S5 h1) h2) h3) h4) h5
          _ = (S5 * (x + 1) * (x + 1) * (x + 1) * (x + 1) * (x + 1)) * (p1 * p2 * p3 * p4 * p5) := by ring
          _ ≤ (2 * M5 * x * x * x * x * x) * (p1 * p2 * p3 * p4 * p5) := Nat.mul_le_mul_right _ hab
          _ = 2 * (M5 * p1 * p2 * p3 * p4 * p5) * (x * x * x * x * x) := by ring
      omega
    unfold checkP1List at hok
    rw [if_neg (by simp [hnot_lim, hnot_ab])] at hok
    dsimp only at hok
    rw [Bool.and_eq_true] at hok
    rcases hok with ⟨hok_here, hok_next⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hbad6 : badV3 D (S5 * (p1 + 1)) = false :=
        badV3_false_of_ndvd (dvd_trans ⟨(p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩ hdS) h9 h3f
      rw [hbad6, if_neg (by decide)] at hok_here
      set vc := nextV3Cap D v3Cap (S5 * (p1 + 1))
      have hvalid' : vc = true ∨ no7 = true := by
        rcases hvalid with h | h
        · exact Or.inl (by simp [vc, nextV3Cap, h])
        · exact Or.inr h
      have h3_2' : vc = true → ¬ 3 ∣ p2 + 1 :=
        nextV3Cap_sound (dvd_trans ⟨(p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩ hdS) h3_2 h9
      have h3_3' : vc = true → ¬ 3 ∣ p3 + 1 :=
        nextV3Cap_sound (dvd_trans ⟨(p2 + 1) * (p4 + 1) * (p5 + 1), by ring⟩ hdS) h3_3 h9
      have h3_4' : vc = true → ¬ 3 ∣ p4 + 1 :=
        nextV3Cap_sound (dvd_trans ⟨(p2 + 1) * (p3 + 1) * (p5 + 1), by ring⟩ hdS) h3_4 h9
      have h3_5' : vc = true → ¬ 3 ∣ p5 + 1 :=
        nextV3Cap_sound (dvd_trans ⟨(p2 + 1) * (p3 + 1) * (p4 + 1), by ring⟩ hdS) h3_5 h9
      have hp2_mem : p2 ∈ getPList vc no7 :=
        mem_getPList hvalid' hp2 hp2_83 hp2_lt h3_2' h7_2 h17_2 h19_2 h43_2
      exact checkP2List_sound hvalid' (getPList vc no7) (getPList_pairwise vc no7) (getPList_pos vc no7)
        hok_here hp2_mem (by omega) hp3 hp4 hp5 hp3_83 hp3_lt hp4_83 hp4_lt hp5_83 hp23 hp34 hp45
        hlim heq hAb hdef9 hdS h9 h3f h3_3' h3_4' h3_5' h7_3 h7_4 h7_5
        h17_3 h19_3 h43_3 h17_4 h19_4 h43_4 h17_5 h19_5 h43_5
    · exact checkP1List_sound hvalid rest hpw.2 hrest_pos hok_next hmem' hp2 hp3 hp4 hp5
        hp2_83 hp2_lt hp3_83 hp3_lt hp4_83 hp4_lt hp5_83 hp12 hp23 hp34 hp45
        hlim heq hAb hdef9 hdS h9 h3f h3_2 h3_3 h3_4 h3_5 h7_2 h7_3 h7_4 h7_5
        h17_2 h19_2 h43_2 h17_3 h19_3 h43_3 h17_4 h19_4 h43_4 h17_5 h19_5 h43_5

private lemma checkOneSqLoop_sound {M5 S5 D st : ℕ} {v3Cap no7 : Bool}
    (hst : st = if v3Cap then 6 else 2) (hvalid : v3Cap = true ∨ no7 = true) :
    ∀ (fuel q0 : ℕ), checkOneSqLoop M5 S5 D st v3Cap no7 fuel q0 = true →
      q0 % st = (if st = 2 then 1 else 5) →
      ∀ {q r1 r2 r3 r4 Sfull : ℕ},
        q.Prime → r1.Prime → r2.Prime → r3.Prime → r4.Prime →
        83 ≤ q → 83 ≤ r1 → r1 < 3250 → 83 ≤ r2 → r2 < 3250 → 83 ≤ r3 → r3 < 3250 → 83 ≤ r4 →
        q0 ≤ q → r1 + 2 ≤ r2 → r2 + 2 ≤ r3 → r3 + 2 ≤ r4 →
        M5 * q * q * r1 * r2 * r3 * r4 < LIMIT →
        S5 * (q * q + q + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1) * (r4 + 1) =
          2 * (M5 * q * q * r1 * r2 * r3 * r4) + D →
        2 * (M5 * q * q * r1 * r2 * r3 * r4) <
          S5 * (q * q + q + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1) * (r4 + 1) →
        S5 * (q * q + q + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1) <
          2 * (M5 * q * q * r1 * r2 * r3) →
        S5 * (q * q + q + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1) * (r4 + 1) ∣ Sfull →
        (D = 6 → ¬ 9 ∣ Sfull) → (D ≠ 6 → ¬ 3 ∣ Sfull) →
        (v3Cap = true → ¬ 3 ∣ q * q + q + 1) → (no7 = true → ¬ 7 ∣ q * q + q + 1) →
        (q * q + q + 1) % 17 ≠ 0 → (q * q + q + 1) % 19 ≠ 0 → (q * q + q + 1) % 43 ≠ 0 →
        (v3Cap = true → ¬ 3 ∣ r1 + 1) → (v3Cap = true → ¬ 3 ∣ r2 + 1) →
        (v3Cap = true → ¬ 3 ∣ r3 + 1) → (v3Cap = true → ¬ 3 ∣ r4 + 1) →
        (no7 = true → ¬ 7 ∣ r1 + 1) → (no7 = true → ¬ 7 ∣ r2 + 1) →
        (no7 = true → ¬ 7 ∣ r3 + 1) → (no7 = true → ¬ 7 ∣ r4 + 1) →
        (r1 + 1) % 17 ≠ 0 → (r1 + 1) % 19 ≠ 0 → (r1 + 1) % 43 ≠ 0 →
        (r2 + 1) % 17 ≠ 0 → (r2 + 1) % 19 ≠ 0 → (r2 + 1) % 43 ≠ 0 →
        (r3 + 1) % 17 ≠ 0 → (r3 + 1) % 19 ≠ 0 → (r3 + 1) % 43 ≠ 0 →
        (r4 + 1) % 17 ≠ 0 → (r4 + 1) % 19 ≠ 0 → (r4 + 1) % 43 ≠ 0 →
        False
  | 0, _, hok, _, _, _, _, _, _, _ => by simp [checkOneSqLoop] at hok
  | fuel + 1, q0, hok, hq0_mod, q, r1, r2, r3, r4, Sfull => by
    intro hq hr1 hr2 hr3 hr4 hq83 hr1_83 hr1_lt hr2_83 hr2_lt hr3_83 hr3_lt hr4_83
      hq0_le hr12 hr23 hr34 hlim heq hAb hdef9 hdS h9 h3f
      h3_q h7_q h17_q h19_q h43_q h3_1 h3_2 h3_3 h3_4 h7_1 h7_2 h7_3 h7_4
      h17_1 h19_1 h43_1 h17_2 h19_2 h43_2 h17_3 h19_3 h43_3 h17_4 h19_4 h43_4
    have hnot_lim : ¬ LIMIT ≤ M5 * q0 * q0 * 83 * 85 * 87 * 89 := by
      have h1 : M5 * q0 * q0 * 83 * 85 * 87 * 89 ≤ M5 * q * q * r1 * r2 * r3 * r4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left M5 hq0_le) hq0_le) hr1_83)
          (by omega)) (by omega)) (by omega)
      omega
    unfold checkOneSqLoop at hok
    rw [if_neg hnot_lim] at hok
    dsimp only at hok
    rw [Bool.and_eq_true] at hok
    rcases hok with ⟨hok_here, hok_next⟩
    by_cases hqeq : q = q0
    · subst hqeq
      have hcond : (okCand q && (!v3Cap || (q * q + q + 1) % 3 != 0) &&
          (!no7 || (q * q + q + 1) % 7 != 0) &&
          (q * q + q + 1) % 17 != 0 && (q * q + q + 1) % 19 != 0 && (q * q + q + 1) % 43 != 0) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne]
        refine ⟨⟨⟨⟨⟨okCand_of_prime_ge_83 hq hq83, ?_⟩, ?_⟩, h17_q⟩, h19_q⟩, h43_q⟩
        · cases v3Cap with
          | false => exact Or.inl rfl
          | true => exact Or.inr (fun h => h3_q rfl (Nat.dvd_of_mod_eq_zero h))
        · cases no7 with
          | false => exact Or.inl rfl
          | true => exact Or.inr (fun h => h7_q rfl (Nat.dvd_of_mod_eq_zero h))
      rw [hcond, if_pos rfl] at hok_here
      have hbad6 : badV3 D (S5 * (q * q + q + 1)) = false :=
        badV3_false_of_ndvd (dvd_trans ⟨(r1 + 1) * (r2 + 1) * (r3 + 1) * (r4 + 1), by ring⟩ hdS) h9 h3f
      rw [hbad6, if_neg (by decide)] at hok_here
      set vc := nextV3Cap D v3Cap (S5 * (q * q + q + 1))
      have hvalid' : vc = true ∨ no7 = true := by
        rcases hvalid with h | h
        · exact Or.inl (by simp [vc, nextV3Cap, h])
        · exact Or.inr h
      have h3_1' : vc = true → ¬ 3 ∣ r1 + 1 :=
        nextV3Cap_sound (dvd_trans ⟨(r2 + 1) * (r3 + 1) * (r4 + 1), by ring⟩ hdS) h3_1 h9
      have h3_2' : vc = true → ¬ 3 ∣ r2 + 1 :=
        nextV3Cap_sound (dvd_trans ⟨(r1 + 1) * (r3 + 1) * (r4 + 1), by ring⟩ hdS) h3_2 h9
      have h3_3' : vc = true → ¬ 3 ∣ r3 + 1 :=
        nextV3Cap_sound (dvd_trans ⟨(r1 + 1) * (r2 + 1) * (r4 + 1), by ring⟩ hdS) h3_3 h9
      have h3_4' : vc = true → ¬ 3 ∣ r4 + 1 :=
        nextV3Cap_sound (dvd_trans ⟨(r1 + 1) * (r2 + 1) * (r3 + 1), by ring⟩ hdS) h3_4 h9
      have hr1_mem : r1 ∈ getPList vc no7 :=
        mem_getPList hvalid' hr1 hr1_83 hr1_lt h3_1' h7_1 h17_1 h19_1 h43_1
      exact checkP2List_sound hvalid' (getPList vc no7) (getPList_pairwise vc no7) (getPList_pos vc no7)
        hok_here hr1_mem (by omega) hr2 hr3 hr4 hr2_83 hr2_lt hr3_83 hr3_lt hr4_83 hr12 hr23 hr34
        hlim heq hAb hdef9 hdS h9 h3f h3_2' h3_3' h3_4' h7_2 h7_3 h7_4
        h17_2 h19_2 h43_2 h17_3 h19_3 h43_3 h17_4 h19_4 h43_4
    · have hst26 : st = 2 ∨ st = 6 := by subst hst; cases v3Cap <;> simp
      have hq_mod : q % st = (if st = 2 then 1 else 5) := by
        subst hst
        cases v3Cap with
        | false =>
          simp only [Bool.false_eq_true, ite_false, ite_true]
          have h2 : q % 2 ≠ 0 := prime_mod_ne_zero_of_lt hq (by decide) (by omega)
          omega
        | true =>
          simp only [ite_true, show (6 : ℕ) ≠ 2 by decide, ite_false]
          exact mod6_eq_five_of_prime_sq hq (by omega) (h3_q rfl)
      have hnext_le : q0 + st ≤ q := add_step_q_le hst26 hq0_mod hq_mod (by omega)
      have hnext_mod : (q0 + st) % st = (if st = 2 then 1 else 5) := by rw [Nat.add_mod_right, hq0_mod]
      exact checkOneSqLoop_sound hst hvalid fuel (q0 + st) hok_next hnext_mod hq hr1 hr2 hr3 hr4
        hq83 hr1_83 hr1_lt hr2_83 hr2_lt hr3_83 hr3_lt hr4_83 hnext_le hr12 hr23 hr34
        hlim heq hAb hdef9 hdS h9 h3f h3_q h7_q h17_q h19_q h43_q
        h3_1 h3_2 h3_3 h3_4 h7_1 h7_2 h7_3 h7_4
        h17_1 h19_1 h43_1 h17_2 h19_2 h43_2 h17_3 h19_3 h43_3 h17_4 h19_4 h43_4

private lemma checkPrefix_sound
    {e3 e19 e43 D p1 p2 p3 p4 p5 a1 a2 a3 a4 a5 n S : ℕ}
    (hokA1_in : checkPrefixA1 e3 e19 e43 D = true)
    (hok1Sq_in : checkPrefix1Sq e3 e19 e43 D = true)
    (hD : D = 2 ∨ D = 6 ∨ D = 14)
    (he3 : 4 ≤ e3) (he19 : 1 ≤ e19) (he43 : 1 ≤ e43)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp1_83 : 83 ≤ p1) (hp2_89 : 89 ≤ p2) (hp3_97 : 97 ≤ p3)
    (hp4_101 : 101 ≤ p4) (hp5_103 : 103 ≤ p5)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hsig_eq : S = sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hS_eq : S = 2 * n + D)
    (hAb : 2 * n < S)
    (hdef_no5 : sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
    (hdef_no4 : sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5 <
      2 * (3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p5 ^ a5)) : False := by
  set M5 := 3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43
  set S5 := sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 43 e43
  have hM5_ge : M5_0 ≤ M5 := by
    have h3 : 81 ≤ 3 ^ e3 := calc 81 = 3 ^ 4 := by norm_num
      _ ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 289 (Nat.mul_le_mul_right 7 h3))
      (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he19) 19))
      (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he43) 43)
    simpa [M5_0, M5] using h1
  have hp2_83 : 83 ≤ p2 := le_trans (by decide) hp2_89
  have hp3_83 : 83 ≤ p3 := le_trans (by decide) hp3_97
  have hp4_83 : 83 ≤ p4 := le_trans (by decide) hp4_101
  have hp5_83 : 83 ≤ p5 := le_trans (by decide) hp5_103
  have hp13 : p1 + 2 ≤ p3 := le_trans hp12 (le_trans (Nat.le_add_right p2 2) hp23)
  have hp24 : p2 + 2 ≤ p4 := le_trans hp23 (le_trans (Nat.le_add_right p3 2) hp34)
  have hp35 : p3 + 2 ≤ p5 := le_trans hp34 (le_trans (Nat.le_add_right p4 2) hp45)
  have hp1_pow : 83 ≤ p1 ^ a1 := le_trans hp1_83 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha1) p1)
  have hp2_pow : 89 ≤ p2 ^ a2 := le_trans hp2_89 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha2) p2)
  have hp3_pow : 97 ≤ p3 ^ a3 := le_trans hp3_97 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha3) p3)
  have hp4_pow : 101 ≤ p4 ^ a4 := le_trans hp4_101 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha4) p4)
  have hp5_pow : 103 ≤ p5 ^ a5 := le_trans hp5_103 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha5) p5)
  have hp4_lt_3250 : p4 < 3250 := by
    by_contra hge; push Not at hge
    have h4 : 3250 ≤ p4 ^ a4 := le_trans hge (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha4) p4)
    have h5 : 3252 ≤ p5 ^ a5 := le_trans (le_trans (Nat.add_le_add_right hge 2) hp45)
      (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha5) p5)
    have hle : M5_0 * 83 * 89 * 97 * 3250 * 3252 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hM5_ge hp1_pow) hp2_pow) hp3_pow) h4) h5
    have hbig : LIMIT ≤ M5_0 * 83 * 89 * 97 * 3250 * 3252 := by norm_num [LIMIT, M5_0]
    linarith only [hn_lt, hle, hbig]
  have hp3_lt_3250 : p3 < 3250 := lt_of_le_of_lt (le_trans (Nat.le_add_right p3 2) hp34) hp4_lt_3250
  have hp2_lt_3250 : p2 < 3250 := lt_of_le_of_lt (le_trans (Nat.le_add_right p2 2) hp23) hp3_lt_3250
  have hp1_lt_3250 : p1 < 3250 := lt_of_le_of_lt (le_trans (Nat.le_add_right p1 2) hp12) hp2_lt_3250
  have hM5_P5_lt : M5 * P5_MIN < LIMIT := by
    have hle : M5 * P5_MIN ≤ n := by
      rw [hn_eq]
      calc M5 * P5_MIN = M5 * 83 * 89 * 97 * 101 * 103 := by dsimp only [P5_MIN]; ring
        _ ≤ M5 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left M5 hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    exact lt_of_le_of_lt hle hn_lt
  -- Divisibility exclusions on S from q | n and ¬ q | D
  have h27_n : 27 ∣ n := ⟨3 ^ (e3 - 3) * 7 * 289 * 19 ^ e19 * 43 ^ e43 *
    p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by
      have h3s : 3 ^ e3 = 27 * 3 ^ (e3 - 3) := by
        calc 3 ^ e3 = 3 ^ 3 * 3 ^ (e3 - 3) := by rw [← pow_add, Nat.add_sub_of_le (le_trans (by decide) he3)]
          _ = 27 * 3 ^ (e3 - 3) := by norm_num
      rw [hn_eq]; dsimp only [M5]; rw [h3s]; ring⟩
  have h9_n : 9 ∣ n := dvd_trans (by decide : 9 ∣ 27) h27_n
  have h3_n : 3 ∣ n := dvd_trans (by decide : 3 ∣ 9) h9_n
  have h7_n : 7 ∣ n := ⟨3 ^ e3 * 289 * 19 ^ e19 * 43 ^ e43 *
    p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by rw [hn_eq]; dsimp only [M5]; ring⟩
  have h17_n : 17 ∣ n := ⟨3 ^ e3 * 7 * 17 * 19 ^ e19 * 43 ^ e43 *
    p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by rw [hn_eq]; dsimp only [M5]; ring⟩
  have h19_n : 19 ∣ n := ⟨3 ^ e3 * 7 * 289 * 19 ^ (e19 - 1) * 43 ^ e43 *
    p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by
      have h19s : 19 ^ e19 = 19 * 19 ^ (e19 - 1) := by
        calc 19 ^ e19 = 19 ^ 1 * 19 ^ (e19 - 1) := by rw [← pow_add, Nat.add_sub_of_le he19]
          _ = 19 * 19 ^ (e19 - 1) := by ring
      rw [hn_eq]; dsimp only [M5]; rw [h19s]; ring⟩
  have h43_n : 43 ∣ n := ⟨3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ (e43 - 1) *
    p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by
      have h43s : 43 ^ e43 = 43 * 43 ^ (e43 - 1) := by
        calc 43 ^ e43 = 43 ^ 1 * 43 ^ (e43 - 1) := by rw [← pow_add, Nat.add_sub_of_le he43]
          _ = 43 * 43 ^ (e43 - 1) := by ring
      rw [hn_eq]; dsimp only [M5]; rw [h43s]; ring⟩
  have h27_ndS : ¬ 27 ∣ S := not_dvd_S_of_eq h27_n hS_eq (by rcases hD with rfl | rfl | rfl <;> decide)
  have h17_ndS : ¬ 17 ∣ S := not_dvd_S_of_eq h17_n hS_eq (by rcases hD with rfl | rfl | rfl <;> decide)
  have h19_ndS : ¬ 19 ∣ S := not_dvd_S_of_eq h19_n hS_eq (by rcases hD with rfl | rfl | rfl <;> decide)
  have h43_ndS : ¬ 43 ∣ S := not_dvd_S_of_eq h43_n hS_eq (by rcases hD with rfl | rfl | rfl <;> decide)
  have h9_ndS_6 : D = 6 → ¬ 9 ∣ S := fun h => not_dvd_S_of_eq h9_n hS_eq (by subst h; decide)
  have h3_ndS_no6 : D ≠ 6 → ¬ 3 ∣ S := fun h => not_dvd_S_of_eq h3_n hS_eq
    (by rcases hD with rfl | rfl | rfl <;> first | exact absurd rfl h | decide)
  have h7_ndS_no14 : D ≠ 14 → ¬ 7 ∣ S := fun h => not_dvd_S_of_eq h7_n hS_eq
    (by rcases hD with rfl | rfl | rfl <;> first | exact absurd rfl h | decide)
  have hS5_dvd_S : S5 ∣ S := ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5,
    by rw [hsig_eq]; ring⟩
  have hS5_mod : S5 % 17 ≠ 0 ∧ S5 % 19 ≠ 0 ∧ S5 % 43 ≠ 0 ∧ S5 % 27 ≠ 0 :=
    ⟨fun h => h17_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS5_dvd_S),
     fun h => h19_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS5_dvd_S),
     fun h => h43_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS5_dvd_S),
     fun h => h27_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS5_dvd_S)⟩
  have hskip1 : (S5 % 17 == 0 || S5 % 19 == 0 || S5 % 43 == 0 || S5 % 27 == 0) = false := by
    simp [hS5_mod.1, hS5_mod.2.1, hS5_mod.2.2.1, hS5_mod.2.2.2]
  have hskip2 : ((D == 2 && (S5 % 3 == 0 || S5 % 7 == 0)) ||
      (D == 6 && (S5 % 9 == 0 || S5 % 7 == 0)) ||
      (D == 14 && S5 % 3 == 0)) = false := by
    rcases hD with rfl | rfl | rfl
    · have h3 : S5 % 3 ≠ 0 := fun h => h3_ndS_no6 (by decide) (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS5_dvd_S)
      have h7 : S5 % 7 ≠ 0 := fun h => h7_ndS_no14 (by decide) (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS5_dvd_S)
      simp [h3, h7]
    · have h9 : S5 % 9 ≠ 0 := fun h => h9_ndS_6 rfl (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS5_dvd_S)
      have h7 : S5 % 7 ≠ 0 := fun h => h7_ndS_no14 (by decide) (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS5_dvd_S)
      simp [h9, h7]
    · have h3 : S5 % 3 ≠ 0 := fun h => h3_ndS_no6 (by decide) (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS5_dvd_S)
      simp [h3]
  unfold checkPrefixA1 at hokA1_in
  dsimp only at hokA1_in
  rw [if_neg (Nat.not_le.mpr hM5_P5_lt), if_neg (by rw [hskip1]; decide),
    if_neg (by rw [hskip2]; decide)] at hokA1_in
  -- Tail modular exclusions
  have htail_nd : ∀ {q : ℕ}, ¬ q ∣ S →
      ¬ q ∣ sigmaPE p1 a1 ∧ ¬ q ∣ sigmaPE p2 a2 ∧ ¬ q ∣ sigmaPE p3 a3 ∧
      ¬ q ∣ sigmaPE p4 a4 ∧ ¬ q ∣ sigmaPE p5 a5 := by
    intro q hq
    refine ⟨fun h => hq (dvd_trans h ⟨S5 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by rw [hsig_eq]; ring⟩),
            fun h => hq (dvd_trans h ⟨S5 * sigmaPE p1 a1 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by rw [hsig_eq]; ring⟩),
            fun h => hq (dvd_trans h ⟨S5 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p4 a4 * sigmaPE p5 a5, by rw [hsig_eq]; ring⟩),
            fun h => hq (dvd_trans h ⟨S5 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5, by rw [hsig_eq]; ring⟩),
            fun h => hq (dvd_trans h ⟨S5 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by rw [hsig_eq]; ring⟩)⟩
  have htail_mod : ∀ {q : ℕ}, ¬ q ∣ S →
      sigmaPE p1 a1 % q ≠ 0 ∧ sigmaPE p2 a2 % q ≠ 0 ∧ sigmaPE p3 a3 % q ≠ 0 ∧
      sigmaPE p4 a4 % q ≠ 0 ∧ sigmaPE p5 a5 % q ≠ 0 := by
    intro q hq
    have h := htail_nd hq
    exact ⟨fun hm => h.1 (Nat.dvd_of_mod_eq_zero hm),
           fun hm => h.2.1 (Nat.dvd_of_mod_eq_zero hm),
           fun hm => h.2.2.1 (Nat.dvd_of_mod_eq_zero hm),
           fun hm => h.2.2.2.1 (Nat.dvd_of_mod_eq_zero hm),
           fun hm => h.2.2.2.2 (Nat.dvd_of_mod_eq_zero hm)⟩
  have hm17 := htail_mod h17_ndS
  have hm19 := htail_mod h19_ndS
  have hm43 := htail_mod h43_ndS
  set no7 := (D != 14)
  set v3Cap0 := ((D != 6) || (S5 % 3 == 0))
  have hvalid0 : v3Cap0 = true ∨ no7 = true := by
    rcases hD with rfl | rfl | rfl
    · exact Or.inl (by simp [v3Cap0])
    · exact Or.inr (by simp [no7])
    · exact Or.inl (by simp [v3Cap0])
  have hno7_nd : ∀ {x : ℕ}, x ∣ S → no7 = true → ¬ 7 ∣ x := by
    intro x hxd hno7 h7x
    have hne : D ≠ 14 := by simpa [no7] using hno7
    exact h7_ndS_no14 hne (dvd_trans h7x hxd)
  have hv3Cap0_nd : ∀ {x : ℕ}, S5 * x ∣ S → v3Cap0 = true → ¬ 3 ∣ x := by
    intro x hxd hv
    have hv' : D ≠ 6 ∨ S5 % 3 = 0 := by
      simpa [v3Cap0, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] using hv
    rcases hv' with hne | hm
    · intro h3x; exact h3_ndS_no6 hne (dvd_trans (dvd_mul_of_dvd_right h3x S5) hxd)
    · by_cases h6 : D = 6
      · exact not_dvd_rhs_of_mul_not_dvd (Nat.dvd_of_mod_eq_zero hm)
          (by simpa [show (3 : ℕ) * 3 = 9 by decide] using h9_ndS_6 h6) hxd
      · intro h3x; exact h3_ndS_no6 h6 (dvd_trans (dvd_mul_of_dvd_right h3x S5) hxd)
  -- Size bounds kill a_i >= 3 and any two a_i >= 2
  have hbig2 : LIMIT ≤ M5 * P5_MIN * 83 * 83 := by
    have h0 : LIMIT ≤ M5_0 * P5_MIN * 83 * 83 := by norm_num [LIMIT, M5_0, P5_MIN]
    exact le_trans h0 (Nat.mul_le_mul_right 83 (Nat.mul_le_mul_right 83 (Nat.mul_le_mul_right P5_MIN hM5_ge)))
  have hpow_ge_mul : ∀ {p a k : ℕ}, 83 ≤ p → k ≤ p → 1 ≤ a → k * 83 ^ (a - 1) ≤ p ^ a := by
    intro p a k hp hk ha
    have heq : p ^ a = p * p ^ (a - 1) := by
      calc p ^ a = p ^ 1 * p ^ (a - 1) := by rw [← pow_add, Nat.add_sub_of_le ha]
        _ = p * p ^ (a - 1) := by ring
    rw [heq]
    exact Nat.mul_le_mul hk (Nat.pow_le_pow_left hp (a - 1))
  have hpow_le_n : M5 * P5_MIN * 83 ^ ((a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) + (a5 - 1)) ≤ n := by
    rw [hn_eq]
    have h1 := hpow_ge_mul hp1_83 hp1_83 ha1
    have h2 := hpow_ge_mul hp2_83 hp2_89 ha2
    have h3 := hpow_ge_mul hp3_83 hp3_97 ha3
    have h4 := hpow_ge_mul hp4_83 hp4_101 ha4
    have h5 := hpow_ge_mul hp5_83 hp5_103 ha5
    calc M5 * P5_MIN * 83 ^ ((a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) + (a5 - 1))
        = M5 * (83 * 83 ^ (a1 - 1)) * (89 * 83 ^ (a2 - 1)) * (97 * 83 ^ (a3 - 1)) *
          (101 * 83 ^ (a4 - 1)) * (103 * 83 ^ (a5 - 1)) := by
            dsimp only [P5_MIN]; simp only [pow_add]; ring
      _ ≤ M5 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left M5 h1) h2) h3) h4) h5
  have hsum_exps_lt2 : (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) + (a5 - 1) < 2 := by
    by_contra hge2; push Not at hge2
    have h83 : 83 * 83 ≤ 83 ^ ((a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) + (a5 - 1)) := by
      calc 83 * 83 = 83 ^ 2 := by ring
        _ ≤ 83 ^ ((a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) + (a5 - 1)) :=
            Nat.pow_le_pow_right (by decide) hge2
    have hle : M5 * P5_MIN * 83 * 83 ≤ n := by
      calc M5 * P5_MIN * 83 * 83 = M5 * P5_MIN * (83 * 83) := by ring
        _ ≤ M5 * P5_MIN * 83 ^ ((a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) + (a5 - 1)) :=
            Nat.mul_le_mul_left _ h83
        _ ≤ n := hpow_le_n
    linarith only [hn_lt, hle, hbig2]
  have hcases := exp_cases_5 ha1 ha2 ha3 ha4 ha5 hsum_exps_lt2
  have h1sq_active : (a1 - 1) + (a2 - 1) + (a3 - 1) + (a4 - 1) + (a5 - 1) = 1 →
      checkOneSqLoop M5 S5 D (if v3Cap0 then 6 else 2) v3Cap0 no7 160 83 = true := by
    intro hsum1
    have hlt83 : M5 * P5_MIN * 83 < LIMIT := by
      have hle : M5 * P5_MIN * 83 ≤ n := by
        simpa [hsum1, pow_one] using hpow_le_n
      exact lt_of_le_of_lt hle hn_lt
    unfold checkPrefix1Sq at hok1Sq_in
    dsimp only at hok1Sq_in
    rw [if_neg (Nat.not_le.mpr hlt83), if_neg (by rw [hskip1]; decide),
      if_neg (by rw [hskip2]; decide)] at hok1Sq_in
    exact hok1Sq_in
  have h83_mod : 83 % (if v3Cap0 then 6 else 2) = (if (if v3Cap0 then 6 else 2) = 2 then 1 else 5) := by
    cases v3Cap0 <;> decide
  rcases hcases with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · -- Case (1, 1, 1, 1, 1)
    simp only [sigmaPE, pow_one, one_mul] at hn_eq hsig_eq hdef_no5 hm17 hm19 hm43
    have h3_1 : v3Cap0 = true → ¬ 3 ∣ p1 + 1 := hv3Cap0_nd ⟨(p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩
    have h3_2 : v3Cap0 = true → ¬ 3 ∣ p2 + 1 := hv3Cap0_nd ⟨(p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩
    have h3_3 : v3Cap0 = true → ¬ 3 ∣ p3 + 1 := hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩
    have h3_4 : v3Cap0 = true → ¬ 3 ∣ p4 + 1 := hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩
    have h3_5 : v3Cap0 = true → ¬ 3 ∣ p5 + 1 := hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩
    have h7_1 : no7 = true → ¬ 7 ∣ p1 + 1 := hno7_nd ⟨S5 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩
    have h7_2 : no7 = true → ¬ 7 ∣ p2 + 1 := hno7_nd ⟨S5 * (p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩
    have h7_3 : no7 = true → ¬ 7 ∣ p3 + 1 := hno7_nd ⟨S5 * (p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩
    have h7_4 : no7 = true → ¬ 7 ∣ p4 + 1 := hno7_nd ⟨S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩
    have h7_5 : no7 = true → ¬ 7 ∣ p5 + 1 := hno7_nd ⟨S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩
    have hp1_mem : p1 ∈ getPList v3Cap0 no7 :=
      mem_getPList hvalid0 hp1 hp1_83 hp1_lt_3250 h3_1 h7_1 hm17.1 hm19.1 hm43.1
    exact checkP1List_sound hvalid0 (getPList v3Cap0 no7) (getPList_pairwise v3Cap0 no7) (getPList_pos v3Cap0 no7)
      hokA1_in hp1_mem hp2 hp3 hp4 hp5 hp2_83 hp2_lt_3250 hp3_83 hp3_lt_3250 hp4_83 hp4_lt_3250 hp5_83
      hp12 hp23 hp34 hp45
      (by rw [← hn_eq]; exact hn_lt) (by rw [← hsig_eq, hS_eq, hn_eq])
      (by rw [← hsig_eq, ← hn_eq]; exact hAb) hdef_no5 (by rw [← hsig_eq])
      h9_ndS_6 h3_ndS_no6 h3_2 h3_3 h3_4 h3_5 h7_2 h7_3 h7_4 h7_5
      hm17.2.1 hm19.2.1 hm43.2.1 hm17.2.2.1 hm19.2.2.1 hm43.2.2.1
      hm17.2.2.2.1 hm19.2.2.2.1 hm43.2.2.2.1 hm17.2.2.2.2 hm19.2.2.2.2 hm43.2.2.2.2
  · -- Case (2, 1, 1, 1, 1): q = p1
    have hokSq := h1sq_active (by decide)
    simp only [sigmaPE, pow_one, pow_two, one_mul] at hn_eq hsig_eq hdef_no5 hm17 hm19 hm43
    have hqeq : (p1 + 1) * p1 + 1 = p1 * p1 + p1 + 1 := by ring
    rw [hqeq] at hsig_eq hdef_no5 hm17 hm19 hm43
    exact checkOneSqLoop_sound rfl hvalid0 160 83 hokSq h83_mod hp1 hp2 hp3 hp4 hp5
      hp1_83 hp2_83 hp2_lt_3250 hp3_83 hp3_lt_3250 hp4_83 hp4_lt_3250 hp5_83 hp1_83 hp23 hp34 hp45
      (by rw [show M5 * p1 * p1 * p2 * p3 * p4 * p5 = n by rw [hn_eq]; ring]; exact hn_lt)
      (by rw [← hsig_eq, hS_eq, hn_eq]; ring)
      (by rw [← hsig_eq, show M5 * p1 * p1 * p2 * p3 * p4 * p5 = n by rw [hn_eq]; ring]; exact hAb)
      (by rw [show M5 * p1 * p1 * p2 * p3 * p4 = M5 * (p1 * p1) * p2 * p3 * p4 by ring]; exact hdef_no5)
      (by rw [← hsig_eq]) h9_ndS_6 h3_ndS_no6
      (hv3Cap0_nd ⟨(p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      hm17.1 hm19.1 hm43.1
      (hv3Cap0_nd ⟨(p1 * p1 + p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hv3Cap0_nd ⟨(p1 * p1 + p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hv3Cap0_nd ⟨(p1 * p1 + p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hv3Cap0_nd ⟨(p1 * p1 + p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 * p1 + p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 * p1 + p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 * p1 + p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 * p1 + p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩)
      hm17.2.1 hm19.2.1 hm43.2.1 hm17.2.2.1 hm19.2.2.1 hm43.2.2.1
      hm17.2.2.2.1 hm19.2.2.2.1 hm43.2.2.2.1 hm17.2.2.2.2 hm19.2.2.2.2 hm43.2.2.2.2
  · -- Case (1, 2, 1, 1, 1): q = p2
    have hokSq := h1sq_active (by decide)
    simp only [sigmaPE, pow_one, pow_two, one_mul] at hn_eq hsig_eq hdef_no5 hm17 hm19 hm43
    have hqeq : (p2 + 1) * p2 + 1 = p2 * p2 + p2 + 1 := by ring
    rw [hqeq] at hsig_eq hdef_no5 hm17 hm19 hm43
    exact checkOneSqLoop_sound rfl hvalid0 160 83 hokSq h83_mod hp2 hp1 hp3 hp4 hp5
      hp2_83 hp1_83 hp1_lt_3250 hp3_83 hp3_lt_3250 hp4_83 hp4_lt_3250 hp5_83 hp2_83 hp13 hp34 hp45
      (by rw [show M5 * p2 * p2 * p1 * p3 * p4 * p5 = n by rw [hn_eq]; ring]; exact hn_lt)
      (by calc S5 * (p2 * p2 + p2 + 1) * (p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) = S := by rw [hsig_eq]; ring
            _ = 2 * n + D := hS_eq
            _ = 2 * (M5 * p2 * p2 * p1 * p3 * p4 * p5) + D := by rw [hn_eq]; ring)
      (by rw [show S5 * (p2 * p2 + p2 + 1) * (p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) = S by rw [hsig_eq]; ring,
            show M5 * p2 * p2 * p1 * p3 * p4 * p5 = n by rw [hn_eq]; ring]; exact hAb)
      (by rw [show S5 * (p2 * p2 + p2 + 1) * (p1 + 1) * (p3 + 1) * (p4 + 1) =
              S5 * (p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1) * (p4 + 1) by ring,
            show M5 * p2 * p2 * p1 * p3 * p4 = M5 * p1 * (p2 * p2) * p3 * p4 by ring]; exact hdef_no5)
      (by rw [show S5 * (p2 * p2 + p2 + 1) * (p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) = S by rw [hsig_eq]; ring])
      h9_ndS_6 h3_ndS_no6
      (hv3Cap0_nd ⟨(p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      hm17.2.1 hm19.2.1 hm43.2.1
      (hv3Cap0_nd ⟨(p2 * p2 + p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 * p2 + p2 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p2 * p2 + p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 + 1) * (p2 * p2 + p2 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩)
      hm17.1 hm19.1 hm43.1 hm17.2.2.1 hm19.2.2.1 hm43.2.2.1
      hm17.2.2.2.1 hm19.2.2.2.1 hm43.2.2.2.1 hm17.2.2.2.2 hm19.2.2.2.2 hm43.2.2.2.2
  · -- Case (1, 1, 2, 1, 1): q = p3
    have hokSq := h1sq_active (by decide)
    simp only [sigmaPE, pow_one, pow_two, one_mul] at hn_eq hsig_eq hdef_no5 hm17 hm19 hm43
    have hqeq : (p3 + 1) * p3 + 1 = p3 * p3 + p3 + 1 := by ring
    rw [hqeq] at hsig_eq hdef_no5 hm17 hm19 hm43
    exact checkOneSqLoop_sound rfl hvalid0 160 83 hokSq h83_mod hp3 hp1 hp2 hp4 hp5
      hp3_83 hp1_83 hp1_lt_3250 hp2_83 hp2_lt_3250 hp4_83 hp4_lt_3250 hp5_83 hp3_83 hp12 hp24 hp45
      (by rw [show M5 * p3 * p3 * p1 * p2 * p4 * p5 = n by rw [hn_eq]; ring]; exact hn_lt)
      (by calc S5 * (p3 * p3 + p3 + 1) * (p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1) = S := by rw [hsig_eq]; ring
            _ = 2 * n + D := hS_eq
            _ = 2 * (M5 * p3 * p3 * p1 * p2 * p4 * p5) + D := by rw [hn_eq]; ring)
      (by rw [show S5 * (p3 * p3 + p3 + 1) * (p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1) = S by rw [hsig_eq]; ring,
            show M5 * p3 * p3 * p1 * p2 * p4 * p5 = n by rw [hn_eq]; ring]; exact hAb)
      (by rw [show S5 * (p3 * p3 + p3 + 1) * (p1 + 1) * (p2 + 1) * (p4 + 1) =
              S5 * (p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) * (p4 + 1) by ring,
            show M5 * p3 * p3 * p1 * p2 * p4 = M5 * p1 * p2 * (p3 * p3) * p4 by ring]; exact hdef_no5)
      (by rw [show S5 * (p3 * p3 + p3 + 1) * (p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1) = S by rw [hsig_eq]; ring])
      h9_ndS_6 h3_ndS_no6
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      hm17.2.2.1 hm19.2.2.1 hm43.2.2.1
      (hv3Cap0_nd ⟨(p2 + 1) * (p3 * p3 + p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hv3Cap0_nd ⟨(p1 + 1) * (p3 * p3 + p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p2 + 1) * (p3 * p3 + p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 + 1) * (p3 * p3 + p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩)
      hm17.1 hm19.1 hm43.1 hm17.2.1 hm19.2.1 hm43.2.1
      hm17.2.2.2.1 hm19.2.2.2.1 hm43.2.2.2.1 hm17.2.2.2.2 hm19.2.2.2.2 hm43.2.2.2.2
  · -- Case (1, 1, 1, 2, 1): q = p4
    have hokSq := h1sq_active (by decide)
    simp only [sigmaPE, pow_one, pow_two, one_mul] at hn_eq hsig_eq hdef_no5 hm17 hm19 hm43
    have hqeq : (p4 + 1) * p4 + 1 = p4 * p4 + p4 + 1 := by ring
    rw [hqeq] at hsig_eq hdef_no5 hm17 hm19 hm43
    exact checkOneSqLoop_sound rfl hvalid0 160 83 hokSq h83_mod hp4 hp1 hp2 hp3 hp5
      hp4_83 hp1_83 hp1_lt_3250 hp2_83 hp2_lt_3250 hp3_83 hp3_lt_3250 hp5_83 hp4_83 hp12 hp23 hp35
      (by rw [show M5 * p4 * p4 * p1 * p2 * p3 * p5 = n by rw [hn_eq]; ring]; exact hn_lt)
      (by calc S5 * (p4 * p4 + p4 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1) = S := by rw [hsig_eq]; ring
            _ = 2 * n + D := hS_eq
            _ = 2 * (M5 * p4 * p4 * p1 * p2 * p3 * p5) + D := by rw [hn_eq]; ring)
      (by rw [show S5 * (p4 * p4 + p4 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1) = S by rw [hsig_eq]; ring,
            show M5 * p4 * p4 * p1 * p2 * p3 * p5 = n by rw [hn_eq]; ring]; exact hAb)
      (by rw [show S5 * (p4 * p4 + p4 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) =
              S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 * p4 + p4 + 1) by ring,
            show M5 * p4 * p4 * p1 * p2 * p3 = M5 * p1 * p2 * p3 * (p4 * p4) by ring]; exact hdef_no5)
      (by rw [show S5 * (p4 * p4 + p4 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1) = S by rw [hsig_eq]; ring])
      h9_ndS_6 h3_ndS_no6
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      hm17.2.2.2.1 hm19.2.2.2.1 hm43.2.2.2.1
      (hv3Cap0_nd ⟨(p2 + 1) * (p3 + 1) * (p4 * p4 + p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hv3Cap0_nd ⟨(p1 + 1) * (p3 + 1) * (p4 * p4 + p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p4 * p4 + p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 * p4 + p4 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p2 + 1) * (p3 + 1) * (p4 * p4 + p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 + 1) * (p3 + 1) * (p4 * p4 + p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 + 1) * (p2 + 1) * (p4 * p4 + p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 * p4 + p4 + 1), by rw [hsig_eq]; ring⟩)
      hm17.1 hm19.1 hm43.1 hm17.2.1 hm19.2.1 hm43.2.1
      hm17.2.2.1 hm19.2.2.1 hm43.2.2.1 hm17.2.2.2.2 hm19.2.2.2.2 hm43.2.2.2.2
  · -- Case (1, 1, 1, 1, 2): q = p5 (uses hdef_no4!)
    have hokSq := h1sq_active (by decide)
    simp only [sigmaPE, pow_one, pow_two, one_mul] at hn_eq hsig_eq hdef_no4 hm17 hm19 hm43
    have hqeq : (p5 + 1) * p5 + 1 = p5 * p5 + p5 + 1 := by ring
    rw [hqeq] at hsig_eq hdef_no4 hm17 hm19 hm43
    exact checkOneSqLoop_sound rfl hvalid0 160 83 hokSq h83_mod hp5 hp1 hp2 hp3 hp4
      hp5_83 hp1_83 hp1_lt_3250 hp2_83 hp2_lt_3250 hp3_83 hp3_lt_3250 hp4_83 hp5_83 hp12 hp23 hp34
      (by rw [show M5 * p5 * p5 * p1 * p2 * p3 * p4 = n by rw [hn_eq]; ring]; exact hn_lt)
      (by calc S5 * (p5 * p5 + p5 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = S := by rw [hsig_eq]; ring
            _ = 2 * n + D := hS_eq
            _ = 2 * (M5 * p5 * p5 * p1 * p2 * p3 * p4) + D := by rw [hn_eq]; ring)
      (by rw [show S5 * (p5 * p5 + p5 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = S by rw [hsig_eq]; ring,
            show M5 * p5 * p5 * p1 * p2 * p3 * p4 = n by rw [hn_eq]; ring]; exact hAb)
      (by rw [show S5 * (p5 * p5 + p5 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) =
              S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 * p5 + p5 + 1) by ring,
            show M5 * p5 * p5 * p1 * p2 * p3 = M5 * p1 * p2 * p3 * (p5 * p5) by ring]; exact hdef_no4)
      (by rw [show S5 * (p5 * p5 + p5 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = S by rw [hsig_eq]; ring])
      h9_ndS_6 h3_ndS_no6
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩)
      hm17.2.2.2.2 hm19.2.2.2.2 hm43.2.2.2.2
      (hv3Cap0_nd ⟨(p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 * p5 + p5 + 1), by rw [hsig_eq]; ring⟩)
      (hv3Cap0_nd ⟨(p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 * p5 + p5 + 1), by rw [hsig_eq]; ring⟩)
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 * p5 + p5 + 1), by rw [hsig_eq]; ring⟩)
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 * p5 + p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 * p5 + p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 * p5 + p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 * p5 + p5 + 1), by rw [hsig_eq]; ring⟩)
      (hno7_nd ⟨S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 * p5 + p5 + 1), by rw [hsig_eq]; ring⟩)
      hm17.1 hm19.1 hm43.1 hm17.2.1 hm19.2.1 hm43.2.1
      hm17.2.2.1 hm19.2.2.1 hm43.2.2.1 hm17.2.2.2.1 hm19.2.2.2.1 hm43.2.2.2.1

private lemma core_contradiction
    {e3 e19 e43 p1 p2 p3 p4 p5 a1 a2 a3 a4 a5 n S : ℕ}
    (he3 : 4 ≤ e3) (he19 : 1 ≤ e19) (he43 : 1 ≤ e43)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3) (ho4 : Odd p4) (ho5 : Odd p5)
    (hp1_83 : 83 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hsig_eq : S = sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hS_eq : ∑ d ∈ n.divisors, d = S)
    (hweird : n.Weird)
    (hdef_no5 : sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
    (hdef_no4 : sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 43 e43 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5 <
      2 * (3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p5 ^ a5)) : False := by
  have hp2_89 : 89 ≤ p2 := p2_ge_89 hp2 ho2 (by omega)
  have hp3_97 : 97 ≤ p3 := p3_ge_97 hp3 ho3 (by omega)
  have hp4_101 : 101 ≤ p4 := p4_ge_101 hp4 ho4 (by omega)
  have hp5_103 : 103 ≤ p5 := by omega
  have hΔ := delta_eq_2_6_14 he3 he19 he43 hp1 hp2 hp3 hp4 hp5 ho1 ho2 ho3 ho4 ho5
    hp1_83 hp2_89 hp3_97 hp4_101 hp5_103 hp12 hp23 hp34 hp45 ha1 ha2 ha3 ha4 ha5
    hn_lt hn_eq hsig_eq hS_eq hweird hdef_no5
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
      (pow_pos (by decide) _) (by decide)) (by decide)) (pow_pos (by decide) _))
      (pow_pos (by decide) _)) (pow_pos hp1.pos _)) (pow_pos hp2.pos _))
      (pow_pos hp3.pos _)) (pow_pos hp4.pos _)) (pow_pos hp5.pos _)
  have hAb : 2 * n < S := by
    have h1 := hweird.1; unfold Nat.Abundant at h1
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      have hh : ∑ d ∈ n.divisors, d = ∑ d ∈ insert n n.properDivisors, d := by
        rw [Nat.insert_self_properDivisors hn_pos.ne']
      rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  -- Outer exponent upper bounds from n < 10^21
  have htail_ge : P5_MIN ≤ p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
    dsimp only [P5_MIN]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (le_trans hp1_83 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha1) p1))
      (le_trans hp2_89 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha2) p2)))
      (le_trans hp3_97 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha3) p3)))
      (le_trans hp4_101 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha4) p4)))
      (le_trans hp5_103 (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha5) p5))
  have hM5_P5_le : 3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43 * P5_MIN ≤ n := by
    rw [hn_eq]
    calc 3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43 * P5_MIN
        ≤ 3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) :=
          Nat.mul_le_mul_left _ htail_ge
      _ = 3 ^ e3 * 7 * 289 * 19 ^ e19 * 43 ^ e43 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by ring
  have he3_le : e3 ≤ 10 := by
    by_contra h; push Not at h
    have hle : 3 ^ 11 * 7 * 289 * 19 * 43 * P5_MIN ≤ n := by
      have h3 := Nat.pow_le_pow_right (by decide : 1 ≤ 3) h
      have h19 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he19) 19
      have h43 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he43) 43
      exact le_trans (Nat.mul_le_mul_right P5_MIN (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right 289 (Nat.mul_le_mul_right 7 h3)) h19) h43)) hM5_P5_le
    have hbig : LIMIT ≤ 3 ^ 11 * 7 * 289 * 19 * 43 * P5_MIN := by norm_num [LIMIT, P5_MIN]
    linarith only [hn_lt, hle, hbig]
  have he19_le : e19 ≤ 3 := by
    by_contra h; push Not at h
    have hle : 3 ^ 4 * 7 * 289 * 19 ^ 4 * 43 * P5_MIN ≤ n := by
      have h3 := Nat.pow_le_pow_right (by decide : 1 ≤ 3) he3
      have h19 := Nat.pow_le_pow_right (by decide : 1 ≤ 19) h
      have h43 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he43) 43
      exact le_trans (Nat.mul_le_mul_right P5_MIN (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right 289 (Nat.mul_le_mul_right 7 h3)) h19) h43)) hM5_P5_le
    have hbig : LIMIT ≤ 3 ^ 4 * 7 * 289 * 19 ^ 4 * 43 * P5_MIN := by norm_num [LIMIT, P5_MIN]
    linarith only [hn_lt, hle, hbig]
  have he43_le : e43 ≤ 2 := by
    by_contra h; push Not at h
    have hle : 3 ^ 4 * 7 * 289 * 19 * 43 ^ 3 * P5_MIN ≤ n := by
      have h3 := Nat.pow_le_pow_right (by decide : 1 ≤ 3) he3
      have h19 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he19) 19
      have h43 := Nat.pow_le_pow_right (by decide : 1 ≤ 43) h
      exact le_trans (Nat.mul_le_mul_right P5_MIN (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right 289 (Nat.mul_le_mul_right 7 h3)) h19) h43)) hM5_P5_le
    have hbig : LIMIT ≤ 3 ^ 4 * 7 * 289 * 19 * 43 ^ 3 * P5_MIN := by norm_num [LIMIT, P5_MIN]
    linarith only [hn_lt, hle, hbig]
  have hcheck_a1 : ∀ {D : ℕ}, checkAllA1 D = true → checkPrefixA1 e3 e19 e43 D = true := by
    intro D hDall
    unfold checkAllA1 at hDall
    rw [List.all_eq_true] at hDall
    have h1 := hDall e3 (mem_4_10 he3 he3_le)
    rw [List.all_eq_true] at h1
    have h2 := h1 e19 (mem_1_3 he19 he19_le)
    rw [List.all_eq_true] at h2
    exact h2 e43 (mem_1_2 he43 he43_le)
  have hcheck_1sq : ∀ {D : ℕ}, checkAll1Sq D = true → checkPrefix1Sq e3 e19 e43 D = true := by
    intro D hDall
    unfold checkAll1Sq at hDall
    rw [List.all_eq_true] at hDall
    have h1 := hDall e3 (mem_4_10 he3 he3_le)
    rw [List.all_eq_true] at h1
    have h2 := h1 e19 (mem_1_3 he19 he19_le)
    rw [List.all_eq_true] at h2
    exact h2 e43 (mem_1_2 he43 he43_le)
  rcases hΔ with h2 | h6 | h14
  · exact checkPrefix_sound (hcheck_a1 ok_d2_a1) (hcheck_1sq ok_d2_1sq) (Or.inl rfl)
      he3 he19 he43 hp1 hp2 hp3 hp4 hp5 hp1_83 hp2_89 hp3_97 hp4_101 hp5_103
      hp12 hp23 hp34 hp45 ha1 ha2 ha3 ha4 ha5 hn_lt hn_eq hsig_eq
      (eq_add_of_sub_eq_of_lt hAb h2) hAb hdef_no5 hdef_no4
  · exact checkPrefix_sound (hcheck_a1 ok_d6_a1) (hcheck_1sq ok_d6_1sq) (Or.inr (Or.inl rfl))
      he3 he19 he43 hp1 hp2 hp3 hp4 hp5 hp1_83 hp2_89 hp3_97 hp4_101 hp5_103
      hp12 hp23 hp34 hp45 ha1 ha2 ha3 ha4 ha5 hn_lt hn_eq hsig_eq
      (eq_add_of_sub_eq_of_lt hAb h6) hAb hdef_no5 hdef_no4
  · exact checkPrefix_sound (hcheck_a1 ok_d14_a1) (hcheck_1sq ok_d14_1sq) (Or.inr (Or.inr rfl))
      he3 he19 he43 hp1 hp2 hp3 hp4 hp5 hp1_83 hp2_89 hp3_97 hp4_101 hp5_103
      hp12 hp23 hp34 hp45 ha1 ha2 ha3 ha4 ha5 hn_lt hn_eq hsig_eq
      (eq_add_of_sub_eq_of_lt hAb h14) hAb hdef_no5 hdef_no4

/- ### Part 6: Top-level bridge to the exact registered H4 declaration -/

private lemma h4_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨hallp, hpw⟩
  dsimp only
  intro hn_lt hweird hdef
  rcases hxs with _ | ⟨hs0, hxs⟩
  rcases hxs with _ | ⟨hs1, hxs⟩
  rcases hxs with _ | ⟨hs2, hxs⟩
  rcases hxs with _ | ⟨hs3, hxs⟩
  rcases hxs with _ | ⟨hs4, hxs⟩
  cases hxs
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y3, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y4, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y5, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y6, ys⟩
  · rename_i x0 x1 x2 x3 x4
    rcases x0 with ⟨q0, e0⟩; rcases x1 with ⟨q1, e1⟩; rcases x2 with ⟨q2, e2⟩
    rcases x3 with ⟨q3, e3⟩; rcases x4 with ⟨q4, e4⟩
    rcases y1 with ⟨p1, a1⟩; rcases y2 with ⟨p2, a2⟩; rcases y3 with ⟨p3, a3⟩
    rcases y4 with ⟨p4, a4⟩; rcases y5 with ⟨p5, a5⟩
    dsimp only at hs0 hs1 hs2 hs3 hs4 hys
    rcases hs0 with ⟨_, rfl, he0, _⟩
    rcases hs1 with ⟨_, rfl, _, he1eq⟩
    rcases hs2 with ⟨_, rfl, _, he2eq⟩
    rcases hs3 with ⟨_, rfl, he3, _⟩
    rcases hs4 with ⟨_, rfl, he4, _⟩
    have he1 : e1 = 1 := (he1eq rfl).symm
    have he2 : e2 = 2 := (he2eq rfl).symm
    subst he1; subst he2
    rcases hys with ⟨hp1_83, _, hp1_p, ho1, ha1, hp12, _, hp2_p, ho2, ha2,
      hp23, _, hp3_p, ho3, ha3, hp34, _, hp4_p, ho4, ha4, hp45, _, hp5_p, ho5, ha5, _⟩
    set n := (([(3, e0), (7, 1), (17, 2), (19, e3), (43, e4)] ++
      [(p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5)]).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
    have hn_eq : n = 3 ^ e0 * 7 * 289 * 19 ^ e3 * 43 ^ e4 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring
    have hS_eq : ∑ d ∈ n.divisors, d =
        sigmaPE 3 e0 * 8 * 307 * sigmaPE 19 e3 * sigmaPE 43 e4 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
      dsimp only [n]
      rw [sum_divisors_pair_list _ hpw hallp]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, sigmaPE]; ring
    -- Deficiency of M_no5 = n / p5^a5
    have hdef_no5 : sigmaPE 3 e0 * 8 * 307 * sigmaPE 19 e3 * sigmaPE 43 e4 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
        2 * (3 ^ e0 * 7 * 289 * 19 ^ e3 * 43 ^ e4 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
      let L9 : List (ℕ × ℕ) := [(3, e0), (7, 1), (17, 2), (19, e3), (43, e4),
        (p1, a1), (p2, a2), (p3, a3), (p4, a4)]
      have hL9_pw : L9.Pairwise (fun a b => a.1 < b.1) := by
        simp only [L9, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
        repeat' constructor <;> omega
      have hL9_p : ∀ x ∈ L9, x.1.Prime := by
        intro x hx
        simp only [L9, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only; decide
        · dsimp only; decide
        · dsimp only; decide
        · dsimp only; decide
        · dsimp only; decide
        · exact hp1_p
        · exact hp2_p
        · exact hp3_p
        · exact hp4_p
      let m9 := (L9.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
      have hm9_eq : m9 = 3 ^ e0 * 7 * 289 * 19 ^ e3 * 43 ^ e4 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        dsimp only [m9, L9]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
      have hm9_pos : 0 < m9 := by
        rw [hm9_eq]
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
          (pow_pos (by decide) _) (by decide)) (by decide)) (pow_pos (by decide) _))
          (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _))
          (pow_pos hp3_p.pos _)) (pow_pos hp4_p.pos _)
      have hm9_lt : m9 < n := by
        have hp5_gt1 : 1 < p5 ^ a5 := lt_of_lt_of_le (by omega : 1 < p5) (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha5) p5)
        have hn_mul : n = m9 * p5 ^ a5 := by rw [hn_eq, hm9_eq]
        rw [hn_mul]; exact lt_mul_of_one_lt_right hm9_pos hp5_gt1
      have hm9_dvd : m9 ∣ n := ⟨p5 ^ a5, by rw [hn_eq, hm9_eq]⟩
      have hm9_def := hdef m9 (Nat.mem_properDivisors.mpr ⟨hm9_dvd, hm9_lt⟩)
      unfold Nat.Deficient at hm9_def
      have hsplit : ∑ d ∈ m9.divisors, d = (∑ d ∈ m9.properDivisors, d) + m9 := by
        have hh : ∑ d ∈ m9.divisors, d = ∑ d ∈ insert m9 m9.properDivisors, d := by
          rw [Nat.insert_self_properDivisors hm9_pos.ne']
        rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
      have hsig9 : ∑ d ∈ m9.divisors, d =
          sigmaPE 3 e0 * 8 * 307 * sigmaPE 19 e3 * sigmaPE 43 e4 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
        rw [sum_divisors_pair_list L9 hL9_pw hL9_p]
        dsimp only [L9]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]; ring
      rw [← hm9_eq, ← hsig9]; omega
    -- Deficiency of M_no4 = n / p4^a4
    have hdef_no4 : sigmaPE 3 e0 * 8 * 307 * sigmaPE 19 e3 * sigmaPE 43 e4 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5 <
        2 * (3 ^ e0 * 7 * 289 * 19 ^ e3 * 43 ^ e4 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p5 ^ a5) := by
      let L9b : List (ℕ × ℕ) := [(3, e0), (7, 1), (17, 2), (19, e3), (43, e4),
        (p1, a1), (p2, a2), (p3, a3), (p5, a5)]
      have hL9b_pw : L9b.Pairwise (fun a b => a.1 < b.1) := by
        simp only [L9b, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
        repeat' constructor <;> omega
      have hL9b_p : ∀ x ∈ L9b, x.1.Prime := by
        intro x hx
        simp only [L9b, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · dsimp only; decide
        · dsimp only; decide
        · dsimp only; decide
        · dsimp only; decide
        · dsimp only; decide
        · exact hp1_p
        · exact hp2_p
        · exact hp3_p
        · exact hp5_p
      let m9b := (L9b.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
      have hm9b_eq : m9b = 3 ^ e0 * 7 * 289 * 19 ^ e3 * 43 ^ e4 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p5 ^ a5 := by
        dsimp only [m9b, L9b]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
      have hm9b_pos : 0 < m9b := by
        rw [hm9b_eq]
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
          (pow_pos (by decide) _) (by decide)) (by decide)) (pow_pos (by decide) _))
          (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _))
          (pow_pos hp3_p.pos _)) (pow_pos hp5_p.pos _)
      have hm9b_lt : m9b < n := by
        have hp4_gt1 : 1 < p4 ^ a4 := lt_of_lt_of_le (by omega : 1 < p4) (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha4) p4)
        have hn_mul : n = m9b * p4 ^ a4 := by rw [hn_eq, hm9b_eq]; ring
        rw [hn_mul]; exact lt_mul_of_one_lt_right hm9b_pos hp4_gt1
      have hm9b_dvd : m9b ∣ n := ⟨p4 ^ a4, by rw [hn_eq, hm9b_eq]; ring⟩
      have hm9b_def := hdef m9b (Nat.mem_properDivisors.mpr ⟨hm9b_dvd, hm9b_lt⟩)
      unfold Nat.Deficient at hm9b_def
      have hsplit : ∑ d ∈ m9b.divisors, d = (∑ d ∈ m9b.properDivisors, d) + m9b := by
        have hh : ∑ d ∈ m9b.divisors, d = ∑ d ∈ insert m9b m9b.properDivisors, d := by
          rw [Nat.insert_self_properDivisors hm9b_pos.ne']
        rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
      have hsig9b : ∑ d ∈ m9b.divisors, d =
          sigmaPE 3 e0 * 8 * 307 * sigmaPE 19 e3 * sigmaPE 43 e4 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5 := by
        rw [sum_divisors_pair_list L9b hL9b_pw hL9b_p]
        dsimp only [L9b]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]; ring
      rw [← hm9b_eq, ← hsig9b]; omega
    exact core_contradiction he0 he3 he4 hp1_p hp2_p hp3_p hp4_p hp5_p ho1 ho2 ho3 ho4 ho5
      hp1_83 hp12 hp23 hp34 hp45 ha1 ha2 ha3 ha4 ha5 hn_lt hn_eq rfl hS_eq hweird hdef_no5 hdef_no4
  · simp at hlen

end Erdos470TenPrimeCut83_17SqH4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 :=
  Erdos470TenPrimeCut83_17SqH4.h4_proof
