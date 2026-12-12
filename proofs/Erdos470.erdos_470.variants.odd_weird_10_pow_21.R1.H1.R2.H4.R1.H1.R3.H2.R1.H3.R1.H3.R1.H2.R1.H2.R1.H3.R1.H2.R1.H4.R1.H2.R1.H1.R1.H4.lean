import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-!
Proof of H4 for Erdos problem 470 (odd weird numbers below 10^21):
  closes [(3, 2, true), (7, 1, true), (11, 1, false), (23, 1, false), (37, 1, false)] 81 5 (10 ^ 21)

Attribution:
- Mathematical background: Erdos problem 470 on odd weird numbers; computational search strategy
  of Wenjie Fang (There is no odd weird number below 10^21, arXiv:2207.12906).
- Defining reduction: R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.
- Formalization: self-contained Lean 4 proof adapting the proper-divisor interval-lifting,
  residue-lifting, and precomputed prime-list kernel-certified small-excess search framework
  from earlier checked Erdos 470 proofs.

Proof outline:
1. Composite exclusions yield 83 <= p1, 89 <= p2, 97 <= p3, 101 <= p4, 103 <= p5.
   Proper-divisor deficiency of M9 = n / p5^a5 gives 51 * Delta < n where Delta = sigma(n) - 2 * n.
2. Proper divisors of 15939 = 9 * 7 * 11 * 23 cover [7, 14006] (8-divisor seed covering [7, 101]
   extended greedily across the remaining 15 proper divisors). Residue lifts across 11^(e11 - 1)
   (using divisors of 63 = 9 * 7) and 23^(e23 - 1) (using divisors of 693 = 9 * 7 * 11), followed
   by prime-power lifts across 37^e37 and p1^a1, ..., p5^a5 unconditionally cover [7, U] with
   15939 * U = 14006 * n > 15939 * Delta, eliminating every Delta >= 7.
3. Since 4 | 8 = sigma(7) divides sigma(n) and n is odd, Delta = 2 (mod 4), leaving Delta in {2, 6}.
4. Size bounds below 10^21 enforce e11 <= 6, e23 <= 4, e37 <= 4. Excluding S5 divisible by
   7, 9, 11, 23, or 37 leaves only three exponent triples (e11, e23, e37) in
   {(4, 1, 1), (1, 4, 1), (6, 1, 1)}. In all three, 3 | S5, eliminating Delta = 2 immediately
   and leaving only Delta = 6 with M5 >= 784947933, p4 < 1334, at most one squared tail prime,
   and 3, 7, 11, 23, 37 not dividing any tail sigma factor.
5. A single precomputed 66-element sorted admissible prime list up to 1334 (certified complete via
   trial division up to 37 since 41^2 = 1681 > 1334) and two kernel-verified shards exhaustively
   eliminate all remaining tuples.
-/

namespace Erdos470TenPrimeCut81_9_7H4

private def LIMIT : ℕ := 10 ^ 21
private def P5_MIN : ℕ := 83 * 89 * 97 * 101 * 103
private def M5_0 : ℕ := 9 * 7 * 11 * 23 * 37
private def M5_3 : ℕ := 9 * 7 * 11 ^ 4 * 23 * 37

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

private lemma p1_ge_83 {p : ℕ} (hp : p.Prime) (ho : Odd p) (h81 : 81 ≤ p) : 83 ≤ p := by
  by_contra hlt; push Not at hlt
  rcases ho with ⟨k, rfl⟩
  have hk : k = 40 := by omega
  subst hk; exact (by norm_num : ¬ Nat.Prime (2 * 40 + 1)) hp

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

private lemma mem_1_6 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 6) :
    e ∈ ([1, 2, 3, 4, 5, 6] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_1_4 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 4) :
    e ∈ ([1, 2, 3, 4] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_1_3 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 3) :
    e ∈ ([1, 2, 3] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma cases_1_3 {e : ℕ} (h1 : 1 ≤ e) (h3 : e ≤ 3) :
    e = 1 ∨ e = 2 ∨ e = 3 := by omega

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

private lemma delta_of_mod4_lt7 {n S k4 kn : ℕ}
    (hAb : 2 * n < S) (hlt7 : S - 2 * n < 7)
    (hk4 : S = 4 * k4) (hkn : n = 2 * kn + 1) :
    S - 2 * n = 2 ∨ S - 2 * n = 6 := by omega

/- ### Part 2b: Base interval [7, 14006] on 15939 = 9 * 7 * 11 * 23 and residue lifts -/

private def seed15939 : List ℕ := [33, 23, 21, 11, 9, 7, 3, 1]
private def rem15939 : List ℕ :=
  [63, 69, 77, 99, 161, 207, 231, 253, 483, 693, 759, 1449, 1771, 2277, 5313]

private def checkGreedyExtend (seen : List ℕ) (L U : ℕ) : List ℕ → Bool
  | [] => true
  | d :: rest =>
    !seen.elem d && decide (d ≤ U - L + 1) && checkGreedyExtend (d :: seen) L (U + d) rest

private lemma seed15939_nodup : seed15939.Nodup := by decide
private lemma seed15939_cov : coversInterval seed15939 7 101 = true := by decide +kernel
private lemma rem15939_greedy : checkGreedyExtend seed15939 7 101 rem15939 = true := by decide +kernel
private lemma all15939_prop :
    (rem15939 ++ seed15939).all (fun d => decide (15939 % d = 0 ∧ d < 15939)) = true := by
  decide +kernel
private lemma rem15939_sum : rem15939.sum = 13905 := by decide

private lemma coverList_seed :
    ∀ t, 7 ≤ t → t ≤ 101 → ∃ T : Finset ℕ, (∀ x ∈ T, x ∈ seed15939) ∧ ∑ x ∈ T, x = t := by
  intro t hL hU
  obtain ⟨T, hT, hsum⟩ := finset_cover_of_coversInterval seed15939_nodup seed15939_cov t hL hU
  exact ⟨T, fun x hx => List.mem_toFinset.mp (hT hx), hsum⟩

private lemma coverList_cons {xs : List ℕ} {d L U : ℕ}
    (hnd : d ∉ xs) (hd : d ≤ U - L + 1) (hLU : L ≤ U)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T : Finset ℕ, (∀ x ∈ T, x ∈ xs) ∧ ∑ x ∈ T, x = t) :
    ∀ t, L ≤ t → t ≤ U + d → ∃ T : Finset ℕ, (∀ x ∈ T, x ∈ d :: xs) ∧ ∑ x ∈ T, x = t := by
  intro t hL hU
  by_cases hle : t ≤ U
  · obtain ⟨T, hT, hsum⟩ := hcov t hL hle
    exact ⟨T, fun x hx => List.mem_cons_of_mem d (hT x hx), hsum⟩
  · obtain ⟨T, hT, hsum⟩ := hcov (t - d) (by omega) (by omega)
    have hd_not : d ∉ T := fun hdT => hnd (hT d hdT)
    refine ⟨insert d T, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem d (hT x hx')
    · rw [Finset.sum_insert hd_not, hsum]; omega

private lemma coverList_greedy {L : ℕ} :
    ∀ (rem seen : List ℕ) (U : ℕ), L ≤ U →
      checkGreedyExtend seen L U rem = true →
      (∀ t, L ≤ t → t ≤ U → ∃ T : Finset ℕ, (∀ x ∈ T, x ∈ seen) ∧ ∑ x ∈ T, x = t) →
      ∀ t, L ≤ t → t ≤ U + rem.sum →
        ∃ T : Finset ℕ, (∀ x ∈ T, x ∈ rem ++ seen) ∧ ∑ x ∈ T, x = t
  | [], seen, U, _, _, hcov => by
    simpa [List.sum_nil, List.nil_append] using hcov
  | d :: rest, seen, U, hLU, hchk, hcov => by
    unfold checkGreedyExtend at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hnot_elem, hd_le⟩, hrest⟩
    have hd_not : d ∉ seen := fun hmem => by
      have he : seen.elem d = true := List.elem_eq_true_of_mem hmem
      rw [he] at hnot_elem; exact Bool.noConfusion hnot_elem
    have hcov' := coverList_cons hd_not hd_le hLU hcov
    have ih := coverList_greedy rest (d :: seen) (U + d) (by omega) hrest hcov'
    intro t hL hU
    have hU' : t ≤ U + d + rest.sum := by simpa [List.sum_cons, Nat.add_assoc] using hU
    obtain ⟨T, hT, hsum⟩ := ih t hL hU'
    refine ⟨T, fun x hx => ?_, hsum⟩
    have hx' := hT x hx
    rw [List.mem_append] at hx' ⊢
    rcases hx' with hr | hs
    · exact Or.inl (List.mem_cons_of_mem d hr)
    · rcases List.mem_cons.mp hs with rfl | hs'
      · exact Or.inl (List.mem_cons_self ..)
      · exact Or.inr hs'

private lemma cover_15939_7_14006 :
    ∀ t, 7 ≤ t → t ≤ 14006 →
      ∃ T : Finset ℕ, T ⊆ (15939 : ℕ).properDivisors ∧ ∑ d ∈ T, d = t := by
  have h0 := coverList_seed
  have h1 := coverList_greedy rem15939 seed15939 101 (by decide) rem15939_greedy h0
  rw [rem15939_sum] at h1
  intro t hL hU
  obtain ⟨T, hT, hsum⟩ := h1 t hL (by omega)
  refine ⟨T, fun x hx => ?_, hsum⟩
  have hmem := hT x hx
  have hall := List.all_eq_true.mp all15939_prop x hmem
  rw [decide_eq_true_eq] at hall
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero hall.1, hall.2⟩

private def res11F : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {1}
  | 2 => {1, 3, 9}
  | 3 => {3}
  | 4 => {1, 3}
  | 5 => {7, 9}
  | 6 => {1, 7, 9}
  | 7 => {7}
  | 8 => {1, 7}
  | 9 => {9}
  | 10 => {3, 7}
  | _ => ∅

private lemma res11F_spec : ∀ r < 11,
    (∀ d ∈ res11F r, d ∣ 63 ∧ d < 63 ∧ ¬ 11 ∣ d) ∧
    (∑ d ∈ res11F r, d) ≤ 17 ∧ (∑ d ∈ res11F r, d) % 11 = r := by decide

private def res23F : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => {1}
  | 2 => {1, 3, 21}
  | 3 => {3}
  | 4 => {1, 3}
  | 5 => {1, 7, 9, 11}
  | 6 => {1, 7, 21}
  | 7 => {7}
  | 8 => {1, 7}
  | 9 => {9}
  | 10 => {3, 7}
  | 11 => {1, 3, 7}
  | 12 => {3, 9}
  | 13 => {1, 3, 9}
  | 14 => {3, 11}
  | 15 => {1, 3, 11}
  | 16 => {7, 9}
  | 17 => {1, 7, 9}
  | 18 => {7, 11}
  | 19 => {3, 7, 9}
  | 20 => {1, 3, 7, 9}
  | 21 => {3, 7, 11}
  | 22 => {1, 3, 7, 11}
  | _ => ∅

private lemma res23F_spec : ∀ r < 23,
    (∀ d ∈ res23F r, d ∣ 693 ∧ d < 693 ∧ ¬ 23 ∣ d) ∧
    (∑ d ∈ res23F r, d) ≤ 29 ∧ (∑ d ∈ res23F r, d) % 23 = r := by decide

/- ### Part 3: Unconditional elimination of Delta >= 7 leaving Delta in {2, 6} -/

private lemma delta_eq_2_or_6
    {e11 e23 e37 p1 p2 p3 p4 p5 a1 a2 a3 a4 a5 n S : ℕ}
    (he11 : 1 ≤ e11) (he23 : 1 ≤ e23) (he37 : 1 ≤ e37)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3) (ho4 : Odd p4) (ho5 : Odd p5)
    (hp1_83 : 83 ≤ p1) (hp2_89 : 89 ≤ p2) (hp3_97 : 97 ≤ p3) (hp4_101 : 101 ≤ p4) (hp5_103 : 103 ≤ p5)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hsig_eq : S = 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 37 e37 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hS_eq : ∑ d ∈ n.divisors, d = S)
    (hweird : n.Weird)
    (hdef_no5 : 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 37 e37 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) :
    S - 2 * n = 2 ∨ S - 2 * n = 6 := by
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
      (by decide) (by decide)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
      (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _))
      (pow_pos hp3_p.pos _)) (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)
  have hAb : 2 * n < S := by
    have h1 := hweird.1; unfold Nat.Abundant at h1
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      have hh : ∑ d ∈ n.divisors, d = ∑ d ∈ insert n n.properDivisors, d := by
        rw [Nat.insert_self_properDivisors hn_pos.ne']
      rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  -- Deficiency of M_no5 gives 51 * Delta < n
  have h51Δ : 51 * (S - 2 * n) < n := by
    set m9 := 9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
    set s9 := 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 37 e37 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
    have hsig_p5 := sigmaPE_lt_inf (by omega : 2 ≤ p5) a5
    have h102 : 102 * sigmaPE p5 a5 < 103 * p5 ^ a5 := by
      have hp5_ge : 103 ≤ p5 := hp5_103
      have h1 : (p5 - 1) * sigmaPE p5 a5 < p5 * p5 ^ a5 := by
        rw [mul_comm (p5 - 1), mul_comm p5]; exact hsig_p5
      have h2 : 102 * (p5 * p5 ^ a5) ≤ (p5 - 1) * (103 * p5 ^ a5) := by
        have h3 : 102 * p5 ≤ (p5 - 1) * 103 := by omega
        calc 102 * (p5 * p5 ^ a5) = (102 * p5) * p5 ^ a5 := by ring
          _ ≤ ((p5 - 1) * 103) * p5 ^ a5 := Nat.mul_le_mul_right _ h3
          _ = (p5 - 1) * (103 * p5 ^ a5) := by ring
      have h3 : (p5 - 1) * (102 * sigmaPE p5 a5) < (p5 - 1) * (103 * p5 ^ a5) := by
        calc (p5 - 1) * (102 * sigmaPE p5 a5) = 102 * ((p5 - 1) * sigmaPE p5 a5) := by ring
          _ < 102 * (p5 * p5 ^ a5) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
          _ ≤ (p5 - 1) * (103 * p5 ^ a5) := h2
      exact Nat.lt_of_mul_lt_mul_left h3
    have h51S : 51 * S < 103 * n := by
      have hm9_pos : 0 < m9 := mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
        (by decide) (by decide)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
        (pow_pos (by decide) _)) (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _))
        (pow_pos hp3_p.pos _)) (pow_pos hp4_p.pos _)
      have hSn : S = s9 * sigmaPE p5 a5 := hsig_eq
      have hnn : n = m9 * p5 ^ a5 := hn_eq
      have hs9_le : s9 ≤ 2 * m9 := le_of_lt hdef_no5
      have hstep1 : 51 * (s9 * sigmaPE p5 a5) ≤ m9 * (102 * sigmaPE p5 a5) := by
        calc 51 * (s9 * sigmaPE p5 a5) = s9 * (51 * sigmaPE p5 a5) := by ring
          _ ≤ (2 * m9) * (51 * sigmaPE p5 a5) := Nat.mul_le_mul_right _ hs9_le
          _ = m9 * (102 * sigmaPE p5 a5) := by ring
      have hstep2 : m9 * (102 * sigmaPE p5 a5) < m9 * (103 * p5 ^ a5) :=
        Nat.mul_lt_mul_of_pos_left h102 hm9_pos
      rw [hSn, hnn]
      calc 51 * (s9 * sigmaPE p5 a5) < m9 * (103 * p5 ^ a5) := lt_of_le_of_lt hstep1 hstep2
        _ = 103 * (m9 * p5 ^ a5) := by ring
    omega
  -- Upper bounds on p1, p2, p3, p4, p5 from n < 10^21
  have hM5_ge : M5_0 ≤ 9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 := by
    dsimp only [M5_0]
    have h11 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he11) 11
    have h23 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he23) 23
    have h37 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he37) 37
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (9 * 7) h11) h23) h37
  have hp1_pow : p1 ≤ p1 ^ a1 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha1) p1
  have hp2_pow : p2 ≤ p2 ^ a2 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha2) p2
  have hp3_pow : p3 ≤ p3 ^ a3 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha3) p3
  have hp4_pow : p4 ≤ p4 ^ a4 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha4) p4
  have hp5_pow : p5 ≤ p5 ^ a5 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha5) p5
  have hp1_lt : p1 < 1120 := by
    by_contra hge; push Not at hge
    have hbig : LIMIT ≤ M5_0 * 1120 * 1120 * 1120 * 1120 * 1120 := by norm_num [LIMIT, M5_0]
    have hle : M5_0 * 1120 * 1120 * 1120 * 1120 * 1120 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge
        (le_trans hge hp1_pow)) (le_trans (by omega : 1120 ≤ p2) hp2_pow))
        (le_trans (by omega : 1120 ≤ p3) hp3_pow)) (le_trans (by omega : 1120 ≤ p4) hp4_pow))
        (le_trans (by omega : 1120 ≤ p5) hp5_pow)
    linarith only [hn_lt, hbig, hle]
  have hp2_lt : p2 < 2130 := by
    by_contra hge; push Not at hge
    have hbig : LIMIT ≤ M5_0 * 83 * 2130 * 2130 * 2130 * 2130 := by norm_num [LIMIT, M5_0]
    have hle : M5_0 * 83 * 2130 * 2130 * 2130 * 2130 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge
        (le_trans hp1_83 hp1_pow)) (le_trans hge hp2_pow))
        (le_trans (by omega : 2130 ≤ p3) hp3_pow)) (le_trans (by omega : 2130 ≤ p4) hp4_pow))
        (le_trans (by omega : 2130 ≤ p5) hp5_pow)
    linarith only [hn_lt, hbig, hle]
  have hp3_lt : p3 < 6130 := by
    by_contra hge; push Not at hge
    have hbig : LIMIT ≤ M5_0 * 83 * 89 * 6130 * 6130 * 6130 := by norm_num [LIMIT, M5_0]
    have hle : M5_0 * 83 * 89 * 6130 * 6130 * 6130 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge
        (le_trans hp1_83 hp1_pow)) (le_trans hp2_89 hp2_pow)) (le_trans hge hp3_pow))
        (le_trans (by omega : 6130 ≤ p4) hp4_pow)) (le_trans (by omega : 6130 ≤ p5) hp5_pow)
    linarith only [hn_lt, hbig, hle]
  have hp_le_23500000 : ∀ {q : ℕ}, M5_0 * 83 * 89 * 97 * 101 * q < LIMIT → q < 23500000 := by
    intro q hq
    by_contra hge; push Not at hge
    have hbig : LIMIT ≤ M5_0 * 83 * 89 * 97 * 101 * 23500000 := by norm_num [LIMIT, M5_0]
    have hmul : M5_0 * 83 * 89 * 97 * 101 * 23500000 ≤ M5_0 * 83 * 89 * 97 * 101 * q :=
      Nat.mul_le_mul_left _ hge
    linarith only [hq, hbig, hmul]
  have hp4_lt : p4 < 23500000 := by
    apply hp_le_23500000
    have hle : M5_0 * 83 * 89 * 97 * 101 * p4 ≤ n := by
      rw [hn_eq]
      calc M5_0 * 83 * 89 * 97 * 101 * p4
          = M5_0 * 83 * 89 * 97 * p4 * 101 := by ring
        _ ≤ 9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge
              (le_trans hp1_83 hp1_pow)) (le_trans hp2_89 hp2_pow)) (le_trans hp3_97 hp3_pow))
              hp4_pow) (le_trans (by omega : 101 ≤ p5) hp5_pow)
    exact lt_of_le_of_lt hle hn_lt
  have hp5_lt : p5 < 23500000 := by
    apply hp_le_23500000
    have hle : M5_0 * 83 * 89 * 97 * 101 * p5 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge
        (le_trans hp1_83 hp1_pow)) (le_trans hp2_89 hp2_pow)) (le_trans hp3_97 hp3_pow))
        (le_trans hp4_101 hp4_pow)) hp5_pow
    exact lt_of_le_of_lt hle hn_lt
  -- Factor 9 * 7 * 11^e11 * 23^e23 = 15939 * 11^(e11 - 1) * 23^(e23 - 1)
  have hM2_eq : 9 * 7 * 11 ^ e11 * 23 ^ e23 = 15939 * 11 ^ (e11 - 1) * 23 ^ (e23 - 1) := by
    have h11 : 11 ^ e11 = 11 * 11 ^ (e11 - 1) := by
      calc 11 ^ e11 = 11 ^ 1 * 11 ^ (e11 - 1) := by rw [← pow_add, Nat.add_sub_of_le he11]
        _ = 11 * 11 ^ (e11 - 1) := by ring
    have h23 : 23 ^ e23 = 23 * 23 ^ (e23 - 1) := by
      calc 23 ^ e23 = 23 ^ 1 * 23 ^ (e23 - 1) := by rw [← pow_add, Nat.add_sub_of_le he23]
        _ = 23 * 23 ^ (e23 - 1) := by ring
    rw [h11, h23]; ring
  -- Chain interval lifts from 15939 to n
  have hcov_m1 := cover_mul_res_pow res11F (by decide) (by decide : 0 < 15939)
    (by decide : 63 ∣ 15939) (by decide : 7 * 11 + 17 ≤ 14006) res11F_spec cover_15939_7_14006 (e11 - 1)
  set m1 := 15939 * 11 ^ (e11 - 1)
  set U1 := 14006 * 11 ^ (e11 - 1)
  have hm1_pos : 0 < m1 := mul_pos (by decide) (pow_pos (by decide) _)
  have hU1_ge : 14006 ≤ U1 := Nat.le_mul_of_pos_right 14006 (pow_pos (by decide : 0 < 11) _)
  have hcov_m2 := cover_mul_res_pow res23F (by decide) hm1_pos
    (dvd_mul_of_dvd_left (by decide : 693 ∣ 15939) _)
    (by linarith only [hU1_ge] : 7 * 23 + 29 ≤ U1) res23F_spec hcov_m1 (e23 - 1)
  set m2 := m1 * 23 ^ (e23 - 1)
  set U2 := U1 * 23 ^ (e23 - 1)
  have hm2_pos : 0 < m2 := mul_pos hm1_pos (pow_pos (by decide) _)
  have hU2_ge : 14006 ≤ U2 := le_trans hU1_ge (Nat.le_mul_of_pos_right U1 (pow_pos (by decide : 0 < 23) _))
  have hndvd37 : ¬ 37 ∣ m2 := by
    have hp37 : Nat.Prime 37 := by decide
    exact prime_not_dvd_mul hp37
      (prime_not_dvd_mul hp37 (by decide : ¬ 37 ∣ 15939) (prime_not_dvd_pow_of_lt hp37 (by decide) (by decide)))
      (prime_not_dvd_pow_of_lt hp37 (by decide) (by decide))
  have hcov_m3 := cover_mul_prime_pow hm2_pos (by decide : 2 ≤ 37) he37 (by decide : 1 ≤ 7) hndvd37
    (by linarith only [hU2_ge] : 7 + 37 * 7 ≤ U2 + 1) hcov_m2
  set m3 := m2 * 37 ^ e37
  set U3 := U2 * 37 ^ e37
  have hm3_pos : 0 < m3 := mul_pos hm2_pos (pow_pos (by decide) _)
  have hU3_ge : 14006 * 37 ≤ U3 :=
    Nat.mul_le_mul hU2_ge (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he37) 37)
  have hndvd_pref : ∀ {q : ℕ}, q.Prime → 37 < q → ¬ q ∣ m3 := by
    intro q hq hq37
    have h15939 : ¬ q ∣ 15939 := by
      have hfac : (15939 : ℕ) = 3 ^ 2 * 7 * 11 * 23 := by norm_num
      rw [hfac]
      exact prime_not_dvd_mul hq (prime_not_dvd_mul hq (prime_not_dvd_mul hq
        (prime_not_dvd_pow_of_lt hq (by decide) (by omega))
        (by simpa [pow_one] using prime_not_dvd_pow_of_lt hq (by decide) (by omega) (e := 1)))
        (by simpa [pow_one] using prime_not_dvd_pow_of_lt hq (by decide) (by omega) (e := 1)))
        (by simpa [pow_one] using prime_not_dvd_pow_of_lt hq (by decide) (by omega) (e := 1))
    exact prime_not_dvd_mul hq (prime_not_dvd_mul hq
      (prime_not_dvd_mul hq h15939 (prime_not_dvd_pow_of_lt hq (by decide) (by omega)))
      (prime_not_dvd_pow_of_lt hq (by decide) (by omega)))
      (prime_not_dvd_pow_of_lt hq (by decide) (by omega))
  have hcov_m4 := cover_mul_prime_pow hm3_pos (by omega : 2 ≤ p1) ha1 (by decide : 1 ≤ 7)
    (hndvd_pref hp1_p (by omega)) (by linarith only [hU3_ge, hp1_lt] : 7 + p1 * 7 ≤ U3 + 1) hcov_m3
  set m4 := m3 * p1 ^ a1
  set U4 := U3 * p1 ^ a1
  have hm4_pos : 0 < m4 := mul_pos hm3_pos (pow_pos hp1_p.pos _)
  have hU4_ge : 14006 * 37 * 83 ≤ U4 := Nat.mul_le_mul hU3_ge (le_trans hp1_83 hp1_pow)
  have hndvd_p2 : ¬ p2 ∣ m4 :=
    prime_not_dvd_mul hp2_p (hndvd_pref hp2_p (by omega)) (prime_not_dvd_pow_of_lt hp2_p hp1_p (by omega))
  have hcov_m5 := cover_mul_prime_pow hm4_pos (by omega : 2 ≤ p2) ha2 (by decide : 1 ≤ 7)
    hndvd_p2 (by linarith only [hU4_ge, hp2_lt] : 7 + p2 * 7 ≤ U4 + 1) hcov_m4
  set m5 := m4 * p2 ^ a2
  set U5 := U4 * p2 ^ a2
  have hm5_pos : 0 < m5 := mul_pos hm4_pos (pow_pos hp2_p.pos _)
  have hU5_ge : 14006 * 37 * 83 * 89 ≤ U5 := Nat.mul_le_mul hU4_ge (le_trans hp2_89 hp2_pow)
  have hndvd_p3 : ¬ p3 ∣ m5 :=
    prime_not_dvd_mul hp3_p (prime_not_dvd_mul hp3_p (hndvd_pref hp3_p (by omega))
      (prime_not_dvd_pow_of_lt hp3_p hp1_p (by omega))) (prime_not_dvd_pow_of_lt hp3_p hp2_p (by omega))
  have hcov_m6 := cover_mul_prime_pow hm5_pos (by omega : 2 ≤ p3) ha3 (by decide : 1 ≤ 7)
    hndvd_p3 (by linarith only [hU5_ge, hp3_lt] : 7 + p3 * 7 ≤ U5 + 1) hcov_m5
  set m6 := m5 * p3 ^ a3
  set U6 := U5 * p3 ^ a3
  have hm6_pos : 0 < m6 := mul_pos hm5_pos (pow_pos hp3_p.pos _)
  have hU6_ge : 14006 * 37 * 83 * 89 * 97 ≤ U6 := Nat.mul_le_mul hU5_ge (le_trans hp3_97 hp3_pow)
  have hndvd_p4 : ¬ p4 ∣ m6 :=
    prime_not_dvd_mul hp4_p (prime_not_dvd_mul hp4_p (prime_not_dvd_mul hp4_p (hndvd_pref hp4_p (by omega))
      (prime_not_dvd_pow_of_lt hp4_p hp1_p (by omega))) (prime_not_dvd_pow_of_lt hp4_p hp2_p (by omega)))
      (prime_not_dvd_pow_of_lt hp4_p hp3_p (by omega))
  have hcov_m7 := cover_mul_prime_pow hm6_pos (by omega : 2 ≤ p4) ha4 (by decide : 1 ≤ 7)
    hndvd_p4 (by linarith only [hU6_ge, hp4_lt] : 7 + p4 * 7 ≤ U6 + 1) hcov_m6
  set m7 := m6 * p4 ^ a4
  set U7 := U6 * p4 ^ a4
  have hm7_pos : 0 < m7 := mul_pos hm6_pos (pow_pos hp4_p.pos _)
  have hU7_ge : U6 ≤ U7 := Nat.le_mul_of_pos_right U6 (pow_pos hp4_p.pos _)
  have hndvd_p5 : ¬ p5 ∣ m7 :=
    prime_not_dvd_mul hp5_p (prime_not_dvd_mul hp5_p (prime_not_dvd_mul hp5_p
      (prime_not_dvd_mul hp5_p (hndvd_pref hp5_p (by omega))
        (prime_not_dvd_pow_of_lt hp5_p hp1_p (by omega)))
      (prime_not_dvd_pow_of_lt hp5_p hp2_p (by omega)))
      (prime_not_dvd_pow_of_lt hp5_p hp3_p (by omega)))
      (prime_not_dvd_pow_of_lt hp5_p hp4_p (by omega))
  have hcov_n := cover_mul_prime_pow hm7_pos (by omega : 2 ≤ p5) ha5 (by decide : 1 ≤ 7)
    hndvd_p5 (by linarith only [hU6_ge, hU7_ge, hp5_lt] : 7 + p5 * 7 ≤ U7 + 1) hcov_m7
  have hm8_eq_n : m7 * p5 ^ a5 = n := by
    dsimp only [m7, m6, m5, m4, m3, m2, m1]
    rw [hn_eq, hM2_eq]
  have hUn_eq : 15939 * (U7 * p5 ^ a5) = 14006 * n := by
    rw [← hm8_eq_n]; dsimp only [U7, U6, U5, U4, U3, U2, U1, m7, m6, m5, m4, m3, m2, m1]; ring
  have hΔ_lt7 : S - 2 * n < 7 := by
    by_contra hge7; push Not at hge7
    have hΔ_le_Un : S - 2 * n ≤ U7 * p5 ^ a5 := by
      have h1 : 15939 * (S - 2 * n) ≤ 15939 * (U7 * p5 ^ a5) := by
        rw [hUn_eq]; linarith only [h51Δ]
      exact Nat.le_of_mul_le_mul_left h1 (by decide)
    obtain ⟨T, hTsub, hTsum⟩ := hcov_n (S - 2 * n) hge7 hΔ_le_Un
    rw [hm8_eq_n] at hTsub
    exact hweird.2 (pseudoperfect_of_complement hn_pos (by rw [hS_eq]; exact hAb) hTsub (by rw [hS_eq]; exact hTsum))
  have h4_dvd_S : ∃ k4, S = 4 * k4 := by
    refine ⟨13 * 2 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 37 e37 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, ?_⟩
    rw [hsig_eq]; ring
  have hodd_n : Odd n := by
    rw [hn_eq]
    exact (((((((((by decide : Odd 9).mul (by decide : Odd 7)).mul
      (Odd.pow (by decide : Odd 11))).mul (Odd.pow (by decide : Odd 23))).mul
      (Odd.pow (by decide : Odd 37))).mul (Odd.pow ho1)).mul (Odd.pow ho2)).mul
      (Odd.pow ho3)).mul (Odd.pow ho4)).mul (Odd.pow ho5)
  rcases h4_dvd_S with ⟨k4, hk4⟩
  rcases hodd_n with ⟨kn, hkn⟩
  exact delta_of_mod4_lt7 hAb hΔ_lt7 hk4 hkn

/- ### Part 4: Prefix classification and 66-prime kernel certificate for Delta = 6 -/

private def checkPrefixValid (e11 e23 e37 : ℕ) : Bool :=
  let M5 := 9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37
  let S5 := 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 37 e37
  if LIMIT ≤ M5 * P5_MIN then true
  else if S5 % 7 == 0 || S5 % 9 == 0 || S5 % 11 == 0 || S5 % 23 == 0 || S5 % 37 == 0 then true
  else (e11 == 4 && e23 == 1 && e37 == 1) ||
       (e11 == 1 && e23 == 4 && e37 == 1) ||
       (e11 == 6 && e23 == 1 && e37 == 1)

private def checkAllPrefixValid : Bool :=
  ([1, 2, 3, 4, 5, 6] : List ℕ).all fun e11 =>
    ([1, 2, 3, 4] : List ℕ).all fun e23 =>
      ([1, 2, 3, 4] : List ℕ).all fun e37 =>
        checkPrefixValid e11 e23 e37

private lemma all_prefix_valid : checkAllPrefixValid = true := by decide +kernel

private def P_d6 : List ℕ := [
  103, 127, 151, 157, 163, 193, 199, 211, 271, 277, 283, 313, 331, 337, 379, 397,
  409, 421, 457, 463, 487, 499, 523, 541, 547, 577, 607, 613, 619, 631, 661, 673,
  691, 709, 733, 751, 757, 787, 823, 829, 859, 877, 883, 907, 991, 997, 1009, 1039,
  1051, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1237, 1249, 1279, 1291, 1303,
  1321, 1327
]

private def okCand (p : ℕ) : Bool :=
  (p % 2 != 0) && (p % 3 != 0) && (p % 5 != 0) && (p % 7 != 0) && (p % 11 != 0) && (p % 13 != 0) && (p % 17 != 0) && (p % 19 != 0) && (p % 23 != 0) && (p % 29 != 0) && (p % 31 != 0) && (p % 37 != 0)

private def checkComplete (L : List ℕ) : Bool :=
  (List.range' 83 1251).all fun p =>
    !(okCand p && (p % 3 == 1) && (p + 1) % 7 != 0 &&
      (p + 1) % 11 != 0 && (p + 1) % 23 != 0 && (p + 1) % 37 != 0) || L.elem p

private def checkP5 (M9 S9 p4 : ℕ) : Bool :=
  let den := 2 * M9 - S9
  if S9 ≤ 6 then true
  else
    let num := S9 - 6
    if num % den != 0 then true
    else
      let p5 := num / den
      if p5 < p4 + 2 then true
      else if LIMIT ≤ M9 * p5 then true
      else if p5 % 3 != 1 then true
      else if (p5 + 1) % 7 == 0 || (p5 + 1) % 11 == 0 ||
              (p5 + 1) % 23 == 0 || (p5 + 1) % 37 == 0 then true
      else !okCand p5

private def checkP4List (M8 S8 p4_lo : ℕ) : List ℕ → Bool
  | [] => true
  | p4 :: rest =>
    if p4 ≤ p4_lo then checkP4List M8 S8 p4_lo rest
    else if LIMIT ≤ M8 * p4 * (p4 + 2) || S8 * (p4 + 1) * (p4 + 1) ≤ 2 * M8 * p4 * p4 then true
    else
      let M9 := M8 * p4
      let S9 := S8 * (p4 + 1)
      let okHere := if 2 * M9 ≤ S9 then true else checkP5 M9 S9 p4
      okHere && checkP4List M8 S8 p4_lo rest

private def checkP3List (M7 S7 p2 : ℕ) : List ℕ → Bool
  | [] => true
  | p3 :: rest =>
    if p3 ≤ p2 then checkP3List M7 S7 p2 rest
    else if LIMIT ≤ M7 * p3 * (p3 + 2) * (p3 + 4) ||
            S7 * (p3 + 1) * (p3 + 1) * (p3 + 1) ≤ 2 * M7 * p3 * p3 * p3 then true
    else
      let M8 := M7 * p3
      let S8 := S7 * (p3 + 1)
      let okHere :=
        if 2 * M8 ≤ S8 then true
        else
          let p4_lo := max p3 (S8 / (2 * M8 - S8))
          checkP4List M8 S8 p4_lo P_d6
      okHere && checkP3List M7 S7 p2 rest

private def checkP2List (M6 S6 p1 : ℕ) : List ℕ → Bool
  | [] => true
  | p2 :: rest =>
    if p2 ≤ p1 then checkP2List M6 S6 p1 rest
    else if LIMIT ≤ M6 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6) ||
            S6 * (p2 + 1) * (p2 + 1) * (p2 + 1) * (p2 + 1) ≤ 2 * M6 * p2 * p2 * p2 * p2 then true
    else
      let M7 := M6 * p2
      let S7 := S6 * (p2 + 1)
      checkP3List M7 S7 p2 P_d6 && checkP2List M6 S6 p1 rest

private def checkP1List (M5 S5 : ℕ) : List ℕ → Bool
  | [] => true
  | p1 :: rest =>
    if LIMIT ≤ M5 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) ||
       S5 * (p1 + 1) * (p1 + 1) * (p1 + 1) * (p1 + 1) * (p1 + 1) ≤
         2 * M5 * p1 * p1 * p1 * p1 * p1 then true
    else
      let M6 := M5 * p1
      let S6 := S5 * (p1 + 1)
      checkP2List M6 S6 p1 P_d6 && checkP1List M5 S5 rest

private def checkOneSqLoop (M5 S5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, q =>
    let M6 := M5 * q * q
    if LIMIT ≤ M6 * 83 * 89 * 97 * 101 then true
    else
      let sq := q * q + q + 1
      let S6 := S5 * sq
      let okHere :=
        if sq % 7 == 0 || sq % 11 == 0 || sq % 23 == 0 || sq % 37 == 0 then true
        else checkP2List M6 S6 0 P_d6
      okHere && checkOneSqLoop M5 S5 fuel (q + 6)

private def checkTripleA1 (e11 e23 e37 : ℕ) : Bool :=
  let M5 := 9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37
  let S5 := 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 37 e37
  checkP1List M5 S5 P_d6

private def checkTriple1Sq (e11 e23 e37 : ℕ) : Bool :=
  let M5 := 9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37
  let S5 := 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 37 e37
  if LIMIT ≤ M5 * P5_MIN * 83 then true
  else checkOneSqLoop M5 S5 20 83

private def isSortedLt : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isSortedLt (b :: t)

private lemma P_d6_sorted : isSortedLt P_d6 = true := by decide +kernel
private lemma P_d6_all_pos : P_d6.all (fun x => decide (0 < x)) = true := by decide +kernel
private lemma comp_d6 : checkComplete P_d6 = true := by decide +kernel
private lemma ok_4_1_1_a1 : checkTripleA1 4 1 1 = true := by decide +kernel
private lemma ok_1_4_1_a1 : checkTripleA1 1 4 1 = true := by decide +kernel
private lemma ok_6_1_1_a1 : checkTripleA1 6 1 1 = true := by decide +kernel
private lemma ok_4_1_1_1sq : checkTriple1Sq 4 1 1 = true := by decide +kernel
private lemma ok_1_4_1_1sq : checkTriple1Sq 1 4 1 = true := by decide +kernel
private lemma ok_6_1_1_1sq : checkTriple1Sq 6 1 1 = true := by decide +kernel

/- ### Part 5: Soundness of prime-list membership and small-excess checkers -/

private lemma okCand_of_prime_ge_83 {p : ℕ} (hp : p.Prime) (h83 : 83 ≤ p) : okCand p = true := by
  unfold okCand
  simp only [Bool.and_eq_true, bne_iff_ne]
  repeat' constructor
  · exact prime_mod_ne_zero_of_lt hp (by decide : 1 < 2) (by omega)
  · exact prime_mod_ne_zero_of_lt hp (by decide : 1 < 3) (by omega)
  · exact prime_mod_ne_zero_of_lt hp (by decide : 1 < 5) (by omega)
  · exact prime_mod_ne_zero_of_lt hp (by decide : 1 < 7) (by omega)
  · exact prime_mod_ne_zero_of_lt hp (by decide : 1 < 11) (by omega)
  · exact prime_mod_ne_zero_of_lt hp (by decide : 1 < 13) (by omega)
  · exact prime_mod_ne_zero_of_lt hp (by decide : 1 < 17) (by omega)
  · exact prime_mod_ne_zero_of_lt hp (by decide : 1 < 19) (by omega)
  · exact prime_mod_ne_zero_of_lt hp (by decide : 1 < 23) (by omega)
  · exact prime_mod_ne_zero_of_lt hp (by decide : 1 < 29) (by omega)
  · exact prime_mod_ne_zero_of_lt hp (by decide : 1 < 31) (by omega)
  · exact prime_mod_ne_zero_of_lt hp (by decide : 1 < 37) (by omega)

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

private lemma P_d6_pairwise : P_d6.Pairwise (· < ·) := pairwise_of_isSortedLt P_d6_sorted

private lemma P_d6_pos : ∀ x ∈ P_d6, 0 < x := by
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp P_d6_all_pos x hx)

private lemma mem_P_d6 {p : ℕ}
    (hp : p.Prime) (h83 : 83 ≤ p) (hlt : p < 1334)
    (h3 : ¬ 3 ∣ p + 1) (h7 : (p + 1) % 7 ≠ 0) (h11 : (p + 1) % 11 ≠ 0)
    (h23 : (p + 1) % 23 ≠ 0) (h37 : (p + 1) % 37 ≠ 0) :
    p ∈ P_d6 := by
  have hcomp := comp_d6
  unfold checkComplete at hcomp
  rw [List.all_eq_true] at hcomp
  have hmem_r : p ∈ List.range' 83 1251 := mem_range'_of_le h83 (by omega)
  have h := hcomp p hmem_r
  have hcond : (okCand p && (p % 3 == 1) && (p + 1) % 7 != 0 &&
      (p + 1) % 11 != 0 && (p + 1) % 23 != 0 && (p + 1) % 37 != 0) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨okCand_of_prime_ge_83 hp h83, mod3_eq_one_of_prime hp (by omega) h3⟩,
      h7⟩, h11⟩, h23⟩, h37⟩
  rw [hcond] at h
  simp only [Bool.not_true, Bool.false_or] at h
  exact List.mem_of_elem_eq_true h

private lemma checkP5_sound {M9 S9 p4 p5 : ℕ}
    (hok : checkP5 M9 S9 p4 = true)
    (hp5 : p5.Prime) (hp5_83 : 83 ≤ p5) (hp45 : p4 + 2 ≤ p5)
    (hlim : M9 * p5 < LIMIT) (hdef : S9 < 2 * M9)
    (heq : S9 * (p5 + 1) = 2 * (M9 * p5) + 6)
    (h3 : ¬ 3 ∣ p5 + 1) (h7 : (p5 + 1) % 7 ≠ 0) (h11 : (p5 + 1) % 11 ≠ 0)
    (h23 : (p5 + 1) % 23 ≠ 0) (h37 : (p5 + 1) % 37 ≠ 0) :
    False := by
  have hden_pos : 0 < 2 * M9 - S9 := by omega
  have hmul : (2 * M9 - S9) * p5 + 6 = S9 := by
    have h1 : (2 * M9 - S9) * p5 + S9 * p5 = 2 * M9 * p5 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
    have h2 : S9 * p5 + S9 = 2 * M9 * p5 + 6 := by
      calc S9 * p5 + S9 = S9 * (p5 + 1) := by ring
        _ = 2 * (M9 * p5) + 6 := heq
        _ = 2 * M9 * p5 + 6 := by ring
    omega
  have hS9_gt : 6 < S9 := by
    have hpos : 0 < (2 * M9 - S9) * p5 := mul_pos hden_pos hp5.pos
    omega
  have hnum_eq : S9 - 6 = (2 * M9 - S9) * p5 := by omega
  have hmod : (S9 - 6) % (2 * M9 - S9) = 0 := by rw [hnum_eq, Nat.mul_mod_right]
  have hdiv : (S9 - 6) / (2 * M9 - S9) = p5 := by rw [hnum_eq, Nat.mul_div_right p5 hden_pos]
  unfold checkP5 at hok
  dsimp only at hok
  rw [if_neg (Nat.not_le.mpr hS9_gt)] at hok
  rw [if_neg (by simp [hmod])] at hok
  rw [hdiv] at hok
  rw [if_neg (by omega), if_neg (Nat.not_le.mpr hlim)] at hok
  have hm3 : p5 % 3 = 1 := mod3_eq_one_of_prime hp5 (by omega) h3
  have hokC : okCand p5 = true := okCand_of_prime_ge_83 hp5 hp5_83
  simp [hm3, h7, h11, h23, h37, hokC] at hok

private lemma checkP4List_sound {M8 S8 p4_lo : ℕ} :
    ∀ (L : List ℕ), L.Pairwise (· < ·) → (∀ x ∈ L, 0 < x) →
      checkP4List M8 S8 p4_lo L = true →
      ∀ {p4 p5 : ℕ},
        p4 ∈ L → p4_lo < p4 → p5.Prime → 83 ≤ p5 → p4 + 2 ≤ p5 →
        M8 * p4 * p5 < LIMIT →
        S8 * (p4 + 1) * (p5 + 1) = 2 * (M8 * p4 * p5) + 6 →
        2 * (M8 * p4 * p5) < S8 * (p4 + 1) * (p5 + 1) →
        S8 * (p4 + 1) < 2 * (M8 * p4) →
        ¬ 3 ∣ p5 + 1 → (p5 + 1) % 7 ≠ 0 → (p5 + 1) % 11 ≠ 0 →
        (p5 + 1) % 23 ≠ 0 → (p5 + 1) % 37 ≠ 0 →
        False
  | [], _, _, _, _, _ => by intro hmem; simp at hmem
  | x :: rest, hpw, hpos, hok, p4, p5 => by
    intro hmem hlo hp5 hp5_83 hp45 hlim heq hAb hdef9 h3_5 h7_5 h11_5 h23_5 h37_5
    rw [List.pairwise_cons] at hpw
    have hx_pos : 0 < x := hpos x (List.mem_cons_self ..)
    have hrest_pos : ∀ y ∈ rest, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
    unfold checkP4List at hok
    by_cases hskip : x ≤ p4_lo
    · rw [if_pos hskip] at hok
      have hmem' : p4 ∈ rest := (List.mem_cons.mp hmem).resolve_left (by omega)
      exact checkP4List_sound rest hpw.2 hrest_pos hok hmem' hlo hp5 hp5_83 hp45 hlim heq hAb
        hdef9 h3_5 h7_5 h11_5 h23_5 h37_5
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
      · rw [if_neg (Nat.not_le.mpr hdef9)] at hok_here
        exact checkP5_sound hok_here hp5 hp5_83 (by omega) hlim hdef9 heq
          h3_5 h7_5 h11_5 h23_5 h37_5
      · exact checkP4List_sound rest hpw.2 hrest_pos hok_next hmem' hlo hp5 hp5_83 hp45 hlim heq hAb
          hdef9 h3_5 h7_5 h11_5 h23_5 h37_5

private lemma checkP3List_sound {M7 S7 p2 : ℕ} :
    ∀ (L : List ℕ), L.Pairwise (· < ·) → (∀ x ∈ L, 0 < x) →
      checkP3List M7 S7 p2 L = true →
      ∀ {p3 p4 p5 : ℕ},
        p3 ∈ L → p2 < p3 → p4.Prime → p5.Prime →
        83 ≤ p4 → p4 < 1334 → 83 ≤ p5 → p3 + 2 ≤ p4 → p4 + 2 ≤ p5 →
        M7 * p3 * p4 * p5 < LIMIT →
        S7 * (p3 + 1) * (p4 + 1) * (p5 + 1) = 2 * (M7 * p3 * p4 * p5) + 6 →
        2 * (M7 * p3 * p4 * p5) < S7 * (p3 + 1) * (p4 + 1) * (p5 + 1) →
        S7 * (p3 + 1) * (p4 + 1) < 2 * (M7 * p3 * p4) →
        ¬ 3 ∣ p4 + 1 → ¬ 3 ∣ p5 + 1 →
        (p4 + 1) % 7 ≠ 0 → (p4 + 1) % 11 ≠ 0 → (p4 + 1) % 23 ≠ 0 → (p4 + 1) % 37 ≠ 0 →
        (p5 + 1) % 7 ≠ 0 → (p5 + 1) % 11 ≠ 0 → (p5 + 1) % 23 ≠ 0 → (p5 + 1) % 37 ≠ 0 →
        False
  | [], _, _, _, _, _, _ => by intro hmem; simp at hmem
  | x :: rest, hpw, hpos, hok, p3, p4, p5 => by
    intro hmem hlo hp4 hp5 hp4_83 hp4_lt hp5_83 hp34 hp45 hlim heq hAb hdef9
      h3_4 h3_5 h7_4 h11_4 h23_4 h37_4 h7_5 h11_5 h23_5 h37_5
    rw [List.pairwise_cons] at hpw
    have hx_pos : 0 < x := hpos x (List.mem_cons_self ..)
    have hrest_pos : ∀ y ∈ rest, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
    unfold checkP3List at hok
    by_cases hskip : x ≤ p2
    · rw [if_pos hskip] at hok
      have hmem' : p3 ∈ rest := (List.mem_cons.mp hmem).resolve_left (by omega)
      exact checkP3List_sound rest hpw.2 hrest_pos hok hmem' hlo hp4 hp5 hp4_83 hp4_lt hp5_83
        hp34 hp45 hlim heq hAb hdef9 h3_4 h3_5 h7_4 h11_4 h23_4 h37_4 h7_5 h11_5 h23_5 h37_5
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
        rw [if_neg (Nat.not_le.mpr hdef8)] at hok_here
        have hp4_mem : p4 ∈ P_d6 :=
          mem_P_d6 hp4 hp4_83 hp4_lt h3_4 h7_4 h11_4 h23_4 h37_4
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
        exact checkP4List_sound P_d6 P_d6_pairwise P_d6_pos
          hok_here hp4_mem hp4_lo_lt hp5 hp5_83 hp45 hlim heq hAb hdef9
          h3_5 h7_5 h11_5 h23_5 h37_5
      · exact checkP3List_sound rest hpw.2 hrest_pos hok_next hmem' hlo hp4 hp5 hp4_83 hp4_lt hp5_83
          hp34 hp45 hlim heq hAb hdef9 h3_4 h3_5 h7_4 h11_4 h23_4 h37_4 h7_5 h11_5 h23_5 h37_5

private lemma checkP2List_sound {M6 S6 p1 : ℕ} :
    ∀ (L : List ℕ), L.Pairwise (· < ·) → (∀ x ∈ L, 0 < x) →
      checkP2List M6 S6 p1 L = true →
      ∀ {p2 p3 p4 p5 : ℕ},
        p2 ∈ L → p1 < p2 → p3.Prime → p4.Prime → p5.Prime →
        83 ≤ p3 → p3 < 1334 → 83 ≤ p4 → p4 < 1334 → 83 ≤ p5 →
        p2 + 2 ≤ p3 → p3 + 2 ≤ p4 → p4 + 2 ≤ p5 →
        M6 * p2 * p3 * p4 * p5 < LIMIT →
        S6 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) = 2 * (M6 * p2 * p3 * p4 * p5) + 6 →
        2 * (M6 * p2 * p3 * p4 * p5) < S6 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) →
        S6 * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (M6 * p2 * p3 * p4) →
        ¬ 3 ∣ p3 + 1 → ¬ 3 ∣ p4 + 1 → ¬ 3 ∣ p5 + 1 →
        (p3 + 1) % 7 ≠ 0 → (p3 + 1) % 11 ≠ 0 → (p3 + 1) % 23 ≠ 0 → (p3 + 1) % 37 ≠ 0 →
        (p4 + 1) % 7 ≠ 0 → (p4 + 1) % 11 ≠ 0 → (p4 + 1) % 23 ≠ 0 → (p4 + 1) % 37 ≠ 0 →
        (p5 + 1) % 7 ≠ 0 → (p5 + 1) % 11 ≠ 0 → (p5 + 1) % 23 ≠ 0 → (p5 + 1) % 37 ≠ 0 →
        False
  | [], _, _, _, _, _, _, _ => by intro hmem; simp at hmem
  | x :: rest, hpw, hpos, hok, p2, p3, p4, p5 => by
    intro hmem hlo hp3 hp4 hp5 hp3_83 hp3_lt hp4_83 hp4_lt hp5_83 hp23 hp34 hp45
      hlim heq hAb hdef9 h3_3 h3_4 h3_5
      h7_3 h11_3 h23_3 h37_3 h7_4 h11_4 h23_4 h37_4 h7_5 h11_5 h23_5 h37_5
    rw [List.pairwise_cons] at hpw
    have hx_pos : 0 < x := hpos x (List.mem_cons_self ..)
    have hrest_pos : ∀ y ∈ rest, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
    unfold checkP2List at hok
    by_cases hskip : x ≤ p1
    · rw [if_pos hskip] at hok
      have hmem' : p2 ∈ rest := (List.mem_cons.mp hmem).resolve_left (by omega)
      exact checkP2List_sound rest hpw.2 hrest_pos hok hmem' hlo hp3 hp4 hp5
        hp3_83 hp3_lt hp4_83 hp4_lt hp5_83 hp23 hp34 hp45 hlim heq hAb hdef9
        h3_3 h3_4 h3_5 h7_3 h11_3 h23_3 h37_3 h7_4 h11_4 h23_4 h37_4 h7_5 h11_5 h23_5 h37_5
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
      · have hp3_mem : p3 ∈ P_d6 :=
          mem_P_d6 hp3 hp3_83 hp3_lt h3_3 h7_3 h11_3 h23_3 h37_3
        exact checkP3List_sound P_d6 P_d6_pairwise P_d6_pos
          hok_here hp3_mem (by omega) hp4 hp5 hp4_83 hp4_lt hp5_83 hp34 hp45 hlim heq hAb hdef9
          h3_4 h3_5 h7_4 h11_4 h23_4 h37_4 h7_5 h11_5 h23_5 h37_5
      · exact checkP2List_sound rest hpw.2 hrest_pos hok_next hmem' hlo hp3 hp4 hp5
          hp3_83 hp3_lt hp4_83 hp4_lt hp5_83 hp23 hp34 hp45 hlim heq hAb hdef9
          h3_3 h3_4 h3_5 h7_3 h11_3 h23_3 h37_3 h7_4 h11_4 h23_4 h37_4 h7_5 h11_5 h23_5 h37_5

private lemma checkP1List_sound {M5 S5 : ℕ} :
    ∀ (L : List ℕ), L.Pairwise (· < ·) → (∀ x ∈ L, 0 < x) →
      checkP1List M5 S5 L = true →
      ∀ {p1 p2 p3 p4 p5 : ℕ},
        p1 ∈ L → p2.Prime → p3.Prime → p4.Prime → p5.Prime →
        83 ≤ p2 → p2 < 1334 → 83 ≤ p3 → p3 < 1334 → 83 ≤ p4 → p4 < 1334 → 83 ≤ p5 →
        p1 + 2 ≤ p2 → p2 + 2 ≤ p3 → p3 + 2 ≤ p4 → p4 + 2 ≤ p5 →
        M5 * p1 * p2 * p3 * p4 * p5 < LIMIT →
        S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) =
          2 * (M5 * p1 * p2 * p3 * p4 * p5) + 6 →
        2 * (M5 * p1 * p2 * p3 * p4 * p5) <
          S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) →
        S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (M5 * p1 * p2 * p3 * p4) →
        ¬ 3 ∣ p2 + 1 → ¬ 3 ∣ p3 + 1 → ¬ 3 ∣ p4 + 1 → ¬ 3 ∣ p5 + 1 →
        (p2 + 1) % 7 ≠ 0 → (p2 + 1) % 11 ≠ 0 → (p2 + 1) % 23 ≠ 0 → (p2 + 1) % 37 ≠ 0 →
        (p3 + 1) % 7 ≠ 0 → (p3 + 1) % 11 ≠ 0 → (p3 + 1) % 23 ≠ 0 → (p3 + 1) % 37 ≠ 0 →
        (p4 + 1) % 7 ≠ 0 → (p4 + 1) % 11 ≠ 0 → (p4 + 1) % 23 ≠ 0 → (p4 + 1) % 37 ≠ 0 →
        (p5 + 1) % 7 ≠ 0 → (p5 + 1) % 11 ≠ 0 → (p5 + 1) % 23 ≠ 0 → (p5 + 1) % 37 ≠ 0 →
        False
  | [], _, _, _, _, _, _, _, _ => by intro hmem; simp at hmem
  | x :: rest, hpw, hpos, hok, p1, p2, p3, p4, p5 => by
    intro hmem hp2 hp3 hp4 hp5 hp2_83 hp2_lt hp3_83 hp3_lt hp4_83 hp4_lt hp5_83
      hp12 hp23 hp34 hp45 hlim heq hAb hdef9 h3_2 h3_3 h3_4 h3_5
      h7_2 h11_2 h23_2 h37_2 h7_3 h11_3 h23_3 h37_3
      h7_4 h11_4 h23_4 h37_4 h7_5 h11_5 h23_5 h37_5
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
        Nat.mul_lt_mul_of_pos_right hAb (mul_pos (mul_pos (mul_pos (mul_pos hx_pos hx_pos) hx_pos) hx_pos) hx_pos)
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
    · have hp2_mem : p2 ∈ P_d6 :=
        mem_P_d6 hp2 hp2_83 hp2_lt h3_2 h7_2 h11_2 h23_2 h37_2
      exact checkP2List_sound P_d6 P_d6_pairwise P_d6_pos
        hok_here hp2_mem (by omega) hp3 hp4 hp5 hp3_83 hp3_lt hp4_83 hp4_lt hp5_83 hp23 hp34 hp45
        hlim heq hAb hdef9 h3_3 h3_4 h3_5
        h7_3 h11_3 h23_3 h37_3 h7_4 h11_4 h23_4 h37_4 h7_5 h11_5 h23_5 h37_5
    · exact checkP1List_sound rest hpw.2 hrest_pos hok_next hmem' hp2 hp3 hp4 hp5
        hp2_83 hp2_lt hp3_83 hp3_lt hp4_83 hp4_lt hp5_83 hp12 hp23 hp34 hp45 hlim heq hAb hdef9
        h3_2 h3_3 h3_4 h3_5 h7_2 h11_2 h23_2 h37_2 h7_3 h11_3 h23_3 h37_3
        h7_4 h11_4 h23_4 h37_4 h7_5 h11_5 h23_5 h37_5

private lemma checkOneSqLoop_sound {M5 S5 : ℕ} :
    ∀ (fuel q0 : ℕ), checkOneSqLoop M5 S5 fuel q0 = true →
      q0 % 6 = 5 →
      ∀ {q r1 r2 r3 r4 : ℕ},
        q.Prime → r1.Prime → r2.Prime → r3.Prime → r4.Prime →
        83 ≤ q → 83 ≤ r1 → r1 < 1334 → 83 ≤ r2 → r2 < 1334 → 83 ≤ r3 → r3 < 1334 → 83 ≤ r4 →
        q0 ≤ q → r1 + 2 ≤ r2 → r2 + 2 ≤ r3 → r3 + 2 ≤ r4 →
        M5 * q * q * r1 * r2 * r3 * r4 < LIMIT →
        S5 * (q * q + q + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1) * (r4 + 1) =
          2 * (M5 * q * q * r1 * r2 * r3 * r4) + 6 →
        2 * (M5 * q * q * r1 * r2 * r3 * r4) <
          S5 * (q * q + q + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1) * (r4 + 1) →
        S5 * (q * q + q + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1) <
          2 * (M5 * q * q * r1 * r2 * r3) →
        ¬ 3 ∣ q * q + q + 1 →
        (q * q + q + 1) % 7 ≠ 0 → (q * q + q + 1) % 11 ≠ 0 →
        (q * q + q + 1) % 23 ≠ 0 → (q * q + q + 1) % 37 ≠ 0 →
        ¬ 3 ∣ r1 + 1 → ¬ 3 ∣ r2 + 1 → ¬ 3 ∣ r3 + 1 → ¬ 3 ∣ r4 + 1 →
        (r1 + 1) % 7 ≠ 0 → (r1 + 1) % 11 ≠ 0 → (r1 + 1) % 23 ≠ 0 → (r1 + 1) % 37 ≠ 0 →
        (r2 + 1) % 7 ≠ 0 → (r2 + 1) % 11 ≠ 0 → (r2 + 1) % 23 ≠ 0 → (r2 + 1) % 37 ≠ 0 →
        (r3 + 1) % 7 ≠ 0 → (r3 + 1) % 11 ≠ 0 → (r3 + 1) % 23 ≠ 0 → (r3 + 1) % 37 ≠ 0 →
        (r4 + 1) % 7 ≠ 0 → (r4 + 1) % 11 ≠ 0 → (r4 + 1) % 23 ≠ 0 → (r4 + 1) % 37 ≠ 0 →
        False
  | 0, _, hok => by simp [checkOneSqLoop] at hok
  | fuel + 1, q0, hok => by
    intro hq0_mod q r1 r2 r3 r4 hq hr1 hr2 hr3 hr4 hq83 hr1_83 hr1_lt hr2_83 hr2_lt hr3_83 hr3_lt hr4_83
      hq0_le hr12 hr23 hr34 hlim heq hAb hdef9 h3_q h7_q h11_q h23_q h37_q
      h3_1 h3_2 h3_3 h3_4
      h7_1 h11_1 h23_1 h37_1 h7_2 h11_2 h23_2 h37_2 h7_3 h11_3 h23_3 h37_3 h7_4 h11_4 h23_4 h37_4
    have ho2 : Odd r2 := hr2.odd_of_ne_two (by omega)
    have ho3 : Odd r3 := hr3.odd_of_ne_two (by omega)
    have ho4 : Odd r4 := hr4.odd_of_ne_two (by omega)
    have hr2_89 : 89 ≤ r2 := p2_ge_89 hr2 ho2 (by omega)
    have hr3_97 : 97 ≤ r3 := p3_ge_97 hr3 ho3 (by omega)
    have hr4_101 : 101 ≤ r4 := p4_ge_101 hr4 ho4 (by omega)
    have hnot_lim : ¬ LIMIT ≤ M5 * q0 * q0 * 83 * 89 * 97 * 101 := by
      have h1 : M5 * q0 * q0 * 83 * 89 * 97 * 101 ≤ M5 * q * q * r1 * r2 * r3 * r4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul_left M5 hq0_le) hq0_le) hr1_83) hr2_89) hr3_97) hr4_101
      omega
    unfold checkOneSqLoop at hok
    dsimp only at hok
    rw [if_neg hnot_lim] at hok
    rw [Bool.and_eq_true] at hok
    rcases hok with ⟨hok_here, hok_next⟩
    by_cases hqq : q = q0
    · subst hqq
      have hskip_f : ((q * q + q + 1) % 7 == 0 || (q * q + q + 1) % 11 == 0 ||
          (q * q + q + 1) % 23 == 0 || (q * q + q + 1) % 37 == 0) = false := by
        simp [h7_q, h11_q, h23_q, h37_q]
      rw [hskip_f, if_neg (by decide)] at hok_here
      have hr1_mem : r1 ∈ P_d6 :=
        mem_P_d6 hr1 hr1_83 hr1_lt h3_1 h7_1 h11_1 h23_1 h37_1
      exact checkP2List_sound P_d6 P_d6_pairwise P_d6_pos
        hok_here hr1_mem (by omega) hr2 hr3 hr4 hr2_83 hr2_lt hr3_83 hr3_lt hr4_83 hr12 hr23 hr34
        hlim heq hAb hdef9 h3_2 h3_3 h3_4
        h7_2 h11_2 h23_2 h37_2 h7_3 h11_3 h23_3 h37_3 h7_4 h11_4 h23_4 h37_4
    · have hq_mod : q % 6 = 5 := mod6_eq_five_of_prime_sq hq (by omega) h3_q
      have hnext_le : q0 + 6 ≤ q := by omega
      have hnext_mod : (q0 + 6) % 6 = 5 := by omega
      exact checkOneSqLoop_sound fuel (q0 + 6) hok_next hnext_mod hq hr1 hr2 hr3 hr4
        hq83 hr1_83 hr1_lt hr2_83 hr2_lt hr3_83 hr3_lt hr4_83 hnext_le hr12 hr23 hr34
        hlim heq hAb hdef9 h3_q h7_q h11_q h23_q h37_q
        h3_1 h3_2 h3_3 h3_4
        h7_1 h11_1 h23_1 h37_1 h7_2 h11_2 h23_2 h37_2 h7_3 h11_3 h23_3 h37_3 h7_4 h11_4 h23_4 h37_4

private lemma checkTriple_sound
    {e11 e23 e37 p1 p2 p3 p4 p5 a1 a2 a3 a4 a5 n S : ℕ}
    (hokA1_in : checkTripleA1 e11 e23 e37 = true)
    (hok1Sq_in : checkTriple1Sq e11 e23 e37 = true)
    (hM5_ge : M5_3 ≤ 9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37)
    (h3_S5 : 3 ∣ 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 37 e37)
    (h9_ndS : ¬ 9 ∣ S) (h7_ndS : ¬ 7 ∣ S) (h11_ndS : ¬ 11 ∣ S) (h23_ndS : ¬ 23 ∣ S) (h37_ndS : ¬ 37 ∣ S)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp1_83 : 83 ≤ p1) (hp2_89 : 89 ≤ p2) (hp3_97 : 97 ≤ p3) (hp4_101 : 101 ≤ p4) (hp5_103 : 103 ≤ p5)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hsig_eq : S = 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 37 e37 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hS_eq : S = 2 * n + 6)
    (hAb : 2 * n < S)
    (hdef_no5 : 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 37 e37 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
    (hdef_no4 : 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 37 e37 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5 <
      2 * (9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p5 ^ a5)) : False := by
  set M5 := 9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37
  set S5 := 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 37 e37
  have hp2_83 : 83 ≤ p2 := by omega
  have hp3_83 : 83 ≤ p3 := by omega
  have hp4_83 : 83 ≤ p4 := by omega
  have hp5_83 : 83 ≤ p5 := by omega
  have hp13 : p1 + 2 ≤ p3 := by omega
  have hp24 : p2 + 2 ≤ p4 := by omega
  have hp35 : p3 + 2 ≤ p5 := by omega
  have hp1_pow : p1 ≤ p1 ^ a1 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha1) p1
  have hp2_pow : p2 ≤ p2 ^ a2 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha2) p2
  have hp3_pow : p3 ≤ p3 ^ a3 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha3) p3
  have hp4_pow : p4 ≤ p4 ^ a4 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha4) p4
  have hp5_pow : p5 ≤ p5 ^ a5 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha5) p5
  -- Upper bound p4 < 1334
  have hp4_lt_1334 : p4 < 1334 := by
    by_contra hge; push Not at hge
    have hbig : LIMIT ≤ M5_3 * 83 * 89 * 97 * 1334 * 1334 := by norm_num [LIMIT, M5_3]
    have hle : M5_3 * 83 * 89 * 97 * 1334 * 1334 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge
        (le_trans hp1_83 hp1_pow)) (le_trans hp2_89 hp2_pow)) (le_trans hp3_97 hp3_pow))
        (le_trans hge hp4_pow)) (le_trans (by omega : 1334 ≤ p5) hp5_pow)
    linarith only [hn_lt, hbig, hle]
  have hp3_lt_1334 : p3 < 1334 := by omega
  have hp2_lt_1334 : p2 < 1334 := by omega
  have hp1_lt_1334 : p1 < 1334 := by omega
  have htail_nd : ∀ {q : ℕ}, ¬ q ∣ S →
      ¬ q ∣ sigmaPE p1 a1 ∧ ¬ q ∣ sigmaPE p2 a2 ∧ ¬ q ∣ sigmaPE p3 a3 ∧ ¬ q ∣ sigmaPE p4 a4 ∧ ¬ q ∣ sigmaPE p5 a5 := by
    intro q hq
    exact ⟨fun h => hq (dvd_trans h ⟨S5 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by rw [hsig_eq]; ring⟩),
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
  have hm7 := htail_mod h7_ndS
  have hm11 := htail_mod h11_ndS
  have hm23 := htail_mod h23_ndS
  have hm37 := htail_mod h37_ndS
  have h3_tail_nd : ∀ {x : ℕ}, S5 * x ∣ S → ¬ 3 ∣ x := fun hxd =>
    not_dvd_rhs_of_mul_not_dvd h3_S5 (by simpa [show (3 : ℕ) * 3 = 9 by decide] using h9_ndS) hxd
  -- Size bounds kill a_i >= 3 and any two a_i >= 2
  have hbig2 : LIMIT ≤ M5 * P5_MIN * 83 * 83 := by
    have h0 : LIMIT ≤ M5_3 * P5_MIN * 83 * 83 := by norm_num [LIMIT, M5_3, P5_MIN]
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
      checkOneSqLoop M5 S5 20 83 = true := by
    intro hsum1
    have hlt83 : M5 * P5_MIN * 83 < LIMIT := by
      have hle : M5 * P5_MIN * 83 ≤ n := by
        simpa [hsum1, pow_one] using hpow_le_n
      exact lt_of_le_of_lt hle hn_lt
    unfold checkTriple1Sq at hok1Sq_in
    dsimp only at hok1Sq_in
    rw [if_neg (Nat.not_le.mpr hlt83)] at hok1Sq_in
    exact hok1Sq_in
  have h83_mod : 83 % 6 = 5 := by decide
  rcases hcases with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · -- Case (1, 1, 1, 1, 1)
    unfold checkTripleA1 at hokA1_in; dsimp only at hokA1_in
    simp only [sigmaPE, pow_one, one_mul] at hn_eq hsig_eq hdef_no5 hm7 hm11 hm23 hm37
    have h3_1 : ¬ 3 ∣ p1 + 1 := h3_tail_nd ⟨(p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩
    have h3_2 : ¬ 3 ∣ p2 + 1 := h3_tail_nd ⟨(p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩
    have h3_3 : ¬ 3 ∣ p3 + 1 := h3_tail_nd ⟨(p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩
    have h3_4 : ¬ 3 ∣ p4 + 1 := h3_tail_nd ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩
    have h3_5 : ¬ 3 ∣ p5 + 1 := h3_tail_nd ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩
    have hp1_mem : p1 ∈ P_d6 :=
      mem_P_d6 hp1 hp1_83 hp1_lt_1334 h3_1 hm7.1 hm11.1 hm23.1 hm37.1
    exact checkP1List_sound P_d6 P_d6_pairwise P_d6_pos
      hokA1_in hp1_mem hp2 hp3 hp4 hp5 hp2_83 hp2_lt_1334 hp3_83 hp3_lt_1334 hp4_83 hp4_lt_1334 hp5_83
      hp12 hp23 hp34 hp45
      (by rw [← hn_eq]; exact hn_lt) (by rw [← hsig_eq, hS_eq, hn_eq])
      (by rw [← hsig_eq, ← hn_eq]; exact hAb) hdef_no5 h3_2 h3_3 h3_4 h3_5
      hm7.2.1 hm11.2.1 hm23.2.1 hm37.2.1 hm7.2.2.1 hm11.2.2.1 hm23.2.2.1 hm37.2.2.1
      hm7.2.2.2.1 hm11.2.2.2.1 hm23.2.2.2.1 hm37.2.2.2.1
      hm7.2.2.2.2 hm11.2.2.2.2 hm23.2.2.2.2 hm37.2.2.2.2
  · -- Case (2, 1, 1, 1, 1): q = p1
    have hokSq := h1sq_active (by decide)
    simp only [sigmaPE, pow_one, pow_two, one_mul] at hn_eq hsig_eq hdef_no5 hm7 hm11 hm23 hm37
    have hqeq : (p1 + 1) * p1 + 1 = p1 * p1 + p1 + 1 := by ring
    rw [hqeq] at hsig_eq hdef_no5 hm7 hm11 hm23 hm37
    exact checkOneSqLoop_sound 20 83 hokSq h83_mod hp1 hp2 hp3 hp4 hp5
      hp1_83 hp2_83 hp2_lt_1334 hp3_83 hp3_lt_1334 hp4_83 hp4_lt_1334 hp5_83 hp1_83 hp23 hp34 hp45
      (by rw [show M5 * p1 * p1 * p2 * p3 * p4 * p5 = n by rw [hn_eq]; ring]; exact hn_lt)
      (by rw [← hsig_eq, hS_eq, hn_eq]; ring)
      (by rw [← hsig_eq, show M5 * p1 * p1 * p2 * p3 * p4 * p5 = n by rw [hn_eq]; ring]; exact hAb)
      (by rw [show M5 * p1 * p1 * p2 * p3 * p4 = M5 * (p1 * p1) * p2 * p3 * p4 by ring]; exact hdef_no5)
      (h3_tail_nd ⟨(p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      hm7.1 hm11.1 hm23.1 hm37.1
      (h3_tail_nd ⟨(p1 * p1 + p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (h3_tail_nd ⟨(p1 * p1 + p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (h3_tail_nd ⟨(p1 * p1 + p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (h3_tail_nd ⟨(p1 * p1 + p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩)
      hm7.2.1 hm11.2.1 hm23.2.1 hm37.2.1 hm7.2.2.1 hm11.2.2.1 hm23.2.2.1 hm37.2.2.1
      hm7.2.2.2.1 hm11.2.2.2.1 hm23.2.2.2.1 hm37.2.2.2.1
      hm7.2.2.2.2 hm11.2.2.2.2 hm23.2.2.2.2 hm37.2.2.2.2
  · -- Case (1, 2, 1, 1, 1): q = p2
    have hokSq := h1sq_active (by decide)
    simp only [sigmaPE, pow_one, pow_two, one_mul] at hn_eq hsig_eq hdef_no5 hm7 hm11 hm23 hm37
    have hqeq : (p2 + 1) * p2 + 1 = p2 * p2 + p2 + 1 := by ring
    rw [hqeq] at hsig_eq hdef_no5 hm7 hm11 hm23 hm37
    exact checkOneSqLoop_sound 20 83 hokSq h83_mod hp2 hp1 hp3 hp4 hp5
      hp2_83 hp1_83 hp1_lt_1334 hp3_83 hp3_lt_1334 hp4_83 hp4_lt_1334 hp5_83 hp2_83 hp13 hp34 hp45
      (by rw [show M5 * p2 * p2 * p1 * p3 * p4 * p5 = n by rw [hn_eq]; ring]; exact hn_lt)
      (by calc S5 * (p2 * p2 + p2 + 1) * (p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) = S := by rw [hsig_eq]; ring
            _ = 2 * n + 6 := hS_eq
            _ = 2 * (M5 * p2 * p2 * p1 * p3 * p4 * p5) + 6 := by rw [hn_eq]; ring)
      (by rw [show S5 * (p2 * p2 + p2 + 1) * (p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) = S by rw [hsig_eq]; ring,
            show M5 * p2 * p2 * p1 * p3 * p4 * p5 = n by rw [hn_eq]; ring]; exact hAb)
      (by rw [show S5 * (p2 * p2 + p2 + 1) * (p1 + 1) * (p3 + 1) * (p4 + 1) =
              S5 * (p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1) * (p4 + 1) by ring,
            show M5 * p2 * p2 * p1 * p3 * p4 = M5 * p1 * (p2 * p2) * p3 * p4 by ring]; exact hdef_no5)
      (h3_tail_nd ⟨(p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      hm7.2.1 hm11.2.1 hm23.2.1 hm37.2.1
      (h3_tail_nd ⟨(p2 * p2 + p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (h3_tail_nd ⟨(p1 + 1) * (p2 * p2 + p2 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (h3_tail_nd ⟨(p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (h3_tail_nd ⟨(p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩)
      hm7.1 hm11.1 hm23.1 hm37.1 hm7.2.2.1 hm11.2.2.1 hm23.2.2.1 hm37.2.2.1
      hm7.2.2.2.1 hm11.2.2.2.1 hm23.2.2.2.1 hm37.2.2.2.1
      hm7.2.2.2.2 hm11.2.2.2.2 hm23.2.2.2.2 hm37.2.2.2.2
  · -- Case (1, 1, 2, 1, 1): q = p3
    have hokSq := h1sq_active (by decide)
    simp only [sigmaPE, pow_one, pow_two, one_mul] at hn_eq hsig_eq hdef_no5 hm7 hm11 hm23 hm37
    have hqeq : (p3 + 1) * p3 + 1 = p3 * p3 + p3 + 1 := by ring
    rw [hqeq] at hsig_eq hdef_no5 hm7 hm11 hm23 hm37
    exact checkOneSqLoop_sound 20 83 hokSq h83_mod hp3 hp1 hp2 hp4 hp5
      hp3_83 hp1_83 hp1_lt_1334 hp2_83 hp2_lt_1334 hp4_83 hp4_lt_1334 hp5_83 hp3_83 hp12 hp24 hp45
      (by rw [show M5 * p3 * p3 * p1 * p2 * p4 * p5 = n by rw [hn_eq]; ring]; exact hn_lt)
      (by calc S5 * (p3 * p3 + p3 + 1) * (p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1) = S := by rw [hsig_eq]; ring
            _ = 2 * n + 6 := hS_eq
            _ = 2 * (M5 * p3 * p3 * p1 * p2 * p4 * p5) + 6 := by rw [hn_eq]; ring)
      (by rw [show S5 * (p3 * p3 + p3 + 1) * (p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1) = S by rw [hsig_eq]; ring,
            show M5 * p3 * p3 * p1 * p2 * p4 * p5 = n by rw [hn_eq]; ring]; exact hAb)
      (by rw [show S5 * (p3 * p3 + p3 + 1) * (p1 + 1) * (p2 + 1) * (p4 + 1) =
              S5 * (p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) * (p4 + 1) by ring,
            show M5 * p3 * p3 * p1 * p2 * p4 = M5 * p1 * p2 * (p3 * p3) * p4 by ring]; exact hdef_no5)
      (h3_tail_nd ⟨(p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      hm7.2.2.1 hm11.2.2.1 hm23.2.2.1 hm37.2.2.1
      (h3_tail_nd ⟨(p2 + 1) * (p3 * p3 + p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (h3_tail_nd ⟨(p1 + 1) * (p3 * p3 + p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (h3_tail_nd ⟨(p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (h3_tail_nd ⟨(p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩)
      hm7.1 hm11.1 hm23.1 hm37.1 hm7.2.1 hm11.2.1 hm23.2.1 hm37.2.1
      hm7.2.2.2.1 hm11.2.2.2.1 hm23.2.2.2.1 hm37.2.2.2.1
      hm7.2.2.2.2 hm11.2.2.2.2 hm23.2.2.2.2 hm37.2.2.2.2
  · -- Case (1, 1, 1, 2, 1): q = p4
    have hokSq := h1sq_active (by decide)
    simp only [sigmaPE, pow_one, pow_two, one_mul] at hn_eq hsig_eq hdef_no5 hm7 hm11 hm23 hm37
    have hqeq : (p4 + 1) * p4 + 1 = p4 * p4 + p4 + 1 := by ring
    rw [hqeq] at hsig_eq hdef_no5 hm7 hm11 hm23 hm37
    exact checkOneSqLoop_sound 20 83 hokSq h83_mod hp4 hp1 hp2 hp3 hp5
      hp4_83 hp1_83 hp1_lt_1334 hp2_83 hp2_lt_1334 hp3_83 hp3_lt_1334 hp5_83 hp4_83 hp12 hp23 hp35
      (by rw [show M5 * p4 * p4 * p1 * p2 * p3 * p5 = n by rw [hn_eq]; ring]; exact hn_lt)
      (by calc S5 * (p4 * p4 + p4 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1) = S := by rw [hsig_eq]; ring
            _ = 2 * n + 6 := hS_eq
            _ = 2 * (M5 * p4 * p4 * p1 * p2 * p3 * p5) + 6 := by rw [hn_eq]; ring)
      (by rw [show S5 * (p4 * p4 + p4 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1) = S by rw [hsig_eq]; ring,
            show M5 * p4 * p4 * p1 * p2 * p3 * p5 = n by rw [hn_eq]; ring]; exact hAb)
      (by rw [show S5 * (p4 * p4 + p4 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) =
              S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 * p4 + p4 + 1) by ring,
            show M5 * p4 * p4 * p1 * p2 * p3 = M5 * p1 * p2 * p3 * (p4 * p4) by ring]; exact hdef_no5)
      (h3_tail_nd ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      hm7.2.2.2.1 hm11.2.2.2.1 hm23.2.2.2.1 hm37.2.2.2.1
      (h3_tail_nd ⟨(p2 + 1) * (p3 + 1) * (p4 * p4 + p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (h3_tail_nd ⟨(p1 + 1) * (p3 + 1) * (p4 * p4 + p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (h3_tail_nd ⟨(p1 + 1) * (p2 + 1) * (p4 * p4 + p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩)
      (h3_tail_nd ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 * p4 + p4 + 1), by rw [hsig_eq]; ring⟩)
      hm7.1 hm11.1 hm23.1 hm37.1 hm7.2.1 hm11.2.1 hm23.2.1 hm37.2.1
      hm7.2.2.1 hm11.2.2.1 hm23.2.2.1 hm37.2.2.1
      hm7.2.2.2.2 hm11.2.2.2.2 hm23.2.2.2.2 hm37.2.2.2.2
  · -- Case (1, 1, 1, 1, 2): q = p5 (uses hdef_no4)
    have hokSq := h1sq_active (by decide)
    simp only [sigmaPE, pow_one, pow_two, one_mul] at hn_eq hsig_eq hdef_no4 hm7 hm11 hm23 hm37
    have hqeq : (p5 + 1) * p5 + 1 = p5 * p5 + p5 + 1 := by ring
    rw [hqeq] at hsig_eq hdef_no4 hm7 hm11 hm23 hm37
    exact checkOneSqLoop_sound 20 83 hokSq h83_mod hp5 hp1 hp2 hp3 hp4
      hp5_83 hp1_83 hp1_lt_1334 hp2_83 hp2_lt_1334 hp3_83 hp3_lt_1334 hp4_83 hp5_83 hp12 hp23 hp34
      (by rw [show M5 * p5 * p5 * p1 * p2 * p3 * p4 = n by rw [hn_eq]; ring]; exact hn_lt)
      (by calc S5 * (p5 * p5 + p5 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = S := by rw [hsig_eq]; ring
            _ = 2 * n + 6 := hS_eq
            _ = 2 * (M5 * p5 * p5 * p1 * p2 * p3 * p4) + 6 := by rw [hn_eq]; ring)
      (by rw [show S5 * (p5 * p5 + p5 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) = S by rw [hsig_eq]; ring,
            show M5 * p5 * p5 * p1 * p2 * p3 * p4 = n by rw [hn_eq]; ring]; exact hAb)
      (by rw [show S5 * (p5 * p5 + p5 + 1) * (p1 + 1) * (p2 + 1) * (p3 + 1) =
              S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 * p5 + p5 + 1) by ring,
            show M5 * p5 * p5 * p1 * p2 * p3 = M5 * p1 * p2 * p3 * (p5 * p5) by ring]; exact hdef_no4)
      (h3_tail_nd ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩)
      hm7.2.2.2.2 hm11.2.2.2.2 hm23.2.2.2.2 hm37.2.2.2.2
      (h3_tail_nd ⟨(p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 * p5 + p5 + 1), by rw [hsig_eq]; ring⟩)
      (h3_tail_nd ⟨(p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 * p5 + p5 + 1), by rw [hsig_eq]; ring⟩)
      (h3_tail_nd ⟨(p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 * p5 + p5 + 1), by rw [hsig_eq]; ring⟩)
      (h3_tail_nd ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 * p5 + p5 + 1), by rw [hsig_eq]; ring⟩)
      hm7.1 hm11.1 hm23.1 hm37.1 hm7.2.1 hm11.2.1 hm23.2.1 hm37.2.1
      hm7.2.2.1 hm11.2.2.1 hm23.2.2.1 hm37.2.2.1
      hm7.2.2.2.1 hm11.2.2.2.1 hm23.2.2.2.1 hm37.2.2.2.1

private lemma core_contradiction
    {e11 e23 e37 p1 p2 p3 p4 p5 a1 a2 a3 a4 a5 n S : ℕ}
    (he11 : 1 ≤ e11) (he23 : 1 ≤ e23) (he37 : 1 ≤ e37)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3) (ho4 : Odd p4) (ho5 : Odd p5)
    (hp1_81 : 81 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hsig_eq : S = 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 37 e37 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hS_eq : ∑ d ∈ n.divisors, d = S)
    (hweird : n.Weird)
    (hdef_no5 : 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 37 e37 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
    (hdef_no4 : 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 37 e37 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5 <
      2 * (9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p5 ^ a5)) : False := by
  have hp1_83 : 83 ≤ p1 := p1_ge_83 hp1 ho1 hp1_81
  have hp2_89 : 89 ≤ p2 := p2_ge_89 hp2 ho2 (by omega)
  have hp3_97 : 97 ≤ p3 := p3_ge_97 hp3 ho3 (by omega)
  have hp4_101 : 101 ≤ p4 := p4_ge_101 hp4 ho4 (by omega)
  have hp5_103 : 103 ≤ p5 := by omega
  have hΔ := delta_eq_2_or_6 he11 he23 he37 hp1 hp2 hp3 hp4 hp5 ho1 ho2 ho3 ho4 ho5
    hp1_83 hp2_89 hp3_97 hp4_101 hp5_103 hp12 hp23 hp34 hp45 ha1 ha2 ha3 ha4 ha5
    hn_lt hn_eq hsig_eq hS_eq hweird hdef_no5
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
      (by decide) (by decide)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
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
  have hM5_P5_le : 9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 * P5_MIN ≤ n := by
    rw [hn_eq]
    calc 9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 * P5_MIN
        ≤ 9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) :=
          Nat.mul_le_mul_left _ htail_ge
      _ = 9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by ring
  have hM5_P5_lt : 9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 * P5_MIN < LIMIT := lt_of_le_of_lt hM5_P5_le hn_lt
  have he11_le : e11 ≤ 6 := by
    by_contra h; push Not at h
    have hle : 9 * 7 * 11 ^ 7 * 23 * 37 * P5_MIN ≤ n := by
      have h11 := Nat.pow_le_pow_right (by decide : 1 ≤ 11) h
      have h23 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he23) 23
      have h37 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he37) 37
      exact le_trans (Nat.mul_le_mul_right P5_MIN (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (9 * 7) h11) h23) h37)) hM5_P5_le
    have hbig : LIMIT ≤ 9 * 7 * 11 ^ 7 * 23 * 37 * P5_MIN := by norm_num [LIMIT, P5_MIN]
    linarith only [hn_lt, hle, hbig]
  have he23_le : e23 ≤ 4 := by
    by_contra h; push Not at h
    have hle : 9 * 7 * 11 * 23 ^ 5 * 37 * P5_MIN ≤ n := by
      have h11 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he11) 11
      have h23 := Nat.pow_le_pow_right (by decide : 1 ≤ 23) h
      have h37 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he37) 37
      exact le_trans (Nat.mul_le_mul_right P5_MIN (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (9 * 7) h11) h23) h37)) hM5_P5_le
    have hbig : LIMIT ≤ 9 * 7 * 11 * 23 ^ 5 * 37 * P5_MIN := by norm_num [LIMIT, P5_MIN]
    linarith only [hn_lt, hle, hbig]
  have he37_le : e37 ≤ 4 := by
    by_contra h; push Not at h
    have hle : 9 * 7 * 11 * 23 * 37 ^ 5 * P5_MIN ≤ n := by
      have h11 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he11) 11
      have h23 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he23) 23
      have h37 := Nat.pow_le_pow_right (by decide : 1 ≤ 37) h
      exact le_trans (Nat.mul_le_mul_right P5_MIN (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (9 * 7) h11) h23) h37)) hM5_P5_le
    have hbig : LIMIT ≤ 9 * 7 * 11 * 23 * 37 ^ 5 * P5_MIN := by norm_num [LIMIT, P5_MIN]
    linarith only [hn_lt, hle, hbig]
  -- Divisibility of n by 3, 9, 7, 11, 23, 37
  have h3_dvd_n : 3 ∣ n :=
    ⟨3 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by rw [hn_eq]; ring⟩
  have h9_dvd_n : 9 ∣ n :=
    ⟨7 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by rw [hn_eq]; ring⟩
  have h7_dvd_n : 7 ∣ n :=
    ⟨9 * 11 ^ e11 * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by rw [hn_eq]; ring⟩
  have h11_dvd_n : 11 ∣ n := by
    refine ⟨9 * 7 * 11 ^ (e11 - 1) * 23 ^ e23 * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    have hpow : 11 ^ e11 = 11 * 11 ^ (e11 - 1) := by
      calc 11 ^ e11 = 11 ^ 1 * 11 ^ (e11 - 1) := by rw [← pow_add, Nat.add_sub_of_le he11]
        _ = 11 * 11 ^ (e11 - 1) := by ring
    rw [hn_eq, hpow]; ring
  have h23_dvd_n : 23 ∣ n := by
    refine ⟨9 * 7 * 11 ^ e11 * 23 ^ (e23 - 1) * 37 ^ e37 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    have hpow : 23 ^ e23 = 23 * 23 ^ (e23 - 1) := by
      calc 23 ^ e23 = 23 ^ 1 * 23 ^ (e23 - 1) := by rw [← pow_add, Nat.add_sub_of_le he23]
        _ = 23 * 23 ^ (e23 - 1) := by ring
    rw [hn_eq, hpow]; ring
  have h37_dvd_n : 37 ∣ n := by
    refine ⟨9 * 7 * 11 ^ e11 * 23 ^ e23 * 37 ^ (e37 - 1) * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    have hpow : 37 ^ e37 = 37 * 37 ^ (e37 - 1) := by
      calc 37 ^ e37 = 37 ^ 1 * 37 ^ (e37 - 1) := by rw [← pow_add, Nat.add_sub_of_le he37]
        _ = 37 * 37 ^ (e37 - 1) := by ring
    rw [hn_eq, hpow]; ring
  have hndS_all : ¬ 7 ∣ S ∧ ¬ 9 ∣ S ∧ ¬ 11 ∣ S ∧ ¬ 23 ∣ S ∧ ¬ 37 ∣ S := by
    rcases hΔ with h2 | h6
    · have hS2 := eq_add_of_sub_eq_of_lt hAb h2
      exact ⟨not_dvd_S_of_eq h7_dvd_n hS2 (by decide), not_dvd_S_of_eq h9_dvd_n hS2 (by decide),
             not_dvd_S_of_eq h11_dvd_n hS2 (by decide), not_dvd_S_of_eq h23_dvd_n hS2 (by decide),
             not_dvd_S_of_eq h37_dvd_n hS2 (by decide)⟩
    · have hS6 := eq_add_of_sub_eq_of_lt hAb h6
      exact ⟨not_dvd_S_of_eq h7_dvd_n hS6 (by decide), not_dvd_S_of_eq h9_dvd_n hS6 (by decide),
             not_dvd_S_of_eq h11_dvd_n hS6 (by decide), not_dvd_S_of_eq h23_dvd_n hS6 (by decide),
             not_dvd_S_of_eq h37_dvd_n hS6 (by decide)⟩
  rcases hndS_all with ⟨h7_ndS, h9_ndS, h11_ndS, h23_ndS, h37_ndS⟩
  set S5 := 13 * 8 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 37 e37
  have hS5_dvd_S : S5 ∣ S :=
    ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by rw [hsig_eq]; ring⟩
  -- Only three (e11, e23, e37) triples survive
  have htriples : (e11 = 4 ∧ e23 = 1 ∧ e37 = 1) ∨
      (e11 = 1 ∧ e23 = 4 ∧ e37 = 1) ∨ (e11 = 6 ∧ e23 = 1 ∧ e37 = 1) := by
    have hall := all_prefix_valid
    unfold checkAllPrefixValid at hall
    rw [List.all_eq_true] at hall
    have h1 := hall e11 (mem_1_6 he11 he11_le)
    rw [List.all_eq_true] at h1
    have h2 := h1 e23 (mem_1_4 he23 he23_le)
    rw [List.all_eq_true] at h2
    have h3 := h2 e37 (mem_1_4 he37 he37_le)
    unfold checkPrefixValid at h3
    dsimp only at h3
    rw [if_neg (Nat.not_le.mpr hM5_P5_lt)] at h3
    have hmod_f : (S5 % 7 == 0 || S5 % 9 == 0 || S5 % 11 == 0 || S5 % 23 == 0 || S5 % 37 == 0) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨⟨⟨⟨fun hm => h7_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hS5_dvd_S),
        fun hm => h9_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hS5_dvd_S)⟩,
        fun hm => h11_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hS5_dvd_S)⟩,
        fun hm => h23_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hS5_dvd_S)⟩,
        fun hm => h37_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hS5_dvd_S)⟩
    rw [if_neg (by rw [hmod_f]; decide)] at h3
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h3
    rcases h3 with (⟨⟨h11, h23⟩, h37⟩ | ⟨⟨h11, h23⟩, h37⟩) | ⟨⟨h11, h23⟩, h37⟩
    · exact Or.inl ⟨h11, h23, h37⟩
    · exact Or.inr (Or.inl ⟨h11, h23, h37⟩)
    · exact Or.inr (Or.inr ⟨h11, h23, h37⟩)
  -- In all three triples, 3 | S5, killing Delta = 2 immediately
  have h3_S5 : 3 ∣ S5 := by
    rcases htriples with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (dsimp only [S5]; decide)
  have hΔ6 : S = 2 * n + 6 := by
    rcases hΔ with h2 | h6
    · exfalso
      have h3_ndS : ¬ 3 ∣ S := not_dvd_S_of_eq h3_dvd_n (eq_add_of_sub_eq_of_lt hAb h2) (by decide)
      exact h3_ndS (dvd_trans h3_S5 hS5_dvd_S)
    · exact eq_add_of_sub_eq_of_lt hAb h6
  rcases htriples with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact checkTriple_sound ok_4_1_1_a1 ok_4_1_1_1sq (by norm_num [M5_3]) h3_S5
      h9_ndS h7_ndS h11_ndS h23_ndS h37_ndS hp1 hp2 hp3 hp4 hp5
      hp1_83 hp2_89 hp3_97 hp4_101 hp5_103 hp12 hp23 hp34 hp45 ha1 ha2 ha3 ha4 ha5
      hn_lt hn_eq hsig_eq hΔ6 hAb hdef_no5 hdef_no4
  · exact checkTriple_sound ok_1_4_1_a1 ok_1_4_1_1sq (by norm_num [M5_3]) h3_S5
      h9_ndS h7_ndS h11_ndS h23_ndS h37_ndS hp1 hp2 hp3 hp4 hp5
      hp1_83 hp2_89 hp3_97 hp4_101 hp5_103 hp12 hp23 hp34 hp45 ha1 ha2 ha3 ha4 ha5
      hn_lt hn_eq hsig_eq hΔ6 hAb hdef_no5 hdef_no4
  · exact checkTriple_sound ok_6_1_1_a1 ok_6_1_1_1sq (by norm_num [M5_3]) h3_S5
      h9_ndS h7_ndS h11_ndS h23_ndS h37_ndS hp1 hp2 hp3 hp4 hp5
      hp1_83 hp2_89 hp3_97 hp4_101 hp5_103 hp12 hp23 hp34 hp45 ha1 ha2 ha3 ha4 ha5
      hn_lt hn_eq hsig_eq hΔ6 hAb hdef_no5 hdef_no4

/- ### Part 6: Top-level bridge to the exact registered H4 declaration -/

private lemma h4_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
    rcases hs0 with ⟨_, rfl, _, he0eq⟩
    rcases hs1 with ⟨_, rfl, _, he1eq⟩
    rcases hs2 with ⟨_, rfl, he2, _⟩
    rcases hs3 with ⟨_, rfl, he3, _⟩
    rcases hs4 with ⟨_, rfl, he4, _⟩
    have he0 : e0 = 2 := (he0eq rfl).symm
    have he1 : e1 = 1 := (he1eq rfl).symm
    subst he0; subst he1
    rcases hys with ⟨hp1_81, _, hp1_p, ho1, ha1, hp12, _, hp2_p, ho2, ha2,
      hp23, _, hp3_p, ho3, ha3, hp34, _, hp4_p, ho4, ha4, hp45, _, hp5_p, ho5, ha5, _⟩
    set n := (([(3, 2), (7, 1), (11, e2), (23, e3), (37, e4)] ++
      [(p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5)]).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
    have hn_eq : n = 9 * 7 * 11 ^ e2 * 23 ^ e3 * 37 ^ e4 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring
    have hS_eq : ∑ d ∈ n.divisors, d =
        13 * 8 * sigmaPE 11 e2 * sigmaPE 23 e3 * sigmaPE 37 e4 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
      dsimp only [n]
      rw [sum_divisors_pair_list _ hpw hallp]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, sigmaPE]; ring
    -- Deficiency of M_no5 = n / p5^a5
    have hdef_no5 : 13 * 8 * sigmaPE 11 e2 * sigmaPE 23 e3 * sigmaPE 37 e4 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
        2 * (9 * 7 * 11 ^ e2 * 23 ^ e3 * 37 ^ e4 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
      let L9 : List (ℕ × ℕ) := [(3, 2), (7, 1), (11, e2), (23, e3), (37, e4),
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
      have hm9_eq : m9 = 9 * 7 * 11 ^ e2 * 23 ^ e3 * 37 ^ e4 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        dsimp only [m9, L9]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
      have hm9_pos : 0 < m9 := by
        rw [hm9_eq]
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
          (by decide) (by decide)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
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
          13 * 8 * sigmaPE 11 e2 * sigmaPE 23 e3 * sigmaPE 37 e4 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
        rw [sum_divisors_pair_list L9 hL9_pw hL9_p]
        dsimp only [L9]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]; ring
      rw [← hm9_eq, ← hsig9]; omega
    -- Deficiency of M_no4 = n / p4^a4
    have hdef_no4 : 13 * 8 * sigmaPE 11 e2 * sigmaPE 23 e3 * sigmaPE 37 e4 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5 <
        2 * (9 * 7 * 11 ^ e2 * 23 ^ e3 * 37 ^ e4 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p5 ^ a5) := by
      let L9b : List (ℕ × ℕ) := [(3, 2), (7, 1), (11, e2), (23, e3), (37, e4),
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
      have hm9b_eq : m9b = 9 * 7 * 11 ^ e2 * 23 ^ e3 * 37 ^ e4 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p5 ^ a5 := by
        dsimp only [m9b, L9b]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
      have hm9b_pos : 0 < m9b := by
        rw [hm9b_eq]
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
          (by decide) (by decide)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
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
          13 * 8 * sigmaPE 11 e2 * sigmaPE 23 e3 * sigmaPE 37 e4 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5 := by
        rw [sum_divisors_pair_list L9b hL9b_pw hL9b_p]
        dsimp only [L9b]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]; ring
      rw [← hm9b_eq, ← hsig9b]; omega
    exact core_contradiction he2 he3 he4 hp1_p hp2_p hp3_p hp4_p hp5_p ho1 ho2 ho3 ho4 ho5
      hp1_81 hp12 hp23 hp34 hp45 ha1 ha2 ha3 ha4 ha5 hn_lt hn_eq rfl hS_eq hweird hdef_no5 hdef_no4
  · simp at hlen

end Erdos470TenPrimeCut81_9_7H4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H4 :=
  Erdos470TenPrimeCut81_9_7H4.h4_proof
