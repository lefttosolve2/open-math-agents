import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-!
Proof of H2 for Erdos problem 470 (odd weird numbers below 10^21):
  closes [(3, 3, true), (7, 1, true), (13, 1, false), (29, 1, false), (31, 1, false)] 83 5 (10 ^ 21)

Attribution:
- Mathematical background: Erdos problem 470 on odd weird numbers; computational search strategy
  of Wenjie Fang (There is no odd weird number below 10^21, arXiv:2207.12906).
- Defining reduction: R_Erdos470_..._R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.
- Formalization: self-contained Lean 4 proof adapting the proper-divisor interval-lifting,
  residue-lifting, and kernel-certified small-excess search framework from earlier checked
  bdolan02 Erdos 470 proofs.

Proof outline:
1. Composite exclusions yield 83 <= p1, 89 <= p2, 97 <= p3, 101 <= p4, 103 <= p5.
   Proper-divisor deficiency of M9 = n / p5^a5 gives 51 * Delta < n where Delta = sigma(n) - 2 * n.
2. Proper divisors of 2457 = 3^3 * 7 * 13 cover [7, 14] and [19, 2004].
   A residue lift across 13^(e13 - 1) (using divisors of 189 = 27 * 7) followed by prime-power
   lifts across 29^e29, 31^e31, and p1^a1, ..., p5^a5 unconditionally cover [19, U] with
   2457 * U = 2004 * n > 2457 * Delta, eliminating every Delta >= 19.
3. Since 4 | 40 * 8 divides sigma(n) and n is odd, Delta = 2 (mod 4). Direct coverage of
   [7, 14] on 2457 eliminates Delta = 10 and Delta = 14, leaving Delta in {2, 6, 18}.
4. Because 7 | n and 7 does not divide Delta in {2, 6, 18}, 7 does not divide sigma(n),
   which excludes e13 = 1 (as sigma(13) = 14). With 2 <= e13, size bounds below 10^21 enforce
   e13 <= 5, e29 <= 4, e31 <= 4, and (a1 - 1) + ... + (a5 - 1) < 2 (at most one tail prime
   has exponent 2, and only when M5 * P5_MIN * 83 < 10^21).
5. Six kernel-verified shards exhaustively eliminate all remaining prefix exponents and
   5-tail prime tuples (both all-unit and single-square tail patterns) via modular,
   deficiency, and exact last-prime divisibility checks.
-/

namespace Erdos470TenPrimeCut83FiveTailH2

private def LIMIT : ℕ := 10 ^ 21
private def P5_MIN : ℕ := 83 * 89 * 97 * 101 * 103
private def M5_0 : ℕ := 27 * 7 * 13 * 29 * 31
private def M5_13SQ : ℕ := 27 * 7 * 13 ^ 2 * 29 * 31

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

private lemma mod6_eq_one_of_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) (h3 : ¬ 3 ∣ p + 1) :
    p % 6 = 1 := by
  have h2 : p % 2 ≠ 0 := prime_mod_ne_zero_of_lt hp (by decide) (by omega)
  have h3p : p % 3 ≠ 0 := prime_mod_ne_zero_of_lt hp (by decide) hp3
  have h3' : (p + 1) % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have hdiv : 6 * (p / 6) + p % 6 = p := Nat.div_add_mod p 6
  have hr : p % 6 < 6 := Nat.mod_lt p (by decide)
  generalize p % 6 = r at hdiv hr ⊢
  interval_cases r <;> omega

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

private lemma add_step_le_of_lt_mod {step x y : ℕ} (_hstep : 0 < step)
    (hx : x % step = 1) (hy : y % step = 1) (hlt : x < y) : x + step ≤ y := by
  have hdx : step * (x / step) + x % step = x := Nat.div_add_mod x step
  have hdy : step * (y / step) + y % step = y := Nat.div_add_mod y step
  have hq : x / step < y / step := by
    by_contra hge; push Not at hge
    have : step * (y / step) ≤ step * (x / step) := Nat.mul_le_mul_left step hge
    omega
  have h1 : step * (x / step + 1) ≤ step * (y / step) := Nat.mul_le_mul_left step hq
  have h2 : step * (x / step + 1) = step * (x / step) + step := by ring
  omega

private lemma add_6_le_of_lt_mod5 {x y : ℕ} (hx : x % 6 = 5) (hy : y % 6 = 5) (hlt : x < y) :
    x + 6 ≤ y := by omega

private lemma ge_85_of_83_mod1 {p : ℕ} (h1 : 83 ≤ p) (h2 : p % 6 = 1) : 85 ≤ p := by omega

private lemma eq_add_of_sub_eq_of_lt {a b c : ℕ} (hlt : b < a) (h : a - b = c) : a = b + c := by omega

private lemma delta_of_mod4_lt19_no14 {n S k4 kn : ℕ}
    (hAb : 2 * n < S) (hlt19 : S - 2 * n < 19)
    (hk4 : S = 4 * k4) (hkn : n = 2 * kn + 1)
    (hnot : ¬ (7 ≤ S - 2 * n ∧ S - 2 * n ≤ 14)) :
    S - 2 * n = 2 ∨ S - 2 * n = 6 ∨ S - 2 * n = 18 := by omega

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

private lemma mem_1_5 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 5) :
    e ∈ ([1, 2, 3, 4, 5] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

private lemma mem_1_4 {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 4) :
    e ∈ ([1, 2, 3, 4] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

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

/- ### Part 2: Proper-divisor interval coverage on 2457 = 27 * 7 * 13 and lifting -/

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

private lemma cover_mul_res {q B_base Rmax m U : ℕ} (f : ℕ → Finset ℕ)
    (hq : 0 < q) (hm : 0 < m) (hB : B_base ∣ m) (hU : 19 * q + Rmax ≤ U)
    (hspec : ∀ r < q,
      (∀ d ∈ f r, d ∣ B_base ∧ d < B_base ∧ ¬ q ∣ d) ∧
      (∑ d ∈ f r, d) ≤ Rmax ∧ (∑ d ∈ f r, d) % q = r)
    (hcov : ∀ t, 19 ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ t, 19 ≤ t → t ≤ U * q → ∃ T ⊆ (m * q).properDivisors, ∑ d ∈ T, d = t := by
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
    have hb_lo : 19 ≤ b := by
      have : 19 * q ≤ q * b := by omega
      exact Nat.le_of_mul_le_mul_left (by linarith only [this]) hq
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

private lemma cover_mul_res_pow {q B_base Rmax m U : ℕ} (f : ℕ → Finset ℕ)
    (hq : 0 < q) (hm : 0 < m) (hB : B_base ∣ m) (hU : 19 * q + Rmax ≤ U)
    (hspec : ∀ r < q,
      (∀ d ∈ f r, d ∣ B_base ∧ d < B_base ∧ ¬ q ∣ d) ∧
      (∑ d ∈ f r, d) ≤ Rmax ∧ (∑ d ∈ f r, d) % q = r)
    (hcov : ∀ t, 19 ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∀ t, 19 ≤ t → t ≤ U * q ^ k → ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t
  | 0 => by simpa using hcov
  | k + 1 => by
    have ih := cover_mul_res_pow f hq hm hB hU hspec hcov k
    have hmk_pos : 0 < m * q ^ k := Nat.mul_pos hm (pow_pos hq k)
    have hB_mk : B_base ∣ m * q ^ k := dvd_mul_of_dvd_left hB _
    have hUk : 19 * q + Rmax ≤ U * q ^ k :=
      le_trans hU (Nat.le_mul_of_pos_right U (pow_pos hq k))
    have hstep := cover_mul_res f hq hmk_pos hB_mk hUk hspec ih
    intro t ht1 ht2
    have hmul_m : m * q ^ k * q = m * q ^ (k + 1) := by rw [pow_succ]; ring
    have hmul_U : U * q ^ k * q = U * q ^ (k + 1) := by rw [pow_succ]; ring
    rw [← hmul_m]
    exact hstep t ht1 (by rw [hmul_U]; exact ht2)

private def divList2457Prop : List ℕ :=
  [819, 351, 273, 189, 117, 91, 63, 39, 27, 21, 13, 9, 7, 3, 1]

private lemma divList2457Prop_nodup : divList2457Prop.Nodup := by decide
private lemma divList2457Prop_sub : ∀ d ∈ divList2457Prop, d ∣ 2457 ∧ d < 2457 := by decide
private lemma cov_7_14 : coversInterval divList2457Prop 7 14 = true := by decide +kernel
private lemma cov_19_2004 : coversInterval divList2457Prop 19 2004 = true := by decide +kernel

private lemma cover_2457_7_14 :
    ∀ t, 7 ≤ t → t ≤ 14 → ∃ T ⊆ (2457 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  obtain ⟨T, hTsub, hTsum⟩ := finset_cover_of_coversInterval divList2457Prop_nodup cov_7_14 t ht1 ht2
  refine ⟨T, fun d hd => ?_, hTsum⟩
  exact Nat.mem_properDivisors.mpr (divList2457Prop_sub d (List.mem_toFinset.mp (hTsub hd)))

private lemma cover_2457_19_2004 :
    ∀ t, 19 ≤ t → t ≤ 2004 → ∃ T ⊆ (2457 : ℕ).properDivisors, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  obtain ⟨T, hTsub, hTsum⟩ := finset_cover_of_coversInterval divList2457Prop_nodup cov_19_2004 t ht1 ht2
  refine ⟨T, fun d hd => ?_, hTsum⟩
  exact Nat.mem_properDivisors.mpr (divList2457Prop_sub d (List.mem_toFinset.mp (hTsub hd)))

private def res13F : ℕ → Finset ℕ
  | 0 => ∅ | 1 => {1} | 2 => {7, 21} | 3 => {3} | 4 => {1, 3}
  | 5 => {3, 7, 21} | 6 => {3, 7, 9} | 7 => {7} | 8 => {1, 7}
  | 9 => {9} | 10 => {3, 7} | 11 => {1, 3, 7} | _ => {3, 9}

private lemma res13F_spec : ∀ r < 13,
    (∀ d ∈ res13F r, d ∣ 189 ∧ d < 189 ∧ ¬ 13 ∣ d) ∧
    (∑ d ∈ res13F r, d) ≤ 31 ∧ (∑ d ∈ res13F r, d) % 13 = r := by decide

/- ### Part 3: Unconditional elimination of Delta >= 19, 10, 14 and reduction to Delta in {2, 6, 18} -/

private lemma delta_eq_2_6_18
    {e13 e29 e31 p1 p2 p3 p4 p5 a1 a2 a3 a4 a5 n S : ℕ}
    (he13 : 1 ≤ e13) (he29 : 1 ≤ e29) (he31 : 1 ≤ e31)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3) (ho4 : Odd p4) (ho5 : Odd p5)
    (hp1_83 : 83 ≤ p1) (hp2_89 : 89 ≤ p2) (hp3_97 : 97 ≤ p3)
    (hp4_101 : 101 ≤ p4) (hp5_103 : 103 ≤ p5)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hsig_eq : S = 40 * 8 * sigmaPE 13 e13 * sigmaPE 29 e29 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hS_eq : ∑ d ∈ n.divisors, d = S)
    (hweird : n.Weird)
    (hdef9 : 40 * 8 * sigmaPE 13 e13 * sigmaPE 29 e29 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) :
    S - 2 * n = 2 ∨ S - 2 * n = 6 ∨ S - 2 * n = 18 := by
  have hM3_eq : 27 * 7 * 13 ^ e13 = 2457 * 13 ^ (e13 - 1) := by
    have h13s : 13 ^ e13 = 13 * 13 ^ (e13 - 1) := by
      calc 13 ^ e13 = 13 ^ 1 * 13 ^ (e13 - 1) := by rw [← pow_add, Nat.add_sub_of_le he13]
        _ = 13 * 13 ^ (e13 - 1) := by ring
    rw [h13s]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
      (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
      (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _)) (pow_pos hp3_p.pos _))
      (pow_pos hp4_p.pos _)) (pow_pos hp5_p.pos _)
  have hAb : 2 * n < S := by
    have h1 := hweird.1
    unfold Nat.Abundant at h1
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      have hh : ∑ d ∈ n.divisors, d = ∑ d ∈ insert n n.properDivisors, d := by
        rw [Nat.insert_self_properDivisors hn_pos.ne']
      rw [hh, Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  have h51Δ : 51 * (S - 2 * n) < n := by
    set M9 := 27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
    set S9 := 40 * 8 * sigmaPE 13 e13 * sigmaPE 29 e29 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
    have hsp5 : sigmaPE p5 a5 * 102 < p5 ^ a5 * 103 :=
      sigmaPE_lt_inf_ge p5 103 (by decide) hp5_103 a5
    have hS9_pos : 0 < S9 := by
      have hpos : ∀ p e, 0 < sigmaPE p e := fun p e => by
        cases e <;> simp [sigmaPE]
      exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
        (hpos 13 e13)) (hpos 29 e29)) (hpos 31 e31))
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
  have hM5_ge : M5_0 ≤ 27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (27 * 7)
      (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he13) 13))
      (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he29) 29))
      (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he31) 31)
    simpa [M5_0] using h1
  have hp1_pow : p1 ≤ p1 ^ a1 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha1) p1
  have hp2_pow : p2 ≤ p2 ^ a2 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha2) p2
  have hp3_pow : p3 ≤ p3 ^ a3 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha3) p3
  have hp4_pow : p4 ≤ p4 ^ a4 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha4) p4
  have hp5_pow : p5 ≤ p5 ^ a5 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp ha5) p5
  have hp_le_6260000 : ∀ q, M5_0 * 83 * 89 * 97 * 101 * q < LIMIT → q < 6260000 := by
    intro q hq; dsimp only [M5_0, LIMIT] at hq; omega
  have hp2_lt : p2 < 6260000 := by
    apply hp_le_6260000
    have hle : M5_0 * 83 * 89 * 97 * 101 * p2 ≤ n := by
      rw [hn_eq]
      have h1 := le_trans hp1_83 hp1_pow
      have h3 := le_trans hp3_97 hp3_pow
      have h4 := le_trans hp4_101 hp4_pow
      have h5 := le_trans (by omega : 89 ≤ p5) hp5_pow
      calc M5_0 * 83 * 89 * 97 * 101 * p2
          = M5_0 * 83 * p2 * 97 * 101 * 89 := by ring
        _ ≤ 27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge h1) hp2_pow) h3) h4) h5
    exact lt_of_le_of_lt hle hn_lt
  have hp3_lt : p3 < 6260000 := by
    apply hp_le_6260000
    have hle : M5_0 * 83 * 89 * 97 * 101 * p3 ≤ n := by
      rw [hn_eq]
      have h1 := le_trans hp1_83 hp1_pow
      have h2 := le_trans hp2_89 hp2_pow
      have h4 := le_trans hp4_101 hp4_pow
      have h5 := le_trans (by omega : 97 ≤ p5) hp5_pow
      calc M5_0 * 83 * 89 * 97 * 101 * p3
          = M5_0 * 83 * 89 * p3 * 101 * 97 := by ring
        _ ≤ 27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge h1) h2) hp3_pow) h4) h5
    exact lt_of_le_of_lt hle hn_lt
  have hp4_lt : p4 < 6260000 := by
    apply hp_le_6260000
    have hle : M5_0 * 83 * 89 * 97 * 101 * p4 ≤ n := by
      rw [hn_eq]
      have h1 := le_trans hp1_83 hp1_pow
      have h2 := le_trans hp2_89 hp2_pow
      have h3 := le_trans hp3_97 hp3_pow
      have h5 := le_trans (by omega : 101 ≤ p5) hp5_pow
      calc M5_0 * 83 * 89 * 97 * 101 * p4
          = M5_0 * 83 * 89 * 97 * p4 * 101 := by ring
        _ ≤ 27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge h1) h2) h3) hp4_pow) h5
    exact lt_of_le_of_lt hle hn_lt
  have hp5_lt : p5 < 6260000 := by
    apply hp_le_6260000
    have hle : M5_0 * 83 * 89 * 97 * 101 * p5 ≤ n := by
      rw [hn_eq]
      have h1 := le_trans hp1_83 hp1_pow
      have h2 := le_trans hp2_89 hp2_pow
      have h3 := le_trans hp3_97 hp3_pow
      have h4 := le_trans hp4_101 hp4_pow
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge h1) h2) h3) h4) hp5_pow
    exact lt_of_le_of_lt hle hn_lt
  have hp1_lt_1000 : p1 < 1000 := by
    by_contra hge; push Not at hge
    have h1 : 1000 ≤ p1 ^ a1 := le_trans hge hp1_pow
    have h2 : 1000 ≤ p2 ^ a2 := le_trans (by omega) hp2_pow
    have h3 : 1000 ≤ p3 ^ a3 := le_trans (by omega) hp3_pow
    have h4 : 1000 ≤ p4 ^ a4 := le_trans (by omega) hp4_pow
    have h5 : 1000 ≤ p5 ^ a5 := le_trans (by omega) hp5_pow
    have hle : M5_0 * 1000 * 1000 * 1000 * 1000 * 1000 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM5_ge h1) h2) h3) h4) h5
    have hbig : LIMIT ≤ M5_0 * 1000 * 1000 * 1000 * 1000 * 1000 := by norm_num [LIMIT, M5_0]
    linarith only [hn_lt, hle, hbig]
  -- Chain interval lifts from 2457 = 27 * 7 * 13 to n
  have hcov_m1 := cover_mul_res_pow res13F (by decide) (by decide : 0 < 2457)
    (by decide : 189 ∣ 2457) (by decide : 19 * 13 + 31 ≤ 2004) res13F_spec cover_2457_19_2004 (e13 - 1)
  set m1 := 2457 * 13 ^ (e13 - 1)
  set U1 := 2004 * 13 ^ (e13 - 1)
  have hm1_pos : 0 < m1 := mul_pos (by decide) (pow_pos (by decide) _)
  have hU1_ge : 2004 ≤ U1 := Nat.le_mul_of_pos_right 2004 (pow_pos (by decide) _)
  have hndvd29 : ¬ 29 ∣ m1 := by
    have hp29 : Nat.Prime 29 := by decide
    exact prime_not_dvd_mul hp29 (by decide : ¬ 29 ∣ 2457) (prime_not_dvd_pow_of_lt hp29 (by decide) (by decide))
  have hcov_m2 := cover_mul_prime_pow hm1_pos (by decide : 2 ≤ 29) he29 (by decide : 1 ≤ 19) hndvd29
    (by linarith only [hU1_ge] : 19 + 29 * 19 ≤ U1 + 1) hcov_m1
  set m2 := m1 * 29 ^ e29
  set U2 := U1 * 29 ^ e29
  have hm2_pos : 0 < m2 := mul_pos hm1_pos (pow_pos (by decide) _)
  have hU2_ge : 2004 * 29 ≤ U2 :=
    Nat.mul_le_mul hU1_ge (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he29) 29)
  have hndvd31 : ¬ 31 ∣ m2 := by
    have hp31 : Nat.Prime 31 := by decide
    exact prime_not_dvd_mul hp31
      (prime_not_dvd_mul hp31 (by decide : ¬ 31 ∣ 2457) (prime_not_dvd_pow_of_lt hp31 (by decide) (by decide)))
      (prime_not_dvd_pow_of_lt hp31 (by decide) (by decide))
  have hcov_m3 := cover_mul_prime_pow hm2_pos (by decide : 2 ≤ 31) he31 (by decide : 1 ≤ 19) hndvd31
    (by linarith only [hU2_ge] : 19 + 31 * 19 ≤ U2 + 1) hcov_m2
  set m3 := m2 * 31 ^ e31
  set U3 := U2 * 31 ^ e31
  have hm3_pos : 0 < m3 := mul_pos hm2_pos (pow_pos (by decide) _)
  have hU3_ge : 2004 * 29 * 31 ≤ U3 :=
    Nat.mul_le_mul hU2_ge (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he31) 31)
  have hndvd_pref : ∀ {q : ℕ}, q.Prime → 31 < q → ¬ q ∣ m3 := by
    intro q hq hq31
    have h2457 : ¬ q ∣ 2457 := by
      have hfac : (2457 : ℕ) = 3 ^ 3 * 7 * 13 := by norm_num
      rw [hfac]
      exact prime_not_dvd_mul hq (prime_not_dvd_mul hq
        (prime_not_dvd_pow_of_lt hq (by decide) (by omega))
        (by simpa [pow_one] using prime_not_dvd_pow_of_lt hq (by decide) (by omega) (e := 1)))
        (by simpa [pow_one] using prime_not_dvd_pow_of_lt hq (by decide) (by omega) (e := 1))
    exact prime_not_dvd_mul hq (prime_not_dvd_mul hq
      (prime_not_dvd_mul hq h2457 (prime_not_dvd_pow_of_lt hq (by decide) (by omega)))
      (prime_not_dvd_pow_of_lt hq (by decide) (by omega)))
      (prime_not_dvd_pow_of_lt hq (by decide) (by omega))
  have hcov_m4 := cover_mul_prime_pow hm3_pos (by omega : 2 ≤ p1) ha1 (by decide : 1 ≤ 19)
    (hndvd_pref hp1_p (by omega)) (by linarith only [hU3_ge, hp1_lt_1000] : 19 + p1 * 19 ≤ U3 + 1) hcov_m3
  set m4 := m3 * p1 ^ a1
  set U4 := U3 * p1 ^ a1
  have hm4_pos : 0 < m4 := mul_pos hm3_pos (pow_pos hp1_p.pos _)
  have hU4_ge : 2004 * 29 * 31 * 83 ≤ U4 :=
    Nat.mul_le_mul hU3_ge (le_trans hp1_83 hp1_pow)
  have hndvd_p2 : ¬ p2 ∣ m4 :=
    prime_not_dvd_mul hp2_p (hndvd_pref hp2_p (by omega)) (prime_not_dvd_pow_of_lt hp2_p hp1_p (by omega))
  have hcov_m5 := cover_mul_prime_pow hm4_pos (by omega : 2 ≤ p2) ha2 (by decide : 1 ≤ 19)
    hndvd_p2 (by linarith only [hU4_ge, hp2_lt] : 19 + p2 * 19 ≤ U4 + 1) hcov_m4
  set m5 := m4 * p2 ^ a2
  set U5 := U4 * p2 ^ a2
  have hm5_pos : 0 < m5 := mul_pos hm4_pos (pow_pos hp2_p.pos _)
  have hU5_ge : U4 ≤ U5 := Nat.le_mul_of_pos_right U4 (pow_pos hp2_p.pos _)
  have hndvd_p3 : ¬ p3 ∣ m5 :=
    prime_not_dvd_mul hp3_p (prime_not_dvd_mul hp3_p (hndvd_pref hp3_p (by omega))
      (prime_not_dvd_pow_of_lt hp3_p hp1_p (by omega))) (prime_not_dvd_pow_of_lt hp3_p hp2_p (by omega))
  have hcov_m6 := cover_mul_prime_pow hm5_pos (by omega : 2 ≤ p3) ha3 (by decide : 1 ≤ 19)
    hndvd_p3 (by linarith only [hU4_ge, hU5_ge, hp3_lt] : 19 + p3 * 19 ≤ U5 + 1) hcov_m5
  set m6 := m5 * p3 ^ a3
  set U6 := U5 * p3 ^ a3
  have hm6_pos : 0 < m6 := mul_pos hm5_pos (pow_pos hp3_p.pos _)
  have hU6_ge : U5 ≤ U6 := Nat.le_mul_of_pos_right U5 (pow_pos hp3_p.pos _)
  have hndvd_p4 : ¬ p4 ∣ m6 :=
    prime_not_dvd_mul hp4_p (prime_not_dvd_mul hp4_p (prime_not_dvd_mul hp4_p (hndvd_pref hp4_p (by omega))
      (prime_not_dvd_pow_of_lt hp4_p hp1_p (by omega))) (prime_not_dvd_pow_of_lt hp4_p hp2_p (by omega)))
      (prime_not_dvd_pow_of_lt hp4_p hp3_p (by omega))
  have hcov_m7 := cover_mul_prime_pow hm6_pos (by omega : 2 ≤ p4) ha4 (by decide : 1 ≤ 19)
    hndvd_p4 (by linarith only [hU4_ge, hU5_ge, hU6_ge, hp4_lt] : 19 + p4 * 19 ≤ U6 + 1) hcov_m6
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
  have hcov_n := cover_mul_prime_pow hm7_pos (by omega : 2 ≤ p5) ha5 (by decide : 1 ≤ 19)
    hndvd_p5 (by linarith only [hU4_ge, hU5_ge, hU6_ge, hU7_ge, hp5_lt] : 19 + p5 * 19 ≤ U7 + 1) hcov_m7
  have hm8_eq_n : m7 * p5 ^ a5 = n := by
    dsimp only [m7, m6, m5, m4, m3, m2, m1]
    rw [hn_eq, hM3_eq]
  have hUn_eq : 2457 * (U7 * p5 ^ a5) = 2004 * n := by
    rw [← hm8_eq_n]; dsimp only [U7, U6, U5, U4, U3, U2, U1, m7, m6, m5, m4, m3, m2, m1]; ring
  have hΔ_lt19 : S - 2 * n < 19 := by
    by_contra hge19; push Not at hge19
    have hΔ_le_Un : S - 2 * n ≤ U7 * p5 ^ a5 := by
      have h1 : 2457 * (S - 2 * n) ≤ 2457 * (U7 * p5 ^ a5) := by
        rw [hUn_eq]; linarith only [h51Δ]
      exact Nat.le_of_mul_le_mul_left h1 (by decide)
    obtain ⟨T, hTsub, hTsum⟩ := hcov_n (S - 2 * n) hge19 hΔ_le_Un
    rw [hm8_eq_n] at hTsub
    exact hweird.2 (pseudoperfect_of_complement hn_pos (by rw [hS_eq]; exact hAb) hTsub (by rw [hS_eq]; exact hTsum))
  have h4_dvd_S : ∃ k4, S = 4 * k4 := by
    refine ⟨10 * 8 * sigmaPE 13 e13 * sigmaPE 29 e29 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, ?_⟩
    rw [hsig_eq]; ring
  have hodd_n : Odd n := by
    rw [hn_eq]
    exact ((((((((by decide : Odd (27 * 7)).mul (Odd.pow (by decide : Odd 13))).mul
      (Odd.pow (by decide : Odd 29))).mul (Odd.pow (by decide : Odd 31))).mul
      (Odd.pow ho1)).mul (Odd.pow ho2)).mul (Odd.pow ho3)).mul (Odd.pow ho4)).mul (Odd.pow ho5)
  have hnot_7_14 : ¬ (7 ≤ S - 2 * n ∧ S - 2 * n ≤ 14) := by
    intro ⟨h7, h14⟩
    obtain ⟨T, hTsub, hTsum⟩ := cover_2457_7_14 (S - 2 * n) h7 h14
    have h2457_dvd : 2457 ∣ n := by
      refine ⟨13 ^ (e13 - 1) * 29 ^ e29 * 31 ^ e31 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
      rw [hn_eq, hM3_eq]; ring
    exact hweird.2 (pseudoperfect_of_complement hn_pos (by rw [hS_eq]; exact hAb)
      (Finset.Subset.trans hTsub (properDivisors_subset_of_dvd hn_pos h2457_dvd))
      (by rw [hS_eq]; exact hTsum))
  rcases h4_dvd_S with ⟨k4, hk4⟩
  rcases hodd_n with ⟨kn, hkn⟩
  exact delta_of_mod4_lt19_no14 hAb hΔ_lt19 hk4 hkn hnot_7_14

/- ### Part 4: Kernel-certified small-excess search for Delta in {2, 6, 18} -/

private def okCand (p : ℕ) : Bool :=
  p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0 &&
  p % 13 != 0 && p % 17 != 0 && p % 19 != 0 && p % 23 != 0 && p % 29 != 0 && p % 31 != 0

private def okSig1 (p : ℕ) (v3Cap : Bool) : Bool :=
  let s := p + 1
  okCand p && (!v3Cap || s % 3 != 0) &&
  s % 7 != 0 && s % 13 != 0 && s % 29 != 0 && s % 31 != 0

private def badV3 (D S : ℕ) : Bool :=
  (D == 18 && S % 27 == 0) || (D == 6 && S % 9 == 0)

private def nextV3Cap (D : ℕ) (v3Cap : Bool) (S : ℕ) : Bool :=
  v3Cap || (D == 18 && S % 9 == 0) || (D == 6 && S % 3 == 0)

private def stepStart (lo : ℕ) (v3Cap : Bool) : ℕ × ℕ :=
  if v3Cap then (lo + (7 - lo % 6) % 6, 6)
  else (if lo % 2 == 1 then lo else lo + 1, 2)

private def checkP5 (M9 S9 D p4 : ℕ) (v3Cap : Bool) : Bool :=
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
        if (v3Cap && s5 % 3 == 0) || s5 % 7 == 0 || s5 % 13 == 0 ||
           s5 % 29 == 0 || s5 % 31 == 0 || badV3 D (S9 * s5) || !okCand p5 then true
        else false

private def checkP4Loop (M8 S8 D st : ℕ) (v3Cap : Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p4 =>
    if LIMIT ≤ M8 * p4 * (p4 + 2) || S8 * (p4 + 1) * (p4 + 1) ≤ 2 * M8 * p4 * p4 then true
    else
      let ok :=
        if okSig1 p4 v3Cap then
          let M9 := M8 * p4
          let S9 := S8 * (p4 + 1)
          if badV3 D S9 || 2 * M9 ≤ S9 then true
          else checkP5 M9 S9 D p4 (nextV3Cap D v3Cap S9)
        else true
      ok && checkP4Loop M8 S8 D st v3Cap fuel (p4 + st)

private def checkP3Loop (M7 S7 D st : ℕ) (v3Cap : Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p3 =>
    if LIMIT ≤ M7 * p3 * (p3 + 2) * (p3 + 4) ||
       S7 * (p3 + 1) * (p3 + 1) * (p3 + 1) ≤ 2 * M7 * p3 * p3 * p3 then true
    else
      let ok :=
        if okSig1 p3 v3Cap then
          let M8 := M7 * p3
          let S8 := S7 * (p3 + 1)
          if badV3 D S8 then true
          else
            let vc := nextV3Cap D v3Cap S8
            let (p4_0, st4) := stepStart (p3 + 2) vc
            checkP4Loop M8 S8 D st4 vc 700 p4_0
        else true
      ok && checkP3Loop M7 S7 D st v3Cap fuel (p3 + st)

private def checkP2Loop (M6 S6 D st : ℕ) (v3Cap : Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p2 =>
    if LIMIT ≤ M6 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6) ||
       S6 * (p2 + 1) * (p2 + 1) * (p2 + 1) * (p2 + 1) ≤ 2 * M6 * p2 * p2 * p2 * p2 then true
    else
      let ok :=
        if okSig1 p2 v3Cap then
          let M7 := M6 * p2
          let S7 := S6 * (p2 + 1)
          if badV3 D S7 then true
          else
            let vc := nextV3Cap D v3Cap S7
            let (p3_0, st3) := stepStart (p2 + 2) vc
            checkP3Loop M7 S7 D st3 vc 110 p3_0
        else true
      ok && checkP2Loop M6 S6 D st v3Cap fuel (p2 + st)

private def checkP1Loop (M5 S5 D st : ℕ) (v3Cap : Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p1 =>
    if LIMIT ≤ M5 * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) ||
       S5 * (p1 + 1) * (p1 + 1) * (p1 + 1) * (p1 + 1) * (p1 + 1) ≤ 2 * M5 * p1 * p1 * p1 * p1 * p1 then true
    else
      let ok :=
        if okSig1 p1 v3Cap then
          let M6 := M5 * p1
          let S6 := S5 * (p1 + 1)
          if badV3 D S6 then true
          else
            let vc := nextV3Cap D v3Cap S6
            let (p2_0, st2) := stepStart (p1 + 2) vc
            checkP2Loop M6 S6 D st2 vc 60 p2_0
        else true
      ok && checkP1Loop M5 S5 D st v3Cap fuel (p1 + st)

private def checkOneSqLoop (M5 S5 D : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, q =>
    if LIMIT ≤ M5 * q * q * 83 * 85 * 87 * 89 then true
    else
      let sq := q * q + q + 1
      let ok :=
        if okCand q && sq % 3 != 0 && sq % 7 != 0 && sq % 13 != 0 && sq % 29 != 0 && sq % 31 != 0 then
          checkP2Loop (M5 * q * q) (S5 * sq) D 6 true 60 85
        else true
      ok && checkOneSqLoop M5 S5 D fuel (q + 6)

private def checkPrefixA1 (e13 e29 e31 D : ℕ) : Bool :=
  let M5 := 27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31
  if LIMIT ≤ M5 * P5_MIN then true
  else
    let S5 := 40 * 8 * sigmaPE 13 e13 * sigmaPE 29 e29 * sigmaPE 31 e31
    if S5 % 7 == 0 || S5 % 13 == 0 || S5 % 29 == 0 || S5 % 31 == 0 || S5 % 27 == 0 then true
    else if (D == 2 && S5 % 3 == 0) || (D == 6 && S5 % 9 == 0) then true
    else
      let v3Cap0 := (D == 6 && S5 % 3 == 0) || (D == 18 && S5 % 9 == 0)
      let (p1_0, st1) := stepStart 83 v3Cap0
      checkP1Loop M5 S5 D st1 v3Cap0 60 p1_0

private def checkPrefix1Sq (e13 e29 e31 D : ℕ) : Bool :=
  let M5 := 27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31
  if LIMIT ≤ M5 * P5_MIN * 83 then true
  else
    let S5 := 40 * 8 * sigmaPE 13 e13 * sigmaPE 29 e29 * sigmaPE 31 e31
    if S5 % 7 == 0 || S5 % 13 == 0 || S5 % 29 == 0 || S5 % 31 == 0 || S5 % 27 == 0 then true
    else if (D == 2 && S5 % 3 == 0) || (D == 6 && S5 % 9 == 0) then true
    else
      let v3Cap0 := (D == 6 && S5 % 3 == 0) || (D == 18 && S5 % 9 == 0)
      D == 18 && v3Cap0 && checkOneSqLoop M5 S5 D 130 83

private def checkAllA1 (D : ℕ) : Bool :=
  [1, 2, 3, 4, 5].all fun e13 =>
    [1, 2, 3, 4].all fun e29 =>
      [1, 2, 3, 4].all fun e31 =>
        checkPrefixA1 e13 e29 e31 D

private def checkAll1Sq (D : ℕ) : Bool :=
  [1, 2, 3, 4, 5].all fun e13 =>
    [1, 2, 3, 4].all fun e29 =>
      [1, 2, 3, 4].all fun e31 =>
        checkPrefix1Sq e13 e29 e31 D

private lemma ok_d2_a1 : checkAllA1 2 = true := by decide +kernel
private lemma ok_d2_1sq : checkAll1Sq 2 = true := by decide +kernel
private lemma ok_d6_a1 : checkAllA1 6 = true := by decide +kernel
private lemma ok_d6_1sq : checkAll1Sq 6 = true := by decide +kernel
private lemma ok_d18_1sq : checkAll1Sq 18 = true := by decide +kernel
private lemma ok_d18_a1 : checkAllA1 18 = true := by decide +kernel

/- ### Part 5: Soundness of the small-excess checkers -/

private lemma okCand_of_prime_ge_83 {p : ℕ} (hp : p.Prime) (h83 : 83 ≤ p) : okCand p = true := by
  unfold okCand
  simp only [Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨prime_mod_ne_zero_of_lt hp (by decide) (by omega),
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

private lemma okSig1_of_hyp {p : ℕ} {v3Cap : Bool}
    (hp : p.Prime) (h83 : 83 ≤ p)
    (h3 : v3Cap = true → ¬ 3 ∣ p + 1)
    (h7 : (p + 1) % 7 ≠ 0) (h13 : (p + 1) % 13 ≠ 0)
    (h29 : (p + 1) % 29 ≠ 0) (h31 : (p + 1) % 31 ≠ 0) :
    okSig1 p v3Cap = true := by
  unfold okSig1
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne]
  refine ⟨⟨⟨⟨⟨okCand_of_prime_ge_83 hp h83, ?_⟩, h7⟩, h13⟩, h29⟩, h31⟩
  cases v3Cap with
  | false => exact Or.inl rfl
  | true => exact Or.inr (fun h => h3 rfl (Nat.dvd_of_mod_eq_zero h))

private lemma badV3_false_of_ndvd {D S Sfull : ℕ} (hd : S ∣ Sfull)
    (h27 : D = 18 → ¬ 27 ∣ Sfull) (h9 : D = 6 → ¬ 9 ∣ Sfull) :
    badV3 D S = false := by
  unfold badV3
  cases h : ((D == 18 && S % 27 == 0) || (D == 6 && S % 9 == 0)) with
  | false => rfl
  | true =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · exact False.elim (h27 rfl (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hd))
    · exact False.elim (h9 rfl (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hd))

private lemma nextV3Cap_sound {D S x Sfull : ℕ} {v3Cap : Bool}
    (hd : S * x ∣ Sfull)
    (hprev : v3Cap = true → ¬ 3 ∣ x)
    (h27 : D = 18 → ¬ 27 ∣ Sfull) (h9 : D = 6 → ¬ 9 ∣ Sfull) :
    nextV3Cap D v3Cap S = true → ¬ 3 ∣ x := by
  unfold nextV3Cap
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  intro h
  rcases h with (hv | ⟨rfl, hm⟩) | ⟨rfl, hm⟩
  · exact hprev hv
  · exact not_dvd_rhs_of_mul_not_dvd (Nat.dvd_of_mod_eq_zero hm)
      (by simpa [show (9 : ℕ) * 3 = 27 by decide] using h27 rfl) hd
  · exact not_dvd_rhs_of_mul_not_dvd (Nat.dvd_of_mod_eq_zero hm)
      (by simpa [show (3 : ℕ) * 3 = 9 by decide] using h9 rfl) hd

private lemma stepStart_spec (lo : ℕ) (v3Cap : Bool) :
    (stepStart lo v3Cap).2 = (if v3Cap then 6 else 2) ∧
    (stepStart lo v3Cap).1 % (stepStart lo v3Cap).2 = 1 ∧
    ∀ p, lo ≤ p → p % (stepStart lo v3Cap).2 = 1 → (stepStart lo v3Cap).1 ≤ p := by
  cases v3Cap with
  | true =>
    simp only [stepStart, ite_true]
    refine ⟨trivial, ?_, ?_⟩
    · omega
    · intro p hle hp; omega
  | false =>
    simp only [stepStart, Bool.false_eq_true, ite_false]
    refine ⟨trivial, ?_, ?_⟩
    · split_ifs with h <;> simp only [beq_iff_eq] at h <;> omega
    · intro p hle hp; split_ifs with h <;> simp only [beq_iff_eq] at h <;> omega

private lemma prime_mod_step {p : ℕ} {v3Cap : Bool}
    (hp : p.Prime) (h83 : 83 ≤ p) (h3 : v3Cap = true → ¬ 3 ∣ p + 1) :
    p % (if v3Cap then 6 else 2) = 1 := by
  cases v3Cap with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have h2 : p % 2 ≠ 0 := prime_mod_ne_zero_of_lt hp (by decide) (by omega)
    omega
  | true =>
    simp only [ite_true]
    exact mod6_eq_one_of_prime hp (by omega) (h3 rfl)

private lemma checkP5_sound {M9 S9 D p4 p5 : ℕ} {v3Cap : Bool}
    (hok : checkP5 M9 S9 D p4 v3Cap = true)
    (hp5 : p5.Prime) (hp5_83 : 83 ≤ p5) (hp45 : p4 < p5)
    (hlim : M9 * p5 < LIMIT) (hdef9 : S9 < 2 * M9)
    (heq : S9 * (p5 + 1) = 2 * (M9 * p5) + D)
    (h3 : v3Cap = true → ¬ 3 ∣ p5 + 1)
    (h7 : (p5 + 1) % 7 ≠ 0) (h13 : (p5 + 1) % 13 ≠ 0)
    (h29 : (p5 + 1) % 29 ≠ 0) (h31 : (p5 + 1) % 31 ≠ 0)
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
  have hokC : okCand p5 = true := okCand_of_prime_ge_83 hp5 hp5_83
  simp [hv3_f, hbad, hokC, h7, h13, h29, h31] at hok

private lemma checkP4Loop_sound {M8 S8 D st : ℕ} {v3Cap : Bool}
    (hst : st = if v3Cap then 6 else 2) :
    ∀ (fuel lo : ℕ), checkP4Loop M8 S8 D st v3Cap fuel lo = true →
      lo % st = 1 →
      ∀ {p4 p5 Sfull : ℕ},
        p4.Prime → p5.Prime → 83 ≤ p4 → 83 ≤ p5 → lo ≤ p4 → p4 + 2 ≤ p5 →
        M8 * p4 * p5 < LIMIT →
        S8 * (p4 + 1) * (p5 + 1) = 2 * (M8 * p4 * p5) + D →
        2 * (M8 * p4 * p5) < S8 * (p4 + 1) * (p5 + 1) →
        S8 * (p4 + 1) < 2 * (M8 * p4) →
        S8 * (p4 + 1) * (p5 + 1) ∣ Sfull →
        (D = 18 → ¬ 27 ∣ Sfull) → (D = 6 → ¬ 9 ∣ Sfull) →
        (v3Cap = true → ¬ 3 ∣ p4 + 1) → (v3Cap = true → ¬ 3 ∣ p5 + 1) →
        (p4 + 1) % 7 ≠ 0 → (p4 + 1) % 13 ≠ 0 → (p4 + 1) % 29 ≠ 0 → (p4 + 1) % 31 ≠ 0 →
        (p5 + 1) % 7 ≠ 0 → (p5 + 1) % 13 ≠ 0 → (p5 + 1) % 29 ≠ 0 → (p5 + 1) % 31 ≠ 0 →
        False
  | 0, _, hok, _, _, _, _ => by simp [checkP4Loop] at hok
  | fuel + 1, lo, hok, hlo_mod, p4, p5, Sfull => by
    intro hp4 hp5 hp4_83 hp5_83 hlo_le hp45
      hlim heq hAb hdef9 hdS h27 h9 h3_4 h3_5
      h7_4 h13_4 h29_4 h31_4 h7_5 h13_5 h29_5 h31_5
    have hnot_lim : ¬ LIMIT ≤ M8 * lo * (lo + 2) := by
      have h1 : M8 * lo * (lo + 2) ≤ M8 * p4 * p5 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M8 hlo_le) (by omega)
      omega
    have hnot_ab : ¬ S8 * (lo + 1) * (lo + 1) ≤ 2 * M8 * lo * lo := by
      intro hab
      have h4 := succ_mul_le_of_le hlo_le
      have h5 := succ_mul_le_of_le (by omega : lo ≤ p5)
      have hlo_pos : 0 < lo := by
        have hst_pos : 1 < st := by subst hst; cases v3Cap <;> decide
        by_contra h0; push Not at h0
        have : lo = 0 := by omega
        subst this; simp at hlo_mod
      have hlt : 2 * (M8 * p4 * p5) * (lo * lo) < S8 * (p4 + 1) * (p5 + 1) * (lo * lo) :=
        Nat.mul_lt_mul_of_pos_right hAb (Nat.mul_pos hlo_pos hlo_pos)
      have hle : S8 * (p4 + 1) * (p5 + 1) * (lo * lo) ≤ 2 * (M8 * p4 * p5) * (lo * lo) := by
        calc S8 * (p4 + 1) * (p5 + 1) * (lo * lo)
            = S8 * ((p4 + 1) * lo) * ((p5 + 1) * lo) := by ring
          _ ≤ S8 * (p4 * (lo + 1)) * (p5 * (lo + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left S8 h4) h5
          _ = (S8 * (lo + 1) * (lo + 1)) * (p4 * p5) := by ring
          _ ≤ (2 * M8 * lo * lo) * (p4 * p5) := Nat.mul_le_mul_right _ hab
          _ = 2 * (M8 * p4 * p5) * (lo * lo) := by ring
      omega
    unfold checkP4Loop at hok
    rw [if_neg (by simp [hnot_lim, hnot_ab])] at hok
    dsimp only at hok
    rw [Bool.and_eq_true] at hok
    rcases hok with ⟨hok_here, hok_next⟩
    by_cases hpeq : p4 = lo
    · subst hpeq
      have hsig := okSig1_of_hyp hp4 hp4_83 h3_4 h7_4 h13_4 h29_4 h31_4
      rw [hsig, if_pos rfl] at hok_here
      have hbad9 : badV3 D (S8 * (p4 + 1)) = false :=
        badV3_false_of_ndvd (dvd_trans (dvd_mul_right _ _) hdS) h27 h9
      have hbad10 : badV3 D (S8 * (p4 + 1) * (p5 + 1)) = false :=
        badV3_false_of_ndvd hdS h27 h9
      have hdef9_f : ¬ 2 * (M8 * p4) ≤ S8 * (p4 + 1) := Nat.not_le.mpr hdef9
      rw [if_neg (by simp [hbad9, hdef9_f])] at hok_here
      exact checkP5_sound hok_here hp5 hp5_83 (by omega) hlim hdef9 heq
        (nextV3Cap_sound hdS h3_5 h27 h9) h7_5 h13_5 h29_5 h31_5 hbad10
    · have hp4_mod : p4 % st = 1 := by rw [hst]; exact prime_mod_step hp4 hp4_83 h3_4
      have hst_pos : 0 < st := by rw [hst]; cases v3Cap <;> decide
      have hnext_le : lo + st ≤ p4 := add_step_le_of_lt_mod hst_pos hlo_mod hp4_mod (by omega)
      have hnext_mod : (lo + st) % st = 1 := by rw [Nat.add_mod_right, hlo_mod]
      exact checkP4Loop_sound hst fuel (lo + st) hok_next hnext_mod hp4 hp5 hp4_83 hp5_83
        hnext_le hp45 hlim heq hAb hdef9 hdS h27 h9 h3_4 h3_5
        h7_4 h13_4 h29_4 h31_4 h7_5 h13_5 h29_5 h31_5

private lemma checkP3Loop_sound {M7 S7 D st : ℕ} {v3Cap : Bool}
    (hst : st = if v3Cap then 6 else 2) :
    ∀ (fuel lo : ℕ), checkP3Loop M7 S7 D st v3Cap fuel lo = true →
      lo % st = 1 →
      ∀ {p3 p4 p5 Sfull : ℕ},
        p3.Prime → p4.Prime → p5.Prime →
        83 ≤ p3 → 83 ≤ p4 → 83 ≤ p5 → lo ≤ p3 → p3 + 2 ≤ p4 → p4 + 2 ≤ p5 →
        M7 * p3 * p4 * p5 < LIMIT →
        S7 * (p3 + 1) * (p4 + 1) * (p5 + 1) = 2 * (M7 * p3 * p4 * p5) + D →
        2 * (M7 * p3 * p4 * p5) < S7 * (p3 + 1) * (p4 + 1) * (p5 + 1) →
        S7 * (p3 + 1) * (p4 + 1) < 2 * (M7 * p3 * p4) →
        S7 * (p3 + 1) * (p4 + 1) * (p5 + 1) ∣ Sfull →
        (D = 18 → ¬ 27 ∣ Sfull) → (D = 6 → ¬ 9 ∣ Sfull) →
        (v3Cap = true → ¬ 3 ∣ p3 + 1) → (v3Cap = true → ¬ 3 ∣ p4 + 1) → (v3Cap = true → ¬ 3 ∣ p5 + 1) →
        (p3 + 1) % 7 ≠ 0 → (p3 + 1) % 13 ≠ 0 → (p3 + 1) % 29 ≠ 0 → (p3 + 1) % 31 ≠ 0 →
        (p4 + 1) % 7 ≠ 0 → (p4 + 1) % 13 ≠ 0 → (p4 + 1) % 29 ≠ 0 → (p4 + 1) % 31 ≠ 0 →
        (p5 + 1) % 7 ≠ 0 → (p5 + 1) % 13 ≠ 0 → (p5 + 1) % 29 ≠ 0 → (p5 + 1) % 31 ≠ 0 →
        False
  | 0, _, hok, _, _, _, _, _ => by simp [checkP3Loop] at hok
  | fuel + 1, lo, hok, hlo_mod, p3, p4, p5, Sfull => by
    intro hp3 hp4 hp5 hp3_83 hp4_83 hp5_83 hlo_le hp34 hp45 hlim heq hAb hdef9 hdS
      h27 h9 h3_3 h3_4 h3_5
      h7_3 h13_3 h29_3 h31_3 h7_4 h13_4 h29_4 h31_4 h7_5 h13_5 h29_5 h31_5
    have hnot_lim : ¬ LIMIT ≤ M7 * lo * (lo + 2) * (lo + 4) := by
      have h1 : M7 * lo * (lo + 2) * (lo + 4) ≤ M7 * p3 * p4 * p5 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M7 hlo_le) (by omega)) (by omega)
      omega
    have hnot_ab : ¬ S7 * (lo + 1) * (lo + 1) * (lo + 1) ≤ 2 * M7 * lo * lo * lo := by
      intro hab
      have h3 := succ_mul_le_of_le hlo_le
      have h4 := succ_mul_le_of_le (by omega : lo ≤ p4)
      have h5 := succ_mul_le_of_le (by omega : lo ≤ p5)
      have hlo_pos : 0 < lo := by
        have hst_pos : 1 < st := by subst hst; cases v3Cap <;> decide
        by_contra h0; push Not at h0
        have : lo = 0 := by omega
        subst this; simp at hlo_mod
      have hlt : 2 * (M7 * p3 * p4 * p5) * (lo * lo * lo) <
          S7 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (lo * lo * lo) :=
        Nat.mul_lt_mul_of_pos_right hAb (mul_pos (mul_pos hlo_pos hlo_pos) hlo_pos)
      have hle : S7 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (lo * lo * lo) ≤
          2 * (M7 * p3 * p4 * p5) * (lo * lo * lo) := by
        calc S7 * (p3 + 1) * (p4 + 1) * (p5 + 1) * (lo * lo * lo)
            = S7 * ((p3 + 1) * lo) * ((p4 + 1) * lo) * ((p5 + 1) * lo) := by ring
          _ ≤ S7 * (p3 * (lo + 1)) * (p4 * (lo + 1)) * (p5 * (lo + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left S7 h3) h4) h5
          _ = (S7 * (lo + 1) * (lo + 1) * (lo + 1)) * (p3 * p4 * p5) := by ring
          _ ≤ (2 * M7 * lo * lo * lo) * (p3 * p4 * p5) := Nat.mul_le_mul_right _ hab
          _ = 2 * (M7 * p3 * p4 * p5) * (lo * lo * lo) := by ring
      omega
    unfold checkP3Loop at hok
    rw [if_neg (by simp [hnot_lim, hnot_ab])] at hok
    dsimp only at hok
    rw [Bool.and_eq_true] at hok
    rcases hok with ⟨hok_here, hok_next⟩
    by_cases hpeq : p3 = lo
    · subst hpeq
      have hsig := okSig1_of_hyp hp3 hp3_83 h3_3 h7_3 h13_3 h29_3 h31_3
      rw [hsig, if_pos rfl] at hok_here
      have hbad8 : badV3 D (S7 * (p3 + 1)) = false :=
        badV3_false_of_ndvd (dvd_trans (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) hdS) h27 h9
      rw [hbad8, if_neg (by decide)] at hok_here
      set vc := nextV3Cap D v3Cap (S7 * (p3 + 1))
      have hspec := stepStart_spec (p3 + 2) vc
      have h3_4' : vc = true → ¬ 3 ∣ p4 + 1 :=
        nextV3Cap_sound (dvd_trans (dvd_mul_right _ _) hdS) h3_4 h27 h9
      have h3_5' : vc = true → ¬ 3 ∣ p5 + 1 :=
        nextV3Cap_sound (by
          have : S7 * (p3 + 1) * (p5 + 1) ∣ S7 * (p3 + 1) * (p4 + 1) * (p5 + 1) :=
            ⟨p4 + 1, by ring⟩
          exact dvd_trans this hdS) h3_5 h27 h9
      have hp4_mod : p4 % (stepStart (p3 + 2) vc).2 = 1 := by
        rw [hspec.1]; exact prime_mod_step hp4 hp4_83 h3_4'
      exact checkP4Loop_sound hspec.1 700 (stepStart (p3 + 2) vc).1 hok_here hspec.2.1
        hp4 hp5 hp4_83 hp5_83 (hspec.2.2 p4 hp34 hp4_mod) hp45 hlim heq hAb hdef9 hdS
        h27 h9 h3_4' h3_5' h7_4 h13_4 h29_4 h31_4 h7_5 h13_5 h29_5 h31_5
    · have hp3_mod : p3 % st = 1 := by rw [hst]; exact prime_mod_step hp3 hp3_83 h3_3
      have hst_pos : 0 < st := by rw [hst]; cases v3Cap <;> decide
      have hnext_le : lo + st ≤ p3 := add_step_le_of_lt_mod hst_pos hlo_mod hp3_mod (by omega)
      have hnext_mod : (lo + st) % st = 1 := by rw [Nat.add_mod_right, hlo_mod]
      exact checkP3Loop_sound hst fuel (lo + st) hok_next hnext_mod hp3 hp4 hp5
        hp3_83 hp4_83 hp5_83 hnext_le hp34 hp45 hlim heq hAb hdef9 hdS
        h27 h9 h3_3 h3_4 h3_5
        h7_3 h13_3 h29_3 h31_3 h7_4 h13_4 h29_4 h31_4 h7_5 h13_5 h29_5 h31_5

private lemma checkP2Loop_sound {M6 S6 D st : ℕ} {v3Cap : Bool}
    (hst : st = if v3Cap then 6 else 2) :
    ∀ (fuel lo : ℕ), checkP2Loop M6 S6 D st v3Cap fuel lo = true →
      lo % st = 1 →
      ∀ {p2 p3 p4 p5 Sfull : ℕ},
        p2.Prime → p3.Prime → p4.Prime → p5.Prime →
        83 ≤ p2 → 83 ≤ p3 → 83 ≤ p4 → 83 ≤ p5 →
        lo ≤ p2 → p2 + 2 ≤ p3 → p3 + 2 ≤ p4 → p4 + 2 ≤ p5 →
        M6 * p2 * p3 * p4 * p5 < LIMIT →
        S6 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) = 2 * (M6 * p2 * p3 * p4 * p5) + D →
        2 * (M6 * p2 * p3 * p4 * p5) < S6 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) →
        S6 * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (M6 * p2 * p3 * p4) →
        S6 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) ∣ Sfull →
        (D = 18 → ¬ 27 ∣ Sfull) → (D = 6 → ¬ 9 ∣ Sfull) →
        (v3Cap = true → ¬ 3 ∣ p2 + 1) → (v3Cap = true → ¬ 3 ∣ p3 + 1) →
        (v3Cap = true → ¬ 3 ∣ p4 + 1) → (v3Cap = true → ¬ 3 ∣ p5 + 1) →
        (p2 + 1) % 7 ≠ 0 → (p2 + 1) % 13 ≠ 0 → (p2 + 1) % 29 ≠ 0 → (p2 + 1) % 31 ≠ 0 →
        (p3 + 1) % 7 ≠ 0 → (p3 + 1) % 13 ≠ 0 → (p3 + 1) % 29 ≠ 0 → (p3 + 1) % 31 ≠ 0 →
        (p4 + 1) % 7 ≠ 0 → (p4 + 1) % 13 ≠ 0 → (p4 + 1) % 29 ≠ 0 → (p4 + 1) % 31 ≠ 0 →
        (p5 + 1) % 7 ≠ 0 → (p5 + 1) % 13 ≠ 0 → (p5 + 1) % 29 ≠ 0 → (p5 + 1) % 31 ≠ 0 →
        False
  | 0, _, hok, _, _, _, _, _, _ => by simp [checkP2Loop] at hok
  | fuel + 1, lo, hok, hlo_mod, p2, p3, p4, p5, Sfull => by
    intro hp2 hp3 hp4 hp5 hp2_83 hp3_83 hp4_83 hp5_83 hlo_le hp23 hp34 hp45 hlim heq hAb hdef9 hdS
      h27 h9 h3_2 h3_3 h3_4 h3_5
      h7_2 h13_2 h29_2 h31_2 h7_3 h13_3 h29_3 h31_3 h7_4 h13_4 h29_4 h31_4 h7_5 h13_5 h29_5 h31_5
    have hnot_lim : ¬ LIMIT ≤ M6 * lo * (lo + 2) * (lo + 4) * (lo + 6) := by
      have h1 : M6 * lo * (lo + 2) * (lo + 4) * (lo + 6) ≤ M6 * p2 * p3 * p4 * p5 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M6 hlo_le)
          (by omega)) (by omega)) (by omega)
      omega
    have hnot_ab : ¬ S6 * (lo + 1) * (lo + 1) * (lo + 1) * (lo + 1) ≤ 2 * M6 * lo * lo * lo * lo := by
      intro hab
      have h2 := succ_mul_le_of_le hlo_le
      have h3 := succ_mul_le_of_le (by omega : lo ≤ p3)
      have h4 := succ_mul_le_of_le (by omega : lo ≤ p4)
      have h5 := succ_mul_le_of_le (by omega : lo ≤ p5)
      have hlo_pos : 0 < lo := by
        have hst_pos : 1 < st := by subst hst; cases v3Cap <;> decide
        by_contra h0; push Not at h0
        have : lo = 0 := by omega
        subst this; simp at hlo_mod
      have hlt : 2 * (M6 * p2 * p3 * p4 * p5) * (lo * lo * lo * lo) <
          S6 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (lo * lo * lo * lo) :=
        Nat.mul_lt_mul_of_pos_right hAb (mul_pos (mul_pos (mul_pos hlo_pos hlo_pos) hlo_pos) hlo_pos)
      have hle : S6 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (lo * lo * lo * lo) ≤
          2 * (M6 * p2 * p3 * p4 * p5) * (lo * lo * lo * lo) := by
        calc S6 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (lo * lo * lo * lo)
            = S6 * ((p2 + 1) * lo) * ((p3 + 1) * lo) * ((p4 + 1) * lo) * ((p5 + 1) * lo) := by ring
          _ ≤ S6 * (p2 * (lo + 1)) * (p3 * (lo + 1)) * (p4 * (lo + 1)) * (p5 * (lo + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left S6 h2) h3) h4) h5
          _ = (S6 * (lo + 1) * (lo + 1) * (lo + 1) * (lo + 1)) * (p2 * p3 * p4 * p5) := by ring
          _ ≤ (2 * M6 * lo * lo * lo * lo) * (p2 * p3 * p4 * p5) := Nat.mul_le_mul_right _ hab
          _ = 2 * (M6 * p2 * p3 * p4 * p5) * (lo * lo * lo * lo) := by ring
      omega
    unfold checkP2Loop at hok
    rw [if_neg (by simp [hnot_lim, hnot_ab])] at hok
    dsimp only at hok
    rw [Bool.and_eq_true] at hok
    rcases hok with ⟨hok_here, hok_next⟩
    by_cases hpeq : p2 = lo
    · subst hpeq
      have hsig := okSig1_of_hyp hp2 hp2_83 h3_2 h7_2 h13_2 h29_2 h31_2
      rw [hsig, if_pos rfl] at hok_here
      have hbad7 : badV3 D (S6 * (p2 + 1)) = false :=
        badV3_false_of_ndvd (dvd_trans ⟨(p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩ hdS) h27 h9
      rw [hbad7, if_neg (by decide)] at hok_here
      set vc := nextV3Cap D v3Cap (S6 * (p2 + 1))
      have hspec := stepStart_spec (p2 + 2) vc
      have h3_3' : vc = true → ¬ 3 ∣ p3 + 1 :=
        nextV3Cap_sound (dvd_trans ⟨(p4 + 1) * (p5 + 1), by ring⟩ hdS) h3_3 h27 h9
      have h3_4' : vc = true → ¬ 3 ∣ p4 + 1 :=
        nextV3Cap_sound (dvd_trans ⟨(p3 + 1) * (p5 + 1), by ring⟩ hdS) h3_4 h27 h9
      have h3_5' : vc = true → ¬ 3 ∣ p5 + 1 :=
        nextV3Cap_sound (dvd_trans ⟨(p3 + 1) * (p4 + 1), by ring⟩ hdS) h3_5 h27 h9
      have hp3_mod : p3 % (stepStart (p2 + 2) vc).2 = 1 := by
        rw [hspec.1]; exact prime_mod_step hp3 hp3_83 h3_3'
      exact checkP3Loop_sound hspec.1 110 (stepStart (p2 + 2) vc).1 hok_here hspec.2.1
        hp3 hp4 hp5 hp3_83 hp4_83 hp5_83 (hspec.2.2 p3 hp23 hp3_mod) hp34 hp45 hlim heq hAb hdef9 hdS
        h27 h9 h3_3' h3_4' h3_5'
        h7_3 h13_3 h29_3 h31_3 h7_4 h13_4 h29_4 h31_4 h7_5 h13_5 h29_5 h31_5
    · have hp2_mod : p2 % st = 1 := by rw [hst]; exact prime_mod_step hp2 hp2_83 h3_2
      have hst_pos : 0 < st := by rw [hst]; cases v3Cap <;> decide
      have hnext_le : lo + st ≤ p2 := add_step_le_of_lt_mod hst_pos hlo_mod hp2_mod (by omega)
      have hnext_mod : (lo + st) % st = 1 := by rw [Nat.add_mod_right, hlo_mod]
      exact checkP2Loop_sound hst fuel (lo + st) hok_next hnext_mod hp2 hp3 hp4 hp5
        hp2_83 hp3_83 hp4_83 hp5_83 hnext_le hp23 hp34 hp45 hlim heq hAb hdef9 hdS
        h27 h9 h3_2 h3_3 h3_4 h3_5
        h7_2 h13_2 h29_2 h31_2 h7_3 h13_3 h29_3 h31_3 h7_4 h13_4 h29_4 h31_4 h7_5 h13_5 h29_5 h31_5

private lemma checkP1Loop_sound {M5 S5 D st : ℕ} {v3Cap : Bool}
    (hst : st = if v3Cap then 6 else 2) :
    ∀ (fuel lo : ℕ), checkP1Loop M5 S5 D st v3Cap fuel lo = true →
      lo % st = 1 →
      ∀ {p1 p2 p3 p4 p5 Sfull : ℕ},
        p1.Prime → p2.Prime → p3.Prime → p4.Prime → p5.Prime →
        83 ≤ p1 → 83 ≤ p2 → 83 ≤ p3 → 83 ≤ p4 → 83 ≤ p5 →
        lo ≤ p1 → p1 + 2 ≤ p2 → p2 + 2 ≤ p3 → p3 + 2 ≤ p4 → p4 + 2 ≤ p5 →
        M5 * p1 * p2 * p3 * p4 * p5 < LIMIT →
        S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) =
          2 * (M5 * p1 * p2 * p3 * p4 * p5) + D →
        2 * (M5 * p1 * p2 * p3 * p4 * p5) <
          S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) →
        S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) < 2 * (M5 * p1 * p2 * p3 * p4) →
        S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) ∣ Sfull →
        (D = 18 → ¬ 27 ∣ Sfull) → (D = 6 → ¬ 9 ∣ Sfull) →
        (v3Cap = true → ¬ 3 ∣ p1 + 1) → (v3Cap = true → ¬ 3 ∣ p2 + 1) →
        (v3Cap = true → ¬ 3 ∣ p3 + 1) → (v3Cap = true → ¬ 3 ∣ p4 + 1) → (v3Cap = true → ¬ 3 ∣ p5 + 1) →
        (p1 + 1) % 7 ≠ 0 → (p1 + 1) % 13 ≠ 0 → (p1 + 1) % 29 ≠ 0 → (p1 + 1) % 31 ≠ 0 →
        (p2 + 1) % 7 ≠ 0 → (p2 + 1) % 13 ≠ 0 → (p2 + 1) % 29 ≠ 0 → (p2 + 1) % 31 ≠ 0 →
        (p3 + 1) % 7 ≠ 0 → (p3 + 1) % 13 ≠ 0 → (p3 + 1) % 29 ≠ 0 → (p3 + 1) % 31 ≠ 0 →
        (p4 + 1) % 7 ≠ 0 → (p4 + 1) % 13 ≠ 0 → (p4 + 1) % 29 ≠ 0 → (p4 + 1) % 31 ≠ 0 →
        (p5 + 1) % 7 ≠ 0 → (p5 + 1) % 13 ≠ 0 → (p5 + 1) % 29 ≠ 0 → (p5 + 1) % 31 ≠ 0 →
        False
  | 0, _, hok, _, _, _, _, _, _, _ => by simp [checkP1Loop] at hok
  | fuel + 1, lo, hok, hlo_mod, p1, p2, p3, p4, p5, Sfull => by
    intro hp1 hp2 hp3 hp4 hp5 hp1_83 hp2_83 hp3_83 hp4_83 hp5_83 hlo_le hp12 hp23 hp34 hp45
      hlim heq hAb hdef9 hdS h27 h9 h3_1 h3_2 h3_3 h3_4 h3_5
      h7_1 h13_1 h29_1 h31_1 h7_2 h13_2 h29_2 h31_2 h7_3 h13_3 h29_3 h31_3
      h7_4 h13_4 h29_4 h31_4 h7_5 h13_5 h29_5 h31_5
    have hnot_lim : ¬ LIMIT ≤ M5 * lo * (lo + 2) * (lo + 4) * (lo + 6) * (lo + 8) := by
      have h1 : M5 * lo * (lo + 2) * (lo + 4) * (lo + 6) * (lo + 8) ≤ M5 * p1 * p2 * p3 * p4 * p5 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M5 hlo_le)
          (by omega)) (by omega)) (by omega)) (by omega)
      omega
    have hnot_ab : ¬ S5 * (lo + 1) * (lo + 1) * (lo + 1) * (lo + 1) * (lo + 1) ≤
        2 * M5 * lo * lo * lo * lo * lo := by
      intro hab
      have h1 := succ_mul_le_of_le hlo_le
      have h2 := succ_mul_le_of_le (by omega : lo ≤ p2)
      have h3 := succ_mul_le_of_le (by omega : lo ≤ p3)
      have h4 := succ_mul_le_of_le (by omega : lo ≤ p4)
      have h5 := succ_mul_le_of_le (by omega : lo ≤ p5)
      have hlo_pos : 0 < lo := by
        have hst_pos : 1 < st := by subst hst; cases v3Cap <;> decide
        by_contra h0; push Not at h0
        have : lo = 0 := by omega
        subst this; simp at hlo_mod
      have hlt : 2 * (M5 * p1 * p2 * p3 * p4 * p5) * (lo * lo * lo * lo * lo) <
          S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (lo * lo * lo * lo * lo) :=
        Nat.mul_lt_mul_of_pos_right hAb
          (mul_pos (mul_pos (mul_pos (mul_pos hlo_pos hlo_pos) hlo_pos) hlo_pos) hlo_pos)
      have hle : S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (lo * lo * lo * lo * lo) ≤
          2 * (M5 * p1 * p2 * p3 * p4 * p5) * (lo * lo * lo * lo * lo) := by
        calc S5 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (lo * lo * lo * lo * lo)
            = S5 * ((p1 + 1) * lo) * ((p2 + 1) * lo) * ((p3 + 1) * lo) * ((p4 + 1) * lo) * ((p5 + 1) * lo) := by ring
          _ ≤ S5 * (p1 * (lo + 1)) * (p2 * (lo + 1)) * (p3 * (lo + 1)) * (p4 * (lo + 1)) * (p5 * (lo + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left S5 h1) h2) h3) h4) h5
          _ = (S5 * (lo + 1) * (lo + 1) * (lo + 1) * (lo + 1) * (lo + 1)) * (p1 * p2 * p3 * p4 * p5) := by ring
          _ ≤ (2 * M5 * lo * lo * lo * lo * lo) * (p1 * p2 * p3 * p4 * p5) := Nat.mul_le_mul_right _ hab
          _ = 2 * (M5 * p1 * p2 * p3 * p4 * p5) * (lo * lo * lo * lo * lo) := by ring
      omega
    unfold checkP1Loop at hok
    rw [if_neg (by simp [hnot_lim, hnot_ab])] at hok
    dsimp only at hok
    rw [Bool.and_eq_true] at hok
    rcases hok with ⟨hok_here, hok_next⟩
    by_cases hpeq : p1 = lo
    · subst hpeq
      have hsig := okSig1_of_hyp hp1 hp1_83 h3_1 h7_1 h13_1 h29_1 h31_1
      rw [hsig, if_pos rfl] at hok_here
      have hbad6 : badV3 D (S5 * (p1 + 1)) = false :=
        badV3_false_of_ndvd (dvd_trans ⟨(p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩ hdS) h27 h9
      rw [hbad6, if_neg (by decide)] at hok_here
      set vc := nextV3Cap D v3Cap (S5 * (p1 + 1))
      have hspec := stepStart_spec (p1 + 2) vc
      have h3_2' : vc = true → ¬ 3 ∣ p2 + 1 :=
        nextV3Cap_sound (dvd_trans ⟨(p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩ hdS) h3_2 h27 h9
      have h3_3' : vc = true → ¬ 3 ∣ p3 + 1 :=
        nextV3Cap_sound (dvd_trans ⟨(p2 + 1) * (p4 + 1) * (p5 + 1), by ring⟩ hdS) h3_3 h27 h9
      have h3_4' : vc = true → ¬ 3 ∣ p4 + 1 :=
        nextV3Cap_sound (dvd_trans ⟨(p2 + 1) * (p3 + 1) * (p5 + 1), by ring⟩ hdS) h3_4 h27 h9
      have h3_5' : vc = true → ¬ 3 ∣ p5 + 1 :=
        nextV3Cap_sound (dvd_trans ⟨(p2 + 1) * (p3 + 1) * (p4 + 1), by ring⟩ hdS) h3_5 h27 h9
      have hp2_mod : p2 % (stepStart (p1 + 2) vc).2 = 1 := by
        rw [hspec.1]; exact prime_mod_step hp2 hp2_83 h3_2'
      exact checkP2Loop_sound hspec.1 60 (stepStart (p1 + 2) vc).1 hok_here hspec.2.1
        hp2 hp3 hp4 hp5 hp2_83 hp3_83 hp4_83 hp5_83 (hspec.2.2 p2 hp12 hp2_mod) hp23 hp34 hp45
        hlim heq hAb hdef9 hdS h27 h9 h3_2' h3_3' h3_4' h3_5'
        h7_2 h13_2 h29_2 h31_2 h7_3 h13_3 h29_3 h31_3 h7_4 h13_4 h29_4 h31_4 h7_5 h13_5 h29_5 h31_5
    · have hp1_mod : p1 % st = 1 := by rw [hst]; exact prime_mod_step hp1 hp1_83 h3_1
      have hst_pos : 0 < st := by rw [hst]; cases v3Cap <;> decide
      have hnext_le : lo + st ≤ p1 := add_step_le_of_lt_mod hst_pos hlo_mod hp1_mod (by omega)
      have hnext_mod : (lo + st) % st = 1 := by rw [Nat.add_mod_right, hlo_mod]
      exact checkP1Loop_sound hst fuel (lo + st) hok_next hnext_mod hp1 hp2 hp3 hp4 hp5
        hp1_83 hp2_83 hp3_83 hp4_83 hp5_83 hnext_le hp12 hp23 hp34 hp45
        hlim heq hAb hdef9 hdS h27 h9 h3_1 h3_2 h3_3 h3_4 h3_5
        h7_1 h13_1 h29_1 h31_1 h7_2 h13_2 h29_2 h31_2 h7_3 h13_3 h29_3 h31_3
        h7_4 h13_4 h29_4 h31_4 h7_5 h13_5 h29_5 h31_5

private lemma checkOneSqLoop_sound {M5 S5 D : ℕ} :
    ∀ (fuel q0 : ℕ), checkOneSqLoop M5 S5 D fuel q0 = true →
      q0 % 6 = 5 →
      ∀ {q r1 r2 r3 r4 Sfull : ℕ},
        q.Prime → r1.Prime → r2.Prime → r3.Prime → r4.Prime →
        83 ≤ q → 83 ≤ r1 → 83 ≤ r2 → 83 ≤ r3 → 83 ≤ r4 →
        q0 ≤ q → r1 + 2 ≤ r2 → r2 + 2 ≤ r3 → r3 + 2 ≤ r4 →
        M5 * q * q * r1 * r2 * r3 * r4 < LIMIT →
        S5 * (q * q + q + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1) * (r4 + 1) =
          2 * (M5 * q * q * r1 * r2 * r3 * r4) + D →
        2 * (M5 * q * q * r1 * r2 * r3 * r4) <
          S5 * (q * q + q + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1) * (r4 + 1) →
        S5 * (q * q + q + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1) <
          2 * (M5 * q * q * r1 * r2 * r3) →
        S5 * (q * q + q + 1) * (r1 + 1) * (r2 + 1) * (r3 + 1) * (r4 + 1) ∣ Sfull →
        (D = 18 → ¬ 27 ∣ Sfull) → (D = 6 → ¬ 9 ∣ Sfull) →
        ¬ 3 ∣ q * q + q + 1 →
        (q * q + q + 1) % 7 ≠ 0 → (q * q + q + 1) % 13 ≠ 0 →
        (q * q + q + 1) % 29 ≠ 0 → (q * q + q + 1) % 31 ≠ 0 →
        ¬ 3 ∣ r1 + 1 → ¬ 3 ∣ r2 + 1 → ¬ 3 ∣ r3 + 1 → ¬ 3 ∣ r4 + 1 →
        (r1 + 1) % 7 ≠ 0 → (r1 + 1) % 13 ≠ 0 → (r1 + 1) % 29 ≠ 0 → (r1 + 1) % 31 ≠ 0 →
        (r2 + 1) % 7 ≠ 0 → (r2 + 1) % 13 ≠ 0 → (r2 + 1) % 29 ≠ 0 → (r2 + 1) % 31 ≠ 0 →
        (r3 + 1) % 7 ≠ 0 → (r3 + 1) % 13 ≠ 0 → (r3 + 1) % 29 ≠ 0 → (r3 + 1) % 31 ≠ 0 →
        (r4 + 1) % 7 ≠ 0 → (r4 + 1) % 13 ≠ 0 → (r4 + 1) % 29 ≠ 0 → (r4 + 1) % 31 ≠ 0 →
        False
  | 0, _, hok, _, _, _, _, _, _, _ => by simp [checkOneSqLoop] at hok
  | fuel + 1, q0, hok, hq0_mod, q, r1, r2, r3, r4, Sfull => by
    intro hq hr1 hr2 hr3 hr4 hq83 hr1_83 hr2_83 hr3_83 hr4_83 hq0_le hr12 hr23 hr34
      hlim heq hAb hdef9 hdS h27 h9 h3_q h7_q h13_q h29_q h31_q
      h3_1 h3_2 h3_3 h3_4
      h7_1 h13_1 h29_1 h31_1 h7_2 h13_2 h29_2 h31_2 h7_3 h13_3 h29_3 h31_3 h7_4 h13_4 h29_4 h31_4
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
      have hcond : (okCand q && (q * q + q + 1) % 3 != 0 && (q * q + q + 1) % 7 != 0 &&
          (q * q + q + 1) % 13 != 0 && (q * q + q + 1) % 29 != 0 && (q * q + q + 1) % 31 != 0) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨⟨⟨⟨⟨okCand_of_prime_ge_83 hq hq83,
          fun h => h3_q (Nat.dvd_of_mod_eq_zero h)⟩, h7_q⟩, h13_q⟩, h29_q⟩, h31_q⟩
      rw [hcond, if_pos rfl] at hok_here
      have hr1_85 : 85 ≤ r1 := ge_85_of_83_mod1 hr1_83 (mod6_eq_one_of_prime hr1 (by omega) h3_1)
      exact checkP2Loop_sound rfl 60 85 hok_here (by decide) hr1 hr2 hr3 hr4
        hr1_83 hr2_83 hr3_83 hr4_83 hr1_85 hr12 hr23 hr34 hlim heq hAb hdef9 hdS
        h27 h9 (fun _ => h3_1) (fun _ => h3_2) (fun _ => h3_3) (fun _ => h3_4)
        h7_1 h13_1 h29_1 h31_1 h7_2 h13_2 h29_2 h31_2 h7_3 h13_3 h29_3 h31_3 h7_4 h13_4 h29_4 h31_4
    · have hq_mod : q % 6 = 5 := mod6_eq_five_of_prime_sq hq (by omega) h3_q
      have hnext_le : q0 + 6 ≤ q := add_6_le_of_lt_mod5 hq0_mod hq_mod (by omega)
      have hnext_mod : (q0 + 6) % 6 = 5 := by omega
      exact checkOneSqLoop_sound fuel (q0 + 6) hok_next hnext_mod hq hr1 hr2 hr3 hr4
        hq83 hr1_83 hr2_83 hr3_83 hr4_83 hnext_le hr12 hr23 hr34
        hlim heq hAb hdef9 hdS h27 h9 h3_q h7_q h13_q h29_q h31_q
        h3_1 h3_2 h3_3 h3_4
        h7_1 h13_1 h29_1 h31_1 h7_2 h13_2 h29_2 h31_2 h7_3 h13_3 h29_3 h31_3 h7_4 h13_4 h29_4 h31_4

private lemma checkPrefix_sound
    {e13 e29 e31 D p1 p2 p3 p4 p5 a1 a2 a3 a4 a5 n S : ℕ}
    (hokA1_in : checkPrefixA1 e13 e29 e31 D = true)
    (hok1Sq_in : checkPrefix1Sq e13 e29 e31 D = true)
    (hD : D = 2 ∨ D = 6 ∨ D = 18)
    (he13 : 1 ≤ e13) (he29 : 1 ≤ e29) (he31 : 1 ≤ e31)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp1_83 : 83 ≤ p1) (hp2_89 : 89 ≤ p2) (hp3_97 : 97 ≤ p3)
    (hp4_101 : 101 ≤ p4) (hp5_103 : 103 ≤ p5)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hsig_eq : S = 40 * 8 * sigmaPE 13 e13 * sigmaPE 29 e29 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hS_eq : S = 2 * n + D)
    (hAb : 2 * n < S)
    (hdef_no5 : 40 * 8 * sigmaPE 13 e13 * sigmaPE 29 e29 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
    (hdef_no4 : 40 * 8 * sigmaPE 13 e13 * sigmaPE 29 e29 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5 <
      2 * (27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p5 ^ a5)) : False := by
  set M5 := 27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31
  set S5 := 40 * 8 * sigmaPE 13 e13 * sigmaPE 29 e29 * sigmaPE 31 e31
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
  have hM5_P5_lt : M5 * P5_MIN < LIMIT := by
    have hle : M5 * P5_MIN ≤ n := by
      rw [hn_eq]
      calc M5 * P5_MIN = M5 * 83 * 89 * 97 * 101 * 103 := by dsimp only [P5_MIN]; ring
        _ ≤ M5 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left M5 hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    exact lt_of_le_of_lt hle hn_lt
  -- Divisibility exclusions on S from q | n and ¬ q | D
  have h27_n : 27 ∣ n := ⟨7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 *
    p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by rw [hn_eq]; dsimp only [M5]; ring⟩
  have h9_n : 9 ∣ n := dvd_trans (by decide : 9 ∣ 27) h27_n
  have h3_n : 3 ∣ n := dvd_trans (by decide : 3 ∣ 9) h9_n
  have h7_n : 7 ∣ n := ⟨27 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 *
    p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by rw [hn_eq]; dsimp only [M5]; ring⟩
  have h13_n : 13 ∣ n := ⟨27 * 7 * 13 ^ (e13 - 1) * 29 ^ e29 * 31 ^ e31 *
    p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by
      have h13s : 13 ^ e13 = 13 * 13 ^ (e13 - 1) := by
        calc 13 ^ e13 = 13 ^ 1 * 13 ^ (e13 - 1) := by rw [← pow_add, Nat.add_sub_of_le he13]
          _ = 13 * 13 ^ (e13 - 1) := by ring
      rw [hn_eq]; dsimp only [M5]; rw [h13s]; ring⟩
  have h29_n : 29 ∣ n := ⟨27 * 7 * 13 ^ e13 * 29 ^ (e29 - 1) * 31 ^ e31 *
    p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by
      have h29s : 29 ^ e29 = 29 * 29 ^ (e29 - 1) := by
        calc 29 ^ e29 = 29 ^ 1 * 29 ^ (e29 - 1) := by rw [← pow_add, Nat.add_sub_of_le he29]
          _ = 29 * 29 ^ (e29 - 1) := by ring
      rw [hn_eq]; dsimp only [M5]; rw [h29s]; ring⟩
  have h31_n : 31 ∣ n := ⟨27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ (e31 - 1) *
    p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by
      have h31s : 31 ^ e31 = 31 * 31 ^ (e31 - 1) := by
        calc 31 ^ e31 = 31 ^ 1 * 31 ^ (e31 - 1) := by rw [← pow_add, Nat.add_sub_of_le he31]
          _ = 31 * 31 ^ (e31 - 1) := by ring
      rw [hn_eq]; dsimp only [M5]; rw [h31s]; ring⟩
  have h27_ndS : ¬ 27 ∣ S := not_dvd_S_of_eq h27_n hS_eq (by rcases hD with rfl | rfl | rfl <;> decide)
  have h7_ndS : ¬ 7 ∣ S := not_dvd_S_of_eq h7_n hS_eq (by rcases hD with rfl | rfl | rfl <;> decide)
  have h13_ndS : ¬ 13 ∣ S := not_dvd_S_of_eq h13_n hS_eq (by rcases hD with rfl | rfl | rfl <;> decide)
  have h29_ndS : ¬ 29 ∣ S := not_dvd_S_of_eq h29_n hS_eq (by rcases hD with rfl | rfl | rfl <;> decide)
  have h31_ndS : ¬ 31 ∣ S := not_dvd_S_of_eq h31_n hS_eq (by rcases hD with rfl | rfl | rfl <;> decide)
  have h9_ndS_6 : D = 6 → ¬ 9 ∣ S := fun h => not_dvd_S_of_eq h9_n hS_eq (by subst h; decide)
  have h3_ndS_2 : D = 2 → ¬ 3 ∣ S := fun h => not_dvd_S_of_eq h3_n hS_eq (by subst h; decide)
  have hS5_dvd_S : S5 ∣ S := ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5,
    by rw [hsig_eq]; ring⟩
  have hS5_mod : S5 % 7 ≠ 0 ∧ S5 % 13 ≠ 0 ∧ S5 % 29 ≠ 0 ∧ S5 % 31 ≠ 0 ∧ S5 % 27 ≠ 0 :=
    ⟨fun h => h7_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS5_dvd_S),
     fun h => h13_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS5_dvd_S),
     fun h => h29_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS5_dvd_S),
     fun h => h31_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS5_dvd_S),
     fun h => h27_ndS (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS5_dvd_S)⟩
  -- Since 7 does not divide S5, e13 cannot be 1 (sigmaPE 13 1 = 14 = 2 * 7), so 2 <= e13!
  have he13_ge2 : 2 ≤ e13 := by
    by_contra hlt; push Not at hlt
    have he1 : e13 = 1 := le_antisymm (Nat.lt_succ_iff.mp hlt) he13
    apply h7_ndS
    have h7_s5 : 7 ∣ S5 := by
      refine ⟨40 * 8 * 2 * sigmaPE 29 e29 * sigmaPE 31 e31, ?_⟩
      dsimp only [S5]; rw [he1]; simp only [sigmaPE]; ring
    exact dvd_trans h7_s5 hS5_dvd_S
  have hM5_ge13sq : M5_13SQ ≤ M5 := by
    have h13 : 13 ^ 2 ≤ 13 ^ e13 := Nat.pow_le_pow_right (by decide) he13_ge2
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (27 * 7) h13)
      (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he29) 29))
      (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he31) 31)
    simpa [M5_13SQ, M5] using h1
  have hskip1 : (S5 % 7 == 0 || S5 % 13 == 0 || S5 % 29 == 0 || S5 % 31 == 0 || S5 % 27 == 0) = false := by
    simp [hS5_mod.1, hS5_mod.2.1, hS5_mod.2.2.1, hS5_mod.2.2.2.1, hS5_mod.2.2.2.2]
  have hskip2 : ((D == 2 && S5 % 3 == 0) || (D == 6 && S5 % 9 == 0)) = false := by
    rcases hD with rfl | rfl | rfl
    · have h3 : S5 % 3 ≠ 0 := fun h => h3_ndS_2 rfl (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS5_dvd_S)
      simp [h3]
    · have h9 : S5 % 9 ≠ 0 := fun h => h9_ndS_6 rfl (dvd_trans (Nat.dvd_of_mod_eq_zero h) hS5_dvd_S)
      simp [h9]
    · simp
  -- Unfold checkPrefixA1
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
  have hm7 := htail_mod h7_ndS
  have hm13 := htail_mod h13_ndS
  have hm29 := htail_mod h29_ndS
  have hm31 := htail_mod h31_ndS
  set v3Cap0 := ((D == 6 && S5 % 3 == 0) || (D == 18 && S5 % 9 == 0))
  have hv3Cap0_nd : ∀ {x : ℕ}, S5 * x ∣ S → v3Cap0 = true → ¬ 3 ∣ x := by
    intro x hxd hv
    have hv' : (D = 6 ∧ S5 % 3 = 0) ∨ (D = 18 ∧ S5 % 9 = 0) := by
      simpa [v3Cap0, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using hv
    rcases hv' with ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · exact not_dvd_rhs_of_mul_not_dvd (Nat.dvd_of_mod_eq_zero hm)
        (by simpa [show (3 : ℕ) * 3 = 9 by decide] using h9_ndS_6 rfl) hxd
    · exact not_dvd_rhs_of_mul_not_dvd (Nat.dvd_of_mod_eq_zero hm)
        (by simpa [show (9 : ℕ) * 3 = 27 by decide] using h27_ndS) hxd
  -- Size bounds with M5 >= M5_13SQ kill a_i >= 3 and any two a_i >= 2
  have hbig2 : LIMIT ≤ M5 * P5_MIN * 83 * 83 := by
    have h0 : LIMIT ≤ M5_13SQ * P5_MIN * 83 * 83 := by norm_num [LIMIT, M5_13SQ, P5_MIN]
    exact le_trans h0 (Nat.mul_le_mul_right 83 (Nat.mul_le_mul_right 83 (Nat.mul_le_mul_right P5_MIN hM5_ge13sq)))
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
      D = 18 ∧ v3Cap0 = true ∧ checkOneSqLoop M5 S5 D 130 83 = true := by
    intro hsum1
    have hlt83 : M5 * P5_MIN * 83 < LIMIT := by
      have hle : M5 * P5_MIN * 83 ≤ n := by
        simpa [hsum1, pow_one] using hpow_le_n
      exact lt_of_le_of_lt hle hn_lt
    unfold checkPrefix1Sq at hok1Sq_in
    dsimp only at hok1Sq_in
    rw [if_neg (Nat.not_le.mpr hlt83), if_neg (by rw [hskip1]; decide),
      if_neg (by rw [hskip2]; decide)] at hok1Sq_in
    simp only [Bool.and_eq_true, beq_iff_eq] at hok1Sq_in
    exact ⟨hok1Sq_in.1.1, hok1Sq_in.1.2, hok1Sq_in.2⟩
  rcases hcases with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · -- Case (1, 1, 1, 1, 1)
    simp only [sigmaPE, pow_one, one_mul] at hn_eq hsig_eq hdef_no5 hm7 hm13 hm29 hm31
    have hspec := stepStart_spec 83 v3Cap0
    have h3_1 : v3Cap0 = true → ¬ 3 ∣ p1 + 1 := hv3Cap0_nd ⟨(p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩
    have h3_2 : v3Cap0 = true → ¬ 3 ∣ p2 + 1 := hv3Cap0_nd ⟨(p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩
    have h3_3 : v3Cap0 = true → ¬ 3 ∣ p3 + 1 := hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩
    have h3_4 : v3Cap0 = true → ¬ 3 ∣ p4 + 1 := hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩
    have h3_5 : v3Cap0 = true → ¬ 3 ∣ p5 + 1 := hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩
    have hp1_mod : p1 % (stepStart 83 v3Cap0).2 = 1 := by
      rw [hspec.1]; exact prime_mod_step hp1 hp1_83 h3_1
    exact checkP1Loop_sound hspec.1 60 (stepStart 83 v3Cap0).1 hokA1_in hspec.2.1
      hp1 hp2 hp3 hp4 hp5 hp1_83 hp2_83 hp3_83 hp4_83 hp5_83
      (hspec.2.2 p1 hp1_83 hp1_mod) hp12 hp23 hp34 hp45
      (by rw [← hn_eq]; exact hn_lt) (by rw [← hsig_eq, hS_eq, hn_eq])
      (by rw [← hsig_eq, ← hn_eq]; exact hAb) hdef_no5 (by rw [← hsig_eq])
      (fun _ => h27_ndS) h9_ndS_6 h3_1 h3_2 h3_3 h3_4 h3_5
      hm7.1 hm13.1 hm29.1 hm31.1 hm7.2.1 hm13.2.1 hm29.2.1 hm31.2.1
      hm7.2.2.1 hm13.2.2.1 hm29.2.2.1 hm31.2.2.1
      hm7.2.2.2.1 hm13.2.2.2.1 hm29.2.2.2.1 hm31.2.2.2.1
      hm7.2.2.2.2 hm13.2.2.2.2 hm29.2.2.2.2 hm31.2.2.2.2
  · -- Case (2, 1, 1, 1, 1): q = p1
    obtain ⟨hD18, hv3t, hokSq⟩ := h1sq_active (by decide)
    simp only [sigmaPE, pow_one, pow_two, one_mul] at hn_eq hsig_eq hdef_no5 hm7 hm13 hm29 hm31
    have hqeq : (p1 + 1) * p1 + 1 = p1 * p1 + p1 + 1 := by ring
    rw [hqeq] at hsig_eq hdef_no5 hm7 hm13 hm29 hm31
    exact checkOneSqLoop_sound 130 83 hokSq (by decide) hp1 hp2 hp3 hp4 hp5
      hp1_83 hp2_83 hp3_83 hp4_83 hp5_83 hp1_83 hp23 hp34 hp45
      (by rw [show M5 * p1 * p1 * p2 * p3 * p4 * p5 = n by rw [hn_eq]; ring]; exact hn_lt)
      (by rw [← hsig_eq, hS_eq, hn_eq]; ring)
      (by rw [← hsig_eq, show M5 * p1 * p1 * p2 * p3 * p4 * p5 = n by rw [hn_eq]; ring]; exact hAb)
      (by rw [show M5 * p1 * p1 * p2 * p3 * p4 = M5 * (p1 * p1) * p2 * p3 * p4 by ring]; exact hdef_no5)
      (by rw [← hsig_eq]) (fun _ => h27_ndS) h9_ndS_6
      (hv3Cap0_nd ⟨(p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      hm7.1 hm13.1 hm29.1 hm31.1
      (hv3Cap0_nd ⟨(p1 * p1 + p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      (hv3Cap0_nd ⟨(p1 * p1 + p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      (hv3Cap0_nd ⟨(p1 * p1 + p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      (hv3Cap0_nd ⟨(p1 * p1 + p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      hm7.2.1 hm13.2.1 hm29.2.1 hm31.2.1 hm7.2.2.1 hm13.2.2.1 hm29.2.2.1 hm31.2.2.1
      hm7.2.2.2.1 hm13.2.2.2.1 hm29.2.2.2.1 hm31.2.2.2.1
      hm7.2.2.2.2 hm13.2.2.2.2 hm29.2.2.2.2 hm31.2.2.2.2
  · -- Case (1, 2, 1, 1, 1): q = p2
    obtain ⟨hD18, hv3t, hokSq⟩ := h1sq_active (by decide)
    simp only [sigmaPE, pow_one, pow_two, one_mul] at hn_eq hsig_eq hdef_no5 hm7 hm13 hm29 hm31
    have hqeq : (p2 + 1) * p2 + 1 = p2 * p2 + p2 + 1 := by ring
    rw [hqeq] at hsig_eq hdef_no5 hm7 hm13 hm29 hm31
    exact checkOneSqLoop_sound 130 83 hokSq (by decide) hp2 hp1 hp3 hp4 hp5
      hp2_83 hp1_83 hp3_83 hp4_83 hp5_83 hp2_83 hp13 hp34 hp45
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
      (fun _ => h27_ndS) h9_ndS_6
      (hv3Cap0_nd ⟨(p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      hm7.2.1 hm13.2.1 hm29.2.1 hm31.2.1
      (hv3Cap0_nd ⟨(p2 * p2 + p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 * p2 + p2 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 * p2 + p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      hm7.1 hm13.1 hm29.1 hm31.1 hm7.2.2.1 hm13.2.2.1 hm29.2.2.1 hm31.2.2.1
      hm7.2.2.2.1 hm13.2.2.2.1 hm29.2.2.2.1 hm31.2.2.2.1
      hm7.2.2.2.2 hm13.2.2.2.2 hm29.2.2.2.2 hm31.2.2.2.2
  · -- Case (1, 1, 2, 1, 1): q = p3
    obtain ⟨hD18, hv3t, hokSq⟩ := h1sq_active (by decide)
    simp only [sigmaPE, pow_one, pow_two, one_mul] at hn_eq hsig_eq hdef_no5 hm7 hm13 hm29 hm31
    have hqeq : (p3 + 1) * p3 + 1 = p3 * p3 + p3 + 1 := by ring
    rw [hqeq] at hsig_eq hdef_no5 hm7 hm13 hm29 hm31
    exact checkOneSqLoop_sound 130 83 hokSq (by decide) hp3 hp1 hp2 hp4 hp5
      hp3_83 hp1_83 hp2_83 hp4_83 hp5_83 hp3_83 hp12 hp24 hp45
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
      (fun _ => h27_ndS) h9_ndS_6
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      hm7.2.2.1 hm13.2.2.1 hm29.2.2.1 hm31.2.2.1
      (hv3Cap0_nd ⟨(p2 + 1) * (p3 * p3 + p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      (hv3Cap0_nd ⟨(p1 + 1) * (p3 * p3 + p3 + 1) * (p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p3 * p3 + p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      hm7.1 hm13.1 hm29.1 hm31.1 hm7.2.1 hm13.2.1 hm29.2.1 hm31.2.1
      hm7.2.2.2.1 hm13.2.2.2.1 hm29.2.2.2.1 hm31.2.2.2.1
      hm7.2.2.2.2 hm13.2.2.2.2 hm29.2.2.2.2 hm31.2.2.2.2
  · -- Case (1, 1, 1, 2, 1): q = p4
    obtain ⟨hD18, hv3t, hokSq⟩ := h1sq_active (by decide)
    simp only [sigmaPE, pow_one, pow_two, one_mul] at hn_eq hsig_eq hdef_no5 hm7 hm13 hm29 hm31
    have hqeq : (p4 + 1) * p4 + 1 = p4 * p4 + p4 + 1 := by ring
    rw [hqeq] at hsig_eq hdef_no5 hm7 hm13 hm29 hm31
    exact checkOneSqLoop_sound 130 83 hokSq (by decide) hp4 hp1 hp2 hp3 hp5
      hp4_83 hp1_83 hp2_83 hp3_83 hp5_83 hp4_83 hp12 hp23 hp35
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
      (fun _ => h27_ndS) h9_ndS_6
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      hm7.2.2.2.1 hm13.2.2.2.1 hm29.2.2.2.1 hm31.2.2.2.1
      (hv3Cap0_nd ⟨(p2 + 1) * (p3 + 1) * (p4 * p4 + p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      (hv3Cap0_nd ⟨(p1 + 1) * (p3 + 1) * (p4 * p4 + p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p4 * p4 + p4 + 1) * (p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 * p4 + p4 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      hm7.1 hm13.1 hm29.1 hm31.1 hm7.2.1 hm13.2.1 hm29.2.1 hm31.2.1
      hm7.2.2.1 hm13.2.2.1 hm29.2.2.1 hm31.2.2.1
      hm7.2.2.2.2 hm13.2.2.2.2 hm29.2.2.2.2 hm31.2.2.2.2
  · -- Case (1, 1, 1, 1, 2): q = p5 (uses hdef_no4!)
    obtain ⟨hD18, hv3t, hokSq⟩ := h1sq_active (by decide)
    simp only [sigmaPE, pow_one, pow_two, one_mul] at hn_eq hsig_eq hdef_no4 hm7 hm13 hm29 hm31
    have hqeq : (p5 + 1) * p5 + 1 = p5 * p5 + p5 + 1 := by ring
    rw [hqeq] at hsig_eq hdef_no4 hm7 hm13 hm29 hm31
    exact checkOneSqLoop_sound 130 83 hokSq (by decide) hp5 hp1 hp2 hp3 hp4
      hp5_83 hp1_83 hp2_83 hp3_83 hp4_83 hp5_83 hp12 hp23 hp34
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
      (fun _ => h27_ndS) h9_ndS_6
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      hm7.2.2.2.2 hm13.2.2.2.2 hm29.2.2.2.2 hm31.2.2.2.2
      (hv3Cap0_nd ⟨(p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 * p5 + p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      (hv3Cap0_nd ⟨(p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 * p5 + p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 * p5 + p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      (hv3Cap0_nd ⟨(p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 * p5 + p5 + 1), by rw [hsig_eq]; ring⟩ hv3t)
      hm7.1 hm13.1 hm29.1 hm31.1 hm7.2.1 hm13.2.1 hm29.2.1 hm31.2.1
      hm7.2.2.1 hm13.2.2.1 hm29.2.2.1 hm31.2.2.1
      hm7.2.2.2.1 hm13.2.2.2.1 hm29.2.2.2.1 hm31.2.2.2.1

private lemma core_contradiction
    {e13 e29 e31 p1 p2 p3 p4 p5 a1 a2 a3 a4 a5 n S : ℕ}
    (he13 : 1 ≤ e13) (he29 : 1 ≤ e29) (he31 : 1 ≤ e31)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (ho1 : Odd p1) (ho2 : Odd p2) (ho3 : Odd p3) (ho4 : Odd p4) (ho5 : Odd p5)
    (hp1_83 : 83 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hn_lt : n < LIMIT)
    (hn_eq : n = 27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hsig_eq : S = 40 * 8 * sigmaPE 13 e13 * sigmaPE 29 e29 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hS_eq : ∑ d ∈ n.divisors, d = S)
    (hweird : n.Weird)
    (hdef_no5 : 40 * 8 * sigmaPE 13 e13 * sigmaPE 29 e29 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
    (hdef_no4 : 40 * 8 * sigmaPE 13 e13 * sigmaPE 29 e29 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5 <
      2 * (27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p5 ^ a5)) : False := by
  have hp2_89 : 89 ≤ p2 := p2_ge_89 hp2 ho2 (by omega)
  have hp3_97 : 97 ≤ p3 := p3_ge_97 hp3 ho3 (by omega)
  have hp4_101 : 101 ≤ p4 := p4_ge_101 hp4 ho4 (by omega)
  have hp5_103 : 103 ≤ p5 := by omega
  have hΔ := delta_eq_2_6_18 he13 he29 he31 hp1 hp2 hp3 hp4 hp5 ho1 ho2 ho3 ho4 ho5
    hp1_83 hp2_89 hp3_97 hp4_101 hp5_103 hp12 hp23 hp34 hp45 ha1 ha2 ha3 ha4 ha5
    hn_lt hn_eq hsig_eq hS_eq hweird hdef_no5
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
      (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
      (pow_pos hp1.pos _)) (pow_pos hp2.pos _)) (pow_pos hp3.pos _))
      (pow_pos hp4.pos _)) (pow_pos hp5.pos _)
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
  have hM5_P5_le : 27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 * P5_MIN ≤ n := by
    rw [hn_eq]
    calc 27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 * P5_MIN
        ≤ 27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) :=
          Nat.mul_le_mul_left _ htail_ge
      _ = 27 * 7 * 13 ^ e13 * 29 ^ e29 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by ring
  have he13_le : e13 ≤ 5 := by
    by_contra h; push Not at h
    have hle : 27 * 7 * 13 ^ 6 * 29 * 31 * P5_MIN ≤ n := by
      have h13 := Nat.pow_le_pow_right (by decide : 1 ≤ 13) h
      have h29 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he29) 29
      have h31 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he31) 31
      exact le_trans (Nat.mul_le_mul_right P5_MIN (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (27 * 7) h13) h29) h31)) hM5_P5_le
    have hbig : LIMIT ≤ 27 * 7 * 13 ^ 6 * 29 * 31 * P5_MIN := by norm_num [LIMIT, P5_MIN]
    linarith only [hn_lt, hle, hbig]
  have he29_le : e29 ≤ 4 := by
    by_contra h; push Not at h
    have hle : 27 * 7 * 13 * 29 ^ 5 * 31 * P5_MIN ≤ n := by
      have h13 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he13) 13
      have h29 := Nat.pow_le_pow_right (by decide : 1 ≤ 29) h
      have h31 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he31) 31
      exact le_trans (Nat.mul_le_mul_right P5_MIN (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (27 * 7) h13) h29) h31)) hM5_P5_le
    have hbig : LIMIT ≤ 27 * 7 * 13 * 29 ^ 5 * 31 * P5_MIN := by norm_num [LIMIT, P5_MIN]
    linarith only [hn_lt, hle, hbig]
  have he31_le : e31 ≤ 4 := by
    by_contra h; push Not at h
    have hle : 27 * 7 * 13 * 29 * 31 ^ 5 * P5_MIN ≤ n := by
      have h13 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he13) 13
      have h29 := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp he29) 29
      have h31 := Nat.pow_le_pow_right (by decide : 1 ≤ 31) h
      exact le_trans (Nat.mul_le_mul_right P5_MIN (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left (27 * 7) h13) h29) h31)) hM5_P5_le
    have hbig : LIMIT ≤ 27 * 7 * 13 * 29 * 31 ^ 5 * P5_MIN := by norm_num [LIMIT, P5_MIN]
    linarith only [hn_lt, hle, hbig]
  have hcheck_a1 : ∀ {D : ℕ}, checkAllA1 D = true → checkPrefixA1 e13 e29 e31 D = true := by
    intro D hDall
    unfold checkAllA1 at hDall
    rw [List.all_eq_true] at hDall
    have h1 := hDall e13 (mem_1_5 he13 he13_le)
    rw [List.all_eq_true] at h1
    have h2 := h1 e29 (mem_1_4 he29 he29_le)
    rw [List.all_eq_true] at h2
    exact h2 e31 (mem_1_4 he31 he31_le)
  have hcheck_1sq : ∀ {D : ℕ}, checkAll1Sq D = true → checkPrefix1Sq e13 e29 e31 D = true := by
    intro D hDall
    unfold checkAll1Sq at hDall
    rw [List.all_eq_true] at hDall
    have h1 := hDall e13 (mem_1_5 he13 he13_le)
    rw [List.all_eq_true] at h1
    have h2 := h1 e29 (mem_1_4 he29 he29_le)
    rw [List.all_eq_true] at h2
    exact h2 e31 (mem_1_4 he31 he31_le)
  rcases hΔ with h2 | h6 | h18
  · exact checkPrefix_sound (hcheck_a1 ok_d2_a1) (hcheck_1sq ok_d2_1sq) (Or.inl rfl)
      he13 he29 he31 hp1 hp2 hp3 hp4 hp5 hp1_83 hp2_89 hp3_97 hp4_101 hp5_103
      hp12 hp23 hp34 hp45 ha1 ha2 ha3 ha4 ha5 hn_lt hn_eq hsig_eq
      (eq_add_of_sub_eq_of_lt hAb h2) hAb hdef_no5 hdef_no4
  · exact checkPrefix_sound (hcheck_a1 ok_d6_a1) (hcheck_1sq ok_d6_1sq) (Or.inr (Or.inl rfl))
      he13 he29 he31 hp1 hp2 hp3 hp4 hp5 hp1_83 hp2_89 hp3_97 hp4_101 hp5_103
      hp12 hp23 hp34 hp45 ha1 ha2 ha3 ha4 ha5 hn_lt hn_eq hsig_eq
      (eq_add_of_sub_eq_of_lt hAb h6) hAb hdef_no5 hdef_no4
  · exact checkPrefix_sound (hcheck_a1 ok_d18_a1) (hcheck_1sq ok_d18_1sq) (Or.inr (Or.inr rfl))
      he13 he29 he31 hp1 hp2 hp3 hp4 hp5 hp1_83 hp2_89 hp3_97 hp4_101 hp5_103
      hp12 hp23 hp34 hp45 ha1 ha2 ha3 ha4 ha5 hn_lt hn_eq hsig_eq
      (eq_add_of_sub_eq_of_lt hAb h18) hAb hdef_no5 hdef_no4

/- ### Part 6: Top-level bridge to the exact registered H2 declaration -/

private lemma h2_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
    have he0 : e0 = 3 := (he0eq rfl).symm
    have he1 : e1 = 1 := (he1eq rfl).symm
    subst he0; subst he1
    rcases hys with ⟨hp1_83, _, hp1_p, ho1, ha1, hp12, _, hp2_p, ho2, ha2,
      hp23, _, hp3_p, ho3, ha3, hp34, _, hp4_p, ho4, ha4, hp45, _, hp5_p, ho5, ha5, _⟩
    set n := (([(3, 3), (7, 1), (13, e2), (29, e3), (31, e4)] ++
      [(p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5)]).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
    have hn_eq : n = 27 * 7 * 13 ^ e2 * 29 ^ e3 * 31 ^ e4 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
      dsimp only [n]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil]; ring
    have hS_eq : ∑ d ∈ n.divisors, d =
        40 * 8 * sigmaPE 13 e2 * sigmaPE 29 e3 * sigmaPE 31 e4 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
      dsimp only [n]
      rw [sum_divisors_pair_list _ hpw hallp]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, sigmaPE]; ring
    -- Deficiency of M_no5 = n / p5^a5
    have hdef_no5 : 40 * 8 * sigmaPE 13 e2 * sigmaPE 29 e3 * sigmaPE 31 e4 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
        2 * (27 * 7 * 13 ^ e2 * 29 ^ e3 * 31 ^ e4 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
      let L9 : List (ℕ × ℕ) := [(3, 3), (7, 1), (13, e2), (29, e3), (31, e4),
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
      have hm9_eq : m9 = 27 * 7 * 13 ^ e2 * 29 ^ e3 * 31 ^ e4 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
        dsimp only [m9, L9]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
      have hm9_pos : 0 < m9 := by
        rw [hm9_eq]
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
          (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
          (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _))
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
          40 * 8 * sigmaPE 13 e2 * sigmaPE 29 e3 * sigmaPE 31 e4 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
        rw [sum_divisors_pair_list L9 hL9_pw hL9_p]
        dsimp only [L9]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]; ring
      rw [← hm9_eq, ← hsig9]; omega
    -- Deficiency of M_no4 = n / p4^a4
    have hdef_no4 : 40 * 8 * sigmaPE 13 e2 * sigmaPE 29 e3 * sigmaPE 31 e4 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5 <
        2 * (27 * 7 * 13 ^ e2 * 29 ^ e3 * 31 ^ e4 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p5 ^ a5) := by
      let L9b : List (ℕ × ℕ) := [(3, 3), (7, 1), (13, e2), (29, e3), (31, e4),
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
      have hm9b_eq : m9b = 27 * 7 * 13 ^ e2 * 29 ^ e3 * 31 ^ e4 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p5 ^ a5 := by
        dsimp only [m9b, L9b]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
      have hm9b_pos : 0 < m9b := by
        rw [hm9b_eq]
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num)
          (pow_pos (by decide) _)) (pow_pos (by decide) _)) (pow_pos (by decide) _))
          (pow_pos hp1_p.pos _)) (pow_pos hp2_p.pos _))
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
          40 * 8 * sigmaPE 13 e2 * sigmaPE 29 e3 * sigmaPE 31 e4 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p5 a5 := by
        rw [sum_divisors_pair_list L9b hL9b_pw hL9b_p]
        dsimp only [L9b]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, sigmaPE]; ring
      rw [← hm9b_eq, ← hsig9b]; omega
    exact core_contradiction he2 he3 he4 hp1_p hp2_p hp3_p hp4_p hp5_p ho1 ho2 ho3 ho4 ho5
      hp1_83 hp12 hp23 hp34 hp45 ha1 ha2 ha3 ha4 ha5 hn_lt hn_eq rfl hS_eq hweird hdef_no5 hdef_no4
  · simp at hlen

end Erdos470TenPrimeCut83FiveTailH2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 :=
  Erdos470TenPrimeCut83FiveTailH2.h2_proof
