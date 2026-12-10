import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3:
-- hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1
-- Credit: @bdolan02
-- Erdos Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction by @AndrewRegnier;
-- pure symbolic interval-coverage proof (zero enumeration) reusing @bdolan02's cutoff-1279 tripled-L2 chain and multiplicative lifting framework.

/-!
# Box Closure (`3^1, 5^1, 7^1, 11^1, 1231^(>=1)` and Three Primes `>= 1233`) for Erdos #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1.H3`:
no odd weird `n < 10^21` (in fact, no odd weird `n` of any size) with prime-power factorization
`[(3, 1), (5, 1), (7, 1), (11, 1), (1231, e), (p1, a1), (p2, a2), (p3, a3)]`
and odd primes `1233 <= p1 < p2 < p3` exists.

## Proof structure (single-branch pure symbolic coverage, zero DFS)
1. **Abundance bounds on tail primes & excess:**
   From `1233 <= p1 < p2 < p3` prime, we obtain `1237 <= p1`, `1249 <= p2`, and `1259 <= p3`.
   Multiplicative abundance `2 * n < sigma(n)` forces
   `p1 < 1677`, `p2 < 2042`, `p3 < 5606`, and `800 * Delta(n) < n` where `Delta(n) = sigma(n) - 2 * n`.
2. **Congruence on excess:**
   Since `n` is odd, `3 | n`, `4 | sigma(3) | sigma(n)`, and `3 | sigma(5) | sigma(n)`, we have `Delta(n) = 6 (mod 12)`.
   Hence `Delta(n) > 0` implies either `3 <= Delta(n) <= 1146` (resolved directly by `1155.divisors`)
   or `1158 <= Delta(n)`.
3. **Seed coverage and 75-divisor symbolic greedy chain:**
   Because `18 <= p2 - 1231 <= 810`, `insert p2 (insert 1231 D1155)` directly covers `[1158, p2 + 2301]`.
   Shifting by `p1` (which overlaps since `p1 + 1158 <= 2834 <= 3551 <= p2 + 2302`, covering `3618` and
   all nearby excesses) and by `1231 + p1 + p2` covers `[1158, 1231 + p1 + p2 + 1146]` inside
   `m0 = 1155 * 1231 * p1 * p2`. Extending by `L1` (`1231*d, p1*d` for `d in dRest`) and tripled `L2`
   (`1231*p1*d, 1231*p2*d, p1*p2*d` for `d in dProp`) reaches `[1158, 3447 * 1231 * p1]`.
4. **Multiplicative lifting across `1231^(e-1)`, `p1^(a1-1)`, `p2^(a2-1)`, `p3^a3`:**
   Cofactor blocks `insert p2 D1155` (length `>= 1238 > 1231`), `insert p2 (insert 1231 D1155)`
   (length `>= 2393 > 1676`), `insert p1 (insert 1231 D1155)` or `insert (3 * p1) (insert (3 * 1231) D1155)`
   (length `>= 2317 > 2041`), and `insert (3 * 1231) S0` (length `>= 7399 > 5605`) lift coverage to
   `[1158, U_n]` inside `n.properDivisors` with `n <= 800 * U_n` (from `1155 * 2041 <= 800 * 3447`),
   hence `Delta(n) <= U_n` and `n.Pseudoperfect`.
-/

namespace Erdos470Box1233H3

/- ### Part 1: Pure-`ℕ` `sigmaPE` arithmetic and abundance inequalities -/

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

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma ratio_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have h1 : b * (a - 1) + b = b * a := by
    have : b * (a - 1) + b * 1 = b * ((a - 1) + 1) := by rw [← Nat.mul_add]
    simpa [Nat.sub_add_cancel ha] using this
  have h2 : a * (b - 1) + a = a * b := by
    have : a * (b - 1) + a * 1 = a * ((b - 1) + 1) := by rw [← Nat.mul_add]
    simpa [Nat.sub_add_cancel (le_trans ha hab)] using this
  have h3 : b * a = a * b := Nat.mul_comm b a
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt (by omega) e
  have h2 : p * (b - 1) ≤ b * (p - 1) := ratio_le_of_le (by omega) hbp
  have h3 : (sigmaPE p e * (b - 1)) * (p - 1) < (p ^ e * b) * (p - 1) := by
    calc (sigmaPE p e * (b - 1)) * (p - 1)
        = (sigmaPE p e * (p - 1)) * (b - 1) := by ring
      _ < (p * p ^ e) * (b - 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      _ = p ^ e * (p * (b - 1)) := by ring
      _ ≤ p ^ e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = (p ^ e * b) * (p - 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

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

private lemma abundance_product_bound {e p1 a1 p2 a2 p3 a3 b1 b2 b3 : ℕ}
    (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3)
    (h1 : b1 ≤ p1) (h2 : b2 ≤ p2) (h3 : b3 ≤ p3) :
    (2304 * sigmaPE 1231 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1155 * 1230 * (b1 - 1) * (b2 - 1) * (b3 - 1)) <
    (1155 * 1231 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1231 * b1 * b2 * b3) := by
  have he := sigmaPE_mul_sub_lt_of_le (b := 1231) (by decide) le_rfl e
  have ht1 := sigmaPE_mul_sub_lt_of_le hb1 h1 a1
  have ht2 := sigmaPE_mul_sub_lt_of_le hb2 h2 a2
  have ht3 := sigmaPE_mul_sub_lt_of_le hb3 h3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt he ht1) ht2) ht3
  have hsc := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1231 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1155 * 1230 * (b1 - 1) * (b2 - 1) * (b3 - 1))
      = (2304 * 1155) * ((((sigmaPE 1231 e * 1230) * (sigmaPE p1 a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1231 ^ e * 1231) * (p1 ^ a1 * b1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hsc
    _ = (1155 * 1231 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1231 * b1 * b2 * b3) := by ring

private lemma tail_bounds_of_abundant {e p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1_1237 : 1237 ≤ p1) (hp2_1249 : 1249 ≤ p2) (hp3_1259 : 1259 ≤ p3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1231 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1231 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p1 < 1677 ∧ p2 < 2042 ∧ p3 < 5606 ∧
    800 * (2304 * sigmaPE 1231 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 -
      2 * (1155 * 1231 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) <
      1155 * 1231 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
  set n := 1155 * 1231 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set sn := 2304 * sigmaPE 1231 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
      (b1 := 1677) (b2 := 1679) (b3 := 1681) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega)
    have hconst : 2304 * 1231 * 1677 * 1679 * 1681 ≤ 2 * (1155 * 1230 * 1676 * 1678 * 1680) := by norm_num
    have hlt : sn * (1155 * 1230 * 1676 * 1678 * 1680) < (2 * n) * (1155 * 1230 * 1676 * 1678 * 1680) := by
      calc sn * (1155 * 1230 * 1676 * 1678 * 1680)
          < n * (2304 * 1231 * 1677 * 1679 * 1681) := hprod
        _ ≤ n * (2 * (1155 * 1230 * 1676 * 1678 * 1680)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (1155 * 1230 * 1676 * 1678 * 1680) := by ring
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
      (b1 := 1237) (b2 := 2042) (b3 := 2044) (by decide) (by decide) (by decide)
      hp1_1237 (by omega) (by omega)
    have hconst : 2304 * 1231 * 1237 * 2042 * 2044 ≤ 2 * (1155 * 1230 * 1236 * 2041 * 2043) := by norm_num
    have hlt : sn * (1155 * 1230 * 1236 * 2041 * 2043) < (2 * n) * (1155 * 1230 * 1236 * 2041 * 2043) := by
      calc sn * (1155 * 1230 * 1236 * 2041 * 2043)
          < n * (2304 * 1231 * 1237 * 2042 * 2044) := hprod
        _ ≤ n * (2 * (1155 * 1230 * 1236 * 2041 * 2043)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (1155 * 1230 * 1236 * 2041 * 2043) := by ring
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
      (b1 := 1237) (b2 := 1249) (b3 := 5606) (by decide) (by decide) (by decide)
      hp1_1237 hp2_1249 (by omega)
    have hconst : 2304 * 1231 * 1237 * 1249 * 5606 ≤ 2 * (1155 * 1230 * 1236 * 1248 * 5605) := by norm_num
    have hlt : sn * (1155 * 1230 * 1236 * 1248 * 5605) < (2 * n) * (1155 * 1230 * 1236 * 1248 * 5605) := by
      calc sn * (1155 * 1230 * 1236 * 1248 * 5605)
          < n * (2304 * 1231 * 1237 * 1249 * 5606) := hprod
        _ ≤ n * (2 * (1155 * 1230 * 1236 * 1248 * 5605)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (1155 * 1230 * 1236 * 1248 * 5605) := by ring
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  · have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
      (b1 := 1237) (b2 := 1249) (b3 := 1259) (by decide) (by decide) (by decide)
      hp1_1237 hp2_1249 hp3_1259
    have hconst : 800 * (2304 * 1231 * 1237 * 1249 * 1259) ≤
        1601 * (1155 * 1230 * 1236 * 1248 * 1258) := by norm_num
    have hlt : (800 * sn) * (1155 * 1230 * 1236 * 1248 * 1258) <
        (1601 * n) * (1155 * 1230 * 1236 * 1248 * 1258) := by
      calc (800 * sn) * (1155 * 1230 * 1236 * 1248 * 1258)
          = 800 * (sn * (1155 * 1230 * 1236 * 1248 * 1258)) := by ring
        _ < 800 * (n * (2304 * 1231 * 1237 * 1249 * 1259)) := Nat.mul_lt_mul_of_pos_left hprod (by decide)
        _ = n * (800 * (2304 * 1231 * 1237 * 1249 * 1259)) := by ring
        _ ≤ n * (1601 * (1155 * 1230 * 1236 * 1248 * 1258)) := Nat.mul_le_mul_left n hconst
        _ = (1601 * n) * (1155 * 1230 * 1236 * 1248 * 1258) := by ring
    have h800 := Nat.lt_of_mul_lt_mul_right hlt
    omega

/- ### Part 2: Subset-sum interval coverage and multiplicative lifting -/

private def insertIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | x :: rest => if iv.1 ≤ x.1 then iv :: x :: rest else x :: insertIv iv rest

private def coalesceGo (cur : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [cur]
  | b :: rest =>
    if cur.1 ≤ b.1 && b.1 ≤ cur.2 + 1 then
      coalesceGo (cur.1, max cur.2 b.2) rest
    else
      cur :: coalesceGo b rest

private def coalesce : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | a :: rest => coalesceGo a rest

private def stepIvs (x : ℕ) (ivs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  coalesce (ivs.foldl (fun acc iv => insertIv (iv.1 + x, iv.2 + x) acc) ivs)

private def buildIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: rest => stepIvs x (buildIvs rest)

private def coversInterval (L : List ℕ) (lo hi : ℕ) : Bool :=
  (buildIvs L).any (fun iv => decide (iv.1 ≤ lo) && decide (hi ≤ iv.2))

private def ValidIvs (L : List ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = t

private lemma validIvs_insertIv {L : List ℕ} {iv : ℕ × ℕ} {ivs : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = t)
    (h : ValidIvs L ivs) : ValidIvs L (insertIv iv ivs) := by
  induction ivs with
  | nil =>
    intro x hx; rcases List.mem_singleton.mp hx with rfl; exact hiv
  | cons y rest ih =>
    intro x hx; simp only [insertIv] at hx; split at hx
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact hiv
      · exact h x hx'
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact h x (List.mem_cons_self ..)
      · exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) x hx'

private lemma validIvs_coalesceGo {L : List ℕ} :
    ∀ (rest : List (ℕ × ℕ)) (cur : ℕ × ℕ),
      (∀ t, cur.1 ≤ t → t ≤ cur.2 → ∃ sub : List ℕ, sub.Sublist L ∧ sub.sum = t) →
      ValidIvs L rest → ValidIvs L (coalesceGo cur rest)
  | [], cur, hcur, _ => by
    intro x hx; simp only [coalesceGo, List.mem_singleton] at hx; subst hx; exact hcur
  | b :: rest, cur, hcur, hrest => by
    simp only [coalesceGo]
    split
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      apply validIvs_coalesceGo rest (cur.1, max cur.2 b.2)
      · intro t ht1 ht2
        by_cases htb : t ≤ cur.2
        · exact hcur t ht1 htb
        · have ht_lo : b.1 ≤ t := by omega
          have ht_hi : t ≤ b.2 := by have := max_def cur.2 b.2; omega
          exact hrest b (List.mem_cons_self ..) t ht_lo ht_hi
      · exact fun z hz => hrest z (List.mem_cons_of_mem _ hz)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hcur
      · exact validIvs_coalesceGo rest b
          (hrest b (List.mem_cons_self ..))
          (fun z hz => hrest z (List.mem_cons_of_mem _ hz)) x hx'

private lemma validIvs_coalesce {L : List ℕ} :
    ∀ (ivs : List (ℕ × ℕ)), ValidIvs L ivs → ValidIvs L (coalesce ivs)
  | [], _ => fun _ hx => by simp [coalesce] at hx
  | a :: rest, h =>
    validIvs_coalesceGo rest a
      (h a (List.mem_cons_self ..)) (fun z hz => h z (List.mem_cons_of_mem _ hz))

private lemma validIvs_buildIvs : ∀ (L : List ℕ), ValidIvs L (buildIvs L)
  | [] => by
    intro iv hiv t ht1 ht2
    rcases List.mem_singleton.mp hiv with rfl
    have ht0 : t = 0 := by omega
    subst ht0; exact ⟨[], List.Sublist.slnil, rfl⟩
  | x :: rest => by
    have ih := validIvs_buildIvs rest
    have hcons : ValidIvs (x :: rest) (buildIvs rest) := by
      intro iv hiv t ht1 ht2
      obtain ⟨sub, hsub, hsum⟩ := ih iv hiv t ht1 ht2
      exact ⟨sub, List.Sublist.cons x hsub, hsum⟩
    have hfold : ∀ (src acc : List (ℕ × ℕ)),
        ValidIvs rest src → ValidIvs (x :: rest) acc →
        ValidIvs (x :: rest) (src.foldl (fun a iv => insertIv (iv.1 + x, iv.2 + x) a) acc) := by
      intro src
      induction src with
      | nil => intro acc _ hacc; exact hacc
      | cons iv src' ihs =>
        intro acc hsrc hacc
        apply ihs _ (fun z hz => hsrc z (List.mem_cons_of_mem _ hz))
        apply validIvs_insertIv _ hacc
        intro t ht1 ht2
        obtain ⟨sub, hsub, hsum⟩ := hsrc iv (List.mem_cons_self ..) (t - x) (by omega) (by omega)
        refine ⟨x :: sub, List.Sublist.cons_cons x hsub, ?_⟩
        simp only [List.sum_cons]; omega
    exact validIvs_coalesce _ (hfold (buildIvs rest) (buildIvs rest) ih hcons)

private lemma finset_cover_of_coversInterval {L : List ℕ} {lo hi : ℕ}
    (hnd : L.Nodup) (hcov : coversInterval L lo hi = true) :
    ∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ L.toFinset, ∑ d ∈ T, d = t := by
  rw [coversInterval, List.any_eq_true] at hcov
  obtain ⟨iv, hiv_mem, hiv_ok⟩ := hcov
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hiv_ok
  intro t ht1 ht2
  obtain ⟨sub, hsub, hsum⟩ := validIvs_buildIvs L iv hiv_mem t
    (le_trans hiv_ok.1 ht1) (le_trans ht2 hiv_ok.2)
  refine ⟨sub.toFinset, fun x hx => by rw [List.mem_toFinset] at hx ⊢; exact hsub.subset hx, ?_⟩
  simpa [hsum] using List.sum_toFinset id (hnd.sublist hsub)

private lemma properDivisors_subset_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    a.properDivisors ⊆ b.properDivisors := by
  intro d hd
  rw [Nat.mem_properDivisors] at hd ⊢
  exact ⟨dvd_trans hd.1 hab, lt_of_lt_of_le hd.2 (Nat.le_of_dvd hb hab)⟩

private lemma cover_insert_step {D : Finset ℕ} {x lo hi : ℕ}
    (hx : x ∉ D) (hle : lo + x ≤ hi + 1)
    (hcov : ∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ D, ∑ d ∈ T, d = t) :
    ∀ t, lo ≤ t → t ≤ hi + x → ∃ T ⊆ insert x D, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases hle' : t ≤ hi
  · obtain ⟨T, hT, hs⟩ := hcov t ht1 hle'
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x D), hs⟩
  · obtain ⟨T, hT, hs⟩ := hcov (t - x) (by omega) (by omega)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert (fun hxT => hx (hT hxT)), hs]; omega

private def ChainOk (lo : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | hi, x :: rest => lo + x ≤ hi + 1 ∧ ChainOk lo (hi + x) rest

private lemma cover_extend_list {lo : ℕ} :
    ∀ (L : List ℕ) (D : Finset ℕ) (hi : ℕ),
      L.Nodup → (∀ x ∈ L, x ∉ D) → ChainOk lo hi L →
      (∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ D, ∑ d ∈ T, d = t) →
      ∀ t, lo ≤ t → t ≤ hi + L.sum → ∃ T ⊆ D ∪ L.toFinset, ∑ d ∈ T, d = t
  | [], D, hi, _, _, _, hcov, t, ht1, ht2 => by
    simp only [List.sum_nil, add_zero, List.toFinset_nil, Finset.union_empty] at ht2 ⊢
    exact hcov t ht1 ht2
  | x :: rest, D, hi, hnd, hdisj, hch, hcov, t, ht1, ht2 => by
    rw [List.nodup_cons] at hnd
    have hxD : x ∉ D := hdisj x (List.mem_cons_self ..)
    have hstep := cover_insert_step hxD hch.1 hcov
    have hdisj' : ∀ y ∈ rest, y ∉ insert x D := by
      intro y hy hyi
      rcases Finset.mem_insert.mp hyi with rfl | hyD
      · exact hnd.1 hy
      · exact hdisj y (List.mem_cons_of_mem _ hy) hyD
    have ht2' : t ≤ (hi + x) + rest.sum := by simp only [List.sum_cons] at ht2; omega
    obtain ⟨T, hT, hs⟩ := cover_extend_list rest (insert x D) (hi + x) hnd.2 hdisj' hch.2 hstep t ht1 ht2'
    refine ⟨T, Finset.Subset.trans hT ?_, hs⟩
    intro z hz
    simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons] at hz ⊢
    tauto

private lemma cover_mul_prime_pow_gen {m q L U L0 : ℕ} {B : Finset ℕ}
    (hm : 0 < m) (hq : 2 ≤ q)
    (hB_sub : ∀ b ∈ B, b ∣ m ∧ ¬ q ∣ b)
    (hB_cov : ∀ r, L0 ≤ r → r ≤ L0 + q - 1 → ∃ T ⊆ B, ∑ d ∈ T, d = r)
    (hU_lo : L0 + q * L ≤ U + 1)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∀ t, L ≤ t → t ≤ U * q ^ k →
      ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t := by
  intro k
  induction k with
  | zero =>
    intro t ht1 ht2; simp only [pow_zero, mul_one] at ht2 ⊢; exact hcov t ht1 ht2
  | succ j ih =>
    set m' := m * q ^ j
    set U' := U * q ^ j
    have hm'_pos : 0 < m' := Nat.mul_pos hm (pow_pos (by omega) j)
    have hmq_eq : m * q ^ (j + 1) = m' * q := by dsimp only [m']; rw [pow_succ]; ring
    have hUq_eq : U * q ^ (j + 1) = U' * q := by dsimp only [U']; rw [pow_succ]; ring
    have hU_le_U' : U ≤ U' := Nat.le_mul_of_pos_right U (pow_pos (by omega) j)
    rw [hmq_eq, hUq_eq]
    intro t ht1 ht2
    by_cases hle : t ≤ U'
    · obtain ⟨T, hT, hsum⟩ := ih t ht1 hle
      exact ⟨T, Finset.Subset.trans hT (properDivisors_subset_of_dvd (Nat.mul_pos hm'_pos (by omega)) ⟨q, rfl⟩), hsum⟩
    · have ht_gt : U' + 1 ≤ t := by omega
      have ht_ge_L0 : L0 + q * L ≤ t := le_trans hU_lo (le_trans (Nat.add_le_add_right hU_le_U' 1) ht_gt)
      set b := (t - L0) / q
      set r := t - q * b
      have hqb_le : q * b ≤ t - L0 := Nat.mul_div_le (t - L0) q
      have hr_lo : L0 ≤ r := by omega
      have hr_hi : r ≤ L0 + q - 1 := by
        have hmod := Nat.div_add_mod (t - L0) q
        have hmlt : (t - L0) % q < q := Nat.mod_lt _ (by omega)
        have : r = L0 + (t - L0) % q := by dsimp only [r, b]; omega
        omega
      have hb_lo : L ≤ b := by
        have h1 : q * L ≤ t - L0 := by omega
        exact (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by simpa [mul_comm] using h1)
      have hb_hi : b ≤ U' := by
        have h1 : t - L0 ≤ U' * q := by omega
        exact Nat.div_le_of_le_mul (by simpa [mul_comm] using h1)
      obtain ⟨T1, hT1B, hT1sum⟩ := hB_cov r hr_lo hr_hi
      obtain ⟨T2, hT2m, hT2sum⟩ := ih b hb_lo hb_hi
      let T2' := T2.image (· * q)
      have hT1_sub : T1 ⊆ (m' * q).properDivisors := by
        intro x hx
        have hxb := hB_sub x (hT1B hx)
        have hxm' : x ∣ m' := dvd_trans hxb.1 ⟨q ^ j, rfl⟩
        have hx_le : x ≤ m' := Nat.le_of_dvd hm'_pos hxm'
        exact Nat.mem_properDivisors.mpr ⟨dvd_trans hxm' ⟨q, rfl⟩, by nlinarith⟩
      have hT2'_sub : T2' ⊆ (m' * q).properDivisors := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hxm := Nat.mem_properDivisors.mp (hT2m hx)
        exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_right hxm.1 q, Nat.mul_lt_mul_of_pos_right hxm.2 (by omega)⟩
      have hdisj : Disjoint T1 T2' := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
        exact (hB_sub _ (hT1B hx1)).2 ⟨y, mul_comm y q⟩
      have hT2'_sum : ∑ d ∈ T2', d = q * b := by
        rw [Finset.sum_image (fun a _ c _ h => Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h)]
        rw [← Finset.sum_mul, hT2sum, mul_comm]
      refine ⟨T1 ∪ T2', Finset.union_subset hT1_sub hT2'_sub, ?_⟩
      rw [Finset.sum_union hdisj, hT1sum, hT2'_sum]; omega

/- ### Part 3: Base `1155.divisors`, shifted cofactor blocks, and 75-divisor symbolic chain -/

private def divList1155 : List ℕ :=
  [1155, 385, 231, 165, 105, 77, 55, 35, 33, 21, 15, 11, 7, 5, 3, 1]

private def D1155 : Finset ℕ := divList1155.toFinset

private lemma divList1155_nodup : divList1155.Nodup := by decide

private lemma mem_D1155_dvd_le {d : ℕ} (hd : d ∈ D1155) : d ∣ 1155 ∧ d ≤ 1155 := by
  have hall : divList1155.all (fun x => decide (1155 % x == 0) && decide (x ≤ 1155)) = true := by decide
  have h1 := List.all_eq_true.mp hall d (List.mem_toFinset.mp hd)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma D1155_cov_lo : ∀ t, 3 ≤ t → t ≤ 1146 → ∃ T ⊆ D1155, ∑ d ∈ T, d = t :=
  finset_cover_of_coversInterval divList1155_nodup (by decide : coversInterval divList1155 3 1146 = true)

private lemma D1155_cov_hi : ∀ t, 1158 ≤ t → t ≤ 2301 → ∃ T ⊆ D1155, ∑ d ∈ T, d = t :=
  finset_cover_of_coversInterval divList1155_nodup (by decide : coversInterval divList1155 1158 2301 = true)

private lemma not_mem_D1155_of_gt {x : ℕ} (hx : 1155 < x) : x ∉ D1155 :=
  fun h => by have := (mem_D1155_dvd_le h).2; omega

private lemma shift_one_D1155 {a : ℕ} {S : Finset ℕ} (ha : 1155 < a)
    (haS : a ∈ S) (hDS : D1155 ⊆ S) {T : Finset ℕ} (hT : T ⊆ D1155) :
    insert a T ⊆ S ∧ ∑ d ∈ insert a T, d = a + ∑ d ∈ T, d := by
  refine ⟨Finset.insert_subset haS (Finset.Subset.trans hT hDS), ?_⟩
  rw [Finset.sum_insert (fun h => not_mem_D1155_of_gt ha (hT h))]

private lemma cov_one_shift {p : ℕ} (hp_lo : 1249 ≤ p) (hp_hi : p < 2042) :
    ∀ t, 1158 ≤ t → t ≤ p + 1146 → ∃ T ⊆ insert p D1155, ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases h1 : t ≤ 2301
  · obtain ⟨T, hT, hs⟩ := D1155_cov_hi t ht1 h1
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert _ _), hs⟩
  · obtain ⟨T, hT, hs⟩ := D1155_cov_lo (t - p) (by omega) (by omega)
    obtain ⟨hsub, hsum⟩ := shift_one_D1155 (by omega : 1155 < p)
      (Finset.mem_insert_self ..) (Finset.subset_insert _ _) hT
    exact ⟨insert p T, hsub, by omega⟩

private lemma cov_two_mult {x y : ℕ} (hx : 1155 < x)
    (hgap_lo : x + 12 ≤ y) (hgap_hi : y ≤ x + 1144) :
    ∀ t, x + 3 ≤ t → t ≤ y + 2301 → ∃ T ⊆ insert y (insert x D1155), ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  set B := insert y (insert x D1155)
  have hxB : x ∈ B := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have hyB : y ∈ B := Finset.mem_insert_self ..
  have hDB : D1155 ⊆ B := Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)
  by_cases h1 : t ≤ x + 1146
  · obtain ⟨T, hT, hs⟩ := D1155_cov_lo (t - x) (by omega) (by omega)
    obtain ⟨hsub, hsum⟩ := shift_one_D1155 hx hxB hDB hT
    exact ⟨insert x T, hsub, by omega⟩
  · by_cases h2 : t ≤ y + 1146
    · obtain ⟨T, hT, hs⟩ := D1155_cov_lo (t - y) (by omega) (by omega)
      obtain ⟨hsub, hsum⟩ := shift_one_D1155 (by omega : 1155 < y) hyB hDB hT
      exact ⟨insert y T, hsub, by omega⟩
    · by_cases h3 : t ≤ x + 2301
      · obtain ⟨T, hT, hs⟩ := D1155_cov_hi (t - x) (by omega) (by omega)
        obtain ⟨hsub, hsum⟩ := shift_one_D1155 hx hxB hDB hT
        exact ⟨insert x T, hsub, by omega⟩
      · obtain ⟨T, hT, hs⟩ := D1155_cov_hi (t - y) (by omega) (by omega)
        obtain ⟨hsub, hsum⟩ := shift_one_D1155 (by omega : 1155 < y) hyB hDB hT
        exact ⟨insert y T, hsub, by omega⟩

private lemma cov_1231_y {y : ℕ} (hy_lo : 1243 ≤ y) (hy_hi : y < 2042) :
    ∀ t, 1158 ≤ t → t ≤ y + 2301 → ∃ T ⊆ insert y (insert 1231 D1155), ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  by_cases h1 : t ≤ 2301
  · obtain ⟨T, hT, hs⟩ := D1155_cov_hi t ht1 h1
    exact ⟨T, Finset.Subset.trans hT (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)), hs⟩
  · exact cov_two_mult (x := 1231) (y := y) (by decide) (by omega) (by omega) t (by omega) ht2

private lemma cov_seed_1231_p1_p2 {p1 p2 : ℕ}
    (hp1_lo : 1237 ≤ p1) (hp1_hi : p1 < 1677)
    (hp2_lo : 1249 ≤ p2) (hp2_hi : p2 < 2042) (hp12 : p1 < p2) :
    ∀ t, 1158 ≤ t → t ≤ 1231 + p1 + p2 + 1146 →
      ∃ T ⊆ insert p2 (insert p1 (insert 1231 D1155)), ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  set S := insert p2 (insert p1 (insert 1231 D1155))
  have hB_sub : insert p2 (insert 1231 D1155) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hd
    · simp [S]
    · simp [S]
    · simp [S, hd]
  by_cases h1 : t ≤ p2 + 2301
  · obtain ⟨T, hT, hs⟩ := cov_1231_y (by omega) hp2_hi t ht1 h1
    exact ⟨T, Finset.Subset.trans hT hB_sub, hs⟩
  · by_cases h2 : t ≤ p1 + p2 + 2301
    · obtain ⟨T, hT, hs⟩ := cov_1231_y (by omega) hp2_hi (t - p1) (by omega) (by omega)
      have hp1_n : p1 ∉ T := fun h => by
        have hmem := hT h
        simp only [Finset.mem_insert] at hmem
        rcases hmem with rfl | rfl | hd
        · omega
        · omega
        · have := (mem_D1155_dvd_le hd).2; omega
      refine ⟨insert p1 T, Finset.insert_subset (by simp [S]) (Finset.Subset.trans hT hB_sub), ?_⟩
      rw [Finset.sum_insert hp1_n, hs]; omega
    · obtain ⟨T, hT, hs⟩ := D1155_cov_lo (t - (1231 + p1 + p2)) (by omega) (by omega)
      have h1231_n : 1231 ∉ T := fun h => not_mem_D1155_of_gt (by decide) (hT h)
      have hp1_n : p1 ∉ insert 1231 T := fun h => by
        rcases Finset.mem_insert.mp h with h1' | h2'
        · omega
        · exact not_mem_D1155_of_gt (by omega) (hT h2')
      have hp2_n : p2 ∉ insert p1 (insert 1231 T) := fun h => by
        rcases Finset.mem_insert.mp h with h1' | h2'
        · omega
        · rcases Finset.mem_insert.mp h2' with h3' | h4'
          · omega
          · exact not_mem_D1155_of_gt (by omega) (hT h4')
      refine ⟨insert p2 (insert p1 (insert 1231 T)),
        Finset.insert_subset_insert p2 (Finset.insert_subset_insert p1 (Finset.insert_subset_insert 1231 hT)), ?_⟩
      rw [Finset.sum_insert hp2_n, Finset.sum_insert hp1_n, Finset.sum_insert h1231_n, hs]
      omega

private def dRest : List ℕ :=
  [3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def dProp : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385]

private def L1 (p1 : ℕ) : List ℕ :=
  dRest.flatMap (fun d => [1231 * d, p1 * d])

private def L2 (p1 p2 : ℕ) : List ℕ :=
  dProp.flatMap (fun d => [1231 * p1 * d, 1231 * p2 * d, p1 * p2 * d])

private lemma L1_sum (p1 : ℕ) : (L1 p1).sum = 2303 * 1231 + 2303 * p1 := by
  simp only [L1, dRest, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil]
  ring

private lemma L2_sum (p1 p2 : ℕ) :
    (L2 p1 p2).sum = 1149 * (1231 * p1) + 1149 * (1231 * p2) + 1149 * (p1 * p2) := by
  simp only [L2, dProp, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil]
  ring

private lemma flatMap_pair_nodup {a b : ℕ} {D : List ℕ}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hnd : D.Nodup)
    (hdisj : ∀ d1 ∈ D, ∀ d2 ∈ D, a * d1 ≠ b * d2) :
    (D.flatMap (fun d => [a * d, b * d])).Nodup := by
  have haux : ∀ L : List ℕ, L.Nodup → (∀ d ∈ L, d ∈ D) →
      (L.flatMap (fun d => [a * d, b * d])).Nodup := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons d rest ih =>
      intro hLnd hsub
      rw [List.nodup_cons] at hLnd
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
      have hd_mem : d ∈ D := hsub d (List.mem_cons_self ..)
      have hrest_sub : ∀ x ∈ rest, x ∈ D := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      refine ⟨?_, ?_, ih hLnd.2 hrest_sub⟩
      · intro hm
        rcases List.mem_cons.mp hm with heq | hm2
        · exact hdisj d hd_mem d hd_mem heq
        · rcases List.mem_flatMap.mp hm2 with ⟨d', hd', hm3⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3
          rcases hm3 with heq | heq
          · have : d = d' := Nat.eq_of_mul_eq_mul_left ha_pos heq
            subst this; exact hLnd.1 hd'
          · exact hdisj d hd_mem d' (hrest_sub d' hd') heq
      · intro hm2
        rcases List.mem_flatMap.mp hm2 with ⟨d', hd', hm3⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3
        rcases hm3 with heq | heq
        · exact hdisj d' (hrest_sub d' hd') d hd_mem heq.symm
        · have : d = d' := Nat.eq_of_mul_eq_mul_left hb_pos heq
          subst this; exact hLnd.1 hd'
  exact haux D hnd (fun _ h => h)

private lemma flatMap_triple_nodup {a b c : ℕ} {D : List ℕ}
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c) (hnd : D.Nodup)
    (hab : ∀ d1 ∈ D, ∀ d2 ∈ D, a * d1 ≠ b * d2)
    (hac : ∀ d1 ∈ D, ∀ d2 ∈ D, a * d1 ≠ c * d2)
    (hbc : ∀ d1 ∈ D, ∀ d2 ∈ D, b * d1 ≠ c * d2) :
    (D.flatMap (fun d => [a * d, b * d, c * d])).Nodup := by
  have haux : ∀ L : List ℕ, L.Nodup → (∀ d ∈ L, d ∈ D) →
      (L.flatMap (fun d => [a * d, b * d, c * d])).Nodup := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons d rest ih =>
      intro hLnd hsub
      rw [List.nodup_cons] at hLnd
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
      have hd_mem : d ∈ D := hsub d (List.mem_cons_self ..)
      have hrest_sub : ∀ x ∈ rest, x ∈ D := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      refine ⟨?_, ?_, ?_, ih hLnd.2 hrest_sub⟩
      · intro hm
        rcases List.mem_cons.mp hm with heq | hm1
        · exact hab d hd_mem d hd_mem heq
        · rcases List.mem_cons.mp hm1 with heq | hm2
          · exact hac d hd_mem d hd_mem heq
          · rcases List.mem_flatMap.mp hm2 with ⟨d', hd', hm3⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3
            rcases hm3 with heq | heq | heq
            · have : d = d' := Nat.eq_of_mul_eq_mul_left ha_pos heq
              subst this; exact hLnd.1 hd'
            · exact hab d hd_mem d' (hrest_sub d' hd') heq
            · exact hac d hd_mem d' (hrest_sub d' hd') heq
      · intro hm
        rcases List.mem_cons.mp hm with heq | hm2
        · exact hbc d hd_mem d hd_mem heq
        · rcases List.mem_flatMap.mp hm2 with ⟨d', hd', hm3⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3
          rcases hm3 with heq | heq | heq
          · exact hab d' (hrest_sub d' hd') d hd_mem heq.symm
          · have : d = d' := Nat.eq_of_mul_eq_mul_left hb_pos heq
            subst this; exact hLnd.1 hd'
          · exact hbc d hd_mem d' (hrest_sub d' hd') heq
      · intro hm2
        rcases List.mem_flatMap.mp hm2 with ⟨d', hd', hm3⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3
        rcases hm3 with heq | heq | heq
        · exact hac d' (hrest_sub d' hd') d hd_mem heq.symm
        · exact hbc d' (hrest_sub d' hd') d hd_mem heq.symm
        · have : d = d' := Nat.eq_of_mul_eq_mul_left hc_pos heq
          subst this; exact hLnd.1 hd'
  exact haux D hnd (fun _ h => h)

private lemma L1_nodup {p1 : ℕ} (hp1_p : p1.Prime) (hp1_1237 : 1237 ≤ p1) : (L1 p1).Nodup := by
  apply flatMap_pair_nodup (by decide : 0 < 1231) (by omega : 0 < p1) (by decide : dRest.Nodup)
  intro d1 hd1 d2 _ heq
  have hd1_le : d1 ≤ 1155 := by
    have hall : dRest.all (fun x => decide (x ≤ 1155)) = true := by decide
    simpa using List.all_eq_true.mp hall d1 hd1
  have hd1_pos : 0 < d1 := by
    have hall : dRest.all (fun x => decide (0 < x)) = true := by decide
    simpa using List.all_eq_true.mp hall d1 hd1
  have hp1_dvd : p1 ∣ 1231 * d1 := ⟨d2, heq⟩
  rcases hp1_p.dvd_mul.mp hp1_dvd with h1231 | hd
  · have := Nat.le_of_dvd (by decide) h1231; omega
  · have := Nat.le_of_dvd hd1_pos hd; omega

private lemma L2_nodup {p1 p2 : ℕ} (hp1_p : p1.Prime) (hp2_p : p2.Prime)
    (hp1_lo : 1237 ≤ p1) (hp12 : p1 < p2) : (L2 p1 p2).Nodup := by
  have hdProp_bd : ∀ d ∈ dProp, 0 < d ∧ d ≤ 385 := by
    intro d hd
    have hall : dProp.all (fun x => decide (0 < x) && decide (x ≤ 385)) = true := by decide
    have h1 := List.all_eq_true.mp hall d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
  apply flatMap_triple_nodup (Nat.mul_pos (by decide) (by omega))
    (Nat.mul_pos (by decide) (by omega)) (Nat.mul_pos (by omega) (by omega)) (by decide : dProp.Nodup)
  · intro d1 hd1 d2 _ heq
    have h1 := hdProp_bd d1 hd1
    have heq' : p1 * d1 = p2 * d2 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1231) (by linarith)
    rcases hp2_p.dvd_mul.mp ⟨d2, heq'⟩ with hp1d | hd
    · have := Nat.le_of_dvd (by omega) hp1d; omega
    · have := Nat.le_of_dvd h1.1 hd; omega
  · intro d1 hd1 d2 _ heq
    have h1 := hdProp_bd d1 hd1
    have heq' : 1231 * d1 = p2 * d2 :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < p1) (by linarith)
    rcases hp2_p.dvd_mul.mp ⟨d2, heq'⟩ with h1231 | hd
    · have := Nat.le_of_dvd (by decide) h1231; omega
    · have := Nat.le_of_dvd h1.1 hd; omega
  · intro d1 hd1 d2 _ heq
    have h1 := hdProp_bd d1 hd1
    have heq' : 1231 * d1 = p1 * d2 :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < p2) (by linarith)
    rcases hp1_p.dvd_mul.mp ⟨d2, heq'⟩ with h1231 | hd
    · have := Nat.le_of_dvd (by decide) h1231; omega
    · have := Nat.le_of_dvd h1.1 hd; omega

private lemma L1_lo {p1 : ℕ} (hp1_lo : 1237 ≤ p1) : ∀ x ∈ L1 p1, 3693 ≤ x := by
  intro x hx
  rcases List.mem_flatMap.mp hx with ⟨d, hd, hmem⟩
  have hd3 : 3 ≤ d := by
    have hall : dRest.all (fun y => decide (3 ≤ y)) = true := by decide
    simpa using List.all_eq_true.mp hall d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> nlinarith

private lemma L2_lo {p1 p2 : ℕ} (hp1_lo : 1237 ≤ p1) (hp12 : p1 < p2) :
    ∀ x ∈ L2 p1 p2, 1522747 ≤ x := by
  intro x hx
  rcases List.mem_flatMap.mp hx with ⟨d, hd, hmem⟩
  have hd1 : 1 ≤ d := by
    have hall : dProp.all (fun y => decide (1 ≤ y)) = true := by decide
    simpa using List.all_eq_true.mp hall d hd
  have h12 : 1522747 ≤ p1 * p2 := by nlinarith
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;> nlinarith

private lemma L1_L2_disj {p1 p2 : ℕ} (hp1_p : p1.Prime) (hp2_p : p2.Prime)
    (hp1_lo : 1237 ≤ p1) (hp12 : p1 < p2) :
    ∀ x ∈ L2 p1 p2, x ∉ L1 p1 := by
  intro x hx2 hx1
  rcases List.mem_flatMap.mp hx2 with ⟨d2, hd2, hmem2⟩
  rcases List.mem_flatMap.mp hx1 with ⟨d1, hd1, hmem1⟩
  have hd1_bd : 0 < d1 ∧ d1 ≤ 1155 := by
    have hall : dRest.all (fun y => decide (0 < y) && decide (y ≤ 1155)) = true := by decide
    have h1 := List.all_eq_true.mp hall d1 hd1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
  have hd2_pos : 1 ≤ d2 := by
    have hall : dProp.all (fun y => decide (1 ≤ y)) = true := by decide
    simpa using List.all_eq_true.mp hall d2 hd2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem1 hmem2
  rcases hmem1 with rfl | rfl
  · rcases hmem2 with heq | heq | heq
    · have : p1 * d2 = d1 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1231) (by linarith)
      nlinarith
    · have : p2 * d2 = d1 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1231) (by linarith)
      nlinarith
    · have hp1_dvd : p1 ∣ 1231 * d1 := ⟨p2 * d2, by linarith⟩
      rcases hp1_p.dvd_mul.mp hp1_dvd with h1231 | hd
      · have := Nat.le_of_dvd (by decide) h1231; omega
      · have := Nat.le_of_dvd hd1_bd.1 hd; omega
  · rcases hmem2 with heq | heq | heq
    · have : 1231 * d2 = d1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p1) (by linarith)
      nlinarith
    · have hp2_dvd : p2 ∣ p1 * d1 := ⟨1231 * d2, by linarith⟩
      rcases hp2_p.dvd_mul.mp hp2_dvd with hp1d | hd
      · have := Nat.le_of_dvd (by omega) hp1d; omega
      · have := Nat.le_of_dvd hd1_bd.1 hd; omega
    · have : p2 * d2 = d1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p1) (by linarith)
      nlinarith

private lemma L1_chain {p1 p2 : ℕ} (hp1_lo : 1237 ≤ p1) (hp1_hi : p1 < 1677) (hp2_lo : 1249 ≤ p2) :
    ChainOk 1158 (1231 + p1 + p2 + 1146) (L1 p1) := by
  simp only [L1, dRest, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, ChainOk]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩

private lemma L2_chain {p1 p2 : ℕ}
    (hp1_lo : 1237 ≤ p1) (hp1_hi : p1 < 1677) (hp2_lo : 1249 ≤ p2) (hp2_hi : p2 < 2042) (hp12 : p1 < p2) :
    ChainOk 1158 (1231 + p1 + p2 + 1146 + (L1 p1).sum) (L2 p1 p2) := by
  rw [L1_sum]
  set P1 := 1231 * p1
  set P2 := 1231 * p2
  set P3 := p1 * p2
  have hP12 : P1 ≤ P2 := Nat.mul_le_mul_left 1231 (le_of_lt hp12)
  have hP23 : P2 ≤ P3 := Nat.mul_le_mul_right p2 (by omega)
  have hP3_2P1 : P3 ≤ 2 * P1 := by dsimp only [P1, P3]; nlinarith
  have hP3_bd : P3 + 1158 ≤ 2304 * 1231 + 2304 * p1 + p2 + 1146 := by
    dsimp only [P3]; nlinarith
  have hhi_eq : 1231 + p1 + p2 + 1146 + (2303 * 1231 + 2303 * p1) =
      2304 * 1231 + 2304 * p1 + p2 + 1146 := by ring
  rw [hhi_eq]
  have hL2_eq : L2 p1 p2 = dProp.flatMap (fun d => [P1 * d, P2 * d, P3 * d]) := rfl
  rw [hL2_eq]
  simp only [dProp, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, ChainOk]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, trivial⟩

private lemma m0_cover {p1 p2 : ℕ} (hp1_p : p1.Prime) (hp2_p : p2.Prime)
    (hp1_lo : 1237 ≤ p1) (hp1_hi : p1 < 1677)
    (hp2_lo : 1249 ≤ p2) (hp2_hi : p2 < 2042) (hp12 : p1 < p2) :
    ∀ t, 1158 ≤ t → t ≤ 3447 * 1231 * p1 →
      ∃ T ⊆ (1155 * 1231 * p1 * p2).properDivisors, ∑ d ∈ T, d = t := by
  set S0 : Finset ℕ := insert p2 (insert p1 (insert 1231 D1155))
  set m0 := 1155 * 1231 * p1 * p2
  have hS0_cov := cov_seed_1231_p1_p2 hp1_lo hp1_hi hp2_lo hp2_hi hp12
  have hL1_disj : ∀ x ∈ L1 p1, x ∉ S0 := by
    intro x hx hxS
    have hlo := L1_lo hp1_lo x hx
    simp only [S0, Finset.mem_insert] at hxS
    rcases hxS with rfl | rfl | rfl | hd
    · omega
    · omega
    · omega
    · have := (mem_D1155_dvd_le hd).2; omega
  have hcov1 := cover_extend_list (L1 p1) S0 (1231 + p1 + p2 + 1146)
    (L1_nodup hp1_p hp1_lo) hL1_disj (L1_chain hp1_lo hp1_hi hp2_lo) hS0_cov
  have hL2_disj : ∀ x ∈ L2 p1 p2, x ∉ S0 ∪ (L1 p1).toFinset := by
    intro x hx hxU
    rcases Finset.mem_union.mp hxU with hxS | hxL1
    · have hlo := L2_lo hp1_lo hp12 x hx
      simp only [S0, Finset.mem_insert] at hxS
      rcases hxS with rfl | rfl | rfl | hd
      · omega
      · omega
      · omega
      · have := (mem_D1155_dvd_le hd).2; omega
    · exact L1_L2_disj hp1_p hp2_p hp1_lo hp12 x hx (List.mem_toFinset.mp hxL1)
  have hcov2 := cover_extend_list (L2 p1 p2) (S0 ∪ (L1 p1).toFinset)
    (1231 + p1 + p2 + 1146 + (L1 p1).sum)
    (L2_nodup hp1_p hp2_p hp1_lo hp12) hL2_disj (L2_chain hp1_lo hp1_hi hp2_lo hp2_hi hp12) hcov1
  have hsub_m0 : (S0 ∪ (L1 p1).toFinset) ∪ (L2 p1 p2).toFinset ⊆ m0.properDivisors := by
    have hm0_gt1 : ∀ x : ℕ, x ∣ 1155 * 1231 * p1 → x ∈ m0.properDivisors := fun x hx => by
      have hx_le : x ≤ 1155 * 1231 * p1 := Nat.le_of_dvd (by positivity) hx
      have hx_lt : x < m0 := by dsimp only [m0]; nlinarith
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hx ⟨p2, rfl⟩, hx_lt⟩
    have hm0_gt2 : ∀ x : ℕ, x ∣ 1155 * 1231 * p2 → x ∈ m0.properDivisors := fun x hx => by
      have hx_le : x ≤ 1155 * 1231 * p2 := Nat.le_of_dvd (by positivity) hx
      have hx_lt : x < m0 := by dsimp only [m0]; nlinarith
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hx ⟨p1, by dsimp only [m0]; ring⟩, hx_lt⟩
    have hm0_gt3 : ∀ x : ℕ, x ∣ 1155 * p1 * p2 → x ∈ m0.properDivisors := fun x hx => by
      have hx_le : x ≤ 1155 * p1 * p2 := Nat.le_of_dvd (by positivity) hx
      have hx_lt : x < m0 := by dsimp only [m0]; nlinarith
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hx ⟨1231, by dsimp only [m0]; ring⟩, hx_lt⟩
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hxL2
    · rcases Finset.mem_union.mp hx1 with hxS | hxL1
      · simp only [S0, Finset.mem_insert] at hxS
        rcases hxS with rfl | rfl | rfl | hd
        · exact hm0_gt2 x ⟨1155 * 1231, by ring⟩
        · exact hm0_gt1 x ⟨1155 * 1231, by ring⟩
        · exact hm0_gt1 1231 ⟨1155 * p1, by ring⟩
        · exact hm0_gt1 x (dvd_trans (mem_D1155_dvd_le hd).1 ⟨1231 * p1, by ring⟩)
      · rcases List.mem_flatMap.mp (List.mem_toFinset.mp hxL1) with ⟨d, hd, hmem⟩
        have hd_dvd : d ∣ 1155 := by
          have hall : dRest.all (fun y => decide (1155 % y == 0)) = true := by decide
          have h1 := List.all_eq_true.mp hall d hd
          simp only [decide_eq_true_eq, beq_iff_eq] at h1
          exact Nat.dvd_of_mod_eq_zero h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact hm0_gt1 (1231 * d) (dvd_trans (mul_dvd_mul_left 1231 hd_dvd) ⟨p1, by ring⟩)
        · exact hm0_gt1 (p1 * d) (dvd_trans (mul_dvd_mul_left p1 hd_dvd) ⟨1231, by ring⟩)
    · rcases List.mem_flatMap.mp (List.mem_toFinset.mp hxL2) with ⟨d, hd, hmem⟩
      have hd_dvd : d ∣ 1155 := by
        have hall : dProp.all (fun y => decide (1155 % y == 0)) = true := by decide
        have h1 := List.all_eq_true.mp hall d hd
        simp only [decide_eq_true_eq, beq_iff_eq] at h1
        exact Nat.dvd_of_mod_eq_zero h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hm0_gt1 (1231 * p1 * d) (by rcases hd_dvd with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩)
      · exact hm0_gt2 (1231 * p2 * d) (by rcases hd_dvd with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩)
      · exact hm0_gt3 (p1 * p2 * d) (by rcases hd_dvd with ⟨k, hk⟩; exact ⟨k, by rw [hk]; ring⟩)
  intro t ht1 ht2
  have htop : 3447 * 1231 * p1 ≤ 1231 + p1 + p2 + 1146 + (L1 p1).sum + (L2 p1 p2).sum := by
    rw [L2_sum]
    have h1 : 1149 * (1231 * p1) ≤ 1149 * (1231 * p2) :=
      Nat.mul_le_mul_left 1149 (Nat.mul_le_mul_left 1231 (le_of_lt hp12))
    have h2 : 1149 * (1231 * p2) ≤ 1149 * (p1 * p2) :=
      Nat.mul_le_mul_left 1149 (Nat.mul_le_mul_right p2 (by omega))
    omega
  obtain ⟨T, hT, hs⟩ := hcov2 t ht1 (le_trans ht2 htop)
  exact ⟨T, Finset.Subset.trans hT hsub_m0, hs⟩

/- ### Part 4: Multiplicative lifting and main theorem -/

private lemma prime_ge_1237 {p : ℕ} (hp : p.Prime) (h : 1233 ≤ p) : 1237 ≤ p := by
  by_contra hlt
  have : p < 1237 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_1249 {p : ℕ} (hp : p.Prime) (h : 1239 ≤ p) : 1249 ≤ p := by
  by_contra hlt
  have : p < 1249 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_1259 {p : ℕ} (hp : p.Prime) (h : 1251 ≤ p) : 1259 ≤ p := by
  by_contra hlt
  have : p < 1259 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma not_dvd_mul_small {q k r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hk_pos : 0 < k) (hk_lt : k < q) (hne : q ≠ r) : ¬ q ∣ k * r := by
  intro hd
  rcases hq.dvd_mul.mp hd with hk | hqr
  · have := Nat.le_of_dvd hk_pos hk; omega
  · exact hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr)

private lemma lift_all {p1 p2 p3 k0 k1 k2 a3 : ℕ}
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (hp1_1237 : 1237 ≤ p1) (hp1_hi : p1 < 1677)
    (hp2_1249 : 1249 ≤ p2) (hp2_hi : p2 < 2042)
    (hp3_hi : p3 < 5606) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) :
    ∀ t, 1158 ≤ t → t ≤ 3447 * 1231 * p1 * 1231 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 →
      ∃ T ⊆ (1155 * 1231 * p1 * p2 * 1231 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3).properDivisors,
        ∑ d ∈ T, d = t := by
  set m0 := 1155 * 1231 * p1 * p2
  set U0 := 3447 * 1231 * p1
  set m1 := m0 * 1231 ^ k0
  set m2 := m1 * p1 ^ k1
  set m3 := m2 * p2 ^ k2
  have hm0_pos : 0 < m0 := by dsimp only [m0]; positivity
  have hm1_pos : 0 < m1 := Nat.mul_pos hm0_pos (pow_pos (by decide) _)
  have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (pow_pos hp1_p.pos _)
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (pow_pos hp2_p.pos _)
  have hU0_ge : 5200000000 ≤ U0 := by
    dsimp only [U0]
    exact le_trans (by norm_num : 5200000000 ≤ 3447 * 1231 * 1237) (Nat.mul_le_mul_left (3447 * 1231) hp1_1237)
  have hp1231_p : Nat.Prime 1231 := by norm_num
  have hcov0 := m0_cover hp1_p hp2_p hp1_1237 hp1_hi hp2_1249 hp2_hi (by omega)
  -- Lift 1: 1231^k0 using B1 = insert p2 D1155
  have hB1_sub : ∀ b ∈ insert p2 D1155, b ∣ m0 ∧ ¬ 1231 ∣ b := by
    intro b hb
    simp only [Finset.mem_insert] at hb
    rcases hb with rfl | hd
    · refine ⟨⟨1155 * 1231 * p1, by dsimp only [m0]; ring⟩, fun hd => ?_⟩
      have := (Nat.prime_dvd_prime_iff_eq hp1231_p hp2_p).mp hd; omega
    · have hdl := mem_D1155_dvd_le hd
      have hpos : 0 < b := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
      exact ⟨dvd_trans hdl.1 ⟨1231 * p1 * p2, by dsimp only [m0]; ring⟩,
        fun h1231 => by have := Nat.le_of_dvd hpos h1231; omega⟩
  have hcov1 : ∀ t, 1158 ≤ t → t ≤ U0 * 1231 ^ k0 → ∃ T ⊆ m1.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow_gen (L0 := 1158) hm0_pos (by decide) hB1_sub
      (fun r hr1 hr2 => cov_one_shift hp2_1249 hp2_hi r hr1 (by omega))
      (by omega) hcov0 k0
  have hU1_ge : U0 ≤ U0 * 1231 ^ k0 := Nat.le_mul_of_pos_right U0 (pow_pos (by decide) _)
  -- Lift 2: p1^k1 using B2 = insert p2 (insert 1231 D1155)
  have hB2_sub : ∀ b ∈ insert p2 (insert 1231 D1155), b ∣ m1 ∧ ¬ p1 ∣ b := by
    intro b hb
    simp only [Finset.mem_insert] at hb
    rcases hb with rfl | rfl | hd
    · refine ⟨dvd_trans ⟨1155 * 1231 * p1, by dsimp only [m0]; ring⟩ ⟨1231 ^ k0, rfl⟩, fun hd => ?_⟩
      have := (Nat.prime_dvd_prime_iff_eq hp1_p hp2_p).mp hd; omega
    · refine ⟨dvd_trans ⟨1155 * p1 * p2, by dsimp only [m0]; ring⟩ ⟨1231 ^ k0, rfl⟩, fun hd => ?_⟩
      have := (Nat.prime_dvd_prime_iff_eq hp1_p hp1231_p).mp hd; omega
    · have hdl := mem_D1155_dvd_le hd
      have hpos : 0 < b := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
      exact ⟨dvd_trans (dvd_trans hdl.1 ⟨1231 * p1 * p2, by dsimp only [m0]; ring⟩) ⟨1231 ^ k0, rfl⟩,
        fun hp1d => by have := Nat.le_of_dvd hpos hp1d; omega⟩
  have hcov2 : ∀ t, 1158 ≤ t → t ≤ U0 * 1231 ^ k0 * p1 ^ k1 → ∃ T ⊆ m2.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_prime_pow_gen (L0 := 1158) hm1_pos (by omega) hB2_sub
      (fun r hr1 hr2 => cov_1231_y (by omega) hp2_hi r hr1 (by omega))
      (by omega) hcov1 k1
  have hU2_ge : U0 ≤ U0 * 1231 ^ k0 * p1 ^ k1 :=
    le_trans hU1_ge (Nat.le_mul_of_pos_right _ (pow_pos hp1_p.pos _))
  -- Lift 3: p2^k2
  have hcov3 : ∀ t, 1158 ≤ t → t ≤ U0 * 1231 ^ k0 * p1 ^ k1 * p2 ^ k2 → ∃ T ⊆ m3.properDivisors, ∑ d ∈ T, d = t := by
    have hm0_m2 : m0 ∣ m2 := dvd_trans ⟨1231 ^ k0, rfl⟩ ⟨p1 ^ k1, rfl⟩
    by_cases hgap : 1243 ≤ p1
    · have hB3_sub : ∀ b ∈ insert p1 (insert 1231 D1155), b ∣ m2 ∧ ¬ p2 ∣ b := by
        intro b hb
        simp only [Finset.mem_insert] at hb
        rcases hb with rfl | rfl | hd
        · refine ⟨dvd_trans ⟨1155 * 1231 * p2, by dsimp only [m0]; ring⟩ hm0_m2, fun hd => ?_⟩
          have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp hd; omega
        · refine ⟨dvd_trans ⟨1155 * p1 * p2, by dsimp only [m0]; ring⟩ hm0_m2, fun hd => ?_⟩
          have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1231_p).mp hd; omega
        · have hdl := mem_D1155_dvd_le hd
          have hpos : 0 < b := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
          exact ⟨dvd_trans (dvd_trans hdl.1 ⟨1231 * p1 * p2, by dsimp only [m0]; ring⟩) hm0_m2,
            fun hp2d => by have := Nat.le_of_dvd hpos hp2d; omega⟩
      exact cover_mul_prime_pow_gen (L0 := 1158) hm2_pos (by omega) hB3_sub
        (fun r hr1 hr2 => cov_1231_y hgap (by omega) r hr1 (by omega))
        (by omega) hcov2 k2
    · have hB3_sub : ∀ b ∈ insert (3 * p1) (insert (3 * 1231) D1155), b ∣ m2 ∧ ¬ p2 ∣ b := by
        intro b hb
        simp only [Finset.mem_insert] at hb
        rcases hb with rfl | rfl | hd
        · exact ⟨dvd_trans ⟨385 * 1231 * p2, by dsimp only [m0]; ring⟩ hm0_m2,
            not_dvd_mul_small hp2_p hp1_p (by decide) (by omega) (by omega)⟩
        · exact ⟨dvd_trans ⟨385 * p1 * p2, by dsimp only [m0]; ring⟩ hm0_m2,
            not_dvd_mul_small hp2_p hp1231_p (by decide) (by omega) (by omega)⟩
        · have hdl := mem_D1155_dvd_le hd
          have hpos : 0 < b := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
          exact ⟨dvd_trans (dvd_trans hdl.1 ⟨1231 * p1 * p2, by dsimp only [m0]; ring⟩) hm0_m2,
            fun hp2d => by have := Nat.le_of_dvd hpos hp2d; omega⟩
      exact cover_mul_prime_pow_gen (L0 := 3 * 1231 + 3) hm2_pos (by omega) hB3_sub
        (fun r hr1 hr2 => cov_two_mult (x := 3 * 1231) (y := 3 * p1)
          (by decide) (by omega) (by omega) r hr1 (by omega))
        (by omega) hcov2 k2
  have hU3_ge : U0 ≤ U0 * 1231 ^ k0 * p1 ^ k1 * p2 ^ k2 :=
    le_trans hU2_ge (Nat.le_mul_of_pos_right _ (pow_pos hp2_p.pos _))
  -- Lift 4: p3^a3 using B4 = insert (3 * 1231) S0 (covers [1158, 4 * 1231 + p1 + p2 + 1146], length >= 7399 > 5605)
  set B4 : Finset ℕ := insert (3 * 1231) (insert p2 (insert p1 (insert 1231 D1155)))
  have hB4_sub : ∀ b ∈ B4, b ∣ m3 ∧ ¬ p3 ∣ b := by
    intro b hb
    have hm0_m3 : m0 ∣ m3 := dvd_trans (dvd_trans ⟨1231 ^ k0, rfl⟩ ⟨p1 ^ k1, rfl⟩) ⟨p2 ^ k2, rfl⟩
    simp only [B4, Finset.mem_insert] at hb
    rcases hb with rfl | rfl | rfl | rfl | hd
    · exact ⟨dvd_trans ⟨385 * p1 * p2, by dsimp only [m0]; ring⟩ hm0_m3,
        not_dvd_mul_small hp3_p hp1231_p (by decide) (by omega) (by omega)⟩
    · refine ⟨dvd_trans ⟨1155 * 1231 * p1, by dsimp only [m0]; ring⟩ hm0_m3, fun hd => ?_⟩
      have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp hd; omega
    · refine ⟨dvd_trans ⟨1155 * 1231 * p2, by dsimp only [m0]; ring⟩ hm0_m3, fun hd => ?_⟩
      have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp hd; omega
    · refine ⟨dvd_trans ⟨1155 * p1 * p2, by dsimp only [m0]; ring⟩ hm0_m3, fun hd => ?_⟩
      have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1231_p).mp hd; omega
    · have hdl := mem_D1155_dvd_le hd
      have hpos : 0 < b := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
      exact ⟨dvd_trans (dvd_trans hdl.1 ⟨1231 * p1 * p2, by dsimp only [m0]; ring⟩) hm0_m3,
        fun hp3d => by have := Nat.le_of_dvd hpos hp3d; omega⟩
  have hB4_cov : ∀ r, 1158 ≤ r → r ≤ 1158 + p3 - 1 → ∃ T ⊆ B4, ∑ d ∈ T, d = r := by
    have hnot : 3 * 1231 ∉ insert p2 (insert p1 (insert 1231 D1155)) := by
      intro h
      simp only [Finset.mem_insert] at h
      rcases h with h | h | h | hd
      · omega
      · omega
      · omega
      · have := (mem_D1155_dvd_le hd).2; omega
    have hext := cover_insert_step hnot (by omega : 1158 + 3 * 1231 ≤ 1231 + p1 + p2 + 1146 + 1)
      (cov_seed_1231_p1_p2 hp1_1237 hp1_hi hp2_1249 hp2_hi (by omega))
    intro r hr1 hr2
    exact hext r hr1 (by omega)
  exact cover_mul_prime_pow_gen (L0 := 1158) hm3_pos (by omega) hB4_sub hB4_cov (by omega) hcov3 a3

private theorem h3_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1.H3 := by
  intro xs ys ⟨hslots, htail, hlen⟩ ⟨hprimes, hpw⟩ n _ hweird _
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨x1, e3⟩, xs1, hx1, h1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h1 with ⟨⟨x2, e5⟩, xs2, hx2, h2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h2 with ⟨⟨x3, e7⟩, xs3, hx3, h3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h3 with ⟨⟨x4, e11⟩, xs4, hx4, h4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h4 with ⟨⟨x5, e⟩, xs5, hx5, h5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp h5 with rfl
  have hx1_eq : x1 = 3 := hx1.2.1.symm
  have he3_eq : e3 = 1 := (hx1.2.2.2 rfl).symm
  have hx2_eq : x2 = 5 := hx2.2.1.symm
  have he5_eq : e5 = 1 := (hx2.2.2.2 rfl).symm
  have hx3_eq : x3 = 7 := hx3.2.1.symm
  have he7_eq : e7 = 1 := (hx3.2.2.2 rfl).symm
  have hx4_eq : x4 = 11 := hx4.2.1.symm
  have he11_eq : e11 = 1 := (hx4.2.2.2 rfl).symm
  have hx5_eq : x5 = 1231 := hx5.2.1.symm
  have he_lo : 1 ≤ e := hx5.2.2.1
  subst hx1_eq; subst he3_eq; subst hx2_eq; subst he5_eq; subst hx3_eq; subst he7_eq
  subst hx4_eq; subst he11_eq; subst hx5_eq
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨hp1_1233, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩ := htail
  have hp1_1237 : 1237 ≤ p1 := prime_ge_1237 hp1_p hp1_1233
  have hp2_1249 : 1249 ≤ p2 := prime_ge_1249 hp2_p (by omega)
  have hp3_1259 : 1259 ≤ p3 := prime_ge_1259 hp3_p (by omega)
  have hn_eq : n = 1155 * 1231 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1231 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have hsig := sum_divisors_pair_list _ hpw hprimes
    change ∑ d ∈ n.divisors, d = _ at hsig
    rw [hsig]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have h3s : sigmaPE 3 1 = 4 := by decide
    have h5s : sigmaPE 5 1 = 6 := by decide
    have h7s : sigmaPE 7 1 = 8 := by decide
    have h11s : sigmaPE 11 1 = 12 := by decide
    rw [h3s, h5s, h7s, h11s]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have : 0 < p1 ^ a1 := pow_pos hp1_p.pos a1
    have : 0 < p2 ^ a2 := pow_pos hp2_p.pos a2
    have : 0 < p3 ^ a3 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  obtain ⟨hp1_hi, hp2_hi, hp3_hi, hDel_lt⟩ :=
    tail_bounds_of_abundant hp1_1237 hp2_1249 hp3_1259 hp12 hp23 (by rw [← hn_eq, ← hsig_eq]; exact hAb_div)
  rw [← hn_eq, ← hsig_eq] at hDel_lt
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  -- Congruence Δ ≡ 6 (mod 12)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; omega
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨576 * sigmaPE 1231 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have h3_sig : 3 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨768 * sigmaPE 1231 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have h3_n : 3 ∣ n := by
    rw [hn_eq]; exact ⟨385 * 1231 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by ring⟩
  have hn_odd : Odd n := by
    rw [hn_eq]
    exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1231))).mul (Odd.pow hp1_odd)).mul
      (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
  have hΔ_mod12 : Δ % 12 = 6 := by
    rcases h4_sig with ⟨s4, hs4⟩
    rcases h3_sig with ⟨s3, hs3⟩
    rcases h3_n with ⟨n3, hn3⟩
    rcases hn_odd with ⟨no, hno⟩
    dsimp only [Δ]; omega
  -- Case split on Δ ≤ 1146 vs 1158 ≤ Δ
  by_cases hsmall : Δ ≤ 1146
  · have h3_le : 3 ≤ Δ := by omega
    obtain ⟨T, hT, hs⟩ := D1155_cov_lo Δ h3_le hsmall
    have hT_sub : T ⊆ n.properDivisors := by
      intro x hx
      have hx1155 := mem_D1155_dvd_le (hT hx)
      have hx_dvd : x ∣ n := dvd_trans hx1155.1 ⟨1231 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; ring⟩
      have hx_lt : x < n := by
        have h1231 : 1231 ≤ 1231 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1231) he_lo
        have hp1p : 1 ≤ p1 ^ a1 := pow_pos hp1_p.pos a1
        have hp2p : 1 ≤ p2 ^ a2 := pow_pos hp2_p.pos a2
        have hp3p : 1 ≤ p3 ^ a3 := pow_pos hp3_p.pos a3
        have h1 : 1155 * 1231 * 1 * 1 * 1 ≤ n := by
          rw [hn_eq]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 h1231) hp1p) hp2p) hp3p
        omega
      exact Nat.mem_properDivisors.mpr ⟨hx_dvd, hx_lt⟩
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT_sub hs)
  · have h1158 : 1158 ≤ Δ := by omega
    set m0 := 1155 * 1231 * p1 * p2
    set U0 := 3447 * 1231 * p1
    set k0 := e - 1
    set k1 := a1 - 1
    set k2 := a2 - 1
    have hn_m3 : m0 * 1231 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 = n := by
      have he_eq : 1231 * 1231 ^ k0 = 1231 ^ e := by rw [← pow_succ', Nat.sub_add_cancel he_lo]
      have ha1_eq : p1 * p1 ^ k1 = p1 ^ a1 := by rw [← pow_succ', Nat.sub_add_cancel ha1_pos]
      have ha2_eq : p2 * p2 ^ k2 = p2 ^ a2 := by rw [← pow_succ', Nat.sub_add_cancel ha2_pos]
      rw [hn_eq]; dsimp only [m0]
      calc 1155 * 1231 * p1 * p2 * 1231 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3
          = 1155 * (1231 * 1231 ^ k0) * (p1 * p1 ^ k1) * (p2 * p2 ^ k2) * p3 ^ a3 := by ring
        _ = 1155 * 1231 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by rw [he_eq, ha1_eq, ha2_eq]
    have hΔ_le_U : Δ ≤ U0 * 1231 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 := by
      have hratio : m0 ≤ 800 * U0 := by
        dsimp only [m0, U0]
        have h1 : 1155 * p2 ≤ 800 * 3447 := by omega
        calc 1155 * 1231 * p1 * p2 = (1155 * p2) * (1231 * p1) := by ring
          _ ≤ (800 * 3447) * (1231 * p1) := Nat.mul_le_mul_right _ h1
          _ = 800 * (3447 * 1231 * p1) := by ring
      have hn_le : n ≤ 800 * (U0 * 1231 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3) := by
        rw [← hn_m3]
        have hmul := Nat.mul_le_mul_right (1231 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3) hratio
        calc m0 * 1231 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3
            = m0 * (1231 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3) := by ring
          _ ≤ (800 * U0) * (1231 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3) := hmul
          _ = 800 * (U0 * 1231 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3) := by ring
      have h800 : 800 * Δ < n := hDel_lt
      omega
    obtain ⟨T, hT, hs⟩ := lift_all hp1_p hp2_p hp3_p hp1_1237 hp1_hi hp2_1249 hp2_hi hp3_hi hp12 hp23
      Δ h1158 hΔ_le_U
    rw [hn_m3] at hT
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)

end Erdos470Box1233H3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1.H3 :=
  Erdos470Box1233H3.h3_proof
