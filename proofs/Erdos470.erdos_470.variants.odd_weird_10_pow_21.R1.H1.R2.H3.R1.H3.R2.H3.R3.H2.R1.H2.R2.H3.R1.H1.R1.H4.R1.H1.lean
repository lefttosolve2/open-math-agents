import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H1:
-- hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction by @AndrewRegnier;
-- pure symbolic interval-coverage proof (zero enumeration) adapting our checked cutoff-1261
-- prefix-1259 sibling (R1.H2.R1.H1.R1.H3) with an unconditional [3672, 7800] seed S₀,
-- 5-element top chain L3 reaching 3459*1223*p₁, and two-step wide-residue Lift 4 covering p₃ ≤ 6406.

/-!
# Box Closure (`3^1, 5^1, 7^1, 11^1, 1223^(≥1)` and Three Primes `≥ 1225`) for Erdős #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1.H1`:
no odd weird `n < 10^21` (in fact, no odd weird `n` of any size) with prime-power factorization
`[(3, 1), (5, 1), (7, 1), (11, 1), (1223, e), (p₁, a₁), (p₂, a₂), (p₃, a₃)]`
and odd primes `1225 ≤ p₁ < p₂ < p₃` exists.

## Proof structure (pure symbolic coverage, zero DFS)
1. **Abundance bounds on tail primes & excess:**
   From `1225 ≤ p₁ < p₂ < p₃` prime, we obtain `1229 ≤ p₁`, `1231 ≤ p₂`, `1237 ≤ p₃`.
   Multiplicative abundance `2 * n < σ(n)` forces strict ordered tail caps
   `p₁ < 1682`, `p₂ < 2064`, `p₃ < 6407`, and `765 * Δ(n) < n` where `Δ(n) = σ(n) - 2 * n`.
2. **Congruence on excess & parity-aware small-excess closure (`Δ < 3672`):**
   Since `n` is odd, `3 ∣ n`, `4 ∣ σ(3) ∣ σ(n)`, and `3 ∣ σ(5) ∣ σ(n)`, we have `Δ(n) ≡ 6 (mod 12)`.
   In particular, `Δ(n) > 0` implies `3 ≤ Δ(n) ≤ 1146` or `1158 ≤ Δ(n)`, and `Δ(n) < 3672`
   implies `Δ(n) ≤ 3666`. Seven shifts of `D1155` by subsets of `{1223, p₁, p₂}` close every
   `1158 ≤ Δ(n) ≤ 3666` with `Δ(n) ≡ 6 (mod 12)` directly (covering `2370` via `p₂ + D1155_cov_lo`,
   `3606` via `p₁ + p₂ + D1155_cov_lo`, and `≥ 3618` via `1223 + p₁ + D1155_cov_hi`).
3. **Unconditional wide seed `[3672, 7800]` & 50-divisor chain to `U₀ = 3459 * 1223 * p₁`:**
   Starting from `S₀ = {p₁, 1223, 3*p₁, 3*1223} ∪ D1155` covering `[3672, 7800]` unconditionally
   for all `1229 ≤ p₁ ≤ 1681`, extending by `L0 = [p₂, 3*p₂]`, `L1(p₁)` (`28` divisors `1223*d, p₁*d`),
   `L2(p₁)` (`15` divisors `1223*p₁*d`), and `L3 = [1223*p₂, 3*1223*p₂, 5*1223*p₂, 1155*1223*p₁, 1155*1223*p₂]`
   covers `[3672, 3459 * 1223 * p₁]` inside `(1155 * 1223 * p₁ * p₂).properDivisors`.
4. **Multiplicative lifting across `1223^(e-1)`, `p₁^(a₁-1)`, `p₂^(a₂-1)`, `p₃^a₃`:**
   Lifts 1–3 (`q ≤ 2063 ≤ 2299`) use the universal two-case pair lift on `2299`-length blocks.
   Lift 4 (`q = p₃ ≤ 6406`) inserts `p₂` and `3*p₂` into `S₀` via two `cover_insert_step` calls,
   covering `[3672, 7800 + 4*p₂]` (length `4129 + 4*p₂ ≥ 9053 ≥ 6406`). All four lifts reach
   `[3672, U_n]` inside `n.properDivisors` with `n ≤ 765 * U_n` (from `1155 * 2063 ≤ 765 * 3459`),
   hence `Δ(n) ≤ U_n` and `n.Pseudoperfect`.
-/

namespace Erdos470Box1225P1223H1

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
    (2304 * sigmaPE 1223 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1155 * 1222 * (b1 - 1) * (b2 - 1) * (b3 - 1)) <
    (1155 * 1223 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1223 * b1 * b2 * b3) := by
  have he := sigmaPE_mul_sub_lt_of_le (b := 1223) (by decide) le_rfl e
  have ht1 := sigmaPE_mul_sub_lt_of_le hb1 h1 a1
  have ht2 := sigmaPE_mul_sub_lt_of_le hb2 h2 a2
  have ht3 := sigmaPE_mul_sub_lt_of_le hb3 h3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt he ht1) ht2) ht3
  have hsc := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE 1223 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1155 * 1222 * (b1 - 1) * (b2 - 1) * (b3 - 1))
      = (2304 * 1155) * ((((sigmaPE 1223 e * 1222) * (sigmaPE p1 a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((1223 ^ e * 1223) * (p1 ^ a1 * b1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hsc
    _ = (1155 * 1223 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1223 * b1 * b2 * b3) := by ring

private lemma tail_bounds_of_abundant {e p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1_1229 : 1229 ≤ p1) (hp2_1231 : 1231 ≤ p2) (hp3_1237 : 1237 ≤ p3)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (1155 * 1223 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE 1223 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p1 < 1682 ∧ p2 < 2064 ∧ p3 < 6407 ∧
    765 * (2304 * sigmaPE 1223 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 -
      2 * (1155 * 1223 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) <
      1155 * 1223 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
  set n := 1155 * 1223 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  set sn := 2304 * sigmaPE 1223 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
      (b1 := 1682) (b2 := 1684) (b3 := 1686) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by omega)
    have hconst : 2304 * 1223 * 1682 * 1684 * 1686 ≤ 2 * (1155 * 1222 * 1681 * 1683 * 1685) := by norm_num
    have hlt : sn * (1155 * 1222 * 1681 * 1683 * 1685) < (2 * n) * (1155 * 1222 * 1681 * 1683 * 1685) := by
      calc sn * (1155 * 1222 * 1681 * 1683 * 1685)
          < n * (2304 * 1223 * 1682 * 1684 * 1686) := hprod
        _ ≤ n * (2 * (1155 * 1222 * 1681 * 1683 * 1685)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (1155 * 1222 * 1681 * 1683 * 1685) := by ring
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
      (b1 := 1229) (b2 := 2064) (b3 := 2066) (by decide) (by decide) (by decide)
      hp1_1229 (by omega) (by omega)
    have hconst : 2304 * 1223 * 1229 * 2064 * 2066 ≤ 2 * (1155 * 1222 * 1228 * 2063 * 2065) := by norm_num
    have hlt : sn * (1155 * 1222 * 1228 * 2063 * 2065) < (2 * n) * (1155 * 1222 * 1228 * 2063 * 2065) := by
      calc sn * (1155 * 1222 * 1228 * 2063 * 2065)
          < n * (2304 * 1223 * 1229 * 2064 * 2066) := hprod
        _ ≤ n * (2 * (1155 * 1222 * 1228 * 2063 * 2065)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (1155 * 1222 * 1228 * 2063 * 2065) := by ring
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  · by_contra hge
    have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
      (b1 := 1229) (b2 := 1231) (b3 := 6407) (by decide) (by decide) (by decide)
      hp1_1229 hp2_1231 (by omega)
    have hconst : 2304 * 1223 * 1229 * 1231 * 6407 ≤ 2 * (1155 * 1222 * 1228 * 1230 * 6406) := by norm_num
    have hlt : sn * (1155 * 1222 * 1228 * 1230 * 6406) < (2 * n) * (1155 * 1222 * 1228 * 1230 * 6406) := by
      calc sn * (1155 * 1222 * 1228 * 1230 * 6406)
          < n * (2304 * 1223 * 1229 * 1231 * 6407) := hprod
        _ ≤ n * (2 * (1155 * 1222 * 1228 * 1230 * 6406)) := Nat.mul_le_mul_left n hconst
        _ = (2 * n) * (1155 * 1222 * 1228 * 1230 * 6406) := by ring
    have := Nat.lt_of_mul_lt_mul_right hlt
    omega
  · have hprod := abundance_product_bound (e := e) (p1 := p1) (a1 := a1) (p2 := p2) (a2 := a2) (p3 := p3) (a3 := a3)
      (b1 := 1229) (b2 := 1231) (b3 := 1237) (by decide) (by decide) (by decide)
      hp1_1229 hp2_1231 hp3_1237
    have hconst : 765 * (2304 * 1223 * 1229 * 1231 * 1237) ≤
        1531 * (1155 * 1222 * 1228 * 1230 * 1236) := by norm_num
    have hlt : (765 * sn) * (1155 * 1222 * 1228 * 1230 * 1236) <
        (1531 * n) * (1155 * 1222 * 1228 * 1230 * 1236) := by
      calc (765 * sn) * (1155 * 1222 * 1228 * 1230 * 1236)
          = 765 * (sn * (1155 * 1222 * 1228 * 1230 * 1236)) := by ring
        _ < 765 * (n * (2304 * 1223 * 1229 * 1231 * 1237)) := Nat.mul_lt_mul_of_pos_left hprod (by decide)
        _ = n * (765 * (2304 * 1223 * 1229 * 1231 * 1237)) := by ring
        _ ≤ n * (1531 * (1155 * 1222 * 1228 * 1230 * 1236)) := Nat.mul_le_mul_left n hconst
        _ = (1531 * n) * (1155 * 1222 * 1228 * 1230 * 1236) := by ring
    have h765 := Nat.lt_of_mul_lt_mul_right hlt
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

/- ### Part 3: Base `1155.divisors`, small-excess closure, symbolic chain, and lifting -/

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

private lemma cov_small_mid {p1 p2 : ℕ}
    (hp1_lo : 1229 ≤ p1) (hp1_hi : p1 < 1682) (hp1_odd : Odd p1)
    (hp2_lo : 1231 ≤ p2) (hp2_hi : p2 < 2064) (hp2_odd : Odd p2)
    (hp12 : p1 + 2 ≤ p2) :
    ∀ t, 1158 ≤ t → t ≤ 3666 → t % 12 = 6 →
      ∃ T ⊆ insert p2 (insert p1 (insert 1223 D1155)), ∑ d ∈ T, d = t := by
  intro t ht1 ht2 ht_mod
  have hp1_m2 : p1 % 2 = 1 := Nat.odd_iff.mp hp1_odd
  have hp2_m2 : p2 % 2 = 1 := Nat.odd_iff.mp hp2_odd
  let S : Finset ℕ := insert p2 (insert p1 (insert 1223 D1155))
  have hD_sub : D1155 ⊆ S := by
    intro z hz; simp only [S, Finset.mem_insert]; right; right; right; exact hz
  by_cases h1 : t ≤ 2301
  · obtain ⟨T, hT, hs⟩ := D1155_cov_hi t ht1 h1
    exact ⟨T, Finset.Subset.trans hT hD_sub, hs⟩
  · by_cases h2 : t ≤ 2369
    · obtain ⟨T, hT, hs⟩ := D1155_cov_lo (t - 1223) (by omega) (by omega)
      have hnot : 1223 ∉ T := fun h => not_mem_D1155_of_gt (by decide) (hT h)
      refine ⟨insert 1223 T, ?_, by rw [Finset.sum_insert hnot, hs]; omega⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzT
      · simp
      · exact hD_sub (hT hzT)
    · by_cases h3 : t ≤ 2380
      · obtain ⟨T, hT, hs⟩ := D1155_cov_lo (t - p2) (by omega) (by omega)
        have hnot : p2 ∉ T := fun h => not_mem_D1155_of_gt (by omega) (hT h)
        refine ⟨insert p2 T, ?_, by rw [Finset.sum_insert hnot, hs]; omega⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzT
        · simp
        · exact hD_sub (hT hzT)
      · by_cases h4 : t ≤ 3524
        · obtain ⟨T, hT, hs⟩ := D1155_cov_hi (t - 1223) (by omega) (by omega)
          have hnot : 1223 ∉ T := fun h => not_mem_D1155_of_gt (by decide) (hT h)
          refine ⟨insert 1223 T, ?_, by rw [Finset.sum_insert hnot, hs]; omega⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzT
          · simp
          · exact hD_sub (hT hzT)
        · by_cases h5 : t ≤ 1223 + p1 + 1146
          · obtain ⟨T, hT, hs⟩ := D1155_cov_lo (t - (1223 + p1)) (by omega) (by omega)
            have h1223_n : 1223 ∉ T := fun h => not_mem_D1155_of_gt (by decide) (hT h)
            have hp1_n : p1 ∉ insert 1223 T := fun h => by
              rcases Finset.mem_insert.mp h with hEq | hT2
              · omega
              · exact not_mem_D1155_of_gt (by omega) (hT hT2)
            refine ⟨insert p1 (insert 1223 T), ?_, by rw [Finset.sum_insert hp1_n, Finset.sum_insert h1223_n, hs]; omega⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz1
            · simp
            · rcases Finset.mem_insert.mp hz1 with rfl | hz2
              · simp
              · exact hD_sub (hT hz2)
          · by_cases h6 : t ≤ p1 + p2 + 1146
            · obtain ⟨T, hT, hs⟩ := D1155_cov_lo (t - (p1 + p2)) (by omega) (by omega)
              have hp1_n : p1 ∉ T := fun h => not_mem_D1155_of_gt (by omega) (hT h)
              have hp2_n : p2 ∉ insert p1 T := fun h => by
                rcases Finset.mem_insert.mp h with hEq | hT2
                · omega
                · exact not_mem_D1155_of_gt (by omega) (hT hT2)
              refine ⟨insert p2 (insert p1 T), ?_, by rw [Finset.sum_insert hp2_n, Finset.sum_insert hp1_n, hs]; omega⟩
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz1
              · simp
              · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                · simp
                · exact hD_sub (hT hz2)
            · obtain ⟨T, hT, hs⟩ := D1155_cov_hi (t - (1223 + p1)) (by omega) (by omega)
              have h1223_n : 1223 ∉ T := fun h => not_mem_D1155_of_gt (by decide) (hT h)
              have hp1_n : p1 ∉ insert 1223 T := fun h => by
                rcases Finset.mem_insert.mp h with hEq | hT2
                · omega
                · exact not_mem_D1155_of_gt (by omega) (hT hT2)
              refine ⟨insert p1 (insert 1223 T), ?_, by rw [Finset.sum_insert hp1_n, Finset.sum_insert h1223_n, hs]; omega⟩
              intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz1
              · simp
              · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                · simp
                · exact hD_sub (hT hz2)

private lemma cov_seed_3672 {p1 : ℕ} (hp1_lo : 1229 ≤ p1) (hp1_hi : p1 < 1682) :
    ∀ t, 3672 ≤ t → t ≤ 7800 →
      ∃ T ⊆ insert p1 (insert 1223 (insert (3 * p1) (insert (3 * 1223) D1155))), ∑ d ∈ T, d = t := by
  intro t ht1 ht2
  let S : Finset ℕ := insert p1 (insert 1223 (insert (3 * p1) (insert (3 * 1223) D1155)))
  have hD_sub : D1155 ⊆ S := by
    intro z hz; simp only [S, Finset.mem_insert]; right; right; right; right; exact hz
  by_cases h1 : t ≤ 4815
  · obtain ⟨T, hT, hs⟩ := D1155_cov_lo (t - 3 * 1223) (by omega) (by omega)
    have hnot : 3 * 1223 ∉ T := fun h => not_mem_D1155_of_gt (by decide) (hT h)
    refine ⟨insert (3 * 1223) T, ?_, by rw [Finset.sum_insert hnot, hs]; omega⟩
    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
    · simp
    · exact hD_sub (hT hzT)
  · by_cases h2 : t ≤ 4826
    · by_cases hp1_sm : p1 ≤ 1604
      · obtain ⟨T, hT, hs⟩ := D1155_cov_lo (t - 3 * p1) (by omega) (by omega)
        have hnot : 3 * p1 ∉ T := fun h => not_mem_D1155_of_gt (by omega) (hT h)
        refine ⟨insert (3 * p1) T, ?_, by rw [Finset.sum_insert hnot, hs]; omega⟩
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
        · simp
        · exact hD_sub (hT hzT)
      · obtain ⟨T, hT, hs⟩ := D1155_cov_hi (t - (1223 + p1)) (by omega) (by omega)
        have h1223_n : 1223 ∉ T := fun h => not_mem_D1155_of_gt (by decide) (hT h)
        have hp1_n : p1 ∉ insert 1223 T := fun h => by
          rcases Finset.mem_insert.mp h with hEq | hT2
          · omega
          · exact not_mem_D1155_of_gt (by omega) (hT hT2)
        refine ⟨insert p1 (insert 1223 T), ?_, by rw [Finset.sum_insert hp1_n, Finset.sum_insert h1223_n, hs]; omega⟩
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
        · simp
        · rcases Finset.mem_insert.mp hz1 with rfl | hz2
          · simp
          · exact hD_sub (hT hz2)
    · by_cases h3 : t ≤ 5970
      · obtain ⟨T, hT, hs⟩ := D1155_cov_hi (t - 3 * 1223) (by omega) (by omega)
        have hnot : 3 * 1223 ∉ T := fun h => not_mem_D1155_of_gt (by decide) (hT h)
        refine ⟨insert (3 * 1223) T, ?_, by rw [Finset.sum_insert hnot, hs]; omega⟩
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzT
        · simp
        · exact hD_sub (hT hzT)
      · by_cases h4 : t ≤ 3 * 1223 + p1 + 1146
        · obtain ⟨T, hT, hs⟩ := D1155_cov_lo (t - (3 * 1223 + p1)) (by omega) (by omega)
          have h30_n : 3 * 1223 ∉ T := fun h => not_mem_D1155_of_gt (by decide) (hT h)
          have hp1_n : p1 ∉ insert (3 * 1223) T := fun h => by
            rcases Finset.mem_insert.mp h with hEq | hT2
            · omega
            · exact not_mem_D1155_of_gt (by omega) (hT hT2)
          refine ⟨insert p1 (insert (3 * 1223) T), ?_, by rw [Finset.sum_insert hp1_n, Finset.sum_insert h30_n, hs]; omega⟩
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
          · simp
          · rcases Finset.mem_insert.mp hz1 with rfl | hz2
            · simp
            · exact hD_sub (hT hz2)
        · by_cases h4b : t ≤ 6049
          · obtain ⟨T, hT, hs⟩ := D1155_cov_lo (t - (1223 + 3 * p1)) (by omega) (by omega)
            have h31_n : 3 * p1 ∉ T := fun h => not_mem_D1155_of_gt (by omega) (hT h)
            have h0_n : 1223 ∉ insert (3 * p1) T := fun h => by
              rcases Finset.mem_insert.mp h with hEq | hT2
              · omega
              · exact not_mem_D1155_of_gt (by decide) (hT hT2)
            refine ⟨insert 1223 (insert (3 * p1) T), ?_, by rw [Finset.sum_insert h0_n, Finset.sum_insert h31_n, hs]; omega⟩
            intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
            · simp
            · rcases Finset.mem_insert.mp hz1 with rfl | hz2
              · simp
              · exact hD_sub (hT hz2)
          · by_cases h5 : t ≤ 7193
            · obtain ⟨T, hT, hs⟩ := D1155_cov_hi (t - 4 * 1223) (by omega) (by omega)
              have h30_n : 3 * 1223 ∉ T := fun h => not_mem_D1155_of_gt (by decide) (hT h)
              have h0_n : 1223 ∉ insert (3 * 1223) T := fun h => by
                rcases Finset.mem_insert.mp h with hEq | hT2
                · omega
                · exact not_mem_D1155_of_gt (by decide) (hT hT2)
              refine ⟨insert 1223 (insert (3 * 1223) T), ?_, by rw [Finset.sum_insert h0_n, Finset.sum_insert h30_n, hs]; omega⟩
              intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
              · simp
              · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                · simp
                · exact hD_sub (hT hz2)
            · by_cases h6 : t ≤ 4 * 1223 + p1 + 1146
              · obtain ⟨T, hT, hs⟩ := D1155_cov_lo (t - (4 * 1223 + p1)) (by omega) (by omega)
                have h30_n : 3 * 1223 ∉ T := fun h => not_mem_D1155_of_gt (by decide) (hT h)
                have h0_n : 1223 ∉ insert (3 * 1223) T := fun h => by
                  rcases Finset.mem_insert.mp h with hEq | hT2
                  · omega
                  · exact not_mem_D1155_of_gt (by decide) (hT hT2)
                have hp1_n : p1 ∉ insert 1223 (insert (3 * 1223) T) := fun h => by
                  rcases Finset.mem_insert.mp h with hEq | h1'
                  · omega
                  · rcases Finset.mem_insert.mp h1' with hEq2 | hT2
                    · omega
                    · exact not_mem_D1155_of_gt (by omega) (hT hT2)
                refine ⟨insert p1 (insert 1223 (insert (3 * 1223) T)), ?_,
                  by rw [Finset.sum_insert hp1_n, Finset.sum_insert h0_n, Finset.sum_insert h30_n, hs]; omega⟩
                intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
                · simp
                · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                  · simp
                  · rcases Finset.mem_insert.mp hz2 with rfl | hz3
                    · simp
                    · exact hD_sub (hT hz3)
              · by_cases h7 : t ≤ 4 * 1223 + p1 + 1157
                · by_cases hp1_sm : p1 ≤ 1604
                  · obtain ⟨T, hT, hs⟩ := D1155_cov_lo (t - (1223 + 4 * p1)) (by omega) (by omega)
                    have h31_n : 3 * p1 ∉ T := fun h => not_mem_D1155_of_gt (by omega) (hT h)
                    have h0_n : 1223 ∉ insert (3 * p1) T := fun h => by
                      rcases Finset.mem_insert.mp h with hEq | hT2
                      · omega
                      · exact not_mem_D1155_of_gt (by decide) (hT hT2)
                    have hp1_n : p1 ∉ insert 1223 (insert (3 * p1) T) := fun h => by
                      rcases Finset.mem_insert.mp h with hEq | h1'
                      · omega
                      · rcases Finset.mem_insert.mp h1' with hEq2 | hT2
                        · omega
                        · exact not_mem_D1155_of_gt (by omega) (hT hT2)
                    refine ⟨insert p1 (insert 1223 (insert (3 * p1) T)), ?_,
                      by rw [Finset.sum_insert hp1_n, Finset.sum_insert h0_n, Finset.sum_insert h31_n, hs]; omega⟩
                    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
                    · simp
                    · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                      · simp
                      · rcases Finset.mem_insert.mp hz2 with rfl | hz3
                        · simp
                        · exact hD_sub (hT hz3)
                  · obtain ⟨T, hT, hs⟩ := D1155_cov_hi (t - (1223 + 3 * p1)) (by omega) (by omega)
                    have h31_n : 3 * p1 ∉ T := fun h => not_mem_D1155_of_gt (by omega) (hT h)
                    have h0_n : 1223 ∉ insert (3 * p1) T := fun h => by
                      rcases Finset.mem_insert.mp h with hEq | hT2
                      · omega
                      · exact not_mem_D1155_of_gt (by decide) (hT hT2)
                    refine ⟨insert 1223 (insert (3 * p1) T), ?_, by rw [Finset.sum_insert h0_n, Finset.sum_insert h31_n, hs]; omega⟩
                    intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
                    · simp
                    · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                      · simp
                      · exact hD_sub (hT hz2)
                · obtain ⟨T, hT, hs⟩ := D1155_cov_hi (t - (4 * 1223 + p1)) (by omega) (by omega)
                  have h30_n : 3 * 1223 ∉ T := fun h => not_mem_D1155_of_gt (by decide) (hT h)
                  have h0_n : 1223 ∉ insert (3 * 1223) T := fun h => by
                    rcases Finset.mem_insert.mp h with hEq | hT2
                    · omega
                    · exact not_mem_D1155_of_gt (by decide) (hT hT2)
                  have hp1_n : p1 ∉ insert 1223 (insert (3 * 1223) T) := fun h => by
                    rcases Finset.mem_insert.mp h with hEq | h1'
                    · omega
                    · rcases Finset.mem_insert.mp h1' with hEq2 | hT2
                      · omega
                      · exact not_mem_D1155_of_gt (by omega) (hT hT2)
                  refine ⟨insert p1 (insert 1223 (insert (3 * 1223) T)), ?_,
                    by rw [Finset.sum_insert hp1_n, Finset.sum_insert h0_n, Finset.sum_insert h30_n, hs]; omega⟩
                  intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz1
                  · simp
                  · rcases Finset.mem_insert.mp hz1 with rfl | hz2
                    · simp
                    · rcases Finset.mem_insert.mp hz2 with rfl | hz3
                      · simp
                      · exact hD_sub (hT hz3)

private lemma cover_mul_pair_pow {m a b q U : ℕ}
    (hm : 0 < m) (hq_lo : 2 ≤ q) (hq_hi : q ≤ 2063)
    (ha_lo : 1223 ≤ a) (ha_hi : a ≤ 1681) (hb_lo : a + 2 ≤ b) (hb_hi : b ≤ 2063)
    (h1155 : 1155 * a * b ∣ m)
    (hq_p : q.Prime) (hq_na : ¬ q ∣ a) (hq_nb : ¬ q ∣ b) (hq_ge : 1223 ≤ q)
    (hU_lo : 11770 + 2063 * 3672 ≤ U + 1)
    (hcov : ∀ t, 3672 ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∀ t, 3672 ≤ t → t ≤ U * q ^ k →
      ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t := by
  have hq_n3 : ¬ q ∣ 3 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have hq_n7 : ¬ q ∣ 7 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  by_cases hba : 12 ≤ b - a
  · let B : Finset ℕ := insert b (insert a (insert (3 * a) D1155))
    have hD_sub : D1155 ⊆ B := by
      intro z hz; simp only [B, Finset.mem_insert]; right; right; right; exact hz
    have hB_sub : ∀ x ∈ B, x ∣ m ∧ ¬ q ∣ x := by
      intro x hx
      simp only [B, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | rfl | hd
      · exact ⟨dvd_trans ⟨1155 * a, by ring⟩ h1155, hq_nb⟩
      · exact ⟨dvd_trans ⟨1155 * b, by ring⟩ h1155, hq_na⟩
      · refine ⟨dvd_trans ⟨385 * b, by ring⟩ h1155, fun hd => ?_⟩
        rcases hq_p.dvd_mul.mp hd with h3 | ha
        · exact hq_n3 h3
        · exact hq_na ha
      · have hdl := mem_D1155_dvd_le hd
        have hpos : 0 < x := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
        exact ⟨dvd_trans (dvd_trans hdl.1 ⟨a * b, by ring⟩) h1155,
          fun hqd => by have := Nat.le_of_dvd hpos hqd; omega⟩
    have hB_cov : ∀ r, 4 * a + 3 ≤ r → r ≤ 4 * a + 3 + q - 1 → ∃ T ⊆ B, ∑ d ∈ T, d = r := by
      intro r hr1 hr2
      by_cases h1 : r ≤ 4 * a + 1146
      · obtain ⟨T, hT, hs⟩ := D1155_cov_lo (r - 4 * a) (by omega) (by omega)
        have h3a_n : 3 * a ∉ T := fun h => not_mem_D1155_of_gt (by omega) (hT h)
        have ha_n : a ∉ insert (3 * a) T := fun h => by
          rcases Finset.mem_insert.mp h with hEq | hT2
          · omega
          · exact not_mem_D1155_of_gt (by omega) (hT hT2)
        refine ⟨insert a (insert (3 * a) T), ?_, by rw [Finset.sum_insert ha_n, Finset.sum_insert h3a_n, hs]; omega⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · simp [B]
        · rcases Finset.mem_insert.mp hz1 with rfl | hz2
          · simp [B]
          · exact hD_sub (hT hz2)
      · by_cases h2 : r ≤ 4 * a + 1157
        · obtain ⟨T, hT, hs⟩ := D1155_cov_lo (r - (3 * a + b)) (by omega) (by omega)
          have h3a_n : 3 * a ∉ T := fun h => not_mem_D1155_of_gt (by omega) (hT h)
          have hb_n : b ∉ insert (3 * a) T := fun h => by
            rcases Finset.mem_insert.mp h with hEq | hT2
            · omega
            · exact not_mem_D1155_of_gt (by omega) (hT hT2)
          refine ⟨insert b (insert (3 * a) T), ?_, by rw [Finset.sum_insert hb_n, Finset.sum_insert h3a_n, hs]; omega⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · simp [B]
          · rcases Finset.mem_insert.mp hz1 with rfl | hz2
            · simp [B]
            · exact hD_sub (hT hz2)
        · obtain ⟨T, hT, hs⟩ := D1155_cov_hi (r - 4 * a) (by omega) (by omega)
          have h3a_n : 3 * a ∉ T := fun h => not_mem_D1155_of_gt (by omega) (hT h)
          have ha_n : a ∉ insert (3 * a) T := fun h => by
            rcases Finset.mem_insert.mp h with hEq | hT2
            · omega
            · exact not_mem_D1155_of_gt (by omega) (hT hT2)
          refine ⟨insert a (insert (3 * a) T), ?_, by rw [Finset.sum_insert ha_n, Finset.sum_insert h3a_n, hs]; omega⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · simp [B]
          · rcases Finset.mem_insert.mp hz1 with rfl | hz2
            · simp [B]
            · exact hD_sub (hT hz2)
    exact cover_mul_prime_pow_gen (L0 := 4 * a + 3) hm hq_lo hB_sub hB_cov
      (le_trans (Nat.add_le_add (by omega) (Nat.mul_le_mul_right 3672 hq_hi)) hU_lo) hcov
  · let B : Finset ℕ := insert (7 * b) (insert (7 * a) D1155)
    have hD_sub : D1155 ⊆ B := by
      intro z hz; simp only [B, Finset.mem_insert]; right; right; exact hz
    have hB_sub : ∀ x ∈ B, x ∣ m ∧ ¬ q ∣ x := by
      intro x hx
      simp only [B, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hd
      · refine ⟨dvd_trans ⟨165 * a, by ring⟩ h1155, fun hd => ?_⟩
        rcases hq_p.dvd_mul.mp hd with h7 | hb
        · exact hq_n7 h7
        · exact hq_nb hb
      · refine ⟨dvd_trans ⟨165 * b, by ring⟩ h1155, fun hd => ?_⟩
        rcases hq_p.dvd_mul.mp hd with h7 | ha
        · exact hq_n7 h7
        · exact hq_na ha
      · have hdl := mem_D1155_dvd_le hd
        have hpos : 0 < x := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
        exact ⟨dvd_trans (dvd_trans hdl.1 ⟨a * b, by ring⟩) h1155,
          fun hqd => by have := Nat.le_of_dvd hpos hqd; omega⟩
    have hB_cov : ∀ r, 7 * a + 3 ≤ r → r ≤ 7 * a + 3 + q - 1 → ∃ T ⊆ B, ∑ d ∈ T, d = r := by
      intro r hr1 hr2
      by_cases h1 : r ≤ 7 * a + 1146
      · obtain ⟨T, hT, hs⟩ := D1155_cov_lo (r - 7 * a) (by omega) (by omega)
        have h7a_n : 7 * a ∉ T := fun h => not_mem_D1155_of_gt (by omega) (hT h)
        refine ⟨insert (7 * a) T, ?_, by rw [Finset.sum_insert h7a_n, hs]; omega⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzT
        · simp [B]
        · exact hD_sub (hT hzT)
      · by_cases h2 : r ≤ 7 * a + 1157
        · obtain ⟨T, hT, hs⟩ := D1155_cov_lo (r - 7 * b) (by omega) (by omega)
          have h7b_n : 7 * b ∉ T := fun h => not_mem_D1155_of_gt (by omega) (hT h)
          refine ⟨insert (7 * b) T, ?_, by rw [Finset.sum_insert h7b_n, hs]; omega⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzT
          · simp [B]
          · exact hD_sub (hT hzT)
        · obtain ⟨T, hT, hs⟩ := D1155_cov_hi (r - 7 * a) (by omega) (by omega)
          have h7a_n : 7 * a ∉ T := fun h => not_mem_D1155_of_gt (by omega) (hT h)
          refine ⟨insert (7 * a) T, ?_, by rw [Finset.sum_insert h7a_n, hs]; omega⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hzT
          · simp [B]
          · exact hD_sub (hT hzT)
    exact cover_mul_prime_pow_gen (L0 := 7 * a + 3) hm hq_lo hB_sub hB_cov
      (le_trans (Nat.add_le_add (by omega) (Nat.mul_le_mul_right 3672 hq_hi)) hU_lo) hcov

private lemma cover_mul_seed_pow {m p1 p2 q U : ℕ}
    (hm : 0 < m)
    (hp1_lo : 1229 ≤ p1) (hp1_hi : p1 < 1682)
    (hp2_lo : 1231 ≤ p2) (hp2_hi : p2 < 2064) (hp12 : p1 + 2 ≤ p2)
    (hq_lo : 1237 ≤ q) (hq_hi : q < 6407)
    (h1155 : 1155 * 1223 * p1 * p2 ∣ m)
    (hq_p : q.Prime) (hq_n1223 : ¬ q ∣ 1223) (hq_np1 : ¬ q ∣ p1) (hq_np2 : ¬ q ∣ p2)
    (hU_lo : 3672 + 6406 * 3672 ≤ U + 1)
    (hcov : ∀ t, 3672 ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∀ t, 3672 ≤ t → t ≤ U * q ^ k →
      ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t := by
  have hq_n3 : ¬ q ∣ 3 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  let S0 : Finset ℕ := insert p1 (insert 1223 (insert (3 * p1) (insert (3 * 1223) D1155)))
  let B1 : Finset ℕ := insert p2 S0
  let B : Finset ℕ := insert (3 * p2) B1
  have hS0_cov := cov_seed_3672 hp1_lo hp1_hi
  have hp2_nS0 : p2 ∉ S0 := by
    intro h
    simp only [S0, Finset.mem_insert] at h
    rcases h with h1 | h2 | h3 | h4 | hd
    · omega
    · omega
    · omega
    · omega
    · exact not_mem_D1155_of_gt (by omega) hd
  have hB1_cov := cover_insert_step hp2_nS0 (by omega) hS0_cov
  have h3p2_nB1 : 3 * p2 ∉ B1 := by
    intro h
    simp only [B1, S0, Finset.mem_insert] at h
    rcases h with h1 | h2 | h3 | h4 | h5 | hd
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact not_mem_D1155_of_gt (by omega) hd
  have hB_cov_wide := cover_insert_step h3p2_nB1 (by omega) hB1_cov
  have hB_cov : ∀ r, 3672 ≤ r → r ≤ 3672 + q - 1 → ∃ T ⊆ B, ∑ d ∈ T, d = r :=
    fun r hr1 hr2 => hB_cov_wide r hr1 (by omega)
  have hB_sub : ∀ x ∈ B, x ∣ m ∧ ¬ q ∣ x := by
    intro x hx
    simp only [B, B1, S0, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hd
    · refine ⟨dvd_trans ⟨385 * 1223 * p1, by ring⟩ h1155, fun hd => ?_⟩
      rcases hq_p.dvd_mul.mp hd with h3 | hp2d
      · exact hq_n3 h3
      · exact hq_np2 hp2d
    · exact ⟨dvd_trans ⟨1155 * 1223 * p1, by ring⟩ h1155, hq_np2⟩
    · exact ⟨dvd_trans ⟨1155 * 1223 * p2, by ring⟩ h1155, hq_np1⟩
    · exact ⟨dvd_trans ⟨1155 * p1 * p2, by ring⟩ h1155, hq_n1223⟩
    · refine ⟨dvd_trans ⟨385 * 1223 * p2, by ring⟩ h1155, fun hd => ?_⟩
      rcases hq_p.dvd_mul.mp hd with h3 | hp1d
      · exact hq_n3 h3
      · exact hq_np1 hp1d
    · refine ⟨dvd_trans ⟨385 * p1 * p2, by ring⟩ h1155, fun hd => ?_⟩
      rcases hq_p.dvd_mul.mp hd with h3 | h1223d
      · exact hq_n3 h3
      · exact hq_n1223 h1223d
    · have hdl := mem_D1155_dvd_le hd
      have hpos : 0 < x := Nat.pos_of_dvd_of_pos hdl.1 (by decide)
      exact ⟨dvd_trans (dvd_trans hdl.1 ⟨1223 * p1 * p2, by ring⟩) h1155,
        fun hqd => by have := Nat.le_of_dvd hpos hqd; omega⟩
  exact cover_mul_prime_pow_gen (L0 := 3672) hm (by omega) hB_sub hB_cov
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right 3672 (by omega)) 3672) hU_lo) hcov

private def dRest2 : List ℕ :=
  [5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def dProp : List ℕ :=
  [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385]

private def L1 (p1 : ℕ) : List ℕ :=
  dRest2.flatMap (fun d => [1223 * d, p1 * d])

private def L2 (p1 : ℕ) : List ℕ :=
  dProp.map (fun d => 1223 * p1 * d)

private lemma L1_sum (p1 : ℕ) : (L1 p1).sum = 2300 * 1223 + 2300 * p1 := by
  simp only [L1, dRest2, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.sum_cons, List.sum_nil]
  ring

private lemma L2_sum (p1 : ℕ) : (L2 p1).sum = 1149 * (1223 * p1) := by
  simp only [L2, dProp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private lemma L1_nodup {p1 : ℕ} (hp1_p : p1.Prime) (hp1_1229 : 1229 ≤ p1) : (L1 p1).Nodup := by
  have hdisj_pair : ∀ d1 ∈ dRest2, ∀ d2 ∈ dRest2, 1223 * d1 ≠ p1 * d2 := by
    intro d1 hd1 d2 _ heq
    have hd1_le : d1 ≤ 1155 := by
      have hall : dRest2.all (fun x => decide (x ≤ 1155)) = true := by decide
      simpa using List.all_eq_true.mp hall d1 hd1
    have hd1_pos : 0 < d1 := by
      have hall : dRest2.all (fun x => decide (0 < x)) = true := by decide
      simpa using List.all_eq_true.mp hall d1 hd1
    have hp1_dvd : p1 ∣ 1223 * d1 := ⟨d2, heq⟩
    rcases hp1_p.dvd_mul.mp hp1_dvd with h1223 | hd
    · have := Nat.le_of_dvd (by decide) h1223; omega
    · have := Nat.le_of_dvd hd1_pos hd; omega
  have hdRest_nd : dRest2.Nodup := by decide
  have haux : ∀ L : List ℕ, L.Nodup → (∀ d ∈ L, d ∈ dRest2) →
      (L.flatMap (fun d => [1223 * d, p1 * d])).Nodup := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons d rest ih =>
      intro hnd hsub
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons]
      have hd_mem : d ∈ dRest2 := hsub d (List.mem_cons_self ..)
      have hrest_sub : ∀ x ∈ rest, x ∈ dRest2 := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
      refine ⟨?_, ?_, ih hnd.2 hrest_sub⟩
      · intro hm
        rcases List.mem_cons.mp hm with heq | hm2
        · exact hdisj_pair d hd_mem d hd_mem heq
        · rcases List.mem_flatMap.mp hm2 with ⟨d', hd', hm3⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3
          rcases hm3 with heq | heq
          · have : d = d' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 1223) heq
            subst this; exact hnd.1 hd'
          · exact hdisj_pair d hd_mem d' (hrest_sub d' hd') heq
      · intro hm2
        rcases List.mem_flatMap.mp hm2 with ⟨d', hd', hm3⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm3
        rcases hm3 with heq | heq
        · exact (hdisj_pair d' (hrest_sub d' hd') d hd_mem heq.symm)
        · have : d = d' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p1) heq
          subst this; exact hnd.1 hd'
  exact haux dRest2 hdRest_nd (fun _ h => h)

private lemma L2_nodup {p1 : ℕ} (hp1_pos : 0 < p1) : (L2 p1).Nodup := by
  have hnd : dProp.Nodup := by decide
  exact hnd.map (fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) hp1_pos) h)

private lemma L1_bounds {p1 : ℕ} (hp1_lo : 1229 ≤ p1) :
    ∀ x ∈ L1 p1, 6115 ≤ x ∧ x ≤ 1155 * p1 := by
  intro x hx
  rcases List.mem_flatMap.mp hx with ⟨d, hd, hmem⟩
  have hdb : 5 ≤ d ∧ d ≤ 1155 := by
    have hall : dRest2.all (fun y => decide (5 ≤ y) && decide (y ≤ 1155)) = true := by decide
    have h1 := List.all_eq_true.mp hall d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · constructor <;> nlinarith
  · constructor <;> nlinarith

private lemma L1_dvd {p1 : ℕ} : ∀ x ∈ L1 p1, x ∣ 1155 * 1223 * p1 := by
  intro x hx
  rcases List.mem_flatMap.mp hx with ⟨d, hd, hmem⟩
  have hd_dvd : d ∣ 1155 := by
    have hall : dRest2.all (fun y => decide (1155 % y == 0)) = true := by decide
    have h1 := List.all_eq_true.mp hall d hd
    simp only [decide_eq_true_eq, beq_iff_eq] at h1
    exact Nat.dvd_of_mod_eq_zero h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact dvd_trans (mul_dvd_mul_left 1223 hd_dvd) ⟨p1, by ring⟩
  · exact dvd_trans (mul_dvd_mul_left p1 hd_dvd) ⟨1223, by ring⟩

private lemma L2_bounds {p1 : ℕ} : ∀ x ∈ L2 p1, 1223 * p1 ≤ x ∧ x ≤ 385 * (1223 * p1) := by
  intro x hx
  rcases List.mem_map.mp hx with ⟨d, hd, rfl⟩
  have hdb : 1 ≤ d ∧ d ≤ 385 := by
    have hall : dProp.all (fun y => decide (1 ≤ y) && decide (y ≤ 385)) = true := by decide
    have h1 := List.all_eq_true.mp hall d hd
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1
  constructor <;> nlinarith

private lemma L0_chain {p2 : ℕ} (hp2_lo : 1231 ≤ p2) (hp2_hi : p2 < 2064) :
    ChainOk 3672 7800 [p2, 3 * p2] := by
  simp only [ChainOk]
  refine ⟨by omega, by omega, trivial⟩

private lemma L1_chain {p1 p2 : ℕ} (hp1_lo : 1229 ≤ p1) (hp1_hi : p1 < 1682) (hp2_lo : 1231 ≤ p2) :
    ChainOk 3672 (7800 + ([p2, 3 * p2] : List ℕ).sum) (L1 p1) := by
  simp only [List.sum_cons, List.sum_nil, add_zero, L1, dRest2, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, ChainOk]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩

private lemma L2_chain {p1 p2 : ℕ} (hp1_lo : 1229 ≤ p1) (hp1_hi : p1 < 1682) (hp2_lo : 1231 ≤ p2) :
    ChainOk 3672 (7800 + ([p2, 3 * p2] : List ℕ).sum + (L1 p1).sum) (L2 p1) := by
  rw [L1_sum]
  set P := 1223 * p1
  have hP_bd : 2 * P + 3672 ≤ 7800 + 2300 * 1223 + 2300 * p1 + 4 * p2 := by
    dsimp only [P]; nlinarith
  have hhi_eq : 7800 + ([p2, 3 * p2] : List ℕ).sum + (2300 * 1223 + 2300 * p1) =
      7800 + 2300 * 1223 + 2300 * p1 + 4 * p2 := by
    simp only [List.sum_cons, List.sum_nil, add_zero]; ring
  rw [hhi_eq]
  simp only [L2, dProp, List.map_cons, List.map_nil, ChainOk]
  change 3672 + P * 1 ≤ _ ∧ _
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, trivial⟩

private lemma L3_chain {p1 p2 : ℕ} (hp1_lo : 1229 ≤ p1) (hp1_hi : p1 < 1682)
    (hp2_lo : 1231 ≤ p2) (hp2_hi : p2 < 2064) :
    ChainOk 3672 (7800 + ([p2, 3 * p2] : List ℕ).sum + (L1 p1).sum + (L2 p1).sum)
      [1223 * p2, 3 * 1223 * p2, 5 * 1223 * p2, 1155 * 1223 * p1, 1155 * 1223 * p2] := by
  rw [L1_sum, L2_sum]
  simp only [List.sum_cons, List.sum_nil, add_zero, ChainOk]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, trivial⟩

private lemma m0_cover {p1 p2 : ℕ} (hp1_p : p1.Prime) (hp2_p : p2.Prime)
    (hp1_lo : 1229 ≤ p1) (hp1_hi : p1 < 1682)
    (hp2_lo : 1231 ≤ p2) (hp2_hi : p2 < 2064) (hp12 : p1 < p2) :
    ∀ t, 3672 ≤ t → t ≤ 3459 * 1223 * p1 →
      ∃ T ⊆ (1155 * 1223 * p1 * p2).properDivisors, ∑ d ∈ T, d = t := by
  set S0 : Finset ℕ := insert p1 (insert 1223 (insert (3 * p1) (insert (3 * 1223) D1155)))
  set L0 : List ℕ := [p2, 3 * p2]
  set L3 : List ℕ := [1223 * p2, 3 * 1223 * p2, 5 * 1223 * p2, 1155 * 1223 * p1, 1155 * 1223 * p2]
  set m0 := 1155 * 1223 * p1 * p2
  have hp2_ndvd_base : ¬ p2 ∣ 1155 * 1223 * p1 := by
    intro h
    rcases hp2_p.dvd_mul.mp h with h1 | hp1d
    · rcases hp2_p.dvd_mul.mp h1 with h1155 | h1223
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd (by decide) h1223; omega
    · have := Nat.le_of_dvd (by omega) hp1d; omega
  have hS0_cov := cov_seed_3672 hp1_lo hp1_hi
  have hL0_nd : L0.Nodup := by
    dsimp only [L0]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
    intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  have hL0_disj : ∀ x ∈ L0, x ∉ S0 := by
    intro x hx hxS
    simp only [L0, List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [S0, Finset.mem_insert] at hxS
    rcases hx with rfl | rfl <;> (
      rcases hxS with h1 | h2 | h3 | h4 | hd
      · omega
      · omega
      · omega
      · omega
      · have := (mem_D1155_dvd_le hd).2; omega)
  have hcov0 := cover_extend_list L0 S0 7800 hL0_nd hL0_disj (L0_chain hp2_lo hp2_hi) hS0_cov
  have hL1_disj : ∀ x ∈ L1 p1, x ∉ S0 ∪ L0.toFinset := by
    intro x hx hxU
    have hlo := (L1_bounds hp1_lo x hx).1
    rcases Finset.mem_union.mp hxU with hxS | hxL0
    · simp only [S0, Finset.mem_insert] at hxS
      rcases hxS with h1 | h2 | h3 | h4 | hd
      · omega
      · omega
      · omega
      · omega
      · have := (mem_D1155_dvd_le hd).2; omega
    · simp only [L0, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hxL0
      rcases hxL0 with rfl | rfl
      · omega
      · exact hp2_ndvd_base (dvd_trans ⟨3, by ring⟩ (L1_dvd _ hx))
  have hcov1 := cover_extend_list (L1 p1) (S0 ∪ L0.toFinset) (7800 + L0.sum)
    (L1_nodup hp1_p hp1_lo) hL1_disj (L1_chain hp1_lo hp1_hi hp2_lo) hcov0
  have hL2_disj : ∀ x ∈ L2 p1, x ∉ (S0 ∪ L0.toFinset) ∪ (L1 p1).toFinset := by
    intro x hx hxU
    have hlo := (L2_bounds x hx).1
    rcases Finset.mem_union.mp hxU with hx1 | hxL1
    · rcases Finset.mem_union.mp hx1 with hxS | hxL0
      · simp only [S0, Finset.mem_insert] at hxS
        rcases hxS with h1 | h2 | h3 | h4 | hd
        · omega
        · omega
        · omega
        · omega
        · have := (mem_D1155_dvd_le hd).2; omega
      · simp only [L0, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hxL0
        rcases hxL0 with h1 | h2 <;> omega
    · have hhi := (L1_bounds hp1_lo x (List.mem_toFinset.mp hxL1)).2
      omega
  have hcov2 := cover_extend_list (L2 p1) ((S0 ∪ L0.toFinset) ∪ (L1 p1).toFinset) (7800 + L0.sum + (L1 p1).sum)
    (L2_nodup (by omega)) hL2_disj (L2_chain hp1_lo hp1_hi hp2_lo) hcov1
  have hL3_nd : L3.Nodup := by
    dsimp only [L3]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩⟩
    · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h1 | h2 | h3 | h4 <;> nlinarith
    · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h1 | h2 | h3 <;> nlinarith
    · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h1 | h2 <;> nlinarith
    · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; nlinarith
  have hd_dvd_base : ∀ z ∈ ((S0 ∪ L0.toFinset) ∪ (L1 p1).toFinset) ∪ (L2 p1).toFinset,
      z ∣ 1155 * 1223 * p1 ∨ z = p2 ∨ z = 3 * p2 := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hzL2
    · rcases Finset.mem_union.mp hz1 with hz2 | hzL1
      · rcases Finset.mem_union.mp hz2 with hzS | hzL0
        · simp only [S0, Finset.mem_insert] at hzS
          rcases hzS with rfl | rfl | rfl | rfl | hd
          · exact Or.inl ⟨1155 * 1223, by ring⟩
          · exact Or.inl ⟨1155 * p1, by ring⟩
          · exact Or.inl ⟨385 * 1223, by ring⟩
          · exact Or.inl ⟨385 * p1, by ring⟩
          · exact Or.inl (dvd_trans (mem_D1155_dvd_le hd).1 ⟨1223 * p1, by ring⟩)
        · simp only [L0, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hzL0
          rcases hzL0 with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      · exact Or.inl (L1_dvd z (List.mem_toFinset.mp hzL1))
    · rcases List.mem_map.mp (List.mem_toFinset.mp hzL2) with ⟨d, hd, rfl⟩
      have hd_dvd : d ∣ 1155 := by
        have hall : dProp.all (fun y => decide (1155 % y == 0)) = true := by decide
        have h1 := List.all_eq_true.mp hall d hd
        simp only [decide_eq_true_eq, beq_iff_eq] at h1
        exact Nat.dvd_of_mod_eq_zero h1
      rcases hd_dvd with ⟨k, hk⟩
      exact Or.inl ⟨k, by rw [hk]; ring⟩
  have hL3_disj : ∀ x ∈ L3, x ∉ ((S0 ∪ L0.toFinset) ∪ (L1 p1).toFinset) ∪ (L2 p1).toFinset := by
    intro x hx hxU
    simp only [L3, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rcases hd_dvd_base _ hxU with hdvd | hEq | hEq
      · exact hp2_ndvd_base (dvd_trans ⟨1223, by ring⟩ hdvd)
      · nlinarith
      · nlinarith
    · rcases hd_dvd_base _ hxU with hdvd | hEq | hEq
      · exact hp2_ndvd_base (dvd_trans ⟨3 * 1223, by ring⟩ hdvd)
      · nlinarith
      · nlinarith
    · rcases hd_dvd_base _ hxU with hdvd | hEq | hEq
      · exact hp2_ndvd_base (dvd_trans ⟨5 * 1223, by ring⟩ hdvd)
      · nlinarith
      · nlinarith
    · rcases Finset.mem_union.mp hxU with hx1 | hxL2
      · rcases Finset.mem_union.mp hx1 with hx2 | hxL1
        · rcases Finset.mem_union.mp hx2 with hxS | hxL0
          · simp only [S0, Finset.mem_insert] at hxS
            rcases hxS with h1 | h2 | h3 | h4 | hd
            · omega
            · omega
            · omega
            · omega
            · have := (mem_D1155_dvd_le hd).2; omega
          · simp only [L0, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hxL0
            rcases hxL0 with h1 | h2 <;> omega
        · have hhi := (L1_bounds hp1_lo _ (List.mem_toFinset.mp hxL1)).2; omega
      · have hhi := (L2_bounds _ (List.mem_toFinset.mp hxL2)).2; omega
    · rcases hd_dvd_base _ hxU with hdvd | hEq | hEq
      · exact hp2_ndvd_base (dvd_trans ⟨1155 * 1223, by ring⟩ hdvd)
      · nlinarith
      · nlinarith
  have hcov3 := cover_extend_list L3 (((S0 ∪ L0.toFinset) ∪ (L1 p1).toFinset) ∪ (L2 p1).toFinset)
    (7800 + L0.sum + (L1 p1).sum + (L2 p1).sum)
    hL3_nd hL3_disj (L3_chain hp1_lo hp1_hi hp2_lo hp2_hi) hcov2
  have hsub_m0 : ((((S0 ∪ L0.toFinset) ∪ (L1 p1).toFinset) ∪ (L2 p1).toFinset) ∪ L3.toFinset) ⊆ m0.properDivisors := by
    have hm0_gt : ∀ z : ℕ, z ∣ 1155 * 1223 * p1 → z ∈ m0.properDivisors := fun z hz => by
      have hz_le : z ≤ 1155 * 1223 * p1 := Nat.le_of_dvd (by positivity) hz
      have hz_lt : z < m0 := by dsimp only [m0]; nlinarith
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hz ⟨p2, rfl⟩, hz_lt⟩
    intro z hz
    rcases Finset.mem_union.mp hz with hzBase | hzL3
    · rcases hd_dvd_base z hzBase with hdvd | rfl | rfl
      · exact hm0_gt z hdvd
      · exact Nat.mem_properDivisors.mpr ⟨⟨1155 * 1223 * p1, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨⟨385 * 1223 * p1, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
    · simp only [L3, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hzL3
      rcases hzL3 with rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_properDivisors.mpr ⟨⟨1155 * p1, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨⟨385 * p1, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
      · exact Nat.mem_properDivisors.mpr ⟨⟨231 * p1, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
      · exact hm0_gt (1155 * 1223 * p1) dvd_rfl
      · exact Nat.mem_properDivisors.mpr ⟨⟨p1, by dsimp only [m0]; ring⟩, by dsimp only [m0]; nlinarith⟩
  intro t ht1 ht2
  have htop : 3459 * 1223 * p1 ≤ 7800 + L0.sum + (L1 p1).sum + (L2 p1).sum + L3.sum := by
    rw [L2_sum]
    simp only [L3, List.sum_cons, List.sum_nil, add_zero]
    have h1155 : 1155 * 1223 * p1 ≤ 1155 * 1223 * p2 := Nat.mul_le_mul_left (1155 * 1223) (le_of_lt hp12)
    omega
  obtain ⟨T, hT, hs⟩ := hcov3 t ht1 (le_trans ht2 htop)
  exact ⟨T, Finset.Subset.trans hT hsub_m0, hs⟩

/- ### Part 4: Main theorem -/

private lemma prime_ge_1229 {p : ℕ} (hp : p.Prime) (h : 1225 ≤ p) : 1229 ≤ p := by
  by_contra hlt
  have : p < 1229 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_1237 {p : ℕ} (hp : p.Prime) (h : 1233 ≤ p) : 1237 ≤ p := by
  by_contra hlt
  have : p < 1237 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private theorem h1_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1.H1 := by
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
  have hx5_eq : x5 = 1223 := hx5.2.1.symm
  have he_lo : 1 ≤ e := hx5.2.2.1
  subst hx1_eq; subst he3_eq; subst hx2_eq; subst he5_eq; subst hx3_eq; subst he7_eq
  subst hx4_eq; subst he11_eq; subst hx5_eq
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨hp1_1225, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩ := htail
  have hp1_1229 : 1229 ≤ p1 := prime_ge_1229 hp1_p hp1_1225
  have hp2_1231 : 1231 ≤ p2 := by omega
  have hp3_1237 : 1237 ≤ p3 := prime_ge_1237 hp3_p (by omega)
  have hn_eq : n = 1155 * 1223 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE 1223 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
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
    tail_bounds_of_abundant hp1_1229 hp2_1231 hp3_1237 hp12 hp23 (by rw [← hn_eq, ← hsig_eq]; exact hAb_div)
  rw [← hn_eq, ← hsig_eq] at hDel_lt
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  -- Congruence Δ ≡ 6 (mod 12)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; omega
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨576 * sigmaPE 1223 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have h3_sig : 3 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]; exact ⟨768 * sigmaPE 1223 e * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have h3_n : 3 ∣ n := by
    rw [hn_eq]; exact ⟨385 * 1223 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by ring⟩
  have hn_odd : Odd n := by
    rw [hn_eq]
    exact ((((by decide : Odd 1155).mul (Odd.pow (by decide : Odd 1223))).mul (Odd.pow hp1_odd)).mul
      (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
  have hΔ_mod12 : Δ % 12 = 6 := by
    rcases h4_sig with ⟨s4, hs4⟩
    rcases h3_sig with ⟨s3, hs3⟩
    rcases h3_n with ⟨n3, hn3⟩
    rcases hn_odd with ⟨no, hno⟩
    dsimp only [Δ]; omega
  have h1223_ge : 1223 ≤ 1223 ^ e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 1223) he_lo
  have hp1_ge : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos
  have hp2_ge : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_ge : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hn_ge_big : 1155 * 1223 * p1 * p2 * p3 ≤ n := by
    rw [hn_eq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1155 h1223_ge) hp1_ge) hp2_ge) hp3_ge
  have hSsmall_sub : insert p2 (insert p1 (insert 1223 D1155)) ⊆ n.properDivisors := by
    have h_of_dvd_le : ∀ x : ℕ, x ∣ n → x ≤ 2064 → x ∈ n.properDivisors := fun x hxd hxle => by
      have hn_gt : 2064 < n := by
        have h1 : 1155 * 1223 * 1229 * 1231 * 1237 ≤ 1155 * 1223 * p1 * p2 * p3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (1155 * 1223) hp1_1229) hp2_1231) hp3_1237
        omega
      exact Nat.mem_properDivisors.mpr ⟨hxd, by omega⟩
    intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with h2 | h1 | h0 | hd
    · rw [h2]; exact h_of_dvd_le p2
        (by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p2 (by omega)) _) _) (by omega)
    · rw [h1]; exact h_of_dvd_le p1
        (by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p1 (by omega)) _) _) _) (by omega)
    · rw [h0]; exact h_of_dvd_le 1223
        (by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 1223 (by omega)) _) _) _) _) (by omega)
    · have hdl := mem_D1155_dvd_le hd
      exact h_of_dvd_le x (dvd_trans hdl.1 ⟨1223 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; ring⟩) (by omega)
  -- Case split on Δ ≤ 1146 vs 1158 ≤ Δ ≤ 3671 (hence ≤ 3666 by Δ % 12 = 6) vs 3672 ≤ Δ
  by_cases hsmall : Δ ≤ 1146
  · have h3_le : 3 ≤ Δ := by omega
    obtain ⟨T, hT, hs⟩ := D1155_cov_lo Δ h3_le hsmall
    have hT_sub : T ⊆ n.properDivisors := by
      intro x hx
      apply hSsmall_sub
      simp only [Finset.mem_insert]; right; right; right; exact hT hx
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT_sub hs)
  · by_cases hmid : Δ ≤ 3671
    · have h1158 : 1158 ≤ Δ := by omega
      have h3666 : Δ ≤ 3666 := by omega
      obtain ⟨T, hT, hs⟩ := cov_small_mid hp1_1229 hp1_hi hp1_odd hp2_1231 hp2_hi hp2_odd hp12 Δ h1158 h3666 hΔ_mod12
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div (Finset.Subset.trans hT hSsmall_sub) hs)
    · have h3672 : 3672 ≤ Δ := by omega
      set m0 := 1155 * 1223 * p1 * p2
      set U0 := 3459 * 1223 * p1
      set k0 := e - 1
      set k1 := a1 - 1
      set k2 := a2 - 1
      set m1 := m0 * 1223 ^ k0
      set m2 := m1 * p1 ^ k1
      set m3 := m2 * p2 ^ k2
      have hm0_pos : 0 < m0 := by dsimp only [m0]; positivity
      have hm1_pos : 0 < m1 := Nat.mul_pos hm0_pos (pow_pos (by decide) _)
      have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (pow_pos hp1_p.pos _)
      have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (pow_pos hp2_p.pos _)
      have hcov0 := m0_cover hp1_p hp2_p hp1_1229 hp1_hi hp2_1231 hp2_hi (by omega)
      have hU0_ge : 5199108753 ≤ U0 := by
        dsimp only [U0]; exact le_trans (by norm_num) (Nat.mul_le_mul_left (3459 * 1223) hp1_1229)
      have hp1223_p : Nat.Prime 1223 := by norm_num
      have hndvd_pr : ∀ {p q : ℕ}, p.Prime → q.Prime → p ≠ q → ¬ p ∣ q := fun hp hq hne hd =>
        hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
      -- Lift 1: 1223^k0 using pair (p1, p2)
      have hcov1 : ∀ t, 3672 ≤ t → t ≤ U0 * 1223 ^ k0 → ∃ T ⊆ m1.properDivisors, ∑ d ∈ T, d = t :=
        cover_mul_pair_pow hm0_pos (by decide) (by decide) (by omega) (by omega) hp12 (by omega)
          ⟨1223, by dsimp only [m0]; ring⟩ hp1223_p
          (hndvd_pr hp1223_p hp1_p (by omega)) (hndvd_pr hp1223_p hp2_p (by omega)) le_rfl (by omega) hcov0 k0
      have hU1_ge : U0 ≤ U0 * 1223 ^ k0 := Nat.le_mul_of_pos_right U0 (pow_pos (by decide) _)
      -- Lift 2: p1^k1 using pair (1223, p2)
      have hcov2 : ∀ t, 3672 ≤ t → t ≤ U0 * 1223 ^ k0 * p1 ^ k1 → ∃ T ⊆ m2.properDivisors, ∑ d ∈ T, d = t :=
        cover_mul_pair_pow hm1_pos (by omega) (by omega) le_rfl (by decide) (by omega) (by omega)
          (dvd_trans ⟨p1, by dsimp only [m0]; ring⟩ ⟨1223 ^ k0, rfl⟩) hp1_p
          (hndvd_pr hp1_p hp1223_p (by omega)) (hndvd_pr hp1_p hp2_p (by omega)) (by omega) (by omega) hcov1 k1
      have hU2_ge : U0 ≤ U0 * 1223 ^ k0 * p1 ^ k1 :=
        le_trans hU1_ge (Nat.le_mul_of_pos_right _ (pow_pos hp1_p.pos _))
      -- Lift 3: p2^k2 using pair (1223, p1)
      have hcov3 : ∀ t, 3672 ≤ t → t ≤ U0 * 1223 ^ k0 * p1 ^ k1 * p2 ^ k2 → ∃ T ⊆ m3.properDivisors, ∑ d ∈ T, d = t :=
        cover_mul_pair_pow hm2_pos (by omega) (by omega) le_rfl (by decide) (by omega) (by omega)
          (dvd_trans ⟨p2, rfl⟩ (dvd_trans ⟨1223 ^ k0, rfl⟩ ⟨p1 ^ k1, rfl⟩)) hp2_p
          (hndvd_pr hp2_p hp1223_p (by omega)) (hndvd_pr hp2_p hp1_p (by omega)) (by omega) (by omega) hcov2 k2
      have hU3_ge : U0 ≤ U0 * 1223 ^ k0 * p1 ^ k1 * p2 ^ k2 :=
        le_trans hU2_ge (Nat.le_mul_of_pos_right _ (pow_pos hp2_p.pos _))
      -- Lift 4: p3^a3 using wide seed block S0 ∪ {p2, 3*p2} (length ≥ 9053 ≥ 6406)
      have hcov4 : ∀ t, 3672 ≤ t → t ≤ U0 * 1223 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 →
          ∃ T ⊆ (m3 * p3 ^ a3).properDivisors, ∑ d ∈ T, d = t :=
        cover_mul_seed_pow hm3_pos hp1_1229 hp1_hi hp2_1231 hp2_hi hp12 hp3_1237 hp3_hi
          (dvd_trans (dvd_trans ⟨1223 ^ k0, rfl⟩ ⟨p1 ^ k1, rfl⟩) ⟨p2 ^ k2, rfl⟩) hp3_p
          (hndvd_pr hp3_p hp1223_p (by omega)) (hndvd_pr hp3_p hp1_p (by omega)) (hndvd_pr hp3_p hp2_p (by omega))
          (by omega) hcov3 a3
      have hn_m3 : m3 * p3 ^ a3 = n := by
        have he_eq : 1223 * 1223 ^ k0 = 1223 ^ e := by rw [← pow_succ', Nat.sub_add_cancel he_lo]
        have ha1_eq : p1 * p1 ^ k1 = p1 ^ a1 := by rw [← pow_succ', Nat.sub_add_cancel ha1_pos]
        have ha2_eq : p2 * p2 ^ k2 = p2 ^ a2 := by rw [← pow_succ', Nat.sub_add_cancel ha2_pos]
        rw [hn_eq]; dsimp only [m3, m2, m1, m0]
        calc 1155 * 1223 * p1 * p2 * 1223 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3
            = 1155 * (1223 * 1223 ^ k0) * (p1 * p1 ^ k1) * (p2 * p2 ^ k2) * p3 ^ a3 := by ring
          _ = 1155 * 1223 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by rw [he_eq, ha1_eq, ha2_eq]
      have hΔ_le_U : Δ ≤ U0 * 1223 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3 := by
        have hratio : m0 ≤ 765 * U0 := by
          dsimp only [m0, U0]
          have h1 : 1155 * p2 ≤ 765 * 3459 := by omega
          calc 1155 * 1223 * p1 * p2 = (1155 * p2) * (1223 * p1) := by ring
            _ ≤ (765 * 3459) * (1223 * p1) := Nat.mul_le_mul_right _ h1
            _ = 765 * (3459 * 1223 * p1) := by ring
        have hn_le : n ≤ 765 * (U0 * 1223 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3) := by
          rw [← hn_m3]
          dsimp only [m3, m2, m1]
          have hmul := Nat.mul_le_mul_right (1223 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3) hratio
          calc m0 * 1223 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3
              = m0 * (1223 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3) := by ring
            _ ≤ (765 * U0) * (1223 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3) := hmul
            _ = 765 * (U0 * 1223 ^ k0 * p1 ^ k1 * p2 ^ k2 * p3 ^ a3) := by ring
        have h765 : 765 * Δ < n := hDel_lt
        omega
      obtain ⟨T, hT, hs⟩ := hcov4 Δ h3672 hΔ_le_U
      rw [hn_m3] at hT
      exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)

end Erdos470Box1225P1223H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H4_R1.H1 :=
  Erdos470Box1225P1223H1.h1_proof
