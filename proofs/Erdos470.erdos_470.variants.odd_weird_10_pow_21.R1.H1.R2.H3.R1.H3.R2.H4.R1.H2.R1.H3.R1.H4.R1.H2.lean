import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H3.R1.H4.R1.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H3.R1.H4.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction PR #230556 by @AndrewRegnier;
-- adapts the audited pure-ℕ sigmaPE, cofactor interval-coverage lifting, and certified DFS framework
-- from @bdolan02 cutoff-61 sibling PR #232505.

/-!
# Box Closure (`3^(≥3), 7^1, 17^2, 19^(≥1), 29^(≥1)` and Three Primes `≥ 63`) for Erdős #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H4_R1.H2`:
no weird `n < 10^21` with every proper divisor deficient can have prime-power factorization
`[(3, e₃), (7, 1), (17, 2), (19, e₁₉), (29, e₂₉), (p₁, a₁), (p₂, a₂), (p₃, a₃)]`
with `3 ≤ e₃`, `1 ≤ e₁₉`, `1 ≤ e₂₉`, and odd primes `63 ≤ p₁ < p₂ < p₃`.

## Proof structure
1. **Prefix abundance cap & minimum tail primes:** Unpacks the exact prefix and certifies
   `67 ≤ p₁`, `71 ≤ p₂`, `73 ≤ p₃`, prefix ratio upper bound `169157 / 84966`, and `p₁ < 655`,
   plus product caps `3 ≤ e₃ ≤ 19`, `1 ≤ e₁₉ ≤ 7`, `1 ≤ e₂₉ ≤ 6`.
2. **Seed `M = 30,096,171` interval coverage & unified multiplicative lifting:**
   Certifies via `decide +kernel` that the `95` proper divisors of `M` (sum `28,847,829`)
   cover `[3, 4]`, `[7, 13]`, and `[16, 28,847,813]` (beginning from `[16, 494]` with minimum
   greedy slack `346`). Lifts `[16, 28,847,813]` across `3^(e₃-3)`, `19^(e₁₉-1)`, `29^(e₂₉-1)`
   using certified cofactor blocks `cof3 = [19, 17, 1]`, `cof19 = [27, 21, 17, 9, 7, 3, 1]`,
   `cof29 = [21, 19, 17, 9, 7, 3, 1]`, and across `p₁^a₁`, `p₂^a₂`, `p₃^a₃` to cover
   `[16, (28,847,813 / 30,096,171) * n]`. Combined with `n / 3` deficiency (`39 * σ(n) < 80 * n`),
   `8 ∣ σ(n)` (from `7^1`), and `n.Weird`, this forces `Δ(n) = σ(n) - 2 * n ∈ {2, 6, 14}`.
   Since `307 = σ(17²) ∣ σ(n)`, `307` cannot divide `n`, and for any odd `d ∣ n` and `s ∣ σ(n)`,
   `gcd(d, s) ∈ {1, 3, 7}`.
3. **O(1) leaf exclusion & 10 balanced kernel DFS shards:**
   For `a₃ = 1`, `Δ ∈ {2, 6, 14}` forces `D₇ ∣ (sd₇ - Δ)` with `p₃ = (sd₇ - Δ) / D₇`.
   For `a₃ ≥ 2`, abundance and `Δ ≤ 14 < sd₇` uniquely pin `p₃ = sd₇ / D₇ + 1`.
   A sieve-certified pool of `2,751` primes in `[67, 25097] \ {307}` and `10` balanced
   `decide +kernel` shards (`47,776` total 7-prime nodes, `≤ 6,635` per shard) verify
   zero surviving candidates.
-/

namespace Erdos470Box17Sq63H2

private def LIMIT : ℕ := 10 ^ 21
private def M : ℕ := 30096171
private def U0 : ℕ := 28847813

/- ### Part 1: Pure-`ℕ` `sigmaPE` arithmetic and `n / 3` deficiency -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp [sigmaPE]; omega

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

private lemma sigmaPE_ge_top_two_add_one {p a : ℕ} (ha : 2 ≤ a) :
    p ^ a + p ^ (a - 1) + 1 ≤ sigmaPE p a := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
  have h1 : k + 2 - 1 = k + 1 := by omega
  have h2 : k + 2 = k + 1 + 1 := by omega
  rw [h1, h2]
  simp only [sigmaPE]
  have hpos : 1 ≤ sigmaPE p k := sigmaPE_pos p k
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

private lemma list_prod_pos (L : List ℕ) (h : ∀ x ∈ L, 0 < x) : 0 < L.prod := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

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

private lemma sigmaPE_three_ratio {e3 : ℕ} (he3 : 3 ≤ e3) :
    39 * sigmaPE 3 e3 ≤ 40 * (3 * sigmaPE 3 (e3 - 1)) := by
  have h1 : sigmaPE 3 e3 * 2 + 1 = 3 ^ (e3 + 1) := sigmaPE_mul_sub_add_one (by decide) e3
  have h2 : sigmaPE 3 (e3 - 1) * 2 + 1 = 3 ^ e3 := by
    have := sigmaPE_mul_sub_add_one (p := 3) (by decide) (e3 - 1)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hstep : sigmaPE 3 e3 = 3 * sigmaPE 3 (e3 - 1) + 1 := by
    have hpow : 3 ^ (e3 + 1) = 3 * 3 ^ e3 := by rw [pow_succ']
    omega
  have hge : 13 ≤ sigmaPE 3 (e3 - 1) := by
    have hpow : 3 ^ 3 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3
    omega
  omega

private lemma div3_deficiency_v3_ge3 {e3 : ℕ} {tail : List (ℕ × ℕ)}
    (he3 : 3 ≤ e3)
    (hpw : ((3, e3) :: tail).Pairwise (fun a b => a.1 < b.1))
    (hprimes : ∀ x ∈ (3, e3) :: tail, x.1.Prime)
    (hPrim : ∀ d ∈ ((((3, e3) :: tail) : List (ℕ × ℕ)).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.properDivisors, d.Deficient) :
    39 * (∑ d ∈ ((((3, e3) :: tail) : List (ℕ × ℕ)).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.divisors, d) <
      80 * ((((3, e3) :: tail) : List (ℕ × ℕ)).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by
  let L := (3, e3) :: tail
  let L3 := (3, e3 - 1) :: tail
  let n := (L.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
  let n3 := (L3.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
  have hn3_mul : n3 * 3 = n := by
    dsimp only [n3, L3, n, L]; simp only [List.map_cons, List.prod_cons]
    have hpow : 3 ^ (e3 - 1) * 3 = 3 ^ e3 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc 3 ^ (e3 - 1) * (tail.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod * 3
        = (3 ^ (e3 - 1) * 3) * (tail.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by ring
      _ = 3 ^ e3 * (tail.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by rw [hpow]
  have htail_pos : 0 < (tail.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod :=
    list_prod_pos _ (fun y hy => by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact pow_pos (hprimes x (List.mem_cons_of_mem _ hx)).pos _)
  have hn3_pos : 0 < n3 := by
    dsimp only [n3, L3]; simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (by decide) _) htail_pos
  have hn3_lt : n3 < n := by rw [← hn3_mul]; omega
  have hn3_def : n3.Deficient := hPrim n3 (Nat.mem_properDivisors.mpr ⟨⟨3, hn3_mul.symm⟩, hn3_lt⟩)
  have hsig3_lt : ∑ d ∈ n3.divisors, d < 2 * n3 := by
    have hsplit : ∑ d ∈ n3.divisors, d = (∑ d ∈ n3.properDivisors, d) + n3 := by
      rw [← Nat.insert_self_properDivisors hn3_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have : ∑ d ∈ n3.properDivisors, d < n3 := hn3_def
    omega
  have hL3_pw : L3.Pairwise (fun a b => a.1 < b.1) := by simpa [L3, L] using hpw
  have hL3_pr : ∀ x ∈ L3, x.1.Prime := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
    · dsimp only; norm_num
    · exact hprimes x (List.mem_cons_of_mem _ hx')
  have hsig_n := sum_divisors_pair_list L hpw hprimes
  have hsig_n3 := sum_divisors_pair_list L3 hL3_pw hL3_pr
  have hrat := sigmaPE_three_ratio he3
  set T := (tail.map fun (x : ℕ × ℕ) => sigmaPE x.1 x.2).prod
  have hsn : ∑ d ∈ n.divisors, d = sigmaPE 3 e3 * T := by simpa [n, L, T] using hsig_n
  have hsn3 : ∑ d ∈ n3.divisors, d = sigmaPE 3 (e3 - 1) * T := by simpa [n3, L3, T] using hsig_n3
  calc 39 * (∑ d ∈ n.divisors, d)
      = (39 * sigmaPE 3 e3) * T := by rw [hsn]; ring
    _ ≤ (40 * (3 * sigmaPE 3 (e3 - 1))) * T := Nat.mul_le_mul_right T hrat
    _ = 120 * (∑ d ∈ n3.divisors, d) := by rw [hsn3]; ring
    _ < 120 * (2 * n3) := Nat.mul_lt_mul_of_pos_left hsig3_lt (by decide)
    _ = 80 * (n3 * 3) := by ring
    _ = 80 * n := by rw [hn3_mul]

private lemma odd_dvd_delta {g d Δ : ℕ} (hodd : Odd d) (hgd : g ∣ d)
    (hgΔ : g ∣ Δ) (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14) :
    g = 1 ∨ g = 3 ∨ g = 7 := by
  have h2 : ¬ 2 ∣ g := fun h2g => by
    have h2d : 2 ∣ d := dvd_trans h2g hgd
    rcases hodd with ⟨k, rfl⟩
    rcases h2d with ⟨m, hm⟩
    omega
  have hle : g ≤ 14 := by
    rcases hΔ with rfl | rfl | rfl
    · exact le_trans (Nat.le_of_dvd (by decide) hgΔ) (by decide)
    · exact le_trans (Nat.le_of_dvd (by decide) hgΔ) (by decide)
    · exact Nat.le_of_dvd (by decide) hgΔ
  rcases hΔ with rfl | rfl | rfl <;> (interval_cases g <;> simp_all)

private lemma unique_p3_of_a3_ge2 {d7 sd7 p3 a3 : ℕ}
    (hsd7 : 14 < sd7) (hdef : sd7 < 2 * d7)
    (hp3 : 2 ≤ p3) (ha3 : 2 ≤ a3)
    (hAb : 2 * (d7 * p3 ^ a3) < sd7 * sigmaPE p3 a3)
    (hDel : sd7 * sigmaPE p3 a3 ≤ 2 * (d7 * p3 ^ a3) + 14) :
    p3 = sd7 / (2 * d7 - sd7) + 1 := by
  set D7 := 2 * d7 - sd7
  have hD7_pos : 0 < D7 := by omega
  have h2d7 : 2 * d7 = sd7 + D7 := by omega
  have hup : D7 * p3 < sd7 + D7 := by
    have h1 : 2 * d7 * p3 ^ a3 * (p3 - 1) < sd7 * (sigmaPE p3 a3 * (p3 - 1)) := by
      have := Nat.mul_lt_mul_of_pos_right hAb (by omega : 0 < p3 - 1)
      simpa [mul_assoc] using this
    have h2 : sd7 * (sigmaPE p3 a3 * (p3 - 1)) < sd7 * (p3 * p3 ^ a3) :=
      Nat.mul_lt_mul_of_pos_left (sigmaPE_mul_sub_lt (by omega) a3) (by omega)
    have h3 : (2 * d7 * (p3 - 1)) * p3 ^ a3 < (sd7 * p3) * p3 ^ a3 := by
      have h12 := lt_trans h1 h2
      calc (2 * d7 * (p3 - 1)) * p3 ^ a3
          = 2 * d7 * p3 ^ a3 * (p3 - 1) := by ring
        _ < sd7 * (p3 * p3 ^ a3) := h12
        _ = (sd7 * p3) * p3 ^ a3 := by ring
    have h4 : 2 * d7 * (p3 - 1) < sd7 * p3 := Nat.lt_of_mul_lt_mul_right h3
    have hsub : 2 * d7 * (p3 - 1) + 2 * d7 = 2 * d7 * p3 := by
      have : 2 * d7 * (p3 - 1) + 2 * d7 * 1 = 2 * d7 * ((p3 - 1) + 1) := by rw [← Nat.mul_add]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ p3)] using this
    have h5 : (sd7 + D7) * p3 < sd7 * p3 + (sd7 + D7) := by rw [← h2d7]; omega
    have h6 : (sd7 + D7) * p3 = sd7 * p3 + D7 * p3 := by ring
    omega
  have hlo : sd7 < D7 * p3 := by
    have htop := sigmaPE_ge_top_two_add_one (p := p3) ha3
    have h1 : sd7 * (p3 ^ a3 + p3 ^ (a3 - 1) + 1) ≤ (sd7 + D7) * p3 ^ a3 + 14 := by
      calc sd7 * (p3 ^ a3 + p3 ^ (a3 - 1) + 1)
          ≤ sd7 * sigmaPE p3 a3 := Nat.mul_le_mul_left sd7 htop
        _ ≤ 2 * (d7 * p3 ^ a3) + 14 := hDel
        _ = (sd7 + D7) * p3 ^ a3 + 14 := by rw [← h2d7]; ring
    have h2 : sd7 * p3 ^ (a3 - 1) < D7 * p3 ^ a3 := by
      have hL : sd7 * (p3 ^ a3 + p3 ^ (a3 - 1) + 1) = sd7 * p3 ^ a3 + sd7 * p3 ^ (a3 - 1) + sd7 := by ring
      have hR : (sd7 + D7) * p3 ^ a3 + 14 = sd7 * p3 ^ a3 + D7 * p3 ^ a3 + 14 := by ring
      omega
    have hpow : p3 ^ a3 = p3 * p3 ^ (a3 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h3 : sd7 * p3 ^ (a3 - 1) < (D7 * p3) * p3 ^ (a3 - 1) := by
      simpa [hpow, mul_assoc] using h2
    exact Nat.lt_of_mul_lt_mul_right h3
  have hdm : D7 * (sd7 / D7) + sd7 % D7 = sd7 := Nat.div_add_mod sd7 D7
  have hmlt : sd7 % D7 < D7 := Nat.mod_lt sd7 hD7_pos
  have hlt1 : D7 * (sd7 / D7) < D7 * p3 := by omega
  have hlt2 : D7 * p3 < D7 * (sd7 / D7 + 2) := by
    have : D7 * (sd7 / D7 + 2) = D7 * (sd7 / D7) + D7 + D7 := by ring
    omega
  have hp_lo : sd7 / D7 < p3 := Nat.lt_of_mul_lt_mul_left hlt1
  have hp_hi : p3 < sd7 / D7 + 2 := Nat.lt_of_mul_lt_mul_left hlt2
  omega

/- ### Part 2: Seed `M = 32,171,769` interval cover and unified multiplicative lifting -/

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

private lemma cover_mul_cofactor_pow {m M0 q L U L0 : ℕ} {cof : List ℕ}
    (hm : 0 < m) (hM_dvd : M0 ∣ m) (hq : 2 ≤ q)
    (hcof_nd : cof.Nodup)
    (hcof_all : cof.all (fun d => decide (M0 % d = 0) && decide (d % q ≠ 0)) = true)
    (hcof_cov : coversInterval cof L0 (L0 + q - 1) = true)
    (hU_lo : L0 + q * L ≤ U + 1)
    (hcov : ∀ t, L ≤ t → t ≤ U → ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∀ t, L ≤ t → t ≤ U * q ^ k →
      ∃ T ⊆ (m * q ^ k).properDivisors, ∑ d ∈ T, d = t := by
  have hB_sub : ∀ b ∈ cof.toFinset, b ∣ m ∧ ¬ q ∣ b := by
    intro b hb
    have h1 := List.all_eq_true.mp hcof_all b (List.mem_toFinset.mp hb)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero h1.1) hM_dvd, fun hqb => h1.2 (Nat.mod_eq_zero_of_dvd hqb)⟩
  exact cover_mul_prime_pow_gen hm hq hB_sub (finset_cover_of_coversInterval hcof_nd hcof_cov) hU_lo hcov

private def divListM : List ℕ :=
[
  10032057, 4299453, 3344019, 1770363, 1584009, 1433151, 1114673, 1037799, 590121, 528003,
  477717, 345933, 252909, 226287, 196707, 176001, 159239, 148257, 115311, 104139,
  93177, 84303, 75429, 65569, 61047, 58667, 54621, 49419, 38437, 34713,
  31059, 28101, 25143, 20349, 18207, 16473, 14877, 13311, 11571, 10353,
  9367, 8721, 8381, 7803, 6783, 6069, 5491, 5481, 4959, 4437,
  3857, 3591, 3451, 3213, 2907, 2601, 2261, 2023, 1827, 1653,
  1479, 1197, 1071, 969, 867, 783, 609, 551, 513, 493,
  459, 399, 357, 323, 289, 261, 203, 189, 171, 153,
  133, 119, 87, 63, 57, 51, 29, 27, 21, 19,
  17, 9, 7, 3, 1
]

private lemma divListM_nodup : divListM.Nodup := by decide +kernel

private lemma divListM_sub : divListM.toFinset ⊆ M.properDivisors := by
  have hall : divListM.all (fun d => decide (d < M) && decide (M % d == 0)) = true := by
    decide +kernel
  intro x hx
  have h1 := List.all_eq_true.mp hall x (List.mem_toFinset.mp hx)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.2, h1.1⟩

private lemma divListM_cov_main : coversInterval divListM 16 U0 = true := by decide +kernel
private lemma divListM_cov_small1 : coversInterval divListM 3 4 = true := by decide +kernel
private lemma divListM_cov_small2 : coversInterval divListM 7 13 = true := by decide +kernel

private def cof3 : List ℕ := [19, 17, 1]
private def cof19 : List ℕ := [27, 21, 17, 9, 7, 3, 1]
private def cof29 : List ℕ := [21, 19, 17, 9, 7, 3, 1]

private lemma cof3_nd : cof3.Nodup := by decide
private lemma cof3_all : cof3.all (fun d => decide (M % d = 0) && decide (d % 3 ≠ 0)) = true := by decide
private lemma cof3_cov : coversInterval cof3 18 (18 + 3 - 1) = true := by decide

private lemma cof19_nd : cof19.Nodup := by decide
private lemma cof19_all : cof19.all (fun d => decide (M % d = 0) && decide (d % 19 ≠ 0)) = true := by decide
private lemma cof19_cov : coversInterval cof19 24 (24 + 19 - 1) = true := by decide

private lemma cof29_nd : cof29.Nodup := by decide
private lemma cof29_all : cof29.all (fun d => decide (M % d = 0) && decide (d % 29 ≠ 0)) = true := by decide
private lemma cof29_cov : coversInterval cof29 16 (16 + 29 - 1) = true := by decide

private lemma delta_in_small_set {e3 e19 e29 p1 a1 p2 a2 p3 a3 : ℕ}
    (he3 : 3 ≤ e3) (he19 : 1 ≤ e19) (he29 : 1 ≤ e29)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (hp1_67 : 67 ≤ p1) (hp2_71 : 71 ≤ p2) (hp3_73 : 73 ≤ p3)
    (hp12 : p1 < p2) (hp23 : p2 < p3)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hn_lt : 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hweird : (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3).Weird)
    (hDiv3 : 39 * (∑ d ∈ (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3).divisors, d) <
      80 * (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hsig_even : 2 ∣ ∑ d ∈ (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3).divisors, d) :
    let n := 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
    let Δ := (∑ d ∈ n.divisors, d) - 2 * n
    Δ = 2 ∨ Δ = 6 ∨ Δ = 14 := by
  intro n Δ
  change 39 * (∑ d ∈ n.divisors, d) < 80 * n at hDiv3
  change 2 ∣ ∑ d ∈ n.divisors, d at hsig_even
  have hM_eq : M = 3 ^ 3 * 7 * 17 ^ 2 * 19 * 29 := by norm_num [M]
  set k3 := e3 - 3
  set k19 := e19 - 1
  set k29 := e29 - 1
  set m1 := M * 3 ^ k3
  set m2 := m1 * 19 ^ k19
  set m3 := m2 * 29 ^ k29
  set m4 := m3 * p1 ^ a1
  set m5 := m4 * p2 ^ a2
  have hn_eq : n = m5 * p3 ^ a3 := by
    have h3 : 3 ^ e3 = 3 ^ 3 * 3 ^ k3 := by rw [← pow_add, Nat.add_sub_of_le he3]
    have h19 : 19 ^ e19 = 19 * 19 ^ k19 := by rw [← pow_succ', Nat.sub_add_cancel he19]
    have h29 : 29 ^ e29 = 29 * 29 ^ k29 := by rw [← pow_succ', Nat.sub_add_cancel he29]
    dsimp only [n, m5, m4, m3, m2, m1]
    rw [hM_eq, h3, h19, h29]; ring
  have hM_pos : 0 < M := by norm_num [M]
  have hm1_pos : 0 < m1 := Nat.mul_pos hM_pos (pow_pos (by decide) _)
  have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (pow_pos (by decide) _)
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (pow_pos (by decide) _)
  have hp1_pow_pos : 0 < p1 ^ a1 := pow_pos hp1_p.pos a1
  have hp2_pow_pos : 0 < p2 ^ a2 := pow_pos hp2_p.pos a2
  have hp3_pow_pos : 0 < p3 ^ a3 := pow_pos hp3_p.pos a3
  have hm4_pos : 0 < m4 := Nat.mul_pos hm3_pos hp1_pow_pos
  have hm5_pos : 0 < m5 := Nat.mul_pos hm4_pos hp2_pow_pos
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hm5_pos hp3_pow_pos
  have hM_dvd_m1 : M ∣ m1 := ⟨3 ^ k3, rfl⟩
  have hM_dvd_m2 : M ∣ m2 := dvd_trans hM_dvd_m1 ⟨19 ^ k19, rfl⟩
  have hM_dvd_m3 : M ∣ m3 := dvd_trans hM_dvd_m2 ⟨29 ^ k29, rfl⟩
  have hM_dvd_n : M ∣ n := dvd_trans hM_dvd_m3 ⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; dsimp only [m5, m4]; ring⟩
  have hcov0 : ∀ t, 16 ≤ t → t ≤ U0 → ∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    obtain ⟨T, hT, hs⟩ := finset_cover_of_coversInterval divListM_nodup divListM_cov_main t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT divListM_sub, hs⟩
  have hcov1 : ∀ t, 16 ≤ t → t ≤ U0 * 3 ^ k3 → ∃ T ⊆ m1.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_cofactor_pow hM_pos dvd_rfl (by decide) cof3_nd cof3_all cof3_cov (by norm_num [U0]) hcov0 k3
  have hU1_ge : U0 ≤ U0 * 3 ^ k3 := Nat.le_mul_of_pos_right U0 (pow_pos (by decide) _)
  have hcov2 : ∀ t, 16 ≤ t → t ≤ U0 * 3 ^ k3 * 19 ^ k19 → ∃ T ⊆ m2.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_cofactor_pow hm1_pos hM_dvd_m1 (by decide) cof19_nd cof19_all cof19_cov
      (le_trans (by norm_num [U0] : 24 + 19 * 16 ≤ U0 + 1) (Nat.add_le_add_right hU1_ge 1)) hcov1 k19
  have hU2_ge : U0 ≤ U0 * 3 ^ k3 * 19 ^ k19 := le_trans hU1_ge (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  have hcov3 : ∀ t, 16 ≤ t → t ≤ U0 * 3 ^ k3 * 19 ^ k19 * 29 ^ k29 → ∃ T ⊆ m3.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_cofactor_pow hm2_pos hM_dvd_m2 (by decide) cof29_nd cof29_all cof29_cov
      (le_trans (by norm_num [U0] : 16 + 29 * 16 ≤ U0 + 1) (Nat.add_le_add_right hU2_ge 1)) hcov2 k29
  set K := 3 ^ k3 * 19 ^ k19 * 29 ^ k29
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hm3_eq : m3 = M * K := by dsimp only [m3, m2, m1, K]; ring
  have hU3_eq : U0 * 3 ^ k3 * 19 ^ k19 * 29 ^ k29 = U0 * K := by dsimp only [K]; ring
  rw [hU3_eq] at hcov3
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1_p.pos ha1
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3
  have hndvd_m3 : ∀ p : ℕ, p.Prime → 67 ≤ p → ¬ p ∣ m3 := by
    intro p hp h61 hd
    have hm3_fac : m3 = 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 := by
      have h3 : 3 ^ e3 = 3 ^ 3 * 3 ^ k3 := by rw [← pow_add, Nat.add_sub_of_le he3]
      have h19 : 19 ^ e19 = 19 * 19 ^ k19 := by rw [← pow_succ', Nat.sub_add_cancel he19]
      have h29 : 29 ^ e29 = 29 * 29 ^ k29 := by rw [← pow_succ', Nat.sub_add_cancel he29]
      dsimp only [m3, m2, m1]; rw [hM_eq, h3, h19, h29]; ring
    rw [hm3_fac] at hd
    rcases hp.dvd_mul.mp hd with hd1 | h29
    · rcases hp.dvd_mul.mp hd1 with hd2 | h19
      · rcases hp.dvd_mul.mp hd2 with hd3 | h17
        · rcases hp.dvd_mul.mp hd3 with h3 | h7
          · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h3); omega
          · have := Nat.le_of_dvd (by decide) h7; omega
        · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h17); omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h19); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h29); omega
  have hp1_lt : p1 < 705000 := by
    by_contra hge
    have h1 : 322000 ≤ p1 := by omega
    have h2p : 322000 ≤ p2 := by omega
    have h3p : 322000 ≤ p3 := by omega
    have h2 : M * 322000 * 322000 * 322000 ≤ n := by
      rw [hn_eq]; dsimp only [m5, m4]; rw [hm3_eq]
      have hK1 : 1 ≤ K := hK_pos
      have hmul : M * 1 * 322000 * 322000 * 322000 ≤ M * K * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M hK1)
          (le_trans h1 hp1_le_pow)) (le_trans h2p hp2_le_pow)) (le_trans h3p hp3_le_pow)
      simpa [mul_assoc] using hmul
    have h3 : LIMIT ≤ M * 322000 * 322000 * 322000 := by norm_num [LIMIT, M]
    omega
  have hcov4 : ∀ t, 16 ≤ t → t ≤ U0 * K * p1 ^ a1 → ∃ T ⊆ m4.properDivisors, ∑ d ∈ T, d = t := by
    have hU3_ge : U0 ≤ U0 * K := Nat.le_mul_of_pos_right U0 hK_pos
    have hU0_eq : U0 = 28847813 := rfl
    exact cover_mul_prime_pow_gen (B := m3.properDivisors) (L0 := 16) hm3_pos (by omega)
      (fun b hb => ⟨(Nat.mem_properDivisors.mp hb).1, fun hd => hndvd_m3 p1 hp1_p hp1_67 (dvd_trans hd (Nat.mem_properDivisors.mp hb).1)⟩)
      (fun r hr1 hr2 => hcov3 r hr1 (le_trans hr2 (le_trans (by omega : 16 + p1 - 1 ≤ U0) hU3_ge)))
      (le_trans (by omega : 16 + p1 * 16 ≤ U0 + 1) (Nat.add_le_add_right hU3_ge 1))
      hcov3 a1
  have hp2_lt : p2 < 705000 := by
    by_contra hge
    have h1 : 705000 ≤ p2 := by omega
    have h2 : 705001 ≤ p3 := by omega
    have h3 : M * 67 * 705000 * 705001 ≤ n := by
      rw [hn_eq]; dsimp only [m5, m4]; rw [hm3_eq]
      have hK1 : 1 ≤ K := hK_pos
      have hmul : M * 1 * 67 * 705000 * 705001 ≤ M * K * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M hK1)
          (le_trans hp1_67 hp1_le_pow)) (le_trans h1 hp2_le_pow)) (le_trans h2 hp3_le_pow)
      simpa [mul_assoc] using hmul
    have h4 : LIMIT ≤ M * 67 * 705000 * 705001 := by norm_num [LIMIT, M]
    omega
  have hndvd_m4 : ¬ p2 ∣ m4 := by
    intro hd
    rcases hp2_p.dvd_mul.mp hd with hm3d | hp1d
    · exact hndvd_m3 p2 hp2_p (by omega) hm3d
    · have := hp2_p.dvd_of_dvd_pow hp1d
      have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp this; omega
  have hcov5 : ∀ t, 16 ≤ t → t ≤ U0 * K * p1 ^ a1 * p2 ^ a2 → ∃ T ⊆ m5.properDivisors, ∑ d ∈ T, d = t := by
    have hU4_ge : U0 * 67 ≤ U0 * K * p1 ^ a1 := by
      have h1 : U0 * 1 * 67 ≤ U0 * K * p1 ^ a1 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left U0 hK_pos) (le_trans hp1_67 hp1_le_pow)
      simpa using h1
    have hU0_eq : U0 = 28847813 := rfl
    exact cover_mul_prime_pow_gen (B := m4.properDivisors) (L0 := 16) hm4_pos (by omega)
      (fun b hb => ⟨(Nat.mem_properDivisors.mp hb).1, fun hd => hndvd_m4 (dvd_trans hd (Nat.mem_properDivisors.mp hb).1)⟩)
      (fun r hr1 hr2 => hcov4 r hr1 (le_trans hr2 (le_trans (by omega : 16 + p2 - 1 ≤ U0 * 67) hU4_ge)))
      (le_trans (by omega : 16 + p2 * 16 ≤ U0 * 67 + 1) (Nat.add_le_add_right hU4_ge 1))
      hcov4 a2
  have hndvd_m5 : ¬ p3 ∣ m5 := by
    intro hd
    rcases hp3_p.dvd_mul.mp hd with hm4d | hp2d
    · rcases hp3_p.dvd_mul.mp hm4d with hm3d | hp1d
      · exact hndvd_m3 p3 hp3_p (by omega) hm3d
      · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp (hp3_p.dvd_of_dvd_pow hp1d); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
  set Q := K * p1 ^ a1 * p2 ^ a2
  have hQ_ge : 4757 ≤ Q := by
    dsimp only [Q]
    have h1 : 1 * 67 * 71 ≤ K * p1 ^ a1 * p2 ^ a2 :=
      Nat.mul_le_mul (Nat.mul_le_mul hK_pos (le_trans hp1_67 hp1_le_pow)) (le_trans hp2_71 hp2_le_pow)
    omega
  have hm5_eq : m5 = M * Q := by dsimp only [m5, m4, Q]; rw [hm3_eq]; ring
  have hU5_eq : U0 * K * p1 ^ a1 * p2 ^ a2 = U0 * Q := by dsimp only [Q]; ring
  have hp3_step : 16 + p3 * 16 ≤ U0 * Q + 1 := by
    have hMQp3 : M * Q * p3 < LIMIT := by
      have h1 : M * Q * p3 ≤ n := by
        rw [hn_eq, hm5_eq]; exact Nat.mul_le_mul_left _ hp3_le_pow
      exact lt_of_le_of_lt h1 hn_lt
    have h16 : 16 * (M * Q * p3) < 16 * LIMIT := Nat.mul_lt_mul_of_pos_left hMQp3 (by decide)
    have hconst : 16 * LIMIT ≤ (U0 * 4757 - 15) * M * 4757 := by norm_num [LIMIT, U0, M]
    have hmono : (U0 * 4757 - 15) * M * 4757 ≤ (U0 * Q - 15) * M * Q := by
      have hA : U0 * 4757 - 15 ≤ U0 * Q - 15 := Nat.sub_le_sub_right (Nat.mul_le_mul_left U0 hQ_ge) 15
      exact Nat.mul_le_mul (Nat.mul_le_mul_right M hA) hQ_ge
    have hlt_mul : (16 * p3) * (M * Q) < (U0 * Q - 15) * (M * Q) := by
      have := lt_of_lt_of_le h16 (le_trans hconst hmono)
      calc (16 * p3) * (M * Q) = 16 * (M * Q * p3) := by ring
        _ < (U0 * Q - 15) * M * Q := this
        _ = (U0 * Q - 15) * (M * Q) := by ring
    have h16p3 : 16 * p3 < U0 * Q - 15 := Nat.lt_of_mul_lt_mul_right hlt_mul
    have hU0Q : 15 ≤ U0 * Q := by
      have : 15 ≤ U0 * 4757 := by norm_num [U0]
      exact le_trans this (Nat.mul_le_mul_left U0 hQ_ge)
    have h1 : 16 * p3 + 15 < U0 * Q := by
      have := Nat.add_lt_add_right h16p3 15
      rwa [Nat.sub_add_cancel hU0Q] at this
    have h2 : 16 + p3 * 16 = 16 * p3 + 15 + 1 := by ring
    rw [h2]; exact Nat.le_succ_of_le h1
  have hcov6 : ∀ t, 16 ≤ t → t ≤ U0 * Q * p3 ^ a3 → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
    rw [hn_eq]
    rw [hU5_eq] at hcov5
    exact cover_mul_prime_pow_gen (B := m5.properDivisors) (L0 := 16) hm5_pos (by omega)
      (fun b hb => ⟨(Nat.mem_properDivisors.mp hb).1, fun hd => hndvd_m5 (dvd_trans hd (Nat.mem_properDivisors.mp hb).1)⟩)
      (fun r hr1 hr2 => hcov5 r hr1 (by omega))
      hp3_step hcov5 a3
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hDel_pos : 0 < Δ := by dsimp only [Δ]; omega
  have hDel_even : 2 ∣ Δ := by
    rcases hsig_even with ⟨k, hk⟩
    refine ⟨k - n, ?_⟩
    dsimp only [Δ]
    rw [hk]
    omega
  have hDel_lt_U : Δ ≤ U0 * Q * p3 ^ a3 := by
    have h39 : 39 * Δ < 2 * n := by dsimp only [Δ]; omega
    have h1 : 39 * M * Δ < 2 * M * n := by
      calc 39 * M * Δ = M * (39 * Δ) := by ring
        _ < M * (2 * n) := Nat.mul_lt_mul_of_pos_left h39 hM_pos
        _ = 2 * M * n := by ring
    have h2 : 2 * M < 39 * U0 := by norm_num [M, U0]
    have h3 : 2 * M * n < 39 * U0 * n := Nat.mul_lt_mul_of_pos_right h2 hn_pos
    have h4 : 39 * M * Δ < 39 * M * (U0 * Q * p3 ^ a3) := by
      have hMn : M * (U0 * Q * p3 ^ a3) = U0 * n := by rw [hn_eq, hm5_eq]; ring
      calc 39 * M * Δ < 39 * U0 * n := lt_trans h1 h3
        _ = 39 * (U0 * n) := by ring
        _ = 39 * (M * (U0 * Q * p3 ^ a3)) := by rw [← hMn]
        _ = 39 * M * (U0 * Q * p3 ^ a3) := by ring
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left h4)
  have hDel_lt16 : Δ < 16 := by
    by_contra hge
    obtain ⟨T, hT, hs⟩ := hcov6 Δ (by omega) hDel_lt_U
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)
  have hnot_cov_M : ∀ t, (3 ≤ t ∧ t ≤ 4) ∨ (7 ≤ t ∧ t ≤ 13) → t ≠ Δ := by
    intro t ht heq; subst heq
    have hex : ∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = Δ := by
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨T, hT, hs⟩ := finset_cover_of_coversInterval divListM_nodup divListM_cov_small1 Δ h1 h2
        exact ⟨T, Finset.Subset.trans hT divListM_sub, hs⟩
      · obtain ⟨T, hT, hs⟩ := finset_cover_of_coversInterval divListM_nodup divListM_cov_small2 Δ h1 h2
        exact ⟨T, Finset.Subset.trans hT divListM_sub, hs⟩
    obtain ⟨T, hT, hs⟩ := hex
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div
      (Finset.Subset.trans hT (properDivisors_subset_of_dvd hn_pos hM_dvd_n)) hs)
  rcases hDel_even with ⟨k, hk⟩
  have h4 : Δ ≠ 4 := (hnot_cov_M 4 (Or.inl ⟨by decide, by decide⟩)).symm
  have h8 : Δ ≠ 8 := (hnot_cov_M 8 (Or.inr ⟨by decide, by decide⟩)).symm
  have h10 : Δ ≠ 10 := (hnot_cov_M 10 (Or.inr ⟨by decide, by decide⟩)).symm
  have h12 : Δ ≠ 12 := (hnot_cov_M 12 (Or.inr ⟨by decide, by decide⟩)).symm
  have hk_lo : 1 ≤ k := by omega
  have hk_hi : k ≤ 7 := by omega
  interval_cases k
  · exact Or.inl (by omega)
  · exfalso; exact h4 (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exfalso; exact h8 (by omega)
  · exfalso; exact h10 (by omega)
  · exfalso; exact h12 (by omega)
  · exact Or.inr (Or.inr (by omega))

/- ### Part 3: Sieve-certified prime pool `[67, 25097] \ {307}` -/

private def smallPrimes157 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

private def hasSmallDiv (n : ℕ) : Bool :=
  smallPrimes157.any (fun q => decide (q < n) && decide (n % q == 0))

private lemma not_prime_of_hasSmallDiv {n : ℕ} (h : hasSmallDiv n = true) : ¬ n.Prime := by
  have hall : ∀ q ∈ smallPrimes157, 2 ≤ q := by decide
  rw [hasSmallDiv, List.any_eq_true] at h
  obtain ⟨q, hq_mem, hq_ok⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq_ok
  intro hp
  have hqdvd : q ∣ n := Nat.dvd_of_mod_eq_zero hq_ok.2
  have hq2 : 2 ≤ q := hall q hq_mem
  rcases hp.eq_one_or_self_of_dvd q hqdvd with h1 | hself <;> omega

private def checkPoolComplete : ℕ → ℕ → List ℕ → Bool
  | 0, _, ps => ps.isEmpty
  | steps + 1, cur, ps =>
    match ps with
    | p :: rest =>
      if p == cur then checkPoolComplete steps (cur + 2) rest
      else (cur == 307 || hasSmallDiv cur) && checkPoolComplete steps (cur + 2) (p :: rest)
    | [] => (cur == 307 || hasSmallDiv cur) && checkPoolComplete steps (cur + 2) []

private lemma checkPoolComplete_mem :
    ∀ (steps cur : ℕ) (ps : List ℕ),
      checkPoolComplete steps cur ps = true →
      ∀ p, p.Prime → cur ≤ p → p < cur + 2 * steps → (p - cur) % 2 = 0 → p ≠ 307 → p ∈ ps
  | 0, cur, ps, _, p, _, h1, h2, _, _ => by omega
  | steps + 1, cur, ps, hok, p, hp, hlo, hhi, hpar, hne => by
    cases ps with
    | nil =>
      simp only [checkPoolComplete, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
      by_cases heq : p = cur
      · subst heq
        rcases hok.1 with h307 | hdiv
        · exact absurd h307 hne
        · exact absurd hp (not_prime_of_hasSmallDiv hdiv)
      · have hlo' : cur + 2 ≤ p := by omega
        exact checkPoolComplete_mem steps (cur + 2) [] hok.2 p hp hlo' (by omega) (by omega) hne
    | cons q rest =>
      simp only [checkPoolComplete] at hok
      split at hok
      · next hq =>
        simp only [beq_iff_eq] at hq
        by_cases heq : p = cur
        · subst heq; rw [hq]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _
            (checkPoolComplete_mem steps (cur + 2) rest hok p hp (by omega) (by omega) (by omega) hne)
      · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
        by_cases heq : p = cur
        · subst heq
          rcases hok.1 with h307 | hdiv
          · exact absurd h307 hne
          · exact absurd hp (not_prime_of_hasSmallDiv hdiv)
        · exact checkPoolComplete_mem steps (cur + 2) (q :: rest) hok.2 p hp (by omega) (by omega) (by omega) hne

private lemma checkPoolComplete_bounds_and_pw :
    ∀ (steps cur : ℕ) (ps : List ℕ),
      checkPoolComplete steps cur ps = true →
      (∀ q ∈ ps, cur ≤ q ∧ q < cur + 2 * steps) ∧ ps.Pairwise (· < ·)
  | 0, cur, ps, hok => by
    cases ps with
    | nil => exact ⟨fun _ hx => by simp at hx, List.Pairwise.nil⟩
    | cons _ _ => simp [checkPoolComplete] at hok
  | steps + 1, cur, ps, hok => by
    cases ps with
    | nil => exact ⟨fun _ hx => by simp at hx, List.Pairwise.nil⟩
    | cons q rest =>
      simp only [checkPoolComplete] at hok
      split at hok
      · next hq =>
        simp only [beq_iff_eq] at hq
        obtain ⟨hb, hpw⟩ := checkPoolComplete_bounds_and_pw steps (cur + 2) rest hok
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · have := hb x hx'; omega
        · exact List.pairwise_cons.mpr ⟨fun y hy => by have := hb y hy; omega, hpw⟩
      · simp only [Bool.and_eq_true] at hok
        obtain ⟨hb, hpw⟩ := checkPoolComplete_bounds_and_pw steps (cur + 2) (q :: rest) hok.2
        exact ⟨fun x hx => by have := hb x hx; omega, hpw⟩

private def primesPoolA : List ℕ :=
[
  67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139,
  149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
  233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 311, 313, 317, 331,
  337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431,
  433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523,
  541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631,
  641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739,
  743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853,
  857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967,
  971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063,
  1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187,
  1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297,
  1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433,
  1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543,
  1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637,
  1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777,
  1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901,
  1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027,
  2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141,
  2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281,
  2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389,
  2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539,
  2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671,
  2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767,
  2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897,
  2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037,
  3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187,
  3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319,
  3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457,
  3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559,
  3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691,
  3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823,
  3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943,
  3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091,
  4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229,
  4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357,
  4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507,
  4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643,
  4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787,
  4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933,
  4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039,
  5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189,
  5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347
]

private def primesPoolB : List ℕ :=
[
  5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477,
  5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623,
  5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741,
  5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861,
  5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037,
  6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163,
  6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299,
  6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421,
  6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577,
  6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719,
  6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863,
  6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991,
  6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151,
  7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307,
  7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481,
  7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583,
  7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717,
  7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877,
  7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039,
  8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179,
  8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311,
  8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467,
  8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629,
  8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747,
  8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887,
  8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041,
  9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187,
  9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337,
  9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461,
  9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619,
  9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749,
  9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883,
  9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067,
  10069, 10079, 10091, 10093, 10099, 10103, 10111, 10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181,
  10193, 10211, 10223, 10243, 10247, 10253, 10259, 10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331,
  10333, 10337, 10343, 10357, 10369, 10391, 10399, 10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487,
  10499, 10501, 10513, 10529, 10531, 10559, 10567, 10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651,
  10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799,
  10831, 10837, 10847, 10853, 10859, 10861, 10867, 10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957,
  10973, 10979, 10987, 10993, 11003, 11027, 11047, 11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117,
  11119, 11131, 11149, 11159, 11161, 11171, 11173, 11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273,
  11279, 11287, 11299, 11311, 11317, 11321, 11329, 11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437,
  11443, 11447, 11467, 11471, 11483, 11489, 11491, 11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593
]

private def primesPoolC : List ℕ :=
[
  11597, 11617, 11621, 11633, 11657, 11677, 11681, 11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779,
  11783, 11789, 11801, 11807, 11813, 11821, 11827, 11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909,
  11923, 11927, 11933, 11939, 11941, 11953, 11959, 11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043,
  12049, 12071, 12073, 12097, 12101, 12107, 12109, 12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203,
  12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347,
  12373, 12377, 12379, 12391, 12401, 12409, 12413, 12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491,
  12497, 12503, 12511, 12517, 12527, 12539, 12541, 12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613,
  12619, 12637, 12641, 12647, 12653, 12659, 12671, 12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763,
  12781, 12791, 12799, 12809, 12821, 12823, 12829, 12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919,
  12923, 12941, 12953, 12959, 12967, 12973, 12979, 12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049,
  13063, 13093, 13099, 13103, 13109, 13121, 13127, 13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217,
  13219, 13229, 13241, 13249, 13259, 13267, 13291, 13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381,
  13397, 13399, 13411, 13417, 13421, 13441, 13451, 13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537,
  13553, 13567, 13577, 13591, 13597, 13613, 13619, 13627, 13633, 13649, 13669, 13679, 13681, 13687, 13691, 13693,
  13697, 13709, 13711, 13721, 13723, 13729, 13751, 13757, 13759, 13763, 13781, 13789, 13799, 13807, 13829, 13831,
  13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967, 13997,
  13999, 14009, 14011, 14029, 14033, 14051, 14057, 14071, 14081, 14083, 14087, 14107, 14143, 14149, 14153, 14159,
  14173, 14177, 14197, 14207, 14221, 14243, 14249, 14251, 14281, 14293, 14303, 14321, 14323, 14327, 14341, 14347,
  14369, 14387, 14389, 14401, 14407, 14411, 14419, 14423, 14431, 14437, 14447, 14449, 14461, 14479, 14489, 14503,
  14519, 14533, 14537, 14543, 14549, 14551, 14557, 14561, 14563, 14591, 14593, 14621, 14627, 14629, 14633, 14639,
  14653, 14657, 14669, 14683, 14699, 14713, 14717, 14723, 14731, 14737, 14741, 14747, 14753, 14759, 14767, 14771,
  14779, 14783, 14797, 14813, 14821, 14827, 14831, 14843, 14851, 14867, 14869, 14879, 14887, 14891, 14897, 14923,
  14929, 14939, 14947, 14951, 14957, 14969, 14983, 15013, 15017, 15031, 15053, 15061, 15073, 15077, 15083, 15091,
  15101, 15107, 15121, 15131, 15137, 15139, 15149, 15161, 15173, 15187, 15193, 15199, 15217, 15227, 15233, 15241,
  15259, 15263, 15269, 15271, 15277, 15287, 15289, 15299, 15307, 15313, 15319, 15329, 15331, 15349, 15359, 15361,
  15373, 15377, 15383, 15391, 15401, 15413, 15427, 15439, 15443, 15451, 15461, 15467, 15473, 15493, 15497, 15511,
  15527, 15541, 15551, 15559, 15569, 15581, 15583, 15601, 15607, 15619, 15629, 15641, 15643, 15647, 15649, 15661,
  15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761, 15767, 15773, 15787, 15791, 15797,
  15803, 15809, 15817, 15823, 15859, 15877, 15881, 15887, 15889, 15901, 15907, 15913, 15919, 15923, 15937, 15959,
  15971, 15973, 15991, 16001, 16007, 16033, 16057, 16061, 16063, 16067, 16069, 16073, 16087, 16091, 16097, 16103,
  16111, 16127, 16139, 16141, 16183, 16187, 16189, 16193, 16217, 16223, 16229, 16231, 16249, 16253, 16267, 16273,
  16301, 16319, 16333, 16339, 16349, 16361, 16363, 16369, 16381, 16411, 16417, 16421, 16427, 16433, 16447, 16451,
  16453, 16477, 16481, 16487, 16493, 16519, 16529, 16547, 16553, 16561, 16567, 16573, 16603, 16607, 16619, 16631,
  16633, 16649, 16651, 16657, 16661, 16673, 16691, 16693, 16699, 16703, 16729, 16741, 16747, 16759, 16763, 16787,
  16811, 16823, 16829, 16831, 16843, 16871, 16879, 16883, 16889, 16901, 16903, 16921, 16927, 16931, 16937, 16943,
  16963, 16979, 16981, 16987, 16993, 17011, 17021, 17027, 17029, 17033, 17041, 17047, 17053, 17077, 17093, 17099,
  17107, 17117, 17123, 17137, 17159, 17167, 17183, 17189, 17191, 17203, 17207, 17209, 17231, 17239, 17257, 17291,
  17293, 17299, 17317, 17321, 17327, 17333, 17341, 17351, 17359, 17377, 17383, 17387, 17389, 17393, 17401, 17417,
  17419, 17431, 17443, 17449, 17467, 17471, 17477, 17483, 17489, 17491, 17497, 17509, 17519, 17539, 17551, 17569,
  17573, 17579, 17581, 17597, 17599, 17609, 17623, 17627, 17657, 17659, 17669, 17681, 17683, 17707, 17713, 17729,
  17737, 17747, 17749, 17761, 17783, 17789, 17791, 17807, 17827, 17837, 17839, 17851, 17863, 17881, 17891, 17903,
  17909, 17911, 17921, 17923, 17929, 17939, 17957, 17959, 17971, 17977, 17981, 17987, 17989, 18013, 18041, 18043,
  18047, 18049, 18059, 18061, 18077, 18089, 18097, 18119, 18121, 18127, 18131, 18133, 18143, 18149, 18169, 18181
]

private def primesPoolD : List ℕ :=
[
  18191, 18199, 18211, 18217, 18223, 18229, 18233, 18251, 18253, 18257, 18269, 18287, 18289, 18301, 18307, 18311,
  18313, 18329, 18341, 18353, 18367, 18371, 18379, 18397, 18401, 18413, 18427, 18433, 18439, 18443, 18451, 18457,
  18461, 18481, 18493, 18503, 18517, 18521, 18523, 18539, 18541, 18553, 18583, 18587, 18593, 18617, 18637, 18661,
  18671, 18679, 18691, 18701, 18713, 18719, 18731, 18743, 18749, 18757, 18773, 18787, 18793, 18797, 18803, 18839,
  18859, 18869, 18899, 18911, 18913, 18917, 18919, 18947, 18959, 18973, 18979, 19001, 19009, 19013, 19031, 19037,
  19051, 19069, 19073, 19079, 19081, 19087, 19121, 19139, 19141, 19157, 19163, 19181, 19183, 19207, 19211, 19213,
  19219, 19231, 19237, 19249, 19259, 19267, 19273, 19289, 19301, 19309, 19319, 19333, 19373, 19379, 19381, 19387,
  19391, 19403, 19417, 19421, 19423, 19427, 19429, 19433, 19441, 19447, 19457, 19463, 19469, 19471, 19477, 19483,
  19489, 19501, 19507, 19531, 19541, 19543, 19553, 19559, 19571, 19577, 19583, 19597, 19603, 19609, 19661, 19681,
  19687, 19697, 19699, 19709, 19717, 19727, 19739, 19751, 19753, 19759, 19763, 19777, 19793, 19801, 19813, 19819,
  19841, 19843, 19853, 19861, 19867, 19889, 19891, 19913, 19919, 19927, 19937, 19949, 19961, 19963, 19973, 19979,
  19991, 19993, 19997, 20011, 20021, 20023, 20029, 20047, 20051, 20063, 20071, 20089, 20101, 20107, 20113, 20117,
  20123, 20129, 20143, 20147, 20149, 20161, 20173, 20177, 20183, 20201, 20219, 20231, 20233, 20249, 20261, 20269,
  20287, 20297, 20323, 20327, 20333, 20341, 20347, 20353, 20357, 20359, 20369, 20389, 20393, 20399, 20407, 20411,
  20431, 20441, 20443, 20477, 20479, 20483, 20507, 20509, 20521, 20533, 20543, 20549, 20551, 20563, 20593, 20599,
  20611, 20627, 20639, 20641, 20663, 20681, 20693, 20707, 20717, 20719, 20731, 20743, 20747, 20749, 20753, 20759,
  20771, 20773, 20789, 20807, 20809, 20849, 20857, 20873, 20879, 20887, 20897, 20899, 20903, 20921, 20929, 20939,
  20947, 20959, 20963, 20981, 20983, 21001, 21011, 21013, 21017, 21019, 21023, 21031, 21059, 21061, 21067, 21089,
  21101, 21107, 21121, 21139, 21143, 21149, 21157, 21163, 21169, 21179, 21187, 21191, 21193, 21211, 21221, 21227,
  21247, 21269, 21277, 21283, 21313, 21317, 21319, 21323, 21341, 21347, 21377, 21379, 21383, 21391, 21397, 21401,
  21407, 21419, 21433, 21467, 21481, 21487, 21491, 21493, 21499, 21503, 21517, 21521, 21523, 21529, 21557, 21559,
  21563, 21569, 21577, 21587, 21589, 21599, 21601, 21611, 21613, 21617, 21647, 21649, 21661, 21673, 21683, 21701,
  21713, 21727, 21737, 21739, 21751, 21757, 21767, 21773, 21787, 21799, 21803, 21817, 21821, 21839, 21841, 21851,
  21859, 21863, 21871, 21881, 21893, 21911, 21929, 21937, 21943, 21961, 21977, 21991, 21997, 22003, 22013, 22027,
  22031, 22037, 22039, 22051, 22063, 22067, 22073, 22079, 22091, 22093, 22109, 22111, 22123, 22129, 22133, 22147,
  22153, 22157, 22159, 22171, 22189, 22193, 22229, 22247, 22259, 22271, 22273, 22277, 22279, 22283, 22291, 22303,
  22307, 22343, 22349, 22367, 22369, 22381, 22391, 22397, 22409, 22433, 22441, 22447, 22453, 22469, 22481, 22483,
  22501, 22511, 22531, 22541, 22543, 22549, 22567, 22571, 22573, 22613, 22619, 22621, 22637, 22639, 22643, 22651,
  22669, 22679, 22691, 22697, 22699, 22709, 22717, 22721, 22727, 22739, 22741, 22751, 22769, 22777, 22783, 22787,
  22807, 22811, 22817, 22853, 22859, 22861, 22871, 22877, 22901, 22907, 22921, 22937, 22943, 22961, 22963, 22973,
  22993, 23003, 23011, 23017, 23021, 23027, 23029, 23039, 23041, 23053, 23057, 23059, 23063, 23071, 23081, 23087,
  23099, 23117, 23131, 23143, 23159, 23167, 23173, 23189, 23197, 23201, 23203, 23209, 23227, 23251, 23269, 23279,
  23291, 23293, 23297, 23311, 23321, 23327, 23333, 23339, 23357, 23369, 23371, 23399, 23417, 23431, 23447, 23459,
  23473, 23497, 23509, 23531, 23537, 23539, 23549, 23557, 23561, 23563, 23567, 23581, 23593, 23599, 23603, 23609,
  23623, 23627, 23629, 23633, 23663, 23669, 23671, 23677, 23687, 23689, 23719, 23741, 23743, 23747, 23753, 23761,
  23767, 23773, 23789, 23801, 23813, 23819, 23827, 23831, 23833, 23857, 23869, 23873, 23879, 23887, 23893, 23899,
  23909, 23911, 23917, 23929, 23957, 23971, 23977, 23981, 23993, 24001, 24007, 24019, 24023, 24029, 24043, 24049,
  24061, 24071, 24077, 24083, 24091, 24097, 24103, 24107, 24109, 24113, 24121, 24133, 24137, 24151, 24169, 24179,
  24181, 24197, 24203, 24223, 24229, 24239, 24247, 24251, 24281, 24317, 24329, 24337, 24359, 24371, 24373, 24379,
  24391, 24407, 24413, 24419, 24421, 24439, 24443, 24469, 24473, 24481, 24499, 24509, 24517, 24527, 24533, 24547,
  24551, 24571, 24593, 24611, 24623, 24631, 24659, 24671, 24677, 24683, 24691, 24697, 24709, 24733, 24749, 24763,
  24767, 24781, 24793, 24799, 24809, 24821, 24841, 24847, 24851, 24859, 24877, 24889, 24907, 24917, 24919, 24923,
  24943, 24953, 24967, 24971, 24977, 24979, 24989, 25013, 25031, 25033, 25037, 25057, 25073, 25087, 25097
]

private def primesPool : List ℕ :=
  primesPoolA ++ primesPoolB ++ primesPoolC ++ primesPoolD

private lemma primesPool_complete : checkPoolComplete 12516 67 primesPool = true := by
  decide +kernel

private lemma primesPool_pw : primesPool.Pairwise (· < ·) :=
  (checkPoolComplete_bounds_and_pw 12516 67 primesPool primesPool_complete).2

private lemma primesPool_ge67 : ∀ q ∈ primesPool, 67 ≤ q :=
  fun q hq => ((checkPoolComplete_bounds_and_pw 12516 67 primesPool primesPool_complete).1 q hq).1

private lemma primesPool_le25098 : ∀ q ∈ primesPool, q ≤ 25098 :=
  fun q hq => by
    have hq_lt : q < 67 + 2 * 12516 :=
      ((checkPoolComplete_bounds_and_pw 12516 67 primesPool primesPool_complete).1 q hq).2
    omega

private lemma mem_primesPool_of_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hlo : 67 ≤ p) (hhi : p ≤ 25097) (hne : p ≠ 307) : p ∈ primesPool := by
  rcases hodd with ⟨k, rfl⟩
  exact checkPoolComplete_mem 12516 67 primesPool primesPool_complete (2 * k + 1) hp hlo
    (by omega) (by omega) hne

/- ### Part 4: Certified O(1) leaf exclusion and 10 balanced kernel DFS shards -/

private def checkDelta1 (d7 sd7 D7 p2 delta : ℕ) : Bool :=
  if sd7 ≤ delta then true
  else if (sd7 - delta) % D7 != 0 then true
  else
    let p3 := (sd7 - delta) / D7
    p3 ≤ p2 || p3 == 307 || LIMIT ≤ d7 * p3

private def checkA3Ge2 (d7 sd7 p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe3, sig3 =>
    if LIMIT ≤ d7 * pe3 then true
    else
      let n := d7 * pe3
      let sn := sd7 * sig3
      let ok :=
        if sn ≤ 2 * n then true
        else
          let d := sn - 2 * n
          !(d == 2 || d == 6 || d == 14)
      ok && checkA3Ge2 d7 sd7 p3 fuel (pe3 * p3) (sig3 + pe3 * p3)

private def checkLeaf (d7 sd7 p2 : ℕ) : Bool :=
  let D7 := 2 * d7 - sd7
  let ok1 :=
    if D7 ≤ 14 then
      checkDelta1 d7 sd7 D7 p2 2 && checkDelta1 d7 sd7 D7 p2 6 && checkDelta1 d7 sd7 D7 p2 14
    else
      let r := sd7 % D7
      if r == 2 then checkDelta1 d7 sd7 D7 p2 2
      else if r == 6 then checkDelta1 d7 sd7 D7 p2 6
      else if r == 14 then checkDelta1 d7 sd7 D7 p2 14
      else true
  let ok2 :=
    if LIMIT ≤ d7 * (p2 + 2) * (p2 + 2) then true
    else if sd7 < D7 * (p2 + 1) then true
    else
      let p3 := sd7 / D7 + 1
      if p3 ≤ p2 || p3 == 307 || LIMIT ≤ d7 * p3 * p3 then true
      else checkA3Ge2 d7 sd7 p3 10 (p3 * p3) (1 + p3 + p3 * p3)
  ok1 && ok2

private def checkA2 (d6 sd6 p2 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe2, sig2 =>
    if LIMIT ≤ d6 * pe2 * (p2 + 2) then true
    else
      let d7 := d6 * pe2
      let sd7 := sd6 * sig2
      if 2 * d7 ≤ sd7 then true
      else
        checkLeaf d7 sd7 p2 && checkA2 d6 sd6 p2 fuel (pe2 * p2) (sig2 + pe2 * p2)

private def checkP2List (d6 sd6 : ℕ) : List ℕ → Bool
  | [] => false
  | p2 :: rest =>
    if LIMIT ≤ d6 * p2 * (p2 + 2) then true
    else if sd6 * p2 * (p2 + 2) ≤ 2 * d6 * (p2 - 1) * (p2 + 1) then true
    else
      (if sd6 % p2 == 0 then true else checkA2 d6 sd6 p2 10 p2 (1 + p2)) &&
      checkP2List d6 sd6 rest

private def checkA1 (base sbase p1 : ℕ) (rest : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe1, sig1 =>
    if LIMIT ≤ base * pe1 * (p1 + 2) * (p1 + 4) then true
    else
      let d6 := base * pe1
      let sd6 := sbase * sig1
      if 2 * d6 ≤ sd6 then true
      else
        let g := Nat.gcd d6 sd6
        let ok := if g == 1 || g == 3 || g == 7 then checkP2List d6 sd6 rest else true
        ok && checkA1 base sbase p1 rest fuel (pe1 * p1) (sig1 + pe1 * p1)

private def checkP1List (base sbase : ℕ) : List ℕ → Bool
  | [] => false
  | p1 :: rest =>
    if 655 ≤ p1 then true
    else if LIMIT ≤ base * p1 * (p1 + 2) * (p1 + 4) then true
    else if sbase * p1 * (p1 + 2) * (p1 + 4) ≤ 2 * base * (p1 - 1) * (p1 + 1) * (p1 + 3) then true
    else
      (if sbase % p1 == 0 then true else checkA1 base sbase p1 rest 10 p1 (1 + p1)) &&
      checkP1List base sbase rest

private def checkTriple (e3 e19 e29 : ℕ) : Bool :=
  let base := 3 ^ e3 * 7 * 289 * 19 ^ e19 * 29 ^ e29
  if LIMIT ≤ base * 67 * 71 * 73 then true
  else
    let sbase := sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 29 e29
    if 2 * base ≤ sbase then true
    else if sbase * 67 * 71 * 73 ≤ 2 * base * 66 * 70 * 72 then true
    else
      let g := Nat.gcd base sbase
      if !(g == 1 || g == 3 || g == 7) then true
      else checkP1List base sbase primesPool

private def checkE3E19 (e3 e19 : ℕ) : Bool :=
  ([1, 2, 3, 4, 5, 6] : List ℕ).all (fun e29 => checkTriple e3 e19 e29)

private def checkE3 (e3 : ℕ) : Bool :=
  ([1, 2, 3, 4, 5, 6, 7] : List ℕ).all (fun e19 => checkE3E19 e3 e19)

private def checkE3Tail (e3 : ℕ) : Bool :=
  ([2, 3, 4, 5, 6, 7] : List ℕ).all (fun e19 => checkE3E19 e3 e19)

/- 10 balanced kernel shards (2,529 to 6,635 7-prime nodes each; 47,776 total) -/
private lemma shard_e3_3 : checkE3 3 = true := by decide +kernel
private lemma shard_e3_4a : checkE3E19 4 1 = true := by decide +kernel
private lemma shard_e3_4b : checkE3Tail 4 = true := by decide +kernel
private lemma shard_e3_5 : checkE3 5 = true := by decide +kernel
private lemma shard_e3_6a : checkE3E19 6 1 = true := by decide +kernel
private lemma shard_e3_6b : checkE3Tail 6 = true := by decide +kernel
private lemma shard_e3_7 : checkE3 7 = true := by decide +kernel
private lemma shard_e3_8 : checkE3 8 = true := by decide +kernel
private lemma shard_e3_9_10 : ([9, 10] : List ℕ).all checkE3 = true := by decide +kernel
private lemma shard_e3_high :
    ([11, 12, 13, 14, 15, 16, 17, 18, 19] : List ℕ).all checkE3 = true := by decide +kernel

private lemma checkAllTriples (e3 e19 e29 : ℕ)
    (he3_lo : 3 ≤ e3) (he3_hi : e3 ≤ 19)
    (he19_lo : 1 ≤ e19) (he19_hi : e19 ≤ 7)
    (he29_lo : 1 ≤ e29) (he29_hi : e29 ≤ 6) :
    checkTriple e3 e19 e29 = true := by
  have he3_ok : checkE3 e3 = true := by
    have hsplit : ∀ e, checkE3E19 e 1 = true → checkE3Tail e = true → checkE3 e = true := by
      intro e h1 ht
      simp only [checkE3, checkE3Tail, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ht ⊢
      exact ⟨h1, ht⟩
    have hmid : ∀ e ∈ ([9, 10] : List ℕ), checkE3 e = true :=
      List.all_eq_true.mp shard_e3_9_10
    have hhigh : ∀ e ∈ ([11, 12, 13, 14, 15, 16, 17, 18, 19] : List ℕ), checkE3 e = true :=
      List.all_eq_true.mp shard_e3_high
    interval_cases e3
    · exact shard_e3_3
    · exact hsplit 4 shard_e3_4a shard_e3_4b
    · exact shard_e3_5
    · exact hsplit 6 shard_e3_6a shard_e3_6b
    · exact shard_e3_7
    · exact shard_e3_8
    · exact hmid 9 (by decide)
    · exact hmid 10 (by decide)
    all_goals exact hhigh _ (by decide)
  have he19_mem : e19 ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ) := by interval_cases e19 <;> decide
  have he29_mem : e29 ∈ ([1, 2, 3, 4, 5, 6] : List ℕ) := by interval_cases e29 <;> decide
  exact List.all_eq_true.mp (List.all_eq_true.mp he3_ok e19 he19_mem) e29 he29_mem

/- ### Part 5: Soundness of the DFS checker -/

private lemma checkDelta1_sound {d7 sd7 p2 p3 delta : ℕ}
    (hdef : sd7 < 2 * d7)
    (hp23 : p2 < p3) (hp3_ne : p3 ≠ 307) (hlt : d7 * p3 < LIMIT)
    (heq : sd7 * (p3 + 1) = 2 * (d7 * p3) + delta) :
    checkDelta1 d7 sd7 (2 * d7 - sd7) p2 delta = true → False := by
  intro hok
  set D7 := 2 * d7 - sd7
  have hD7_pos : 0 < D7 := by omega
  have hmul : D7 * p3 = sd7 - delta := by
    have h1 : D7 * p3 + sd7 * p3 = 2 * d7 * p3 := by
      dsimp only [D7]; rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
    have h2 : 2 * d7 * p3 = 2 * (d7 * p3) := by ring
    have h3 : sd7 * (p3 + 1) = sd7 * p3 + sd7 := by ring
    omega
  have hsd7_gt : delta < sd7 := by
    have : 0 < D7 * p3 := Nat.mul_pos hD7_pos (by omega)
    omega
  have hmod : (sd7 - delta) % D7 = 0 := by rw [← hmul]; exact Nat.mul_mod_right D7 p3
  have hdiv : (sd7 - delta) / D7 = p3 := by rw [← hmul]; exact Nat.mul_div_right p3 hD7_pos
  simp only [checkDelta1] at hok
  rw [if_neg (by omega), if_neg (by simp [hmod])] at hok
  simp only [hdiv, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  omega

private lemma checkA3Ge2_sound {d7 sd7 p3 : ℕ} (hp3 : 2 ≤ p3) :
    ∀ (fuel k : ℕ),
      checkA3Ge2 d7 sd7 p3 fuel (p3 ^ k) (sigmaPE p3 k) = true →
      ∀ a3, k ≤ a3 → d7 * p3 ^ a3 < LIMIT →
      2 * (d7 * p3 ^ a3) < sd7 * sigmaPE p3 a3 →
      (let d := sd7 * sigmaPE p3 a3 - 2 * (d7 * p3 ^ a3); d = 2 ∨ d = 6 ∨ d = 14) →
      False
  | 0, _, hok, _, _, _, _, _ => by simp [checkA3Ge2] at hok
  | fuel + 1, k, hok, a3, hka, hlt, hAb, hDel => by
    simp only [checkA3Ge2] at hok
    split at hok
    · next hge =>
      have hpow : p3 ^ k ≤ p3 ^ a3 := Nat.pow_le_pow_right (by omega) hka
      have : d7 * p3 ^ k ≤ d7 * p3 ^ a3 := Nat.mul_le_mul_left d7 hpow
      omega
    · simp only [Bool.and_eq_true] at hok
      by_cases heq : a3 = k
      · subst heq
        have hok1 := hok.1
        rw [if_neg (by omega)] at hok1
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hok1
        rcases hDel with h2 | h6 | h14
        · exact hok1.1.1 h2
        · exact hok1.1.2 h6
        · exact hok1.2 h14
      · have hstep_pow : p3 ^ k * p3 = p3 ^ (k + 1) := by rw [pow_succ]
        have hstep_sig : sigmaPE p3 k + p3 ^ (k + 1) = sigmaPE p3 (k + 1) := rfl
        have hnext := hok.2
        rw [hstep_pow, hstep_sig] at hnext
        exact checkA3Ge2_sound hp3 fuel (k + 1) hnext a3 (by omega) hlt hAb hDel

private lemma checkLeaf_sound {d7 sd7 p2 p3 a3 : ℕ}
    (hsd7 : 14 < sd7) (hdef : sd7 < 2 * d7)
    (hp23 : p2 + 2 ≤ p3) (hp3_ne : p3 ≠ 307) (ha3 : 1 ≤ a3)
    (hlt : d7 * p3 ^ a3 < LIMIT)
    (hAb : 2 * (d7 * p3 ^ a3) < sd7 * sigmaPE p3 a3)
    (hDel : let d := sd7 * sigmaPE p3 a3 - 2 * (d7 * p3 ^ a3); d = 2 ∨ d = 6 ∨ d = 14) :
    checkLeaf d7 sd7 p2 = true → False := by
  intro hok
  simp only [checkLeaf, Bool.and_eq_true] at hok
  set D7 := 2 * d7 - sd7
  have hD7_pos : 0 < D7 := by omega
  by_cases ha3_1 : a3 = 1
  · subst ha3_1
    have hok1 := hok.1
    have hsig1 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    simp only [pow_one, hsig1] at hlt hAb hDel
    have hcheck_d : ∀ delta, delta = 2 ∨ delta = 6 ∨ delta = 14 →
        sd7 * (p3 + 1) = 2 * (d7 * p3) + delta →
        checkDelta1 d7 sd7 D7 p2 delta = true := by
      intro delta hd heq
      by_cases hD14 : D7 ≤ 14
      · rw [if_pos hD14] at hok1
        simp only [Bool.and_eq_true] at hok1
        rcases hd with rfl | rfl | rfl
        · exact hok1.1.1
        · exact hok1.1.2
        · exact hok1.2
      · rw [if_neg hD14] at hok1
        have hsd7_eq : sd7 = D7 * p3 + delta := by
          have h1 : D7 * p3 + sd7 * p3 = 2 * d7 * p3 := by
            dsimp only [D7]; rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
          have h2 : 2 * d7 * p3 = 2 * (d7 * p3) := by ring
          have h3 : sd7 * (p3 + 1) = sd7 * p3 + sd7 := by ring
          omega
        have hmod : sd7 % D7 = delta := by
          rw [hsd7_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rcases hd with rfl | rfl | rfl <;> omega)]
        rcases hd with rfl | rfl | rfl
        · simpa [hmod] using hok1
        · simpa [hmod] using hok1
        · simpa [hmod] using hok1
    rcases hDel with h2 | h6 | h14
    · exact checkDelta1_sound hdef (by omega) hp3_ne hlt (by omega) (hcheck_d 2 (Or.inl rfl) (by omega))
    · exact checkDelta1_sound hdef (by omega) hp3_ne hlt (by omega) (hcheck_d 6 (Or.inr (Or.inl rfl)) (by omega))
    · exact checkDelta1_sound hdef (by omega) hp3_ne hlt (by omega) (hcheck_d 14 (Or.inr (Or.inr rfl)) (by omega))
  · have ha3_ge2 : 2 ≤ a3 := by omega
    have hp3_sq_le : p3 * p3 ≤ p3 ^ a3 := by
      have : p3 ^ 2 ≤ p3 ^ a3 := Nat.pow_le_pow_right (by omega) ha3_ge2
      simpa [sq] using this
    have hp2_sq_lt : d7 * (p2 + 2) * (p2 + 2) < LIMIT := by
      have h1 : (p2 + 2) * (p2 + 2) ≤ p3 * p3 := Nat.mul_le_mul hp23 hp23
      have h2 : d7 * ((p2 + 2) * (p2 + 2)) ≤ d7 * p3 ^ a3 := Nat.mul_le_mul_left d7 (le_trans h1 hp3_sq_le)
      have : d7 * (p2 + 2) * (p2 + 2) = d7 * ((p2 + 2) * (p2 + 2)) := by ring
      omega
    have hDel_le : sd7 * sigmaPE p3 a3 ≤ 2 * (d7 * p3 ^ a3) + 14 := by
      rcases hDel with h2 | h6 | h14 <;> omega
    have hp3_eq : p3 = sd7 / D7 + 1 :=
      unique_p3_of_a3_ge2 hsd7 hdef (by omega) ha3_ge2 hAb hDel_le
    have hdiv_ge : p2 + 1 ≤ sd7 / D7 := by omega
    have hsd7_ge : D7 * (p2 + 1) ≤ sd7 := by
      have := Nat.mul_le_mul_left D7 hdiv_ge
      have hdm := Nat.mul_div_le sd7 D7
      omega
    have hp3_sq_lt : d7 * p3 * p3 < LIMIT := by
      have : d7 * p3 * p3 = d7 * (p3 * p3) := by ring
      have : d7 * (p3 * p3) ≤ d7 * p3 ^ a3 := Nat.mul_le_mul_left d7 hp3_sq_le
      omega
    have hok2 := hok.2
    rw [if_neg (by omega), if_neg (by omega)] at hok2
    have hcond : ¬ ((sd7 / D7 + 1 ≤ p2 ∨ sd7 / D7 + 1 = 307) ∨ LIMIT ≤ d7 * (sd7 / D7 + 1) * (sd7 / D7 + 1)) := by
      rw [← hp3_eq]; omega
    rw [if_neg (by simpa [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] using hcond)] at hok2
    rw [← hp3_eq] at hok2
    have hsq : p3 * p3 = p3 ^ 2 := by ring
    have hsig2 : 1 + p3 + p3 ^ 2 = sigmaPE p3 2 := by simp [sigmaPE]
    rw [hsq, hsig2] at hok2
    exact checkA3Ge2_sound (by omega) 10 2 hok2 a3 ha3_ge2 hlt hAb hDel

private lemma checkA2_sound {d6 sd6 p2 a2 p3 a3 : ℕ}
    (hsd6 : 14 < sd6) (hp2 : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp3_ne : p3 ≠ 307) (ha3 : 1 ≤ a3)
    (hPrim_a2 : ∀ k, 1 ≤ k → k ≤ a2 → sd6 * sigmaPE p2 k < 2 * (d6 * p2 ^ k)) :
    ∀ (fuel k : ℕ), 1 ≤ k →
      checkA2 d6 sd6 p2 fuel (p2 ^ k) (sigmaPE p2 k) = true →
      k ≤ a2 →
      d6 * p2 ^ a2 * p3 ^ a3 < LIMIT →
      2 * (d6 * p2 ^ a2 * p3 ^ a3) < sd6 * sigmaPE p2 a2 * sigmaPE p3 a3 →
      (let d := sd6 * sigmaPE p2 a2 * sigmaPE p3 a3 - 2 * (d6 * p2 ^ a2 * p3 ^ a3);
        d = 2 ∨ d = 6 ∨ d = 14) →
      False
  | 0, _, _, hok, _, _, _, _ => by simp [checkA2] at hok
  | fuel + 1, k, hk1, hok, hka, hlt, hAb, hDel => by
    simp only [checkA2] at hok
    have hp2_pow : p2 ^ k ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) hka
    have hp3_ge : p2 + 2 ≤ p3 ^ a3 := le_trans hp23 (by simpa using Nat.pow_le_pow_right (by omega) ha3)
    split at hok
    · next hge =>
      have : d6 * p2 ^ k * (p2 + 2) ≤ d6 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left d6 hp2_pow) hp3_ge
      omega
    · have hdef_k : sd6 * sigmaPE p2 k < 2 * (d6 * p2 ^ k) := hPrim_a2 k hk1 hka
      rw [if_neg (by omega)] at hok
      simp only [Bool.and_eq_true] at hok
      by_cases heq : a2 = k
      · subst heq
        have hsd7_gt : 14 < sd6 * sigmaPE p2 a2 := by
          have : 1 ≤ sigmaPE p2 a2 := sigmaPE_pos p2 a2
          nlinarith
        exact checkLeaf_sound hsd7_gt hdef_k hp23 hp3_ne ha3 hlt hAb hDel hok.1
      · have hstep_pow : p2 ^ k * p2 = p2 ^ (k + 1) := by rw [pow_succ]
        have hstep_sig : sigmaPE p2 k + p2 ^ (k + 1) = sigmaPE p2 (k + 1) := rfl
        have hnext := hok.2
        rw [hstep_pow, hstep_sig] at hnext
        exact checkA2_sound hsd6 hp2 hp23 hp3_ne ha3 hPrim_a2 fuel (k + 1) (by omega)
          hnext (by omega) hlt hAb hDel

private lemma checkP2List_sound {d6 sd6 p2 a2 p3 a3 : ℕ}
    (hsd6 : 14 < sd6) (hp2_ge : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp3_ne : p3 ≠ 307)
    (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hlt : d6 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hAb : 2 * (d6 * p2 ^ a2 * p3 ^ a3) < sd6 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hDel : let d := sd6 * sigmaPE p2 a2 * sigmaPE p3 a3 - 2 * (d6 * p2 ^ a2 * p3 ^ a3);
            d = 2 ∨ d = 6 ∨ d = 14)
    (hPrim_a2 : ∀ k, 1 ≤ k → k ≤ a2 → sd6 * sigmaPE p2 k < 2 * (d6 * p2 ^ k))
    (hndvd_p2 : ¬ p2 ∣ sd6) :
    ∀ ps : List ℕ, ps.Pairwise (· < ·) → (∀ q ∈ ps, 2 ≤ q) →
      (p2 ∈ ps ∨ ∀ q ∈ ps, q < p2) →
      checkP2List d6 sd6 ps = true → False
  | [], _, _, _, hok => by simp [checkP2List] at hok
  | q :: rest, hpw, hq2, hmem, hok => by
    rw [List.pairwise_cons] at hpw
    have hq_ge2 : 2 ≤ q := hq2 q (List.mem_cons_self ..)
    have hq_le_p2 : q ≤ p2 := by
      rcases hmem with hm | hall
      · rcases List.mem_cons.mp hm with rfl | hr
        · exact le_rfl
        · exact le_of_lt (hpw.1 p2 hr)
      · exact le_of_lt (hall q (List.mem_cons_self ..))
    simp only [checkP2List] at hok
    split at hok
    · next hge =>
      have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega) ha2
      have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega) ha3
      have hp2_pow : q ≤ p2 ^ a2 := by omega
      have hp3_pow : q + 2 ≤ p3 ^ a3 := by omega
      have : d6 * q * (q + 2) ≤ d6 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left d6 hp2_pow) hp3_pow
      exact not_lt_of_ge (le_trans hge this) hlt
    · split at hok
      · next hab =>
        have h1 : sigmaPE p2 a2 * (q - 1) < p2 ^ a2 * q :=
          sigmaPE_mul_sub_lt_of_le (b := q) hq_ge2 hq_le_p2 a2
        have h2 : sigmaPE p3 a3 * (q + 1) < p3 ^ a3 * (q + 2) :=
          sigmaPE_mul_sub_lt_of_le (b := q + 2) (by omega) (by omega) a3
        have h12 : (sigmaPE p2 a2 * sigmaPE p3 a3) * ((q - 1) * (q + 1)) <
            (p2 ^ a2 * p3 ^ a3) * (q * (q + 2)) := by
          have hm := Nat.mul_lt_mul_of_lt_of_lt h1 h2
          calc (sigmaPE p2 a2 * sigmaPE p3 a3) * ((q - 1) * (q + 1))
              = (sigmaPE p2 a2 * (q - 1)) * (sigmaPE p3 a3 * (q + 1)) := by ring
            _ < (p2 ^ a2 * q) * (p3 ^ a3 * (q + 2)) := hm
            _ = (p2 ^ a2 * p3 ^ a3) * (q * (q + 2)) := by ring
        have h3 : (sd6 * sigmaPE p2 a2 * sigmaPE p3 a3) * ((q - 1) * (q + 1)) <
            (2 * (d6 * p2 ^ a2 * p3 ^ a3)) * ((q - 1) * (q + 1)) := by
          calc (sd6 * sigmaPE p2 a2 * sigmaPE p3 a3) * ((q - 1) * (q + 1))
              = sd6 * ((sigmaPE p2 a2 * sigmaPE p3 a3) * ((q - 1) * (q + 1))) := by ring
            _ < sd6 * ((p2 ^ a2 * p3 ^ a3) * (q * (q + 2))) :=
                Nat.mul_lt_mul_of_pos_left h12 (by omega)
            _ = (p2 ^ a2 * p3 ^ a3) * (sd6 * q * (q + 2)) := by ring
            _ ≤ (p2 ^ a2 * p3 ^ a3) * (2 * d6 * (q - 1) * (q + 1)) :=
                Nat.mul_le_mul_left _ hab
            _ = (2 * (d6 * p2 ^ a2 * p3 ^ a3)) * ((q - 1) * (q + 1)) := by ring
        have hlt_ab : sd6 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (d6 * p2 ^ a2 * p3 ^ a3) :=
          Nat.lt_of_mul_lt_mul_right h3
        omega
      · simp only [Bool.and_eq_true] at hok
        by_cases heq : q = p2
        · subst heq
          have hmod : sd6 % q ≠ 0 := fun h0 => hndvd_p2 (Nat.dvd_of_mod_eq_zero h0)
          have hok1 := hok.1
          rw [if_neg (by simp [hmod])] at hok1
          have hok1' : checkA2 d6 sd6 q 10 (q ^ 1) (sigmaPE q 1) = true := by
            simpa [sigmaPE] using hok1
          exact checkA2_sound hsd6 hp2_ge hp23 hp3_ne ha3 hPrim_a2 10 1 le_rfl hok1' ha2 hlt hAb hDel
        · have hmem' : p2 ∈ rest ∨ ∀ r ∈ rest, r < p2 := by
            rcases hmem with hm | hall
            · rcases List.mem_cons.mp hm with rfl | hr
              · exact absurd rfl heq
              · exact Or.inl hr
            · exact Or.inr (fun r hr => hall r (List.mem_cons_of_mem _ hr))
          exact checkP2List_sound hsd6 hp2_ge hp23 hp3_ne ha2 ha3 hlt hAb hDel hPrim_a2 hndvd_p2
            rest hpw.2 (fun r hr => hq2 r (List.mem_cons_of_mem _ hr)) hmem' hok.2

private lemma checkA1_sound {base sbase p1 a1 p2 a2 p3 a3 : ℕ}
    (hsbase : 14 < sbase) (hp1 : 2 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp3_ne : p3 ≠ 307)
    (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hPrim_a1 : ∀ k, 1 ≤ k → k ≤ a1 → sbase * sigmaPE p1 k < 2 * (base * p1 ^ k))
    (hPrim_a2 : ∀ k, 1 ≤ k → k ≤ a2 → (sbase * sigmaPE p1 a1) * sigmaPE p2 k < 2 * ((base * p1 ^ a1) * p2 ^ k))
    (hgcd6 : let g := Nat.gcd (base * p1 ^ a1) (sbase * sigmaPE p1 a1); g = 1 ∨ g = 3 ∨ g = 7)
    (hndvd_p2 : ¬ p2 ∣ sbase * sigmaPE p1 a1)
    {rest : List ℕ} (hrest_pw : rest.Pairwise (· < ·)) (hrest_ge2 : ∀ q ∈ rest, 2 ≤ q)
    (hp2_mem : p2 ∈ rest ∨ ∀ q ∈ rest, q < p2) :
    ∀ (fuel k : ℕ), 1 ≤ k →
      checkA1 base sbase p1 rest fuel (p1 ^ k) (sigmaPE p1 k) = true →
      k ≤ a1 →
      base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT →
      2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) < sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 →
      (let d := sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 - 2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3);
        d = 2 ∨ d = 6 ∨ d = 14) →
      False
  | 0, _, _, hok, _, _, _, _ => by simp [checkA1] at hok
  | fuel + 1, k, hk1, hok, hka, hlt, hAb, hDel => by
    simp only [checkA1] at hok
    have hp1_pow : p1 ^ k ≤ p1 ^ a1 := Nat.pow_le_pow_right (by omega) hka
    have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega) ha2
    have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega) ha3
    have hp2_ge : p1 + 2 ≤ p2 ^ a2 := by omega
    have hp3_ge : p1 + 4 ≤ p3 ^ a3 := by omega
    split at hok
    · next hge =>
      have : base * p1 ^ k * (p1 + 2) * (p1 + 4) ≤ base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left base hp1_pow) hp2_ge) hp3_ge
      omega
    · have hdef_k : sbase * sigmaPE p1 k < 2 * (base * p1 ^ k) := hPrim_a1 k hk1 hka
      rw [if_neg (by omega)] at hok
      simp only [Bool.and_eq_true] at hok
      by_cases heq : a1 = k
      · subst heq
        have hok1 := hok.1
        have hgc : (Nat.gcd (base * p1 ^ a1) (sbase * sigmaPE p1 a1) == 1 ||
            Nat.gcd (base * p1 ^ a1) (sbase * sigmaPE p1 a1) == 3 ||
            Nat.gcd (base * p1 ^ a1) (sbase * sigmaPE p1 a1) == 7) = true := by
          rcases hgcd6 with h | h | h <;> simp [h]
        rw [if_pos hgc] at hok1
        have hsd6_gt : 14 < sbase * sigmaPE p1 a1 := by
          have : 1 ≤ sigmaPE p1 a1 := sigmaPE_pos p1 a1
          nlinarith
        exact checkP2List_sound hsd6_gt (by omega) hp23 hp3_ne ha2 ha3 hlt hAb hDel hPrim_a2 hndvd_p2
          rest hrest_pw hrest_ge2 hp2_mem hok1
      · have hstep_pow : p1 ^ k * p1 = p1 ^ (k + 1) := by rw [pow_succ]
        have hstep_sig : sigmaPE p1 k + p1 ^ (k + 1) = sigmaPE p1 (k + 1) := rfl
        have hnext := hok.2
        rw [hstep_pow, hstep_sig] at hnext
        exact checkA1_sound hsbase hp1 hp12 hp23 hp3_ne ha2 ha3 hPrim_a1 hPrim_a2 hgcd6 hndvd_p2
          hrest_pw hrest_ge2 hp2_mem fuel (k + 1) (by omega) hnext (by omega) hlt hAb hDel

private lemma checkP1List_sound {base sbase p1 a1 p2 a2 p3 a3 : ℕ}
    (hsbase : 14 < sbase) (hp1_lt655 : p1 < 655)
    (hp1_ge : 2 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp3_ne : p3 ≠ 307)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hlt : base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT)
    (hAb : 2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) < sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3)
    (hDel : let d := sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 - 2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3);
            d = 2 ∨ d = 6 ∨ d = 14)
    (hPrim_a1 : ∀ k, 1 ≤ k → k ≤ a1 → sbase * sigmaPE p1 k < 2 * (base * p1 ^ k))
    (hPrim_a2 : ∀ k, 1 ≤ k → k ≤ a2 → (sbase * sigmaPE p1 a1) * sigmaPE p2 k < 2 * ((base * p1 ^ a1) * p2 ^ k))
    (hgcd6 : let g := Nat.gcd (base * p1 ^ a1) (sbase * sigmaPE p1 a1); g = 1 ∨ g = 3 ∨ g = 7)
    (hndvd_p1 : ¬ p1 ∣ sbase) (hndvd_p2 : ¬ p2 ∣ sbase * sigmaPE p1 a1) :
    ∀ ps : List ℕ, ps.Pairwise (· < ·) → (∀ q ∈ ps, 2 ≤ q) →
      p1 ∈ ps → (p2 ∈ ps ∨ ∀ q ∈ ps, q < p2) →
      checkP1List base sbase ps = true → False
  | [], _, _, hmem, _, _ => by simp at hmem
  | q :: rest, hpw, hq2, hmem1, hmem2, hok => by
    rw [List.pairwise_cons] at hpw
    have hq_ge2 : 2 ≤ q := hq2 q (List.mem_cons_self ..)
    have hq_le_p1 : q ≤ p1 := by
      rcases List.mem_cons.mp hmem1 with rfl | hr
      · exact le_rfl
      · exact le_of_lt (hpw.1 p1 hr)
    simp only [checkP1List] at hok
    split at hok
    · omega
    · split at hok
      · next hge =>
        have hp1_le_pow : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right (by omega) ha1
        have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega) ha2
        have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega) ha3
        have hp1_pow : q ≤ p1 ^ a1 := by omega
        have hp2_pow : q + 2 ≤ p2 ^ a2 := by omega
        have hp3_pow : q + 4 ≤ p3 ^ a3 := by omega
        have : base * q * (q + 2) * (q + 4) ≤ base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left base hp1_pow) hp2_pow) hp3_pow
        exact not_lt_of_ge (le_trans hge this) hlt
      · split at hok
        · next hab =>
          have h1 : sigmaPE p1 a1 * (q - 1) < p1 ^ a1 * q :=
            sigmaPE_mul_sub_lt_of_le (b := q) hq_ge2 hq_le_p1 a1
          have h2 : sigmaPE p2 a2 * (q + 1) < p2 ^ a2 * (q + 2) :=
            sigmaPE_mul_sub_lt_of_le (b := q + 2) (by omega) (by omega) a2
          have h3 : sigmaPE p3 a3 * (q + 3) < p3 ^ a3 * (q + 4) :=
            sigmaPE_mul_sub_lt_of_le (b := q + 4) (by omega) (by omega) a3
          have h123 : (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * ((q - 1) * (q + 1) * (q + 3)) <
              (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * (q * (q + 2) * (q + 4)) := by
            have hm12 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
            have hm123 := Nat.mul_lt_mul_of_lt_of_lt hm12 h3
            calc (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * ((q - 1) * (q + 1) * (q + 3))
                = ((sigmaPE p1 a1 * (q - 1)) * (sigmaPE p2 a2 * (q + 1))) * (sigmaPE p3 a3 * (q + 3)) := by ring
              _ < ((p1 ^ a1 * q) * (p2 ^ a2 * (q + 2))) * (p3 ^ a3 * (q + 4)) := hm123
              _ = (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * (q * (q + 2) * (q + 4)) := by ring
          have h4 : (sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * ((q - 1) * (q + 1) * (q + 3)) <
              (2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) * ((q - 1) * (q + 1) * (q + 3)) := by
            calc (sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * ((q - 1) * (q + 1) * (q + 3))
                = sbase * ((sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * ((q - 1) * (q + 1) * (q + 3))) := by ring
              _ < sbase * ((p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * (q * (q + 2) * (q + 4))) :=
                  Nat.mul_lt_mul_of_pos_left h123 (by omega)
              _ = (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * (sbase * q * (q + 2) * (q + 4)) := by ring
              _ ≤ (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * (2 * base * (q - 1) * (q + 1) * (q + 3)) :=
                  Nat.mul_le_mul_left _ hab
              _ = (2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) * ((q - 1) * (q + 1) * (q + 3)) := by ring
          have hlt_ab : sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
              2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := Nat.lt_of_mul_lt_mul_right h4
          omega
        · simp only [Bool.and_eq_true] at hok
          have hmem2' : p2 ∈ rest ∨ ∀ r ∈ rest, r < p2 := by
            rcases hmem2 with hm | hall
            · rcases List.mem_cons.mp hm with rfl | hr
              · omega
              · exact Or.inl hr
            · exact Or.inr (fun r hr => hall r (List.mem_cons_of_mem _ hr))
          by_cases heq : q = p1
          · subst heq
            have hmod : sbase % q ≠ 0 := fun h0 => hndvd_p1 (Nat.dvd_of_mod_eq_zero h0)
            have hok1 := hok.1
            rw [if_neg (by simp [hmod])] at hok1
            have hok1' : checkA1 base sbase q rest 10 (q ^ 1) (sigmaPE q 1) = true := by
              simpa [sigmaPE] using hok1
            exact checkA1_sound hsbase hp1_ge hp12 hp23 hp3_ne ha2 ha3 hPrim_a1 hPrim_a2 hgcd6 hndvd_p2
              hpw.2 (fun r hr => hq2 r (List.mem_cons_of_mem _ hr)) hmem2' 10 1 le_rfl hok1' ha1 hlt hAb hDel
          · have hmem1' : p1 ∈ rest := by
              rcases List.mem_cons.mp hmem1 with rfl | hr
              · exact absurd rfl heq
              · exact hr
            exact checkP1List_sound hsbase hp1_lt655 hp1_ge hp12 hp23 hp3_ne ha1 ha2 ha3 hlt hAb hDel
              hPrim_a1 hPrim_a2 hgcd6 hndvd_p1 hndvd_p2
              rest hpw.2 (fun r hr => hq2 r (List.mem_cons_of_mem _ hr)) hmem1' hmem2' hok.2

/- ### Part 6: Main theorem -/

private lemma prime_ge_67 {p : ℕ} (hp : p.Prime) (h : 63 ≤ p) : 67 ≤ p := by
  by_contra hlt
  have : p < 67 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_71 {p : ℕ} (hp : p.Prime) (h : 69 ≤ p) : 71 ≤ p := by
  by_contra hlt
  have : p < 71 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma p1_lt_655 {e3 e19 e29 p1 a1 p2 a2 p3 a3 : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hAb : 2 * (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) <
      sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    p1 < 655 := by
  by_contra hge
  have hp1 : 655 ≤ p1 := Nat.le_of_not_gt hge
  have hp2 : 657 ≤ p2 := by omega
  have hp3 : 659 ≤ p3 := by omega
  have h3 : sigmaPE 3 e3 * 2 < 3 ^ e3 * 3 := sigmaPE_mul_sub_lt_of_le (b := 3) (by decide) le_rfl e3
  have h19 : sigmaPE 19 e19 * 18 < 19 ^ e19 * 19 := sigmaPE_mul_sub_lt_of_le (b := 19) (by decide) le_rfl e19
  have h29 : sigmaPE 29 e29 * 28 < 29 ^ e29 * 29 := sigmaPE_mul_sub_lt_of_le (b := 29) (by decide) le_rfl e29
  have ht1 : sigmaPE p1 a1 * 654 < p1 ^ a1 * 655 := sigmaPE_mul_sub_lt_of_le (b := 655) (by decide) hp1 a1
  have ht2 : sigmaPE p2 a2 * 656 < p2 ^ a2 * 657 := sigmaPE_mul_sub_lt_of_le (b := 657) (by decide) hp2 a2
  have ht3 : sigmaPE p3 a3 * 658 < p3 ^ a3 * 659 := sigmaPE_mul_sub_lt_of_le (b := 659) (by decide) hp3 a3
  have hprod :
      (sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (2 * 7 * 17 ^ 2 * 18 * 28 * 654 * 656 * 658) <
      (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (3 * 8 * 307 * 19 * 29 * 655 * 657 * 659) := by
    have ha := Nat.mul_lt_mul_of_lt_of_lt h3 h19
    have hb := Nat.mul_lt_mul_of_lt_of_lt ha h29
    have hc := Nat.mul_lt_mul_of_lt_of_lt hb ht1
    have hd := Nat.mul_lt_mul_of_lt_of_lt hc ht2
    have he := Nat.mul_lt_mul_of_lt_of_lt hd ht3
    have hf := Nat.mul_lt_mul_of_pos_left he (by decide : 0 < 8 * 307 * 7 * 17 ^ 2)
    calc (sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
          (2 * 7 * 17 ^ 2 * 18 * 28 * 654 * 656 * 658)
        = (8 * 307 * 7 * 17 ^ 2) *
          ((((((sigmaPE 3 e3 * 2) * (sigmaPE 19 e19 * 18)) * (sigmaPE 29 e29 * 28)) *
            (sigmaPE p1 a1 * 654)) * (sigmaPE p2 a2 * 656)) * (sigmaPE p3 a3 * 658)) := by ring
      _ < (8 * 307 * 7 * 17 ^ 2) *
          ((((((3 ^ e3 * 3) * (19 ^ e19 * 19)) * (29 ^ e29 * 29)) *
            (p1 ^ a1 * 655)) * (p2 ^ a2 * 657)) * (p3 ^ a3 * 659)) := hf
      _ = (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
          (3 * 8 * 307 * 19 * 29 * 655 * 657 * 659) := by ring
  have hconst : 3 * 8 * 307 * 19 * 29 * 655 * 657 * 659 ≤ 2 * (2 * 7 * 17 ^ 2 * 18 * 28 * 654 * 656 * 658) := by
    norm_num
  have hle :
      (sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (2 * 7 * 17 ^ 2 * 18 * 28 * 654 * 656 * 658) <
      (2 * (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) *
        (2 * 7 * 17 ^ 2 * 18 * 28 * 654 * 656 * 658) := by
    calc _ < (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
            (3 * 8 * 307 * 19 * 29 * 655 * 657 * 659) := hprod
      _ ≤ (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) *
            (2 * (2 * 7 * 17 ^ 2 * 18 * 28 * 654 * 656 * 658)) := Nat.mul_le_mul_left _ hconst
      _ = (2 * (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) *
            (2 * 7 * 17 ^ 2 * 18 * 28 * 654 * 656 * 658) := by ring
  have hcontra := Nat.lt_of_mul_lt_mul_right hle
  omega

private lemma h2_prim_bounds {e3 e19 e29 p1 a1 p2 a2 p3 a3 : ℕ}
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime)
    (hp1_67 : 67 ≤ p1) (hp2_71 : 71 ≤ p2) (hp3_73 : 73 ≤ p3)
    (hp12 : p1 + 2 ≤ p2)
    (ha1_pos : 0 < a1) (ha2_pos : 0 < a2) (ha3_pos : 0 < a3)
    (hPrim : ∀ d ∈ (3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3).properDivisors, d.Deficient) :
    let base := 3 ^ e3 * 7 * 289 * 19 ^ e19 * 29 ^ e29
    let sbase := sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 29 e29
    sbase < 2 * base ∧
    (∀ k, 1 ≤ k → k ≤ a1 → sbase * sigmaPE p1 k < 2 * (base * p1 ^ k)) ∧
    (∀ k, 1 ≤ k → k ≤ a2 → (sbase * sigmaPE p1 a1) * sigmaPE p2 k < 2 * ((base * p1 ^ a1) * p2 ^ k)) := by
  intro base sbase
  set n := 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
  have hbase_eq : base = 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 := by dsimp only [base]; ring
  have hn_eq : n = base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by dsimp only [n]; rw [hbase_eq]
  have hbase_pos : 0 < base := by dsimp only [base]; positivity
  have h7_sig : sigmaPE 7 1 = 8 := by decide
  have h17_sig : sigmaPE 17 2 = 307 := by decide
  have hp1_pow_ge : 67 ≤ p1 ^ a1 := le_trans hp1_67 (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos)
  have hp2_pow_ge : 71 ≤ p2 ^ a2 := le_trans hp2_71 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
  have hp3_pow_ge : 73 ≤ p3 ^ a3 := le_trans hp3_73 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
  refine ⟨?_, ?_, ?_⟩
  · have hLbase : List.Pairwise (fun a b : ℕ × ℕ => a.1 < b.1) [(3, e3), (7, 1), (17, 2), (19, e19), (29, e29)] := by
      simp
    have hPbase : ∀ x ∈ ([(3, e3), (7, 1), (17, 2), (19, e19), (29, e29)] : List (ℕ × ℕ)), x.1.Prime := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hsig_base : ∑ d ∈ base.divisors, d = sbase := by
      have hs := sum_divisors_pair_list [(3, e3), (7, 1), (17, 2), (19, e19), (29, e29)] hLbase hPbase
      have hprod : (([(3, e3), (7, 1), (17, 2), (19, e19), (29, e29)] : List (ℕ × ℕ)).map fun x => x.1 ^ x.2).prod = base := by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; rw [hbase_eq]; ring
      rw [hprod] at hs; rw [hs]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h7_sig, h17_sig]
      dsimp only [sbase]; ring
    have hdvd : base ∣ n := ⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; ring⟩
    have htail_gt : 1 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hp1_pow_ge hp2_pow_ge) hp3_pow_ge
      omega
    have hlt_n : base < n := by
      rw [hn_eq]
      calc base < base * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
            simpa using Nat.mul_lt_mul_of_pos_left htail_gt hbase_pos
        _ = base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by ring
    have hdef := hPrim base (Nat.mem_properDivisors.mpr ⟨hdvd, hlt_n⟩)
    have hsplit : ∑ d ∈ base.divisors, d = (∑ d ∈ base.properDivisors, d) + base := by
      rw [← Nat.insert_self_properDivisors hbase_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hlt2 : ∑ d ∈ base.divisors, d < 2 * base := by
      rw [hsplit, two_mul]; exact Nat.add_lt_add_right hdef base
    rwa [hsig_base] at hlt2
  · intro k _ hka
    let Lk : List (ℕ × ℕ) := [(3, e3), (7, 1), (17, 2), (19, e19), (29, e29), (p1, k)]
    have hpwk : Lk.Pairwise (fun a b => a.1 < b.1) := by
      dsimp only [Lk]; simp; omega
    have hprk : ∀ x ∈ Lk, x.1.Prime := by
      intro x hx; simp only [Lk, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hp1_p | norm_num
    have hsigk : ∑ d ∈ (base * p1 ^ k).divisors, d = sbase * sigmaPE p1 k := by
      have hs := sum_divisors_pair_list Lk hpwk hprk
      have hprod : (Lk.map fun x => x.1 ^ x.2).prod = base * p1 ^ k := by
        simp only [Lk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; rw [hbase_eq]; ring
      rw [hprod] at hs; rw [hs]
      simp only [Lk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h7_sig, h17_sig]
      dsimp only [sbase]; ring
    have hdvd : base * p1 ^ k ∣ n := by
      refine ⟨p1 ^ (a1 - k) * p2 ^ a2 * p3 ^ a3, ?_⟩
      rw [hn_eq]
      have hpow : p1 ^ k * p1 ^ (a1 - k) = p1 ^ a1 := by rw [← pow_add, Nat.add_sub_of_le hka]
      calc base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
          = base * (p1 ^ k * p1 ^ (a1 - k)) * p2 ^ a2 * p3 ^ a3 := by rw [hpow]
        _ = base * p1 ^ k * (p1 ^ (a1 - k) * p2 ^ a2 * p3 ^ a3) := by ring
    have htail_gt : 1 < p2 ^ a2 * p3 ^ a3 := by
      have := Nat.mul_le_mul hp2_pow_ge hp3_pow_ge; omega
    have hlt_n : base * p1 ^ k < n := by
      have hle1 : base * p1 ^ k ≤ base * p1 ^ a1 := Nat.mul_le_mul_left base (Nat.pow_le_pow_right hp1_p.pos hka)
      rw [hn_eq]
      calc base * p1 ^ k ≤ base * p1 ^ a1 := hle1
        _ < (base * p1 ^ a1) * (p2 ^ a2 * p3 ^ a3) := by
            simpa using Nat.mul_lt_mul_of_pos_left htail_gt (Nat.mul_pos hbase_pos (pow_pos hp1_p.pos a1))
        _ = base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by ring
    have hdef := hPrim (base * p1 ^ k) (Nat.mem_properDivisors.mpr ⟨hdvd, hlt_n⟩)
    have hpos : 0 < base * p1 ^ k := Nat.mul_pos hbase_pos (pow_pos hp1_p.pos k)
    have hsplit : ∑ d ∈ (base * p1 ^ k).divisors, d = (∑ d ∈ (base * p1 ^ k).properDivisors, d) + base * p1 ^ k := by
      rw [← Nat.insert_self_properDivisors hpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hlt2 : ∑ d ∈ (base * p1 ^ k).divisors, d < 2 * (base * p1 ^ k) := by
      rw [hsplit, two_mul]; exact Nat.add_lt_add_right hdef (base * p1 ^ k)
    rwa [hsigk] at hlt2
  · intro k _ hka
    let Lk : List (ℕ × ℕ) := [(3, e3), (7, 1), (17, 2), (19, e19), (29, e29), (p1, a1), (p2, k)]
    have hpwk : Lk.Pairwise (fun a b => a.1 < b.1) := by
      dsimp only [Lk]; simp; omega
    have hprk : ∀ x ∈ Lk, x.1.Prime := by
      intro x hx; simp only [Lk, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hp1_p | exact hp2_p | norm_num
    have hsigk : ∑ d ∈ (base * p1 ^ a1 * p2 ^ k).divisors, d = sbase * sigmaPE p1 a1 * sigmaPE p2 k := by
      have hs := sum_divisors_pair_list Lk hpwk hprk
      have hprod : (Lk.map fun x => x.1 ^ x.2).prod = base * p1 ^ a1 * p2 ^ k := by
        simp only [Lk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; rw [hbase_eq]; ring
      rw [hprod] at hs; rw [hs]
      simp only [Lk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h7_sig, h17_sig]
      dsimp only [sbase]; ring
    have hdvd : base * p1 ^ a1 * p2 ^ k ∣ n := by
      refine ⟨p2 ^ (a2 - k) * p3 ^ a3, ?_⟩
      rw [hn_eq]
      have hpow : p2 ^ k * p2 ^ (a2 - k) = p2 ^ a2 := by rw [← pow_add, Nat.add_sub_of_le hka]
      calc base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
          = base * p1 ^ a1 * (p2 ^ k * p2 ^ (a2 - k)) * p3 ^ a3 := by rw [hpow]
        _ = base * p1 ^ a1 * p2 ^ k * (p2 ^ (a2 - k) * p3 ^ a3) := by ring
    have hlt_n : base * p1 ^ a1 * p2 ^ k < n := by
      have hle1 : base * p1 ^ a1 * p2 ^ k ≤ base * p1 ^ a1 * p2 ^ a2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp2_p.pos hka)
      have hp3_gt1 : 1 < p3 ^ a3 := by omega
      rw [hn_eq]
      calc base * p1 ^ a1 * p2 ^ k ≤ base * p1 ^ a1 * p2 ^ a2 := hle1
        _ < (base * p1 ^ a1 * p2 ^ a2) * p3 ^ a3 := by
            simpa using Nat.mul_lt_mul_of_pos_left hp3_gt1
              (Nat.mul_pos (Nat.mul_pos hbase_pos (pow_pos hp1_p.pos a1)) (pow_pos hp2_p.pos a2))
    have hdef := hPrim (base * p1 ^ a1 * p2 ^ k) (Nat.mem_properDivisors.mpr ⟨hdvd, hlt_n⟩)
    have hpos : 0 < base * p1 ^ a1 * p2 ^ k :=
      Nat.mul_pos (Nat.mul_pos hbase_pos (pow_pos hp1_p.pos a1)) (pow_pos hp2_p.pos k)
    have hsplit : ∑ d ∈ (base * p1 ^ a1 * p2 ^ k).divisors, d =
        (∑ d ∈ (base * p1 ^ a1 * p2 ^ k).properDivisors, d) + base * p1 ^ a1 * p2 ^ k := by
      rw [← Nat.insert_self_properDivisors hpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hlt2 : ∑ d ∈ (base * p1 ^ a1 * p2 ^ k).divisors, d < 2 * (base * p1 ^ a1 * p2 ^ k) := by
      rw [hsplit, two_mul]; exact Nat.add_lt_add_right hdef (base * p1 ^ a1 * p2 ^ k)
    rwa [hsigk] at hlt2

private theorem h2_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro xs ys ⟨hslots, htail, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hPrim
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨x1, e3⟩, xs1, hx1, h1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h1 with ⟨⟨x2, e7⟩, xs2, hx2, h2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h2 with ⟨⟨x3, e17⟩, xs3, hx3, h3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h3 with ⟨⟨x4, e19⟩, xs4, hx4, h4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h4 with ⟨⟨x5, e29⟩, xs5, hx5, h5, rfl⟩
  rcases List.forall₂_nil_left_iff.mp h5 with rfl
  have hx1_eq : x1 = 3 := hx1.2.1.symm
  have he3_lo : 3 ≤ e3 := hx1.2.2.1
  have hx2_eq : x2 = 7 := hx2.2.1.symm
  have he7_eq : e7 = 1 := (hx2.2.2.2 rfl).symm
  have hx3_eq : x3 = 17 := hx3.2.1.symm
  have he17_eq : e17 = 2 := (hx3.2.2.2 rfl).symm
  have hx4_eq : x4 = 19 := hx4.2.1.symm
  have he19_lo : 1 ≤ e19 := hx4.2.2.1
  have hx5_eq : x5 = 29 := hx5.2.1.symm
  have he29_lo : 1 ≤ e29 := hx5.2.2.1
  subst hx1_eq; subst hx2_eq; subst he7_eq; subst hx3_eq; subst he17_eq; subst hx4_eq; subst hx5_eq
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨hp1_63, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, _, ha3_pos, _⟩ := htail
  have hp1_67 : 67 ≤ p1 := prime_ge_67 hp1_p hp1_63
  have hp2_71 : 71 ≤ p2 := prime_ge_71 hp2_p (by omega)
  have hp3_73 : 73 ≤ p3 := by omega
  have hn_eq : n = 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have hsig := sum_divisors_pair_list _ hpw hprimes
    change ∑ d ∈ n.divisors, d = _ at hsig
    rw [hsig]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have h7 : sigmaPE 7 1 = 8 := by decide
    have h17 : sigmaPE 17 2 = 307 := by decide
    rw [h7, h17]; ring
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
  have hDiv3_raw : 39 * (∑ d ∈ n.divisors, d) < 80 * n := by
    have := div3_deficiency_v3_ge3 (e3 := e3)
      (tail := [(7, 1), (17, 2), (19, e19), (29, e29), (p1, a1), (p2, a2), (p3, a3)])
      he3_lo (by simpa using hpw) (by simpa using hprimes) (by simpa [n] using hPrim)
    simpa [n] using this
  have hsig_even : 2 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]
    refine ⟨sigmaPE 3 e3 * 4 * 307 * sigmaPE 19 e19 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have hDel : (∑ d ∈ n.divisors, d) - 2 * n = 2 ∨
      (∑ d ∈ n.divisors, d) - 2 * n = 6 ∨
      (∑ d ∈ n.divisors, d) - 2 * n = 14 := by
    have := delta_in_small_set he3_lo he19_lo he29_lo hp1_p hp2_p hp3_p hp1_67 hp2_71 hp3_73
      (by omega) (by omega) ha1_pos ha2_pos ha3_pos
      (by rw [← hn_eq]; exact hn_lt) (by rw [← hn_eq]; exact hweird)
      (by rw [← hn_eq]; exact hDiv3_raw)
      (by rw [← hn_eq]; exact hsig_even)
    simpa only [← hn_eq] using this
  have hp1_lt655 : p1 < 655 := p1_lt_655 hp12 hp23 (by rw [← hn_eq, ← hsig_eq]; exact hAb_div)
  have h307_dvd_sig : 307 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsig_eq]
    exact ⟨sigmaPE 3 e3 * 8 * sigmaPE 19 e19 * sigmaPE 29 e29 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by ring⟩
  have hnot_dvd_both : ∀ p : ℕ, 15 ≤ p → p ∣ n → ¬ p ∣ ∑ d ∈ n.divisors, d := by
    intro p hp15 hpn hps
    have hpΔ : p ∣ (∑ d ∈ n.divisors, d) - 2 * n := Nat.dvd_sub hps (dvd_mul_of_dvd_right hpn 2)
    rcases hDel with h | h | h <;> rw [h] at hpΔ <;> (have := Nat.le_of_dvd (by decide) hpΔ; omega)
  have hp1_dvd_n : p1 ∣ n := by
    rw [hn_eq]
    have hp1a : p1 ∣ p1 ^ a1 := dvd_pow_self p1 (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp1a _) _) _
  have hp2_dvd_n : p2 ∣ n := by
    rw [hn_eq]
    have hp2a : p2 ∣ p2 ^ a2 := dvd_pow_self p2 (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp2a _) _
  have hp3_dvd_n : p3 ∣ n := by
    rw [hn_eq]
    have hp3a : p3 ∣ p3 ^ a3 := dvd_pow_self p3 (by omega)
    exact dvd_mul_of_dvd_right hp3a _
  have hp1_ne307 : p1 ≠ 307 := fun h => hnot_dvd_both 307 (by decide) (h ▸ hp1_dvd_n) h307_dvd_sig
  have hp2_ne307 : p2 ≠ 307 := fun h => hnot_dvd_both 307 (by decide) (h ▸ hp2_dvd_n) h307_dvd_sig
  have hp3_ne307 : p3 ≠ 307 := fun h => hnot_dvd_both 307 (by decide) (h ▸ hp3_dvd_n) h307_dvd_sig
  have hM_le : 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * 67 * 71 * 73 < LIMIT := by
    have h1 : 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * 67 * 71 * 73 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (le_trans hp1_67 (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos)))
        (le_trans hp2_71 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)))
        (le_trans hp3_73 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos))
    exact lt_of_le_of_lt h1 hn_lt
  have he3_hi : e3 ≤ 19 := by
    by_contra hgt
    have h1 : 3 ^ 20 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 19 ≤ 19 ^ e19 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 19) he19_lo
    have h3 : 29 ≤ 29 ^ e29 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 29) he29_lo
    have h4 : 3 ^ 20 * 7 * 17 ^ 2 * 19 * 29 * 67 * 71 * 73 ≤
        3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * 67 * 71 * 73 := by
      have hm1 := Nat.mul_le_mul_right (7 * 17 ^ 2) h1
      have hm2 := Nat.mul_le_mul hm1 h2
      have hm3 := Nat.mul_le_mul hm2 h3
      have hm4 := Nat.mul_le_mul_right (67 * 71 * 73) hm3
      simpa [mul_assoc] using hm4
    have h5 : LIMIT ≤ 3 ^ 20 * 7 * 17 ^ 2 * 19 * 29 * 67 * 71 * 73 := by norm_num [LIMIT]
    omega
  have he19_hi : e19 ≤ 7 := by
    by_contra hgt
    have h1 : 3 ^ 3 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3_lo
    have h2 : 19 ^ 8 ≤ 19 ^ e19 := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 29 ≤ 29 ^ e29 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 29) he29_lo
    have h4 : 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 8 * 29 * 67 * 71 * 73 ≤
        3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * 67 * 71 * 73 := by
      have hm1 := Nat.mul_le_mul_right (7 * 17 ^ 2) h1
      have hm2 := Nat.mul_le_mul hm1 h2
      have hm3 := Nat.mul_le_mul hm2 h3
      have hm4 := Nat.mul_le_mul_right (67 * 71 * 73) hm3
      simpa [mul_assoc] using hm4
    have h5 : LIMIT ≤ 3 ^ 3 * 7 * 17 ^ 2 * 19 ^ 8 * 29 * 67 * 71 * 73 := by norm_num [LIMIT]
    omega
  have he29_hi : e29 ≤ 6 := by
    by_contra hgt
    have h1 : 3 ^ 3 ≤ 3 ^ e3 := Nat.pow_le_pow_right (by decide) he3_lo
    have h2 : 19 ≤ 19 ^ e19 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 19) he19_lo
    have h3 : 29 ^ 7 ≤ 29 ^ e29 := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 3 ^ 3 * 7 * 17 ^ 2 * 19 * 29 ^ 7 * 67 * 71 * 73 ≤
        3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 * 67 * 71 * 73 := by
      have hm1 := Nat.mul_le_mul_right (7 * 17 ^ 2) h1
      have hm2 := Nat.mul_le_mul hm1 h2
      have hm3 := Nat.mul_le_mul hm2 h3
      have hm4 := Nat.mul_le_mul_right (67 * 71 * 73) hm3
      simpa [mul_assoc] using hm4
    have h5 : LIMIT ≤ 3 ^ 3 * 7 * 17 ^ 2 * 19 * 29 ^ 7 * 67 * 71 * 73 := by norm_num [LIMIT]
    omega
  set base := 3 ^ e3 * 7 * 289 * 19 ^ e19 * 29 ^ e29
  set sbase := sigmaPE 3 e3 * 8 * 307 * sigmaPE 19 e19 * sigmaPE 29 e29
  have hbase_eq : base = 3 ^ e3 * 7 * 17 ^ 2 * 19 ^ e19 * 29 ^ e29 := by dsimp only [base]; ring
  have hsbase_gt14 : 14 < sbase := by
    have h1 : 1 ≤ sigmaPE 3 e3 := sigmaPE_pos 3 e3
    have h2 : 1 ≤ sigmaPE 19 e19 := sigmaPE_pos 19 e19
    have h3 : 1 ≤ sigmaPE 29 e29 := sigmaPE_pos 29 e29
    have h4 : 1 * 8 * 307 * 1 * 1 ≤ sbase :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 307 (Nat.mul_le_mul_right 8 h1)) h2) h3
    omega
  have hbase_odd : Odd base := by
    dsimp only [base]
    exact ((((Odd.pow (by decide : Odd 3)).mul (by decide : Odd 7)).mul (by decide : Odd 289)).mul
      (Odd.pow (by decide : Odd 19))).mul (Odd.pow (by decide : Odd 29))
  obtain ⟨hbase_def, hPrim_a1, hPrim_a2⟩ :=
    h2_prim_bounds hp1_p hp2_p hp3_p hp1_67 hp2_71 hp3_73 hp12 ha1_pos ha2_pos ha3_pos
      (by rw [← hn_eq]; exact hPrim)
  have hgcd_base : Nat.gcd base sbase = 1 ∨ Nat.gcd base sbase = 3 ∨ Nat.gcd base sbase = 7 := by
    have hg_n : Nat.gcd base sbase ∣ n := dvd_trans (Nat.gcd_dvd_left base sbase) ⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3, by rw [hn_eq, hbase_eq]; ring⟩
    have hg_s : Nat.gcd base sbase ∣ ∑ d ∈ n.divisors, d :=
      dvd_trans (Nat.gcd_dvd_right base sbase) ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hsig_eq]; dsimp only [sbase]; ring⟩
    exact odd_dvd_delta hbase_odd (Nat.gcd_dvd_left base sbase) (Nat.dvd_sub hg_s (dvd_mul_of_dvd_right hg_n 2)) hDel
  have hgcd6 : let g := Nat.gcd (base * p1 ^ a1) (sbase * sigmaPE p1 a1); g = 1 ∨ g = 3 ∨ g = 7 := by
    have hd6_odd : Odd (base * p1 ^ a1) := hbase_odd.mul (Odd.pow hp1_odd)
    have hg_n : Nat.gcd (base * p1 ^ a1) (sbase * sigmaPE p1 a1) ∣ n :=
      dvd_trans (Nat.gcd_dvd_left _ _) ⟨p2 ^ a2 * p3 ^ a3, by rw [hn_eq, hbase_eq]; ring⟩
    have hg_s : Nat.gcd (base * p1 ^ a1) (sbase * sigmaPE p1 a1) ∣ ∑ d ∈ n.divisors, d :=
      dvd_trans (Nat.gcd_dvd_right _ _) ⟨sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hsig_eq]; dsimp only [sbase]; ring⟩
    exact odd_dvd_delta hd6_odd (Nat.gcd_dvd_left _ _) (Nat.dvd_sub hg_s (dvd_mul_of_dvd_right hg_n 2)) hDel
  have hndvd_p1 : ¬ p1 ∣ sbase := fun hd =>
    hnot_dvd_both p1 (by omega) hp1_dvd_n
      (dvd_trans hd ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hsig_eq]; dsimp only [sbase]; ring⟩)
  have hndvd_p2 : ¬ p2 ∣ sbase * sigmaPE p1 a1 := fun hd =>
    hnot_dvd_both p2 (by omega) hp2_dvd_n
      (dvd_trans hd ⟨sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hsig_eq]; dsimp only [sbase]; ring⟩)
  have hok_triple : checkTriple e3 e19 e29 = true :=
    checkAllTriples e3 e19 e29 he3_lo he3_hi he19_lo he19_hi he29_lo he29_hi
  simp only [checkTriple] at hok_triple
  have hM_le' : base * 67 * 71 * 73 < LIMIT := by rw [hbase_eq]; exact hM_le
  rw [if_neg (by omega), if_neg (by omega)] at hok_triple
  have hab_min : 2 * base * 66 * 70 * 72 < sbase * 67 * 71 * 73 := by
    by_contra hle
    have hab : sbase * 67 * 71 * 73 ≤ 2 * base * 66 * 70 * 72 := Nat.le_of_not_gt hle
    have ht1 : sigmaPE p1 a1 * 66 < p1 ^ a1 * 67 := sigmaPE_mul_sub_lt_of_le (b := 67) (by decide) hp1_67 a1
    have ht2 : sigmaPE p2 a2 * 70 < p2 ^ a2 * 71 := sigmaPE_mul_sub_lt_of_le (b := 71) (by decide) hp2_71 a2
    have ht3 : sigmaPE p3 a3 * 72 < p3 ^ a3 * 73 := sigmaPE_mul_sub_lt_of_le (b := 73) (by decide) hp3_73 a3
    have h123 : (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * (66 * 70 * 72) <
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * (67 * 71 * 73) := by
      have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt ht1 ht2) ht3
      calc (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * (66 * 70 * 72)
          = ((sigmaPE p1 a1 * 66) * (sigmaPE p2 a2 * 70)) * (sigmaPE p3 a3 * 72) := by ring
        _ < ((p1 ^ a1 * 67) * (p2 ^ a2 * 71)) * (p3 ^ a3 * 73) := hm
        _ = (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * (67 * 71 * 73) := by ring
    have h4 : (sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * (66 * 70 * 72) <
        (2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) * (66 * 70 * 72) := by
      calc (sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * (66 * 70 * 72)
          = sbase * ((sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3) * (66 * 70 * 72)) := by ring
        _ < sbase * ((p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * (67 * 71 * 73)) := Nat.mul_lt_mul_of_pos_left h123 (by omega)
        _ = (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * (sbase * 67 * 71 * 73) := by ring
        _ ≤ (p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * (2 * base * 66 * 70 * 72) := Nat.mul_le_mul_left _ hab
        _ = (2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) * (66 * 70 * 72) := by ring
    have hcontra := Nat.lt_of_mul_lt_mul_right h4
    have hAb' : 2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) < sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
      rw [hbase_eq, ← hn_eq, ← hsig_eq]; exact hAb_div
    omega
  rw [if_neg (by omega)] at hok_triple
  have hgc_false : (!(Nat.gcd base sbase == 1 || Nat.gcd base sbase == 3 || Nat.gcd base sbase == 7)) = false := by
    rcases hgcd_base with h | h | h <;> simp [h]
  rw [if_neg (by rw [hgc_false]; decide)] at hok_triple
  change checkP1List base sbase primesPool = true at hok_triple
  have hn_lt_b : base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < LIMIT := by
    rw [hbase_eq, ← hn_eq]; exact hn_lt
  have hAb_b : 2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) < sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [hbase_eq, ← hn_eq, ← hsig_eq]; exact hAb_div
  have hDel_b : let d := sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 - 2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)
      d = 2 ∨ d = 6 ∨ d = 14 := by
    dsimp only; rw [hbase_eq, ← hn_eq, ← hsig_eq]; exact hDel
  have hp1_mem : p1 ∈ primesPool := mem_primesPool_of_prime hp1_p hp1_odd hp1_67 (by omega) hp1_ne307
  have hp2_mem : p2 ∈ primesPool ∨ ∀ q ∈ primesPool, q < p2 := by
    by_cases hle : p2 ≤ 25098
    · have hle' : p2 ≤ 25097 := by rcases hp2_odd with ⟨k, hk⟩; omega
      exact Or.inl (mem_primesPool_of_prime hp2_p hp2_odd (by omega) hle' hp2_ne307)
    · exact Or.inr (fun q hq => lt_of_le_of_lt (primesPool_le25098 q hq) (by omega))
  exact checkP1List_sound hsbase_gt14 hp1_lt655 (by omega) hp12 hp23 hp3_ne307 ha1_pos ha2_pos ha3_pos
    hn_lt_b hAb_b hDel_b
    hPrim_a1 hPrim_a2 hgcd6 hndvd_p1 hndvd_p2
    primesPool primesPool_pw (fun q hq => by have := primesPool_ge67 q hq; omega)
    hp1_mem hp2_mem hok_triple

end Erdos470Box17Sq63H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H4_R1.H2 :=
  Erdos470Box17Sq63H2.h2_proof
