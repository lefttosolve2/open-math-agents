import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H3.R1.H3.R1.H1:
-- hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H3.R1.H3.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction by @AndrewRegnier;
-- reuses the audited pure-ℕ sigmaPE, cofactor interval-coverage lifting, and unique last-prime framework
-- from the checked cutoff-61 proof (R1.H3.R1.H4.R1.H1).

/-!
# Box Closure (`3^2, 7^(≥1), 17^(≥1), 19^(≥1)` and Four Primes `≥ 29`) for Erdős #470

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H3_R1.H1`:
no weird `n < 10^21` with every proper divisor deficient can have prime-power factorization
`[(3, 2), (7, e₇), (17, e₁₇), (19, e₁₉), (p₁, a₁), (p₂, a₂), (p₃, a₃), (p₄, a₄)]`
with `1 ≤ e₇, e₁₇, e₁₉` and strictly increasing odd primes `29 ≤ p₁ < p₂ < p₃ < p₄`.

## Proof structure
1. **Prefix abundance cuts & exponent bounds:** Unpacks the exact prefix (`3^2` exact) and
   certifies `29 ≤ p₁ < 72`, `31 ≤ p₂ < 139`, `37 ≤ p₃`, `41 ≤ p₄`, prefix ratio upper bound
   `29393 / 15552`, and product bounds `1 ≤ e₇ ≤ 13`, `1 ≤ e₁₇ ≤ 9`, `1 ≤ e₁₉ ≤ 9`.
2. **Non-circular lifting & seed `M = 20,349` coverage (handling odd & even `σ(n)` uniformly):**
   Certifies via `decide +kernel` that the `23` proper divisors of `M = 20,349` (sum `17,091`)
   cover `[0, 1]`, `[3, 4]`, `[7, 13]`, and `[16, 17,075]`. Lifts across `7^(e₇-1)`, `17^(e₁₇-1)`,
   `19^(e₁₉-1)` via certified cofactors (`cof7`, `cof17`, `cof19`) and across `p₁^a₁`, `p₂^a₂`,
   `p₃^a₃`, `p₄^a₄` using:
   - a pure-arithmetic `p₃` lift bound (`Q₂ < 3601 → K = 1 → p₃ < 150`; `Q₂ ≥ 3601 → M·Q₂·(U₀·Q₂-14)² ≥ 256·10^21`), and
   - a non-circular `1,545`-node pre-check `pre2_ok` certifying `2·d₇ - σ(d₇) > 38` for all
     `Q₃ < 6,800,000`, which proves `16·p₄ + 15 ≤ U₀·Q₃` unconditionally.
   Combined with `n / 3` deficiency (`6·σ(n) < 13·n`) and `n.Weird`, this forces
   `Δ(n) = σ(n) - 2·n ∈ {2, 5, 6, 14, 15}` **without assuming `2 ∣ σ(n)`** (covering the
   all-even-exponent / square case uniformly). Since `2 ∤ n` and `5 ∤ n`, any `d ∣ n` and
   `s ∣ σ(n)` still satisfy `gcd(d, s) ∈ {1, 3, 7}`, and no prime `p ≥ 17` dividing `n` divides `σ(n)`.
3. **O(1) leaf exclusion & 7 balanced kernel DFS shards:**
   For `a₄ = 1`, checks `D₇ ∣ (sd₇ - δ)` for `δ ∈ {2, 5, 6, 14, 15}`. For `a₄ ≥ 2`,
   `unique_p4_of_a4_ge2` uniquely pins `p₄ = sd₇ / D₇ + 1` (valid since `15 < sd₇`).
   A sieve-certified pool of `951` primes in `[29, 7561]` and `7` balanced `decide +kernel`
   shards (`56,073` total 7-prime nodes, `≤ 12,054` per shard) verify zero survivors.
-/

namespace Erdos470Box3Sq29H1

private def LIMIT : ℕ := 10 ^ 21
private def M : ℕ := 20349
private def U0 : ℕ := 17075
private def Q3_LIM : ℕ := 6800000

/- ### Part 1: Pure-`ℕ` `sigmaPE` arithmetic and `n / 3` deficiency (`v₃ = 2`) -/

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

private lemma div3_deficiency_v3_eq2 {tail : List (ℕ × ℕ)}
    (hpw : ((3, 2) :: tail).Pairwise (fun a b => a.1 < b.1))
    (hprimes : ∀ x ∈ (3, 2) :: tail, x.1.Prime)
    (hPrim : ∀ d ∈ ((((3, 2) :: tail) : List (ℕ × ℕ)).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.properDivisors, d.Deficient) :
    6 * (∑ d ∈ ((((3, 2) :: tail) : List (ℕ × ℕ)).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.divisors, d) <
      13 * ((((3, 2) :: tail) : List (ℕ × ℕ)).map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod := by
  let L := (3, 2) :: tail
  let L3 := (3, 1) :: tail
  let n := (L.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
  let n3 := (L3.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod
  have hn3_mul : n3 * 3 = n := by
    dsimp only [n3, L3, n, L]; simp only [List.map_cons, List.prod_cons]; ring
  have htail_pos : 0 < (tail.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod :=
    list_prod_pos _ (fun y hy => by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact pow_pos (hprimes x (List.mem_cons_of_mem _ hx)).pos _)
  have hn3_pos : 0 < n3 := by
    dsimp only [n3, L3]; simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (by decide) htail_pos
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
  have hrel : 4 * (∑ d ∈ n.divisors, d) = 13 * (∑ d ∈ n3.divisors, d) := by
    rw [hsig_n, hsig_n3]; dsimp only [L, L3]; simp only [List.map_cons, List.prod_cons]
    have h1 : sigmaPE 3 2 = 13 := by decide
    have h2 : sigmaPE 3 1 = 4 := by decide
    rw [h1, h2]; ring
  have h1 : 3 * (13 * (∑ d ∈ n3.divisors, d)) < 3 * (13 * (2 * n3)) :=
    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hsig3_lt (by decide)) (by decide)
  have h2 : 3 * (13 * (∑ d ∈ n3.divisors, d)) = 2 * (6 * (∑ d ∈ n.divisors, d)) := by omega
  have h3 : 3 * (13 * (2 * n3)) = 2 * (13 * n) := by
    calc 3 * (13 * (2 * n3)) = 2 * (13 * (n3 * 3)) := by ring
      _ = 2 * (13 * n) := by rw [hn3_mul]
  rw [h2, h3] at h1
  exact Nat.lt_of_mul_lt_mul_left h1

private lemma odd_no5_dvd_delta {g d Δ : ℕ} (h2d : ¬ 2 ∣ d) (h5d : ¬ 5 ∣ d) (hgd : g ∣ d)
    (hgΔ : g ∣ Δ) (hΔ : Δ = 2 ∨ Δ = 5 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 15) :
    g = 1 ∨ g = 3 ∨ g = 7 := by
  have h2 : ¬ 2 ∣ g := fun h => h2d (dvd_trans h hgd)
  have h5 : ¬ 5 ∣ g := fun h => h5d (dvd_trans h hgd)
  have hle : g ≤ 15 := by
    rcases hΔ with rfl | rfl | rfl | rfl | rfl
    · exact le_trans (Nat.le_of_dvd (by decide) hgΔ) (by decide)
    · exact le_trans (Nat.le_of_dvd (by decide) hgΔ) (by decide)
    · exact le_trans (Nat.le_of_dvd (by decide) hgΔ) (by decide)
    · exact le_trans (Nat.le_of_dvd (by decide) hgΔ) (by decide)
    · exact Nat.le_of_dvd (by decide) hgΔ
  rcases hΔ with rfl | rfl | rfl | rfl | rfl <;> (interval_cases g <;> simp_all)

private lemma unique_p4_of_a4_ge2 {d7 sd7 p4 a4 : ℕ}
    (hsd7 : 15 < sd7) (hdef : sd7 < 2 * d7)
    (hp4 : 2 ≤ p4) (ha4 : 2 ≤ a4)
    (hAb : 2 * (d7 * p4 ^ a4) < sd7 * sigmaPE p4 a4)
    (hDel : sd7 * sigmaPE p4 a4 ≤ 2 * (d7 * p4 ^ a4) + 15) :
    p4 = sd7 / (2 * d7 - sd7) + 1 := by
  set D7 := 2 * d7 - sd7
  have hD7_pos : 0 < D7 := by omega
  have h2d7 : 2 * d7 = sd7 + D7 := by omega
  have hup : D7 * p4 < sd7 + D7 := by
    have h1 : 2 * d7 * p4 ^ a4 * (p4 - 1) < sd7 * (sigmaPE p4 a4 * (p4 - 1)) := by
      have := Nat.mul_lt_mul_of_pos_right hAb (by omega : 0 < p4 - 1)
      simpa [mul_assoc] using this
    have h2 : sd7 * (sigmaPE p4 a4 * (p4 - 1)) < sd7 * (p4 * p4 ^ a4) :=
      Nat.mul_lt_mul_of_pos_left (sigmaPE_mul_sub_lt (by omega) a4) (by omega)
    have h3 : (2 * d7 * (p4 - 1)) * p4 ^ a4 < (sd7 * p4) * p4 ^ a4 := by
      have h12 := lt_trans h1 h2
      calc (2 * d7 * (p4 - 1)) * p4 ^ a4
          = 2 * d7 * p4 ^ a4 * (p4 - 1) := by ring
        _ < sd7 * (p4 * p4 ^ a4) := h12
        _ = (sd7 * p4) * p4 ^ a4 := by ring
    have h4 : 2 * d7 * (p4 - 1) < sd7 * p4 := Nat.lt_of_mul_lt_mul_right h3
    have hsub : 2 * d7 * (p4 - 1) + 2 * d7 = 2 * d7 * p4 := by
      have : 2 * d7 * (p4 - 1) + 2 * d7 * 1 = 2 * d7 * ((p4 - 1) + 1) := by rw [← Nat.mul_add]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ p4)] using this
    have h5 : (sd7 + D7) * p4 < sd7 * p4 + (sd7 + D7) := by rw [← h2d7]; omega
    have h6 : (sd7 + D7) * p4 = sd7 * p4 + D7 * p4 := by ring
    omega
  have hlo : sd7 < D7 * p4 := by
    have htop := sigmaPE_ge_top_two_add_one (p := p4) ha4
    have h1 : sd7 * (p4 ^ a4 + p4 ^ (a4 - 1) + 1) ≤ (sd7 + D7) * p4 ^ a4 + 15 := by
      calc sd7 * (p4 ^ a4 + p4 ^ (a4 - 1) + 1)
          ≤ sd7 * sigmaPE p4 a4 := Nat.mul_le_mul_left sd7 htop
        _ ≤ 2 * (d7 * p4 ^ a4) + 15 := hDel
        _ = (sd7 + D7) * p4 ^ a4 + 15 := by rw [← h2d7]; ring
    have h2 : sd7 * p4 ^ (a4 - 1) < D7 * p4 ^ a4 := by
      have hL : sd7 * (p4 ^ a4 + p4 ^ (a4 - 1) + 1) = sd7 * p4 ^ a4 + sd7 * p4 ^ (a4 - 1) + sd7 := by ring
      have hR : (sd7 + D7) * p4 ^ a4 + 15 = sd7 * p4 ^ a4 + D7 * p4 ^ a4 + 15 := by ring
      omega
    have hpow : p4 ^ a4 = p4 * p4 ^ (a4 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h3 : sd7 * p4 ^ (a4 - 1) < (D7 * p4) * p4 ^ (a4 - 1) := by
      simpa [hpow, mul_assoc] using h2
    exact Nat.lt_of_mul_lt_mul_right h3
  have hdm : D7 * (sd7 / D7) + sd7 % D7 = sd7 := Nat.div_add_mod sd7 D7
  have hmlt : sd7 % D7 < D7 := Nat.mod_lt sd7 hD7_pos
  have hlt1 : D7 * (sd7 / D7) < D7 * p4 := by omega
  have hlt2 : D7 * p4 < D7 * (sd7 / D7 + 2) := by
    have : D7 * (sd7 / D7 + 2) = D7 * (sd7 / D7) + D7 + D7 := by ring
    omega
  have hp_lo : sd7 / D7 < p4 := Nat.lt_of_mul_lt_mul_left hlt1
  have hp_hi : p4 < sd7 / D7 + 2 := Nat.lt_of_mul_lt_mul_left hlt2
  omega

/- ### Part 2: Interval-coverage certification and multiplicative lifting -/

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
  6783, 2907, 2261, 1197, 1071, 969, 399, 357, 323, 171, 153, 133,
  119, 63, 57, 51, 21, 19, 17, 9, 7, 3, 1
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
private lemma divListM_cov_one : coversInterval divListM 1 1 = true := by decide +kernel
private lemma divListM_cov_small1 : coversInterval divListM 3 4 = true := by decide +kernel
private lemma divListM_cov_small2 : coversInterval divListM 7 13 = true := by decide +kernel

private def cof7 : List ℕ := [19, 17, 9, 3, 1]
private def cof17 : List ℕ := [21, 19, 9, 7, 3, 1]
private def cof19 : List ℕ := [63, 51, 21, 17, 9, 7, 3, 1]

private lemma cof7_nd : cof7.Nodup := by decide
private lemma cof7_all : cof7.all (fun d => decide (M % d = 0) && decide (d % 7 ≠ 0)) = true := by decide
private lemma cof7_cov : coversInterval cof7 17 (17 + 7 - 1) = true := by decide

private lemma cof17_nd : cof17.Nodup := by decide
private lemma cof17_all : cof17.all (fun d => decide (M % d = 0) && decide (d % 17 ≠ 0)) = true := by decide
private lemma cof17_cov : coversInterval cof17 19 (19 + 17 - 1) = true := by decide

private lemma cof19_nd : cof19.Nodup := by decide
private lemma cof19_all : cof19.all (fun d => decide (M % d = 0) && decide (d % 19 ≠ 0)) = true := by decide
private lemma cof19_cov : coversInterval cof19 66 (66 + 19 - 1) = true := by decide

/- ### Part 3: Sieve-certified prime pool `[29, 7561]` -/

private def smallPrimes89 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private def hasSmallDiv (n : ℕ) : Bool :=
  smallPrimes89.any (fun q => decide (q < n) && decide (n % q == 0))

private lemma not_prime_of_hasSmallDiv {n : ℕ} (h : hasSmallDiv n = true) : ¬ n.Prime := by
  have hall : ∀ q ∈ smallPrimes89, 2 ≤ q := by decide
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
      else hasSmallDiv cur && checkPoolComplete steps (cur + 2) (p :: rest)
    | [] => hasSmallDiv cur && checkPoolComplete steps (cur + 2) []

private lemma checkPoolComplete_mem :
    ∀ (steps cur : ℕ) (ps : List ℕ),
      checkPoolComplete steps cur ps = true →
      ∀ p, p.Prime → cur ≤ p → p < cur + 2 * steps → (p - cur) % 2 = 0 → p ∈ ps
  | 0, cur, ps, _, p, _, h1, h2, _ => by omega
  | steps + 1, cur, ps, hok, p, hp, hlo, hhi, hpar => by
    cases ps with
    | nil =>
      simp only [checkPoolComplete, Bool.and_eq_true] at hok
      by_cases heq : p = cur
      · subst heq; exact absurd hp (not_prime_of_hasSmallDiv hok.1)
      · exact checkPoolComplete_mem steps (cur + 2) [] hok.2 p hp (by omega) (by omega) (by omega)
    | cons q rest =>
      simp only [checkPoolComplete] at hok
      split at hok
      · next hq =>
        simp only [beq_iff_eq] at hq
        by_cases heq : p = cur
        · subst heq; rw [hq]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _
            (checkPoolComplete_mem steps (cur + 2) rest hok p hp (by omega) (by omega) (by omega))
      · simp only [Bool.and_eq_true] at hok
        by_cases heq : p = cur
        · subst heq; exact absurd hp (not_prime_of_hasSmallDiv hok.1)
        · exact checkPoolComplete_mem steps (cur + 2) (q :: rest) hok.2 p hp (by omega) (by omega) (by omega)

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

private def primesPool : List ℕ :=
[
  29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
  181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
  271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
  373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461,
  463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
  577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661,
  673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773,
  787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883,
  887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009,
  1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103,
  1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229,
  1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327,
  1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471,
  1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579,
  1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697,
  1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823,
  1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951,
  1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081,
  2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207,
  2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333,
  2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437,
  2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591,
  2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699,
  2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803,
  2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953,
  2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083,
  3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229,
  3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359,
  3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499,
  3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613,
  3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733,
  3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877,
  3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007,
  4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133,
  4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261,
  4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421,
  4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549,
  4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679,
  4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817,
  4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969,
  4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099,
  5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237,
  5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407,
  5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519,
  5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657,
  5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801,
  5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903,
  5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079,
  6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217,
  6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337,
  6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481,
  6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653,
  6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781,
  6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911,
  6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039,
  7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211,
  7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351,
  7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523,
  7529, 7537, 7541, 7547, 7549, 7559, 7561
]

private lemma primesPool_complete : checkPoolComplete 3767 29 primesPool = true := by
  decide +kernel

private lemma primesPool_pw : primesPool.Pairwise (· < ·) :=
  (checkPoolComplete_bounds_and_pw 3767 29 primesPool primesPool_complete).2

private lemma primesPool_ge29 : ∀ q ∈ primesPool, 29 ≤ q :=
  fun q hq => ((checkPoolComplete_bounds_and_pw 3767 29 primesPool primesPool_complete).1 q hq).1

private lemma primesPool_le7562 : ∀ q ∈ primesPool, q ≤ 7562 :=
  fun q hq => by
    have hq_lt : q < 29 + 2 * 3767 :=
      ((checkPoolComplete_bounds_and_pw 3767 29 primesPool primesPool_complete).1 q hq).2
    omega

private lemma mem_primesPool_of_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hlo : 29 ≤ p) (hhi : p ≤ 7561) : p ∈ primesPool := by
  rcases hodd with ⟨k, rfl⟩
  exact checkPoolComplete_mem 3767 29 primesPool primesPool_complete (2 * k + 1) hp hlo (by omega) (by omega)

/- ### Part 4: Non-circular pre-check `pre2_ok` (`Q₃ < 6,800,000 → 2·d₇ - σ(d₇) > 38`) -/

private def checkPre2A3 (q2 d6 sd6 p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe3, sig3 =>
    if Q3_LIM ≤ q2 * pe3 then true
    else
      let d7 := d6 * pe3
      let sd7 := sd6 * sig3
      if 2 * d7 ≤ sd7 then true
      else (38 < 2 * d7 - sd7) && checkPre2A3 q2 d6 sd6 p3 fuel (pe3 * p3) (sig3 + pe3 * p3)

private def checkPre2P3 (q2 d6 sd6 : ℕ) : List ℕ → Bool
  | [] => false
  | p3 :: rest =>
    if Q3_LIM ≤ q2 * p3 then true
    else if sd6 * p3 * (p3 + 2) ≤ 2 * d6 * (p3 - 1) * (p3 + 1) then true
    else checkPre2A3 q2 d6 sd6 p3 8 p3 (1 + p3) && checkPre2P3 q2 d6 sd6 rest

private def checkPre2A2 (q1 d5 sd5 p2 : ℕ) (rest : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe2, sig2 =>
    if Q3_LIM ≤ q1 * pe2 * (p2 + 2) then true
    else
      let q2 := q1 * pe2
      let d6 := d5 * pe2
      let sd6 := sd5 * sig2
      if 2 * d6 ≤ sd6 then true
      else checkPre2P3 q2 d6 sd6 rest && checkPre2A2 q1 d5 sd5 p2 rest fuel (pe2 * p2) (sig2 + pe2 * p2)

private def checkPre2P2 (q1 d5 sd5 : ℕ) : List ℕ → Bool
  | [] => false
  | p2 :: rest =>
    if 139 ≤ p2 then true
    else if Q3_LIM ≤ q1 * p2 * (p2 + 2) then true
    else checkPre2A2 q1 d5 sd5 p2 rest 8 p2 (1 + p2) && checkPre2P2 q1 d5 sd5 rest

private def checkPre2A1 (k base sbase p1 : ℕ) (rest : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe1, sig1 =>
    if Q3_LIM ≤ k * pe1 * (p1 + 2) * (p1 + 4) then true
    else
      let q1 := k * pe1
      let d5 := base * pe1
      let sd5 := sbase * sig1
      if 2 * d5 ≤ sd5 then true
      else checkPre2P2 q1 d5 sd5 rest && checkPre2A1 k base sbase p1 rest fuel (pe1 * p1) (sig1 + pe1 * p1)

private def checkPre2P1 (k base sbase : ℕ) : List ℕ → Bool
  | [] => false
  | p1 :: rest =>
    if 72 ≤ p1 then true
    else if Q3_LIM ≤ k * p1 * (p1 + 2) * (p1 + 4) then true
    else checkPre2A1 k base sbase p1 rest 8 p1 (1 + p1) && checkPre2P1 k base sbase rest

private def checkPre2Triple (e7 e17 e19 : ℕ) : Bool :=
  let k := 7 ^ (e7 - 1) * 17 ^ (e17 - 1) * 19 ^ (e19 - 1)
  if Q3_LIM ≤ k * 29 * 31 * 37 then true
  else
    let base := M * k
    let sbase := 13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19
    if 2 * base ≤ sbase then true
    else checkPre2P1 k base sbase primesPool

private lemma pre2_all_ok :
    ([1, 2, 3] : List ℕ).all (fun e7 =>
      ([1, 2] : List ℕ).all (fun e17 =>
        ([1, 2] : List ℕ).all (fun e19 => checkPre2Triple e7 e17 e19))) = true := by
  decide +kernel

private lemma checkPre2A3_sound {q2 d6 sd6 p3 a3 : ℕ} (hp3 : 2 ≤ p3)
    (hPrim_a3 : ∀ j, 1 ≤ j → j ≤ a3 → sd6 * sigmaPE p3 j < 2 * (d6 * p3 ^ j))
    (hD_le38 : 2 * (d6 * p3 ^ a3) - sd6 * sigmaPE p3 a3 ≤ 38)
    (hq3_lt : q2 * p3 ^ a3 < Q3_LIM) :
    ∀ (fuel j : ℕ), 1 ≤ j → j ≤ a3 →
      checkPre2A3 q2 d6 sd6 p3 fuel (p3 ^ j) (sigmaPE p3 j) = true → False
  | 0, _, _, _, hok => by simp [checkPre2A3] at hok
  | fuel + 1, j, hj1, hja, hok => by
    simp only [checkPre2A3] at hok
    split at hok
    · next hge =>
      have : q2 * p3 ^ j ≤ q2 * p3 ^ a3 := Nat.mul_le_mul_left q2 (Nat.pow_le_pow_right (by omega) hja)
      exact not_lt_of_ge (le_trans hge this) hq3_lt
    · have hdef_j := hPrim_a3 j hj1 hja
      rw [if_neg (by omega)] at hok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      by_cases heq : a3 = j
      · subst heq; omega
      · have hstep_pow : p3 ^ j * p3 = p3 ^ (j + 1) := by rw [pow_succ]
        have hstep_sig : sigmaPE p3 j + p3 ^ (j + 1) = sigmaPE p3 (j + 1) := rfl
        have hnext := hok.2
        rw [hstep_pow, hstep_sig] at hnext
        exact checkPre2A3_sound hp3 hPrim_a3 hD_le38 hq3_lt fuel (j + 1) (by omega) (by omega) hnext

private lemma checkPre2P3_sound {q2 d6 sd6 p3 a3 p4 a4 : ℕ}
    (hsd6 : 0 < sd6) (hp3_ge : 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (ha3 : 1 ≤ a3)
    (hq3_lt : q2 * p3 ^ a3 < Q3_LIM)
    (hAb : 2 * (d6 * p3 ^ a3 * p4 ^ a4) < sd6 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hPrim_a3 : ∀ j, 1 ≤ j → j ≤ a3 → sd6 * sigmaPE p3 j < 2 * (d6 * p3 ^ j))
    (hD_le38 : 2 * (d6 * p3 ^ a3) - sd6 * sigmaPE p3 a3 ≤ 38) :
    ∀ ps : List ℕ, ps.Pairwise (· < ·) → (∀ q ∈ ps, 2 ≤ q) →
      p3 ∈ ps → checkPre2P3 q2 d6 sd6 ps = true → False
  | [], _, _, hmem, _ => by simp at hmem
  | q :: rest, hpw, hq2, hmem, hok => by
    rw [List.pairwise_cons] at hpw
    have hq_ge2 : 2 ≤ q := hq2 q (List.mem_cons_self ..)
    have hq_le_p3 : q ≤ p3 := by
      rcases List.mem_cons.mp hmem with rfl | hr
      · exact le_rfl
      · exact le_of_lt (hpw.1 p3 hr)
    simp only [checkPre2P3] at hok
    split at hok
    · next hge =>
      have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega) ha3
      have : q2 * q ≤ q2 * p3 ^ a3 := Nat.mul_le_mul_left q2 (by omega)
      exact not_lt_of_ge (le_trans hge this) hq3_lt
    · split at hok
      · next hab =>
        have h1 : sigmaPE p3 a3 * (q - 1) < p3 ^ a3 * q :=
          sigmaPE_mul_sub_lt_of_le (b := q) hq_ge2 hq_le_p3 a3
        have h2 : sigmaPE p4 a4 * (q + 1) < p4 ^ a4 * (q + 2) :=
          sigmaPE_mul_sub_lt_of_le (b := q + 2) (by omega) (by omega) a4
        have h12 : (sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1)) <
            (p3 ^ a3 * p4 ^ a4) * (q * (q + 2)) := by
          have hm := Nat.mul_lt_mul_of_lt_of_lt h1 h2
          calc (sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1))
              = (sigmaPE p3 a3 * (q - 1)) * (sigmaPE p4 a4 * (q + 1)) := by ring
            _ < (p3 ^ a3 * q) * (p4 ^ a4 * (q + 2)) := hm
            _ = (p3 ^ a3 * p4 ^ a4) * (q * (q + 2)) := by ring
        have h3 : (sd6 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1)) <
            (2 * (d6 * p3 ^ a3 * p4 ^ a4)) * ((q - 1) * (q + 1)) := by
          calc (sd6 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1))
              = sd6 * ((sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1))) := by ring
            _ < sd6 * ((p3 ^ a3 * p4 ^ a4) * (q * (q + 2))) := Nat.mul_lt_mul_of_pos_left h12 hsd6
            _ = (p3 ^ a3 * p4 ^ a4) * (sd6 * q * (q + 2)) := by ring
            _ ≤ (p3 ^ a3 * p4 ^ a4) * (2 * d6 * (q - 1) * (q + 1)) := Nat.mul_le_mul_left _ hab
            _ = (2 * (d6 * p3 ^ a3 * p4 ^ a4)) * ((q - 1) * (q + 1)) := by ring
        have := Nat.lt_of_mul_lt_mul_right h3
        omega
      · simp only [Bool.and_eq_true] at hok
        by_cases heq : q = p3
        · subst heq
          have hok1' : checkPre2A3 q2 d6 sd6 q 8 (q ^ 1) (sigmaPE q 1) = true := by
            simpa [sigmaPE] using hok.1
          exact checkPre2A3_sound hp3_ge hPrim_a3 hD_le38 hq3_lt 8 1 le_rfl ha3 hok1'
        · have hmem' : p3 ∈ rest := by
            rcases List.mem_cons.mp hmem with rfl | hr
            · exact absurd rfl heq
            · exact hr
          exact checkPre2P3_sound hsd6 hp3_ge hp34 ha3 hq3_lt hAb hPrim_a3 hD_le38
            rest hpw.2 (fun r hr => hq2 r (List.mem_cons_of_mem _ hr)) hmem' hok.2

private lemma checkPre2A2_sound {q1 d5 sd5 p2 a2 p3 a3 p4 a4 : ℕ}
    (hsd5 : 0 < sd5) (hp2 : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (ha3 : 1 ≤ a3)
    (hPrim_a2 : ∀ j, 1 ≤ j → j ≤ a2 → sd5 * sigmaPE p2 j < 2 * (d5 * p2 ^ j))
    (hPrim_a3 : ∀ j, 1 ≤ j → j ≤ a3 → (sd5 * sigmaPE p2 a2) * sigmaPE p3 j < 2 * ((d5 * p2 ^ a2) * p3 ^ j))
    (hD_le38 : 2 * (d5 * p2 ^ a2 * p3 ^ a3) - sd5 * sigmaPE p2 a2 * sigmaPE p3 a3 ≤ 38)
    (hq3_lt : q1 * p2 ^ a2 * p3 ^ a3 < Q3_LIM)
    (hAb : 2 * (d5 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) < sd5 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    {rest : List ℕ} (hrest_pw : rest.Pairwise (· < ·)) (hrest_ge2 : ∀ q ∈ rest, 2 ≤ q) (hp3_mem : p3 ∈ rest) :
    ∀ (fuel j : ℕ), 1 ≤ j → j ≤ a2 →
      checkPre2A2 q1 d5 sd5 p2 rest fuel (p2 ^ j) (sigmaPE p2 j) = true → False
  | 0, _, _, _, hok => by simp [checkPre2A2] at hok
  | fuel + 1, j, hj1, hja, hok => by
    simp only [checkPre2A2] at hok
    have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega) ha3
    split at hok
    · next hge =>
      have : q1 * p2 ^ j * (p2 + 2) ≤ q1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left q1 (Nat.pow_le_pow_right (by omega) hja)) (by omega)
      exact not_lt_of_ge (le_trans hge this) hq3_lt
    · have hdef_j := hPrim_a2 j hj1 hja
      rw [if_neg (by omega)] at hok
      simp only [Bool.and_eq_true] at hok
      by_cases heq : a2 = j
      · subst heq
        exact checkPre2P3_sound (Nat.mul_pos hsd5 (sigmaPE_pos p2 a2)) (by omega) hp34 ha3
          hq3_lt hAb hPrim_a3 hD_le38 rest hrest_pw hrest_ge2 hp3_mem hok.1
      · have hstep_pow : p2 ^ j * p2 = p2 ^ (j + 1) := by rw [pow_succ]
        have hstep_sig : sigmaPE p2 j + p2 ^ (j + 1) = sigmaPE p2 (j + 1) := rfl
        have hnext := hok.2
        rw [hstep_pow, hstep_sig] at hnext
        exact checkPre2A2_sound hsd5 hp2 hp23 hp34 ha3 hPrim_a2 hPrim_a3 hD_le38 hq3_lt hAb
          hrest_pw hrest_ge2 hp3_mem fuel (j + 1) (by omega) (by omega) hnext

private lemma checkPre2P2_sound {q1 d5 sd5 p2 a2 p3 a3 p4 a4 : ℕ}
    (hsd5 : 0 < sd5) (hp2_lt139 : p2 < 139) (hp2_ge : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hPrim_a2 : ∀ j, 1 ≤ j → j ≤ a2 → sd5 * sigmaPE p2 j < 2 * (d5 * p2 ^ j))
    (hPrim_a3 : ∀ j, 1 ≤ j → j ≤ a3 → (sd5 * sigmaPE p2 a2) * sigmaPE p3 j < 2 * ((d5 * p2 ^ a2) * p3 ^ j))
    (hD_le38 : 2 * (d5 * p2 ^ a2 * p3 ^ a3) - sd5 * sigmaPE p2 a2 * sigmaPE p3 a3 ≤ 38)
    (hq3_lt : q1 * p2 ^ a2 * p3 ^ a3 < Q3_LIM)
    (hAb : 2 * (d5 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) < sd5 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    ∀ ps : List ℕ, ps.Pairwise (· < ·) → (∀ q ∈ ps, 2 ≤ q) →
      p2 ∈ ps → p3 ∈ ps → checkPre2P2 q1 d5 sd5 ps = true → False
  | [], _, _, hmem, _, _ => by simp at hmem
  | q :: rest, hpw, hq2, hmem2, hmem3, hok => by
    rw [List.pairwise_cons] at hpw
    have hq_le_p2 : q ≤ p2 := by
      rcases List.mem_cons.mp hmem2 with rfl | hr
      · exact le_rfl
      · exact le_of_lt (hpw.1 p2 hr)
    have hmem3' : p3 ∈ rest := by
      rcases List.mem_cons.mp hmem3 with rfl | hr
      · omega
      · exact hr
    simp only [checkPre2P2] at hok
    split at hok
    · omega
    · split at hok
      · next hge =>
        have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega) ha2
        have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega) ha3
        have : q1 * q * (q + 2) ≤ q1 * p2 ^ a2 * p3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left q1 (by omega)) (by omega)
        exact not_lt_of_ge (le_trans hge this) hq3_lt
      · simp only [Bool.and_eq_true] at hok
        by_cases heq : q = p2
        · subst heq
          have hok1' : checkPre2A2 q1 d5 sd5 q rest 8 (q ^ 1) (sigmaPE q 1) = true := by
            simpa [sigmaPE] using hok.1
          exact checkPre2A2_sound hsd5 hp2_ge hp23 hp34 ha3 hPrim_a2 hPrim_a3 hD_le38 hq3_lt hAb
            hpw.2 (fun r hr => hq2 r (List.mem_cons_of_mem _ hr)) hmem3' 8 1 le_rfl ha2 hok1'
        · have hmem2' : p2 ∈ rest := by
            rcases List.mem_cons.mp hmem2 with rfl | hr
            · exact absurd rfl heq
            · exact hr
          exact checkPre2P2_sound hsd5 hp2_lt139 hp2_ge hp23 hp34 ha2 ha3 hPrim_a2 hPrim_a3 hD_le38 hq3_lt hAb
            rest hpw.2 (fun r hr => hq2 r (List.mem_cons_of_mem _ hr)) hmem2' hmem3' hok.2

private lemma checkPre2A1_sound {k base sbase p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hsbase : 0 < sbase) (hp1 : 2 ≤ p1) (hp2_lt139 : p2 < 139) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hPrim_a1 : ∀ j, 1 ≤ j → j ≤ a1 → sbase * sigmaPE p1 j < 2 * (base * p1 ^ j))
    (hPrim_a2 : ∀ j, 1 ≤ j → j ≤ a2 → (sbase * sigmaPE p1 a1) * sigmaPE p2 j < 2 * ((base * p1 ^ a1) * p2 ^ j))
    (hPrim_a3 : ∀ j, 1 ≤ j → j ≤ a3 → (sbase * sigmaPE p1 a1 * sigmaPE p2 a2) * sigmaPE p3 j < 2 * ((base * p1 ^ a1 * p2 ^ a2) * p3 ^ j))
    (hD_le38 : 2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) - sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 ≤ 38)
    (hq3_lt : k * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < Q3_LIM)
    (hAb : 2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) < sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    {rest : List ℕ} (hrest_pw : rest.Pairwise (· < ·)) (hrest_ge2 : ∀ q ∈ rest, 2 ≤ q) (hp2_mem : p2 ∈ rest) (hp3_mem : p3 ∈ rest) :
    ∀ (fuel j : ℕ), 1 ≤ j → j ≤ a1 →
      checkPre2A1 k base sbase p1 rest fuel (p1 ^ j) (sigmaPE p1 j) = true → False
  | 0, _, _, _, hok => by simp [checkPre2A1] at hok
  | fuel + 1, j, hj1, hja, hok => by
    simp only [checkPre2A1] at hok
    have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega) ha2
    have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega) ha3
    split at hok
    · next hge =>
      have : k * p1 ^ j * (p1 + 2) * (p1 + 4) ≤ k * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by omega) hja)) (by omega)) (by omega)
      exact not_lt_of_ge (le_trans hge this) hq3_lt
    · have hdef_j := hPrim_a1 j hj1 hja
      rw [if_neg (by omega)] at hok
      simp only [Bool.and_eq_true] at hok
      by_cases heq : a1 = j
      · subst heq
        exact checkPre2P2_sound (Nat.mul_pos hsbase (sigmaPE_pos p1 a1)) hp2_lt139 (by omega) hp23 hp34 ha2 ha3
          hPrim_a2 hPrim_a3 hD_le38 hq3_lt hAb rest hrest_pw hrest_ge2 hp2_mem hp3_mem hok.1
      · have hstep_pow : p1 ^ j * p1 = p1 ^ (j + 1) := by rw [pow_succ]
        have hstep_sig : sigmaPE p1 j + p1 ^ (j + 1) = sigmaPE p1 (j + 1) := rfl
        have hnext := hok.2
        rw [hstep_pow, hstep_sig] at hnext
        exact checkPre2A1_sound hsbase hp1 hp2_lt139 hp12 hp23 hp34 ha2 ha3 hPrim_a1 hPrim_a2 hPrim_a3
          hD_le38 hq3_lt hAb hrest_pw hrest_ge2 hp2_mem hp3_mem fuel (j + 1) (by omega) (by omega) hnext

private lemma checkPre2P1_sound {k base sbase p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hsbase : 0 < sbase) (hp1_lt72 : p1 < 72) (hp2_lt139 : p2 < 139)
    (hp1_ge : 2 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3)
    (hPrim_a1 : ∀ j, 1 ≤ j → j ≤ a1 → sbase * sigmaPE p1 j < 2 * (base * p1 ^ j))
    (hPrim_a2 : ∀ j, 1 ≤ j → j ≤ a2 → (sbase * sigmaPE p1 a1) * sigmaPE p2 j < 2 * ((base * p1 ^ a1) * p2 ^ j))
    (hPrim_a3 : ∀ j, 1 ≤ j → j ≤ a3 → (sbase * sigmaPE p1 a1 * sigmaPE p2 a2) * sigmaPE p3 j < 2 * ((base * p1 ^ a1 * p2 ^ a2) * p3 ^ j))
    (hD_le38 : 2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) - sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 ≤ 38)
    (hq3_lt : k * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < Q3_LIM)
    (hAb : 2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) < sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    ∀ ps : List ℕ, ps.Pairwise (· < ·) → (∀ q ∈ ps, 2 ≤ q) →
      p1 ∈ ps → p2 ∈ ps → p3 ∈ ps → checkPre2P1 k base sbase ps = true → False
  | [], _, _, hmem, _, _, _ => by simp at hmem
  | q :: rest, hpw, hq2, hmem1, hmem2, hmem3, hok => by
    rw [List.pairwise_cons] at hpw
    have hq_le_p1 : q ≤ p1 := by
      rcases List.mem_cons.mp hmem1 with rfl | hr
      · exact le_rfl
      · exact le_of_lt (hpw.1 p1 hr)
    have hmem2' : p2 ∈ rest := by
      rcases List.mem_cons.mp hmem2 with rfl | hr
      · omega
      · exact hr
    have hmem3' : p3 ∈ rest := by
      rcases List.mem_cons.mp hmem3 with rfl | hr
      · omega
      · exact hr
    simp only [checkPre2P1] at hok
    split at hok
    · omega
    · split at hok
      · next hge =>
        have hp1_le_pow : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right (by omega) ha1
        have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega) ha2
        have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega) ha3
        have : k * q * (q + 2) * (q + 4) ≤ k * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left k (by omega)) (by omega)) (by omega)
        exact not_lt_of_ge (le_trans hge this) hq3_lt
      · simp only [Bool.and_eq_true] at hok
        by_cases heq : q = p1
        · subst heq
          have hok1' : checkPre2A1 k base sbase q rest 8 (q ^ 1) (sigmaPE q 1) = true := by
            simpa [sigmaPE] using hok.1
          exact checkPre2A1_sound hsbase hp1_ge hp2_lt139 hp12 hp23 hp34 ha2 ha3 hPrim_a1 hPrim_a2 hPrim_a3
            hD_le38 hq3_lt hAb hpw.2 (fun r hr => hq2 r (List.mem_cons_of_mem _ hr)) hmem2' hmem3' 8 1 le_rfl ha1 hok1'
        · have hmem1' : p1 ∈ rest := by
            rcases List.mem_cons.mp hmem1 with rfl | hr
            · exact absurd rfl heq
            · exact hr
          exact checkPre2P1_sound hsbase hp1_lt72 hp2_lt139 hp1_ge hp12 hp23 hp34 ha1 ha2 ha3
            hPrim_a1 hPrim_a2 hPrim_a3 hD_le38 hq3_lt hAb
            rest hpw.2 (fun r hr => hq2 r (List.mem_cons_of_mem _ hr)) hmem1' hmem2' hmem3' hok.2

/- ### Part 5: Unconditional `Δ ∈ {2, 5, 6, 14, 15}` theorem -/

private lemma delta_in_small_set {e7 e17 e19 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (he7 : 1 ≤ e7) (he17 : 1 ≤ e17) (he19 : 1 ≤ e19)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_odd : Odd p1) (hp2_odd : Odd p2) (hp3_odd : Odd p3)
    (hp1_29 : 29 ≤ p1) (hp1_lt72 : p1 < 72)
    (hp2_31 : 31 ≤ p2) (hp2_lt139 : p2 < 139)
    (hp3_37 : 37 ≤ p3) (hp4_41 : 41 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hn_lt : 9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hweird : (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).Weird)
    (hDiv3 : 6 * (∑ d ∈ (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d) <
      13 * (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
    (hsig_eq : ∑ d ∈ (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d =
      13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hbase_def : 13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19 < 2 * (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19))
    (hPrim_a1 : ∀ j, 1 ≤ j → j ≤ a1 →
      (13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19) * sigmaPE p1 j <
      2 * ((9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19) * p1 ^ j))
    (hPrim_a2 : ∀ j, 1 ≤ j → j ≤ a2 →
      (13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19 * sigmaPE p1 a1) * sigmaPE p2 j <
      2 * ((9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1) * p2 ^ j))
    (hPrim_a3 : ∀ j, 1 ≤ j → j ≤ a3 →
      (13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2) * sigmaPE p3 j <
      2 * ((9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2) * p3 ^ j)) :
    let n := 9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
    let Δ := (∑ d ∈ n.divisors, d) - 2 * n
    Δ = 2 ∨ Δ = 5 ∨ Δ = 6 ∨ Δ = 14 ∨ Δ = 15 := by
  intro n Δ
  change 6 * (∑ d ∈ n.divisors, d) < 13 * n at hDiv3
  have hM_eq : M = 9 * 7 * 17 * 19 := by norm_num [M]
  set k7 := e7 - 1
  set k17 := e17 - 1
  set k19 := e19 - 1
  set m1 := M * 7 ^ k7
  set m2 := m1 * 17 ^ k17
  set m3 := m2 * 19 ^ k19
  set m4 := m3 * p1 ^ a1
  set m5 := m4 * p2 ^ a2
  set m6 := m5 * p3 ^ a3
  have hm3_fac : m3 = 9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 := by
    have h7 : 7 ^ e7 = 7 * 7 ^ k7 := by rw [← pow_succ', Nat.sub_add_cancel he7]
    have h17 : 17 ^ e17 = 17 * 17 ^ k17 := by rw [← pow_succ', Nat.sub_add_cancel he17]
    have h19 : 19 ^ e19 = 19 * 19 ^ k19 := by rw [← pow_succ', Nat.sub_add_cancel he19]
    dsimp only [m3, m2, m1]; rw [hM_eq, h7, h17, h19]; ring
  have hn_eq : n = m6 * p4 ^ a4 := by
    dsimp only [n, m6, m5, m4]; rw [hm3_fac]
  have hM_pos : 0 < M := by norm_num [M]
  have hm1_pos : 0 < m1 := Nat.mul_pos hM_pos (pow_pos (by decide) _)
  have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (pow_pos (by decide) _)
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (pow_pos (by decide) _)
  have hp1_pow_pos : 0 < p1 ^ a1 := pow_pos hp1_p.pos a1
  have hp2_pow_pos : 0 < p2 ^ a2 := pow_pos hp2_p.pos a2
  have hp3_pow_pos : 0 < p3 ^ a3 := pow_pos hp3_p.pos a3
  have hp4_pow_pos : 0 < p4 ^ a4 := pow_pos hp4_p.pos a4
  have hm4_pos : 0 < m4 := Nat.mul_pos hm3_pos hp1_pow_pos
  have hm5_pos : 0 < m5 := Nat.mul_pos hm4_pos hp2_pow_pos
  have hm6_pos : 0 < m6 := Nat.mul_pos hm5_pos hp3_pow_pos
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hm6_pos hp4_pow_pos
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hM_dvd_m1 : M ∣ m1 := ⟨7 ^ k7, rfl⟩
  have hM_dvd_m2 : M ∣ m2 := dvd_trans hM_dvd_m1 ⟨17 ^ k17, rfl⟩
  have hM_dvd_m3 : M ∣ m3 := dvd_trans hM_dvd_m2 ⟨19 ^ k19, rfl⟩
  have hM_dvd_n : M ∣ n := dvd_trans hM_dvd_m3 ⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; dsimp only [m6, m5, m4]; ring⟩
  have hcov0 : ∀ t, 16 ≤ t → t ≤ U0 → ∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    obtain ⟨T, hT, hs⟩ := finset_cover_of_coversInterval divListM_nodup divListM_cov_main t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT divListM_sub, hs⟩
  have hcov1 : ∀ t, 16 ≤ t → t ≤ U0 * 7 ^ k7 → ∃ T ⊆ m1.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_cofactor_pow hM_pos dvd_rfl (by decide) cof7_nd cof7_all cof7_cov (by norm_num [U0]) hcov0 k7
  have hU1_ge : U0 ≤ U0 * 7 ^ k7 := Nat.le_mul_of_pos_right U0 (pow_pos (by decide) _)
  have hcov2 : ∀ t, 16 ≤ t → t ≤ U0 * 7 ^ k7 * 17 ^ k17 → ∃ T ⊆ m2.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_cofactor_pow hm1_pos hM_dvd_m1 (by decide) cof17_nd cof17_all cof17_cov
      (le_trans (by norm_num [U0] : 19 + 17 * 16 ≤ U0 + 1) (Nat.add_le_add_right hU1_ge 1)) hcov1 k17
  have hU2_ge : U0 ≤ U0 * 7 ^ k7 * 17 ^ k17 := le_trans hU1_ge (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  have hcov3 : ∀ t, 16 ≤ t → t ≤ U0 * 7 ^ k7 * 17 ^ k17 * 19 ^ k19 → ∃ T ⊆ m3.properDivisors, ∑ d ∈ T, d = t :=
    cover_mul_cofactor_pow hm2_pos hM_dvd_m2 (by decide) cof19_nd cof19_all cof19_cov
      (le_trans (by norm_num [U0] : 66 + 19 * 16 ≤ U0 + 1) (Nat.add_le_add_right hU2_ge 1)) hcov2 k19
  set K := 7 ^ k7 * 17 ^ k17 * 19 ^ k19
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hm3_eq : m3 = M * K := by dsimp only [m3, m2, m1, K]; ring
  have hU3_eq : U0 * 7 ^ k7 * 17 ^ k17 * 19 ^ k19 = U0 * K := by dsimp only [K]; ring
  rw [hU3_eq] at hcov3
  have hp1_le_pow : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right hp1_p.pos ha1
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3
  have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right hp4_p.pos ha4
  have hndvd_m3 : ∀ p : ℕ, p.Prime → 29 ≤ p → ¬ p ∣ m3 := by
    intro p hp h29 hd
    rw [hm3_fac] at hd
    rcases hp.dvd_mul.mp hd with hd1 | h19
    · rcases hp.dvd_mul.mp hd1 with hd2 | h17
      · rcases hp.dvd_mul.mp hd2 with h9 | h7
        · have := Nat.le_of_dvd (by decide) h9; omega
        · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h7); omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h17); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h19); omega
  have hcov4 : ∀ t, 16 ≤ t → t ≤ U0 * K * p1 ^ a1 → ∃ T ⊆ m4.properDivisors, ∑ d ∈ T, d = t := by
    have hU3_ge : U0 ≤ U0 * K := Nat.le_mul_of_pos_right U0 hK_pos
    have hU0_eq : U0 = 17075 := rfl
    exact cover_mul_prime_pow_gen (B := m3.properDivisors) (L0 := 16) hm3_pos (by omega)
      (fun b hb => ⟨(Nat.mem_properDivisors.mp hb).1, fun hd => hndvd_m3 p1 hp1_p hp1_29 (dvd_trans hd (Nat.mem_properDivisors.mp hb).1)⟩)
      (fun r hr1 hr2 => hcov3 r hr1 (le_trans hr2 (le_trans (by omega : 16 + p1 - 1 ≤ U0) hU3_ge)))
      (le_trans (by omega : 16 + p1 * 16 ≤ U0 + 1) (Nat.add_le_add_right hU3_ge 1))
      hcov3 a1
  have hndvd_m4 : ¬ p2 ∣ m4 := by
    intro hd
    rcases hp2_p.dvd_mul.mp hd with hm3d | hp1d
    · exact hndvd_m3 p2 hp2_p (by omega) hm3d
    · have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp (hp2_p.dvd_of_dvd_pow hp1d); omega
  have hcov5 : ∀ t, 16 ≤ t → t ≤ U0 * K * p1 ^ a1 * p2 ^ a2 → ∃ T ⊆ m5.properDivisors, ∑ d ∈ T, d = t := by
    have hU4_ge : U0 * 29 ≤ U0 * K * p1 ^ a1 := by
      have h1 : U0 * 1 * 29 ≤ U0 * K * p1 ^ a1 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left U0 hK_pos) (le_trans hp1_29 hp1_le_pow)
      simpa using h1
    have hU0_eq : U0 = 17075 := rfl
    exact cover_mul_prime_pow_gen (B := m4.properDivisors) (L0 := 16) hm4_pos (by omega)
      (fun b hb => ⟨(Nat.mem_properDivisors.mp hb).1, fun hd => hndvd_m4 (dvd_trans hd (Nat.mem_properDivisors.mp hb).1)⟩)
      (fun r hr1 hr2 => hcov4 r hr1 (le_trans hr2 (le_trans (by omega : 16 + p2 - 1 ≤ U0 * 29) hU4_ge)))
      (le_trans (by omega : 16 + p2 * 16 ≤ U0 * 29 + 1) (Nat.add_le_add_right hU4_ge 1))
      hcov4 a2
  have hndvd_m5 : ¬ p3 ∣ m5 := by
    intro hd
    rcases hp3_p.dvd_mul.mp hd with hm4d | hp2d
    · rcases hp3_p.dvd_mul.mp hm4d with hm3d | hp1d
      · exact hndvd_m3 p3 hp3_p (by omega) hm3d
      · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp (hp3_p.dvd_of_dvd_pow hp1d); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
  set Q2 := K * p1 ^ a1 * p2 ^ a2
  have hQ2_ge : 899 ≤ Q2 := by
    dsimp only [Q2]
    have h1 : 1 * 29 * 31 ≤ K * p1 ^ a1 * p2 ^ a2 :=
      Nat.mul_le_mul (Nat.mul_le_mul hK_pos (le_trans hp1_29 hp1_le_pow)) (le_trans hp2_31 hp2_le_pow)
    omega
  have hm5_eq : m5 = M * Q2 := by dsimp only [m5, m4, Q2]; rw [hm3_eq]; ring
  have hU5_eq : U0 * K * p1 ^ a1 * p2 ^ a2 = U0 * Q2 := by dsimp only [Q2]; ring
  have hp3_step : 16 + p3 * 16 ≤ U0 * Q2 + 1 := by
    by_cases hQ2_small : Q2 < 3601
    · have hK_lt5 : K < 5 := by
        have h1 : K * 899 ≤ Q2 := by
          dsimp only [Q2]
          have h2 : 29 * 31 ≤ p1 ^ a1 * p2 ^ a2 :=
            Nat.mul_le_mul (le_trans hp1_29 hp1_le_pow) (le_trans hp2_31 hp2_le_pow)
          have h3 : K * (29 * 31) ≤ K * (p1 ^ a1 * p2 ^ a2) := Nat.mul_le_mul_left K h2
          simpa [mul_assoc] using h3
        omega
      have hk7_0 : k7 = 0 := by
        by_contra hne
        have h7 : 7 ≤ 7 ^ k7 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 7) (by omega : 1 ≤ k7)
        have h17p : 1 ≤ 17 ^ k17 := pow_pos (by decide : 0 < 17) k17
        have h19p : 1 ≤ 19 ^ k19 := pow_pos (by decide : 0 < 19) k19
        have hK7 : 7 * 1 * 1 ≤ K := Nat.mul_le_mul (Nat.mul_le_mul h7 h17p) h19p
        omega
      have hk17_0 : k17 = 0 := by
        by_contra hne
        have h17 : 17 ≤ 17 ^ k17 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 17) (by omega : 1 ≤ k17)
        have h7p : 1 ≤ 7 ^ k7 := pow_pos (by decide : 0 < 7) k7
        have h19p : 1 ≤ 19 ^ k19 := pow_pos (by decide : 0 < 19) k19
        have hK17 : 1 * 17 * 1 ≤ K := Nat.mul_le_mul (Nat.mul_le_mul h7p h17) h19p
        omega
      have hk19_0 : k19 = 0 := by
        by_contra hne
        have h19 : 19 ≤ 19 ^ k19 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 19) (by omega : 1 ≤ k19)
        have h7p : 1 ≤ 7 ^ k7 := pow_pos (by decide : 0 < 7) k7
        have h17p : 1 ≤ 17 ^ k17 := pow_pos (by decide : 0 < 17) k17
        have hK19 : 1 * 1 * 19 ≤ K := Nat.mul_le_mul (Nat.mul_le_mul h7p h17p) h19
        omega
      have he7_1 : e7 = 1 := by omega
      have he17_1 : e17 = 1 := by omega
      have he19_1 : e19 = 1 := by omega
      have hp3_lt150 : p3 < 150 := by
        by_contra hge
        have h150 : 150 ≤ p3 := by omega
        have h152 : 152 ≤ p4 := by omega
        have ht1 : sigmaPE p1 a1 * 28 < p1 ^ a1 * 29 := sigmaPE_mul_sub_lt_of_le (b := 29) (by decide) hp1_29 a1
        have ht2 : sigmaPE p2 a2 * 30 < p2 ^ a2 * 31 := sigmaPE_mul_sub_lt_of_le (b := 31) (by decide) hp2_31 a2
        have ht3 : sigmaPE p3 a3 * 149 < p3 ^ a3 * 150 := sigmaPE_mul_sub_lt_of_le (b := 150) (by decide) h150 a3
        have ht4 : sigmaPE p4 a4 * 151 < p4 ^ a4 * 152 := sigmaPE_mul_sub_lt_of_le (b := 152) (by decide) h152 a4
        have h1234 : (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * (28 * 30 * 149 * 151) <
            (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (29 * 31 * 150 * 152) := by
          have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt ht1 ht2) ht3) ht4
          calc (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * (28 * 30 * 149 * 151)
              = (((sigmaPE p1 a1 * 28) * (sigmaPE p2 a2 * 30)) * (sigmaPE p3 a3 * 149)) * (sigmaPE p4 a4 * 151) := by ring
            _ < (((p1 ^ a1 * 29) * (p2 ^ a2 * 31)) * (p3 ^ a3 * 150)) * (p4 ^ a4 * 152) := hm
            _ = (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (29 * 31 * 150 * 152) := by ring
        have hbase_s : 13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19 = 37440 := by
          rw [he7_1, he17_1, he19_1]; decide
        have hbase_n : 9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 = 20349 := by
          rw [he7_1, he17_1, he19_1]; norm_num
        have hconst : 37440 * (29 * 31 * 150 * 152) ≤ 2 * 20349 * (28 * 30 * 149 * 151) := by norm_num
        have hfin : (∑ d ∈ n.divisors, d) * (28 * 30 * 149 * 151) < (2 * n) * (28 * 30 * 149 * 151) := by
          calc (∑ d ∈ n.divisors, d) * (28 * 30 * 149 * 151)
              = 37440 * ((sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * (28 * 30 * 149 * 151)) := by
                  rw [hsig_eq]; rw [show 13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19 = 37440 from hbase_s]; ring
            _ < 37440 * ((p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (29 * 31 * 150 * 152)) :=
                Nat.mul_lt_mul_of_pos_left h1234 (by decide)
            _ = (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (37440 * (29 * 31 * 150 * 152)) := by ring
            _ ≤ (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (2 * 20349 * (28 * 30 * 149 * 151)) :=
                Nat.mul_le_mul_left _ hconst
            _ = (2 * n) * (28 * 30 * 149 * 151) := by dsimp only [n]; rw [hbase_n]; ring
        have := Nat.lt_of_mul_lt_mul_right hfin
        omega
      have h1 : 16 + p3 * 16 ≤ 16 + 150 * 16 := by omega
      have h2 : 16 + 150 * 16 ≤ U0 * 899 + 1 := by norm_num [U0]
      have h3 : U0 * 899 + 1 ≤ U0 * Q2 + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left U0 hQ2_ge) 1
      exact le_trans h1 (le_trans h2 h3)
    · have hQ2_3601 : 3601 ≤ Q2 := by omega
      have hMQ2p3 : M * Q2 * p3 * p3 < LIMIT := by
        have h1 : M * Q2 * p3 * p3 ≤ n := by
          rw [hn_eq]; dsimp only [m6]; rw [hm5_eq]
          have hp34_le : p3 ≤ p4 ^ a4 := le_trans (by omega) hp4_le_pow
          exact Nat.mul_le_mul (Nat.mul_le_mul_left (M * Q2) hp3_le_pow) hp34_le
        exact lt_of_le_of_lt h1 hn_lt
      have h256 : 256 * (M * Q2 * p3 * p3) < 256 * LIMIT := Nat.mul_lt_mul_of_pos_left hMQ2p3 (by decide)
      have hconst : 256 * LIMIT ≤ M * 3601 * (U0 * 3601 - 14) ^ 2 := by norm_num [LIMIT, M, U0]
      have hA : U0 * 3601 - 14 ≤ U0 * Q2 - 14 := Nat.sub_le_sub_right (Nat.mul_le_mul_left U0 hQ2_3601) 14
      have hmono : M * 3601 * (U0 * 3601 - 14) ^ 2 ≤ M * Q2 * (U0 * Q2 - 14) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M hQ2_3601) (Nat.pow_le_pow_left hA 2)
      have hsq_lt : (16 * p3) ^ 2 * (M * Q2) < (U0 * Q2 - 14) ^ 2 * (M * Q2) := by
        have hlt := lt_of_lt_of_le h256 (le_trans hconst hmono)
        calc (16 * p3) ^ 2 * (M * Q2) = 256 * (M * Q2 * p3 * p3) := by ring
          _ < M * Q2 * (U0 * Q2 - 14) ^ 2 := hlt
          _ = (U0 * Q2 - 14) ^ 2 * (M * Q2) := by ring
      have hsq : (16 * p3) ^ 2 < (U0 * Q2 - 14) ^ 2 := Nat.lt_of_mul_lt_mul_right hsq_lt
      have h16p3 : 16 * p3 < U0 * Q2 - 14 := by
        by_contra hge
        have hle : U0 * Q2 - 14 ≤ 16 * p3 := Nat.le_of_not_lt hge
        exact not_le_of_gt hsq (Nat.pow_le_pow_left hle 2)
      have hU0Q2 : 14 ≤ U0 * Q2 := by
        have : 14 ≤ U0 * 899 := by norm_num [U0]
        exact le_trans this (Nat.mul_le_mul_left U0 hQ2_ge)
      have h1 : 16 * p3 + 14 < U0 * Q2 := by
        have := Nat.add_lt_add_right h16p3 14
        rwa [Nat.sub_add_cancel hU0Q2] at this
      have h2 : 16 + p3 * 16 = 16 * p3 + 14 + 2 := by ring
      rw [h2]; exact Nat.add_le_add_right h1 1
  have hcov6 : ∀ t, 16 ≤ t → t ≤ U0 * Q2 * p3 ^ a3 → ∃ T ⊆ m6.properDivisors, ∑ d ∈ T, d = t := by
    rw [hU5_eq] at hcov5
    exact cover_mul_prime_pow_gen (B := m5.properDivisors) (L0 := 16) hm5_pos (by omega)
      (fun b hb => ⟨(Nat.mem_properDivisors.mp hb).1, fun hd => hndvd_m5 (dvd_trans hd (Nat.mem_properDivisors.mp hb).1)⟩)
      (fun r hr1 hr2 => hcov5 r hr1 (by omega))
      hp3_step hcov5 a3
  have hndvd_m6 : ¬ p4 ∣ m6 := by
    intro hd
    rcases hp4_p.dvd_mul.mp hd with hm5d | hp3d
    · rcases hp4_p.dvd_mul.mp hm5d with hm4d | hp2d
      · rcases hp4_p.dvd_mul.mp hm4d with hm3d | hp1d
        · exact hndvd_m3 p4 hp4_p (by omega) hm3d
        · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp1_p).mp (hp4_p.dvd_of_dvd_pow hp1d); omega
      · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp2_p).mp (hp4_p.dvd_of_dvd_pow hp2d); omega
    · have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp (hp4_p.dvd_of_dvd_pow hp3d); omega
  set Q3 := Q2 * p3 ^ a3
  have hQ3_ge : 33263 ≤ Q3 := by
    dsimp only [Q3]
    have h1 : 899 * 37 ≤ Q2 * p3 ^ a3 := Nat.mul_le_mul hQ2_ge (le_trans hp3_37 hp3_le_pow)
    omega
  have hm6_eq : m6 = M * Q3 := by dsimp only [m6, Q3]; rw [hm5_eq]; ring
  have hU6_eq : U0 * Q2 * p3 ^ a3 = U0 * Q3 := by dsimp only [Q3]; ring
  have hp4_step : 16 + p4 * 16 ≤ U0 * Q3 + 1 := by
    by_contra hgt
    have hU0Q3_ge14 : 14 ≤ U0 * Q3 := by
      have : 14 ≤ U0 * 33263 := by norm_num [U0]
      exact le_trans this (Nat.mul_le_mul_left U0 hQ3_ge)
    have h16p4 : U0 * Q3 - 14 ≤ 16 * p4 := by
      have h1 : U0 * Q3 + 2 ≤ 16 + p4 * 16 := by omega
      have : U0 * Q3 ≤ 16 * p4 + 14 := by omega
      omega
    have hQ3_lt : Q3 < Q3_LIM := by
      by_contra hge
      have hQ3_geL : Q3_LIM ≤ Q3 := by omega
      have hMQ3p4 : M * Q3 * p4 < LIMIT := by
        have h1 : M * Q3 * p4 ≤ n := by rw [hn_eq, hm6_eq]; exact Nat.mul_le_mul_left _ hp4_le_pow
        exact lt_of_le_of_lt h1 hn_lt
      have h16 : 16 * (M * Q3 * p4) < 16 * LIMIT := Nat.mul_lt_mul_of_pos_left hMQ3p4 (by decide)
      have hconst : 16 * LIMIT ≤ M * Q3_LIM * (U0 * Q3_LIM - 14) := by norm_num [LIMIT, M, Q3_LIM, U0]
      have hA : U0 * Q3_LIM - 14 ≤ U0 * Q3 - 14 := Nat.sub_le_sub_right (Nat.mul_le_mul_left U0 hQ3_geL) 14
      have hmono : M * Q3_LIM * (U0 * Q3_LIM - 14) ≤ M * Q3 * (U0 * Q3 - 14) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M hQ3_geL) hA
      have hle2 : M * Q3 * (U0 * Q3 - 14) ≤ 16 * (M * Q3 * p4) := by
        calc M * Q3 * (U0 * Q3 - 14) ≤ M * Q3 * (16 * p4) := Nat.mul_le_mul_left _ h16p4
          _ = 16 * (M * Q3 * p4) := by ring
      omega
    set d7 := m6
    set sd7 := 13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3
    have hd7_fac : d7 = 9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by
      dsimp only [d7, m6, m5, m4]; rw [hm3_fac]
    have hsd7_lt : sd7 < 2 * d7 := by
      rw [hd7_fac]; exact hPrim_a3 a3 ha3 le_rfl
    set D7 := 2 * d7 - sd7
    have hD7_le38 : D7 ≤ 38 := by
      have hAb7 : 2 * (d7 * p4 ^ a4) < sd7 * sigmaPE p4 a4 := by
        rw [← hn_eq, ← hsig_eq]; exact hAb_div
      have hmul1 : 2 * d7 * p4 ^ a4 * (p4 - 1) < sd7 * (sigmaPE p4 a4 * (p4 - 1)) := by
        have := Nat.mul_lt_mul_of_pos_right hAb7 (by omega : 0 < p4 - 1)
        simpa [mul_assoc] using this
      have hsd7_pos : 0 < sd7 := by
        dsimp only [sd7]
        have h1 := sigmaPE_pos 7 e7
        have h2 := sigmaPE_pos 17 e17
        have h3 := sigmaPE_pos 19 e19
        have h4 := sigmaPE_pos p1 a1
        have h5 := sigmaPE_pos p2 a2
        have h6 := sigmaPE_pos p3 a3
        positivity
      have hmul2 : sd7 * (sigmaPE p4 a4 * (p4 - 1)) < sd7 * (p4 * p4 ^ a4) :=
        Nat.mul_lt_mul_of_pos_left (sigmaPE_mul_sub_lt (by omega) a4) hsd7_pos
      have hmul3 : (2 * d7 * (p4 - 1)) * p4 ^ a4 < (sd7 * p4) * p4 ^ a4 := by
        have h12 := lt_trans hmul1 hmul2
        calc (2 * d7 * (p4 - 1)) * p4 ^ a4 = 2 * d7 * p4 ^ a4 * (p4 - 1) := by ring
          _ < sd7 * (p4 * p4 ^ a4) := h12
          _ = (sd7 * p4) * p4 ^ a4 := by ring
      have h4 : 2 * d7 * (p4 - 1) < sd7 * p4 := Nat.lt_of_mul_lt_mul_right hmul3
      have hsub : 2 * d7 * (p4 - 1) + 2 * d7 = 2 * d7 * p4 := by
        have : 2 * d7 * (p4 - 1) + 2 * d7 * 1 = 2 * d7 * ((p4 - 1) + 1) := by rw [← Nat.mul_add]
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ p4)] using this
      have hD7_p4 : D7 * p4 < 2 * d7 := by
        have h2d : 2 * d7 = sd7 + D7 := by omega
        have h5 : (sd7 + D7) * p4 < sd7 * p4 + 2 * d7 := by rw [← h2d]; omega
        have h6 : (sd7 + D7) * p4 = sd7 * p4 + D7 * p4 := by ring
        omega
      have hD7_16 : D7 * (U0 * Q3 - 14) < 32 * M * Q3 := by
        calc D7 * (U0 * Q3 - 14) ≤ D7 * (16 * p4) := Nat.mul_le_mul_left D7 h16p4
          _ = 16 * (D7 * p4) := by ring
          _ < 16 * (2 * d7) := Nat.mul_lt_mul_of_pos_left hD7_p4 (by decide)
          _ = 32 * M * Q3 := by rw [hm6_eq]; ring
      have hconst39 : 32 * M * Q3 ≤ 39 * (U0 * Q3 - 14) := by
        have h2 : 32 * M * Q3 + 39 * 14 ≤ 39 * U0 * Q3 := by
          have hdiff : (39 * U0 - 32 * M) * 33263 ≤ (39 * U0 - 32 * M) * Q3 :=
            Nat.mul_le_mul_left _ hQ3_ge
          have h39c : 39 * 14 ≤ (39 * U0 - 32 * M) * 33263 := by norm_num [M, U0]
          have hle_diff : 39 * 14 ≤ (39 * U0 - 32 * M) * Q3 := le_trans h39c hdiff
          have hmul_sub : (39 * U0 - 32 * M) * Q3 + 32 * M * Q3 = 39 * U0 * Q3 := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by norm_num [M, U0])]
          omega
        have hmul39 : 39 * (U0 * Q3 - 14) + 39 * 14 = 39 * (U0 * Q3) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hU0Q3_ge14]
        have : 39 * (U0 * Q3) = 39 * U0 * Q3 := by ring
        omega
      have hlt39 : D7 * (U0 * Q3 - 14) < 39 * (U0 * Q3 - 14) := lt_of_lt_of_le hD7_16 hconst39
      have : D7 < 39 := Nat.lt_of_mul_lt_mul_right hlt39
      omega
    have he7_le3 : e7 ≤ 3 := by
      by_contra hgt
      have h7 : 7 ^ 3 ≤ 7 ^ k7 := Nat.pow_le_pow_right (by decide) (by omega)
      have hK343 : 7 ^ 3 ≤ K := by
        have h1 : 7 ^ 3 * 1 * 1 ≤ 7 ^ k7 * 17 ^ k17 * 19 ^ k19 :=
          Nat.mul_le_mul (Nat.mul_le_mul h7 (pow_pos (by decide : 0 < 17) k17)) (pow_pos (by decide : 0 < 19) k19)
        simpa [K] using h1
      have hQ : 7 ^ 3 * 33263 ≤ Q3 := by
        dsimp only [Q3, Q2]
        have h1 : 7 ^ 3 * 29 * 31 * 37 ≤ K * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hK343 (le_trans hp1_29 hp1_le_pow))
            (le_trans hp2_31 hp2_le_pow)) (le_trans hp3_37 hp3_le_pow)
        simpa [mul_assoc] using h1
      have : Q3_LIM ≤ 7 ^ 3 * 33263 := by norm_num [Q3_LIM]
      omega
    have he17_le2 : e17 ≤ 2 := by
      by_contra hgt
      have h17 : 17 ^ 2 ≤ 17 ^ k17 := Nat.pow_le_pow_right (by decide) (by omega)
      have hK289 : 17 ^ 2 ≤ K := by
        have h1 : 1 * 17 ^ 2 * 1 ≤ 7 ^ k7 * 17 ^ k17 * 19 ^ k19 :=
          Nat.mul_le_mul (Nat.mul_le_mul (pow_pos (by decide : 0 < 7) k7) h17) (pow_pos (by decide : 0 < 19) k19)
        simpa [K] using h1
      have hQ : 17 ^ 2 * 33263 ≤ Q3 := by
        dsimp only [Q3, Q2]
        have h1 : 17 ^ 2 * 29 * 31 * 37 ≤ K * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hK289 (le_trans hp1_29 hp1_le_pow))
            (le_trans hp2_31 hp2_le_pow)) (le_trans hp3_37 hp3_le_pow)
        simpa [mul_assoc] using h1
      have : Q3_LIM ≤ 17 ^ 2 * 33263 := by norm_num [Q3_LIM]
      omega
    have he19_le2 : e19 ≤ 2 := by
      by_contra hgt
      have h19 : 19 ^ 2 ≤ 19 ^ k19 := Nat.pow_le_pow_right (by decide) (by omega)
      have hK361 : 19 ^ 2 ≤ K := by
        have h1 : 1 * 1 * 19 ^ 2 ≤ 7 ^ k7 * 17 ^ k17 * 19 ^ k19 :=
          Nat.mul_le_mul (Nat.mul_le_mul (pow_pos (by decide : 0 < 7) k7) (pow_pos (by decide : 0 < 17) k17)) h19
        simpa [K] using h1
      have hQ : 19 ^ 2 * 33263 ≤ Q3 := by
        dsimp only [Q3, Q2]
        have h1 : 19 ^ 2 * 29 * 31 * 37 ≤ K * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hK361 (le_trans hp1_29 hp1_le_pow))
            (le_trans hp2_31 hp2_le_pow)) (le_trans hp3_37 hp3_le_pow)
        simpa [mul_assoc] using h1
      have : Q3_LIM ≤ 19 ^ 2 * 33263 := by norm_num [Q3_LIM]
      omega
    have hp3_le7561 : p3 ≤ 7561 := by
      have hp3_lt7564 : p3 < 7564 := by
        by_contra hge
        have h1 : 899 * 7564 ≤ Q3 := Nat.mul_le_mul hQ2_ge (le_trans (by omega) hp3_le_pow)
        have h2 : Q3_LIM ≤ 899 * 7564 := by norm_num [Q3_LIM]
        omega
      by_cases h63 : p3 = 7563
      · exfalso; subst h63; norm_num at hp3_p
      · by_cases h62 : p3 = 7562
        · exfalso; subst h62; norm_num at hp3_p
        · omega
    have hpre_t : checkPre2Triple e7 e17 e19 = true := by
      have hm7 : e7 ∈ ([1, 2, 3] : List ℕ) := by interval_cases e7 <;> decide
      have hm17 : e17 ∈ ([1, 2] : List ℕ) := by interval_cases e17 <;> decide
      have hm19 : e19 ∈ ([1, 2] : List ℕ) := by interval_cases e19 <;> decide
      exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pre2_all_ok e7 hm7) e17 hm17) e19 hm19
    simp only [checkPre2Triple] at hpre_t
    have hK_min : K * 29 * 31 * 37 < Q3_LIM := by
      have h1 : K * 29 * 31 * 37 ≤ Q3 := by
        dsimp only [Q3, Q2]
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left K (le_trans hp1_29 hp1_le_pow))
          (le_trans hp2_31 hp2_le_pow)) (le_trans hp3_37 hp3_le_pow)
      exact lt_of_le_of_lt h1 hQ3_lt
    have hm3_eq' : M * K = 9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 := by rw [← hm3_eq, hm3_fac]
    have hbase_def' : 13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19 < 2 * (M * K) := by
      rw [hm3_eq']; exact hbase_def
    rw [if_neg (by dsimp only [K, k7, k17, k19] at hK_min; omega),
        if_neg (by dsimp only [K, k7, k17, k19] at hbase_def'; omega)] at hpre_t
    change checkPre2P1 K (M * K) (13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19) primesPool = true at hpre_t
    rw [← hm3_eq] at hpre_t
    have hp1_mem : p1 ∈ primesPool := mem_primesPool_of_prime hp1_p hp1_odd hp1_29 (by omega)
    have hp2_mem : p2 ∈ primesPool := mem_primesPool_of_prime hp2_p hp2_odd (by omega) (by omega)
    have hp3_mem : p3 ∈ primesPool := mem_primesPool_of_prime hp3_p hp3_odd (by omega) hp3_le7561
    have hsbase_pos : 0 < 13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19 := by
      have h1 := sigmaPE_pos 7 e7
      have h2 := sigmaPE_pos 17 e17
      have h3 := sigmaPE_pos 19 e19
      positivity
    exact checkPre2P1_sound hsbase_pos hp1_lt72 hp2_lt139 (by omega) hp12 hp23 hp34 ha1 ha2 ha3
      (by rw [hm3_fac]; exact hPrim_a1)
      (by rw [hm3_fac]; exact hPrim_a2)
      (by rw [hm3_fac]; exact hPrim_a3)
      (by
        have h1 : m3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 = d7 := by dsimp only [d7, m6, m5, m4]
        rw [h1]; exact hD7_le38)
      (by dsimp only [Q3, Q2] at hQ3_lt; exact hQ3_lt)
      (by
        have h1 : m3 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 = n := by rw [hn_eq]
        rw [h1, ← hsig_eq]; exact hAb_div)
      primesPool primesPool_pw (fun q hq => by have := primesPool_ge29 q hq; omega)
      hp1_mem hp2_mem hp3_mem hpre_t
  have hcov7 : ∀ t, 16 ≤ t → t ≤ U0 * Q3 * p4 ^ a4 → ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
    rw [hn_eq]
    rw [hU6_eq] at hcov6
    exact cover_mul_prime_pow_gen (B := m6.properDivisors) (L0 := 16) hm6_pos (by omega)
      (fun b hb => ⟨(Nat.mem_properDivisors.mp hb).1, fun hd => hndvd_m6 (dvd_trans hd (Nat.mem_properDivisors.mp hb).1)⟩)
      (fun r hr1 hr2 => hcov6 r hr1 (by omega))
      hp4_step hcov6 a4
  have hDel_pos : 0 < Δ := by dsimp only [Δ]; omega
  have hDel_lt_U : Δ ≤ U0 * Q3 * p4 ^ a4 := by
    have h6 : 6 * Δ < n := by dsimp only [Δ]; omega
    have h1 : 6 * M * Δ < M * n := by
      calc 6 * M * Δ = M * (6 * Δ) := by ring
        _ < M * n := Nat.mul_lt_mul_of_pos_left h6 hM_pos
    have h2 : M < 6 * U0 := by norm_num [M, U0]
    have h3 : M * n < 6 * U0 * n := Nat.mul_lt_mul_of_pos_right h2 hn_pos
    have h4 : 6 * M * Δ < 6 * M * (U0 * Q3 * p4 ^ a4) := by
      have hMn : M * (U0 * Q3 * p4 ^ a4) = U0 * n := by rw [hn_eq, hm6_eq]; ring
      calc 6 * M * Δ < 6 * U0 * n := lt_trans h1 h3
        _ = 6 * (U0 * n) := by ring
        _ = 6 * (M * (U0 * Q3 * p4 ^ a4)) := by rw [← hMn]
        _ = 6 * M * (U0 * Q3 * p4 ^ a4) := by ring
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left h4)
  have hDel_lt16 : Δ < 16 := by
    by_contra hge
    obtain ⟨T, hT, hs⟩ := hcov7 Δ (by omega) hDel_lt_U
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hs)
  have hnot_cov_M : ∀ t, t = 1 ∨ (3 ≤ t ∧ t ≤ 4) ∨ (7 ≤ t ∧ t ≤ 13) → t ≠ Δ := by
    intro t ht heq; subst heq
    have hex : ∃ T ⊆ M.properDivisors, ∑ d ∈ T, d = Δ := by
      rcases ht with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨T, hT, hs⟩ := finset_cover_of_coversInterval divListM_nodup divListM_cov_one Δ (by omega) (by omega)
        exact ⟨T, Finset.Subset.trans hT divListM_sub, hs⟩
      · obtain ⟨T, hT, hs⟩ := finset_cover_of_coversInterval divListM_nodup divListM_cov_small1 Δ h1 h2
        exact ⟨T, Finset.Subset.trans hT divListM_sub, hs⟩
      · obtain ⟨T, hT, hs⟩ := finset_cover_of_coversInterval divListM_nodup divListM_cov_small2 Δ h1 h2
        exact ⟨T, Finset.Subset.trans hT divListM_sub, hs⟩
    obtain ⟨T, hT, hs⟩ := hex
    exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div
      (Finset.Subset.trans hT (properDivisors_subset_of_dvd hn_pos hM_dvd_n)) hs)
  have h1 : Δ ≠ 1 := (hnot_cov_M 1 (Or.inl rfl)).symm
  have h3 : Δ ≠ 3 := (hnot_cov_M 3 (Or.inr (Or.inl ⟨by decide, by decide⟩))).symm
  have h4 : Δ ≠ 4 := (hnot_cov_M 4 (Or.inr (Or.inl ⟨by decide, by decide⟩))).symm
  have h7 : Δ ≠ 7 := (hnot_cov_M 7 (Or.inr (Or.inr ⟨by decide, by decide⟩))).symm
  have h8 : Δ ≠ 8 := (hnot_cov_M 8 (Or.inr (Or.inr ⟨by decide, by decide⟩))).symm
  have h9 : Δ ≠ 9 := (hnot_cov_M 9 (Or.inr (Or.inr ⟨by decide, by decide⟩))).symm
  have h10 : Δ ≠ 10 := (hnot_cov_M 10 (Or.inr (Or.inr ⟨by decide, by decide⟩))).symm
  have h11 : Δ ≠ 11 := (hnot_cov_M 11 (Or.inr (Or.inr ⟨by decide, by decide⟩))).symm
  have h12 : Δ ≠ 12 := (hnot_cov_M 12 (Or.inr (Or.inr ⟨by decide, by decide⟩))).symm
  have h13 : Δ ≠ 13 := (hnot_cov_M 13 (Or.inr (Or.inr ⟨by decide, by decide⟩))).symm
  have hlo1 : 1 ≤ Δ := hDel_pos
  have hhi15 : Δ ≤ 15 := by omega
  generalize hΔ_eq : Δ = d at hlo1 hhi15 h1 h3 h4 h7 h8 h9 h10 h11 h12 h13 ⊢
  interval_cases d
  · exact absurd rfl h1
  · exact Or.inl rfl
  · exact absurd rfl h3
  · exact absurd rfl h4
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd rfl h7
  · exact absurd rfl h8
  · exact absurd rfl h9
  · exact absurd rfl h10
  · exact absurd rfl h11
  · exact absurd rfl h12
  · exact absurd rfl h13
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/- ### Part 6: Certified O(1) leaf exclusion and 7 balanced kernel DFS shards -/

private def checkDelta1 (d7 sd7 D7 p3 delta : ℕ) : Bool :=
  if sd7 ≤ delta then true
  else if (sd7 - delta) % D7 != 0 then true
  else
    let p4 := (sd7 - delta) / D7
    p4 ≤ p3 || LIMIT ≤ d7 * p4

private def checkA4Ge2 (d7 sd7 p4 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe4, sig4 =>
    if LIMIT ≤ d7 * pe4 then true
    else
      let n := d7 * pe4
      let sn := sd7 * sig4
      let ok :=
        if sn ≤ 2 * n then true
        else
          let d := sn - 2 * n
          !(d == 2 || d == 5 || d == 6 || d == 14 || d == 15)
      ok && checkA4Ge2 d7 sd7 p4 fuel (pe4 * p4) (sig4 + pe4 * p4)

private def checkLeaf (d7 sd7 p3 : ℕ) : Bool :=
  let D7 := 2 * d7 - sd7
  let ok1 :=
    if D7 ≤ 15 then
      checkDelta1 d7 sd7 D7 p3 2 && checkDelta1 d7 sd7 D7 p3 5 &&
      checkDelta1 d7 sd7 D7 p3 6 && checkDelta1 d7 sd7 D7 p3 14 && checkDelta1 d7 sd7 D7 p3 15
    else
      let r := sd7 % D7
      if r == 2 then checkDelta1 d7 sd7 D7 p3 2
      else if r == 5 then checkDelta1 d7 sd7 D7 p3 5
      else if r == 6 then checkDelta1 d7 sd7 D7 p3 6
      else if r == 14 then checkDelta1 d7 sd7 D7 p3 14
      else if r == 15 then checkDelta1 d7 sd7 D7 p3 15
      else true
  let ok2 :=
    if LIMIT ≤ d7 * (p3 + 2) * (p3 + 2) then true
    else if sd7 < D7 * (p3 + 1) then true
    else
      let p4 := sd7 / D7 + 1
      if p4 ≤ p3 || LIMIT ≤ d7 * p4 * p4 then true
      else checkA4Ge2 d7 sd7 p4 13 (p4 * p4) (1 + p4 + p4 * p4)
  ok1 && ok2

private def checkA3 (d6 sd6 p3 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe3, sig3 =>
    if LIMIT ≤ d6 * pe3 * (p3 + 2) then true
    else
      let d7 := d6 * pe3
      let sd7 := sd6 * sig3
      if 2 * d7 ≤ sd7 then true
      else checkLeaf d7 sd7 p3 && checkA3 d6 sd6 p3 fuel (pe3 * p3) (sig3 + pe3 * p3)

private def checkP3List (d6 sd6 : ℕ) : List ℕ → Bool
  | [] => false
  | p3 :: rest =>
    if LIMIT ≤ d6 * p3 * (p3 + 2) then true
    else if sd6 * p3 * (p3 + 2) ≤ 2 * d6 * (p3 - 1) * (p3 + 1) then true
    else
      (if sd6 % p3 == 0 then true else checkA3 d6 sd6 p3 13 p3 (1 + p3)) &&
      checkP3List d6 sd6 rest

private def checkA2 (d5 sd5 p2 : ℕ) (rest : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe2, sig2 =>
    if LIMIT ≤ d5 * pe2 * (p2 + 2) * (p2 + 4) then true
    else
      let d6 := d5 * pe2
      let sd6 := sd5 * sig2
      if 2 * d6 ≤ sd6 then true
      else
        let g := Nat.gcd d6 sd6
        let ok := if g == 1 || g == 3 || g == 7 then checkP3List d6 sd6 rest else true
        ok && checkA2 d5 sd5 p2 rest fuel (pe2 * p2) (sig2 + pe2 * p2)

private def checkP2List (d5 sd5 : ℕ) : List ℕ → Bool
  | [] => false
  | p2 :: rest =>
    if 139 ≤ p2 then true
    else if LIMIT ≤ d5 * p2 * (p2 + 2) * (p2 + 4) then true
    else if sd5 * p2 * (p2 + 2) * (p2 + 4) ≤ 2 * d5 * (p2 - 1) * (p2 + 1) * (p2 + 3) then true
    else
      (if sd5 % p2 == 0 then true else checkA2 d5 sd5 p2 rest 13 p2 (1 + p2)) &&
      checkP2List d5 sd5 rest

private def checkA1 (base sbase p1 : ℕ) (rest : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pe1, sig1 =>
    if LIMIT ≤ base * pe1 * (p1 + 2) * (p1 + 4) * (p1 + 6) then true
    else
      let d5 := base * pe1
      let sd5 := sbase * sig1
      if 2 * d5 ≤ sd5 then true
      else
        let g := Nat.gcd d5 sd5
        let ok := if g == 1 || g == 3 || g == 7 then checkP2List d5 sd5 rest else true
        ok && checkA1 base sbase p1 rest fuel (pe1 * p1) (sig1 + pe1 * p1)

private def checkP1List (base sbase : ℕ) : List ℕ → Bool
  | [] => false
  | p1 :: rest =>
    if 72 ≤ p1 then true
    else if LIMIT ≤ base * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) then true
    else if sbase * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ 2 * base * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5) then true
    else
      (if sbase % p1 == 0 then true else checkA1 base sbase p1 rest 13 p1 (1 + p1)) &&
      checkP1List base sbase rest

private def checkTriple (e7 e17 e19 : ℕ) : Bool :=
  let base := 9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19
  if LIMIT ≤ base * 29 * 31 * 37 * 41 then true
  else
    let sbase := 13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19
    if 2 * base ≤ sbase then true
    else if sbase * 29 * 31 * 37 * 41 ≤ 2 * base * 28 * 30 * 36 * 40 then true
    else
      let g := Nat.gcd base sbase
      if !(g == 1 || g == 3 || g == 7) then true
      else checkP1List base sbase primesPool

private def checkE7E17 (e7 e17 : ℕ) : Bool :=
  ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ).all (fun e19 => checkTriple e7 e17 e19)

private def checkE7 (e7 : ℕ) : Bool :=
  ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ).all (fun e17 => checkE7E17 e7 e17)

/- 7 balanced kernel shards (3,123 to 12,054 7-prime nodes each; 56,073 total) -/
private lemma shard_e7_1 : checkE7 1 = true := by decide +kernel
private lemma shard_e7_3_2a : checkTriple 3 2 1 = true := by decide +kernel
private lemma shard_e7_3_2b :
    ([2, 3, 4, 5, 6, 7, 8, 9] : List ℕ).all (fun e19 => checkTriple 3 2 e19) = true := by decide +kernel
private lemma shard_e7_3_other :
    ([1, 3, 4, 5, 6, 7, 8, 9] : List ℕ).all (fun e17 => checkE7E17 3 e17) = true := by decide +kernel
private lemma shard_e7_4_2 : checkE7E17 4 2 = true := by decide +kernel
private lemma shard_e7_4_other :
    ([1, 3, 4, 5, 6, 7, 8, 9] : List ℕ).all (fun e17 => checkE7E17 4 e17) = true := by decide +kernel
private lemma shard_e7_rest :
    ([2, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List ℕ).all checkE7 = true := by decide +kernel

private lemma checkAllTriples (e7 e17 e19 : ℕ)
    (he7_lo : 1 ≤ e7) (he7_hi : e7 ≤ 13)
    (he17_lo : 1 ≤ e17) (he17_hi : e17 ≤ 9)
    (he19_lo : 1 ≤ e19) (he19_hi : e19 ≤ 9) :
    checkTriple e7 e17 e19 = true := by
  have he19_mem : e19 ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ) := by interval_cases e19 <;> decide
  have he17_mem : e17 ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List ℕ) := by interval_cases e17 <;> decide
  have h3_2 : checkE7E17 3 2 = true := by
    simp only [checkE7E17, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    have hb := shard_e7_3_2b
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hb
    exact ⟨shard_e7_3_2a, hb⟩
  have h3_all : checkE7 3 = true := by
    simp only [checkE7, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    have ho := shard_e7_3_other
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ho
    exact ⟨ho.1, h3_2, ho.2⟩
  have h4_all : checkE7 4 = true := by
    simp only [checkE7, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    have ho := shard_e7_4_other
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ho
    exact ⟨ho.1, shard_e7_4_2, ho.2⟩
  have hrest : ∀ e ∈ ([2, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List ℕ), checkE7 e = true :=
    List.all_eq_true.mp shard_e7_rest
  have he7_ok : checkE7 e7 = true := by
    interval_cases e7
    · exact shard_e7_1
    · exact hrest 2 (by decide)
    · exact h3_all
    · exact h4_all
    all_goals exact hrest _ (by decide)
  exact List.all_eq_true.mp (List.all_eq_true.mp he7_ok e17 he17_mem) e19 he19_mem

/- ### Part 7: Soundness of the main DFS checker -/

private lemma checkDelta1_sound {d7 sd7 p3 p4 delta : ℕ}
    (hdef : sd7 < 2 * d7) (hp34 : p3 < p4) (hlt : d7 * p4 < LIMIT)
    (heq : sd7 * (p4 + 1) = 2 * (d7 * p4) + delta) :
    checkDelta1 d7 sd7 (2 * d7 - sd7) p3 delta = true → False := by
  intro hok
  set D7 := 2 * d7 - sd7
  have hD7_pos : 0 < D7 := by omega
  have hmul : D7 * p4 = sd7 - delta := by
    have h1 : D7 * p4 + sd7 * p4 = 2 * d7 * p4 := by
      dsimp only [D7]; rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
    have h2 : 2 * d7 * p4 = 2 * (d7 * p4) := by ring
    have h3 : sd7 * (p4 + 1) = sd7 * p4 + sd7 := by ring
    omega
  have hsd7_gt : delta < sd7 := by
    have : 0 < D7 * p4 := Nat.mul_pos hD7_pos (by omega)
    omega
  have hmod : (sd7 - delta) % D7 = 0 := by rw [← hmul]; exact Nat.mul_mod_right D7 p4
  have hdiv : (sd7 - delta) / D7 = p4 := by rw [← hmul]; exact Nat.mul_div_right p4 hD7_pos
  simp only [checkDelta1] at hok
  rw [if_neg (by omega), if_neg (by simp [hmod])] at hok
  simp only [hdiv, Bool.or_eq_true, decide_eq_true_eq] at hok
  omega

private lemma checkA4Ge2_sound {d7 sd7 p4 : ℕ} (hp4 : 2 ≤ p4) :
    ∀ (fuel k : ℕ),
      checkA4Ge2 d7 sd7 p4 fuel (p4 ^ k) (sigmaPE p4 k) = true →
      ∀ a4, k ≤ a4 → d7 * p4 ^ a4 < LIMIT →
      2 * (d7 * p4 ^ a4) < sd7 * sigmaPE p4 a4 →
      (let d := sd7 * sigmaPE p4 a4 - 2 * (d7 * p4 ^ a4);
        d = 2 ∨ d = 5 ∨ d = 6 ∨ d = 14 ∨ d = 15) →
      False
  | 0, _, hok, _, _, _, _, _ => by simp [checkA4Ge2] at hok
  | fuel + 1, k, hok, a4, hka, hlt, hAb, hDel => by
    simp only [checkA4Ge2] at hok
    split at hok
    · next hge =>
      have : d7 * p4 ^ k ≤ d7 * p4 ^ a4 := Nat.mul_le_mul_left d7 (Nat.pow_le_pow_right (by omega) hka)
      exact not_lt_of_ge (le_trans hge this) hlt
    · simp only [Bool.and_eq_true] at hok
      by_cases heq : a4 = k
      · subst heq
        have hok1 := hok.1
        rw [if_neg (by omega)] at hok1
        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hok1
        rcases hDel with h2 | h5 | h6 | h14 | h15
        · exact hok1.1.1.1.1 h2
        · exact hok1.1.1.1.2 h5
        · exact hok1.1.1.2 h6
        · exact hok1.1.2 h14
        · exact hok1.2 h15
      · have hstep_pow : p4 ^ k * p4 = p4 ^ (k + 1) := by rw [pow_succ]
        have hstep_sig : sigmaPE p4 k + p4 ^ (k + 1) = sigmaPE p4 (k + 1) := rfl
        have hnext := hok.2
        rw [hstep_pow, hstep_sig] at hnext
        exact checkA4Ge2_sound hp4 fuel (k + 1) hnext a4 (by omega) hlt hAb hDel

private lemma checkLeaf_sound {d7 sd7 p3 p4 a4 : ℕ}
    (hsd7 : 15 < sd7) (hdef : sd7 < 2 * d7)
    (hp34 : p3 + 2 ≤ p4) (ha4 : 1 ≤ a4)
    (hlt : d7 * p4 ^ a4 < LIMIT)
    (hAb : 2 * (d7 * p4 ^ a4) < sd7 * sigmaPE p4 a4)
    (hDel : let d := sd7 * sigmaPE p4 a4 - 2 * (d7 * p4 ^ a4);
            d = 2 ∨ d = 5 ∨ d = 6 ∨ d = 14 ∨ d = 15) :
    checkLeaf d7 sd7 p3 = true → False := by
  intro hok
  simp only [checkLeaf, Bool.and_eq_true] at hok
  set D7 := 2 * d7 - sd7
  have hD7_pos : 0 < D7 := by omega
  by_cases ha4_1 : a4 = 1
  · subst ha4_1
    have hok1 := hok.1
    have hsig1 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
    simp only [pow_one, hsig1] at hlt hAb hDel
    have hcheck_d : ∀ delta, delta = 2 ∨ delta = 5 ∨ delta = 6 ∨ delta = 14 ∨ delta = 15 →
        sd7 * (p4 + 1) = 2 * (d7 * p4) + delta →
        checkDelta1 d7 sd7 D7 p3 delta = true := by
      intro delta hd heq
      by_cases hD15 : D7 ≤ 15
      · rw [if_pos hD15] at hok1
        simp only [Bool.and_eq_true] at hok1
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · exact hok1.1.1.1.1
        · exact hok1.1.1.1.2
        · exact hok1.1.1.2
        · exact hok1.1.2
        · exact hok1.2
      · rw [if_neg hD15] at hok1
        have hsd7_eq : sd7 = D7 * p4 + delta := by
          have h1 : D7 * p4 + sd7 * p4 = 2 * d7 * p4 := by
            dsimp only [D7]; rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
          have h2 : 2 * d7 * p4 = 2 * (d7 * p4) := by ring
          have h3 : sd7 * (p4 + 1) = sd7 * p4 + sd7 := by ring
          omega
        have hmod : sd7 % D7 = delta := by
          rw [hsd7_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega)]
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · simpa [hmod] using hok1
        · simpa [hmod] using hok1
        · simpa [hmod] using hok1
        · simpa [hmod] using hok1
        · simpa [hmod] using hok1
    rcases hDel with h2 | h5 | h6 | h14 | h15
    · exact checkDelta1_sound hdef (by omega) hlt (by omega) (hcheck_d 2 (Or.inl rfl) (by omega))
    · exact checkDelta1_sound hdef (by omega) hlt (by omega) (hcheck_d 5 (Or.inr (Or.inl rfl)) (by omega))
    · exact checkDelta1_sound hdef (by omega) hlt (by omega) (hcheck_d 6 (Or.inr (Or.inr (Or.inl rfl))) (by omega))
    · exact checkDelta1_sound hdef (by omega) hlt (by omega) (hcheck_d 14 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by omega))
    · exact checkDelta1_sound hdef (by omega) hlt (by omega) (hcheck_d 15 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) (by omega))
  · have ha4_ge2 : 2 ≤ a4 := by omega
    have hp4_sq_le : p4 * p4 ≤ p4 ^ a4 := by
      have : p4 ^ 2 ≤ p4 ^ a4 := Nat.pow_le_pow_right (by omega) ha4_ge2
      simpa [sq] using this
    have hp3_sq_lt : d7 * (p3 + 2) * (p3 + 2) < LIMIT := by
      have h1 : (p3 + 2) * (p3 + 2) ≤ p4 * p4 := Nat.mul_le_mul hp34 hp34
      have h2 : d7 * ((p3 + 2) * (p3 + 2)) ≤ d7 * p4 ^ a4 := Nat.mul_le_mul_left d7 (le_trans h1 hp4_sq_le)
      have : d7 * (p3 + 2) * (p3 + 2) = d7 * ((p3 + 2) * (p3 + 2)) := by ring
      omega
    have hDel_le : sd7 * sigmaPE p4 a4 ≤ 2 * (d7 * p4 ^ a4) + 15 := by
      rcases hDel with h2 | h5 | h6 | h14 | h15 <;> omega
    have hp4_eq : p4 = sd7 / D7 + 1 :=
      unique_p4_of_a4_ge2 hsd7 hdef (by omega) ha4_ge2 hAb hDel_le
    have hdiv_ge : p3 + 1 ≤ sd7 / D7 := by omega
    have hsd7_ge : D7 * (p3 + 1) ≤ sd7 := by
      have := Nat.mul_le_mul_left D7 hdiv_ge
      have hdm := Nat.mul_div_le sd7 D7
      omega
    have hp4_sq_lt : d7 * p4 * p4 < LIMIT := by
      have : d7 * p4 * p4 = d7 * (p4 * p4) := by ring
      have : d7 * (p4 * p4) ≤ d7 * p4 ^ a4 := Nat.mul_le_mul_left d7 hp4_sq_le
      omega
    have hok2 := hok.2
    rw [if_neg (by omega), if_neg (by omega)] at hok2
    have hcond : ¬ (sd7 / D7 + 1 ≤ p3 ∨ LIMIT ≤ d7 * (sd7 / D7 + 1) * (sd7 / D7 + 1)) := by
      rw [← hp4_eq]; omega
    rw [if_neg (by simpa [Bool.or_eq_true, decide_eq_true_eq] using hcond)] at hok2
    rw [← hp4_eq] at hok2
    have hsq : p4 * p4 = p4 ^ 2 := by ring
    have hsig2 : 1 + p4 + p4 ^ 2 = sigmaPE p4 2 := by simp [sigmaPE]
    rw [hsq, hsig2] at hok2
    exact checkA4Ge2_sound (by omega) 13 2 hok2 a4 ha4_ge2 hlt hAb hDel

private lemma checkA3_sound {d6 sd6 p3 a3 p4 a4 : ℕ}
    (hsd6 : 15 < sd6) (hp3 : 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (ha4 : 1 ≤ a4)
    (hPrim_a3 : ∀ k, 1 ≤ k → k ≤ a3 → sd6 * sigmaPE p3 k < 2 * (d6 * p3 ^ k)) :
    ∀ (fuel k : ℕ), 1 ≤ k →
      checkA3 d6 sd6 p3 fuel (p3 ^ k) (sigmaPE p3 k) = true →
      k ≤ a3 →
      d6 * p3 ^ a3 * p4 ^ a4 < LIMIT →
      2 * (d6 * p3 ^ a3 * p4 ^ a4) < sd6 * sigmaPE p3 a3 * sigmaPE p4 a4 →
      (let d := sd6 * sigmaPE p3 a3 * sigmaPE p4 a4 - 2 * (d6 * p3 ^ a3 * p4 ^ a4);
        d = 2 ∨ d = 5 ∨ d = 6 ∨ d = 14 ∨ d = 15) →
      False
  | 0, _, _, hok, _, _, _, _ => by simp [checkA3] at hok
  | fuel + 1, k, hk1, hok, hka, hlt, hAb, hDel => by
    simp only [checkA3] at hok
    have hp3_pow : p3 ^ k ≤ p3 ^ a3 := Nat.pow_le_pow_right (by omega) hka
    have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega) ha4
    have hp4_ge : p3 + 2 ≤ p4 ^ a4 := by omega
    split at hok
    · next hge =>
      have : d6 * p3 ^ k * (p3 + 2) ≤ d6 * p3 ^ a3 * p4 ^ a4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left d6 hp3_pow) hp4_ge
      exact not_lt_of_ge (le_trans hge this) hlt
    · have hdef_k := hPrim_a3 k hk1 hka
      rw [if_neg (by omega)] at hok
      simp only [Bool.and_eq_true] at hok
      by_cases heq : a3 = k
      · subst heq
        have hsd7_gt : 15 < sd6 * sigmaPE p3 a3 := by
          have : 1 ≤ sigmaPE p3 a3 := sigmaPE_pos p3 a3
          have := Nat.mul_le_mul_left sd6 this; omega
        exact checkLeaf_sound hsd7_gt hdef_k hp34 ha4 hlt hAb hDel hok.1
      · have hstep_pow : p3 ^ k * p3 = p3 ^ (k + 1) := by rw [pow_succ]
        have hstep_sig : sigmaPE p3 k + p3 ^ (k + 1) = sigmaPE p3 (k + 1) := rfl
        have hnext := hok.2
        rw [hstep_pow, hstep_sig] at hnext
        exact checkA3_sound hsd6 hp3 hp34 ha4 hPrim_a3 fuel (k + 1) (by omega)
          hnext (by omega) hlt hAb hDel

private lemma checkP3List_sound {d6 sd6 p3 a3 p4 a4 : ℕ}
    (hsd6 : 15 < sd6) (hp3_ge : 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hlt : d6 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hAb : 2 * (d6 * p3 ^ a3 * p4 ^ a4) < sd6 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hDel : let d := sd6 * sigmaPE p3 a3 * sigmaPE p4 a4 - 2 * (d6 * p3 ^ a3 * p4 ^ a4);
            d = 2 ∨ d = 5 ∨ d = 6 ∨ d = 14 ∨ d = 15)
    (hPrim_a3 : ∀ k, 1 ≤ k → k ≤ a3 → sd6 * sigmaPE p3 k < 2 * (d6 * p3 ^ k))
    (hndvd_p3 : ¬ p3 ∣ sd6) :
    ∀ ps : List ℕ, ps.Pairwise (· < ·) → (∀ q ∈ ps, 2 ≤ q) →
      (p3 ∈ ps ∨ ∀ q ∈ ps, q < p3) →
      checkP3List d6 sd6 ps = true → False
  | [], _, _, _, hok => by simp [checkP3List] at hok
  | q :: rest, hpw, hq2, hmem, hok => by
    rw [List.pairwise_cons] at hpw
    have hq_ge2 : 2 ≤ q := hq2 q (List.mem_cons_self ..)
    have hq_le_p3 : q ≤ p3 := by
      rcases hmem with hm | hall
      · rcases List.mem_cons.mp hm with rfl | hr
        · exact le_rfl
        · exact le_of_lt (hpw.1 p3 hr)
      · exact le_of_lt (hall q (List.mem_cons_self ..))
    simp only [checkP3List] at hok
    split at hok
    · next hge =>
      have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega) ha3
      have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega) ha4
      have : d6 * q * (q + 2) ≤ d6 * p3 ^ a3 * p4 ^ a4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left d6 (by omega)) (by omega)
      exact not_lt_of_ge (le_trans hge this) hlt
    · split at hok
      · next hab =>
        have h1 : sigmaPE p3 a3 * (q - 1) < p3 ^ a3 * q :=
          sigmaPE_mul_sub_lt_of_le (b := q) hq_ge2 hq_le_p3 a3
        have h2 : sigmaPE p4 a4 * (q + 1) < p4 ^ a4 * (q + 2) :=
          sigmaPE_mul_sub_lt_of_le (b := q + 2) (by omega) (by omega) a4
        have h12 : (sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1)) <
            (p3 ^ a3 * p4 ^ a4) * (q * (q + 2)) := by
          have hm := Nat.mul_lt_mul_of_lt_of_lt h1 h2
          calc (sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1))
              = (sigmaPE p3 a3 * (q - 1)) * (sigmaPE p4 a4 * (q + 1)) := by ring
            _ < (p3 ^ a3 * q) * (p4 ^ a4 * (q + 2)) := hm
            _ = (p3 ^ a3 * p4 ^ a4) * (q * (q + 2)) := by ring
        have h3 : (sd6 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1)) <
            (2 * (d6 * p3 ^ a3 * p4 ^ a4)) * ((q - 1) * (q + 1)) := by
          calc (sd6 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1))
              = sd6 * ((sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1))) := by ring
            _ < sd6 * ((p3 ^ a3 * p4 ^ a4) * (q * (q + 2))) := Nat.mul_lt_mul_of_pos_left h12 (by omega)
            _ = (p3 ^ a3 * p4 ^ a4) * (sd6 * q * (q + 2)) := by ring
            _ ≤ (p3 ^ a3 * p4 ^ a4) * (2 * d6 * (q - 1) * (q + 1)) := Nat.mul_le_mul_left _ hab
            _ = (2 * (d6 * p3 ^ a3 * p4 ^ a4)) * ((q - 1) * (q + 1)) := by ring
        have := Nat.lt_of_mul_lt_mul_right h3
        omega
      · simp only [Bool.and_eq_true] at hok
        by_cases heq : q = p3
        · subst heq
          have hmod : sd6 % q ≠ 0 := fun h0 => hndvd_p3 (Nat.dvd_of_mod_eq_zero h0)
          have hok1 := hok.1
          rw [if_neg (by simp [hmod])] at hok1
          have hok1' : checkA3 d6 sd6 q 13 (q ^ 1) (sigmaPE q 1) = true := by
            simpa [sigmaPE] using hok1
          exact checkA3_sound hsd6 hp3_ge hp34 ha4 hPrim_a3 13 1 le_rfl hok1' ha3 hlt hAb hDel
        · have hmem' : p3 ∈ rest ∨ ∀ r ∈ rest, r < p3 := by
            rcases hmem with hm | hall
            · rcases List.mem_cons.mp hm with rfl | hr
              · exact absurd rfl heq
              · exact Or.inl hr
            · exact Or.inr (fun r hr => hall r (List.mem_cons_of_mem _ hr))
          exact checkP3List_sound hsd6 hp3_ge hp34 ha3 ha4 hlt hAb hDel hPrim_a3 hndvd_p3
            rest hpw.2 (fun r hr => hq2 r (List.mem_cons_of_mem _ hr)) hmem' hok.2

private lemma checkA2_sound {d5 sd5 p2 a2 p3 a3 p4 a4 : ℕ}
    (hsd5 : 15 < sd5) (hp2 : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hPrim_a2 : ∀ k, 1 ≤ k → k ≤ a2 → sd5 * sigmaPE p2 k < 2 * (d5 * p2 ^ k))
    (hPrim_a3 : ∀ k, 1 ≤ k → k ≤ a3 → (sd5 * sigmaPE p2 a2) * sigmaPE p3 k < 2 * ((d5 * p2 ^ a2) * p3 ^ k))
    (hgcd6 : let g := Nat.gcd (d5 * p2 ^ a2) (sd5 * sigmaPE p2 a2); g = 1 ∨ g = 3 ∨ g = 7)
    (hndvd_p3 : ¬ p3 ∣ sd5 * sigmaPE p2 a2)
    {rest : List ℕ} (hrest_pw : rest.Pairwise (· < ·)) (hrest_ge2 : ∀ q ∈ rest, 2 ≤ q)
    (hp3_mem : p3 ∈ rest ∨ ∀ q ∈ rest, q < p3) :
    ∀ (fuel k : ℕ), 1 ≤ k →
      checkA2 d5 sd5 p2 rest fuel (p2 ^ k) (sigmaPE p2 k) = true →
      k ≤ a2 →
      d5 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT →
      2 * (d5 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) < sd5 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 →
      (let d := sd5 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 - 2 * (d5 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4);
        d = 2 ∨ d = 5 ∨ d = 6 ∨ d = 14 ∨ d = 15) →
      False
  | 0, _, _, hok, _, _, _, _ => by simp [checkA2] at hok
  | fuel + 1, k, hk1, hok, hka, hlt, hAb, hDel => by
    simp only [checkA2] at hok
    have hp2_pow : p2 ^ k ≤ p2 ^ a2 := Nat.pow_le_pow_right (by omega) hka
    have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega) ha3
    have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega) ha4
    split at hok
    · next hge =>
      have : d5 * p2 ^ k * (p2 + 2) * (p2 + 4) ≤ d5 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left d5 hp2_pow) (by omega)) (by omega)
      exact not_lt_of_ge (le_trans hge this) hlt
    · have hdef_k := hPrim_a2 k hk1 hka
      rw [if_neg (by omega)] at hok
      simp only [Bool.and_eq_true] at hok
      by_cases heq : a2 = k
      · subst heq
        have hok1 := hok.1
        have hgc : (Nat.gcd (d5 * p2 ^ a2) (sd5 * sigmaPE p2 a2) == 1 ||
            Nat.gcd (d5 * p2 ^ a2) (sd5 * sigmaPE p2 a2) == 3 ||
            Nat.gcd (d5 * p2 ^ a2) (sd5 * sigmaPE p2 a2) == 7) = true := by
          rcases hgcd6 with h | h | h <;> simp [h]
        rw [if_pos hgc] at hok1
        have hsd6_gt : 15 < sd5 * sigmaPE p2 a2 := by
          have : 1 ≤ sigmaPE p2 a2 := sigmaPE_pos p2 a2
          have := Nat.mul_le_mul_left sd5 this; omega
        exact checkP3List_sound hsd6_gt (by omega) hp34 ha3 ha4 hlt hAb hDel hPrim_a3 hndvd_p3
          rest hrest_pw hrest_ge2 hp3_mem hok1
      · have hstep_pow : p2 ^ k * p2 = p2 ^ (k + 1) := by rw [pow_succ]
        have hstep_sig : sigmaPE p2 k + p2 ^ (k + 1) = sigmaPE p2 (k + 1) := rfl
        have hnext := hok.2
        rw [hstep_pow, hstep_sig] at hnext
        exact checkA2_sound hsd5 hp2 hp23 hp34 ha3 ha4 hPrim_a2 hPrim_a3 hgcd6 hndvd_p3
          hrest_pw hrest_ge2 hp3_mem fuel (k + 1) (by omega) hnext (by omega) hlt hAb hDel

private lemma checkP2List_sound {d5 sd5 p2 a2 p3 a3 p4 a4 : ℕ}
    (hsd5 : 15 < sd5) (hp2_lt139 : p2 < 139) (hp2_ge : 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hlt : d5 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hAb : 2 * (d5 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) < sd5 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hDel : let d := sd5 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 - 2 * (d5 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4);
            d = 2 ∨ d = 5 ∨ d = 6 ∨ d = 14 ∨ d = 15)
    (hPrim_a2 : ∀ k, 1 ≤ k → k ≤ a2 → sd5 * sigmaPE p2 k < 2 * (d5 * p2 ^ k))
    (hPrim_a3 : ∀ k, 1 ≤ k → k ≤ a3 → (sd5 * sigmaPE p2 a2) * sigmaPE p3 k < 2 * ((d5 * p2 ^ a2) * p3 ^ k))
    (hgcd6 : let g := Nat.gcd (d5 * p2 ^ a2) (sd5 * sigmaPE p2 a2); g = 1 ∨ g = 3 ∨ g = 7)
    (hndvd_p2 : ¬ p2 ∣ sd5) (hndvd_p3 : ¬ p3 ∣ sd5 * sigmaPE p2 a2) :
    ∀ ps : List ℕ, ps.Pairwise (· < ·) → (∀ q ∈ ps, 2 ≤ q) →
      p2 ∈ ps → (p3 ∈ ps ∨ ∀ q ∈ ps, q < p3) →
      checkP2List d5 sd5 ps = true → False
  | [], _, _, hmem, _, _ => by simp at hmem
  | q :: rest, hpw, hq2, hmem2, hmem3, hok => by
    rw [List.pairwise_cons] at hpw
    have hq_ge2 : 2 ≤ q := hq2 q (List.mem_cons_self ..)
    have hq_le_p2 : q ≤ p2 := by
      rcases List.mem_cons.mp hmem2 with rfl | hr
      · exact le_rfl
      · exact le_of_lt (hpw.1 p2 hr)
    simp only [checkP2List] at hok
    split at hok
    · omega
    · split at hok
      · next hge =>
        have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega) ha2
        have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega) ha3
        have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega) ha4
        have : d5 * q * (q + 2) * (q + 4) ≤ d5 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left d5 (by omega)) (by omega)) (by omega)
        exact not_lt_of_ge (le_trans hge this) hlt
      · split at hok
        · next hab =>
          have h1 : sigmaPE p2 a2 * (q - 1) < p2 ^ a2 * q :=
            sigmaPE_mul_sub_lt_of_le (b := q) hq_ge2 hq_le_p2 a2
          have h2 : sigmaPE p3 a3 * (q + 1) < p3 ^ a3 * (q + 2) :=
            sigmaPE_mul_sub_lt_of_le (b := q + 2) (by omega) (by omega) a3
          have h3 : sigmaPE p4 a4 * (q + 3) < p4 ^ a4 * (q + 4) :=
            sigmaPE_mul_sub_lt_of_le (b := q + 4) (by omega) (by omega) a4
          have h123 : (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1) * (q + 3)) <
              (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (q * (q + 2) * (q + 4)) := by
            have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3
            calc (sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1) * (q + 3))
                = ((sigmaPE p2 a2 * (q - 1)) * (sigmaPE p3 a3 * (q + 1))) * (sigmaPE p4 a4 * (q + 3)) := by ring
              _ < ((p2 ^ a2 * q) * (p3 ^ a3 * (q + 2))) * (p4 ^ a4 * (q + 4)) := hm
              _ = (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (q * (q + 2) * (q + 4)) := by ring
          have h4 : (sd5 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1) * (q + 3)) <
              (2 * (d5 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * ((q - 1) * (q + 1) * (q + 3)) := by
            calc (sd5 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1) * (q + 3))
                = sd5 * ((sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1) * (q + 3))) := by ring
              _ < sd5 * ((p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (q * (q + 2) * (q + 4))) :=
                  Nat.mul_lt_mul_of_pos_left h123 (by omega)
              _ = (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (sd5 * q * (q + 2) * (q + 4)) := by ring
              _ ≤ (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (2 * d5 * (q - 1) * (q + 1) * (q + 3)) := Nat.mul_le_mul_left _ hab
              _ = (2 * (d5 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * ((q - 1) * (q + 1) * (q + 3)) := by ring
          have := Nat.lt_of_mul_lt_mul_right h4
          omega
        · simp only [Bool.and_eq_true] at hok
          have hmem3' : p3 ∈ rest ∨ ∀ r ∈ rest, r < p3 := by
            rcases hmem3 with hm | hall
            · rcases List.mem_cons.mp hm with rfl | hr
              · omega
              · exact Or.inl hr
            · exact Or.inr (fun r hr => hall r (List.mem_cons_of_mem _ hr))
          by_cases heq : q = p2
          · subst heq
            have hmod : sd5 % q ≠ 0 := fun h0 => hndvd_p2 (Nat.dvd_of_mod_eq_zero h0)
            have hok1 := hok.1
            rw [if_neg (by simp [hmod])] at hok1
            have hok1' : checkA2 d5 sd5 q rest 13 (q ^ 1) (sigmaPE q 1) = true := by
              simpa [sigmaPE] using hok1
            exact checkA2_sound hsd5 hp2_ge hp23 hp34 ha3 ha4 hPrim_a2 hPrim_a3 hgcd6 hndvd_p3
              hpw.2 (fun r hr => hq2 r (List.mem_cons_of_mem _ hr)) hmem3' 13 1 le_rfl hok1' ha2 hlt hAb hDel
          · have hmem2' : p2 ∈ rest := by
              rcases List.mem_cons.mp hmem2 with rfl | hr
              · exact absurd rfl heq
              · exact hr
            exact checkP2List_sound hsd5 hp2_lt139 hp2_ge hp23 hp34 ha2 ha3 ha4 hlt hAb hDel
              hPrim_a2 hPrim_a3 hgcd6 hndvd_p2 hndvd_p3
              rest hpw.2 (fun r hr => hq2 r (List.mem_cons_of_mem _ hr)) hmem2' hmem3' hok.2

private lemma checkA1_sound {base sbase p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hsbase : 15 < sbase) (hp1 : 2 ≤ p1) (hp2_lt139 : p2 < 139) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hPrim_a1 : ∀ k, 1 ≤ k → k ≤ a1 → sbase * sigmaPE p1 k < 2 * (base * p1 ^ k))
    (hPrim_a2 : ∀ k, 1 ≤ k → k ≤ a2 → (sbase * sigmaPE p1 a1) * sigmaPE p2 k < 2 * ((base * p1 ^ a1) * p2 ^ k))
    (hPrim_a3 : ∀ k, 1 ≤ k → k ≤ a3 → (sbase * sigmaPE p1 a1 * sigmaPE p2 a2) * sigmaPE p3 k < 2 * ((base * p1 ^ a1 * p2 ^ a2) * p3 ^ k))
    (hgcd5 : let g := Nat.gcd (base * p1 ^ a1) (sbase * sigmaPE p1 a1); g = 1 ∨ g = 3 ∨ g = 7)
    (hgcd6 : let g := Nat.gcd (base * p1 ^ a1 * p2 ^ a2) (sbase * sigmaPE p1 a1 * sigmaPE p2 a2); g = 1 ∨ g = 3 ∨ g = 7)
    (hndvd_p2 : ¬ p2 ∣ sbase * sigmaPE p1 a1) (hndvd_p3 : ¬ p3 ∣ sbase * sigmaPE p1 a1 * sigmaPE p2 a2)
    {rest : List ℕ} (hrest_pw : rest.Pairwise (· < ·)) (hrest_ge2 : ∀ q ∈ rest, 2 ≤ q)
    (hp2_mem : p2 ∈ rest) (hp3_mem : p3 ∈ rest ∨ ∀ q ∈ rest, q < p3) :
    ∀ (fuel k : ℕ), 1 ≤ k →
      checkA1 base sbase p1 rest fuel (p1 ^ k) (sigmaPE p1 k) = true →
      k ≤ a1 →
      base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT →
      2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) < sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 →
      (let d := sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 - 2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4);
        d = 2 ∨ d = 5 ∨ d = 6 ∨ d = 14 ∨ d = 15) →
      False
  | 0, _, _, hok, _, _, _, _ => by simp [checkA1] at hok
  | fuel + 1, k, hk1, hok, hka, hlt, hAb, hDel => by
    simp only [checkA1] at hok
    have hp1_pow : p1 ^ k ≤ p1 ^ a1 := Nat.pow_le_pow_right (by omega) hka
    have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega) ha2
    have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega) ha3
    have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega) ha4
    split at hok
    · next hge =>
      have : base * p1 ^ k * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left base hp1_pow) (by omega)) (by omega)) (by omega)
      exact not_lt_of_ge (le_trans hge this) hlt
    · have hdef_k := hPrim_a1 k hk1 hka
      rw [if_neg (by omega)] at hok
      simp only [Bool.and_eq_true] at hok
      by_cases heq : a1 = k
      · subst heq
        have hok1 := hok.1
        have hgc : (Nat.gcd (base * p1 ^ a1) (sbase * sigmaPE p1 a1) == 1 ||
            Nat.gcd (base * p1 ^ a1) (sbase * sigmaPE p1 a1) == 3 ||
            Nat.gcd (base * p1 ^ a1) (sbase * sigmaPE p1 a1) == 7) = true := by
          rcases hgcd5 with h | h | h <;> simp [h]
        rw [if_pos hgc] at hok1
        have hsd5_gt : 15 < sbase * sigmaPE p1 a1 := by
          have : 1 ≤ sigmaPE p1 a1 := sigmaPE_pos p1 a1
          have := Nat.mul_le_mul_left sbase this; omega
        exact checkP2List_sound hsd5_gt hp2_lt139 (by omega) hp23 hp34 ha2 ha3 ha4 hlt hAb hDel
          hPrim_a2 hPrim_a3 hgcd6 hndvd_p2 hndvd_p3 rest hrest_pw hrest_ge2 hp2_mem hp3_mem hok1
      · have hstep_pow : p1 ^ k * p1 = p1 ^ (k + 1) := by rw [pow_succ]
        have hstep_sig : sigmaPE p1 k + p1 ^ (k + 1) = sigmaPE p1 (k + 1) := rfl
        have hnext := hok.2
        rw [hstep_pow, hstep_sig] at hnext
        exact checkA1_sound hsbase hp1 hp2_lt139 hp12 hp23 hp34 ha2 ha3 ha4 hPrim_a1 hPrim_a2 hPrim_a3
          hgcd5 hgcd6 hndvd_p2 hndvd_p3 hrest_pw hrest_ge2 hp2_mem hp3_mem fuel (k + 1) (by omega) hnext (by omega) hlt hAb hDel

private lemma checkP1List_sound {base sbase p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hsbase : 15 < sbase) (hp1_lt72 : p1 < 72) (hp2_lt139 : p2 < 139)
    (hp1_ge : 2 ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4)
    (hlt : base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hAb : 2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) < sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hDel : let d := sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 - 2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4);
            d = 2 ∨ d = 5 ∨ d = 6 ∨ d = 14 ∨ d = 15)
    (hPrim_a1 : ∀ k, 1 ≤ k → k ≤ a1 → sbase * sigmaPE p1 k < 2 * (base * p1 ^ k))
    (hPrim_a2 : ∀ k, 1 ≤ k → k ≤ a2 → (sbase * sigmaPE p1 a1) * sigmaPE p2 k < 2 * ((base * p1 ^ a1) * p2 ^ k))
    (hPrim_a3 : ∀ k, 1 ≤ k → k ≤ a3 → (sbase * sigmaPE p1 a1 * sigmaPE p2 a2) * sigmaPE p3 k < 2 * ((base * p1 ^ a1 * p2 ^ a2) * p3 ^ k))
    (hgcd5 : let g := Nat.gcd (base * p1 ^ a1) (sbase * sigmaPE p1 a1); g = 1 ∨ g = 3 ∨ g = 7)
    (hgcd6 : let g := Nat.gcd (base * p1 ^ a1 * p2 ^ a2) (sbase * sigmaPE p1 a1 * sigmaPE p2 a2); g = 1 ∨ g = 3 ∨ g = 7)
    (hndvd_p1 : ¬ p1 ∣ sbase) (hndvd_p2 : ¬ p2 ∣ sbase * sigmaPE p1 a1) (hndvd_p3 : ¬ p3 ∣ sbase * sigmaPE p1 a1 * sigmaPE p2 a2) :
    ∀ ps : List ℕ, ps.Pairwise (· < ·) → (∀ q ∈ ps, 2 ≤ q) →
      p1 ∈ ps → p2 ∈ ps → (p3 ∈ ps ∨ ∀ q ∈ ps, q < p3) →
      checkP1List base sbase ps = true → False
  | [], _, _, hmem, _, _, _ => by simp at hmem
  | q :: rest, hpw, hq2, hmem1, hmem2, hmem3, hok => by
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
        have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega) ha4
        have : base * q * (q + 2) * (q + 4) * (q + 6) ≤ base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left base (by omega)) (by omega)) (by omega)) (by omega)
        exact not_lt_of_ge (le_trans hge this) hlt
      · split at hok
        · next hab =>
          have h1 : sigmaPE p1 a1 * (q - 1) < p1 ^ a1 * q :=
            sigmaPE_mul_sub_lt_of_le (b := q) hq_ge2 hq_le_p1 a1
          have h2 : sigmaPE p2 a2 * (q + 1) < p2 ^ a2 * (q + 2) :=
            sigmaPE_mul_sub_lt_of_le (b := q + 2) (by omega) (by omega) a2
          have h3 : sigmaPE p3 a3 * (q + 3) < p3 ^ a3 * (q + 4) :=
            sigmaPE_mul_sub_lt_of_le (b := q + 4) (by omega) (by omega) a3
          have h4 : sigmaPE p4 a4 * (q + 5) < p4 ^ a4 * (q + 6) :=
            sigmaPE_mul_sub_lt_of_le (b := q + 6) (by omega) (by omega) a4
          have h1234 : (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1) * (q + 3) * (q + 5)) <
              (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (q * (q + 2) * (q + 4) * (q + 6)) := by
            have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h1 h2) h3) h4
            calc (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1) * (q + 3) * (q + 5))
                = (((sigmaPE p1 a1 * (q - 1)) * (sigmaPE p2 a2 * (q + 1))) * (sigmaPE p3 a3 * (q + 3))) * (sigmaPE p4 a4 * (q + 5)) := by ring
              _ < (((p1 ^ a1 * q) * (p2 ^ a2 * (q + 2))) * (p3 ^ a3 * (q + 4))) * (p4 ^ a4 * (q + 6)) := hm
              _ = (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (q * (q + 2) * (q + 4) * (q + 6)) := by ring
          have h5 : (sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1) * (q + 3) * (q + 5)) <
              (2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * ((q - 1) * (q + 1) * (q + 3) * (q + 5)) := by
            calc (sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1) * (q + 3) * (q + 5))
                = sbase * ((sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * ((q - 1) * (q + 1) * (q + 3) * (q + 5))) := by ring
              _ < sbase * ((p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (q * (q + 2) * (q + 4) * (q + 6))) :=
                  Nat.mul_lt_mul_of_pos_left h1234 (by omega)
              _ = (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (sbase * q * (q + 2) * (q + 4) * (q + 6)) := by ring
              _ ≤ (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (2 * base * (q - 1) * (q + 1) * (q + 3) * (q + 5)) := Nat.mul_le_mul_left _ hab
              _ = (2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * ((q - 1) * (q + 1) * (q + 3) * (q + 5)) := by ring
          have := Nat.lt_of_mul_lt_mul_right h5
          omega
        · simp only [Bool.and_eq_true] at hok
          have hmem2' : p2 ∈ rest := by
            rcases List.mem_cons.mp hmem2 with rfl | hr
            · omega
            · exact hr
          have hmem3' : p3 ∈ rest ∨ ∀ r ∈ rest, r < p3 := by
            rcases hmem3 with hm | hall
            · rcases List.mem_cons.mp hm with rfl | hr
              · omega
              · exact Or.inl hr
            · exact Or.inr (fun r hr => hall r (List.mem_cons_of_mem _ hr))
          by_cases heq : q = p1
          · subst heq
            have hmod : sbase % q ≠ 0 := fun h0 => hndvd_p1 (Nat.dvd_of_mod_eq_zero h0)
            have hok1 := hok.1
            rw [if_neg (by simp [hmod])] at hok1
            have hok1' : checkA1 base sbase q rest 13 (q ^ 1) (sigmaPE q 1) = true := by
              simpa [sigmaPE] using hok1
            exact checkA1_sound hsbase hp1_ge hp2_lt139 hp12 hp23 hp34 ha2 ha3 ha4 hPrim_a1 hPrim_a2 hPrim_a3
              hgcd5 hgcd6 hndvd_p2 hndvd_p3 hpw.2 (fun r hr => hq2 r (List.mem_cons_of_mem _ hr))
              hmem2' hmem3' 13 1 le_rfl hok1' ha1 hlt hAb hDel
          · have hmem1' : p1 ∈ rest := by
              rcases List.mem_cons.mp hmem1 with rfl | hr
              · exact absurd rfl heq
              · exact hr
            exact checkP1List_sound hsbase hp1_lt72 hp2_lt139 hp1_ge hp12 hp23 hp34 ha1 ha2 ha3 ha4 hlt hAb hDel
              hPrim_a1 hPrim_a2 hPrim_a3 hgcd5 hgcd6 hndvd_p1 hndvd_p2 hndvd_p3
              rest hpw.2 (fun r hr => hq2 r (List.mem_cons_of_mem _ hr)) hmem1' hmem2' hmem3' hok.2

/- ### Part 8: Abundance cuts (`p₁ < 72`, `p₂ < 139`), deficiency helpers, and main theorem -/

private lemma prime_ge_37 {p : ℕ} (hp : p.Prime) (h : 33 ≤ p) : 37 ≤ p := by
  by_contra hlt
  have : p < 37 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma prime_ge_41 {p : ℕ} (hp : p.Prime) (h : 39 ≤ p) : 41 ≤ p := by
  by_contra hlt
  have : p < 41 := Nat.lt_of_not_ge hlt
  interval_cases p <;> norm_num at hp

private lemma p1_lt_72 {e7 e17 e19 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p1 < 72 := by
  by_contra hge
  have hp1 : 72 ≤ p1 := Nat.le_of_not_gt hge
  have h7 : sigmaPE 7 e7 * 6 < 7 ^ e7 * 7 := sigmaPE_mul_sub_lt_of_le (b := 7) (by decide) le_rfl e7
  have h17 : sigmaPE 17 e17 * 16 < 17 ^ e17 * 17 := sigmaPE_mul_sub_lt_of_le (b := 17) (by decide) le_rfl e17
  have h19 : sigmaPE 19 e19 * 18 < 19 ^ e19 * 19 := sigmaPE_mul_sub_lt_of_le (b := 19) (by decide) le_rfl e19
  have ht1 : sigmaPE p1 a1 * 71 < p1 ^ a1 * 72 := sigmaPE_mul_sub_lt_of_le (b := 72) (by decide) hp1 a1
  have ht2 : sigmaPE p2 a2 * 71 < p2 ^ a2 * 72 := sigmaPE_mul_sub_lt_of_le (b := 72) (by decide) (by omega) a2
  have ht3 : sigmaPE p3 a3 * 71 < p3 ^ a3 * 72 := sigmaPE_mul_sub_lt_of_le (b := 72) (by decide) (by omega) a3
  have ht4 : sigmaPE p4 a4 * 71 < p4 ^ a4 * 72 := sigmaPE_mul_sub_lt_of_le (b := 72) (by decide) (by omega) a4
  have hprod :
      (13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
        (9 * 6 * 16 * 18 * 71 ^ 4) <
      (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (13 * 7 * 17 * 19 * 72 ^ 4) := by
    have hm := Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h7 h17) h19) ht1) ht2) ht3) ht4
    have hf := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 13 * 9)
    calc (13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
          (9 * 6 * 16 * 18 * 71 ^ 4)
        = (13 * 9) * (((((((sigmaPE 7 e7 * 6) * (sigmaPE 17 e17 * 16)) * (sigmaPE 19 e19 * 18)) *
            (sigmaPE p1 a1 * 71)) * (sigmaPE p2 a2 * 71)) * (sigmaPE p3 a3 * 71)) * (sigmaPE p4 a4 * 71)) := by ring
      _ < (13 * 9) * (((((((7 ^ e7 * 7) * (17 ^ e17 * 17)) * (19 ^ e19 * 19)) *
            (p1 ^ a1 * 72)) * (p2 ^ a2 * 72)) * (p3 ^ a3 * 72)) * (p4 ^ a4 * 72)) := hf
      _ = (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
          (13 * 7 * 17 * 19 * 72 ^ 4) := by ring
  have hconst : 13 * 7 * 17 * 19 * 72 ^ 4 ≤ 2 * (9 * 6 * 16 * 18 * 71 ^ 4) := by norm_num
  have hle :
      (13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
        (9 * 6 * 16 * 18 * 71 ^ 4) <
      (2 * (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) *
        (9 * 6 * 16 * 18 * 71 ^ 4) := by
    calc _ < (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
            (13 * 7 * 17 * 19 * 72 ^ 4) := hprod
      _ ≤ (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
            (2 * (9 * 6 * 16 * 18 * 71 ^ 4)) := Nat.mul_le_mul_left _ hconst
      _ = (2 * (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) *
            (9 * 6 * 16 * 18 * 71 ^ 4) := by ring
  have := Nat.lt_of_mul_lt_mul_right hle
  omega

private lemma p2_lt_139 {e7 e17 e19 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1_29 : 29 ≤ p1) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hAb : 2 * (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p2 < 139 := by
  by_contra hge
  have hp2 : 139 ≤ p2 := Nat.le_of_not_gt hge
  have h7 : sigmaPE 7 e7 * 6 < 7 ^ e7 * 7 := sigmaPE_mul_sub_lt_of_le (b := 7) (by decide) le_rfl e7
  have h17 : sigmaPE 17 e17 * 16 < 17 ^ e17 * 17 := sigmaPE_mul_sub_lt_of_le (b := 17) (by decide) le_rfl e17
  have h19 : sigmaPE 19 e19 * 18 < 19 ^ e19 * 19 := sigmaPE_mul_sub_lt_of_le (b := 19) (by decide) le_rfl e19
  have ht1 : sigmaPE p1 a1 * 28 < p1 ^ a1 * 29 := sigmaPE_mul_sub_lt_of_le (b := 29) (by decide) hp1_29 a1
  have ht2 : sigmaPE p2 a2 * 138 < p2 ^ a2 * 139 := sigmaPE_mul_sub_lt_of_le (b := 139) (by decide) hp2 a2
  have ht3 : sigmaPE p3 a3 * 140 < p3 ^ a3 * 141 := sigmaPE_mul_sub_lt_of_le (b := 141) (by decide) (by omega) a3
  have ht4 : sigmaPE p4 a4 * 142 < p4 ^ a4 * 143 := sigmaPE_mul_sub_lt_of_le (b := 143) (by decide) (by omega) a4
  have hprod :
      (13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
        (9 * 6 * 16 * 18 * 28 * 138 * 140 * 142) <
      (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
        (13 * 7 * 17 * 19 * 29 * 139 * 141 * 143) := by
    have hm := Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt h7 h17) h19) ht1) ht2) ht3) ht4
    have hf := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 13 * 9)
    calc (13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
          (9 * 6 * 16 * 18 * 28 * 138 * 140 * 142)
        = (13 * 9) * (((((((sigmaPE 7 e7 * 6) * (sigmaPE 17 e17 * 16)) * (sigmaPE 19 e19 * 18)) *
            (sigmaPE p1 a1 * 28)) * (sigmaPE p2 a2 * 138)) * (sigmaPE p3 a3 * 140)) * (sigmaPE p4 a4 * 142)) := by ring
      _ < (13 * 9) * (((((((7 ^ e7 * 7) * (17 ^ e17 * 17)) * (19 ^ e19 * 19)) *
            (p1 ^ a1 * 29)) * (p2 ^ a2 * 139)) * (p3 ^ a3 * 141)) * (p4 ^ a4 * 143)) := hf
      _ = (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
          (13 * 7 * 17 * 19 * 29 * 139 * 141 * 143) := by ring
  have hconst : 13 * 7 * 17 * 19 * 29 * 139 * 141 * 143 ≤ 2 * (9 * 6 * 16 * 18 * 28 * 138 * 140 * 142) := by norm_num
  have hle :
      (13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) *
        (9 * 6 * 16 * 18 * 28 * 138 * 140 * 142) <
      (2 * (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) *
        (9 * 6 * 16 * 18 * 28 * 138 * 140 * 142) := by
    calc _ < (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
            (13 * 7 * 17 * 19 * 29 * 139 * 141 * 143) := hprod
      _ ≤ (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) *
            (2 * (9 * 6 * 16 * 18 * 28 * 138 * 140 * 142)) := Nat.mul_le_mul_left _ hconst
      _ = (2 * (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) *
            (9 * 6 * 16 * 18 * 28 * 138 * 140 * 142) := by ring
  have := Nat.lt_of_mul_lt_mul_right hle
  omega

private lemma h1_prim_bounds {e7 e17 e19 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime)
    (hp1_29 : 29 ≤ p1) (hp2_31 : 31 ≤ p2) (hp3_37 : 37 ≤ p3) (hp4_41 : 41 ≤ p4)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (ha1_pos : 0 < a1) (ha2_pos : 0 < a2) (ha3_pos : 0 < a3) (ha4_pos : 0 < a4)
    (hPrim : ∀ d ∈ (9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors, d.Deficient) :
    let base := 9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19
    let sbase := 13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19
    sbase < 2 * base ∧
    (∀ k, 1 ≤ k → k ≤ a1 → sbase * sigmaPE p1 k < 2 * (base * p1 ^ k)) ∧
    (∀ k, 1 ≤ k → k ≤ a2 → (sbase * sigmaPE p1 a1) * sigmaPE p2 k < 2 * ((base * p1 ^ a1) * p2 ^ k)) ∧
    (∀ k, 1 ≤ k → k ≤ a3 → (sbase * sigmaPE p1 a1 * sigmaPE p2 a2) * sigmaPE p3 k < 2 * ((base * p1 ^ a1 * p2 ^ a2) * p3 ^ k)) := by
  intro base sbase
  set n := 9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  have hn_eq : n = base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := rfl
  have hbase_pos : 0 < base := by dsimp only [base]; positivity
  have h3_sig : sigmaPE 3 2 = 13 := by decide
  have hp1_pow_ge : 29 ≤ p1 ^ a1 := le_trans hp1_29 (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos)
  have hp2_pow_ge : 31 ≤ p2 ^ a2 := le_trans hp2_31 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)
  have hp3_pow_ge : 37 ≤ p3 ^ a3 := le_trans hp3_37 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)
  have hp4_pow_ge : 41 ≤ p4 ^ a4 := le_trans hp4_41 (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hLb : List.Pairwise (fun a b : ℕ × ℕ => a.1 < b.1) [(3, 2), (7, e7), (17, e17), (19, e19)] := by simp
    have hPb : ∀ x ∈ ([(3, 2), (7, e7), (17, e17), (19, e19)] : List (ℕ × ℕ)), x.1.Prime := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> norm_num
    have hsig_base : ∑ d ∈ base.divisors, d = sbase := by
      have hs := sum_divisors_pair_list [(3, 2), (7, e7), (17, e17), (19, e19)] hLb hPb
      have hprod : (([(3, 2), (7, e7), (17, e17), (19, e19)] : List (ℕ × ℕ)).map fun x => x.1 ^ x.2).prod = base := by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; dsimp only [base]; ring
      rw [hprod] at hs; rw [hs]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h3_sig]; dsimp only [sbase]; ring
    have hdvd : base ∣ n := ⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; ring⟩
    have htail_gt : 1 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_pow_ge hp2_pow_ge) hp3_pow_ge) hp4_pow_ge
      omega
    have hlt_n : base < n := by
      rw [hn_eq]
      calc base < base * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
            simpa using Nat.mul_lt_mul_of_pos_left htail_gt hbase_pos
        _ = base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
    have hdef := hPrim base (Nat.mem_properDivisors.mpr ⟨hdvd, hlt_n⟩)
    have hsplit : ∑ d ∈ base.divisors, d = (∑ d ∈ base.properDivisors, d) + base := by
      rw [← Nat.insert_self_properDivisors hbase_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hlt2 : ∑ d ∈ base.divisors, d < 2 * base := by
      rw [hsplit, two_mul]; exact Nat.add_lt_add_right hdef base
    rwa [hsig_base] at hlt2
  · intro k _ hka
    let Lk : List (ℕ × ℕ) := [(3, 2), (7, e7), (17, e17), (19, e19), (p1, k)]
    have hpwk : Lk.Pairwise (fun a b => a.1 < b.1) := by dsimp only [Lk]; simp; omega
    have hprk : ∀ x ∈ Lk, x.1.Prime := by
      intro x hx; simp only [Lk, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact hp1_p | norm_num
    have hsigk : ∑ d ∈ (base * p1 ^ k).divisors, d = sbase * sigmaPE p1 k := by
      have hs := sum_divisors_pair_list Lk hpwk hprk
      have hprod : (Lk.map fun x => x.1 ^ x.2).prod = base * p1 ^ k := by
        simp only [Lk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; dsimp only [base]; ring
      rw [hprod] at hs; rw [hs]
      simp only [Lk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h3_sig]; dsimp only [sbase]; ring
    have hdvd : base * p1 ^ k ∣ n := by
      refine ⟨p1 ^ (a1 - k) * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, ?_⟩
      rw [hn_eq]
      have hpow : p1 ^ k * p1 ^ (a1 - k) = p1 ^ a1 := by rw [← pow_add, Nat.add_sub_of_le hka]
      calc base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
          = base * (p1 ^ k * p1 ^ (a1 - k)) * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by rw [hpow]
        _ = base * p1 ^ k * (p1 ^ (a1 - k) * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
    have htail_gt : 1 < p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hp2_pow_ge hp3_pow_ge) hp4_pow_ge; omega
    have hlt_n : base * p1 ^ k < n := by
      have hle1 : base * p1 ^ k ≤ base * p1 ^ a1 := Nat.mul_le_mul_left base (Nat.pow_le_pow_right hp1_p.pos hka)
      rw [hn_eq]
      calc base * p1 ^ k ≤ base * p1 ^ a1 := hle1
        _ < (base * p1 ^ a1) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
            simpa using Nat.mul_lt_mul_of_pos_left htail_gt (Nat.mul_pos hbase_pos (pow_pos hp1_p.pos a1))
        _ = base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
    have hdef := hPrim (base * p1 ^ k) (Nat.mem_properDivisors.mpr ⟨hdvd, hlt_n⟩)
    have hpos : 0 < base * p1 ^ k := Nat.mul_pos hbase_pos (pow_pos hp1_p.pos k)
    have hsplit : ∑ d ∈ (base * p1 ^ k).divisors, d = (∑ d ∈ (base * p1 ^ k).properDivisors, d) + base * p1 ^ k := by
      rw [← Nat.insert_self_properDivisors hpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hlt2 : ∑ d ∈ (base * p1 ^ k).divisors, d < 2 * (base * p1 ^ k) := by
      rw [hsplit, two_mul]; exact Nat.add_lt_add_right hdef (base * p1 ^ k)
    rwa [hsigk] at hlt2
  · intro k _ hka
    let Lk : List (ℕ × ℕ) := [(3, 2), (7, e7), (17, e17), (19, e19), (p1, a1), (p2, k)]
    have hpwk : Lk.Pairwise (fun a b => a.1 < b.1) := by dsimp only [Lk]; simp; omega
    have hprk : ∀ x ∈ Lk, x.1.Prime := by
      intro x hx; simp only [Lk, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hp1_p | exact hp2_p | norm_num
    have hsigk : ∑ d ∈ (base * p1 ^ a1 * p2 ^ k).divisors, d = sbase * sigmaPE p1 a1 * sigmaPE p2 k := by
      have hs := sum_divisors_pair_list Lk hpwk hprk
      have hprod : (Lk.map fun x => x.1 ^ x.2).prod = base * p1 ^ a1 * p2 ^ k := by
        simp only [Lk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; dsimp only [base]; ring
      rw [hprod] at hs; rw [hs]
      simp only [Lk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h3_sig]; dsimp only [sbase]; ring
    have hdvd : base * p1 ^ a1 * p2 ^ k ∣ n := by
      refine ⟨p2 ^ (a2 - k) * p3 ^ a3 * p4 ^ a4, ?_⟩
      rw [hn_eq]
      have hpow : p2 ^ k * p2 ^ (a2 - k) = p2 ^ a2 := by rw [← pow_add, Nat.add_sub_of_le hka]
      calc base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
          = base * p1 ^ a1 * (p2 ^ k * p2 ^ (a2 - k)) * p3 ^ a3 * p4 ^ a4 := by rw [hpow]
        _ = base * p1 ^ a1 * p2 ^ k * (p2 ^ (a2 - k) * p3 ^ a3 * p4 ^ a4) := by ring
    have htail_gt : 1 < p3 ^ a3 * p4 ^ a4 := by
      have := Nat.mul_le_mul hp3_pow_ge hp4_pow_ge; omega
    have hlt_n : base * p1 ^ a1 * p2 ^ k < n := by
      have hle1 : base * p1 ^ a1 * p2 ^ k ≤ base * p1 ^ a1 * p2 ^ a2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp2_p.pos hka)
      rw [hn_eq]
      calc base * p1 ^ a1 * p2 ^ k ≤ base * p1 ^ a1 * p2 ^ a2 := hle1
        _ < (base * p1 ^ a1 * p2 ^ a2) * (p3 ^ a3 * p4 ^ a4) := by
            simpa using Nat.mul_lt_mul_of_pos_left htail_gt
              (Nat.mul_pos (Nat.mul_pos hbase_pos (pow_pos hp1_p.pos a1)) (pow_pos hp2_p.pos a2))
        _ = base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by ring
    have hdef := hPrim (base * p1 ^ a1 * p2 ^ k) (Nat.mem_properDivisors.mpr ⟨hdvd, hlt_n⟩)
    have hpos : 0 < base * p1 ^ a1 * p2 ^ k :=
      Nat.mul_pos (Nat.mul_pos hbase_pos (pow_pos hp1_p.pos a1)) (pow_pos hp2_p.pos k)
    have hsplit : ∑ d ∈ (base * p1 ^ a1 * p2 ^ k).divisors, d =
        (∑ d ∈ (base * p1 ^ a1 * p2 ^ k).properDivisors, d) + base * p1 ^ a1 * p2 ^ k := by
      rw [← Nat.insert_self_properDivisors hpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hlt2 : ∑ d ∈ (base * p1 ^ a1 * p2 ^ k).divisors, d < 2 * (base * p1 ^ a1 * p2 ^ k) := by
      rw [hsplit, two_mul]; exact Nat.add_lt_add_right hdef (base * p1 ^ a1 * p2 ^ k)
    rwa [hsigk] at hlt2
  · intro k _ hka
    let Lk : List (ℕ × ℕ) := [(3, 2), (7, e7), (17, e17), (19, e19), (p1, a1), (p2, a2), (p3, k)]
    have hpwk : Lk.Pairwise (fun a b => a.1 < b.1) := by dsimp only [Lk]; simp; omega
    have hprk : ∀ x ∈ Lk, x.1.Prime := by
      intro x hx; simp only [Lk, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hp1_p | exact hp2_p | exact hp3_p | norm_num
    have hsigk : ∑ d ∈ (base * p1 ^ a1 * p2 ^ a2 * p3 ^ k).divisors, d =
        sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 k := by
      have hs := sum_divisors_pair_list Lk hpwk hprk
      have hprod : (Lk.map fun x => x.1 ^ x.2).prod = base * p1 ^ a1 * p2 ^ a2 * p3 ^ k := by
        simp only [Lk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; dsimp only [base]; ring
      rw [hprod] at hs; rw [hs]
      simp only [Lk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h3_sig]; dsimp only [sbase]; ring
    have hdvd : base * p1 ^ a1 * p2 ^ a2 * p3 ^ k ∣ n := by
      refine ⟨p3 ^ (a3 - k) * p4 ^ a4, ?_⟩
      rw [hn_eq]
      have hpow : p3 ^ k * p3 ^ (a3 - k) = p3 ^ a3 := by rw [← pow_add, Nat.add_sub_of_le hka]
      calc base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
          = base * p1 ^ a1 * p2 ^ a2 * (p3 ^ k * p3 ^ (a3 - k)) * p4 ^ a4 := by rw [hpow]
        _ = base * p1 ^ a1 * p2 ^ a2 * p3 ^ k * (p3 ^ (a3 - k) * p4 ^ a4) := by ring
    have hlt_n : base * p1 ^ a1 * p2 ^ a2 * p3 ^ k < n := by
      have hle1 : base * p1 ^ a1 * p2 ^ a2 * p3 ^ k ≤ base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hka)
      have hp4_gt1 : 1 < p4 ^ a4 := by omega
      rw [hn_eq]
      calc base * p1 ^ a1 * p2 ^ a2 * p3 ^ k ≤ base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := hle1
        _ < (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * p4 ^ a4 := by
            simpa using Nat.mul_lt_mul_of_pos_left hp4_gt1
              (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hbase_pos (pow_pos hp1_p.pos a1)) (pow_pos hp2_p.pos a2)) (pow_pos hp3_p.pos a3))
    have hdef := hPrim (base * p1 ^ a1 * p2 ^ a2 * p3 ^ k) (Nat.mem_properDivisors.mpr ⟨hdvd, hlt_n⟩)
    have hpos : 0 < base * p1 ^ a1 * p2 ^ a2 * p3 ^ k :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hbase_pos (pow_pos hp1_p.pos a1)) (pow_pos hp2_p.pos a2)) (pow_pos hp3_p.pos k)
    have hsplit : ∑ d ∈ (base * p1 ^ a1 * p2 ^ a2 * p3 ^ k).divisors, d =
        (∑ d ∈ (base * p1 ^ a1 * p2 ^ a2 * p3 ^ k).properDivisors, d) + base * p1 ^ a1 * p2 ^ a2 * p3 ^ k := by
      rw [← Nat.insert_self_properDivisors hpos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hlt2 : ∑ d ∈ (base * p1 ^ a1 * p2 ^ a2 * p3 ^ k).divisors, d < 2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ k) := by
      rw [hsplit, two_mul]; exact Nat.add_lt_add_right hdef (base * p1 ^ a1 * p2 ^ a2 * p3 ^ k)
    rwa [hsigk] at hlt2

private theorem h1_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro xs ys ⟨hslots, htail, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird hPrim
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨x1, e3⟩, xs1, hx1, h1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h1 with ⟨⟨x2, e7⟩, xs2, hx2, h2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h2 with ⟨⟨x3, e17⟩, xs3, hx3, h3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp h3 with ⟨⟨x4, e19⟩, xs4, hx4, h4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp h4 with rfl
  have hx1_eq : x1 = 3 := hx1.2.1.symm
  have he3_eq : e3 = 2 := (hx1.2.2.2 rfl).symm
  have hx2_eq : x2 = 7 := hx2.2.1.symm
  have he7_lo : 1 ≤ e7 := hx2.2.2.1
  have hx3_eq : x3 = 17 := hx3.2.1.symm
  have he17_lo : 1 ≤ e17 := hx3.2.2.1
  have hx4_eq : x4 = 19 := hx4.2.1.symm
  have he19_lo : 1 ≤ e19 := hx4.2.2.1
  subst hx1_eq; subst he3_eq; subst hx2_eq; subst hx3_eq; subst hx4_eq
  rcases ys with _ | ⟨⟨p1, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | ⟨⟨p4, a4⟩, _ | _⟩⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  obtain ⟨hp1_29, _, hp1_p, hp1_odd, ha1_pos, hp12, _, hp2_p, hp2_odd, ha2_pos, hp23, _, hp3_p, hp3_odd, ha3_pos, hp34, _, hp4_p, _, ha4_pos, _⟩ := htail
  have hp2_31 : 31 ≤ p2 := by omega
  have hp3_37 : 37 ≤ p3 := prime_ge_37 hp3_p (by omega)
  have hp4_41 : 41 ≤ p4 := prime_ge_41 hp4_p (by omega)
  have hn_eq : n = 9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    have hsig := sum_divisors_pair_list _ hpw hprimes
    change ∑ d ∈ n.divisors, d = _ at hsig
    rw [hsig]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have h3 : sigmaPE 3 2 = 13 := by decide
    rw [h3]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have : 0 < p1 ^ a1 := pow_pos hp1_p.pos a1
    have : 0 < p2 ^ a2 := pow_pos hp2_p.pos a2
    have : 0 < p3 ^ a3 := pow_pos hp3_p.pos a3
    have : 0 < p4 ^ a4 := pow_pos hp4_p.pos a4
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hDiv3_raw : 6 * (∑ d ∈ n.divisors, d) < 13 * n := by
    have := div3_deficiency_v3_eq2
      (tail := [(7, e7), (17, e17), (19, e19), (p1, a1), (p2, a2), (p3, a3), (p4, a4)])
      (by simpa using hpw) (by simpa using hprimes) (by simpa [n] using hPrim)
    simpa [n] using this
  have hp1_lt72 : p1 < 72 := p1_lt_72 hp12 hp23 hp34 (by rw [← hn_eq, ← hsig_eq]; exact hAb_div)
  have hp2_lt139 : p2 < 139 := p2_lt_139 hp1_29 hp23 hp34 (by rw [← hn_eq, ← hsig_eq]; exact hAb_div)
  set base := 9 * 7 ^ e7 * 17 ^ e17 * 19 ^ e19
  set sbase := 13 * sigmaPE 7 e7 * sigmaPE 17 e17 * sigmaPE 19 e19
  obtain ⟨hbase_def, hPrim_a1, hPrim_a2, hPrim_a3⟩ :=
    h1_prim_bounds hp1_p hp2_p hp3_p hp4_p hp1_29 hp2_31 hp3_37 hp4_41 hp12 hp23
      ha1_pos ha2_pos ha3_pos ha4_pos (by rw [← hn_eq]; exact hPrim)
  have hDel : (∑ d ∈ n.divisors, d) - 2 * n = 2 ∨
      (∑ d ∈ n.divisors, d) - 2 * n = 5 ∨
      (∑ d ∈ n.divisors, d) - 2 * n = 6 ∨
      (∑ d ∈ n.divisors, d) - 2 * n = 14 ∨
      (∑ d ∈ n.divisors, d) - 2 * n = 15 := by
    rw [hn_eq]
    exact delta_in_small_set he7_lo he17_lo he19_lo hp1_p hp2_p hp3_p hp4_p hp1_odd hp2_odd hp3_odd
      hp1_29 hp1_lt72 hp2_31 hp2_lt139 hp3_37 hp4_41 hp12 hp23 hp34 ha1_pos ha2_pos ha3_pos ha4_pos
      (by rw [← hn_eq]; exact hn_lt) (by rw [← hn_eq]; exact hweird)
      (by rw [← hn_eq]; exact hDiv3_raw) (by rw [← hn_eq]; exact hsig_eq)
      hbase_def hPrim_a1 hPrim_a2 hPrim_a3
  have hnot_dvd_both : ∀ p : ℕ, 16 ≤ p → p ∣ n → ¬ p ∣ ∑ d ∈ n.divisors, d := by
    intro p hp16 hpn hps
    have hpΔ : p ∣ (∑ d ∈ n.divisors, d) - 2 * n := Nat.dvd_sub hps (dvd_mul_of_dvd_right hpn 2)
    rcases hDel with h | h | h | h | h <;> rw [h] at hpΔ <;> (have := Nat.le_of_dvd (by decide) hpΔ; omega)
  have hp1_dvd_n : p1 ∣ n := by
    rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p1 (by omega)) _) _) _) _
  have hp2_dvd_n : p2 ∣ n := by
    rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p2 (by omega)) _) _) _
  have hp3_dvd_n : p3 ∣ n := by
    rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p3 (by omega)) _) _
  have hbase_no25 : ¬ 2 ∣ base ∧ ¬ 5 ∣ base := by
    have h2 : ¬ 2 ∣ base := by
      have hodd : Odd base := by
        dsimp only [base]
        exact (((by decide : Odd 9).mul (Odd.pow (by decide : Odd 7))).mul
          (Odd.pow (by decide : Odd 17))).mul (Odd.pow (by decide : Odd 19))
      intro hd; rcases hodd with ⟨k, hk⟩; rcases hd with ⟨m, hm⟩; omega
    have h5 : ¬ 5 ∣ base := by
      intro hd
      have hp5 : Nat.Prime 5 := by decide
      dsimp only [base] at hd
      rcases hp5.dvd_mul.mp hd with hd1 | h19
      · rcases hp5.dvd_mul.mp hd1 with hd2 | h17
        · rcases hp5.dvd_mul.mp hd2 with h9 | h7
          · norm_num at h9
          · have := hp5.dvd_of_dvd_pow h7; norm_num at this
        · have := hp5.dvd_of_dvd_pow h17; norm_num at this
      · have := hp5.dvd_of_dvd_pow h19; norm_num at this
    exact ⟨h2, h5⟩
  have hp_no25 : ∀ {p : ℕ}, p.Prime → 29 ≤ p → ¬ 2 ∣ p ∧ ¬ 5 ∣ p := by
    intro p hp h29
    refine ⟨fun h2 => ?_, fun h5 => ?_⟩
    · have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h2; omega
    · have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h5; omega
  have hmul_no25 : ∀ {a b : ℕ}, (¬ 2 ∣ a ∧ ¬ 5 ∣ a) → (¬ 2 ∣ b ∧ ¬ 5 ∣ b) → ¬ 2 ∣ a * b ∧ ¬ 5 ∣ a * b := by
    intro a b ha hb
    exact ⟨fun h => by rcases (by decide : Nat.Prime 2).dvd_mul.mp h with h1 | h2; exact ha.1 h1; exact hb.1 h2,
           fun h => by rcases (by decide : Nat.Prime 5).dvd_mul.mp h with h1 | h2; exact ha.2 h1; exact hb.2 h2⟩
  have hpow_no25 : ∀ {p k : ℕ}, (¬ 2 ∣ p ∧ ¬ 5 ∣ p) → ¬ 2 ∣ p ^ k ∧ ¬ 5 ∣ p ^ k := by
    intro p k hp
    exact ⟨fun h => hp.1 ((by decide : Nat.Prime 2).dvd_of_dvd_pow h),
           fun h => hp.2 ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)⟩
  have hd5_no25 : ¬ 2 ∣ base * p1 ^ a1 ∧ ¬ 5 ∣ base * p1 ^ a1 :=
    hmul_no25 hbase_no25 (hpow_no25 (hp_no25 hp1_p hp1_29))
  have hd6_no25 : ¬ 2 ∣ base * p1 ^ a1 * p2 ^ a2 ∧ ¬ 5 ∣ base * p1 ^ a1 * p2 ^ a2 :=
    hmul_no25 hd5_no25 (hpow_no25 (hp_no25 hp2_p (by omega)))
  have hgcd_base : Nat.gcd base sbase = 1 ∨ Nat.gcd base sbase = 3 ∨ Nat.gcd base sbase = 7 := by
    have hg_n : Nat.gcd base sbase ∣ n := dvd_trans (Nat.gcd_dvd_left _ _) ⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; dsimp only [base]; ring⟩
    have hg_s : Nat.gcd base sbase ∣ ∑ d ∈ n.divisors, d :=
      dvd_trans (Nat.gcd_dvd_right _ _) ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by rw [hsig_eq]; dsimp only [sbase]; ring⟩
    exact odd_no5_dvd_delta hbase_no25.1 hbase_no25.2 (Nat.gcd_dvd_left _ _) (Nat.dvd_sub hg_s (dvd_mul_of_dvd_right hg_n 2)) hDel
  have hgcd5 : let g := Nat.gcd (base * p1 ^ a1) (sbase * sigmaPE p1 a1); g = 1 ∨ g = 3 ∨ g = 7 := by
    have hg_n : Nat.gcd (base * p1 ^ a1) (sbase * sigmaPE p1 a1) ∣ n :=
      dvd_trans (Nat.gcd_dvd_left _ _) ⟨p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; dsimp only [base]; ring⟩
    have hg_s : Nat.gcd (base * p1 ^ a1) (sbase * sigmaPE p1 a1) ∣ ∑ d ∈ n.divisors, d :=
      dvd_trans (Nat.gcd_dvd_right _ _) ⟨sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by rw [hsig_eq]; dsimp only [sbase]; ring⟩
    exact odd_no5_dvd_delta hd5_no25.1 hd5_no25.2 (Nat.gcd_dvd_left _ _) (Nat.dvd_sub hg_s (dvd_mul_of_dvd_right hg_n 2)) hDel
  have hgcd6 : let g := Nat.gcd (base * p1 ^ a1 * p2 ^ a2) (sbase * sigmaPE p1 a1 * sigmaPE p2 a2); g = 1 ∨ g = 3 ∨ g = 7 := by
    have hg_n : Nat.gcd (base * p1 ^ a1 * p2 ^ a2) (sbase * sigmaPE p1 a1 * sigmaPE p2 a2) ∣ n :=
      dvd_trans (Nat.gcd_dvd_left _ _) ⟨p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; dsimp only [base]; ring⟩
    have hg_s : Nat.gcd (base * p1 ^ a1 * p2 ^ a2) (sbase * sigmaPE p1 a1 * sigmaPE p2 a2) ∣ ∑ d ∈ n.divisors, d :=
      dvd_trans (Nat.gcd_dvd_right _ _) ⟨sigmaPE p3 a3 * sigmaPE p4 a4, by rw [hsig_eq]; dsimp only [sbase]; ring⟩
    exact odd_no5_dvd_delta hd6_no25.1 hd6_no25.2 (Nat.gcd_dvd_left _ _) (Nat.dvd_sub hg_s (dvd_mul_of_dvd_right hg_n 2)) hDel
  have hndvd_p1 : ¬ p1 ∣ sbase := fun hd =>
    hnot_dvd_both p1 (by omega) hp1_dvd_n
      (dvd_trans hd ⟨sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by rw [hsig_eq]; dsimp only [sbase]; ring⟩)
  have hndvd_p2 : ¬ p2 ∣ sbase * sigmaPE p1 a1 := fun hd =>
    hnot_dvd_both p2 (by omega) hp2_dvd_n
      (dvd_trans hd ⟨sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4, by rw [hsig_eq]; dsimp only [sbase]; ring⟩)
  have hndvd_p3 : ¬ p3 ∣ sbase * sigmaPE p1 a1 * sigmaPE p2 a2 := fun hd =>
    hnot_dvd_both p3 (by omega) hp3_dvd_n
      (dvd_trans hd ⟨sigmaPE p3 a3 * sigmaPE p4 a4, by rw [hsig_eq]; dsimp only [sbase]; ring⟩)
  have hM_le : base * 29 * 31 * 37 * 41 < LIMIT := by
    have h1 : base * 29 * 31 * 37 * 41 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left base
        (le_trans hp1_29 (by simpa using Nat.pow_le_pow_right hp1_p.pos ha1_pos)))
        (le_trans hp2_31 (by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos)))
        (le_trans hp3_37 (by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos)))
        (le_trans hp4_41 (by simpa using Nat.pow_le_pow_right hp4_p.pos ha4_pos))
    exact lt_of_le_of_lt h1 hn_lt
  have he7_hi : e7 ≤ 13 := by
    by_contra hgt
    have h1 : 7 ^ 14 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 17 ≤ 17 ^ e17 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 17) he17_lo
    have h3 : 19 ≤ 19 ^ e19 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 19) he19_lo
    have h4 : 9 * 7 ^ 14 * 17 * 19 * 29 * 31 * 37 * 41 ≤ base * 29 * 31 * 37 * 41 := by
      have hm1 := Nat.mul_le_mul_left 9 h1
      have hm2 := Nat.mul_le_mul hm1 h2
      have hm3 := Nat.mul_le_mul hm2 h3
      have hm4 := Nat.mul_le_mul_right (29 * 31 * 37 * 41) hm3
      simpa [base, mul_assoc] using hm4
    have h5 : LIMIT ≤ 9 * 7 ^ 14 * 17 * 19 * 29 * 31 * 37 * 41 := by norm_num [LIMIT]
    omega
  have he17_hi : e17 ≤ 9 := by
    by_contra hgt
    have h1 : 7 ≤ 7 ^ e7 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 7) he7_lo
    have h2 : 17 ^ 10 ≤ 17 ^ e17 := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 19 ≤ 19 ^ e19 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 19) he19_lo
    have h4 : 9 * 7 * 17 ^ 10 * 19 * 29 * 31 * 37 * 41 ≤ base * 29 * 31 * 37 * 41 := by
      have hm1 := Nat.mul_le_mul_left 9 h1
      have hm2 := Nat.mul_le_mul hm1 h2
      have hm3 := Nat.mul_le_mul hm2 h3
      have hm4 := Nat.mul_le_mul_right (29 * 31 * 37 * 41) hm3
      simpa [base, mul_assoc] using hm4
    have h5 : LIMIT ≤ 9 * 7 * 17 ^ 10 * 19 * 29 * 31 * 37 * 41 := by norm_num [LIMIT]
    omega
  have he19_hi : e19 ≤ 9 := by
    by_contra hgt
    have h1 : 7 ≤ 7 ^ e7 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 7) he7_lo
    have h2 : 17 ≤ 17 ^ e17 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 17) he17_lo
    have h3 : 19 ^ 10 ≤ 19 ^ e19 := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 9 * 7 * 17 * 19 ^ 10 * 29 * 31 * 37 * 41 ≤ base * 29 * 31 * 37 * 41 := by
      have hm1 := Nat.mul_le_mul_left 9 h1
      have hm2 := Nat.mul_le_mul hm1 h2
      have hm3 := Nat.mul_le_mul hm2 h3
      have hm4 := Nat.mul_le_mul_right (29 * 31 * 37 * 41) hm3
      simpa [base, mul_assoc] using hm4
    have h5 : LIMIT ≤ 9 * 7 * 17 * 19 ^ 10 * 29 * 31 * 37 * 41 := by norm_num [LIMIT]
    omega
  have hsbase_gt15 : 15 < sbase := by
    have h1 : 8 ≤ sigmaPE 7 e7 := by
      cases he : e7 with
      | zero => omega
      | succ k =>
        simp only [sigmaPE]
        have hf : 1 ≤ 7 ^ k := pow_pos (by decide : 0 < 7) k
        have hs : 1 ≤ sigmaPE 7 k := sigmaPE_pos 7 k
        omega
    have h2 : 1 ≤ sigmaPE 17 e17 := sigmaPE_pos 17 e17
    have h3 : 1 ≤ sigmaPE 19 e19 := sigmaPE_pos 19 e19
    have h4 : 13 * 8 * 1 * 1 ≤ sbase :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 13 h1) h2) h3
    omega
  have hok_triple : checkTriple e7 e17 e19 = true :=
    checkAllTriples e7 e17 e19 he7_lo he7_hi he17_lo he17_hi he19_lo he19_hi
  simp only [checkTriple] at hok_triple
  rw [if_neg (by omega), if_neg (by omega)] at hok_triple
  have hab_min : 2 * base * 28 * 30 * 36 * 40 < sbase * 29 * 31 * 37 * 41 := by
    by_contra hle
    have hab : sbase * 29 * 31 * 37 * 41 ≤ 2 * base * 28 * 30 * 36 * 40 := Nat.le_of_not_gt hle
    have ht1 : sigmaPE p1 a1 * 28 < p1 ^ a1 * 29 := sigmaPE_mul_sub_lt_of_le (b := 29) (by decide) hp1_29 a1
    have ht2 : sigmaPE p2 a2 * 30 < p2 ^ a2 * 31 := sigmaPE_mul_sub_lt_of_le (b := 31) (by decide) hp2_31 a2
    have ht3 : sigmaPE p3 a3 * 36 < p3 ^ a3 * 37 := sigmaPE_mul_sub_lt_of_le (b := 37) (by decide) hp3_37 a3
    have ht4 : sigmaPE p4 a4 * 40 < p4 ^ a4 * 41 := sigmaPE_mul_sub_lt_of_le (b := 41) (by decide) hp4_41 a4
    have h1234 : (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * (28 * 30 * 36 * 40) <
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (29 * 31 * 37 * 41) := by
      have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt ht1 ht2) ht3) ht4
      calc (sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * (28 * 30 * 36 * 40)
          = (((sigmaPE p1 a1 * 28) * (sigmaPE p2 a2 * 30)) * (sigmaPE p3 a3 * 36)) * (sigmaPE p4 a4 * 40) := by ring
        _ < (((p1 ^ a1 * 29) * (p2 ^ a2 * 31)) * (p3 ^ a3 * 37)) * (p4 ^ a4 * 41) := hm
        _ = (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (29 * 31 * 37 * 41) := by ring
    have h5 : (sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * (28 * 30 * 36 * 40) <
        (2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * (28 * 30 * 36 * 40) := by
      calc (sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * (28 * 30 * 36 * 40)
          = sbase * ((sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) * (28 * 30 * 36 * 40)) := by ring
        _ < sbase * ((p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (29 * 31 * 37 * 41)) := Nat.mul_lt_mul_of_pos_left h1234 (by omega)
        _ = (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (sbase * 29 * 31 * 37 * 41) := by ring
        _ ≤ (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * (2 * base * 28 * 30 * 36 * 40) := Nat.mul_le_mul_left _ hab
        _ = (2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) * (28 * 30 * 36 * 40) := by ring
    have hcontra := Nat.lt_of_mul_lt_mul_right h5
    have hAb' : 2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) < sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
      rw [← hn_eq, ← hsig_eq]; exact hAb_div
    omega
  rw [if_neg (by omega)] at hok_triple
  have hgc_false : (!(Nat.gcd base sbase == 1 || Nat.gcd base sbase == 3 || Nat.gcd base sbase == 7)) = false := by
    rcases hgcd_base with h | h | h <;> simp [h]
  rw [if_neg (by rw [hgc_false]; decide)] at hok_triple
  change checkP1List base sbase primesPool = true at hok_triple
  have hn_lt_b : base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT := by rw [← hn_eq]; exact hn_lt
  have hAb_b : 2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) < sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hDel_b : let d := sbase * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 - 2 * (base * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
      d = 2 ∨ d = 5 ∨ d = 6 ∨ d = 14 ∨ d = 15 := by
    dsimp only; rw [← hn_eq, ← hsig_eq]; exact hDel
  have hp1_mem : p1 ∈ primesPool := mem_primesPool_of_prime hp1_p hp1_odd hp1_29 (by omega)
  have hp2_mem : p2 ∈ primesPool := mem_primesPool_of_prime hp2_p hp2_odd (by omega) (by omega)
  have hp3_mem : p3 ∈ primesPool ∨ ∀ q ∈ primesPool, q < p3 := by
    by_cases hle : p3 ≤ 7562
    · have hle' : p3 ≤ 7561 := by rcases hp3_odd with ⟨k, hk⟩; omega
      exact Or.inl (mem_primesPool_of_prime hp3_p hp3_odd (by omega) hle')
    · exact Or.inr (fun q hq => lt_of_le_of_lt (primesPool_le7562 q hq) (by omega))
  exact checkP1List_sound hsbase_gt15 hp1_lt72 hp2_lt139 (by omega) hp12 hp23 hp34 ha1_pos ha2_pos ha3_pos ha4_pos
    hn_lt_b hAb_b hDel_b hPrim_a1 hPrim_a2 hPrim_a3 hgcd5 hgcd6 hndvd_p1 hndvd_p2 hndvd_p3
    primesPool primesPool_pw (fun q hq => by have := primesPool_ge29 q hq; omega)
    hp1_mem hp2_mem hp3_mem hok_triple

end Erdos470Box3Sq29H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H3_R1_H3_R1.H1 :=
  Erdos470Box3Sq29H1.h1_proof
