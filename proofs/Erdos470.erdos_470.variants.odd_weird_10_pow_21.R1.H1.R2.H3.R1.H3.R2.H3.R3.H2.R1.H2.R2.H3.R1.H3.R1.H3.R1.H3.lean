import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H3.R1.H3.R1.H3:
-- hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H3.R1.H3.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction by @AndrewRegnier
-- (canonical main 2fd2ffae6bdde08239bc1a3d168402cb6f00dd35, blob b3fb8b71b47a5ed7633e909a41cd4ce0cca61621);
-- reuses Math Neon 3's verified cutoff-693 / cutoff-104955 interval-lifting and finite last-prime framework.

/-!
# Box Closure for `[(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1427, 1, false)]` + 3 Primes ≥ 1429 (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H3_R1.H3`:
`closes [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true), (1427, 1, false)] 1429 3 (10 ^ 21)`.

## Proof outline
1. **Exact prefix & first-tail bounds (`e₁₄₂₇ ∈ {1, 2}`, `a₁ ∈ {1, 2}`, `p₁ ∈ primes23`):**
   Base `M(e) = 1155 · 1427^e`, `σ(M(e)) = 2304 · σ(1427^e)` has ratio strictly below
   `(2304/1155) · (1427/1426) = 547968/274505`, forcing `1429 ≤ p₁ < 1579`, hence `p₁` lies in the
   `23` primes `primes23` in `[1429, 1571]`. From `p₁ ≥ 1429, p₂ ≥ 1431, p₃ ≥ 1433` and `n < 10^21`:
   `1155 · 1427³ · 1429 · 1431 · 1433 ≥ 10^21` forces `e₁₄₂₇ ≤ 2`, and the same product bound leaves
   only `3` exponent pairs `(e₁₄₂₇, a₁) ∈ {(1, 1), (1, 2), (2, 1)}`.
2. **Exact interval-list coverage at `d₁ = M · p₁^{a₁}` & unconditional 2-prime lifting (`Δ ≤ 5438`):**
   For each `p₁ ∈ primes23`, the `48`-divisor subset `sub48 p₁ = divs(1155) · {1, 1427, p₁}` is
   certified via exact merged interval lists (`≤ 23` intervals) to satisfy `Covered (sub48 p₁) 5439 5`,
   and extends step-by-step across the remaining proper divisors of `d₁` (`∑ A₁ ≥ 2,349,000,000`,
   `3 · d₁ ≤ 4 · ∑ A₁`). Two multiplicative lifts (`p₂ ≤ 651,609`, `p₃ ≤ 296,703,164`) plus
   `covered_add_rest` yield `Covered n.properDivisors 5439 5`, forcing `Δ = σ(n) - 2n ≤ 5438`.
3. **Modular congruence `Δ ≡ 6 (mod 12)` (and `Δ ≡ 42 (mod 84)` at `e₁₄₂₇ = 1`):**
   Since `4 ∣ 2304 ∣ σ(n)`, `3 ∣ 2304 ∣ σ(n)`, `3 ∣ n`, and `n` is odd, `Δ % 12 = 6`. At `e₁₄₂₇ = 1`,
   `7 ∣ σ(1427) = 1428 ∣ σ(n)` and `7 ∣ n` further give `Δ % 84 = 42`. Comparing against `sub48 p₁`
   eliminates `22` of `23` primes at `e₁₄₂₇ = 1` (leaving only `(1, 1493, 4074)`) and `12` of `23`
   primes at `e₁₄₂₇ = 2`, leaving only `13` concrete `(e₁₄₂₇, a₁, p₁, Δ)` tuples.
4. **Finite 2-prime closure (`822` linear steps + `68` high-exponent steps, `0` hits):**
   For `a₂ = a₃ = 1`, all `13` tuples close directly via exact `(2d₁ - s₁)p₂ - s₁ ∤ s₁(p₂ + 1) - Δ`
   sweeps until `(2d₁ - s₁)p₂(p₂ + 2) ≥ s₁(2p₂ + 3)`. For `a₂ ≥ 2 ∨ a₃ ≥ 2`, `12` of `13` tuples
   exceed `10^21` immediately, and the sole remaining tuple `(1, 1, 1493, 4074)` closes over odd
   `1495 ≤ p₂ ≤ 1629` via the unique-`p₃` leaf bound.
-/

namespace Erdos470Cutoff1429H3

private def BOUND : ℕ := 10 ^ 21

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = sigmaPE p e * p + 1 := by
  induction e with
  | zero => simp [sigmaPE]; ring
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = (sigmaPE p e + p ^ (e + 1)) * p + 1
    rw [ih]; ring

private lemma sigmaPE_mul_sub {p : ℕ} (hp : 1 < p) (e : ℕ) :
    (p - 1) * sigmaPE p e + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    rw [sigmaPE]
    have hmul : (p - 1) * p ^ (e + 1) + p ^ (e + 1) = p ^ (e + 2) := by
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (Nat.le_of_lt hp)
      calc
        (p - 1) * p ^ (e + 1) + p ^ (e + 1) = (p - 1 + 1) * p ^ (e + 1) := by ring
        _ = p * p ^ (e + 1) := by rw [hp1]
        _ = p ^ (e + 2) := by rw [← pow_succ']
    calc
      (p - 1) * (sigmaPE p e + p ^ (e + 1)) + 1
          = ((p - 1) * sigmaPE p e + 1) + (p - 1) * p ^ (e + 1) := by ring
      _ = p ^ (e + 1) + (p - 1) * p ^ (e + 1) := by rw [ih]
      _ = (p - 1) * p ^ (e + 1) + p ^ (e + 1) := by ring
      _ = p ^ (e + 2) := hmul

private lemma sigmaPE_lt_ratio {p q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) (e : ℕ) :
    (q - 1) * sigmaPE p e < q * p ^ e := by
  have hp1 : 1 < p := by omega
  have hsub : (p - 1) * sigmaPE p e < p * p ^ e := by
    have h := sigmaPE_mul_sub hp1 e; rw [pow_succ'] at h; omega
  have hle : (q - 1) * p ≤ (p - 1) * q := by
    have hq0 : 1 ≤ q := by omega
    have hp0 : 1 ≤ p := by omega
    zify [hq0, hp0]; nlinarith
  have h1 : (q - 1) * p * sigmaPE p e ≤ (p - 1) * q * sigmaPE p e :=
    Nat.mul_le_mul_right (sigmaPE p e) hle
  have h2 : (p - 1) * q * sigmaPE p e < q * (p * p ^ e) := by
    calc (p - 1) * q * sigmaPE p e = q * ((p - 1) * sigmaPE p e) := by ring
      _ < q * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left hsub (by omega)
  have h3 : p * ((q - 1) * sigmaPE p e) < p * (q * p ^ e) := by
    calc p * ((q - 1) * sigmaPE p e) = (q - 1) * p * sigmaPE p e := by ring
      _ < q * (p * p ^ e) := lt_of_le_of_lt h1 h2
      _ = p * (q * p ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left h3

private lemma coprime_list_prod_right {a : ℕ} :
    ∀ {L : List ℕ}, (∀ b ∈ L, a.Coprime b) → a.Coprime L.prod
  | [], _ => Nat.coprime_one_right a
  | b :: rest, h => by
    rw [List.prod_cons]
    exact (h b (List.mem_cons_self ..)).mul_right
      (coprime_list_prod_right (fun c hc => h c (List.mem_cons_of_mem _ hc)))

private lemma sum_divisors_pair_list :
    ∀ (L : List (ℕ × ℕ)), (∀ x ∈ L, x.1.Prime) → L.Pairwise (fun x y => x.1 ≠ y.1) →
      ∑ d ∈ (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod.divisors, d =
        (L.map fun x : ℕ × ℕ => sigmaPE x.1 x.2).prod
  | [], _, _ => by simp
  | x :: rest, hP, hpw => by
    rw [List.pairwise_cons] at hpw
    have hxP : x.1.Prime := hP x (List.mem_cons_self ..)
    have hrestP : ∀ y ∈ rest, y.1.Prime := fun y hy => hP y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (rest.map fun y => y.1 ^ y.2).prod := by
      apply Nat.Coprime.pow_left; apply coprime_list_prod_right
      intro z hz; rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
      apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes hxP (hrestP y hy)).mpr (hpw.1 y hy)
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      hcop.sum_divisors_mul, sum_divisors_prime_pow_eq_sigmaPE hxP,
      sum_divisors_pair_list rest hrestP hpw.2]

private lemma sum_divisors_lt_two_mul_of_deficient {d : ℕ} (hd : 0 < d) (hdef : d.Deficient) :
    ∑ m ∈ d.divisors, m < 2 * d := by
  have hsplit : ∑ m ∈ d.divisors, m = (∑ m ∈ d.properDivisors, m) + d := by
    rw [← Nat.insert_self_properDivisors hd.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    exact add_comm _ _
  have hlt : ∑ m ∈ d.properDivisors, m < d := hdef
  omega

private lemma abundancy_contradiction_3 {d0 s0 P p1 a1 p2 a2 p3 a3 : ℕ}
    (hP2 : 2 ≤ P) (hp1 : P ≤ p1) (hp2 : p1 + 2 ≤ p2) (hp3 : p2 + 2 ≤ p3)
    (hp1P : p1.Prime) (hp2P : p2.Prime) (hp3P : p3.Prime)
    (hab : 2 * (d0 * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3))) <
      s0 * (sigmaPE p1 a1 * (sigmaPE p2 a2 * sigmaPE p3 a3)))
    (hle : s0 * P * (P + 2) * (P + 4) ≤ 2 * d0 * (P - 1) * (P + 1) * (P + 3)) :
    False := by
  have h1 := sigmaPE_lt_ratio (p := p1) (q := P) hP2 hp1 a1
  have h2 := sigmaPE_lt_ratio (p := p2) (q := P + 2) (by omega) (by omega) a2
  have h3 := sigmaPE_lt_ratio (p := p3) (q := P + 4) (by omega) (by omega) a3
  have hmul : (P - 1) * (P + 1) * (P + 3) * (sigmaPE p1 a1 * (sigmaPE p2 a2 * sigmaPE p3 a3)) <
      P * (P + 2) * (P + 4) * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3)) := by
    have ha : (P - 1) * sigmaPE p1 a1 * ((P + 1) * sigmaPE p2 a2) <
        (P * p1 ^ a1) * ((P + 2) * p2 ^ a2) :=
      Nat.mul_lt_mul'' h1 h2
    have hb : ((P - 1) * sigmaPE p1 a1 * ((P + 1) * sigmaPE p2 a2)) * ((P + 3) * sigmaPE p3 a3) <
        ((P * p1 ^ a1) * ((P + 2) * p2 ^ a2)) * ((P + 4) * p3 ^ a3) :=
      Nat.mul_lt_mul'' ha h3
    calc (P - 1) * (P + 1) * (P + 3) * (sigmaPE p1 a1 * (sigmaPE p2 a2 * sigmaPE p3 a3))
        = (P - 1) * sigmaPE p1 a1 * ((P + 1) * sigmaPE p2 a2) * ((P + 3) * sigmaPE p3 a3) := by ring
      _ < (P * p1 ^ a1) * ((P + 2) * p2 ^ a2) * ((P + 4) * p3 ^ a3) := hb
      _ = P * (P + 2) * (P + 4) * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3)) := by ring
  have hs0 : 0 < s0 := by
    by_contra h0; have hs00 : s0 = 0 := by omega
    rw [hs00, zero_mul] at hab; exact Nat.not_lt_zero _ hab
  have hpos : 0 < (P - 1) * (P + 1) * (P + 3) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hlt1 : 2 * d0 * (P - 1) * (P + 1) * (P + 3) * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3)) <
      s0 * ((P - 1) * (P + 1) * (P + 3) * (sigmaPE p1 a1 * (sigmaPE p2 a2 * sigmaPE p3 a3))) := by
    have := Nat.mul_lt_mul_of_pos_left hab hpos
    calc 2 * d0 * (P - 1) * (P + 1) * (P + 3) * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3))
        = (P - 1) * (P + 1) * (P + 3) * (2 * (d0 * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3)))) := by ring
      _ < (P - 1) * (P + 1) * (P + 3) * (s0 * (sigmaPE p1 a1 * (sigmaPE p2 a2 * sigmaPE p3 a3))) := this
      _ = s0 * ((P - 1) * (P + 1) * (P + 3) * (sigmaPE p1 a1 * (sigmaPE p2 a2 * sigmaPE p3 a3))) := by ring
  have hlt2 : 2 * d0 * (P - 1) * (P + 1) * (P + 3) * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3)) <
      s0 * P * (P + 2) * (P + 4) * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3)) := by
    calc 2 * d0 * (P - 1) * (P + 1) * (P + 3) * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3))
        < s0 * ((P - 1) * (P + 1) * (P + 3) * (sigmaPE p1 a1 * (sigmaPE p2 a2 * sigmaPE p3 a3))) := hlt1
      _ < s0 * (P * (P + 2) * (P + 4) * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3))) := Nat.mul_lt_mul_of_pos_left hmul hs0
      _ = s0 * P * (P + 2) * (P + 4) * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3)) := by ring
  have hprod_pos : 0 < p1 ^ a1 * (p2 ^ a2 * p3 ^ a3) :=
    Nat.mul_pos (pow_pos hp1P.pos a1) (Nat.mul_pos (pow_pos hp2P.pos a2) (pow_pos hp3P.pos a3))
  have hcontra := Nat.lt_of_mul_lt_mul_right hlt2
  omega

private lemma abundancy_contradiction_2 {d0 s0 P p2 a2 p3 a3 : ℕ}
    (hP2 : 2 ≤ P) (hp2 : P ≤ p2) (hp3 : p2 + 2 ≤ p3)
    (_hp2P : p2.Prime) (_hp3P : p3.Prime)
    (hab : 2 * (d0 * (p2 ^ a2 * p3 ^ a3)) < s0 * (sigmaPE p2 a2 * sigmaPE p3 a3))
    (hle : s0 * P * (P + 2) ≤ 2 * d0 * (P - 1) * (P + 1)) :
    False := by
  have h2 := sigmaPE_lt_ratio (p := p2) (q := P) hP2 hp2 a2
  have h3 := sigmaPE_lt_ratio (p := p3) (q := P + 2) (by omega) (by omega) a3
  have hmul : (P - 1) * (P + 1) * (sigmaPE p2 a2 * sigmaPE p3 a3) <
      P * (P + 2) * (p2 ^ a2 * p3 ^ a3) := by
    have ha : (P - 1) * sigmaPE p2 a2 * ((P + 1) * sigmaPE p3 a3) <
        (P * p2 ^ a2) * ((P + 2) * p3 ^ a3) := Nat.mul_lt_mul'' h2 h3
    calc (P - 1) * (P + 1) * (sigmaPE p2 a2 * sigmaPE p3 a3)
        = (P - 1) * sigmaPE p2 a2 * ((P + 1) * sigmaPE p3 a3) := by ring
      _ < (P * p2 ^ a2) * ((P + 2) * p3 ^ a3) := ha
      _ = P * (P + 2) * (p2 ^ a2 * p3 ^ a3) := by ring
  have hs0 : 0 < s0 := by
    by_contra h0; have hs00 : s0 = 0 := by omega
    rw [hs00, zero_mul] at hab; exact Nat.not_lt_zero _ hab
  have hpos : 0 < (P - 1) * (P + 1) := Nat.mul_pos (by omega) (by omega)
  have hlt2 : 2 * d0 * (P - 1) * (P + 1) * (p2 ^ a2 * p3 ^ a3) <
      s0 * P * (P + 2) * (p2 ^ a2 * p3 ^ a3) := by
    have hlt1 := Nat.mul_lt_mul_of_pos_left hab hpos
    calc 2 * d0 * (P - 1) * (P + 1) * (p2 ^ a2 * p3 ^ a3)
        = (P - 1) * (P + 1) * (2 * (d0 * (p2 ^ a2 * p3 ^ a3))) := by ring
      _ < (P - 1) * (P + 1) * (s0 * (sigmaPE p2 a2 * sigmaPE p3 a3)) := hlt1
      _ = s0 * ((P - 1) * (P + 1) * (sigmaPE p2 a2 * sigmaPE p3 a3)) := by ring
      _ < s0 * (P * (P + 2) * (p2 ^ a2 * p3 ^ a3)) := Nat.mul_lt_mul_of_pos_left hmul hs0
      _ = s0 * P * (P + 2) * (p2 ^ a2 * p3 ^ a3) := by ring
  have hcontra := Nat.lt_of_mul_lt_mul_right hlt2
  omega

/- ### Section 1: Subset-Sum Coverage (`Covered A L G`) & Multiplicative Lifting -/

private def Covered (A : Finset ℕ) (L G : ℕ) : Prop :=
  2 * L ≤ ∑ a ∈ A, a ∧
  (∀ t, L ≤ t → t ≤ (∑ a ∈ A, a) - L → ∃ B ⊆ A, ∑ a ∈ B, a = t) ∧
  (∀ t, t + G ≤ ∑ a ∈ A, a → ∃ B ⊆ A, t ≤ ∑ a ∈ B, a ∧ ∑ a ∈ B, a ≤ t + G)

private lemma covered_insert {A : Finset ℕ} {L G x : ℕ}
    (hcov : Covered A L G) (hx : x ∉ A)
    (hLG : L + G ≤ ∑ a ∈ A, a) (hxle : x ≤ (∑ a ∈ A, a) - 2 * L + 1) :
    Covered (insert x A) L G := by
  set S := ∑ a ∈ A, a
  have hsum : ∑ a ∈ insert x A, a = S + x := by rw [Finset.sum_insert hx]; exact add_comm x S
  rcases hcov with ⟨h2L, hint, hgap⟩
  have hint' : ∀ t, L ≤ t → t ≤ S + x - L → ∃ B ⊆ insert x A, ∑ a ∈ B, a = t := by
    intro t ht1 ht2
    by_cases hts : t ≤ S - L
    · obtain ⟨B, hBA, hBsum⟩ := hint t ht1 hts
      exact ⟨B, Finset.Subset.trans hBA (Finset.subset_insert x A), hBsum⟩
    · obtain ⟨B, hBA, hBsum⟩ := hint (t - x) (by omega) (by omega)
      have hxB : x ∉ B := fun h => hx (hBA h)
      refine ⟨insert x B, Finset.insert_subset_insert x hBA, ?_⟩
      rw [Finset.sum_insert hxB, hBsum]; omega
  refine ⟨by rw [hsum]; omega, by rw [hsum]; exact hint', ?_⟩
  rw [hsum]; intro t htG
  by_cases ht1 : t + G ≤ S
  · obtain ⟨B, hBA, hlo, hhi⟩ := hgap t ht1
    exact ⟨B, Finset.Subset.trans hBA (Finset.subset_insert x A), hlo, hhi⟩
  · by_cases ht2 : t ≤ S + x - L
    · obtain ⟨B, hBsub, hBsum⟩ := hint' t (by omega) ht2
      exact ⟨B, hBsub, by omega, by omega⟩
    · set u := S + x - (t + G)
      obtain ⟨B, hBA, hlo, hhi⟩ := hgap u (by omega)
      have hBsub : B ⊆ insert x A := Finset.Subset.trans hBA (Finset.subset_insert x A)
      have hsdiff : ∑ a ∈ insert x A \ B, a + ∑ a ∈ B, a = S + x := by
        rw [← hsum]; exact Finset.sum_sdiff hBsub
      exact ⟨insert x A \ B, Finset.sdiff_subset, by omega, by omega⟩

private lemma covered_union_image_mul {A B : Finset ℕ} {L G p : ℕ}
    (hA : Covered A L G) (hB : Covered B L G)
    (hdisj : Disjoint A (B.image (p * ·))) (hp : 0 < p)
    (hLG : L + G ≤ ∑ a ∈ A, a) (hGp : (G + 1) * p ≤ (∑ a ∈ A, a) - 2 * L + 1) :
    Covered (A ∪ B.image (p * ·)) L G := by
  set SA := ∑ a ∈ A, a
  set SB := ∑ b ∈ B, b
  have hinj : Function.Injective (p * ·) := fun x y hxy => Nat.eq_of_mul_eq_mul_left hp hxy
  have hsum_img : ∑ y ∈ B.image (p * ·), y = p * SB := by
    rw [Finset.sum_image (fun x _ y _ h => hinj h), ← Finset.mul_sum]
  have hsumC : ∑ c ∈ A ∪ B.image (p * ·), c = SA + p * SB := by
    rw [Finset.sum_union hdisj, hsum_img]
  rcases hA with ⟨hA2L, hAint, hAgap⟩
  rcases hB with ⟨hB2L, _, hBgap⟩
  have hint' : ∀ t, L ≤ t → t ≤ SA + p * SB - L →
      ∃ C ⊆ A ∪ B.image (p * ·), ∑ c ∈ C, c = t := by
    intro t ht1 ht2
    by_cases hts : t ≤ SA - L
    · obtain ⟨A', hA'sub, hA'sum⟩ := hAint t ht1 hts
      exact ⟨A', Finset.Subset.trans hA'sub Finset.subset_union_left, hA'sum⟩
    · set rem := t - (SA - L)
      set lo := (rem + p - 1) / p
      have hmod : p * lo + (rem + p - 1) % p = rem + p - 1 := Nat.div_add_mod (rem + p - 1) p
      have hlt : (rem + p - 1) % p < p := Nat.mod_lt _ hp
      have hlo_ge : rem ≤ p * lo := by omega
      have hlo_le : p * lo ≤ rem + p - 1 := by omega
      have hrem_le : rem ≤ p * SB := by omega
      have hlo_SB : lo ≤ SB := by
        have hpsb : p * (SB + 1) = p * SB + p := by ring
        have h2 : lo < SB + 1 := Nat.div_lt_of_lt_mul (by omega)
        omega
      have hpick : ∃ B' ⊆ B, rem ≤ p * (∑ b ∈ B', b) ∧ p * (∑ b ∈ B', b) ≤ t - L := by
        have hrem_eq : rem + (SA - L) = t := by omega
        by_cases hloG : lo + G ≤ SB
        · obtain ⟨B', hB'sub, hblo, hbhi⟩ := hBgap lo hloG
          refine ⟨B', hB'sub, le_trans hlo_ge (Nat.mul_le_mul_left p hblo), ?_⟩
          have h1 : p * (∑ b ∈ B', b) ≤ p * (lo + G) := Nat.mul_le_mul_left p hbhi
          have h2 : p * (lo + G) = p * lo + G * p := by ring
          have h3 : (G + 1) * p = G * p + p := by ring
          omega
        · refine ⟨B, Finset.Subset.refl B, hrem_le, ?_⟩
          have h1 : p * SB ≤ p * (lo + G - 1) := Nat.mul_le_mul_left p (by omega)
          have h2 : p * (lo + G - 1) + p = p * lo + G * p := by
            calc
              p * (lo + G - 1) + p = p * ((lo + G - 1) + 1) := by ring
              _ = p * (lo + G) := by rw [Nat.sub_add_cancel (by omega)]
              _ = p * lo + G * p := by ring
          have h3 : (G + 1) * p = G * p + p := by ring
          change p * SB ≤ t - L; omega
      obtain ⟨B', hB'sub, hb1, hb2⟩ := hpick
      set b := ∑ x ∈ B', x
      obtain ⟨A', hA'sub, hA'sum⟩ := hAint (t - p * b) (by omega) (by omega)
      have hdisj' : Disjoint A' (B'.image (p * ·)) :=
        Disjoint.mono hA'sub (Finset.image_subset_image hB'sub) hdisj
      refine ⟨A' ∪ B'.image (p * ·),
        Finset.union_subset_union hA'sub (Finset.image_subset_image hB'sub), ?_⟩
      rw [Finset.sum_union hdisj', Finset.sum_image (fun x _ y _ h => hinj h),
        ← Finset.mul_sum, hA'sum]
      change (t - p * b) + p * b = t; omega
  refine ⟨by rw [hsumC]; omega, by rw [hsumC]; exact hint', ?_⟩
  rw [hsumC]; intro t htG
  by_cases ht1 : t + G ≤ SA
  · obtain ⟨A', hA'sub, hlo, hhi⟩ := hAgap t ht1
    exact ⟨A', Finset.Subset.trans hA'sub Finset.subset_union_left, hlo, hhi⟩
  · by_cases ht2 : t ≤ SA + p * SB - L
    · obtain ⟨C, hCsub, hCsum⟩ := hint' t (by omega) ht2
      exact ⟨C, hCsub, by omega, by omega⟩
    · set u := SA + p * SB - (t + G)
      obtain ⟨A', hA'sub, hlo, hhi⟩ := hAgap u (by omega)
      have hA'C : A' ⊆ A ∪ B.image (p * ·) := Finset.Subset.trans hA'sub Finset.subset_union_left
      have hsdiff : ∑ c ∈ (A ∪ B.image (p * ·)) \ A', c + ∑ c ∈ A', c = SA + p * SB := by
        rw [← hsumC]; exact Finset.sum_sdiff hA'C
      exact ⟨(A ∪ B.image (p * ·)) \ A', Finset.sdiff_subset, by omega, by omega⟩

private def mulPowSet (A : Finset ℕ) (p : ℕ) : ℕ → Finset ℕ
  | 0 => A
  | e + 1 => A ∪ (mulPowSet A p e).image (p * ·)

private lemma mulPowSet_props {A : Finset ℕ} {d p L G : ℕ}
    (hAdvd : ∀ a ∈ A, a ∣ d) (hAlt : ∀ a ∈ A, a < d)
    (hcop : Nat.Coprime d p) (hp : p.Prime)
    (hA : Covered A L G) (hLG : L + G ≤ ∑ a ∈ A, a)
    (hGp : (G + 1) * p ≤ (∑ a ∈ A, a) - 2 * L + 1) (e : ℕ) :
    (∀ x ∈ mulPowSet A p e, x ∣ d * p ^ e ∧ x < d * p ^ e) ∧
    (∑ x ∈ mulPowSet A p e, x = (∑ a ∈ A, a) * sigmaPE p e) ∧
    Covered (mulPowSet A p e) L G := by
  have hp_pos : 0 < p := hp.pos
  have hnotdvd : ∀ a ∈ A, ¬ p ∣ a := by
    intro a ha hpa
    have h1 : p ∣ Nat.gcd d p := Nat.dvd_gcd (dvd_trans hpa (hAdvd a ha)) (dvd_refl p)
    rw [hcop.gcd_eq_one] at h1; exact hp.ne_one (Nat.dvd_one.mp h1)
  induction e with
  | zero =>
    simp only [mulPowSet, pow_zero, mul_one, sigmaPE]
    exact ⟨fun a ha => ⟨hAdvd a ha, hAlt a ha⟩, trivial, hA⟩
  | succ e ih =>
    rcases ih with ⟨ih_dvd, ih_sum, ih_cov⟩
    have hdisj : Disjoint A ((mulPowSet A p e).image (p * ·)) := by
      rw [Finset.disjoint_left]; intro x hxA hxImg
      rcases Finset.mem_image.mp hxImg with ⟨y, _, rfl⟩
      exact hnotdvd (p * y) hxA ⟨y, rfl⟩
    have hinj : Function.Injective (p * ·) := fun x y hxy => Nat.eq_of_mul_eq_mul_left hp_pos hxy
    have hsum : ∑ x ∈ mulPowSet A p (e + 1), x = (∑ a ∈ A, a) * sigmaPE p (e + 1) := by
      rw [mulPowSet, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => hinj h),
        ← Finset.mul_sum, ih_sum, sigmaPE_succ_eq]; ring
    have hdvd : ∀ x ∈ mulPowSet A p (e + 1), x ∣ d * p ^ (e + 1) ∧ x < d * p ^ (e + 1) := by
      intro x hx; rw [mulPowSet, Finset.mem_union] at hx
      rcases hx with hxA | hxImg
      · exact ⟨dvd_mul_of_dvd_left (hAdvd x hxA) _,
          lt_of_lt_of_le (hAlt x hxA) (Nat.le_mul_of_pos_right d (Nat.one_le_pow _ _ hp_pos))⟩
      · rcases Finset.mem_image.mp hxImg with ⟨y, hy, rfl⟩
        have hy' := ih_dvd y hy
        rw [show d * p ^ (e + 1) = p * (d * p ^ e) by rw [pow_succ]; ring]
        exact ⟨Nat.mul_dvd_mul_left p hy'.1, Nat.mul_lt_mul_of_pos_left hy'.2 hp_pos⟩
    exact ⟨hdvd, hsum, covered_union_image_mul hA ih_cov hdisj hp_pos hLG hGp⟩

private lemma covered_add_rest {A S : Finset ℕ} {n : ℕ}
    (hAS : A ⊆ S) (hA : Covered A 5439 5)
    (hLG : 5444 ≤ ∑ a ∈ A, a) (hS : ∀ r ∈ S, 3 * r ≤ n)
    (hsum : 3 * n ≤ 4 * ∑ a ∈ A, a) (hn : 2355256365 ≤ n) :
    Covered S 5439 5 := by
  have haux : ∀ R : Finset ℕ, Disjoint A R → (∀ r ∈ R, 3 * r ≤ n) → Covered (A ∪ R) 5439 5 := by
    intro R
    induction R using Finset.induction_on with
    | empty => intro _ _; simpa using hA
    | @insert r R hr ih =>
      intro hdisj hR
      have hdisj' : Disjoint A R := Disjoint.mono_right (Finset.subset_insert r R) hdisj
      have hcovR := ih hdisj' (fun x hx => hR x (Finset.mem_insert_of_mem hx))
      have hr_not : r ∉ A ∪ R := by
        rw [Finset.mem_union]; push Not
        exact ⟨fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self r R), hr⟩
      have hsum_le : ∑ a ∈ A, a ≤ ∑ a ∈ A ∪ R, a := Finset.sum_le_sum_of_subset Finset.subset_union_left
      have hr3 : 3 * r ≤ n := hR r (Finset.mem_insert_self r R)
      have heq : A ∪ insert r R = insert r (A ∪ R) := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [heq]
      exact covered_insert hcovR hr_not (le_trans hLG hsum_le) (by omega)
  rw [← Finset.union_sdiff_of_subset hAS]
  exact haux (S \ A) disjoint_sdiff_self_right (fun r hr => hS r (Finset.sdiff_subset hr))

/- ### Section 2: Exact Merged Interval-List Coverage (`sub48 p1` & `d1` Extension) -/

private def IvsOk (A : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ k, iv.1 ≤ k → k ≤ iv.2 → ∃ B ⊆ A, ∑ x ∈ B, x = k

private def mergePairIvsFuel : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
      if x.1 ≤ y.1 then x :: mergePairIvsFuel k xs (y :: ys)
      else y :: mergePairIvsFuel k (x :: xs) ys

private lemma mem_mergePairIvsFuel (z : ℕ × ℕ) :
    ∀ k xs ys, z ∈ mergePairIvsFuel k xs ys → z ∈ xs ∨ z ∈ ys
  | 0, xs, ys, h => by simpa [mergePairIvsFuel] using h
  | _ + 1, [], ys, h => Or.inr (by simpa [mergePairIvsFuel] using h)
  | _ + 1, x :: xs, [], h => Or.inl (by simpa [mergePairIvsFuel] using h)
  | k + 1, x :: xs, y :: ys, h => by
      simp only [mergePairIvsFuel] at h
      split_ifs at h with hle
      · rcases List.mem_cons.mp h with rfl | hr
        · exact Or.inl (List.mem_cons_self ..)
        · rcases mem_mergePairIvsFuel z k xs (y :: ys) hr with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem x h1)
          · exact Or.inr h2
      · rcases List.mem_cons.mp h with rfl | hr
        · exact Or.inr (List.mem_cons_self ..)
        · rcases mem_mergePairIvsFuel z k (x :: xs) ys hr with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem y h2)

private def mergeSortedAux (cur : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [cur]
  | b :: rest =>
      if cur.1 ≤ b.1 && b.1 ≤ cur.2 + 1 then
        mergeSortedAux (cur.1, max cur.2 b.2) rest
      else
        cur :: mergeSortedAux b rest

private def mergeSorted : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | a :: rest => mergeSortedAux a rest

private lemma IvsOk_mergeSortedAux {A : Finset ℕ} :
    ∀ (ivs : List (ℕ × ℕ)) (cur : ℕ × ℕ),
      (∀ k, cur.1 ≤ k → k ≤ cur.2 → ∃ B ⊆ A, ∑ x ∈ B, x = k) →
      IvsOk A ivs → IvsOk A (mergeSortedAux cur ivs)
  | [], cur, hcur, _ => by
      intro iv hiv k hk1 hk2
      simp only [mergeSortedAux, List.mem_singleton] at hiv; subst hiv
      exact hcur k hk1 hk2
  | b :: rest, cur, hcur, h => by
      simp only [mergeSortedAux]
      split_ifs with hm
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
        apply IvsOk_mergeSortedAux rest (cur.1, max cur.2 b.2)
        · intro k hk1 hk2
          by_cases hka : k ≤ cur.2
          · exact hcur k hk1 hka
          · exact h b (by simp) k (by omega) (by omega)
        · exact fun u hu => h u (List.mem_cons_of_mem b hu)
      · intro iv hiv k hk1 hk2
        simp only [List.mem_cons] at hiv
        rcases hiv with rfl | htail
        · exact hcur k hk1 hk2
        · exact IvsOk_mergeSortedAux rest b (h b (by simp))
            (fun u hu => h u (List.mem_cons_of_mem b hu)) iv htail k hk1 hk2

private lemma IvsOk_mergeSorted {A : Finset ℕ} :
    ∀ (ivs : List (ℕ × ℕ)), IvsOk A ivs → IvsOk A (mergeSorted ivs)
  | [], h => h
  | a :: rest, h =>
      IvsOk_mergeSortedAux rest a (h a (by simp)) (fun u hu => h u (List.mem_cons_of_mem a hu))

private def buildIvsAux (ivs : List (ℕ × ℕ)) : List ℕ → List (ℕ × ℕ)
  | [] => ivs
  | v :: rest =>
      let shifted := ivs.map fun (a, b) => (a + v, b + v)
      let ivs' := mergeSorted (mergePairIvsFuel (ivs.length + shifted.length + 1) ivs shifted)
      buildIvsAux ivs' rest

private def buildIvs (l : List ℕ) : List (ℕ × ℕ) := buildIvsAux [(0, 0)] l

private lemma buildIvsAux_sound :
    ∀ (l : List ℕ) (A : Finset ℕ) (ivs : List (ℕ × ℕ)),
      l.Nodup → (∀ x ∈ l, x ∉ A) → IvsOk A ivs →
      IvsOk (A ∪ l.toFinset) (buildIvsAux ivs l)
  | [], A, ivs, _, _, hok => by simpa [buildIvsAux] using hok
  | v :: rest, A, ivs, hnd, hdisj, hok => by
      rw [List.nodup_cons] at hnd
      have hvA : v ∉ A := hdisj v (List.mem_cons_self ..)
      set shifted := ivs.map fun (a, b) => (a + v, b + v)
      have hok' : IvsOk (insert v A) (mergeSorted (mergePairIvsFuel (ivs.length + shifted.length + 1) ivs shifted)) := by
        apply IvsOk_mergeSorted
        intro iv hiv k hk1 hk2
        rcases mem_mergePairIvsFuel iv _ ivs shifted hiv with h1 | h2
        · obtain ⟨B, hBs, hBe⟩ := hok iv h1 k hk1 hk2
          exact ⟨B, Finset.Subset.trans hBs (Finset.subset_insert v A), hBe⟩
        · rcases List.mem_map.mp h2 with ⟨⟨a, b⟩, hab, rfl⟩
          dsimp only at hk1 hk2
          obtain ⟨B, hBs, hBe⟩ := hok (a, b) hab (k - v) (by omega) (by omega)
          have hvB : v ∉ B := fun hv => hvA (hBs hv)
          exact ⟨insert v B, Finset.insert_subset_insert v hBs, by rw [Finset.sum_insert hvB, hBe]; omega⟩
      have hdisj' : ∀ x ∈ rest, x ∉ insert v A := by
        intro x hx hmem; rw [Finset.mem_insert] at hmem
        rcases hmem with rfl | hxA
        · exact hnd.1 hx
        · exact hdisj x (List.mem_cons_of_mem v hx) hxA
      have hrec := buildIvsAux_sound rest (insert v A) _ hnd.2 hdisj' hok'
      have heq : A ∪ (v :: rest).toFinset = insert v A ∪ rest.toFinset := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]; tauto
      rw [heq]; exact hrec

private lemma buildIvs_sound {l : List ℕ} (hnd : l.Nodup) : IvsOk l.toFinset (buildIvs l) := by
  have h0 : IvsOk ∅ [(0, 0)] := by
    intro iv hiv k hk1 hk2
    simp only [List.mem_singleton] at hiv; subst hiv
    have hk0 : k = 0 := by omega
    exact ⟨∅, Finset.empty_subset _, by simp [hk0]⟩
  simpa [buildIvs] using buildIvsAux_sound l ∅ [(0, 0)] hnd (by simp) h0

private def ivsContains (ivs : List (ℕ × ℕ)) (k : ℕ) : Bool :=
  ivs.any fun iv => decide (iv.1 ≤ k) && decide (k ≤ iv.2)

private lemma ivsContains_sound {A : Finset ℕ} {ivs : List (ℕ × ℕ)} {k : ℕ}
    (hok : IvsOk A ivs) (hc : ivsContains ivs k = true) :
    ∃ B ⊆ A, ∑ x ∈ B, x = k := by
  simp only [ivsContains, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨iv, hiv, h1, h2⟩
  exact hok iv hiv k h1 h2

private def checkGapChain (G cur S : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (S ≤ cur)
  | iv :: rest =>
      decide (iv.1 ≤ cur + G + 1) && decide (iv.1 ≤ iv.2) && checkGapChain G iv.2 S rest

private lemma checkGapChain_sound {A : Finset ℕ} {G S : ℕ} :
    ∀ {ivs : List (ℕ × ℕ)} {cur : ℕ},
      IvsOk A ivs → checkGapChain G cur S ivs = true →
      ∀ t, cur < t → t + G ≤ S → ∃ B ⊆ A, t ≤ ∑ x ∈ B, x ∧ ∑ x ∈ B, x ≤ t + G
  | [], cur, _, hchk, t, hlt, hle => by
      simp only [checkGapChain, decide_eq_true_eq] at hchk; omega
  | iv :: rest, cur, hok, hchk, t, hlt, hle => by
      simp only [checkGapChain, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hgap, hord⟩, hrest⟩
      by_cases hta : t ≤ iv.1
      · obtain ⟨B, hBs, hBe⟩ := hok iv (by simp) iv.1 (le_refl _) hord
        exact ⟨B, hBs, by omega, by omega⟩
      · by_cases htb : t ≤ iv.2
        · obtain ⟨B, hBs, hBe⟩ := hok iv (by simp) t (by omega) htb
          exact ⟨B, hBs, by omega, by omega⟩
        · exact checkGapChain_sound (fun u hu => hok u (List.mem_cons_of_mem iv hu)) hrest t (by omega) hle

private def checkGap0 (G S : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | iv :: rest => decide (iv.1 = 0) && checkGapChain G iv.2 S rest

private lemma checkGap0_sound {A : Finset ℕ} {G S : ℕ} {ivs : List (ℕ × ℕ)}
    (hok : IvsOk A ivs) (hchk : checkGap0 G S ivs = true) :
    ∀ t, t + G ≤ S → ∃ B ⊆ A, t ≤ ∑ x ∈ B, x ∧ ∑ x ∈ B, x ≤ t + G := by
  cases ivs with
  | nil => simp [checkGap0] at hchk
  | cons iv rest =>
      simp only [checkGap0, Bool.and_eq_true, decide_eq_true_eq] at hchk
      intro t ht
      by_cases htb : t ≤ iv.2
      · obtain ⟨B, hBs, hBe⟩ := hok iv (by simp) t (by omega) htb
        exact ⟨B, hBs, by omega, by omega⟩
      · exact checkGapChain_sound (fun u hu => hok u (List.mem_cons_of_mem iv hu)) hchk.2 t (by omega) ht

private lemma sum_toFinset_of_nodup : ∀ {L : List ℕ}, L.Nodup → ∑ x ∈ L.toFinset, x = L.sum
  | [], _ => by simp
  | a :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1),
      List.sum_cons, sum_toFinset_of_nodup hnd.2]

private def checkInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && checkInc (b :: rest)

private lemma pairwise_lt_of_checkInc : ∀ {L : List ℕ}, checkInc L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [checkInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have htail := pairwise_lt_of_checkInc h.2
    have htail' := List.pairwise_cons.mp htail
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, htail⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact Nat.lt_trans h.1 (htail'.1 x hx')

private def mergeListFuel : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeListFuel k xs (y :: ys) else y :: mergeListFuel k (x :: xs) ys

private def mergeSortFuel : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, xs =>
    let n := xs.length / 2
    let l := mergeSortFuel fuel (xs.take n)
    let r := mergeSortFuel fuel (xs.drop n)
    mergeListFuel (l.length + r.length + 1) l r

private def sortList (xs : List ℕ) : List ℕ := mergeSortFuel 10 xs

private def checkStep (L cur : ℕ) : List ℕ → Bool
  | [] => true
  | v :: rest => decide (v + (2 * L - 1) ≤ cur) && checkStep L (cur + v) rest

private lemma covered_of_checkStep {A : Finset ℕ} {L G : ℕ} (hA : Covered A L G) (hLG : L + G ≤ ∑ a ∈ A, a) :
    ∀ {xs : List ℕ}, xs.Nodup → (∀ x ∈ xs, x ∉ A) →
      checkStep L (∑ a ∈ A, a) xs = true →
      Covered (A ∪ xs.toFinset) L G ∧ ∑ x ∈ A ∪ xs.toFinset, x = (∑ a ∈ A, a) + xs.sum
  | [], _, _, _ => by simp [hA]
  | v :: rest, hnd, hdisj, hchk => by
    rw [List.nodup_cons] at hnd
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hvA : v ∉ A := hdisj v (List.mem_cons_self ..)
    have hcov1 : Covered (insert v A) L G := covered_insert hA hvA hLG (by have := hA.1; omega)
    have hsum1 : ∑ a ∈ insert v A, a = (∑ a ∈ A, a) + v := by rw [Finset.sum_insert hvA]; exact add_comm _ _
    have hdisj' : ∀ x ∈ rest, x ∉ insert v A := by
      intro x hx hmem; rw [Finset.mem_insert] at hmem
      rcases hmem with rfl | hxA
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem v hx) hxA
    have hrec := covered_of_checkStep hcov1 (by omega) hnd.2 hdisj' (by rw [hsum1]; exact hchk.2)
    have heq : A ∪ (v :: rest).toFinset = insert v A ∪ rest.toFinset := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]; tauto
    rw [heq, List.sum_cons, hrec.2, hsum1]
    exact ⟨hrec.1, by omega⟩

private def divsOfList : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
    let ds := divsOfList rest
    (List.range (e + 1)).flatMap fun k => ds.map (p ^ k * ·)

/- ### Section 3: Exact `primes23`, `sub48` Interval Certificates & `d1` Cover -/

private def smallPrimes37 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

private def hasSmallFactor (m : ℕ) : Bool :=
  smallPrimes37.any fun d => decide (d < m) && decide (m % d = 0)

private lemma not_prime_of_hasSmallFactor {m : ℕ} (h : hasSmallFactor m = true) : ¬ m.Prime := by
  simp only [hasSmallFactor, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨d, hdmem, hdlt, hdmod⟩
  have hd2 : 2 ≤ d := by
    have hall : smallPrimes37.all (fun k => decide (2 ≤ k)) = true := by decide
    exact of_decide_eq_true ((List.all_eq_true.mp hall) d hdmem)
  intro hP
  rcases hP.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdmod) with h1 | hself
  · omega
  · omega

private def primes23 : List ℕ :=
  [1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489,
   1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571]

private lemma mem_primes23_of_prime {p : ℕ} (hpP : p.Prime) (hlo : 1429 ≤ p) (hhi : p < 1579) :
    p ∈ primes23 := by
  have hall : (List.range 150).all (fun i =>
      hasSmallFactor (1429 + i) || primes23.contains (1429 + i)) = true := by decide +kernel
  have h1 := (List.all_eq_true.mp hall) (p - 1429) (List.mem_range.mpr (by omega))
  rw [show 1429 + (p - 1429) = p by omega] at h1
  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h1
  rcases h1 with hcomp | hmem
  · exact False.elim (not_prime_of_hasSmallFactor hcomp hpP)
  · exact hmem

private def divs1155 : List ℕ := [1, 3, 5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155]

private def sub48 (p1 : ℕ) : List ℕ :=
  sortList (divs1155 ++ divs1155.map (1427 * ·) ++ divs1155.map (p1 * ·))

private def candDelta2 : List (ℕ × ℕ) :=
  [(1433, 4014), (1447, 4026), (1459, 4038), (1471, 4050), (1481, 4062),
   (1483, 4062), (1493, 4074), (1531, 4110), (1543, 4122), (1553, 4134), (1567, 4146)]

private def candDelta (e1427 p1 : ℕ) : Option ℕ :=
  if e1427 = 1 then
    if p1 = 1493 then some 4074 else none
  else
    (candDelta2.find? fun q => q.1 == p1).map Prod.snd

private def checkSub48 (p1 : ℕ) : Bool :=
  let s := sub48 p1
  let S := s.sum
  let ivs := buildIvs s
  checkInc s &&
  decide (10878 ≤ S) &&
  ivs.any (fun iv => decide (iv.1 ≤ 5439) && decide (S - 5439 ≤ iv.2)) &&
  checkGap0 5 S ivs &&
  (List.range 454).all (fun k =>
    let x := 12 * k + 6
    if x < 5439 then decide (candDelta 2 p1 = some x) || ivsContains ivs x else true) &&
  (List.range 65).all (fun k =>
    let x := 84 * k + 42
    if x < 5439 then decide (candDelta 1 p1 = some x) || ivsContains ivs x else true)

private lemma checkSub48_all : primes23.all checkSub48 = true := by decide +kernel

private lemma checkSub48_sound {p1 : ℕ} (hchk : checkSub48 p1 = true) :
    Covered (sub48 p1).toFinset 5439 5 ∧
    ∑ x ∈ (sub48 p1).toFinset, x = (sub48 p1).sum ∧
    (∀ Δ, Δ < 5439 → Δ % 12 = 6 → (¬ ∃ B ⊆ (sub48 p1).toFinset, ∑ x ∈ B, x = Δ) →
      candDelta 2 p1 = some Δ) ∧
    (∀ Δ, Δ < 5439 → Δ % 84 = 42 → (¬ ∃ B ⊆ (sub48 p1).toFinset, ∑ x ∈ B, x = Δ) →
      candDelta 1 p1 = some Δ) := by
  simp only [checkSub48, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hinc, hS⟩, hmid⟩, hgap⟩, hm12⟩, hm84⟩
  have hnd : (sub48 p1).Nodup := (pairwise_lt_of_checkInc hinc).imp (fun hlt => Nat.ne_of_lt hlt)
  have hsum : ∑ x ∈ (sub48 p1).toFinset, x = (sub48 p1).sum := sum_toFinset_of_nodup hnd
  have hok : IvsOk (sub48 p1).toFinset (buildIvs (sub48 p1)) := buildIvs_sound hnd
  refine ⟨⟨by rw [hsum]; omega, ?_, ?_⟩, hsum, ?_, ?_⟩
  · rw [hsum]; intro t ht1 ht2
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmid
    rcases hmid with ⟨iv, hiv, ha, hb⟩
    exact hok iv hiv t (le_trans ha ht1) (le_trans ht2 hb)
  · rw [hsum]; exact checkGap0_sound hok hgap
  · intro Δ hlt hmod hmiss
    have h1 := (List.all_eq_true.mp hm12) (Δ / 12) (List.mem_range.mpr (by omega))
    have hΔeq : 12 * (Δ / 12) + 6 = Δ := by omega
    simp only [hΔeq, hlt, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with hcd | hc
    · exact hcd
    · exact False.elim (hmiss (ivsContains_sound hok hc))
  · intro Δ hlt hmod hmiss
    have h1 := (List.all_eq_true.mp hm84) (Δ / 84) (List.mem_range.mpr (by omega))
    have hΔeq : 84 * (Δ / 84) + 42 = Δ := by omega
    simp only [hΔeq, hlt, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with hcd | hc
    · exact hcd
    · exact False.elim (hmiss (ivsContains_sound hok hc))

private def baseM (e : ℕ) : ℕ := 1155 * 1427 ^ e
private def baseS (e : ℕ) : ℕ := 2304 * sigmaPE 1427 e

private def checkD1Cover (e a1 p1 : ℕ) : Bool :=
  let d1 := baseM e * p1 ^ a1
  let s48 := sub48 p1
  let allD := divsOfList [(3, 1), (5, 1), (7, 1), (11, 1), (1427, e), (p1, a1)]
  let rest := sortList (allD.filter fun x => !s48.contains x && decide (x < d1))
  checkInc rest &&
  s48.all (fun x => decide (d1 % x = 0) && decide (x < d1)) &&
  rest.all (fun x => !s48.contains x && decide (d1 % x = 0) && decide (x < d1)) &&
  checkStep 5439 s48.sum rest &&
  decide (2349000000 ≤ s48.sum + rest.sum) &&
  decide (3 * d1 ≤ 4 * (s48.sum + rest.sum))

private lemma checkD1Cover_all :
    ([(1, 1), (1, 2), (2, 1)] : List (ℕ × ℕ)).all (fun ea =>
      primes23.all (fun p1 => checkD1Cover ea.1 ea.2 p1)) = true := by decide +kernel

private lemma checkD1Cover_sound {e a1 p1 : ℕ}
    (hsub : checkSub48 p1 = true) (hchk : checkD1Cover e a1 p1 = true) :
    ∃ A1 : Finset ℕ,
      (sub48 p1).toFinset ⊆ A1 ∧
      (∀ x ∈ A1, x ∣ baseM e * p1 ^ a1 ∧ x < baseM e * p1 ^ a1) ∧
      Covered A1 5439 5 ∧
      2349000000 ≤ ∑ x ∈ A1, x ∧
      3 * (baseM e * p1 ^ a1) ≤ 4 * ∑ x ∈ A1, x := by
  have hs := checkSub48_sound hsub
  simp only [checkD1Cover, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hinc_r, hs48_dvd⟩, hrest_dvd⟩, hstep⟩, hsum_ge⟩, hrat⟩
  set d1 := baseM e * p1 ^ a1
  set s48 := sub48 p1
  set rest := sortList ((divsOfList [(3, 1), (5, 1), (7, 1), (11, 1), (1427, e), (p1, a1)]).filter
    fun x => !s48.contains x && decide (x < d1))
  have hnd_r : rest.Nodup := (pairwise_lt_of_checkInc hinc_r).imp (fun hlt => Nat.ne_of_lt hlt)
  have hdisj : ∀ x ∈ rest, x ∉ s48.toFinset := by
    intro x hx hmem
    have h1 := hrest_dvd x hx
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
    exact h1.1.1 (List.mem_toFinset.mp hmem)
  have hLG : 5444 ≤ ∑ x ∈ s48.toFinset, x := by have := hs.1.1; omega
  have hcov := covered_of_checkStep hs.1 hLG hnd_r hdisj (by rw [hs.2.1]; exact hstep)
  refine ⟨s48.toFinset ∪ rest.toFinset, Finset.subset_union_left, ?_, hcov.1, ?_, ?_⟩
  · intro x hx; rw [Finset.mem_union] at hx
    rcases hx with h1 | h2
    · have hc := hs48_dvd x (List.mem_toFinset.mp h1)
      exact ⟨Nat.dvd_of_mod_eq_zero hc.1, hc.2⟩
    · have hc := hrest_dvd x (List.mem_toFinset.mp h2)
      exact ⟨Nat.dvd_of_mod_eq_zero hc.1.2, hc.2⟩
  · rw [hcov.2, hs.2.1]; exact hsum_ge
  · rw [hcov.2, hs.2.1]; exact hrat

/- ### Section 4: Direct Finite 2-Prime Closure (`822` Linear + `68` High-Exponent Steps) -/

private lemma linear_mono {d1 s1 p q : ℕ}
    (h1 : s1 * (2 * p + 3) ≤ (2 * d1 - s1) * p * (p + 2)) (hpq : p ≤ q) :
    s1 * (2 * q + 3) ≤ (2 * d1 - s1) * q * (q + 2) := by
  by_cases hp0 : p = 0
  · subst hp0; simp at h1; rw [h1]; simp
  · have hpos : 0 < p * (p + 2) := Nat.mul_pos (Nat.pos_of_ne_zero hp0) (by omega)
    have hcross : p * (p + 2) * (2 * q + 3) ≤ q * (q + 2) * (2 * p + 3) := by
      have hdiff : (q - p) * (2 * p * q + 3 * p + 3 * q + 6) + p * (p + 2) * (2 * q + 3) =
          q * (q + 2) * (2 * p + 3) := by zify [hpq]; ring
      omega
    have hmul : (p * (p + 2)) * (s1 * (2 * q + 3)) ≤ (p * (p + 2)) * ((2 * d1 - s1) * q * (q + 2)) := by
      calc (p * (p + 2)) * (s1 * (2 * q + 3))
          = s1 * (p * (p + 2) * (2 * q + 3)) := by ring
        _ ≤ s1 * (q * (q + 2) * (2 * p + 3)) := Nat.mul_le_mul_left s1 hcross
        _ = (q * (q + 2)) * (s1 * (2 * p + 3)) := by ring
        _ ≤ (q * (q + 2)) * ((2 * d1 - s1) * p * (p + 2)) := Nat.mul_le_mul_left _ h1
        _ = (p * (p + 2)) * ((2 * d1 - s1) * q * (q + 2)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hpos

private def checkLinearLoop (d1 s1 Δ : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p2 =>
      let D1 := 2 * d1 - s1
      if s1 * (2 * p2 + 3) ≤ D1 * p2 * (p2 + 2) then true
      else
        let den := D1 * p2 - s1
        if decide (den = 0) || decide ((s1 * (p2 + 1) - Δ) % den = 0) then false
        else checkLinearLoop d1 s1 Δ fuel (p2 + 2)

private lemma checkLinearLoop_sound {d1 s1 Δ p2 p3 : ℕ}
    (hs1_def : s1 < 2 * d1) (hΔ_pos : 0 < Δ) (hΔ_lt : Δ < s1)
    (hp2Odd : Odd p2) (hp3Odd : Odd p3) (hp23 : p2 < p3)
    (hdef2 : s1 * (p2 + 1) < 2 * (d1 * p2))
    (heq : s1 * ((p2 + 1) * (p3 + 1)) = 2 * (d1 * (p2 * p3)) + Δ) :
    ∀ fuel cur, Odd cur → cur ≤ p2 → checkLinearLoop d1 s1 Δ fuel cur = true → False
  | 0, _, _, _, hchk => by simp [checkLinearLoop] at hchk
  | fuel + 1, cur, hcurOdd, hle, hchk => by
      simp only [checkLinearLoop] at hchk
      set D1 := 2 * d1 - s1
      have hD1_eq : D1 + s1 = 2 * d1 := by omega
      have hD1_p2 : s1 < D1 * p2 := by
        have h1 : D1 * p2 + s1 * p2 = 2 * d1 * p2 := by
          calc D1 * p2 + s1 * p2 = (D1 + s1) * p2 := by ring
            _ = 2 * d1 * p2 := by rw [hD1_eq]
        have h2 : s1 * p2 + s1 < 2 * d1 * p2 := by linarith
        omega
      have hp3_ge : p2 + 2 ≤ p3 := by rcases hp2Odd with ⟨x, hx⟩; rcases hp3Odd with ⟨y, hy⟩; omega
      have hlin_eq : (D1 * p2 - s1) * p3 = s1 * (p2 + 1) - Δ := by
        have h1 : D1 * p2 * p3 + s1 * p2 * p3 = 2 * d1 * p2 * p3 := by
          calc D1 * p2 * p3 + s1 * p2 * p3 = (D1 + s1) * (p2 * p3) := by ring
            _ = 2 * d1 * p2 * p3 := by rw [hD1_eq]; ring
        have h2 : (D1 * p2 - s1) * p3 + s1 * p3 = D1 * p2 * p3 := by
          have : D1 * p2 - s1 + s1 = D1 * p2 := by omega
          calc (D1 * p2 - s1) * p3 + s1 * p3 = (D1 * p2 - s1 + s1) * p3 := by ring
            _ = D1 * p2 * p3 := by rw [this]
        have h3 : s1 * ((p2 + 1) * (p3 + 1)) = s1 * p2 * p3 + s1 * p3 + s1 * (p2 + 1) := by ring
        have h4 : 2 * (d1 * (p2 * p3)) = 2 * d1 * p2 * p3 := by ring
        have h5 : Δ ≤ s1 * (p2 + 1) := le_trans (Nat.le_of_lt hΔ_lt) (Nat.le_mul_of_pos_right s1 (by omega))
        omega
      by_cases hstop : s1 * (2 * cur + 3) ≤ D1 * cur * (cur + 2)
      · have hmono : s1 * (2 * p2 + 3) ≤ D1 * p2 * (p2 + 2) := linear_mono hstop hle
        have h1 : (D1 * p2 - s1) * (p2 + 2) ≤ (D1 * p2 - s1) * p3 := Nat.mul_le_mul_left _ hp3_ge
        have h2 : (D1 * p2 - s1) * (p2 + 2) + s1 * (p2 + 2) = D1 * p2 * (p2 + 2) := by
          have : D1 * p2 - s1 + s1 = D1 * p2 := by omega
          calc (D1 * p2 - s1) * (p2 + 2) + s1 * (p2 + 2) = (D1 * p2 - s1 + s1) * (p2 + 2) := by ring
            _ = D1 * p2 * (p2 + 2) := by rw [this]
        have h3 : s1 * (p2 + 1) + s1 * (p2 + 2) = s1 * (2 * p2 + 3) := by ring
        have h4 : s1 * (p2 + 1) - Δ < s1 * (p2 + 1) := by
          have : Δ ≤ s1 * (p2 + 1) := le_trans (Nat.le_of_lt hΔ_lt) (Nat.le_mul_of_pos_right s1 (by omega))
          omega
        omega
      · simp only [hstop, ↓reduceIte] at hchk
        cases hbad : (decide (D1 * cur - s1 = 0) || decide ((s1 * (cur + 1) - Δ) % (D1 * cur - s1) = 0))
        · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hchk
          by_cases hpeq : p2 = cur
          · subst hpeq
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hbad
            have hdvd : (D1 * p2 - s1) ∣ (s1 * (p2 + 1) - Δ) := ⟨p3, hlin_eq.symm⟩
            exact hbad.2 (Nat.mod_eq_zero_of_dvd hdvd)
          · have hcur2_le : cur + 2 ≤ p2 := by
              rcases hcurOdd with ⟨x, hx⟩; rcases hp2Odd with ⟨y, hy⟩; omega
            have hcur2_odd : Odd (cur + 2) := by rcases hcurOdd with ⟨x, hx⟩; exact ⟨x + 1, by omega⟩
            exact checkLinearLoop_sound hs1_def hΔ_pos hΔ_lt hp2Odd hp3Odd hp23 hdef2 heq fuel (cur + 2) hcur2_odd hcur2_le hchk
        · simp only [hbad, ↓reduceIte] at hchk; cases hchk

private lemma unique_q_of_b_ge2 {d2 s2 Δ q b : ℕ}
    (hdef : s2 < 2 * d2) (hs2_gt : Δ < s2) (hq2 : 2 ≤ q) (hb2 : 2 ≤ b)
    (heq : s2 * sigmaPE q b = 2 * (d2 * q ^ b) + Δ) :
    q = s2 / (2 * d2 - s2) + 1 := by
  set D := 2 * d2 - s2
  have hDpos : 0 < D := by omega
  have hDq : D * q ^ b + s2 * q ^ b = 2 * d2 * q ^ b := by
    have : D + s2 = 2 * d2 := by omega
    calc D * q ^ b + s2 * q ^ b = (D + s2) * q ^ b := by ring
      _ = 2 * d2 * q ^ b := by rw [this]
  have hsig_ge : q ^ b + q ^ (b - 1) + 1 ≤ sigmaPE q b := by
    cases b with
    | zero => omega
    | succ b1 =>
      cases b1 with
      | zero => omega
      | succ b2 =>
        have hpos : 1 ≤ sigmaPE q b2 := Nat.succ_le_of_lt (sigmaPE_pos q b2)
        simp only [sigmaPE, Nat.add_sub_cancel]
        omega
  have h2d : 2 * (d2 * q ^ b) = 2 * d2 * q ^ b := by ring
  have hlower : s2 < D * q := by
    have h1 : s2 * (q ^ b + q ^ (b - 1) + 1) ≤ s2 * sigmaPE q b := Nat.mul_le_mul_left s2 hsig_ge
    have h2 : s2 * q ^ (b - 1) + s2 ≤ D * q ^ b + Δ := by
      have : s2 * (q ^ b + q ^ (b - 1) + 1) = s2 * q ^ b + s2 * q ^ (b - 1) + s2 := by ring
      omega
    have h3 : s2 * q ^ (b - 1) < D * (q * q ^ (b - 1)) := by
      have hqb : q ^ b = q * q ^ (b - 1) := by
        cases b with | zero => omega | succ k => simp [pow_succ, mul_comm]
      rw [← hqb]; omega
    have h4 : q ^ (b - 1) * s2 < q ^ (b - 1) * (D * q) := by
      calc q ^ (b - 1) * s2 = s2 * q ^ (b - 1) := by ring
        _ < D * (q * q ^ (b - 1)) := h3
        _ = q ^ (b - 1) * (D * q) := by ring
    exact Nat.lt_of_mul_lt_mul_left h4
  have hupper : D * (q - 1) < s2 := by
    have hrat := sigmaPE_lt_ratio (p := q) (q := q) hq2 (le_refl q) b
    have h1 : (q - 1) * (2 * d2 * q ^ b + Δ) = (q - 1) * (s2 * sigmaPE q b) := by rw [← h2d, heq]
    have h2 : (q - 1) * (s2 * sigmaPE q b) < s2 * (q * q ^ b) := by
      calc (q - 1) * (s2 * sigmaPE q b) = s2 * ((q - 1) * sigmaPE q b) := by ring
        _ < s2 * (q * q ^ b) := Nat.mul_lt_mul_of_pos_left hrat (by omega)
    have h3 : (q - 1) * (2 * d2 * q ^ b) < s2 * (q * q ^ b) := by
      have : (q - 1) * (2 * d2 * q ^ b) ≤ (q - 1) * (2 * d2 * q ^ b + Δ) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have h4 : D * (q - 1) * q ^ b < s2 * q ^ b := by
      have hq1 : 1 ≤ q := by omega
      have : (q - 1) * (D + s2) * q ^ b < s2 * q * q ^ b := by
        have hDs : D + s2 = 2 * d2 := by omega
        rw [hDs]; linarith
      zify [hq1] at this ⊢; linarith
    exact Nat.lt_of_mul_lt_mul_right h4
  have hdiv_lt : s2 / D < q := (Nat.div_lt_iff_lt_mul hDpos).mpr (by rw [mul_comm]; exact hlower)
  have hdiv_ge : q - 1 ≤ s2 / D := (Nat.le_div_iff_mul_le hDpos).mpr (by rw [mul_comm]; exact Nat.le_of_lt hupper)
  omega

private def checkQPowLoop (d2 s2 Δ q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, qa, sqa =>
      if BOUND ≤ d2 * qa then true
      else if decide (s2 * sqa = 2 * d2 * qa + Δ) then false
      else checkQPowLoop d2 s2 Δ q fuel (qa * q) (sqa + qa * q)

private lemma checkQPowLoop_sound {d2 s2 Δ q : ℕ} (hq1 : 1 ≤ q) :
    ∀ fuel k,
      checkQPowLoop d2 s2 Δ q fuel (q ^ k) (sigmaPE q k) = true →
      ∀ b, k ≤ b → b < k + fuel →
        d2 * q ^ b < BOUND →
        s2 * sigmaPE q b = 2 * (d2 * q ^ b) + Δ → False
  | 0, _, _, _, _, hlt, _, _ => by omega
  | fuel + 1, k, hchk, b, hk, hlt, hbd, heq => by
      simp only [checkQPowLoop] at hchk
      have hnotbd : ¬ (BOUND ≤ d2 * q ^ k) := by
        have : d2 * q ^ k ≤ d2 * q ^ b := Nat.mul_le_mul_left d2 (Nat.pow_le_pow_right hq1 hk)
        omega
      simp only [hnotbd, ↓reduceIte] at hchk
      by_cases hbk : b = k
      · subst hbk
        have hhit : s2 * sigmaPE q b = 2 * d2 * q ^ b + Δ := by linarith
        simp only [hhit, decide_true, ↓reduceIte] at hchk
        cases hchk
      · cases hhit : decide (s2 * sigmaPE q k = 2 * d2 * q ^ k + Δ)
        · simp only [hhit, Bool.false_eq_true, ↓reduceIte] at hchk
          have hchk' : checkQPowLoop d2 s2 Δ q fuel (q ^ (k + 1)) (sigmaPE q (k + 1)) = true := by
            simpa [pow_succ, sigmaPE] using hchk
          exact checkQPowLoop_sound hq1 fuel (k + 1) hchk' b (by omega) (by omega) hbd heq
        · simp only [hhit, ↓reduceIte] at hchk; cases hchk

private def checkLeafQGe2 (d2 s2 Δ : ℕ) : Bool :=
  if 2 * d2 ≤ s2 then true
  else
    let D2 := 2 * d2 - s2
    let q := s2 / D2 + 1
    if q < 1495 then true
    else checkQPowLoop d2 s2 Δ q 5 (q * q) (1 + q + q * q)

private lemma checkLeafQGe2_sound {d2 s2 Δ q b : ℕ}
    (hchk : checkLeafQGe2 d2 s2 Δ = true) (hdef : s2 < 2 * d2) (hs2_gt : Δ < s2)
    (hq_ge : 1495 ≤ q) (hb2 : 2 ≤ b)
    (hbd : d2 * q ^ b < BOUND)
    (heq : s2 * sigmaPE q b = 2 * (d2 * q ^ b) + Δ) : False := by
  have hq_eq : q = s2 / (2 * d2 - s2) + 1 := unique_q_of_b_ge2 hdef hs2_gt (by omega) hb2 heq
  simp only [checkLeafQGe2, show ¬ (2 * d2 ≤ s2) by omega, ↓reduceIte] at hchk
  rw [← hq_eq] at hchk
  simp only [show ¬ (q < 1495) by omega, ↓reduceIte] at hchk
  have hd2_pos : 0 < d2 := by omega
  have hb_lt7 : b < 7 := by
    by_contra hge
    have h1 : 1495 ^ 7 ≤ q ^ b := le_trans (Nat.pow_le_pow_left hq_ge 7) (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : BOUND ≤ 1495 ^ 7 := by decide +kernel
    have h3 : q ^ b ≤ d2 * q ^ b := Nat.le_mul_of_pos_left _ hd2_pos
    omega
  have hchk' : checkQPowLoop d2 s2 Δ q 5 (q ^ 2) (sigmaPE q 2) = true := by
    simpa [sigmaPE, sq] using hchk
  exact checkQPowLoop_sound (by omega) 5 2 hchk' b hb2 (by omega) hbd heq

private def checkLeafAll (d2 s2 Δ : ℕ) : Bool :=
  if 2 * d2 ≤ s2 then true
  else
    let D2 := 2 * d2 - s2
    let ok1 := decide ((s2 - Δ) % D2 ≠ 0) || decide ((s2 - Δ) / D2 < 1495) ||
      decide (BOUND ≤ d2 * ((s2 - Δ) / D2))
    ok1 && checkLeafQGe2 d2 s2 Δ

private lemma checkLeafAll_sound {d2 s2 Δ q b : ℕ}
    (hchk : checkLeafAll d2 s2 Δ = true) (hdef : s2 < 2 * d2) (hs2_gt : Δ < s2)
    (hq_ge : 1495 ≤ q) (hb1 : 1 ≤ b)
    (hbd : d2 * q ^ b < BOUND)
    (heq : s2 * sigmaPE q b = 2 * (d2 * q ^ b) + Δ) : False := by
  simp only [checkLeafAll, show ¬ (2 * d2 ≤ s2) by omega, ↓reduceIte, Bool.and_eq_true] at hchk
  by_cases hb1eq : b = 1
  · subst hb1eq
    simp only [sigmaPE, zero_add, pow_one] at hbd heq
    set D2 := 2 * d2 - s2
    have hD2_pos : 0 < D2 := by omega
    have hD2_eq : D2 * q = s2 - Δ := by
      have h1 : D2 * q + s2 * q = 2 * (d2 * q) := by
        have hD : D2 + s2 = 2 * d2 := by omega
        calc D2 * q + s2 * q = (D2 + s2) * q := by ring
          _ = 2 * d2 * q := by rw [hD]
          _ = 2 * (d2 * q) := by ring
      have h2 : s2 * (1 + q) = s2 + s2 * q := by ring
      have h3 : D2 * q + Δ = s2 := by linarith
      omega
    have hmod0 : (s2 - Δ) % D2 = 0 := Nat.mod_eq_zero_of_dvd ⟨q, hD2_eq.symm⟩
    have hq_div : (s2 - Δ) / D2 = q := by rw [← hD2_eq, Nat.mul_div_cancel_left q hD2_pos]
    have hok1 := hchk.1
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hok1
    rcases hok1 with (hnm | hlt) | hbig
    · exact hnm hmod0
    · rw [hq_div] at hlt; omega
    · rw [hq_div] at hbig; omega
  · exact checkLeafQGe2_sound hchk.2 hdef hs2_gt hq_ge (by omega) hbd heq

private def checkExpGe2 (p2 d1 s1 Δ : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pa, spa =>
      let d2 := d1 * pa
      if BOUND ≤ d2 * (p2 + 2) then true
      else
        if !checkLeafAll d2 (s1 * spa) Δ then false
        else checkExpGe2 p2 d1 s1 Δ fuel (pa * p2) (spa + pa * p2)

private lemma checkExpGe2_sound {p2 d1 s1 Δ : ℕ} (hp2_ge : 1495 ≤ p2) :
    ∀ fuel k,
      checkExpGe2 p2 d1 s1 Δ fuel (p2 ^ k) (sigmaPE p2 k) = true →
      ∀ a2, k ≤ a2 → a2 < k + fuel →
        d1 * p2 ^ a2 * (p2 + 2) < BOUND →
        checkLeafAll (d1 * p2 ^ a2) (s1 * sigmaPE p2 a2) Δ = true
  | 0, _, _, _, _, hlt, _ => by omega
  | fuel + 1, k, hchk, a2, hk, hlt, hbd => by
      simp only [checkExpGe2] at hchk
      have hnotbd : ¬ (BOUND ≤ d1 * p2 ^ k * (p2 + 2)) := by
        have : d1 * p2 ^ k * (p2 + 2) ≤ d1 * p2 ^ a2 * (p2 + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right (by omega) hk))
        omega
      simp only [hnotbd, ↓reduceIte] at hchk
      cases hok : checkLeafAll (d1 * p2 ^ k) (s1 * sigmaPE p2 k) Δ
      · simp only [hok, Bool.not_false, ↓reduceIte] at hchk; cases hchk
      · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hak : a2 = k
        · subst hak; exact hok
        · have hchk' : checkExpGe2 p2 d1 s1 Δ fuel (p2 ^ (k + 1)) (sigmaPE p2 (k + 1)) = true := by
            simpa [pow_succ, sigmaPE] using hchk
          exact checkExpGe2_sound hp2_ge fuel (k + 1) hchk' a2 (by omega) (by omega) hbd

private def checkHighLoop (d1 s1 Δ : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p2 =>
      if decide (BOUND ≤ d1 * p2 * p2 * (p2 + 2)) ||
         decide (s1 * p2 * (p2 + 2) ≤ 2 * d1 * (p2 - 1) * (p2 + 1)) then true
      else
        let ok1 := checkLeafQGe2 (d1 * p2) (s1 * (p2 + 1)) Δ
        let ok2 := checkExpGe2 p2 d1 s1 Δ 5 (p2 * p2) (1 + p2 + p2 * p2)
        if !ok1 || !ok2 then false
        else checkHighLoop d1 s1 Δ fuel (p2 + 2)

private lemma checkHighLoop_sound {d1 s1 Δ p2 a2 p3 a3 : ℕ}
    (hΔ_pos : 0 < Δ) (hs1_gt : Δ < s1)
    (hp2P : p2.Prime) (hp2Odd : Odd p2) (hp3P : p3.Prime) (hp3Odd : Odd p3) (hp23 : p2 < p3)
    (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (hhigh : 2 ≤ a2 ∨ 2 ≤ a3)
    (hbd : d1 * (p2 ^ a2 * p3 ^ a3) < BOUND)
    (hdef2 : s1 * sigmaPE p2 a2 < 2 * (d1 * p2 ^ a2))
    (heq : s1 * (sigmaPE p2 a2 * sigmaPE p3 a3) = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) + Δ) :
    ∀ fuel cur, Odd cur → 1495 ≤ cur → cur ≤ p2 → checkHighLoop d1 s1 Δ fuel cur = true → False
  | 0, _, _, _, _, hchk => by simp [checkHighLoop] at hchk
  | fuel + 1, cur, hcurOdd, hcur1495, hle, hchk => by
      simp only [checkHighLoop] at hchk
      have hp3_ge : p2 + 2 ≤ p3 := by rcases hp2Odd with ⟨x, hx⟩; rcases hp3Odd with ⟨y, hy⟩; omega
      have hnotbd : ¬ (BOUND ≤ d1 * cur * cur * (cur + 2)) := by
        have hprod : cur * cur * (cur + 2) ≤ p2 ^ a2 * p3 ^ a3 := by
          rcases hhigh with ha2_2 | ha3_2
          · have h1 : cur * cur ≤ p2 ^ a2 := by
              rw [← sq]; exact le_trans (Nat.pow_le_pow_left hle 2) (Nat.pow_le_pow_right (by omega) ha2_2)
            have h2 : cur + 2 ≤ p3 ^ a3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
            exact Nat.mul_le_mul h1 h2
          · have h1 : cur ≤ p2 ^ a2 := le_trans hle (Nat.le_self_pow (by omega) p2)
            have h2 : (cur + 2) * (cur + 2) ≤ p3 ^ a3 := by
              rw [← sq]; exact le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right (by omega) ha3_2)
            have h3 : cur * cur * (cur + 2) ≤ cur * ((cur + 2) * (cur + 2)) := by
              rw [mul_assoc]; exact Nat.mul_le_mul_left cur (Nat.mul_le_mul_right (cur + 2) (by omega))
            exact le_trans h3 (Nat.mul_le_mul h1 h2)
        have : d1 * cur * cur * (cur + 2) ≤ d1 * (p2 ^ a2 * p3 ^ a3) := by
          calc d1 * cur * cur * (cur + 2) = d1 * (cur * cur * (cur + 2)) := by ring
            _ ≤ d1 * (p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_left d1 hprod
        omega
      have hnotab : ¬ (s1 * cur * (cur + 2) ≤ 2 * d1 * (cur - 1) * (cur + 1)) := fun hab_le =>
        abundancy_contradiction_2 (d0 := d1) (s0 := s1) (P := cur) (a2 := a2) (a3 := a3)
          (by omega) hle hp3_ge hp2P hp3P (by omega) hab_le
      simp only [hnotbd, hnotab, decide_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hchk
      cases hfail : (!checkLeafQGe2 (d1 * cur) (s1 * (cur + 1)) Δ ||
                     !checkExpGe2 cur d1 s1 Δ 5 (cur * cur) (1 + cur + cur * cur))
      · simp only [hfail, Bool.false_eq_true, ↓reduceIte] at hchk
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hfail
        by_cases hpeq : p2 = cur
        · subst hpeq
          by_cases ha2_1 : a2 = 1
          · subst ha2_1
            have ha3_2 : 2 ≤ a3 := by rcases hhigh with h | h <;> omega
            have hsig1 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
            rw [hsig1, pow_one] at hdef2
            rw [hsig1] at heq
            rw [pow_one] at hbd heq
            exact checkLeafQGe2_sound (q := p3) (b := a3) hfail.1 hdef2
              (lt_of_lt_of_le hs1_gt (Nat.le_mul_of_pos_right s1 (by omega)))
              (by omega) ha3_2 (by rw [mul_assoc]; exact hbd) (by convert heq using 1 <;> ring)
          · have ha2_2 : 2 ≤ a2 := by omega
            have hd1_pos : 0 < d1 := by
              by_contra h0; have hd10 : d1 = 0 := by omega
              rw [hd10, zero_mul, mul_zero] at hdef2; exact Nat.not_lt_zero _ hdef2
            have ha2_lt7 : a2 < 7 := by
              by_contra hge
              have h1 : 1495 ^ 7 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_left hcur1495 7) (Nat.pow_le_pow_right (by omega) (by omega))
              have h2 : BOUND ≤ 1495 ^ 7 := by decide +kernel
              have h3 : p2 ^ a2 ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
                le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_le_of_lt (pow_pos (by omega) a3)))
                  (Nat.le_mul_of_pos_left _ hd1_pos)
              omega
            have hbd_a2 : d1 * p2 ^ a2 * (p2 + 2) < BOUND := by
              have h1 : p2 + 2 ≤ p3 ^ a3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
              have h2 : d1 * p2 ^ a2 * (p2 + 2) ≤ d1 * (p2 ^ a2 * p3 ^ a3) := by
                rw [mul_assoc]; exact Nat.mul_le_mul_left d1 (Nat.mul_le_mul_left _ h1)
              omega
            have hok2' : checkExpGe2 p2 d1 s1 Δ 5 (p2 ^ 2) (sigmaPE p2 2) = true := by
              simpa [sigmaPE, sq] using hfail.2
            have hleaf := checkExpGe2_sound hcur1495 5 2 hok2' a2 ha2_2 (by omega) hbd_a2
            exact checkLeafAll_sound (q := p3) (b := a3) hleaf hdef2
              (lt_of_lt_of_le hs1_gt (Nat.le_mul_of_pos_right s1 (sigmaPE_pos p2 a2)))
              (by omega) ha3 (by rw [mul_assoc]; exact hbd) (by convert heq using 1 <;> ring)
        · have hcur2_le : cur + 2 ≤ p2 := by
            rcases hcurOdd with ⟨x, hx⟩; rcases hp2Odd with ⟨y, hy⟩; omega
          have hcur2_odd : Odd (cur + 2) := by rcases hcurOdd with ⟨x, hx⟩; exact ⟨x + 1, by omega⟩
          exact checkHighLoop_sound hΔ_pos hs1_gt hp2P hp2Odd hp3P hp3Odd hp23 ha2 ha3 hhigh hbd hdef2 heq
            fuel (cur + 2) hcur2_odd (by omega) hcur2_le hchk
      · simp only [hfail, ↓reduceIte] at hchk; cases hchk

private def checkTuple (e a1 p1 Δ : ℕ) : Bool :=
  let d1 := baseM e * p1 ^ a1
  let s1 := baseS e * sigmaPE p1 a1
  let okLin := checkLinearLoop d1 s1 Δ 125 (p1 + 2)
  let okHigh :=
    if BOUND ≤ d1 * (p1 + 2) * (p1 + 2) * (p1 + 4) then true
    else checkHighLoop d1 s1 Δ 75 (p1 + 2)
  okLin && okHigh

private def survTuples : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 1493, 4074), (1, 2, 1493, 4074),
   (2, 1, 1433, 4014), (2, 1, 1447, 4026), (2, 1, 1459, 4038),
   (2, 1, 1471, 4050), (2, 1, 1481, 4062), (2, 1, 1483, 4062),
   (2, 1, 1493, 4074), (2, 1, 1531, 4110), (2, 1, 1543, 4122),
   (2, 1, 1553, 4134), (2, 1, 1567, 4146)]

private lemma checkTuple_all :
    survTuples.all (fun t => checkTuple t.1 t.2.1 t.2.2.1 t.2.2.2) = true := by decide +kernel

private lemma mem_survTuples {e a1 p1 Δ : ℕ}
    (hea : (e, a1) = (1, 1) ∨ (e, a1) = (1, 2) ∨ (e, a1) = (2, 1))
    (hp1 : p1 ∈ primes23) (hcd : candDelta e p1 = some Δ) :
    (e, a1, p1, Δ) ∈ survTuples := by
  have hall : ([(1, 1), (1, 2), (2, 1)] : List (ℕ × ℕ)).all (fun ea =>
      primes23.all (fun p =>
        match candDelta ea.1 p with
        | none => true
        | some d => survTuples.contains (ea.1, ea.2, p, d))) = true := by decide +kernel
  have hea_mem : (e, a1) ∈ ([(1, 1), (1, 2), (2, 1)] : List (ℕ × ℕ)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hea
  have h1 := (List.all_eq_true.mp ((List.all_eq_true.mp hall) (e, a1) hea_mem)) p1 hp1
  rw [hcd] at h1
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using h1

/- ### Section 5: Main Theorem -/

private lemma prime_1427 : Nat.Prime 1427 := by decide +kernel

private lemma baseS_lt_ratio (e : ℕ) : 274505 * baseS e < 547968 * baseM e := by
  have h1427 := sigmaPE_lt_ratio (p := 1427) (q := 1427) (by decide) (le_refl 1427) e
  unfold baseS baseM
  have h1 : 1426 * sigmaPE 1427 e < 1427 * 1427 ^ e := h1427
  have h2 := Nat.mul_lt_mul_of_pos_left h1 (by norm_num : 0 < 443520)
  calc 274505 * (2304 * sigmaPE 1427 e) = 443520 * (1426 * sigmaPE 1427 e) := by ring
    _ < 443520 * (1427 * 1427 ^ e) := h2
    _ = 547968 * (1155 * 1427 ^ e) := by ring

private lemma lift_d1_to_n {A1 : Finset ℕ} {d1 p2 a2 p3 a3 n : ℕ}
    (hA1dvd : ∀ x ∈ A1, x ∣ d1 ∧ x < d1) (hA1cov : Covered A1 5439 5)
    (hA1_ge : 2349000000 ≤ ∑ x ∈ A1, x) (hA1_rat : 3 * d1 ≤ 4 * ∑ x ∈ A1, x)
    (hd1_ge : 2355256365 ≤ d1)
    (hp2P : p2.Prime) (hp2_1431 : 1431 ≤ p2) (ha2 : 1 ≤ a2)
    (hp3P : p3.Prime) (hp23 : p2 < p3) (ha3 : 1 ≤ a3)
    (hcop12 : Nat.Coprime d1 p2) (hcop13 : Nat.Coprime d1 p3)
    (hn_eq : n = d1 * (p2 ^ a2 * p3 ^ a3)) (hnB : n < BOUND) (hn_odd : Odd n) :
    Covered n.properDivisors 5439 5 := by
  have hp2_cap : p2 ≤ 651609 := by
    by_contra hgt
    have h1 : 651610 ^ 2 ≤ p2 ^ a2 * p3 ^ a3 := by
      calc 651610 ^ 2 = 651610 * 651610 := by ring
        _ ≤ p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul (le_trans (by omega) (Nat.le_self_pow (by omega) p2))
            (le_trans (by omega) (Nat.le_self_pow (by omega) p3))
    have h2 : 2355256365 * 651610 ^ 2 ≤ n := by rw [hn_eq]; exact Nat.mul_le_mul hd1_ge h1
    have h3 : BOUND ≤ 2355256365 * 651610 ^ 2 := by decide +kernel
    exact Nat.not_lt_of_ge (le_trans h3 h2) hnB
  have hmp2 := mulPowSet_props (fun a ha => (hA1dvd a ha).1) (fun a ha => (hA1dvd a ha).2)
    hcop12 hp2P hA1cov (by omega) (by omega) a2
  set d2 := d1 * p2 ^ a2
  set A2 := mulPowSet A1 p2 a2
  have hd2_ge : 3370371858315 ≤ d2 := by
    calc 3370371858315 = 2355256365 * 1431 := by norm_num
      _ ≤ d1 * p2 ^ a2 := Nat.mul_le_mul hd1_ge (le_trans hp2_1431 (Nat.le_self_pow (by omega) p2))
  have hA2_ge : 2349000000 ≤ ∑ x ∈ A2, x := by
    rw [hmp2.2.1]; exact le_trans hA1_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p2 a2))
  have hA2_rat : 3 * d2 ≤ 4 * ∑ x ∈ A2, x := by
    rw [hmp2.2.1]
    calc 3 * (d1 * p2 ^ a2) = (3 * d1) * p2 ^ a2 := by ring
      _ ≤ (4 * ∑ a ∈ A1, a) * p2 ^ a2 := Nat.mul_le_mul_right _ hA1_rat
      _ ≤ (4 * ∑ a ∈ A1, a) * sigmaPE p2 a2 := Nat.mul_le_mul_left _ (sigmaPE_ge_pow p2 a2)
      _ = 4 * ((∑ a ∈ A1, a) * sigmaPE p2 a2) := by ring
  have hn_eq_d2 : n = d2 * p3 ^ a3 := by rw [hn_eq]; simp only [d2]; ring
  have hp3_cap : p3 ≤ 296703165 := by
    by_contra hgt
    have h1 : 296703166 ≤ p3 ^ a3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
    have h2 : 3370371858315 * 296703166 ≤ n := by rw [hn_eq_d2]; exact Nat.mul_le_mul hd2_ge h1
    have h3 : BOUND ≤ 3370371858315 * 296703166 := by decide +kernel
    exact Nat.not_lt_of_ge (le_trans h3 h2) hnB
  have hcop_d2_p3 : Nat.Coprime d2 p3 :=
    hcop13.mul_left (Nat.Coprime.pow_left a2 ((Nat.coprime_primes hp2P hp3P).mpr (by omega)))
  have hmp3 := mulPowSet_props (fun a ha => (hmp2.1 a ha).1) (fun a ha => (hmp2.1 a ha).2)
    hcop_d2_p3 hp3P hmp2.2.2 (by omega) (by omega) a3
  set A3 := mulPowSet A2 p3 a3
  have hA3_sub : A3 ⊆ n.properDivisors := fun x hx => Nat.mem_properDivisors.mpr (hn_eq_d2 ▸ hmp3.1 x hx)
  have hA3_rat : 3 * n ≤ 4 * ∑ x ∈ A3, x := by
    rw [hn_eq_d2, hmp3.2.1]
    calc 3 * (d2 * p3 ^ a3) = (3 * d2) * p3 ^ a3 := by ring
      _ ≤ (4 * ∑ a ∈ A2, a) * p3 ^ a3 := Nat.mul_le_mul_right _ hA2_rat
      _ ≤ (4 * ∑ a ∈ A2, a) * sigmaPE p3 a3 := Nat.mul_le_mul_left _ (sigmaPE_ge_pow p3 a3)
      _ = 4 * ((∑ a ∈ A2, a) * sigmaPE p3 a3) := by ring
  have h3r : ∀ r ∈ n.properDivisors, 3 * r ≤ n := by
    intro r hr; rw [Nat.mem_properDivisors] at hr; rcases hr.1 with ⟨k, hk⟩
    have hk3 : 3 ≤ k := by
      by_contra hlt; have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp at hk; omega
      · rw [mul_one] at hk; exact Nat.lt_irrefl r (hk ▸ hr.2)
      · obtain ⟨m, hm⟩ := hn_odd; omega
    calc 3 * r = r * 3 := by ring
      _ ≤ r * k := Nat.mul_le_mul_left r hk3
      _ = n := hk.symm
  have hn_ge_d1 : 2355256365 ≤ n := by
    rw [hn_eq]; exact le_trans hd1_ge (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos hp2P.pos _) (pow_pos hp3P.pos _)))
  exact covered_add_rest hA3_sub hmp3.2.2 (by
    rw [hmp3.2.1]; have := le_trans hA2_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos p3 a3)); omega)
    h3r hA3_rat hn_ge_d1

private lemma check1493_survTuples :
    survTuples.all (fun t =>
      decide (BOUND ≤ baseM t.1 * t.2.2.1 ^ t.2.1 * (t.2.2.1 + 2) * (t.2.2.1 + 2) * (t.2.2.1 + 4)) ||
      decide (1493 ≤ t.2.2.1)) = true := by decide +kernel

private lemma close_from_survTuples {e1427 a1 p1 Δ p2 a2 p3 a3 : ℕ}
    (hmem_surv : (e1427, a1, p1, Δ) ∈ survTuples)
    (hp1Odd : Odd p1) (hp2P : p2.Prime) (hp2Odd : Odd p2) (hp2_ge : p1 + 2 ≤ p2) (ha2 : 1 ≤ a2)
    (hp3P : p3.Prime) (hp3Odd : Odd p3) (hp3_ge : p2 + 2 ≤ p3) (ha3 : 1 ≤ a3)
    (hΔ_pos : 0 < Δ)
    (hdef_d1 : baseS e1427 * sigmaPE p1 a1 < 2 * (baseM e1427 * p1 ^ a1))
    (hs1_gt_Δ : Δ < baseS e1427 * sigmaPE p1 a1)
    (hdef_d2 : baseS e1427 * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (baseM e1427 * p1 ^ a1 * p2 ^ a2))
    (hbd_d1 : baseM e1427 * p1 ^ a1 * (p2 ^ a2 * p3 ^ a3) < BOUND)
    (heq_d1 : baseS e1427 * sigmaPE p1 a1 * (sigmaPE p2 a2 * sigmaPE p3 a3) =
      2 * (baseM e1427 * p1 ^ a1 * (p2 ^ a2 * p3 ^ a3)) + Δ) :
    False := by
  set d1 := baseM e1427 * p1 ^ a1
  set s1 := baseS e1427 * sigmaPE p1 a1
  have hchk_tup : checkTuple e1427 a1 p1 Δ = true :=
    (List.all_eq_true.mp checkTuple_all) (e1427, a1, p1, Δ) hmem_surv
  have hp1_2_odd : Odd (p1 + 2) := by rcases hp1Odd with ⟨x, hx⟩; exact ⟨x + 1, by omega⟩
  simp only [checkTuple, Bool.and_eq_true] at hchk_tup
  by_cases hhigh : 2 ≤ a2 ∨ 2 ≤ a3
  · have hokH := hchk_tup.2
    split_ifs at hokH with hsz
    · have hprod : (p1 + 2) * (p1 + 2) * (p1 + 4) ≤ p2 ^ a2 * p3 ^ a3 := by
        rcases hhigh with ha2_2 | ha3_2
        · have h1 : (p1 + 2) * (p1 + 2) ≤ p2 ^ a2 := by
            rw [← sq]; exact le_trans (Nat.pow_le_pow_left hp2_ge 2) (Nat.pow_le_pow_right hp2P.pos ha2_2)
          have h2 : p1 + 4 ≤ p3 ^ a3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
          exact Nat.mul_le_mul h1 h2
        · have h1 : p1 + 2 ≤ p2 ^ a2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
          have h2 : (p1 + 4) * (p1 + 4) ≤ p3 ^ a3 := by
            rw [← sq]; exact le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hp3P.pos ha3_2)
          have h3 : (p1 + 2) * (p1 + 2) * (p1 + 4) ≤ (p1 + 2) * ((p1 + 4) * (p1 + 4)) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left (p1 + 2) (Nat.mul_le_mul_right (p1 + 4) (by omega))
          exact le_trans h3 (Nat.mul_le_mul h1 h2)
      have hle_bd : d1 * (p1 + 2) * (p1 + 2) * (p1 + 4) ≤ d1 * (p2 ^ a2 * p3 ^ a3) := by
        calc d1 * (p1 + 2) * (p1 + 2) * (p1 + 4) = d1 * ((p1 + 2) * (p1 + 2) * (p1 + 4)) := by ring
          _ ≤ d1 * (p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_left d1 hprod
      exact Nat.not_lt_of_ge (le_trans hsz hle_bd) hbd_d1
    · have hp1_ge1493 : 1495 ≤ p1 + 2 := by
        have h1 := (List.all_eq_true.mp check1493_survTuples) (e1427, a1, p1, Δ) hmem_surv
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
        rcases h1 with hbig | h1493
        · exact False.elim (hsz hbig)
        · omega
      exact checkHighLoop_sound hΔ_pos hs1_gt_Δ hp2P hp2Odd hp3P hp3Odd (by omega) ha2 ha3 hhigh hbd_d1 hdef_d2 heq_d1
        75 (p1 + 2) hp1_2_odd hp1_ge1493 hp2_ge hokH
  · have ha2_1 : a2 = 1 := by omega
    have ha3_1 : a3 = 1 := by omega
    subst ha2_1; subst ha3_1
    have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
    have hs3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
    simp only [hs2, hs3, pow_one] at hdef_d2 heq_d1
    exact checkLinearLoop_sound hdef_d1 hΔ_pos hs1_gt_Δ hp2Odd hp3Odd (by omega) hdef_d2 heq_d1
      125 (p1 + 2) hp1_2_odd hp2_ge hchk_tup.1

private lemma r1_h3_cutoff1429_main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H3_R1.H3 := by
  intro xs ys ⟨hslots, htail, hlen⟩ ⟨hP_all, hpw⟩ n hnB hweird hdef
  -- 1. Destructure base slots and 3 tail primes
  rcases xs with _ | ⟨x1, xs1⟩; · simp at hslots
  rcases xs1 with _ | ⟨x2, xs2⟩; · simp at hslots
  rcases xs2 with _ | ⟨x3, xs3⟩; · simp at hslots
  rcases xs3 with _ | ⟨x4, xs4⟩; · simp at hslots
  rcases xs4 with _ | ⟨x5, xs5⟩; · simp at hslots
  rcases xs5 with _ | ⟨_, _⟩; swap; · simp at hslots
  simp only [List.forall₂_cons, List.Forall₂.nil, and_true] at hslots
  rcases hslots with ⟨⟨_, h3p, _, h3e⟩, ⟨_, h5p, _, h5e⟩, ⟨_, h7p, _, h7e⟩,
    ⟨_, h11p, _, h11e⟩, ⟨_, h1427p, he1427, _⟩⟩
  rcases x1 with ⟨p_3, e_3⟩; rcases x2 with ⟨p_5, e_5⟩; rcases x3 with ⟨p_7, e_7⟩
  rcases x4 with ⟨p_11, e_11⟩; rcases x5 with ⟨p_1427, e1427⟩
  dsimp only at h3p h3e h5p h5e h7p h7e h11p h11e h1427p he1427
  have h3e' : e_3 = 1 := (h3e trivial).symm
  have h5e' : e_5 = 1 := (h5e trivial).symm
  have h7e' : e_7 = 1 := (h7e trivial).symm
  have h11e' : e_11 = 1 := (h11e trivial).symm
  subst h3p; subst h3e'; subst h5p; subst h5e'; subst h7p; subst h7e'
  subst h11p; subst h11e'; subst h1427p
  rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩; · simp at hlen
  rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩; · simp at hlen
  rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩; · simp at hlen
  rcases ys3 with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at htail
  rcases htail with ⟨hp1_1429, _, hp1P, hp1Odd, ha1, hp2_ge, _, hp2P, hp2Odd, ha2,
    hp3_ge, _, hp3P, hp3Odd, ha3, _⟩
  set base : List (ℕ × ℕ) := [(3, 1), (5, 1), (7, 1), (11, 1), (1427, e1427)]
  set tail : List (ℕ × ℕ) := [(p1, a1), (p2, a2), (p3, a3)]
  set P := p1 ^ a1 * (p2 ^ a2 * p3 ^ a3)
  set S := sigmaPE p1 a1 * (sigmaPE p2 a2 * sigmaPE p3 a3)
  have hM_eq : (base.map fun (p, e) => p ^ e).prod = baseM e1427 := by
    simp only [base, baseM, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
  have hsM_eq : (base.map fun (p, e) => sigmaPE p e).prod = baseS e1427 := by
    have h2304 : sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * sigmaPE 11 1)) = 2304 := by decide
    simp only [base, baseS, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 * sigmaPE 1427 e1427)))
        = (sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * sigmaPE 11 1))) * sigmaPE 1427 e1427 := by ring
      _ = 2304 * sigmaPE 1427 e1427 := by rw [h2304]
  have hn_eq : n = baseM e1427 * P := by
    change ((base ++ tail).map fun (p, e) => p ^ e).prod = baseM e1427 * P
    rw [List.map_append, List.prod_append, hM_eq]
    simp only [tail, P, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hpw_ne : (base ++ tail).Pairwise (fun x y => x.1 ≠ y.1) := hpw.imp (fun hlt => Nat.ne_of_lt hlt)
  have hsig_n : ∑ m ∈ n.divisors, m = baseS e1427 * S := by
    have h1 := sum_divisors_pair_list (base ++ tail) hP_all hpw_ne
    change ∑ m ∈ n.divisors, m = ((base ++ tail).map fun (p, e) => sigmaPE p e).prod at h1
    rw [h1, List.map_append, List.prod_append, hsM_eq]
    simp only [tail, S, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hn_pos : 0 < n := by
    rw [hn_eq]; unfold baseM; exact Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _))
      (Nat.mul_pos (pow_pos hp1P.pos _) (Nat.mul_pos (pow_pos hp2P.pos _) (pow_pos hp3P.pos _)))
  have hn_odd : Odd n := by
    rw [hn_eq]
    have hModd : Odd (baseM e1427) := by
      unfold baseM; exact (show Odd 1155 from ⟨577, by decide⟩).mul (Odd.pow ⟨713, by decide⟩)
    exact hModd.mul ((hp1Odd.pow).mul ((hp2Odd.pow).mul hp3Odd.pow))
  have hnB' : n < BOUND := hnB
  have hsum_prop : ∑ m ∈ n.properDivisors, m + n = ∑ m ∈ n.divisors, m := by
    rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors, add_comm]
  have hab : 2 * n < ∑ m ∈ n.divisors, m := by
    have h1 : n < ∑ m ∈ n.properDivisors, m := hweird.1; omega
  have hnot_pp : ¬ ∃ B ⊆ n.properDivisors, ∑ m ∈ B, m = n := by
    intro ⟨B, hBs, hBe⟩; exact hweird.2 ⟨hn_pos, B, hBs, hBe⟩
  -- 2. Abundancy cap p1 < 1579 -> p1 ∈ primes23, and size bounds -> (e1427, a1) ∈ {(1,1),(1,2),(2,1)}
  have hp1_lt1579 : p1 < 1579 := by
    by_contra hge
    have hp1_1579 : 1579 ≤ p1 := by omega
    have hhab' : 2 * (baseM e1427 * P) < baseS e1427 * S := by rw [← hn_eq, ← hsig_n]; exact hab
    have h3bad : baseS e1427 * 1579 * (1579 + 2) * (1579 + 4) ≤
        2 * baseM e1427 * (1579 - 1) * (1579 + 1) * (1579 + 3) := by
      have hbr := baseS_lt_ratio e1427
      have hnum : 547968 * 1579 * 1581 * 1583 ≤ 2 * 274505 * 1578 * 1580 * 1582 := by decide +kernel
      have h1 : 274505 * (baseS e1427 * 1579 * 1581 * 1583) ≤
          274505 * (2 * baseM e1427 * 1578 * 1580 * 1582) := by
        calc 274505 * (baseS e1427 * 1579 * 1581 * 1583)
            = (274505 * baseS e1427) * (1579 * 1581 * 1583) := by ring
          _ ≤ (547968 * baseM e1427) * (1579 * 1581 * 1583) := Nat.mul_le_mul_right _ (Nat.le_of_lt hbr)
          _ = baseM e1427 * (547968 * 1579 * 1581 * 1583) := by ring
          _ ≤ baseM e1427 * (2 * 274505 * 1578 * 1580 * 1582) := Nat.mul_le_mul_left _ hnum
          _ = 274505 * (2 * baseM e1427 * 1578 * 1580 * 1582) := by ring
      exact Nat.le_of_mul_le_mul_left h1 (by decide)
    exact abundancy_contradiction_3 (P := 1579) (by decide) hp1_1579 hp2_ge hp3_ge hp1P hp2P hp3P hhab' h3bad
  have hp1_mem : p1 ∈ primes23 := mem_primes23_of_prime hp1P hp1_1429 hp1_lt1579
  have hP_ge : 1429 * 1431 * 1433 ≤ P := by
    have h1 : 1429 ≤ p1 ^ a1 := le_trans hp1_1429 (Nat.le_self_pow (by omega) p1)
    have h2 : 1431 ≤ p2 ^ a2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
    have h3 : 1433 ≤ p3 ^ a3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
    have h23 : 1431 * 1433 ≤ p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul h2 h3
    calc 1429 * 1431 * 1433 = 1429 * (1431 * 1433) := by ring
      _ ≤ p1 ^ a1 * (p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul h1 h23
  have he1427_le2 : e1427 ≤ 2 := by
    by_contra hgt
    have hM3 : 1155 * 1427 ^ 3 ≤ baseM e1427 :=
      Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_right (by decide) (by omega))
    have h1 : 1155 * 1427 ^ 3 * (1429 * 1431 * 1433) ≤ n := by rw [hn_eq]; exact Nat.mul_le_mul hM3 hP_ge
    have h2 : BOUND ≤ 1155 * 1427 ^ 3 * (1429 * 1431 * 1433) := by decide +kernel
    exact Nat.not_lt_of_ge (le_trans h2 h1) hnB'
  have hea_cases : (e1427, a1) = (1, 1) ∨ (e1427, a1) = (1, 2) ∨ (e1427, a1) = (2, 1) := by
    have he12 : e1427 = 1 ∨ e1427 = 2 := by omega
    have h23 : 1431 * 1433 ≤ p2 ^ a2 * p3 ^ a3 :=
      Nat.mul_le_mul (le_trans (by omega) (Nat.le_self_pow (by omega) p2))
        (le_trans (by omega) (Nat.le_self_pow (by omega) p3))
    rcases he12 with he1 | he2
    · have ha1_le2 : a1 ≤ 2 := by
        by_contra hgt
        have h1 : 1429 ^ 3 ≤ p1 ^ a1 :=
          le_trans (Nat.pow_le_pow_left hp1_1429 3) (Nat.pow_le_pow_right hp1P.pos (by omega))
        have h2 : baseM 1 * (1429 ^ 3 * (1431 * 1433)) ≤ n := by
          rw [hn_eq, he1]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h23)
        have h3 : BOUND ≤ baseM 1 * (1429 ^ 3 * (1431 * 1433)) := by decide +kernel
        exact Nat.not_lt_of_ge (le_trans h3 h2) hnB'
      have : a1 = 1 ∨ a1 = 2 := by omega
      rcases this with ha1_1 | ha1_2
      · exact Or.inl (Prod.ext he1 ha1_1)
      · exact Or.inr (Or.inl (Prod.ext he1 ha1_2))
    · have ha1_1 : a1 = 1 := by
        by_contra hne
        have h1 : 1429 ^ 2 ≤ p1 ^ a1 :=
          le_trans (Nat.pow_le_pow_left hp1_1429 2) (Nat.pow_le_pow_right hp1P.pos (by omega))
        have h2 : baseM 2 * (1429 ^ 2 * (1431 * 1433)) ≤ n := by
          rw [hn_eq, he2]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h23)
        have h3 : BOUND ≤ baseM 2 * (1429 ^ 2 * (1431 * 1433)) := by decide +kernel
        exact Nat.not_lt_of_ge (le_trans h3 h2) hnB'
      exact Or.inr (Or.inr (Prod.ext he2 ha1_1))
  -- 3. Certify d1 coverage (`L = 5439, G = 5`) & lift across p2, p3 unconditionally
  have hsub_chk : checkSub48 p1 = true := (List.all_eq_true.mp checkSub48_all) p1 hp1_mem
  have hd1_chk : checkD1Cover e1427 a1 p1 = true := by
    have hea_mem : (e1427, a1) ∈ ([(1, 1), (1, 2), (2, 1)] : List (ℕ × ℕ)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hea_cases
    exact (List.all_eq_true.mp ((List.all_eq_true.mp checkD1Cover_all) (e1427, a1) hea_mem)) p1 hp1_mem
  obtain ⟨A1, hsub48_A1, hA1dvd, hA1cov, hA1_ge, hA1_rat⟩ := checkD1Cover_sound hsub_chk hd1_chk
  set d1 := baseM e1427 * p1 ^ a1
  have hd1_ge : 2355256365 ≤ d1 := by
    have hM_ge : 1648185 ≤ baseM e1427 := by
      rw [show (1648185 : ℕ) = 1155 * 1427 by norm_num]; unfold baseM
      exact Nat.mul_le_mul_left 1155 (Nat.le_self_pow (by omega) 1427)
    calc 2355256365 = 1648185 * 1429 := by norm_num
      _ ≤ baseM e1427 * p1 ^ a1 := Nat.mul_le_mul hM_ge (le_trans hp1_1429 (Nat.le_self_pow (by omega) p1))
  have hcop_base : ∀ q, q.Prime → 1429 ≤ q → Nat.Coprime (baseM e1427) q := by
    intro q hqP hq1429; unfold baseM
    have h1155 : (1155 : ℕ) = 3 * 5 * 7 * 11 := by decide
    rw [h1155]
    exact (((((Nat.coprime_primes (by decide) hqP).mpr (by omega)).mul_left
      ((Nat.coprime_primes (by decide) hqP).mpr (by omega))).mul_left
      ((Nat.coprime_primes (by decide) hqP).mpr (by omega))).mul_left
      ((Nat.coprime_primes (by decide) hqP).mpr (by omega))).mul_left
      (Nat.Coprime.pow_left e1427 ((Nat.coprime_primes prime_1427 hqP).mpr (by omega)))
  have hcop_d1_p2 : Nat.Coprime d1 p2 :=
    (hcop_base p2 hp2P (by omega)).mul_left (Nat.Coprime.pow_left a1 ((Nat.coprime_primes hp1P hp2P).mpr (by omega)))
  have hcop_d1_p3 : Nat.Coprime d1 p3 :=
    (hcop_base p3 hp3P (by omega)).mul_left (Nat.Coprime.pow_left a1 ((Nat.coprime_primes hp1P hp3P).mpr (by omega)))
  have hn_eq_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; simp only [d1, P]; ring
  have hcov_n : Covered n.properDivisors 5439 5 :=
    lift_d1_to_n hA1dvd hA1cov hA1_ge hA1_rat hd1_ge hp2P (by omega) ha2 hp3P (by omega) ha3
      hcop_d1_p2 hcop_d1_p3 hn_eq_d1 hnB' hn_odd
  -- 4. Force Δ < 5439, Δ % 12 = 6 (and Δ % 84 = 42 at e1427 = 1) -> pin (e1427, a1, p1, Δ) ∈ survTuples
  set Δ := (∑ m ∈ n.divisors, m) - 2 * n
  have hn_ge_d1 : 2355256365 ≤ n := by
    rw [hn_eq_d1]; exact le_trans hd1_ge (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos hp2P.pos _) (pow_pos hp3P.pos _)))
  have hΔ_lt : Δ < 5439 := by
    by_contra hge
    exact hnot_pp (hcov_n.2.1 n (by omega) (by omega))
  have hsub48_n : (sub48 p1).toFinset ⊆ n.properDivisors := by
    intro x hx
    have h1 := hA1dvd x (hsub48_A1 hx)
    have hd1_dvd : d1 ∣ n := ⟨p2 ^ a2 * p3 ^ a3, hn_eq_d1⟩
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans h1.1 hd1_dvd, lt_of_lt_of_le h1.2 (Nat.le_of_dvd hn_pos hd1_dvd)⟩
  have hΔ_not_sub48 : ¬ ∃ B ⊆ (sub48 p1).toFinset, ∑ x ∈ B, x = Δ := by
    intro ⟨B, hBs, hBe⟩
    have hBn := Finset.Subset.trans hBs hsub48_n
    have hsdiff := Finset.sum_sdiff (f := fun x => x) hBn
    exact hnot_pp ⟨n.properDivisors \ B, Finset.sdiff_subset, by omega⟩
  have h4_sig : 4 ∣ ∑ m ∈ n.divisors, m := by
    rw [hsig_n]; unfold baseS; exact ⟨576 * sigmaPE 1427 e1427 * S, by ring⟩
  have h3_sig : 3 ∣ ∑ m ∈ n.divisors, m := by
    rw [hsig_n]; unfold baseS; exact ⟨768 * sigmaPE 1427 e1427 * S, by ring⟩
  have h3_n : 3 ∣ n := by
    rw [hn_eq]; unfold baseM; exact ⟨385 * 1427 ^ e1427 * P, by ring⟩
  have hΔ_mod12 : Δ % 12 = 6 := by
    obtain ⟨k4, hk4⟩ := h4_sig
    obtain ⟨k3, hk3⟩ := h3_sig
    obtain ⟨m3, hm3⟩ := h3_n
    obtain ⟨mo, hmo⟩ := hn_odd
    omega
  have hsub_snd := checkSub48_sound hsub_chk
  have hcand : candDelta e1427 p1 = some Δ := by
    have he12 : e1427 = 1 ∨ e1427 = 2 := by omega
    rcases he12 with he1 | he2
    · subst he1
      have h7_sig : 7 ∣ ∑ m ∈ n.divisors, m := by
        rw [hsig_n]; unfold baseS
        have h1428 : sigmaPE 1427 1 = 7 * 204 := by decide
        rw [h1428]; exact ⟨2304 * 204 * S, by ring⟩
      have h7_n : 7 ∣ n := by
        rw [hn_eq]; unfold baseM; exact ⟨165 * 1427 ^ 1 * P, by ring⟩
      have hΔ_mod84 : Δ % 84 = 42 := by
        obtain ⟨k7, hk7⟩ := h7_sig
        obtain ⟨m7, hm7⟩ := h7_n
        omega
      exact hsub_snd.2.2.2 Δ hΔ_lt hΔ_mod84 hΔ_not_sub48
    · subst he2
      exact hsub_snd.2.2.1 Δ hΔ_lt hΔ_mod12 hΔ_not_sub48
  have hmem_surv : (e1427, a1, p1, Δ) ∈ survTuples := mem_survTuples hea_cases hp1_mem hcand
  -- 5. Compute d1, d2 deficiencies & close via close_from_survTuples
  set s1 := baseS e1427 * sigmaPE p1 a1
  set d2 := d1 * p2 ^ a2
  have hn_eq_d2 : n = d2 * p3 ^ a3 := by rw [hn_eq_d1]; simp only [d2]; ring
  have hsig_base : ∑ m ∈ (baseM e1427).divisors, m = baseS e1427 := by
    rw [← hM_eq, ← hsM_eq]
    exact sum_divisors_pair_list base (fun x hx => hP_all x (List.mem_append_left _ hx))
      (List.pairwise_append.mp hpw_ne).1
  have hsig_d1 : ∑ m ∈ d1.divisors, m = s1 := by
    rw [Nat.Coprime.sum_divisors_mul ((hcop_base p1 hp1P hp1_1429).pow_right a1), hsig_base,
      sum_divisors_prime_pow_eq_sigmaPE hp1P]
  have hsig_d2 : ∑ m ∈ d2.divisors, m = s1 * sigmaPE p2 a2 := by
    rw [Nat.Coprime.sum_divisors_mul (hcop_d1_p2.pow_right a2), hsig_d1,
      sum_divisors_prime_pow_eq_sigmaPE hp2P]
  have hd1_pos : 0 < d1 := lt_of_lt_of_le (by norm_num) hd1_ge
  have hd2_pos : 0 < d2 := Nat.mul_pos hd1_pos (pow_pos hp2P.pos a2)
  have hdef_d1 : s1 < 2 * d1 := by
    rw [← hsig_d1]
    have hrest_gt1 : 1 < p2 ^ a2 * p3 ^ a3 := by
      have h1 : 1431 ≤ p2 ^ a2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
      have h2 : 1 ≤ p3 ^ a3 := Nat.succ_le_of_lt (pow_pos hp3P.pos a3)
      exact lt_of_lt_of_le (by decide : 1 < 1431) (le_trans h1 (Nat.le_mul_of_pos_right _ h2))
    exact sum_divisors_lt_two_mul_of_deficient hd1_pos (hdef _ (Nat.mem_properDivisors.mpr
      ⟨⟨p2 ^ a2 * p3 ^ a3, hn_eq_d1⟩, hn_eq_d1 ▸ lt_mul_of_one_lt_right hd1_pos hrest_gt1⟩))
  have hdef_d2 : s1 * sigmaPE p2 a2 < 2 * d2 := by
    rw [← hsig_d2]
    have hrest_gt1 : 1 < p3 ^ a3 := lt_of_lt_of_le hp3P.one_lt (Nat.le_self_pow (by omega) p3)
    exact sum_divisors_lt_two_mul_of_deficient hd2_pos (hdef _ (Nat.mem_properDivisors.mpr
      ⟨⟨p3 ^ a3, hn_eq_d2⟩, hn_eq_d2 ▸ lt_mul_of_one_lt_right hd2_pos hrest_gt1⟩))
  have hs1_gt_Δ : Δ < s1 := by
    have h1 : 2304 * 1428 ≤ baseS e1427 := by
      unfold baseS
      have h2 : 1428 ≤ sigmaPE 1427 e1427 := by
        have h3 : 1427 ^ e1427 + 1 ≤ sigmaPE 1427 e1427 := by
          cases e1427 with
          | zero => omega
          | succ k => have := sigmaPE_pos 1427 k; simp only [sigmaPE]; omega
        have h4 : 1427 ≤ 1427 ^ e1427 := Nat.le_self_pow (by omega) 1427
        omega
      exact Nat.mul_le_mul_left 2304 h2
    have h2 : baseS e1427 ≤ s1 := Nat.le_mul_of_pos_right _ (sigmaPE_pos p1 a1)
    omega
  have heq_d1 : s1 * (sigmaPE p2 a2 * sigmaPE p3 a3) = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) + Δ := by
    have h1 : baseS e1427 * S = s1 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by simp only [s1, S]; ring
    rw [← h1, ← hn_eq_d1, ← hsig_n]; omega
  exact close_from_survTuples hmem_surv hp1Odd hp2P hp2Odd hp2_ge ha2 hp3P hp3Odd hp3_ge ha3
    (by omega) hdef_d1 hs1_gt_Δ hdef_d2 (hn_eq_d1 ▸ hnB') heq_d1

end Erdos470Cutoff1429H3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H3_R1_H3_R1.H3 :=
  Erdos470Cutoff1429H3.r1_h3_cutoff1429_main
