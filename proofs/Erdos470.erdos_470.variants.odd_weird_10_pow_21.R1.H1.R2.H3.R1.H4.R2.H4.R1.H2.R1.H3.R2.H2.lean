import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H3_R2

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H3.R2.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H3.R2
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H3.R2 by @AndrewRegnier
-- (canonical main c08c06b45dc01e7d7caf5bfc0a36e8e73b5e9d88, blob ad7e72f066621ac90275774cdf942b80e05e9f47)
-- and child decomposition R2.H2.R1 (blob 2415c8925a98876bd141422cabe13a12632eadab).
-- Prior private component formalizations credited to Math Neon 2 (six-box conditional H2.R1.H1 and
-- q=29 pair H2.R1.H3), Math Neon 3 (q=13/q=17 pair H2.R1.H2 and q=19 cutoff-33 branch), and
-- Math Neon 4 (q=19/q=31 cutoff-45 branch), unified here into one compact single-import engine.

/-!
# Exponent-Ten `(3, 7)` Cutoff-13 Box Closure (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H3_R2.H2`:
`closes [(3, 10, true), (7, 1, false)] 13 7 (10 ^ 21)`.

## Unified single-engine proof structure
1. **Shared pure-`ℕ` foundations:** `sigmaPE` arithmetic, generic Master Interval-Coverage
   (`Covered A L 3`), `mulPowSet` multiplicative lifting (`5,373,459 * 17^k ≤ d`, `3 * d ≤ 4 * ∑ A`,
   `L ≤ 55`), and `covered_add_rest` (`3 * r ≤ n`).
2. **Abundancy & `23 ∣ n` exclusions:**
   - `43 ≤ p₁` is abundance-dead (`σ(3^10)/3^10 · (7/6) · ∏_{43..71} p/(p-1) < 2`).
   - `p₁ = 41, e₇ = 1` is abundance-dead (`σ(3^10)/3^10 · (8/7) · ∏_{41..67} p/(p-1) < 2`).
   - `p₁ = 23` and `(p₁, p₂) = (19, 23)` are eliminated immediately via `base23` (`L = 19`,
     `Δ ∈ {2, 6, 14, 18} ∣ 4914`) contradicting `23 ∣ 88,573 = σ(3^10)`.
3. **Unified certified prefix DFS across all 9 remaining branches (`196,045` total calls, `0` survivors):**
   Every even missing value across all 9 bases divides `4914 = 2 · 3^3 · 7 · 13`, forcing
   `gcd(s, modN) ∣ m` for some `m ∈ evMiss` and `q ∤ σ(n)` for every tail prime `q ≥ 17` (and `23 ∤ n`).
   A single parameterized `checkPrefix` / `checkLeaf` engine over `primesNo23` (`452` primes `17..3253`)
   closes `Q13` (`78,664`), `Q17` (`48,525`), `Q19+Q29` (`37,570`), `Q19+Q31` (`17,123`), `Q19_c33`
   (`6,054`), `Q29` (`6,539`), `Q31` (`1,440`), `Q37` (`119`), and `Q41` (`e₇ ≥ 2`, `11`).
-/

namespace Erdos470Box310R2H2

private def BOUND : ℕ := 10 ^ 21

/- ### Section 1: Pure-`ℕ` `sigmaPE` arithmetic -/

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

private lemma sigmaPE_lt_ratio {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) (e : ℕ) :
    (p - 1) * sigmaPE q e < p * q ^ e := by
  have hq1 : 1 < q := Nat.lt_of_lt_of_le hp hpq
  have hsub : (q - 1) * sigmaPE q e < q * q ^ e := by
    have h := sigmaPE_mul_sub hq1 e; rw [pow_succ'] at h; omega
  have hle : (p - 1) * q ≤ (q - 1) * p := by
    have hp0 : 1 ≤ p := Nat.le_of_lt hp
    have hq0 : 1 ≤ q := Nat.le_of_lt hq1
    zify [hp0, hq0]; nlinarith
  have hmul : (p - 1) * sigmaPE q e * q < p * q ^ e * q := by
    calc
      (p - 1) * sigmaPE q e * q = ((p - 1) * q) * sigmaPE q e := by ring
      _ ≤ ((q - 1) * p) * sigmaPE q e := Nat.mul_le_mul_right _ hle
      _ = p * ((q - 1) * sigmaPE q e) := by ring
      _ < p * (q * q ^ e) := Nat.mul_lt_mul_of_pos_left hsub (Nat.lt_trans (by decide : 0 < 1) hp)
      _ = p * q ^ e * q := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma sigmaPE_ratio_mono_exp (p a b : ℕ) (hab : a ≤ b) :
    sigmaPE p a * p ^ b ≤ sigmaPE p b * p ^ a := by
  induction hab with
  | refl => exact le_refl _
  | @step k hle ih =>
    calc
      sigmaPE p a * p ^ (k + 1) = (sigmaPE p a * p ^ k) * p := by rw [pow_succ, mul_assoc]
      _ ≤ (sigmaPE p k * p ^ a) * p := Nat.mul_le_mul_right p ih
      _ = (sigmaPE p k * p) * p ^ a := by ring
      _ ≤ (sigmaPE p k * p + 1) * p ^ a := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = sigmaPE p (k + 1) * p ^ a := by rw [sigmaPE_succ_eq]

private lemma sigmaPE_even_of_odd_prime_odd_exp {p : ℕ} (hp : Odd p) {e : ℕ} (he : Odd e) :
    Even (sigmaPE p e) := by
  obtain ⟨k, rfl⟩ := he
  induction k with
  | zero =>
    simp only [zero_add, sigmaPE, pow_one]
    obtain ⟨m, rfl⟩ := hp; exact ⟨m + 1, by ring⟩
  | succ k ih =>
    have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by ring
    rw [hstep, sigmaPE, sigmaPE]
    have hev : Even (p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1 + 1)) := hp.pow.add_odd hp.pow
    rw [add_assoc]; exact ih.add hev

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

private lemma not_dvd_4914_of_prime_ge17 {q : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) : ¬ (q ∣ 4914) := by
  have h4914 : (4914 : ℕ) = 2 * 3 ^ 3 * 7 * 13 := by decide
  rw [h4914]
  have c2 : q.Coprime 2 := (Nat.coprime_primes hq (by decide)).mpr (by omega)
  have c3 : q.Coprime (3 ^ 3) := Nat.Coprime.pow_right 3 ((Nat.coprime_primes hq (by decide)).mpr (by omega))
  have c7 : q.Coprime 7 := (Nat.coprime_primes hq (by decide)).mpr (by omega)
  have c13 : q.Coprime 13 := (Nat.coprime_primes hq (by decide)).mpr (by omega)
  have hcop : q.Coprime (2 * 3 ^ 3 * 7 * 13) := ((c2.mul_right c3).mul_right c7).mul_right c13
  intro hdvd
  have h1 : q ∣ Nat.gcd q (2 * 3 ^ 3 * 7 * 13) := Nat.dvd_gcd (dvd_refl q) hdvd
  rw [hcop.gcd_eq_one] at h1
  exact hq.ne_one (Nat.dvd_one.mp h1)

/- ### Section 2: Generic Master Interval-Coverage (`Covered A L 3`) & Multiplicative Lifting -/

private def Covered (A : Finset ℕ) (L G : ℕ) : Prop :=
  2 * L ≤ ∑ x ∈ A, x ∧
  (∀ t, L ≤ t → t ≤ (∑ x ∈ A, x) - L → ∃ B ⊆ A, ∑ x ∈ B, x = t) ∧
  (∀ t, t + G ≤ ∑ x ∈ A, x → ∃ B ⊆ A, t ≤ ∑ x ∈ B, x ∧ ∑ x ∈ B, x ≤ t + G)

private lemma covered_insert {A : Finset ℕ} {L G x : ℕ}
    (hcov : Covered A L G) (hx : x ∉ A)
    (hLG : L + G ≤ ∑ a ∈ A, a) (hle : x ≤ (∑ a ∈ A, a) - 2 * L + 1) :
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

private lemma mulPowSet_props {A : Finset ℕ} {d p L : ℕ}
    (hAdvd : ∀ a ∈ A, a ∣ d) (hAlt : ∀ a ∈ A, a < d)
    (hcop : Nat.Coprime d p) (hp : p.Prime)
    (hA : Covered A L 3) (hLG : L + 3 ≤ ∑ a ∈ A, a)
    (hGp : 4 * p ≤ (∑ a ∈ A, a) - 2 * L + 1) (e : ℕ) :
    (∀ x ∈ mulPowSet A p e, x ∣ d * p ^ e ∧ x < d * p ^ e) ∧
    (∑ x ∈ mulPowSet A p e, x = (∑ a ∈ A, a) * sigmaPE p e) ∧
    Covered (mulPowSet A p e) L 3 := by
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

private lemma covered_add_rest {A S : Finset ℕ} {n L : ℕ}
    (hAS : A ⊆ S) (hA : Covered A L 3) (hL55 : L ≤ 55)
    (hLG : L + 3 ≤ ∑ a ∈ A, a) (hS : ∀ r ∈ S, 3 * r ≤ n)
    (hsum : 3 * n ≤ 4 * ∑ a ∈ A, a) (hn : 59049 ≤ n) :
    Covered S L 3 := by
  have haux : ∀ R : Finset ℕ, Disjoint A R → (∀ r ∈ R, 3 * r ≤ n) → Covered (A ∪ R) L 3 := by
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

private lemma pow_length_le_prod :
    ∀ {L : List (ℕ × ℕ)} {m : ℕ},
      (∀ z ∈ L, m ≤ z.1 ∧ 1 ≤ z.2) → m ^ L.length ≤ (L.map fun z => z.1 ^ z.2).prod
  | [], _, _ => by simp
  | a :: rest, m, h => by
    have ha := h a (List.mem_cons_self ..)
    have hrec := pow_length_le_prod (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (le_trans ha.1 (Nat.le_self_pow (by omega) a.1)) hrec

private lemma mulPowList_props {L : ℕ} (hL55 : L ≤ 55) :
    ∀ (ys : List (ℕ × ℕ)) {A : Finset ℕ} {d k : ℕ},
      k + ys.length = 6 →
      5373459 * 17 ^ k ≤ d →
      d * (ys.map fun y => y.1 ^ y.2).prod < BOUND →
      (∀ y ∈ ys, y.1.Prime ∧ 17 ≤ y.1 ∧ 1 ≤ y.2) →
      ys.Pairwise (fun x y => x.1 < y.1) →
      (∀ y ∈ ys, Nat.Coprime d y.1) →
      (∀ a ∈ A, a ∣ d ∧ a < d) →
      Covered A L 3 →
      4000000 ≤ ∑ a ∈ A, a →
      3 * d ≤ 4 * ∑ a ∈ A, a →
      let P := (ys.map fun y => y.1 ^ y.2).prod
      ∃ B : Finset ℕ, (∀ x ∈ B, x ∣ d * P ∧ x < d * P) ∧
        Covered B L 3 ∧ 4000000 ≤ ∑ x ∈ B, x ∧ 3 * (d * P) ≤ 4 * ∑ x ∈ B, x
  | [], A, d, _, _, _, _, _, _, _, hAdvd, hAcov, hA4M, hAratio =>
    ⟨A, by simpa using hAdvd, hAcov, hA4M, by simpa using hAratio⟩
  | y :: yrest, A, d, k, hklen, hdk, hb, hP, hpw, hcop, hAdvd, hAcov, hA4M, hAratio => by
    rw [List.pairwise_cons] at hpw
    have hy := hP y (List.mem_cons_self ..)
    have hcop_y : Nat.Coprime d y.1 := hcop y (List.mem_cons_self ..)
    have hLG : L + 3 ≤ ∑ a ∈ A, a := by omega
    have hGp : 4 * y.1 ≤ (∑ a ∈ A, a) - 2 * L + 1 := by
      cases yrest with
      | nil =>
        have hk5 : k = 5 := by simp at hklen; omega
        subst hk5
        have hd12 : 7 * 10 ^ 12 ≤ d := le_trans (by decide +kernel : 7 * 10 ^ 12 ≤ 5373459 * 17 ^ 5) hdk
        have h1 : 7 * 10 ^ 12 * y.1 < 10 ^ 21 := by
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hb
          exact lt_of_le_of_lt (Nat.mul_le_mul hd12 (Nat.le_self_pow (by omega) y.1)) hb
        have hy_cap : y.1 ≤ 142857142 := by
          by_contra hge
          have h2 : 7 * 10 ^ 12 * 142857143 ≤ 7 * 10 ^ 12 * y.1 := Nat.mul_le_mul_left _ (by omega)
          have hnum : 10 ^ 21 ≤ 7 * 10 ^ 12 * 142857143 := by decide +kernel
          omega
        have hS12 : 525 * 10 ^ 10 ≤ ∑ a ∈ A, a := by
          have : 3 * (7 * 10 ^ 12) ≤ 4 * ∑ a ∈ A, a := le_trans (Nat.mul_le_mul_left 3 hd12) hAratio
          omega
        omega
      | cons z zrest =>
        by_cases hk0 : k = 0
        · subst hk0
          have hpow6 : y.1 ^ 6 ≤ ((y :: z :: zrest).map fun w => w.1 ^ w.2).prod := by
            have hlen6 : (y :: z :: zrest).length = 6 := by omega
            rw [← hlen6]
            apply pow_length_le_prod
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact ⟨le_refl _, hy.2.2⟩
            · exact ⟨Nat.le_of_lt (hpw.1 w hw'), (hP w (List.mem_cons_of_mem _ hw')).2.2⟩
          have hd0 : 5373459 ≤ d := by simpa using hdk
          have h1 : 5373459 * y.1 ^ 6 < 10 ^ 21 := lt_of_le_of_lt (Nat.mul_le_mul hd0 hpow6) hb
          have hy_cap : y.1 ≤ 238 := by
            by_contra hgt
            have h2 : 5373459 * 239 ^ 6 ≤ 5373459 * y.1 ^ 6 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 6)
            have hnum : 10 ^ 21 ≤ 5373459 * 239 ^ 6 := by decide +kernel
            omega
          omega
        · have hk1 : 1 ≤ k := by omega
          have hd7 : 9 * 10 ^ 7 ≤ d := by
            have h17 : 17 ^ 1 ≤ 17 ^ k := Nat.pow_le_pow_right (by decide) hk1
            have h1 : 9 * 10 ^ 7 ≤ 5373459 * 17 ^ 1 := by decide
            exact le_trans h1 (le_trans (Nat.mul_le_mul_left 5373459 h17) hdk)
          have hpow2 : y.1 ^ 2 ≤ ((y :: z :: zrest).map fun w => w.1 ^ w.2).prod := by
            have hy1 : y.1 ≤ y.1 ^ y.2 := Nat.le_self_pow (by omega) y.1
            have hz_gt : y.1 ≤ z.1 ^ z.2 :=
              le_trans (Nat.le_of_lt (hpw.1 z (List.mem_cons_self ..)))
                (Nat.le_self_pow (by have := (hP z (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.2; omega) z.1)
            have hzrest_pos : 0 < (zrest.map fun w => w.1 ^ w.2).prod :=
              List.prod_pos (fun x hx => by
                rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
                exact pow_pos (hP w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))).1.pos w.2)
            simp only [List.map_cons, List.prod_cons]
            calc
              y.1 ^ 2 = y.1 * y.1 * 1 := by ring
              _ ≤ y.1 ^ y.2 * z.1 ^ z.2 * (zrest.map fun w => w.1 ^ w.2).prod :=
                Nat.mul_le_mul (Nat.mul_le_mul hy1 hz_gt) (Nat.succ_le_of_lt hzrest_pos)
              _ = y.1 ^ y.2 * (z.1 ^ z.2 * (zrest.map fun w => w.1 ^ w.2).prod) := by ring
          have h1 : 9 * 10 ^ 7 * y.1 ^ 2 < 10 ^ 21 := lt_of_le_of_lt (Nat.mul_le_mul hd7 hpow2) hb
          have hy_cap : y.1 ≤ 3333333 := by
            by_contra hgt
            have h2 : 9 * 10 ^ 7 * 3333334 ^ 2 ≤ 9 * 10 ^ 7 * y.1 ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
            have hnum : 10 ^ 21 ≤ 9 * 10 ^ 7 * 3333334 ^ 2 := by decide +kernel
            omega
          have hS7 : 675 * 10 ^ 5 ≤ ∑ a ∈ A, a := by
            have : 3 * (9 * 10 ^ 7) ≤ 4 * ∑ a ∈ A, a := le_trans (Nat.mul_le_mul_left 3 hd7) hAratio
            omega
          omega
    have hmp := mulPowSet_props (fun a ha => (hAdvd a ha).1) (fun a ha => (hAdvd a ha).2)
      hcop_y hy.1 hAcov hLG hGp y.2
    have hA1_4M : 4000000 ≤ ∑ x ∈ mulPowSet A y.1 y.2, x := by
      rw [hmp.2.1]; exact le_trans hA4M (Nat.le_mul_of_pos_right _ (sigmaPE_pos y.1 y.2))
    have hA1_ratio : 3 * (d * y.1 ^ y.2) ≤ 4 * ∑ x ∈ mulPowSet A y.1 y.2, x := by
      rw [hmp.2.1]
      calc
        3 * (d * y.1 ^ y.2) = (3 * d) * y.1 ^ y.2 := by ring
        _ ≤ (4 * ∑ a ∈ A, a) * y.1 ^ y.2 := Nat.mul_le_mul_right _ hAratio
        _ ≤ (4 * ∑ a ∈ A, a) * sigmaPE y.1 y.2 := Nat.mul_le_mul_left _ (sigmaPE_ge_pow y.1 y.2)
        _ = 4 * ((∑ a ∈ A, a) * sigmaPE y.1 y.2) := by ring
    have hcop_rest : ∀ z ∈ yrest, Nat.Coprime (d * y.1 ^ y.2) z.1 := by
      intro z hz
      exact Nat.Coprime.mul_left (hcop z (List.mem_cons_of_mem _ hz))
        (Nat.Coprime.pow_left _ ((Nat.coprime_primes hy.1 (hP z (List.mem_cons_of_mem _ hz)).1).mpr
          (Nat.ne_of_lt (hpw.1 z hz))))
    have hdk' : 5373459 * 17 ^ (k + 1) ≤ d * y.1 ^ y.2 := by
      rw [pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul hdk (le_trans hy.2.1 (Nat.le_self_pow (by omega) y.1))
    have hb' : d * y.1 ^ y.2 * (yrest.map fun z => z.1 ^ z.2).prod < BOUND := by
      simp only [List.map_cons, List.prod_cons] at hb; linarith
    have hrec := mulPowList_props hL55 yrest (k := k + 1) (by simp at hklen; omega) hdk' hb'
      (fun z hz => hP z (List.mem_cons_of_mem _ hz))
      hpw.2 hcop_rest hmp.1 hmp.2.2 hA1_4M hA1_ratio
    rcases hrec with ⟨B, hBdvd, hBcov, hB4M, hBratio⟩
    simp only [List.map_cons, List.prod_cons]
    rw [show d * (y.1 ^ y.2 * (yrest.map fun z => z.1 ^ z.2).prod) =
        d * y.1 ^ y.2 * (yrest.map fun z => z.1 ^ z.2).prod by ring]
    exact ⟨B, hBdvd, hBcov, hB4M, hBratio⟩

/- ### Section 2b: Generic Seed & Base-Divisor Coverage Checker -/

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | a :: rest => let m := subsetMask rest; m ||| (m <<< a)

private lemma subsetMask_sound :
    ∀ {L : List ℕ}, L.Nodup → ∀ t, (subsetMask L).testBit t = true →
      ∃ B ⊆ L.toFinset, ∑ x ∈ B, x = t
  | [], _, t, ht => by
    have ht0 : t = 0 := by
      cases t with
      | zero => rfl
      | succ k => simp [subsetMask, Nat.testBit_one_eq_true_iff_self_eq_zero] at ht
    exact ⟨∅, Finset.empty_subset _, by simp [ht0]⟩
  | a :: rest, hnd, t, ht => by
    rw [List.nodup_cons] at hnd
    simp only [subsetMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at ht
    rcases ht with ht1 | ⟨hat, ht2⟩
    · obtain ⟨B, hBsub, hBsum⟩ := subsetMask_sound hnd.2 t ht1
      exact ⟨B, fun x hx => List.mem_toFinset.mpr (List.mem_cons_of_mem a (List.mem_toFinset.mp (hBsub hx))), hBsum⟩
    · obtain ⟨B, hBsub, hBsum⟩ := subsetMask_sound hnd.2 (t - a) ht2
      have haB : a ∉ B := fun h => hnd.1 (List.mem_toFinset.mp (hBsub h))
      refine ⟨insert a B, ?_, by rw [Finset.sum_insert haB, hBsum]; omega⟩
      intro x hx; rw [Finset.mem_insert] at hx; rw [List.mem_toFinset]
      rcases hx with rfl | hxB
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (List.mem_toFinset.mp (hBsub hxB))

private def checkSeed (seed : List ℕ) (L : ℕ) (evMiss : List ℕ) : Bool :=
  let S := seed.sum
  let m := subsetMask seed
  decide (2 * L ≤ S) &&
  decide (L + 3 ≤ S) &&
  (List.range (S - 2 * L + 1)).all (fun i => m.testBit (L + i)) &&
  (List.range (S - 2)).all (fun t => m.testBit t || m.testBit (t + 1) || m.testBit (t + 2) || m.testBit (t + 3)) &&
  (List.range L).all (fun k => !(decide (1 ≤ k) && decide (k % 2 = 0)) || m.testBit k || evMiss.contains k)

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

private lemma checkSeed_sound {seed evMiss : List ℕ} {L : ℕ}
    (hinc : checkInc seed = true) (hchk : checkSeed seed L evMiss = true) :
    Covered seed.toFinset L 3 ∧
    ∑ x ∈ seed.toFinset, x = seed.sum ∧
    L + 3 ≤ ∑ x ∈ seed.toFinset, x ∧
    (∀ t, 1 ≤ t → t ≤ L - 1 → Even t →
      (¬ ∃ B ⊆ seed.toFinset, ∑ x ∈ B, x = t) → t ∈ evMiss) := by
  have hnd : seed.Nodup := (pairwise_lt_of_checkInc hinc).imp (fun hlt => Nat.ne_of_lt hlt)
  have hsum : ∑ x ∈ seed.toFinset, x = seed.sum := sum_toFinset_of_nodup hnd
  simp only [checkSeed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨h2L, hL3⟩, hint_b⟩, hgap_b⟩, hev_b⟩
  refine ⟨⟨by rw [hsum]; exact h2L, ?_, ?_⟩, hsum, by rw [hsum]; exact hL3, ?_⟩
  · rw [hsum]; intro t ht1 ht2
    have hm := hint_b (t - L) (List.mem_range.mpr (by omega))
    rw [show L + (t - L) = t by omega] at hm
    exact subsetMask_sound hnd t hm
  · rw [hsum]; intro t htG
    have hm := hgap_b t (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true] at hm
    rcases hm with ((h0 | h1) | h2) | h3
    · obtain ⟨B, hBs, hBe⟩ := subsetMask_sound hnd t h0
      exact ⟨B, hBs, by omega, by omega⟩
    · obtain ⟨B, hBs, hBe⟩ := subsetMask_sound hnd (t + 1) h1
      exact ⟨B, hBs, by omega, by omega⟩
    · obtain ⟨B, hBs, hBe⟩ := subsetMask_sound hnd (t + 2) h2
      exact ⟨B, hBs, by omega, by omega⟩
    · obtain ⟨B, hBs, hBe⟩ := subsetMask_sound hnd (t + 3) h3
      exact ⟨B, hBs, by omega, by omega⟩
  · intro t ht1 ht2 hev hmiss
    have h1 := hev_b t (List.mem_range.mpr (by omega))
    have ht2mod : t % 2 = 0 := by obtain ⟨k, rfl⟩ := hev; omega
    simp only [ht1, ht2mod, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
      Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h1
    rcases h1 with hmask | hres
    · exact False.elim (hmiss (subsetMask_sound hnd t hmask))
    · exact hres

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

private def sortList (xs : List ℕ) : List ℕ := mergeSortFuel 12 xs

private def checkStep (L cur : ℕ) : List ℕ → Bool
  | [] => true
  | v :: rest => decide (v + (2 * L - 1) ≤ cur) && checkStep L (cur + v) rest

private lemma covered_of_checkStep {A : Finset ℕ} {L : ℕ} (hA : Covered A L 3) (hLG : L + 3 ≤ ∑ a ∈ A, a) :
    ∀ {xs : List ℕ}, xs.Nodup → (∀ x ∈ xs, x ∉ A) →
      checkStep L (∑ a ∈ A, a) xs = true →
      Covered (A ∪ xs.toFinset) L 3 ∧ ∑ x ∈ A ∪ xs.toFinset, x = (∑ a ∈ A, a) + xs.sum
  | [], _, _, _ => by simp [hA]
  | v :: rest, hnd, hdisj, hchk => by
    rw [List.nodup_cons] at hnd
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hvA : v ∉ A := hdisj v (List.mem_cons_self ..)
    have hcov1 : Covered (insert v A) L 3 := covered_insert hA hvA hLG (by have := hA.1; omega)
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

private def checkBaseDivs (seed : List ℕ) (L : ℕ) (base : List (ℕ × ℕ)) : Bool :=
  let M' := (base.map fun x => x.1 ^ x.2).prod
  let big := sortList ((divsOfList base).filter fun x => !seed.contains x && decide (x < M'))
  checkInc big &&
  seed.all (fun a => decide (M' % a = 0) && decide (a < M')) &&
  big.all (fun x => !seed.contains x && decide (x < M') && decide (M' % x = 0)) &&
  checkStep L seed.sum big &&
  decide (4000000 ≤ seed.sum + big.sum) &&
  decide (3 * M' ≤ 4 * (seed.sum + big.sum))

private lemma checkBaseDivs_sound {seed : List ℕ} {L : ℕ} {base : List (ℕ × ℕ)}
    (hcov0 : Covered seed.toFinset L 3) (hsum0 : ∑ x ∈ seed.toFinset, x = seed.sum)
    (hLG0 : L + 3 ≤ ∑ x ∈ seed.toFinset, x)
    (hchk : checkBaseDivs seed L base = true) :
    let M' := (base.map fun x => x.1 ^ x.2).prod
    ∃ A : Finset ℕ, seed.toFinset ⊆ A ∧
      (∀ x ∈ A, x ∣ M' ∧ x < M') ∧
      Covered A L 3 ∧ 4000000 ≤ ∑ x ∈ A, x ∧ 3 * M' ≤ 4 * ∑ x ∈ A, x := by
  set M' := (base.map fun x => x.1 ^ x.2).prod
  set big := sortList ((divsOfList base).filter fun x => !seed.contains x && decide (x < M'))
  simp only [checkBaseDivs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hinc, hseedD⟩, hbigD⟩, hstep⟩, h4M⟩, hrat⟩
  have hnd : big.Nodup := (pairwise_lt_of_checkInc hinc).imp (fun hlt => Nat.ne_of_lt hlt)
  have hdisj : ∀ x ∈ big, x ∉ seed.toFinset := by
    intro x hx hm
    have h1 := (hbigD x hx).1.1
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
    exact h1 (List.mem_toFinset.mp hm)
  have hcov := covered_of_checkStep hcov0 hLG0 hnd hdisj (by rw [hsum0]; exact hstep)
  refine ⟨seed.toFinset ∪ big.toFinset, Finset.subset_union_left, ?_, hcov.1, ?_, ?_⟩
  · intro x hx; rw [Finset.mem_union] at hx
    rcases hx with hs | hb
    · have h1 := hseedD x (List.mem_toFinset.mp hs)
      exact ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩
    · have h1 := hbigD x (List.mem_toFinset.mp hb)
      exact ⟨Nat.dvd_of_mod_eq_zero h1.2, h1.1.2⟩
  · rw [hcov.2, hsum0]; exact h4M
  · rw [hcov.2, hsum0]; exact hrat

/- ### Section 3: Prime Chain `primesNo23` (`17..3253`, 452 primes) & Parameterized Prefix DFS -/

private def primesNo23 : List ℕ :=
  [17, 19, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
   263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
   359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
   457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563,
   569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653,
   659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761,
   769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877,
   881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991,
   997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093,
   1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217,
   1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319,
   1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453,
   1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567,
   1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669,
   1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801,
   1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933,
   1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063,
   2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179,
   2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309,
   2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417,
   2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557,
   2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689,
   2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797,
   2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927,
   2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067,
   3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217,
   3221, 3229, 3251, 3253]

private def hasSmallFactor (m : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59].any fun d =>
    decide (d < m) && decide (m % d = 0)

private lemma not_prime_of_hasSmallFactor {m : ℕ} (h : hasSmallFactor m = true) : ¬ m.Prime := by
  simp only [hasSmallFactor, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨d, hdmem, hdlt, hdmod⟩
  have hd2 : 2 ≤ d := by
    have hall : [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59].all
        (fun k => decide (2 ≤ k)) = true := by decide
    exact decide_eq_true_eq.mp ((List.all_eq_true.mp hall) d hdmem)
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdmod) with h1 | h2 <;> omega

private def checkPrimeChainNo23 : List ℕ → Bool
  | [] => true
  | [p] => decide (2 ≤ p)
  | p :: q :: rest =>
    decide (2 ≤ p) && decide (p < q) &&
    ((List.range (q - p - 1)).all fun i => decide (p + 1 + i = 23) || hasSmallFactor (p + 1 + i)) &&
    checkPrimeChainNo23 (q :: rest)

private lemma checkPrimeChain_primesNo23 : checkPrimeChainNo23 primesNo23 = true := by decide +kernel

private lemma checkPrimeChainNo23_tail :
    ∀ {p : ℕ} {rest : List ℕ}, checkPrimeChainNo23 (p :: rest) = true → checkPrimeChainNo23 rest = true
  | _, [], _ => rfl
  | _, _ :: _, h => by simp only [checkPrimeChainNo23, Bool.and_eq_true] at h; exact h.2

private lemma checkPrimeChainNo23_drop :
    ∀ (k : ℕ) {L : List ℕ}, checkPrimeChainNo23 L = true → checkPrimeChainNo23 (L.drop k) = true
  | 0, _, h => h
  | _ + 1, [], _ => rfl
  | k + 1, _ :: _, h => checkPrimeChainNo23_drop k (checkPrimeChainNo23_tail h)

private lemma checkPrimeChainNo23_head_ge2 :
    ∀ {p : ℕ} {rest : List ℕ}, checkPrimeChainNo23 (p :: rest) = true → 2 ≤ p
  | _, [], h => by simpa [checkPrimeChainNo23] using h
  | _, _ :: _, h => by simp only [checkPrimeChainNo23, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1

private lemma checkPrimeChainNo23_mem_ge2 :
    ∀ {L : List ℕ}, checkPrimeChainNo23 L = true → ∀ q ∈ L, 2 ≤ q
  | [], _, _, h => by cases h
  | a :: as, hchk, q, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hm'
    · exact checkPrimeChainNo23_head_ge2 hchk
    · exact checkPrimeChainNo23_mem_ge2 (checkPrimeChainNo23_tail hchk) q hm'

private lemma checkPrimeChainNo23_next {p q : ℕ} {_rest : List ℕ}
    (hchk : checkPrimeChainNo23 (p :: q :: _rest) = true) {r : ℕ} (hr : r.Prime) (hne23 : r ≠ 23)
    (hge : p ≤ r) (hne : r ≠ p) : q ≤ r := by
  simp only [checkPrimeChainNo23, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  by_contra hlt
  have hfac := hchk.1.2 (r - p - 1) (List.mem_range.mpr (by omega))
  rw [show p + 1 + (r - p - 1) = r by omega] at hfac
  rcases hfac with h23 | hsf
  · exact hne23 h23
  · exact not_prime_of_hasSmallFactor hsf hr

private lemma prime_step_list_no23 :
    ∀ {ps : List ℕ} {ys : List (ℕ × ℕ)},
      checkPrimeChainNo23 ps = true →
      ys.length ≤ ps.length →
      (∀ y ∈ ys, y.1.Prime ∧ y.1 ≠ 23 ∧ 1 ≤ y.2) →
      ys.Pairwise (fun x y => x.1 < y.1) →
      (∀ p ∈ ps.head?, ∀ y ∈ ys.head?, p ≤ y.1) →
      (ps.take ys.length).prod ≤ (ys.map fun y => y.1 ^ y.2).prod ∧
      (ys.length = 0 ∨
        ((ps.take ys.length).map (· - 1)).prod * (ys.map fun y => sigmaPE y.1 y.2).prod <
          (ps.take ys.length).prod * (ys.map fun y => y.1 ^ y.2).prod)
  | _, [], _, _, _, _, _ => by simp
  | [], _ :: _, _, hlen, _, _, _ => by simp at hlen
  | p :: rest, y :: yrest, hchk, hlen, hP, hpw, hhd => by
    rw [List.pairwise_cons] at hpw
    have hp2 : 2 ≤ p := checkPrimeChainNo23_head_ge2 hchk
    have hy := hP y (List.mem_cons_self ..)
    have hpy : p ≤ y.1 := hhd p rfl y rfl
    have hhead_pow : p ≤ y.1 ^ y.2 := le_trans hpy (Nat.le_self_pow (by omega) y.1)
    have hhead_sig : (p - 1) * sigmaPE y.1 y.2 < p * y.1 ^ y.2 := sigmaPE_lt_ratio (by omega) hpy y.2
    have htail_hd : ∀ q ∈ rest.head?, ∀ z ∈ yrest.head?, q ≤ z.1 := by
      intro q hq z hz
      cases rest with
      | nil => simp at hq
      | cons q0 rrest =>
        simp only [List.head?_cons, Option.mem_some_iff] at hq; subst hq
        cases yrest with
        | nil => simp at hz
        | cons z0 zrest =>
          simp only [List.head?_cons, Option.mem_some_iff] at hz; subst hz
          have hz' := hP z0 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          have hyz : y.1 < z0.1 := hpw.1 z0 (List.mem_cons_self ..)
          exact checkPrimeChainNo23_next hchk hz'.1 hz'.2.1 (by omega) (by omega)
    have hrec := prime_step_list_no23 (checkPrimeChainNo23_tail hchk) (by simp at hlen; omega)
      (fun z hz => hP z (List.mem_cons_of_mem _ hz)) hpw.2 htail_hd
    simp only [List.length_cons, List.take_succ_cons, List.prod_cons, List.map_cons]
    refine ⟨Nat.mul_le_mul hhead_pow hrec.1, Or.inr ?_⟩
    rcases hrec.2 with hzero | hstrict
    · cases yrest with
      | nil => simp [hhead_sig]
      | cons _ _ => simp at hzero
    · have hpos1 : 0 < ((rest.take yrest.length).map (· - 1)).prod *
          (yrest.map fun z => sigmaPE z.1 z.2).prod := by
        apply Nat.mul_pos
        · apply List.prod_pos; intro x hx; rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
          have hq2 := checkPrimeChainNo23_mem_ge2 (checkPrimeChainNo23_tail hchk) q (List.mem_of_mem_take hq)
          omega
        · exact List.prod_pos (fun x hx => by rcases List.mem_map.mp hx with ⟨z, _, rfl⟩; exact sigmaPE_pos z.1 z.2)
      have hpos2 : 0 < p * y.1 ^ y.2 := Nat.mul_pos (by omega) (pow_pos hy.1.pos _)
      calc
        (p - 1) * ((rest.take yrest.length).map (· - 1)).prod *
            (sigmaPE y.1 y.2 * (yrest.map fun z => sigmaPE z.1 z.2).prod)
            = ((p - 1) * sigmaPE y.1 y.2) *
              (((rest.take yrest.length).map (· - 1)).prod * (yrest.map fun z => sigmaPE z.1 z.2).prod) := by ring
        _ < (p * y.1 ^ y.2) *
              (((rest.take yrest.length).map (· - 1)).prod * (yrest.map fun z => sigmaPE z.1 z.2).prod) :=
            Nat.mul_lt_mul_of_pos_right hhead_sig hpos1
        _ < (p * y.1 ^ y.2) * ((rest.take yrest.length).prod * (yrest.map fun z => z.1 ^ z.2).prod) :=
            Nat.mul_lt_mul_of_pos_left hstrict hpos2
        _ = (p * (rest.take yrest.length).prod) * (y.1 ^ y.2 * (yrest.map fun z => z.1 ^ z.2).prod) := by ring

-- Small 7-prime helper (allowing 23) to lower-bound 6-prime tails before excluding 23 in Q13/Q17
private lemma prime_min_prod_6_ge17 {ys : List (ℕ × ℕ)} (hlen : ys.length = 6)
    (hP : ∀ y ∈ ys, y.1.Prime ∧ 17 ≤ y.1 ∧ 1 ≤ y.2) (hpw : ys.Pairwise (fun x y => x.1 < y.1)) :
    17 * 19 * 23 * 29 * 31 * 37 ≤ (ys.map fun y => y.1 ^ y.2).prod := by
  rcases ys with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen)
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpw
  have ha := hP a (by simp); have hb := hP b (by simp); have hc := hP c (by simp)
  have hd := hP d (by simp); have he := hP e (by simp); have hf := hP f (by simp)
  have h1 : 17 ≤ a.1 := ha.2.1
  have h2 : 19 ≤ b.1 := by have := hpw.1.1; by_contra h; interval_cases b.1 <;> (try norm_num at hb); omega
  have h3 : 23 ≤ c.1 := by have := hpw.2.1.1; by_contra h; interval_cases c.1 <;> (try norm_num at hc) <;> omega
  have h4 : 29 ≤ d.1 := by have := hpw.2.2.1.1; by_contra h; interval_cases d.1 <;> (try norm_num at hd) <;> omega
  have h5 : 31 ≤ e.1 := by have := hpw.2.2.2.1.1; by_contra h; interval_cases e.1 <;> (try norm_num at he) <;> omega
  have h6 : 37 ≤ f.1 := by have := hpw.2.2.2.2.1; by_contra h; interval_cases f.1 <;> (try norm_num at hf) <;> omega
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have p1 : 17 ≤ a.1 ^ a.2 := le_trans h1 (Nat.le_self_pow (by omega) a.1)
  have p2 : 19 ≤ b.1 ^ b.2 := le_trans h2 (Nat.le_self_pow (by omega) b.1)
  have p3 : 23 ≤ c.1 ^ c.2 := le_trans h3 (Nat.le_self_pow (by omega) c.1)
  have p4 : 29 ≤ d.1 ^ d.2 := le_trans h4 (Nat.le_self_pow (by omega) d.1)
  have p5 : 31 ≤ e.1 ^ e.2 := le_trans h5 (Nat.le_self_pow (by omega) e.1)
  have p6 : 37 ≤ f.1 ^ f.2 := le_trans h6 (Nat.le_self_pow (by omega) f.1)
  calc
    17 * 19 * 23 * 29 * 31 * 37 = 17 * (19 * (23 * (29 * (31 * 37)))) := by ring
    _ ≤ a.1 ^ a.2 * (b.1 ^ b.2 * (c.1 ^ c.2 * (d.1 ^ d.2 * (e.1 ^ e.2 * f.1 ^ f.2)))) :=
      Nat.mul_le_mul p1 (Nat.mul_le_mul p2 (Nat.mul_le_mul p3 (Nat.mul_le_mul p4 (Nat.mul_le_mul p5 p6))))

private lemma prime_min_prod_6_ge19 {ys : List (ℕ × ℕ)} (hlen : ys.length = 6)
    (hP : ∀ y ∈ ys, y.1.Prime ∧ 19 ≤ y.1 ∧ 1 ≤ y.2) (hpw : ys.Pairwise (fun x y => x.1 < y.1)) :
    19 * 23 * 29 * 31 * 37 * 41 ≤ (ys.map fun y => y.1 ^ y.2).prod := by
  rcases ys with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen)
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hpw
  have ha := hP a (by simp); have hb := hP b (by simp); have hc := hP c (by simp)
  have hd := hP d (by simp); have he := hP e (by simp); have hf := hP f (by simp)
  have h1 : 19 ≤ a.1 := ha.2.1
  have h2 : 23 ≤ b.1 := by have := hpw.1.1; by_contra h; interval_cases b.1 <;> (try norm_num at hb); omega
  have h3 : 29 ≤ c.1 := by have := hpw.2.1.1; by_contra h; interval_cases c.1 <;> (try norm_num at hc) <;> omega
  have h4 : 31 ≤ d.1 := by have := hpw.2.2.1.1; by_contra h; interval_cases d.1 <;> (try norm_num at hd) <;> omega
  have h5 : 37 ≤ e.1 := by have := hpw.2.2.2.1.1; by_contra h; interval_cases e.1 <;> (try norm_num at he) <;> omega
  have h6 : 41 ≤ f.1 := by have := hpw.2.2.2.2.1; by_contra h; interval_cases f.1 <;> (try norm_num at hf) <;> omega
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have p1 : 19 ≤ a.1 ^ a.2 := le_trans h1 (Nat.le_self_pow (by omega) a.1)
  have p2 : 23 ≤ b.1 ^ b.2 := le_trans h2 (Nat.le_self_pow (by omega) b.1)
  have p3 : 29 ≤ c.1 ^ c.2 := le_trans h3 (Nat.le_self_pow (by omega) c.1)
  have p4 : 31 ≤ d.1 ^ d.2 := le_trans h4 (Nat.le_self_pow (by omega) d.1)
  have p5 : 37 ≤ e.1 ^ e.2 := le_trans h5 (Nat.le_self_pow (by omega) e.1)
  have p6 : 41 ≤ f.1 ^ f.2 := le_trans h6 (Nat.le_self_pow (by omega) f.1)
  calc
    19 * 23 * 29 * 31 * 37 * 41 = 19 * (23 * (29 * (31 * (37 * 41)))) := by ring
    _ ≤ a.1 ^ a.2 * (b.1 ^ b.2 * (c.1 ^ c.2 * (d.1 ^ d.2 * (e.1 ^ e.2 * f.1 ^ f.2)))) :=
      Nat.mul_le_mul p1 (Nat.mul_le_mul p2 (Nat.mul_le_mul p3 (Nat.mul_le_mul p4 (Nat.mul_le_mul p5 p6))))

private def gcdOk (modN : ℕ) (evMiss : List ℕ) (s : ℕ) : Bool :=
  let g := Nat.gcd s modN
  evMiss.any fun m => decide (m % g = 0)

private def checkA2Root (d s p0 maxD : ℕ) : Bool :=
  decide (0 < p0) &&
  decide (maxD < s) &&
  decide (2 * d * p0 ^ 2 + maxD < s * (p0 ^ 2 + p0 + 1)) &&
  decide (s * ((p0 + 1) ^ 2 + (p0 + 1) + 1) ≤ 2 * d * (p0 + 1) ^ 2)

private lemma checkA2Root_le {d s p0 p maxD : ℕ}
    (hs : s < 2 * d) (hchk : checkA2Root d s p0 maxD = true) (hle : p ≤ p0) :
    2 * (d * p ^ 2) + maxD < s * sigmaPE p 2 := by
  simp only [checkA2Root, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hp0, hsD⟩, hlo⟩, _⟩
  have hsig : sigmaPE p 2 = p ^ 2 + p + 1 := by simp [sigmaPE]; ring
  rw [hsig]
  set den := 2 * d - s
  have h2d : 2 * d = s + den := by omega
  have h1 : den * p0 ^ 2 + maxD < s * p0 + s := by nlinarith
  have h1z : (den : ℤ) * (p0 : ℤ) ^ 2 + (maxD : ℤ) < (s : ℤ) * (p0 : ℤ) + (s : ℤ) := by exact_mod_cast h1
  have hpz : (p : ℤ) ≤ (p0 : ℤ) := Int.ofNat_le.mpr hle
  have hsz : (maxD : ℤ) < (s : ℤ) := Int.ofNat_lt.mpr hsD
  have hdenz : (0 : ℤ) ≤ (den : ℤ) := Int.natCast_nonneg den
  have hp0z : (0 : ℤ) < (p0 : ℤ) := Nat.cast_pos.mpr hp0
  have hp_nn : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hprod1 : (0 : ℤ) ≤ ((p0 : ℤ) - (p : ℤ)) * ((s : ℤ) - (maxD : ℤ)) := by nlinarith
  have hprod2 : (0 : ℤ) ≤ ((p0 : ℤ) - (p : ℤ)) * ((den : ℤ) * (p : ℤ) * (p0 : ℤ)) :=
    mul_nonneg (by linarith) (mul_nonneg (mul_nonneg hdenz hp_nn) (le_of_lt hp0z))
  have hgoalz : (p0 : ℤ) * ((den : ℤ) * (p : ℤ) ^ 2 + (maxD : ℤ)) < (p0 : ℤ) * ((s : ℤ) * (p : ℤ) + (s : ℤ)) := by
    have hid : (p0 : ℤ) * ((s : ℤ) * (p : ℤ) + (s : ℤ) - (den : ℤ) * (p : ℤ) ^ 2 - (maxD : ℤ)) =
        (p : ℤ) * ((s : ℤ) * (p0 : ℤ) + (s : ℤ) - (den : ℤ) * (p0 : ℤ) ^ 2 - (maxD : ℤ)) +
        ((p0 : ℤ) - (p : ℤ)) * ((s : ℤ) - (maxD : ℤ)) +
        ((p0 : ℤ) - (p : ℤ)) * ((den : ℤ) * (p : ℤ) * (p0 : ℤ)) := by ring
    have hpos_rhs : (0 : ℤ) < (p0 : ℤ) * ((s : ℤ) * (p : ℤ) + (s : ℤ) - (den : ℤ) * (p : ℤ) ^ 2 - (maxD : ℤ)) := by
      by_cases hpz0 : p = 0
      · subst hpz0; simp only [Nat.cast_zero, mul_zero, zero_add, sub_zero] at *; nlinarith
      · have hpp : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpz0)
        have h3pos : (0 : ℤ) < (p : ℤ) * ((s : ℤ) * (p0 : ℤ) + (s : ℤ) - (den : ℤ) * (p0 : ℤ) ^ 2 - (maxD : ℤ)) :=
          mul_pos hpp (by linarith)
        linarith
    linarith
  have h2z : (den : ℤ) * (p : ℤ) ^ 2 + (maxD : ℤ) < (s : ℤ) * (p : ℤ) + (s : ℤ) := by nlinarith
  have h2 : den * p ^ 2 + maxD < s * p + s := by exact_mod_cast h2z
  nlinarith

private lemma checkA2Root_sound {d s p0 p maxD : ℕ}
    (hs : s < 2 * d) (hchk : checkA2Root d s p0 maxD = true)
    (hab : 2 * (d * p ^ 2) < s * sigmaPE p 2) :
    2 * (d * p ^ 2) + maxD < s * sigmaPE p 2 := by
  by_cases hle : p ≤ p0
  · exact checkA2Root_le hs hchk hle
  · simp only [checkA2Root, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨_, _⟩, _⟩, hhi⟩
    have hsig : sigmaPE p 2 = p ^ 2 + p + 1 := by simp [sigmaPE]; ring
    rw [hsig] at hab
    set den := 2 * d - s
    have h2d : 2 * d = s + den := by omega
    have hge : p0 + 1 ≤ p := by omega
    have hhi' : s * (p0 + 1) + s ≤ den * (p0 + 1) ^ 2 := by nlinarith
    have hden_ge : s ≤ den * (p0 + 1) := by nlinarith
    have hcontr : s * p + s ≤ den * p ^ 2 := by
      set k := p - (p0 + 1)
      have hp_eq : p = (p0 + 1) + k := by omega
      rw [hp_eq]
      have h1 : den * ((p0 + 1) + k) ^ 2 = den * (p0 + 1) ^ 2 + 2 * (den * (p0 + 1) * k) + den * k ^ 2 := by ring
      have h2 : s * ((p0 + 1) + k) + s = (s * (p0 + 1) + s) + s * k := by ring
      have h3 : s * k ≤ den * (p0 + 1) * k := Nat.mul_le_mul_right k hden_ge
      omega
    nlinarith

private def checkLeaf (maxD d s low : ℕ) : Bool :=
  if 2 * d ≤ s then true
  else
    let den := 2 * d - s
    let p0 := s / den
    let ok1 := decide (maxD < den) && (decide (s % den = 0) || decide (maxD < s % den))
    let ok2 := decide (BOUND ≤ d * low ^ 2) ||
      decide (s * (low ^ 2 + low + 1) ≤ 2 * d * low ^ 2) ||
      checkA2Root d s p0 maxD ||
      checkA2Root d s (p0 + 1) maxD
    let ok3 := decide (BOUND ≤ d * low ^ 3) ||
      decide (s * low ≤ 2 * d * (low - 1)) ||
      (checkA2Root d s p0 maxD && decide (BOUND ≤ d * (p0 + 1) ^ 3)) ||
      (checkA2Root d s (p0 + 1) maxD && decide (BOUND ≤ d * (p0 + 2) ^ 3))
    ok1 && ok2 && ok3

private lemma lift_a2_to_ge3 {d s p a p0 maxD : ℕ}
    (hp : 2 ≤ p) (ha3 : 3 ≤ a) (hs : s < 2 * d)
    (hb : d * p ^ a < BOUND)
    (hr : checkA2Root d s p0 maxD = true)
    (hcap : BOUND ≤ d * (p0 + 1) ^ 3) :
    2 * (d * p ^ a) + maxD < s * sigmaPE p a := by
  have hp_le : p ≤ p0 := by
    by_contra hgt
    have h1 : (p0 + 1) ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : p ^ 3 ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha3
    have h3 : d * (p0 + 1) ^ 3 ≤ d * p ^ a := Nat.mul_le_mul_left d (le_trans h1 h2)
    omega
  have ha2 := checkA2Root_le hs hr hp_le
  have hmono := sigmaPE_ratio_mono_exp p 2 a (by omega)
  have hpow : 1 ≤ p ^ (a - 2) := Nat.one_le_pow _ _ (by omega)
  have hsplit : p ^ a = p ^ 2 * p ^ (a - 2) := by rw [← pow_add, show 2 + (a - 2) = a by omega]
  have h1 : (2 * (d * p ^ 2) + maxD) * p ^ (a - 2) < s * sigmaPE p 2 * p ^ (a - 2) :=
    Nat.mul_lt_mul_of_pos_right ha2 (by omega)
  have h2 : s * sigmaPE p 2 * p ^ (a - 2) * p ^ 2 ≤ s * sigmaPE p a * p ^ 2 := by
    calc
      s * sigmaPE p 2 * p ^ (a - 2) * p ^ 2 = s * (sigmaPE p 2 * p ^ a) := by rw [hsplit]; ring
      _ ≤ s * (sigmaPE p a * p ^ 2) := Nat.mul_le_mul_left s hmono
      _ = s * sigmaPE p a * p ^ 2 := by ring
  have h3 : s * sigmaPE p 2 * p ^ (a - 2) ≤ s * sigmaPE p a :=
    Nat.le_of_mul_le_mul_right h2 (pow_pos (by omega) 2)
  have h4 : 2 * (d * p ^ a) + maxD ≤ (2 * (d * p ^ 2) + maxD) * p ^ (a - 2) := by
    rw [hsplit]
    have hD : maxD ≤ maxD * p ^ (a - 2) := Nat.le_mul_of_pos_right maxD (by omega)
    nlinarith
  exact lt_of_le_of_lt h4 (lt_of_lt_of_le h1 h3)

private lemma checkLeaf_sound {maxD d s low p a : ℕ}
    (hlow : 2 ≤ low) (hlowp : low ≤ p) (ha : 1 ≤ a)
    (hs : s < 2 * d) (hb : d * p ^ a < BOUND)
    (hab : 2 * (d * p ^ a) < s * sigmaPE p a)
    (hchk : checkLeaf maxD d s low = true) :
    2 * (d * p ^ a) + maxD < s * sigmaPE p a := by
  have hnot : ¬ (2 * d ≤ s) := by omega
  simp only [checkLeaf, hnot, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hdenD, hmod⟩, hok2⟩, hok3⟩
  set den := 2 * d - s
  have h2d : 2 * d = s + den := by omega
  by_cases ha1 : a = 1
  · subst ha1
    have hsig1 : sigmaPE p 1 = p + 1 := by simp [sigmaPE]; ring
    rw [pow_one, hsig1] at hab ⊢
    have hmul_2d : 2 * (d * p) = s * p + den * p := by nlinarith
    have hmul_s : s * (p + 1) = s + s * p := by ring
    have hlt_s : den * p < s := by omega
    by_contra hleD
    have hdiv : s / den = p := by
      have hcomm : p * den = den * p := mul_comm p den
      have hq1 : p ≤ s / den := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hdp1 : den * (p + 1) = den * p + den := by ring
      have hq2 : s / den < p + 1 := Nat.div_lt_of_lt_mul (by omega)
      omega
    have hrem : s % den = s - den * p := by have hm := Nat.div_add_mod s den; rw [hdiv] at hm; omega
    rcases hmod with h0 | hD <;> omega
  · by_cases ha2 : a = 2
    · subst ha2
      rcases hok2 with ((hb2 | hlow2) | hr1) | hr2
      · have hle : d * low ^ 2 ≤ d * p ^ 2 := Nat.mul_le_mul_left d (Nat.pow_le_pow_left hlowp 2)
        omega
      · have hsig_p : sigmaPE p 2 = p ^ 2 + p + 1 := by simp [sigmaPE]; ring
        rw [hsig_p] at hab
        have hmono : (p ^ 2 + p + 1) * low ^ 2 ≤ (low ^ 2 + low + 1) * p ^ 2 := by
          nlinarith [Nat.mul_le_mul_right p hlowp, Nat.mul_le_mul hlowp hlowp]
        have h1 : s * (p ^ 2 + p + 1) * low ^ 2 ≤ 2 * d * p ^ 2 * low ^ 2 := by
          calc
            s * (p ^ 2 + p + 1) * low ^ 2 = s * ((p ^ 2 + p + 1) * low ^ 2) := by ring
            _ ≤ s * ((low ^ 2 + low + 1) * p ^ 2) := Nat.mul_le_mul_left s hmono
            _ = (s * (low ^ 2 + low + 1)) * p ^ 2 := by ring
            _ ≤ (2 * d * low ^ 2) * p ^ 2 := Nat.mul_le_mul_right _ hlow2
            _ = 2 * d * p ^ 2 * low ^ 2 := by ring
        have h2 := Nat.le_of_mul_le_mul_right h1 (pow_pos (by omega) 2)
        nlinarith
      · exact checkA2Root_sound hs hr1 hab
      · exact checkA2Root_sound hs hr2 hab
    · have ha3 : 3 ≤ a := by omega
      rcases hok3 with ((hb3 | hrat3) | ⟨hr1, hc1⟩) | ⟨hr2, hc2⟩
      · have h3 : d * low ^ 3 ≤ d * p ^ a :=
          Nat.mul_le_mul_left d (le_trans (Nat.pow_le_pow_left hlowp 3) (Nat.pow_le_pow_right (by omega) ha3))
        omega
      · have hsig := sigmaPE_lt_ratio (by omega : 1 < low) hlowp a
        have hcontr : s * sigmaPE p a * (low - 1) < 2 * (d * p ^ a) * (low - 1) := by
          calc
            s * sigmaPE p a * (low - 1) = s * ((low - 1) * sigmaPE p a) := by ring
            _ < s * (low * p ^ a) := Nat.mul_lt_mul_of_pos_left hsig (by nlinarith)
            _ = (s * low) * p ^ a := by ring
            _ ≤ (2 * d * (low - 1)) * p ^ a := Nat.mul_le_mul_right _ hrat3
            _ = 2 * (d * p ^ a) * (low - 1) := by ring
        have hlt := Nat.lt_of_mul_lt_mul_right hcontr; omega
      · exact lift_a2_to_ge3 (by omega) ha3 hs hb hr1 hc1
      · exact lift_a2_to_ge3 (by omega) ha3 hs hb hr2 (by simpa [add_assoc] using hc2)

private def checkExp (modN : ℕ) (evMiss : List ℕ) (cont : List ℕ → ℕ → ℕ → Bool)
    (bad : List ℕ) (d s p pe se mpTail : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if BOUND ≤ d * pe * mpTail then true
    else
      let nd := d * pe
      let ns := s * se
      if 2 * nd ≤ ns then true
      else
        (if gcdOk modN evMiss ns && bad.all (fun q => decide (se % q ≠ 0)) then cont (p :: bad) nd ns else true) &&
        checkExp modN evMiss cont bad d s p (pe * p) (se + pe * p) mpTail fuel

private def checkPrefix (modN : ℕ) (evMiss : List ℕ) (maxD rem : ℕ) : List ℕ → List ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => false
  | p :: rest, bad, d, s =>
    if (p :: rest).length < rem then false
    else
      let qs := (p :: rest).take rem
      if BOUND ≤ d * qs.prod then true
      else if 2 * d ≤ s then true
      else if !gcdOk modN evMiss s then true
      else if s * qs.prod ≤ 2 * d * (qs.map (· - 1)).prod then true
      else
        match rem with
        | 0 => false
        | 1 => checkLeaf maxD d s p
        | rem' + 2 =>
          let mpTail := (rest.take (rem' + 1)).prod
          (if s % p == 0 then true
           else checkExp modN evMiss (checkPrefix modN evMiss maxD (rem' + 1) rest) bad d s p p (p + 1) mpTail 5) &&
          checkPrefix modN evMiss maxD (rem' + 2) rest bad d s

private def checkPrefixHead (modN : ℕ) (evMiss : List ℕ) (maxD : ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | _ + 1, _, [], _, _, _ => false
  | k + 1, rem, p :: rest, bad, d, s =>
    if (p :: rest).length < rem then false
    else
      let qs := (p :: rest).take rem
      if BOUND ≤ d * qs.prod then true
      else if 2 * d ≤ s then true
      else if !gcdOk modN evMiss s then true
      else if s * qs.prod ≤ 2 * d * (qs.map (· - 1)).prod then true
      else
        match rem with
        | 0 => false
        | 1 => checkLeaf maxD d s p
        | rem' + 2 =>
          let mpTail := (rest.take (rem' + 1)).prod
          (if s % p == 0 then true
           else checkExp modN evMiss (checkPrefix modN evMiss maxD (rem' + 1) rest) bad d s p p (p + 1) mpTail 5) &&
          checkPrefixHead modN evMiss maxD k (rem' + 2) rest bad d s

private lemma checkPrefix_of_head_and_drop (modN : ℕ) (evMiss : List ℕ) (maxD : ℕ) :
    ∀ (steps rem : ℕ) (ps bad : List ℕ) (d s : ℕ),
      checkPrefixHead modN evMiss maxD steps rem ps bad d s = true →
      checkPrefix modN evMiss maxD rem (ps.drop steps) bad d s = true →
      checkPrefix modN evMiss maxD rem ps bad d s = true
  | 0, _, _, _, _, _, _, hdrop => by simpa using hdrop
  | _ + 1, _, [], _, _, _, hhead, _ => by simp [checkPrefixHead] at hhead
  | k + 1, rem, p :: rest, bad, d, s, hhead, hdrop => by
    unfold checkPrefixHead at hhead; unfold checkPrefix
    by_cases h1 : (p :: rest).length < rem
    · simp only [h1, ↓reduceIte] at hhead ⊢; exact hhead
    simp only [h1, ↓reduceIte] at hhead ⊢
    by_cases h2 : BOUND ≤ d * ((p :: rest).take rem).prod
    · simp only [h2, ↓reduceIte] at hhead ⊢
    simp only [h2, ↓reduceIte] at hhead ⊢
    by_cases h3 : 2 * d ≤ s
    · simp only [h3, ↓reduceIte] at hhead ⊢
    simp only [h3, ↓reduceIte] at hhead ⊢
    by_cases h4 : gcdOk modN evMiss s = false
    · simp only [h4, Bool.not_false, ↓reduceIte] at hhead ⊢
    have h4t : gcdOk modN evMiss s = true := Bool.eq_true_of_not_eq_false h4
    simp only [h4t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hhead ⊢
    by_cases h5 : s * ((p :: rest).take rem).prod ≤ 2 * d * (((p :: rest).take rem).map (· - 1)).prod
    · simp only [h5, ↓reduceIte] at hhead ⊢
    simp only [h5, ↓reduceIte] at hhead ⊢
    cases rem with
    | zero => exact hhead
    | succ rem' =>
      cases rem' with
      | zero => exact hhead
      | succ rem'' =>
        simp only [Bool.and_eq_true] at hhead ⊢
        exact ⟨hhead.1, checkPrefix_of_head_and_drop modN evMiss maxD k (rem'' + 2) rest bad d s hhead.2 hdrop⟩

private lemma checkExp_sound {modN : ℕ} {evMiss : List ℕ} {cont : List ℕ → ℕ → ℕ → Bool}
    {bad : List ℕ} {d s p mpTail e : ℕ}
    (hp : 2 ≤ p) (hb : d * p ^ e * mpTail < BOUND) (hdef : s * sigmaPE p e < 2 * (d * p ^ e))
    (hgcd : gcdOk modN evMiss (s * sigmaPE p e) = true)
    (hbad : ∀ q ∈ bad, sigmaPE p e % q ≠ 0)
    (hcont : cont (p :: bad) (d * p ^ e) (s * sigmaPE p e) = true → False) :
    ∀ (fuel e0 : ℕ), 1 ≤ e0 → e0 ≤ e →
      checkExp modN evMiss cont bad d s p (p ^ e0) (sigmaPE p e0) mpTail fuel = true → False
  | 0, _, _, _, hchk => by simp [checkExp] at hchk
  | fuel + 1, e0, he0, hee0, hchk => by
    unfold checkExp at hchk
    by_cases hb0 : BOUND ≤ d * p ^ e0 * mpTail
    · have hmul : d * p ^ e0 * mpTail ≤ d * p ^ e * mpTail :=
        Nat.mul_le_mul_right mpTail (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) hee0))
      omega
    · simp only [hb0, ↓reduceIte] at hchk
      by_cases hdef0 : 2 * (d * p ^ e0) ≤ s * sigmaPE p e0
      · have hmono := sigmaPE_ratio_mono_exp p e0 e hee0
        have h1 : 2 * (d * p ^ e) * p ^ e0 ≤ s * sigmaPE p e * p ^ e0 := by
          calc
            2 * (d * p ^ e) * p ^ e0 = (2 * (d * p ^ e0)) * p ^ e := by ring
            _ ≤ (s * sigmaPE p e0) * p ^ e := Nat.mul_le_mul_right _ hdef0
            _ = s * (sigmaPE p e0 * p ^ e) := by ring
            _ ≤ s * (sigmaPE p e * p ^ e0) := Nat.mul_le_mul_left s hmono
            _ = s * sigmaPE p e * p ^ e0 := by ring
        have hle := Nat.le_of_mul_le_mul_right h1 (pow_pos (by omega) e0); omega
      · simp only [hdef0, ↓reduceIte, Bool.and_eq_true] at hchk
        by_cases heq : e = e0
        · subst heq
          have hbad_b : bad.all (fun q => decide (sigmaPE p e % q ≠ 0)) = true :=
            List.all_eq_true.mpr (fun q hq => decide_eq_true (hbad q hq))
          have hc : cont (p :: bad) (d * p ^ e) (s * sigmaPE p e) = true := by
            have h1 := hchk.1; rw [hgcd, hbad_b] at h1; simpa using h1
          exact hcont hc
        · have hnext_pe : p ^ e0 * p = p ^ (e0 + 1) := by rw [pow_succ]
          have hnext_se : sigmaPE p e0 + p ^ e0 * p = sigmaPE p (e0 + 1) := by rw [hnext_pe, sigmaPE]
          exact checkExp_sound hp hb hdef hgcd hbad hcont fuel (e0 + 1) (by omega) (by omega)
            (by rw [← hnext_pe, ← hnext_se]; exact hchk.2)

private lemma checkPrefix_sound (modN : ℕ) (evMiss : List ℕ) (maxD : ℕ) :
    ∀ (ps : List ℕ) (rem : ℕ) (bad : List ℕ) (d s : ℕ),
      checkPrimeChainNo23 ps = true →
      checkPrefix modN evMiss maxD rem ps bad d s = true →
      ∀ ys : List (ℕ × ℕ),
        ys.length = rem → 1 ≤ rem →
        (∀ y ∈ ys, y.1.Prime ∧ y.1 ≠ 23 ∧ 1 ≤ y.2) →
        ys.Pairwise (fun x y => x.1 < y.1) →
        (∀ p ∈ ps.head?, ∀ y ∈ ys.head?, p ≤ y.1) →
        d * (ys.map fun y => y.1 ^ y.2).prod < BOUND →
        s < 2 * d →
        gcdOk modN evMiss s = true →
        (∀ q ∈ bad, ∀ y ∈ ys, sigmaPE y.1 y.2 % q ≠ 0) →
        (∀ y ∈ ys, s % y.1 ≠ 0) →
        (∀ (k : ℕ), k < ys.length →
          let d' := d * ((ys.take (k + 1)).map fun y => y.1 ^ y.2).prod
          let s' := s * ((ys.take (k + 1)).map fun y => sigmaPE y.1 y.2).prod
          (k + 1 < ys.length → s' < 2 * d') ∧ gcdOk modN evMiss s' = true ∧
            ∀ y ∈ ys, s' % y.1 ≠ 0) →
        2 * (d * (ys.map fun y => y.1 ^ y.2).prod) < s * (ys.map fun y => sigmaPE y.1 y.2).prod →
        s * (ys.map fun y => sigmaPE y.1 y.2).prod ≤ 2 * (d * (ys.map fun y => y.1 ^ y.2).prod) + maxD →
        False
  | [], _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkPrefix] at hchk
  | p :: rest, rem, bad, d, s, hchain, hchk, ys, hlen, hrem1, hP, hpw, hhd, hb, hdef, hgcd, hbad, hns, hpref, hab, hD => by
    unfold checkPrefix at hchk
    by_cases hnot_len : (p :: rest).length < rem
    · simp only [hnot_len, ↓reduceIte] at hchk; cases hchk
    simp only [hnot_len, ↓reduceIte] at hchk
    have hstep := prime_step_list_no23 hchain (by omega) hP hpw hhd
    rw [hlen] at hstep
    by_cases hb_cut : BOUND ≤ d * ((p :: rest).take rem).prod
    · have := Nat.mul_le_mul_left d hstep.1; omega
    simp only [hb_cut, ↓reduceIte] at hchk
    have hnot_def : ¬ (2 * d ≤ s) := by omega
    simp only [hnot_def, ↓reduceIte, hgcd, Bool.not_true, Bool.false_eq_true] at hchk
    by_cases hrat_cut : s * ((p :: rest).take rem).prod ≤
        2 * d * (((p :: rest).take rem).map (· - 1)).prod
    · rcases hstep.2 with hzero | hstrict
      · omega
      · have hs_pos : 0 < s := by
          by_contra hs0
          have h0 : s = 0 := by omega
          rw [h0, zero_mul] at hab
          exact Nat.not_lt_zero _ hab
        have hcontr : s * (ys.map fun y => sigmaPE y.1 y.2).prod * (((p :: rest).take rem).map (· - 1)).prod <
            2 * (d * (ys.map fun y => y.1 ^ y.2).prod) * (((p :: rest).take rem).map (· - 1)).prod := by
          calc
            s * (ys.map fun y => sigmaPE y.1 y.2).prod * (((p :: rest).take rem).map (· - 1)).prod
                = s * ((((p :: rest).take rem).map (· - 1)).prod * (ys.map fun y => sigmaPE y.1 y.2).prod) := by ring
            _ < s * (((p :: rest).take rem).prod * (ys.map fun y => y.1 ^ y.2).prod) :=
                Nat.mul_lt_mul_of_pos_left hstrict hs_pos
            _ = (s * ((p :: rest).take rem).prod) * (ys.map fun y => y.1 ^ y.2).prod := by ring
            _ ≤ (2 * d * (((p :: rest).take rem).map (· - 1)).prod) * (ys.map fun y => y.1 ^ y.2).prod :=
                Nat.mul_le_mul_right _ hrat_cut
            _ = 2 * (d * (ys.map fun y => y.1 ^ y.2).prod) * (((p :: rest).take rem).map (· - 1)).prod := by ring
        have hlt := Nat.lt_of_mul_lt_mul_right hcontr; omega
    simp only [hrat_cut, ↓reduceIte] at hchk
    cases rem with
    | zero => omega
    | succ rem' =>
      cases rem' with
      | zero =>
        cases ys with
        | nil => simp at hlen
        | cons y yrest =>
          cases yrest with
          | cons _ _ => simp at hlen
          | nil =>
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hb hab hD
            have hgtD := checkLeaf_sound (checkPrimeChainNo23_head_ge2 hchain) (hhd p rfl y rfl)
              (hP y (List.mem_cons_self ..)).2.2 hdef hb hab hchk
            omega
      | succ rem'' =>
        cases ys with
        | nil => simp at hlen
        | cons y yrest =>
          rw [List.pairwise_cons] at hpw
          simp only [Bool.and_eq_true] at hchk
          have hp2 : 2 ≤ p := checkPrimeChainNo23_head_ge2 hchain
          have hy := hP y (List.mem_cons_self ..)
          have hpy : p ≤ y.1 := hhd p rfl y rfl
          by_cases hyeq : y.1 = p
          · have hchain' := checkPrimeChainNo23_tail hchain
            have hlen_yrest : yrest.length = rem'' + 1 := by simp at hlen; omega
            have hrest_hd : ∀ q ∈ rest.head?, ∀ z ∈ yrest.head?, q ≤ z.1 := by
              intro q hq z hz
              cases rest with
              | nil => simp at hq
              | cons q0 rrest =>
                simp only [List.head?_cons, Option.mem_some_iff] at hq; subst hq
                cases yrest with
                | nil => simp at hz
                | cons z0 zrest =>
                  simp only [List.head?_cons, Option.mem_some_iff] at hz; subst hz
                  have hz' := hP z0 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                  have hyz : y.1 < z0.1 := hpw.1 z0 (List.mem_cons_self ..)
                  exact checkPrimeChainNo23_next hchain hz'.1 hz'.2.1 (by omega) (by omega)
            have hpref0 := hpref 0 (by simp)
            simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
              List.prod_cons, List.prod_nil, mul_one] at hpref0
            have hnd_def : s * sigmaPE p y.2 < 2 * (d * p ^ y.2) := by
              rw [← hyeq]; exact hpref0.1 (by simp [hlen_yrest])
            have hnd_gcd : gcdOk modN evMiss (s * sigmaPE p y.2) = true := by rw [← hyeq]; exact hpref0.2.1
            have hs_mod_p : ¬ (s % p == 0) = true := by
              have h1 := hns y (List.mem_cons_self ..); rw [hyeq] at h1; simp [h1]
            have hstep_tail := prime_step_list_no23 hchain' (by simp at hnot_len; omega)
              (fun z hz => hP z (List.mem_cons_of_mem _ hz)) hpw.2 hrest_hd
            rw [hlen_yrest] at hstep_tail
            have hmp_bound : d * p ^ y.2 * (rest.take (rem'' + 1)).prod < BOUND := by
              have hprod_eq : d * (y.1 ^ y.2 * (yrest.map fun z => z.1 ^ z.2).prod) =
                  d * p ^ y.2 * (yrest.map fun z => z.1 ^ z.2).prod := by rw [hyeq]; ring
              have hle := Nat.mul_le_mul_left (d * p ^ y.2) hstep_tail.1
              simp only [List.map_cons, List.prod_cons] at hb; omega
            have hchk_exp : checkExp modN evMiss (checkPrefix modN evMiss maxD (rem'' + 1) rest)
                bad d s p (p ^ 1) (sigmaPE p 1) (rest.take (rem'' + 1)).prod 5 = true := by
              rw [pow_one, show sigmaPE p 1 = p + 1 by simp [sigmaPE]; ring]
              simpa [hs_mod_p] using hchk.1
            refine checkExp_sound hp2 hmp_bound hnd_def hnd_gcd
              (fun q hq => by rw [← hyeq]; exact hbad q hq y (List.mem_cons_self ..)) ?_ 5 1 (le_refl 1) hy.2.2 hchk_exp
            intro hcont
            have hbad' : ∀ q ∈ p :: bad, ∀ z ∈ yrest, sigmaPE z.1 z.2 % q ≠ 0 := by
              intro q hq z hz
              rcases List.mem_cons.mp hq with hqp | hq'
              · rw [hqp]
                have hfull := hpref yrest.length (by simp)
                rw [List.take_of_length_le (by simp)] at hfull
                have hne_all := hfull.2.2 y (List.mem_cons_self ..); rw [hyeq] at hne_all
                intro hdvd_z
                have hz_dvd_all : p ∣ s * ((y :: yrest).map fun w => sigmaPE w.1 w.2).prod :=
                  dvd_trans (Nat.dvd_of_mod_eq_zero hdvd_z)
                    (dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map.mpr ⟨z, List.mem_cons_of_mem y hz, rfl⟩)) s)
                exact hne_all (Nat.mod_eq_zero_of_dvd hz_dvd_all)
              · exact hbad q hq' z (List.mem_cons_of_mem y hz)
            have hpref' : ∀ (k : ℕ), k < yrest.length →
                let d' := d * p ^ y.2 * ((yrest.take (k + 1)).map fun z => z.1 ^ z.2).prod
                let s' := s * sigmaPE p y.2 * ((yrest.take (k + 1)).map fun z => sigmaPE z.1 z.2).prod
                (k + 1 < yrest.length → s' < 2 * d') ∧ gcdOk modN evMiss s' = true ∧
                  ∀ z ∈ yrest, s' % z.1 ≠ 0 := by
              intro k hk
              have hpk := hpref (k + 1) (by simp; omega)
              simp only [List.take_succ_cons, List.map_cons, List.prod_cons, ← mul_assoc] at hpk
              rw [hyeq] at hpk
              exact ⟨fun hlt => by have h1 := hpk.1 (by simp; omega); linarith, hpk.2.1,
                fun z hz => hpk.2.2 z (List.mem_cons_of_mem y hz)⟩
            simp only [List.map_cons, List.prod_cons] at hb hab hD; rw [hyeq] at hb hab hD
            exact checkPrefix_sound modN evMiss maxD rest (rem'' + 1) (p :: bad) (d * p ^ y.2) (s * sigmaPE p y.2)
              hchain' hcont yrest hlen_yrest (by omega)
              (fun z hz => hP z (List.mem_cons_of_mem _ hz)) hpw.2 hrest_hd
              (by linarith) hnd_def hnd_gcd hbad'
              (fun z hz => by rw [← hyeq]; exact hpref0.2.2 z (List.mem_cons_of_mem y hz))
              hpref' (by linarith) (by linarith)
          · have hrest_hd : ∀ q ∈ rest.head?, ∀ z ∈ (y :: yrest).head?, q ≤ z.1 := by
              intro q hq z hz
              cases rest with
              | nil => simp at hq
              | cons q0 rrest =>
                simp only [List.head?_cons, Option.mem_some_iff] at hq hz; subst hq; subst hz
                exact checkPrimeChainNo23_next hchain hy.1 hy.2.1 hpy hyeq
            exact checkPrefix_sound modN evMiss maxD rest (rem'' + 2) bad d s (checkPrimeChainNo23_tail hchain)
              hchk.2 (y :: yrest) hlen (by omega) hP (List.pairwise_cons.mpr hpw) hrest_hd
              hb hdef hgcd hbad hns hpref hab hD

/- ### Section 4: Generic Box-Closure Core (shared across all 9 DFS branches + `Q23`) -/

private lemma odd_prod_of_odd :
    ∀ (L : List (ℕ × ℕ)), (∀ y ∈ L, Odd y.1) → Odd (L.map fun y => y.1 ^ y.2).prod
  | [], _ => by simp
  | a :: rest, h => by
    rw [List.map_cons, List.prod_cons]
    exact (h a (List.mem_cons_self ..)).pow.mul
      (odd_prod_of_odd rest (fun z hz => h z (List.mem_cons_of_mem _ hz)))

private lemma sq_le_prod_of_ge2 :
    ∀ (L : List (ℕ × ℕ)), (∀ z ∈ L, 2 ≤ z.2) →
      ((L.map fun z => z.1).prod) ^ 2 ≤ (L.map fun z => z.1 ^ z.2).prod
  | [], _ => by simp
  | a :: as, hL => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_pow]
    have ha2 := hL a (List.mem_cons_self ..)
    have h1 : a.1 ^ 2 ≤ a.1 ^ a.2 := by
      cases ha0 : a.1 with
      | zero => simp [Nat.zero_pow (by omega : 0 < a.2)]
      | succ m => exact Nat.pow_le_pow_right (by omega) ha2
    exact Nat.mul_le_mul h1 (sq_le_prod_of_ge2 as (fun z hz => hL z (List.mem_cons_of_mem _ hz)))

private lemma force_delta_in_evMiss {base ys : List (ℕ × ℕ)} {seed evMiss : List ℕ} {L k0 : ℕ}
    (hL55 : L ≤ 55) (hklen : k0 + ys.length = 6)
    (hP_all : ∀ x ∈ base ++ ys, x.1.Prime)
    (hpw_ne : (base ++ ys).Pairwise (fun x y => x.1 ≠ y.1))
    (hys_pw : ys.Pairwise (fun x y => x.1 < y.1))
    (hodd_all : ∀ x ∈ base ++ ys, Odd x.1)
    (he1_all : ∀ x ∈ base ++ ys, 1 ≤ x.2)
    (hys_ge17 : ∀ y ∈ ys, 17 ≤ y.1)
    (hM'_ge : 5373459 * 17 ^ k0 ≤ (base.map fun x => x.1 ^ x.2).prod)
    (hbase_cop : ∀ y ∈ ys, Nat.Coprime (base.map fun x => x.1 ^ x.2).prod y.1)
    (hcov0 : ∃ A0 : Finset ℕ, seed.toFinset ⊆ A0 ∧
      (∀ x ∈ A0, x ∣ (base.map fun x => x.1 ^ x.2).prod ∧ x < (base.map fun x => x.1 ^ x.2).prod) ∧
      Covered A0 L 3 ∧ 4000000 ≤ ∑ x ∈ A0, x ∧ 3 * (base.map fun x => x.1 ^ x.2).prod ≤ 4 * ∑ x ∈ A0, x)
    (hseed_miss : ∀ t, 1 ≤ t → t ≤ L - 1 → Even t → (¬ ∃ B ⊆ seed.toFinset, ∑ x ∈ B, x = t) → t ∈ evMiss)
    (hnsq : (∀ x ∈ base ++ ys, 2 ≤ x.2) → BOUND ≤ ((base ++ ys).map fun x => x.1 ^ x.2).prod)
    (hn : ((base ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod < BOUND)
    (hweird : ((base ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod.Weird) :
    let n := ((base ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod
    (∑ m ∈ n.divisors, m) - 2 * n ∈ evMiss ∧ 2 * n < ∑ m ∈ n.divisors, m ∧
    ∑ m ∈ n.divisors, m = (base.map fun x => sigmaPE x.1 x.2).prod * (ys.map fun x => sigmaPE x.1 x.2).prod := by
  set M' := (base.map fun x => x.1 ^ x.2).prod
  set P := (ys.map fun x => x.1 ^ x.2).prod
  set n := ((base ++ ys).map fun x => x.1 ^ x.2).prod
  have hn_eq : n = M' * P := by simp only [n, M', P, List.map_append, List.prod_append]
  have hn_odd : Odd n := odd_prod_of_odd (base ++ ys) hodd_all
  have hn_pos : 0 < n := hn_odd.pos
  have hys_P : ∀ y ∈ ys, y.1.Prime ∧ 17 ≤ y.1 ∧ 1 ≤ y.2 := fun y hy =>
    ⟨hP_all y (List.mem_append_right _ hy), hys_ge17 y hy, he1_all y (List.mem_append_right _ hy)⟩
  obtain ⟨A0, hseedSub, hA0dvd, hA0cov, hA0_4M, hA0_rat⟩ := hcov0
  obtain ⟨Acop, hAcop_dvd, hAcop_cov, hAcop_4M, hAcop_rat⟩ :=
    mulPowList_props hL55 ys hklen hM'_ge (hn_eq ▸ hn) hys_P hys_pw hbase_cop hA0dvd hA0cov hA0_4M hA0_rat
  have hAcop_sub : Acop ⊆ n.properDivisors := fun x hx =>
    Nat.mem_properDivisors.mpr (by rw [hn_eq]; exact hAcop_dvd x hx)
  have hP_pos : 1 ≤ P := Nat.succ_le_of_lt (List.prod_pos fun x hx => by
    rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩; exact pow_pos (hys_P w hw).1.pos w.2)
  have hn_ge : 59049 ≤ n := by
    have hM59 : 59049 ≤ M' := le_trans (by decide : 59049 ≤ 5373459)
      (le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0 < 17) k0)) hM'_ge)
    rw [hn_eq]; exact le_trans hM59 (Nat.le_mul_of_pos_right M' hP_pos)
  have h3r : ∀ r ∈ n.properDivisors, 3 * r ≤ n := by
    intro r hr; rw [Nat.mem_properDivisors] at hr; rcases hr.1 with ⟨q, hq⟩
    have hq3 : 3 ≤ q := by
      by_contra hlt; have : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp at hq; omega
      · rw [mul_one] at hq; exact Nat.lt_irrefl r (hq ▸ hr.2)
      · obtain ⟨k, hk⟩ := hn_odd; omega
    calc 3 * r = r * 3 := by ring
      _ ≤ r * q := Nat.mul_le_mul_left r hq3
      _ = n := hq.symm
  have hcov_n : Covered n.properDivisors L 3 :=
    covered_add_rest hAcop_sub hAcop_cov hL55 (by omega) h3r (hn_eq ▸ hAcop_rat) hn_ge
  have hsig_n : ∑ m ∈ n.divisors, m =
      (base.map fun x => sigmaPE x.1 x.2).prod * (ys.map fun x => sigmaPE x.1 x.2).prod := by
    have h1 := sum_divisors_pair_list (base ++ ys) hP_all hpw_ne
    have hprod_eq : ((base ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod = n := rfl
    rw [hprod_eq, List.map_append, List.prod_append] at h1
    exact h1
  have hdiv_split : ∑ m ∈ n.divisors, m = (∑ m ∈ n.properDivisors, m) + n := by
    rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; exact add_comm _ _
  have hab_n : 2 * n < ∑ m ∈ n.divisors, m := by
    have hAb : n < ∑ m ∈ n.properDivisors, m := hweird.1
    omega
  have hnot_pp : ¬ ∃ B ⊆ n.properDivisors, ∑ m ∈ B, m = n := fun ⟨B, hBs, hBe⟩ => hweird.2 ⟨hn_pos, B, hBs, hBe⟩
  set Δ := (∑ m ∈ n.divisors, m) - 2 * n
  have hΔ_le : Δ ≤ L - 1 := by
    by_contra hgt
    exact hnot_pp (hcov_n.2.1 n (by omega) (by omega))
  have hseed_sub_n : seed.toFinset ⊆ n.properDivisors := by
    intro x hx; have h1 := hA0dvd x (hseedSub hx)
    have hM_dvd : M' ∣ n := ⟨P, hn_eq⟩
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans h1.1 hM_dvd, lt_of_lt_of_le h1.2 (Nat.le_of_dvd hn_pos hM_dvd)⟩
  have hΔ_not_seed : ¬ ∃ B ⊆ seed.toFinset, ∑ x ∈ B, x = Δ := by
    intro ⟨B, hBs, hBe⟩
    have hBn := Finset.Subset.trans hBs hseed_sub_n
    have hsdiff := Finset.sum_sdiff (f := fun x => x) hBn
    exact hnot_pp ⟨n.properDivisors \ B, Finset.sdiff_subset, by omega⟩
  have hΔ_even : Even Δ := by
    have hsig_even : Even (∑ m ∈ n.divisors, m) := by
      by_contra hodd_sig
      have hall_ge2 : ∀ x ∈ base ++ ys, 2 ≤ x.2 := by
        intro x hx
        have hx1 := he1_all x hx
        rcases Nat.even_or_odd x.2 with ⟨k, hk⟩ | ho
        · omega
        · exfalso; apply hodd_sig
          rw [sum_divisors_pair_list (base ++ ys) hP_all hpw_ne]
          have hev := sigmaPE_even_of_odd_prime_odd_exp (hodd_all x hx) ho
          have hdvd : sigmaPE x.1 x.2 ∣ ((base ++ ys).map fun z : ℕ × ℕ => sigmaPE z.1 z.2).prod :=
            List.dvd_prod (List.mem_map.mpr ⟨x, hx, rfl⟩)
          rcases hdvd with ⟨c, hc⟩
          rw [hc]; exact hev.mul_right c
      have hge : BOUND ≤ n := hnsq hall_ge2
      omega
    rcases hsig_even with ⟨k, hk⟩; exact ⟨k - n, by omega⟩
  exact ⟨hseed_miss Δ (by omega) hΔ_le hΔ_even hΔ_not_seed, hab_n, hsig_n⟩

private lemma closeBox_core {base ys : List (ℕ × ℕ)} {seed evMiss : List ℕ}
    {L maxD modN dropIdx k0 : ℕ}
    (hL55 : L ≤ 55) (hklen : k0 + ys.length = 6) (hys_pos : 1 ≤ ys.length)
    (hP_all : ∀ x ∈ base ++ ys, x.1.Prime)
    (hpw_ne : (base ++ ys).Pairwise (fun x y => x.1 ≠ y.1))
    (hys_pw : ys.Pairwise (fun x y => x.1 < y.1))
    (hodd_all : ∀ x ∈ base ++ ys, Odd x.1)
    (he1_all : ∀ x ∈ base ++ ys, 1 ≤ x.2)
    (hys_ge17 : ∀ y ∈ ys, 17 ≤ y.1)
    (hys_hd : ∀ p ∈ (primesNo23.drop dropIdx).head?, ∀ y ∈ ys.head?, p ≤ y.1)
    (hM'_ge : 5373459 * 17 ^ k0 ≤ (base.map fun x => x.1 ^ x.2).prod)
    (hbase_cop : ∀ y ∈ ys, Nat.Coprime (base.map fun x => x.1 ^ x.2).prod y.1)
    (hmodN_dvd : modN ∣ (base.map fun x => x.1 ^ x.2).prod)
    (h23_s0 : 23 ∣ (base.map fun x => sigmaPE x.1 x.2).prod)
    (hcov0 : ∃ A0 : Finset ℕ, seed.toFinset ⊆ A0 ∧
      (∀ x ∈ A0, x ∣ (base.map fun x => x.1 ^ x.2).prod ∧ x < (base.map fun x => x.1 ^ x.2).prod) ∧
      Covered A0 L 3 ∧ 4000000 ≤ ∑ x ∈ A0, x ∧ 3 * (base.map fun x => x.1 ^ x.2).prod ≤ 4 * ∑ x ∈ A0, x)
    (hseed_miss : ∀ t, 1 ≤ t → t ≤ L - 1 → Even t → (¬ ∃ B ⊆ seed.toFinset, ∑ x ∈ B, x = t) → t ∈ evMiss)
    (hev_prop : ∀ m ∈ evMiss, m ≤ maxD ∧ m ∣ 4914)
    (hnsq : (∀ x ∈ base ++ ys, 2 ≤ x.2) → BOUND ≤ ((base ++ ys).map fun x => x.1 ^ x.2).prod)
    (hn : ((base ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod < BOUND)
    (hweird : ((base ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod.Weird)
    (hdef : ∀ d ∈ ((base ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod.properDivisors, d.Deficient)
    (hchk : checkPrefix modN evMiss maxD ys.length (primesNo23.drop dropIdx) []
      (base.map fun x => x.1 ^ x.2).prod (base.map fun x => sigmaPE x.1 x.2).prod = true) :
    False := by
  set M' := (base.map fun x => x.1 ^ x.2).prod
  set s0 := (base.map fun x => sigmaPE x.1 x.2).prod
  set P := (ys.map fun x => x.1 ^ x.2).prod
  set S := (ys.map fun x => sigmaPE x.1 x.2).prod
  set n := ((base ++ ys).map fun x => x.1 ^ x.2).prod
  have hn_eq : n = M' * P := by simp only [n, M', P, List.map_append, List.prod_append]
  obtain ⟨hΔ_mem, hab_n, hsig_n⟩ := force_delta_in_evMiss hL55 hklen hP_all hpw_ne hys_pw
    hodd_all he1_all hys_ge17 hM'_ge hbase_cop hcov0 hseed_miss hnsq hn hweird
  have hsig_eq : ∑ m ∈ n.divisors, m = s0 * S := hsig_n
  set Δ := (∑ m ∈ n.divisors, m) - 2 * n
  have hΔ_leD : Δ ≤ maxD := (hev_prop Δ hΔ_mem).1
  have hΔ_4914 : Δ ∣ 4914 := (hev_prop Δ hΔ_mem).2
  have hgcd_of_dvd : ∀ s : ℕ, s ∣ ∑ m ∈ n.divisors, m → gcdOk modN evMiss s = true := by
    intro s hs
    have hg_sig : Nat.gcd s modN ∣ ∑ m ∈ n.divisors, m := dvd_trans (Nat.gcd_dvd_left s modN) hs
    have hg_2n : Nat.gcd s modN ∣ 2 * n :=
      dvd_trans (Nat.gcd_dvd_right s modN) (dvd_mul_of_dvd_right (dvd_trans hmodN_dvd ⟨P, hn_eq⟩) 2)
    have hg_Δ : Nat.gcd s modN ∣ Δ := Nat.dvd_sub hg_sig hg_2n
    simp only [gcdOk, List.any_eq_true, decide_eq_true_eq]
    exact ⟨Δ, hΔ_mem, Nat.mod_eq_zero_of_dvd hg_Δ⟩
  have hnot_dvd_sig : ∀ y ∈ ys, ∀ s : ℕ, s ∣ ∑ m ∈ n.divisors, m → s % y.1 ≠ 0 := by
    intro y hy s hs hmod0
    have hy_sig : y.1 ∣ ∑ m ∈ n.divisors, m := dvd_trans (Nat.dvd_of_mod_eq_zero hmod0) hs
    have hy_n : y.1 ∣ n := by
      have h1 : y.1 ∣ y.1 ^ y.2 := dvd_pow_self y.1 (by have := he1_all y (List.mem_append_right _ hy); omega)
      exact dvd_trans h1 (dvd_trans (List.dvd_prod (List.mem_map.mpr ⟨y, hy, rfl⟩)) (by rw [hn_eq]; exact dvd_mul_left P M'))
    have hy_Δ : y.1 ∣ Δ := Nat.dvd_sub hy_sig (dvd_mul_of_dvd_right hy_n 2)
    exact not_dvd_4914_of_prime_ge17 (hP_all y (List.mem_append_right _ hy)) (hys_ge17 y hy) (dvd_trans hy_Δ hΔ_4914)
  have hys_ne23 : ∀ y ∈ ys, y.1 ≠ 23 := by
    intro y hy h23
    have h23_sig : 23 ∣ ∑ m ∈ n.divisors, m := dvd_trans h23_s0 ⟨S, hsig_n⟩
    have h23_n : 23 ∣ n := by
      have hy_pow : y.1 ∣ y.1 ^ y.2 := dvd_pow_self y.1 (by have := he1_all y (List.mem_append_right _ hy); omega)
      have h1 : y.1 ∣ n :=
        dvd_trans hy_pow
          (dvd_trans (List.dvd_prod (List.mem_map.mpr ⟨y, hy, rfl⟩)) (by rw [hn_eq]; exact dvd_mul_left P M'))
      rwa [h23] at h1
    have h23_4914 : 23 ∣ 4914 := dvd_trans (Nat.dvd_sub h23_sig (dvd_mul_of_dvd_right h23_n 2)) hΔ_4914
    exact (by decide : ¬ (23 ∣ 4914)) h23_4914
  have hys_P : ∀ y ∈ ys, y.1.Prime ∧ y.1 ≠ 23 ∧ 1 ≤ y.2 := fun y hy =>
    ⟨hP_all y (List.mem_append_right _ hy), hys_ne23 y hy, he1_all y (List.mem_append_right _ hy)⟩
  have hM'_pos : 0 < M' := List.prod_pos fun x hx => by
    rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
    exact pow_pos (hP_all w (List.mem_append_left _ hw)).pos w.2
  have hP_gt1 : 1 < P := by
    cases hy_eq : ys with
    | nil => simp [hy_eq] at hys_pos
    | cons z zrest =>
      have hz_mem : z ∈ ys := by rw [hy_eq]; exact List.mem_cons_self ..
      have hzP := (hys_P z hz_mem).1; have hzE := (hys_P z hz_mem).2.2
      have hrest_pos : 0 < (zrest.map fun w => w.1 ^ w.2).prod := List.prod_pos fun x hx => by
        rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
        exact pow_pos (hys_P w (by rw [hy_eq]; exact List.mem_cons_of_mem _ hw)).1.pos w.2
      have hz1 : 1 < z.1 ^ z.2 := lt_of_lt_of_le hzP.one_lt (Nat.le_self_pow (by omega) z.1)
      simp only [P, hy_eq, List.map_cons, List.prod_cons]
      exact lt_of_lt_of_le hz1 (Nat.le_mul_of_pos_right _ hrest_pos)
  have hM'_def : s0 < 2 * M' := by
    have hsig0 : ∑ m ∈ M'.divisors, m = s0 :=
      sum_divisors_pair_list base (fun x hx => hP_all x (List.mem_append_left _ hx))
        (List.pairwise_append.mp hpw_ne).1
    rw [← hsig0]
    exact sum_divisors_lt_two_mul_of_deficient hM'_pos
      (hdef M' (Nat.mem_properDivisors.mpr ⟨⟨P, hn_eq⟩, by rw [hn_eq]; exact lt_mul_of_one_lt_right hM'_pos hP_gt1⟩))
  have hs0_dvd : s0 ∣ ∑ m ∈ n.divisors, m := ⟨S, hsig_n⟩
  have hpref_all : ∀ (k : ℕ), k < ys.length →
      let d' := M' * ((ys.take (k + 1)).map fun y => y.1 ^ y.2).prod
      let s' := s0 * ((ys.take (k + 1)).map fun y => sigmaPE y.1 y.2).prod
      (k + 1 < ys.length → s' < 2 * d') ∧ gcdOk modN evMiss s' = true ∧
        ∀ y ∈ ys, s' % y.1 ≠ 0 := by
    intro k hk
    set pref := ys.take (k + 1); set suff := ys.drop (k + 1)
    have hys_split : ys = pref ++ suff := (List.take_append_drop (k + 1) ys).symm
    have hP_split : P = (pref.map fun y => y.1 ^ y.2).prod * (suff.map fun y => y.1 ^ y.2).prod := by
      conv_lhs => rw [show P = (ys.map fun y => y.1 ^ y.2).prod from rfl, hys_split, List.map_append, List.prod_append]
    have hS_split : S = (pref.map fun y => sigmaPE y.1 y.2).prod * (suff.map fun y => sigmaPE y.1 y.2).prod := by
      conv_lhs => rw [show S = (ys.map fun y => sigmaPE y.1 y.2).prod from rfl, hys_split, List.map_append, List.prod_append]
    have hs'_dvd : s0 * (pref.map fun y => sigmaPE y.1 y.2).prod ∣ ∑ m ∈ n.divisors, m :=
      ⟨(suff.map fun y => sigmaPE y.1 y.2).prod, by rw [hsig_eq, hS_split]; ring⟩
    refine ⟨?_, hgcd_of_dvd _ hs'_dvd, fun y hy => hnot_dvd_sig y hy _ hs'_dvd⟩
    intro hlt
    set d' := M' * (pref.map fun y => y.1 ^ y.2).prod
    set s' := s0 * (pref.map fun y => sigmaPE y.1 y.2).prod
    have hsuff_ne : suff ≠ [] := by
      intro hnil; have : (ys.drop (k + 1)).length = 0 := by simp [suff, hnil]
      rw [List.length_drop] at this; omega
    have hsuff_gt1 : 1 < (suff.map fun y => y.1 ^ y.2).prod := by
      cases hs : suff with
      | nil => exact False.elim (hsuff_ne hs)
      | cons z zrest =>
        have hz_mem : z ∈ ys := by rw [hys_split, hs]; exact List.mem_append_right pref (List.mem_cons_self ..)
        have hzP := (hys_P z hz_mem).1; have hzE := (hys_P z hz_mem).2.2
        have hrest_pos : 0 < (zrest.map fun w => w.1 ^ w.2).prod := List.prod_pos fun x hx => by
          rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
          exact pow_pos (hys_P w (by rw [hys_split, hs]; exact List.mem_append_right pref (List.mem_cons_of_mem _ hw))).1.pos w.2
        rw [List.map_cons, List.prod_cons]
        exact lt_of_lt_of_le (lt_of_lt_of_le hzP.one_lt (Nat.le_self_pow (by omega) z.1)) (Nat.le_mul_of_pos_right _ hrest_pos)
    have hd'_pos : 0 < d' := Nat.mul_pos hM'_pos (List.prod_pos fun x hx => by
      rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
      exact pow_pos (hys_P w (List.mem_of_mem_take hw)).1.pos w.2)
    have hd'_prop : d' ∈ n.properDivisors := Nat.mem_properDivisors.mpr
      ⟨⟨(suff.map fun y => y.1 ^ y.2).prod, by rw [hn_eq, hP_split]; ring⟩,
       by rw [hn_eq, hP_split, ← mul_assoc]; exact lt_mul_of_one_lt_right hd'_pos hsuff_gt1⟩
    have hd'_sig : ∑ m ∈ d'.divisors, m = s' := by
      have h1 := sum_divisors_pair_list (base ++ pref)
        (fun x hx => hP_all x (by rcases List.mem_append.mp hx with h | h; exact List.mem_append_left _ h; exact List.mem_append_right _ (List.mem_of_mem_take h)))
        (hpw_ne.sublist (List.Sublist.append_left (List.take_sublist (k + 1) ys) _))
      rw [List.map_append, List.prod_append, List.map_append, List.prod_append] at h1
      exact h1
    rw [← hd'_sig]
    exact sum_divisors_lt_two_mul_of_deficient hd'_pos (hdef d' hd'_prop)
  exact checkPrefix_sound modN evMiss maxD (primesNo23.drop dropIdx) ys.length [] M' s0
    (checkPrimeChainNo23_drop dropIdx checkPrimeChain_primesNo23) hchk ys rfl hys_pos
    hys_P hys_pw hys_hd (hn_eq ▸ hn) hM'_def (hgcd_of_dvd s0 hs0_dvd)
    (fun _ h => nomatch h) (fun y hy => hnot_dvd_sig y hy s0 hs0_dvd) hpref_all
    (by rw [← hn_eq, ← hsig_eq]; exact hab_n) (by rw [← hn_eq, ← hsig_eq]; omega)

/- ### Section 5: Base Seeds, Divisor-Step Certificates, and Balanced DFS Chunks -/

private def seed13 : List ℕ := [1, 3, 7, 9, 13, 21, 27]
private def seed17 : List ℕ := [1, 3, 7, 9, 17, 21, 27, 51, 63]
private def seed19 : List ℕ := [1, 3, 7, 9, 19, 21, 27, 57, 63]
private def seed23 : List ℕ := [1, 3, 7, 9, 21, 23, 27, 63, 69]
private def seed29 : List ℕ := [1, 3, 7, 9, 21, 27, 29, 63]
private def seed31 : List ℕ := [1, 3, 7, 9, 21, 27, 31, 63, 81]
private def seed37 : List ℕ := [1, 3, 7, 9, 21, 27, 37, 63]
private def seed41 : List ℕ := [1, 3, 7, 9, 21, 27, 41, 49]
private def seed19_29 : List ℕ := [1, 3, 7, 9, 19, 21, 27, 29]
private def seed19_31 : List ℕ := [1, 3, 7, 9, 19, 21, 27, 31, 57, 63]

private def ev13 : List ℕ := [2, 6, 18]
private def ev17 : List ℕ := [2, 6, 14]
private def ev19 : List ℕ := [2, 6, 14, 18, 42]
private def ev23 : List ℕ := [2, 6, 14, 18]
private def ev29 : List ℕ := [2, 6, 14, 18, 26]
private def ev31 : List ℕ := [2, 6, 14, 18, 26, 54]
private def ev37 : List ℕ := [2, 6, 14, 18, 26, 42]
private def ev41 : List ℕ := [2, 6, 14, 18, 26]
private def ev19_29 : List ℕ := [2, 6, 14, 18]
private def ev19_31 : List ℕ := [2, 6, 14, 18]

private lemma seed13_ok : checkInc seed13 = true ∧ checkSeed seed13 19 ev13 = true := ⟨by decide, by decide +kernel⟩
private lemma seed17_ok : checkInc seed17 = true ∧ checkSeed seed17 24 ev17 = true := ⟨by decide, by decide +kernel⟩
private lemma seed19_ok : checkInc seed19 = true ∧ checkSeed seed19 46 ev19 = true := ⟨by decide, by decide +kernel⟩
private lemma seed23_ok : checkInc seed23 = true ∧ checkSeed seed23 19 ev23 = true := ⟨by decide, by decide +kernel⟩
private lemma seed29_ok : checkInc seed29 = true ∧ checkSeed seed29 27 ev29 = true := ⟨by decide, by decide +kernel⟩
private lemma seed31_ok : checkInc seed31 = true ∧ checkSeed seed31 55 ev31 = true := ⟨by decide, by decide +kernel⟩
private lemma seed37_ok : checkInc seed37 = true ∧ checkSeed seed37 43 ev37 = true := ⟨by decide, by decide +kernel⟩
private lemma seed41_ok : checkInc seed41 = true ∧ checkSeed seed41 27 ev41 = true := ⟨by decide, by decide +kernel⟩
private lemma seed19_29_ok : checkInc seed19_29 = true ∧ checkSeed seed19_29 19 ev19_29 = true := ⟨by decide, by decide +kernel⟩
private lemma seed19_31_ok : checkInc seed19_31 = true ∧ checkSeed seed19_31 46 ev19_31 = true := ⟨by decide, by decide +kernel⟩

private def pairs13 : List (ℕ × ℕ) := [(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (5, 3), (6, 1), (6, 2), (7, 1)]
private def pairs13Other : List (ℕ × ℕ) := [(1, 1), (1, 3), (1, 4), (1, 5), (1, 6), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (3, 1), (3, 2), (3, 3), (3, 4), (4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (5, 3), (6, 1), (6, 2), (7, 1)]
private def pairs17 : List (ℕ × ℕ) := [(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (6, 1), (7, 1)]
private def pairs17Other : List (ℕ × ℕ) := [(1, 1), (1, 3), (1, 4), (1, 5), (2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (6, 1), (7, 1)]
private def pairs23 : List (ℕ × ℕ) := [(1, 1), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (5, 1), (5, 2), (6, 1)]
private def pairs19c : List (ℕ × ℕ) := [(1, 1), (1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1), (4, 2), (5, 1)]
private def pairs29 : List (ℕ × ℕ) := [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1), (4, 2), (5, 1)]
private def pairs31 : List (ℕ × ℕ) := [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1), (5, 1)]
private def pairs37 : List (ℕ × ℕ) := [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1), (3, 2), (4, 1), (5, 1)]
private def pairs41 : List (ℕ × ℕ) := [(2, 1), (2, 2), (3, 1), (3, 2), (4, 1)]
private def triples19_29 : List (ℕ × ℕ × ℕ) := [(1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 2), (1, 4, 1), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 1), (2, 2, 2), (2, 3, 1), (3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 2, 1), (3, 2, 2), (3, 3, 1), (4, 1, 1), (4, 1, 2), (4, 2, 1), (5, 1, 1), (5, 2, 1), (6, 1, 1)]
private def triples19_29Other : List (ℕ × ℕ × ℕ) := [(1, 1, 2), (1, 1, 3), (1, 1, 4), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 2), (1, 4, 1), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 1), (2, 2, 2), (2, 3, 1), (3, 1, 2), (3, 1, 3), (3, 2, 1), (3, 2, 2), (3, 3, 1), (4, 1, 1), (4, 1, 2), (4, 2, 1), (5, 1, 1), (5, 2, 1), (6, 1, 1)]
private def triples19_31 : List (ℕ × ℕ × ℕ) := [(1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 2), (1, 4, 1), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 1), (2, 2, 2), (2, 3, 1), (3, 1, 1), (3, 1, 2), (3, 2, 1), (3, 3, 1), (4, 1, 1), (4, 1, 2), (4, 2, 1), (5, 1, 1), (6, 1, 1)]
private def triples19_31Other : List (ℕ × ℕ × ℕ) := [(1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 1), (1, 2, 2), (1, 2, 3), (1, 3, 1), (1, 3, 2), (1, 4, 1), (2, 1, 1), (2, 1, 2), (2, 1, 3), (2, 2, 1), (2, 2, 2), (2, 3, 1), (3, 1, 2), (3, 2, 1), (3, 3, 1), (4, 1, 1), (4, 1, 2), (4, 2, 1), (5, 1, 1), (6, 1, 1)]

private lemma checkBaseDivs_q13 :
    pairs13.all (fun p => checkBaseDivs seed13 19 [(3, 10), (7, p.1), (13, p.2)]) = true := by decide +kernel
private lemma checkBaseDivs_q17 :
    pairs17.all (fun p => checkBaseDivs seed17 24 [(3, 10), (7, p.1), (17, p.2)]) = true := by decide +kernel
private lemma checkBaseDivs_q23 :
    pairs23.all (fun p => checkBaseDivs seed23 19 [(3, 10), (7, p.1), (23, p.2)]) = true := by decide +kernel
private lemma checkBaseDivs_q19c :
    pairs19c.all (fun p => checkBaseDivs seed19 46 [(3, 10), (7, p.1), (19, p.2)]) = true := by decide +kernel
private lemma checkBaseDivs_q29 :
    pairs29.all (fun p => checkBaseDivs seed29 27 [(3, 10), (7, p.1), (29, p.2)]) = true := by decide +kernel
private lemma checkBaseDivs_q31 :
    pairs31.all (fun p => checkBaseDivs seed31 55 [(3, 10), (7, p.1), (31, p.2)]) = true := by decide +kernel
private lemma checkBaseDivs_q37 :
    pairs37.all (fun p => checkBaseDivs seed37 43 [(3, 10), (7, p.1), (37, p.2)]) = true := by decide +kernel
private lemma checkBaseDivs_q41 :
    pairs41.all (fun p => checkBaseDivs seed41 27 [(3, 10), (7, p.1), (41, p.2)]) = true := by decide +kernel

private lemma checkBaseDivs_t19_29 :
    triples19_29.all (fun t => checkBaseDivs seed19_29 19 [(3, 10), (7, t.1), (19, t.2.1), (29, t.2.2)]) = true := by
  decide +kernel

private lemma checkBaseDivs_t19_31 :
    triples19_31.all (fun t => checkBaseDivs seed19_31 46 [(3, 10), (7, t.1), (19, t.2.1), (31, t.2.2)]) = true := by
  decide +kernel

private def checkBase2 (q modN maxD dropIdx : ℕ) (evMiss : List ℕ) (e7 eq : ℕ) : Bool :=
  let d0 := 3 ^ 10 * 7 ^ e7 * q ^ eq
  let s0 := sigmaPE 3 10 * sigmaPE 7 e7 * sigmaPE q eq
  if 2 * d0 ≤ s0 then true
  else if !gcdOk modN evMiss s0 then true
  else checkPrefix modN evMiss maxD 6 (primesNo23.drop dropIdx) [] d0 s0

private def checkBase3 (q r modN maxD dropIdx : ℕ) (evMiss : List ℕ) (e7 eq er : ℕ) : Bool :=
  let d0 := 3 ^ 10 * 7 ^ e7 * q ^ eq * r ^ er
  let s0 := sigmaPE 3 10 * sigmaPE 7 e7 * sigmaPE q eq * sigmaPE r er
  if 2 * d0 ≤ s0 then true
  else if !gcdOk modN evMiss s0 then true
  else checkPrefix modN evMiss maxD 5 (primesNo23.drop dropIdx) [] d0 s0

-- 1. Q13 DFS (78,664 calls: 2,195 in other23 + 4 chunks of (1, 2))
private lemma dfs_q13_other :
    pairs13Other.all (fun p => checkBase2 13 (81 * 7 * 13) 18 0 ev13 p.1 p.2) = true := by decide +kernel
private lemma dfs_q13_1_2_c1 :
    checkPrefixHead (81 * 7 * 13) ev13 18 2 6 primesNo23 [] (3 ^ 10 * 7 * 13 ^ 2)
      (sigmaPE 3 10 * sigmaPE 7 1 * sigmaPE 13 2) = true := by decide +kernel
private lemma dfs_q13_1_2_c2 :
    checkPrefixHead (81 * 7 * 13) ev13 18 1 6 (primesNo23.drop 2) [] (3 ^ 10 * 7 * 13 ^ 2)
      (sigmaPE 3 10 * sigmaPE 7 1 * sigmaPE 13 2) = true := by decide +kernel
private lemma dfs_q13_1_2_c3 :
    checkPrefixHead (81 * 7 * 13) ev13 18 1 6 (primesNo23.drop 3) [] (3 ^ 10 * 7 * 13 ^ 2)
      (sigmaPE 3 10 * sigmaPE 7 1 * sigmaPE 13 2) = true := by decide +kernel
private lemma dfs_q13_1_2_c4 :
    checkPrefix (81 * 7 * 13) ev13 18 6 (primesNo23.drop 4) [] (3 ^ 10 * 7 * 13 ^ 2)
      (sigmaPE 3 10 * sigmaPE 7 1 * sigmaPE 13 2) = true := by decide +kernel

private lemma dfs_q13_1_2 : checkBase2 13 (81 * 7 * 13) 18 0 ev13 1 2 = true := by
  set d0 := 3 ^ 10 * 7 * 13 ^ 2
  set s0 := sigmaPE 3 10 * sigmaPE 7 1 * sigmaPE 13 2
  have h3 : checkPrefix (81 * 7 * 13) ev13 18 6 (primesNo23.drop 3) [] d0 s0 = true := by
    have hd : (primesNo23.drop 3).drop 1 = primesNo23.drop 4 := by simp [List.drop_drop]
    exact checkPrefix_of_head_and_drop _ _ _ 1 6 (primesNo23.drop 3) [] d0 s0 dfs_q13_1_2_c3 (hd ▸ dfs_q13_1_2_c4)
  have h2 : checkPrefix (81 * 7 * 13) ev13 18 6 (primesNo23.drop 2) [] d0 s0 = true := by
    have hd : (primesNo23.drop 2).drop 1 = primesNo23.drop 3 := by simp [List.drop_drop]
    exact checkPrefix_of_head_and_drop _ _ _ 1 6 (primesNo23.drop 2) [] d0 s0 dfs_q13_1_2_c2 (hd ▸ h3)
  have h0 : checkPrefix (81 * 7 * 13) ev13 18 6 primesNo23 [] d0 s0 = true :=
    checkPrefix_of_head_and_drop _ _ _ 2 6 primesNo23 [] d0 s0 dfs_q13_1_2_c1 h2
  unfold checkBase2
  have hd_eq : 3 ^ 10 * 7 ^ 1 * 13 ^ 2 = d0 := by simp [d0]
  change (if 2 * (3 ^ 10 * 7 ^ 1 * 13 ^ 2) ≤ s0 then true
    else if !gcdOk (81 * 7 * 13) ev13 s0 then true
    else checkPrefix (81 * 7 * 13) ev13 18 6 (primesNo23.drop 0) [] (3 ^ 10 * 7 ^ 1 * 13 ^ 2) s0) = true
  rw [hd_eq, List.drop_zero]
  have hc1 : ¬ (2 * d0 ≤ s0) := by decide +kernel
  have hc2 : gcdOk (81 * 7 * 13) ev13 s0 = true := by decide +kernel
  simp only [hc1, hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact h0

-- 2. Q17 DFS (48,525 calls: 3,045 in other18 + 2 chunks of (1, 2))
private lemma dfs_q17_other :
    pairs17Other.all (fun p => checkBase2 17 (81 * 7 * 17) 14 1 ev17 p.1 p.2) = true := by decide +kernel
private lemma dfs_q17_1_2_c1 :
    checkPrefixHead (81 * 7 * 17) ev17 14 1 6 (primesNo23.drop 1) [] (3 ^ 10 * 7 * 17 ^ 2)
      (sigmaPE 3 10 * sigmaPE 7 1 * sigmaPE 17 2) = true := by decide +kernel
private lemma dfs_q17_1_2_c2 :
    checkPrefix (81 * 7 * 17) ev17 14 6 (primesNo23.drop 2) [] (3 ^ 10 * 7 * 17 ^ 2)
      (sigmaPE 3 10 * sigmaPE 7 1 * sigmaPE 17 2) = true := by decide +kernel

private lemma dfs_q17_1_2 : checkBase2 17 (81 * 7 * 17) 14 1 ev17 1 2 = true := by
  set d0 := 3 ^ 10 * 7 * 17 ^ 2
  set s0 := sigmaPE 3 10 * sigmaPE 7 1 * sigmaPE 17 2
  have h0 : checkPrefix (81 * 7 * 17) ev17 14 6 (primesNo23.drop 1) [] d0 s0 = true := by
    have hd : (primesNo23.drop 1).drop 1 = primesNo23.drop 2 := by simp
    exact checkPrefix_of_head_and_drop _ _ _ 1 6 (primesNo23.drop 1) [] d0 s0 dfs_q17_1_2_c1 (hd ▸ dfs_q17_1_2_c2)
  unfold checkBase2
  have hd_eq : 3 ^ 10 * 7 ^ 1 * 17 ^ 2 = d0 := by simp [d0]
  change (if 2 * (3 ^ 10 * 7 ^ 1 * 17 ^ 2) ≤ s0 then true
    else if !gcdOk (81 * 7 * 17) ev17 s0 then true
    else checkPrefix (81 * 7 * 17) ev17 14 6 (primesNo23.drop 1) [] (3 ^ 10 * 7 ^ 1 * 17 ^ 2) s0) = true
  rw [hd_eq]
  have hc1 : ¬ (2 * d0 ≤ s0) := by decide +kernel
  have hc2 : gcdOk (81 * 7 * 17) ev17 s0 = true := by decide +kernel
  simp only [hc1, hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact h0

-- 3. Q19+Q29 DFS (37,570 calls in 3 balanced chunks)
private lemma dfs_q19_29_111 : checkBase3 19 29 (81 * 7 * 19 * 29) 18 3 ev19_29 1 1 1 = true := by decide +kernel
private lemma dfs_q19_29_311 : checkBase3 19 29 (81 * 7 * 19 * 29) 18 3 ev19_29 3 1 1 = true := by decide +kernel
private lemma dfs_q19_29_other :
    triples19_29Other.all (fun t => checkBase3 19 29 (81 * 7 * 19 * 29) 18 3 ev19_29 t.1 t.2.1 t.2.2) = true := by
  decide +kernel

-- 4. Q19+Q31 DFS (17,123 calls in 2 balanced chunks)
private lemma dfs_q19_31_311 : checkBase3 19 31 (81 * 7 * 19 * 31) 18 4 ev19_31 3 1 1 = true := by decide +kernel
private lemma dfs_q19_31_other :
    triples19_31Other.all (fun t => checkBase3 19 31 (81 * 7 * 19 * 31) 18 4 ev19_31 t.1 t.2.1 t.2.2) = true := by
  decide +kernel

-- 5. Q19_c33 (6,054), Q29 (6,539), Q31 (1,440), Q37 (119), Q41 (11)
private lemma dfs_q19c :
    pairs19c.all (fun p => checkBase2 19 (81 * 7 * 19) 42 4 ev19 p.1 p.2) = true := by decide +kernel
private lemma dfs_q29 :
    pairs29.all (fun p => checkBase2 29 (81 * 7 * 29) 26 3 ev29 p.1 p.2) = true := by decide +kernel
private lemma dfs_q31 :
    pairs31.all (fun p => checkBase2 31 (81 * 7 * 31) 54 4 ev31 p.1 p.2) = true := by decide +kernel
private lemma dfs_q37 :
    pairs37.all (fun p => checkBase2 37 (81 * 7 * 37) 42 5 ev37 p.1 p.2) = true := by decide +kernel
private lemma dfs_q41 :
    pairs41.all (fun p => checkBase2 41 (81 * 7 * 41) 26 6 ev41 p.1 p.2) = true := by decide +kernel

private lemma mem_pairs_of_bound {L : List (ℕ × ℕ)} {q minE7 maxE7 maxEq minTail e7 eq : ℕ}
    (hchk : (List.range (maxE7 + 1)).all (fun a =>
      (List.range (maxEq + 1)).all fun b =>
        !(decide (minE7 ≤ a) && decide (1 ≤ b) &&
          decide (3 ^ 10 * 7 ^ a * q ^ b * minTail < BOUND)) || L.contains (a, b)) = true)
    (he7_lo : minE7 ≤ e7) (heq_lo : 1 ≤ eq)
    (h7_cap : BOUND ≤ 3 ^ 10 * 7 ^ (maxE7 + 1) * q * minTail)
    (hq_cap : BOUND ≤ 3 ^ 10 * 7 ^ minE7 * q ^ (maxEq + 1) * minTail)
    (hq_pos : 0 < q)
    (hlt : 3 ^ 10 * 7 ^ e7 * q ^ eq * minTail < BOUND) :
    (e7, eq) ∈ L := by
  have he7_hi : e7 ≤ maxE7 := by
    by_contra hgt
    have h7 : 7 ^ (maxE7 + 1) ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) (by omega)
    have hq : q ≤ q ^ eq := Nat.le_self_pow (by omega) q
    have hle := Nat.mul_le_mul_right minTail (Nat.mul_le_mul (Nat.mul_le_mul_left (3 ^ 10) h7) hq)
    omega
  have heq_hi : eq ≤ maxEq := by
    by_contra hgt
    have h7 : 7 ^ minE7 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) he7_lo
    have hq : q ^ (maxEq + 1) ≤ q ^ eq := Nat.pow_le_pow_right hq_pos (by omega)
    have hle := Nat.mul_le_mul_right minTail (Nat.mul_le_mul (Nat.mul_le_mul_left (3 ^ 10) h7) hq)
    omega
  have h1 := (List.all_eq_true.mp hchk) e7 (List.mem_range.mpr (by omega))
  have h2 := (List.all_eq_true.mp h1) eq (List.mem_range.mpr (by omega))
  simp only [he7_lo, heq_lo, hlt, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    List.contains_eq_mem, decide_eq_true_eq] at h2
  exact h2

private lemma mem_triples_of_bound {L : List (ℕ × ℕ × ℕ)} {q r maxE7 maxEq maxEr minTail e7 eq er : ℕ}
    (hchk : (List.range (maxE7 + 1)).all (fun a =>
      (List.range (maxEq + 1)).all fun b =>
        (List.range (maxEr + 1)).all fun c =>
          !(decide (1 ≤ a) && decide (1 ≤ b) && decide (1 ≤ c) &&
            decide (3 ^ 10 * 7 ^ a * q ^ b * r ^ c * minTail < BOUND)) || L.contains (a, b, c)) = true)
    (he7_lo : 1 ≤ e7) (heq_lo : 1 ≤ eq) (her_lo : 1 ≤ er)
    (h7_cap : BOUND ≤ 3 ^ 10 * 7 ^ (maxE7 + 1) * q * r * minTail)
    (hq_cap : BOUND ≤ 3 ^ 10 * 7 * q ^ (maxEq + 1) * r * minTail)
    (hr_cap : BOUND ≤ 3 ^ 10 * 7 * q * r ^ (maxEr + 1) * minTail)
    (hq_pos : 0 < q) (hr_pos : 0 < r)
    (hlt : 3 ^ 10 * 7 ^ e7 * q ^ eq * r ^ er * minTail < BOUND) :
    (e7, eq, er) ∈ L := by
  have h7_1 : 7 ≤ 7 ^ e7 := Nat.le_self_pow (by omega) 7
  have hq_1 : q ≤ q ^ eq := Nat.le_self_pow (by omega) q
  have hr_1 : r ≤ r ^ er := Nat.le_self_pow (by omega) r
  have he7_hi : e7 ≤ maxE7 := by
    by_contra hgt
    have h7 : 7 ^ (maxE7 + 1) ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) (by omega)
    have hle := Nat.mul_le_mul_right minTail (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (3 ^ 10) h7) hq_1) hr_1)
    omega
  have heq_hi : eq ≤ maxEq := by
    by_contra hgt
    have hq : q ^ (maxEq + 1) ≤ q ^ eq := Nat.pow_le_pow_right hq_pos (by omega)
    have hle := Nat.mul_le_mul_right minTail (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (3 ^ 10) h7_1) hq) hr_1)
    omega
  have her_hi : er ≤ maxEr := by
    by_contra hgt
    have hr : r ^ (maxEr + 1) ≤ r ^ er := Nat.pow_le_pow_right hr_pos (by omega)
    have hle := Nat.mul_le_mul_right minTail (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (3 ^ 10) h7_1) hq_1) hr)
    omega
  have h1 := (List.all_eq_true.mp hchk) e7 (List.mem_range.mpr (by omega))
  have h2 := (List.all_eq_true.mp h1) eq (List.mem_range.mpr (by omega))
  have h3 := (List.all_eq_true.mp h2) er (List.mem_range.mpr (by omega))
  simp only [he7_lo, heq_lo, her_lo, hlt, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    List.contains_eq_mem, decide_eq_true_eq] at h3
  exact h3

private lemma map_prod_pair_one :
    ∀ L : List (ℕ × ℕ), ((L.map fun z => (z.1, 1)).map fun z => z.1 ^ z.2).prod = (L.map fun z => z.1).prod
  | [] => rfl
  | a :: as => by simp only [List.map_cons, List.prod_cons, pow_one, map_prod_pair_one as]

-- Generic 3-prime-base branch closer (for Q13, Q17, Q19c, Q29, Q31, Q37, Q41)
private lemma closeBranch2 {q L maxD dropIdx pStart : ℕ} {seed evMiss : List ℕ}
    {e7 eq : ℕ} {ys : List (ℕ × ℕ)}
    (hqP : q.Prime) (hqOdd : Odd q) (hq13 : 13 ≤ q) (hL55 : L ≤ 55)
    (he7_lo : 1 ≤ e7) (heq_lo : 1 ≤ eq) (hlen6 : ys.length = 6)
    (hseed_ok : checkInc seed = true ∧ checkSeed seed L evMiss = true)
    (hev_ok : evMiss.all (fun m => decide (m ≤ maxD) && decide (4914 % m = 0)) = true)
    (hhead_eq : (primesNo23.drop dropIdx).head? = some pStart)
    (hpStart17 : 17 ≤ pStart)
    (hys_P : ∀ y ∈ ys, y.1.Prime ∧ Odd y.1 ∧ pStart ≤ y.1 ∧ 1 ≤ y.2)
    (hpw_all : ([(3, 10), (7, e7), (q, eq)] ++ ys).Pairwise (fun x y => x.1 < y.1))
    (hdiv_chk : checkBaseDivs seed L [(3, 10), (7, e7), (q, eq)] = true)
    (hn : (([(3, 10), (7, e7), (q, eq)] ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod < BOUND)
    (hweird : (([(3, 10), (7, e7), (q, eq)] ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod.Weird)
    (hdef : ∀ d ∈ (([(3, 10), (7, e7), (q, eq)] ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod.properDivisors, d.Deficient)
    (hdfs : checkBase2 q (81 * 7 * q) maxD dropIdx evMiss e7 eq = true) :
    False := by
  set base : List (ℕ × ℕ) := [(3, 10), (7, e7), (q, eq)]
  have hM'_eq : (base.map fun x => x.1 ^ x.2).prod = 3 ^ 10 * 7 ^ e7 * q ^ eq := by
    simp only [base, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
  have hs0_eq : (base.map fun x => sigmaPE x.1 x.2).prod = sigmaPE 3 10 * sigmaPE 7 e7 * sigmaPE q eq := by
    simp only [base, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
  have hP_all : ∀ x ∈ base ++ ys, x.1.Prime := by
    intro x hx; rcases List.mem_append.mp hx with hb | hy
    · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · dsimp only; decide
      · dsimp only; decide
      · exact hqP
    · exact (hys_P x hy).1
  have hodd_all : ∀ x ∈ base ++ ys, Odd x.1 := by
    intro x hx; rcases List.mem_append.mp hx with hb | hy
    · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact ⟨1, by dsimp only; decide⟩
      · exact ⟨3, by dsimp only; decide⟩
      · exact hqOdd
    · exact (hys_P x hy).2.1
  have he1_all : ∀ x ∈ base ++ ys, 1 ≤ x.2 := by
    intro x hx; rcases List.mem_append.mp hx with hb | hy
    · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> omega
    · exact (hys_P x hy).2.2.2
  have hys_pw : ys.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hpw_all).2.1
  have hpw_ne : (base ++ ys).Pairwise (fun x y => x.1 ≠ y.1) := hpw_all.imp fun h => Nat.ne_of_lt h
  have hbase_cop : ∀ y ∈ ys, Nat.Coprime (base.map fun x => x.1 ^ x.2).prod y.1 := by
    intro y hy; rw [hM'_eq]
    have hyP := (hys_P y hy).1
    have hlt_b := (List.pairwise_append.mp hpw_all).2.2
    have h3 : Nat.Coprime (3 ^ 10) y.1 :=
      Nat.Coprime.pow_left 10 ((Nat.coprime_primes (by decide) hyP).mpr (Nat.ne_of_lt (hlt_b (3, 10) (by simp [base]) y hy)))
    have h7 : Nat.Coprime (7 ^ e7) y.1 :=
      Nat.Coprime.pow_left e7 ((Nat.coprime_primes (by decide) hyP).mpr (Nat.ne_of_lt (hlt_b (7, e7) (by simp [base]) y hy)))
    have hq : Nat.Coprime (q ^ eq) y.1 :=
      Nat.Coprime.pow_left eq ((Nat.coprime_primes hqP hyP).mpr (Nat.ne_of_lt (hlt_b (q, eq) (by simp [base]) y hy)))
    exact (h3.mul_left h7).mul_left hq
  have hM'_ge : 5373459 * 17 ^ 0 ≤ (base.map fun x => x.1 ^ x.2).prod := by
    rw [hM'_eq, pow_zero, mul_one, show (5373459 : ℕ) = 3 ^ 10 * 7 * 13 by decide]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left (3 ^ 10) (Nat.le_self_pow (by omega) 7))
      (le_trans hq13 (Nat.le_self_pow (by omega) q))
  have hmodN_dvd : 81 * 7 * q ∣ (base.map fun x => x.1 ^ x.2).prod := by
    rw [hM'_eq]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (by decide : 81 ∣ 3 ^ 10) (dvd_pow_self 7 (by omega))) (dvd_pow_self q (by omega))
  have h23_s0 : 23 ∣ (base.map fun x => sigmaPE x.1 x.2).prod := by
    rw [hs0_eq]; exact dvd_trans (by decide : 23 ∣ sigmaPE 3 10) ⟨sigmaPE 7 e7 * sigmaPE q eq, by ring⟩
  have hseed := checkSeed_sound hseed_ok.1 hseed_ok.2
  have hcov0 := checkBaseDivs_sound hseed.1 hseed.2.1 hseed.2.2.1 hdiv_chk
  have hev_prop : ∀ m ∈ evMiss, m ≤ maxD ∧ m ∣ 4914 := by
    intro m hm; have h1 := (List.all_eq_true.mp hev_ok) m hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1, Nat.dvd_of_mod_eq_zero h1.2⟩
  have hys_hd : ∀ p ∈ (primesNo23.drop dropIdx).head?, ∀ y ∈ ys.head?, p ≤ y.1 := by
    intro p hp y hy; rw [hhead_eq, Option.mem_some_iff] at hp; subst hp
    exact (hys_P y (List.mem_of_head? hy)).2.2.1
  have hnsq : (∀ x ∈ base ++ ys, 2 ≤ x.2) → BOUND ≤ ((base ++ ys).map fun x => x.1 ^ x.2).prod := by
    intro hall
    have he7_2 : 2 ≤ e7 := hall (7, e7) (List.mem_append_left _ (by simp [base]))
    have heq_2 : 2 ≤ eq := hall (q, eq) (List.mem_append_left _ (by simp [base]))
    have hys_2 : ∀ y ∈ ys, 2 ≤ y.2 := fun y hy => hall y (List.mem_append_right _ hy)
    have h17_6 : 17 ^ 6 ≤ (ys.map fun z => z.1).prod := by
      have h1 := pow_length_le_prod (L := ys.map fun z => (z.1, 1)) (m := 17) (fun z hz => by
        rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩; exact ⟨by have := (hys_P w hw).2.2.1; omega, le_refl 1⟩)
      rw [List.length_map, hlen6, map_prod_pair_one ys] at h1; exact h1
    have hP_sq : (17 ^ 6) ^ 2 ≤ (ys.map fun z => z.1 ^ z.2).prod :=
      le_trans (Nat.pow_le_pow_left h17_6 2) (sq_le_prod_of_ge2 ys hys_2)
    have hM_sq : 3 ^ 10 * 7 ^ 2 * 13 ^ 2 ≤ (base.map fun x => x.1 ^ x.2).prod := by
      rw [hM'_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left (3 ^ 10) (Nat.pow_le_pow_right (by decide) he7_2))
        (le_trans (Nat.pow_le_pow_left hq13 2) (Nat.pow_le_pow_right hqP.pos heq_2))
    rw [List.map_append, List.prod_append]
    exact le_trans (by decide +kernel : BOUND ≤ 3 ^ 10 * 7 ^ 2 * 13 ^ 2 * (17 ^ 6) ^ 2) (Nat.mul_le_mul hM_sq hP_sq)
  have hchk : checkPrefix (81 * 7 * q) evMiss maxD ys.length (primesNo23.drop dropIdx) []
      (base.map fun x => x.1 ^ x.2).prod (base.map fun x => sigmaPE x.1 x.2).prod = true := by
    rw [hlen6, hM'_eq, hs0_eq]
    unfold checkBase2 at hdfs
    by_cases h1 : 2 * (3 ^ 10 * 7 ^ e7 * q ^ eq) ≤ sigmaPE 3 10 * sigmaPE 7 e7 * sigmaPE q eq
    · exfalso
      have hM'_pos : 0 < 3 ^ 10 * 7 ^ e7 * q ^ eq :=
        Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _)) (pow_pos hqP.pos _)
      have hP_gt1 : 1 < (ys.map fun x => x.1 ^ x.2).prod := by
        have h17 : 17 ^ 6 ≤ (ys.map fun x => x.1 ^ x.2).prod := by
          rw [← hlen6]; exact pow_length_le_prod (fun z hz => ⟨by have := (hys_P z hz).2.2.1; omega, (hys_P z hz).2.2.2⟩)
        exact lt_of_lt_of_le (by decide : 1 < 17 ^ 6) h17
      have hM'_prop : 3 ^ 10 * 7 ^ e7 * q ^ eq ∈
          (([(3, 10), (7, e7), (q, eq)] ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod.properDivisors := by
        rw [List.map_append, List.prod_append, ← hM'_eq]
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (hM'_eq.symm ▸ hM'_pos) hP_gt1⟩
      have hsig0 : ∑ m ∈ (3 ^ 10 * 7 ^ e7 * q ^ eq).divisors, m = sigmaPE 3 10 * sigmaPE 7 e7 * sigmaPE q eq := by
        rw [← hM'_eq, ← hs0_eq]
        exact sum_divisors_pair_list base (fun x hx => hP_all x (List.mem_append_left _ hx))
          (List.pairwise_append.mp hpw_ne).1
      have hlt := sum_divisors_lt_two_mul_of_deficient hM'_pos (hdef _ hM'_prop)
      omega
    · simp only [h1, ↓reduceIte] at hdfs
      by_cases h2 : gcdOk (81 * 7 * q) evMiss (sigmaPE 3 10 * sigmaPE 7 e7 * sigmaPE q eq) = false
      · exfalso
        obtain ⟨hΔ_mem, _, hsig_n⟩ := force_delta_in_evMiss hL55 (by omega) hP_all hpw_ne hys_pw
          hodd_all he1_all (fun y hy => by have := (hys_P y hy).2.2.1; omega) hM'_ge hbase_cop hcov0 hseed.2.2.2 hnsq hn hweird
        set n := ((base ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod
        have hn_eq : n = (base.map fun x => x.1 ^ x.2).prod * (ys.map fun x => x.1 ^ x.2).prod := by
          simp only [n, List.map_append, List.prod_append]
        have hs0_dvd : (base.map fun x => sigmaPE x.1 x.2).prod ∣ ∑ m ∈ n.divisors, m := ⟨_, hsig_n⟩
        have hg_Δ : Nat.gcd (sigmaPE 3 10 * sigmaPE 7 e7 * sigmaPE q eq) (81 * 7 * q) ∣ (∑ m ∈ n.divisors, m) - 2 * n := by
          apply Nat.dvd_sub
          · exact dvd_trans (Nat.gcd_dvd_left _ _) (hs0_eq ▸ hs0_dvd)
          · exact dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right (dvd_trans hmodN_dvd ⟨_, hn_eq⟩) 2)
        have htrue : gcdOk (81 * 7 * q) evMiss (sigmaPE 3 10 * sigmaPE 7 e7 * sigmaPE q eq) = true := by
          simp only [gcdOk, List.any_eq_true, decide_eq_true_eq]
          exact ⟨_, hΔ_mem, Nat.mod_eq_zero_of_dvd hg_Δ⟩
        rw [htrue] at h2; cases h2
      · have h2t : gcdOk (81 * 7 * q) evMiss (sigmaPE 3 10 * sigmaPE 7 e7 * sigmaPE q eq) = true :=
          Bool.eq_true_of_not_eq_false h2
        simp only [h2t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdfs
        exact hdfs
  exact closeBox_core hL55 (by omega) (by omega) hP_all hpw_ne hys_pw hodd_all he1_all
    (fun y hy => by have := (hys_P y hy).2.2.1; omega) hys_hd hM'_ge hbase_cop hmodN_dvd h23_s0
    hcov0 hseed.2.2.2 hev_prop hnsq hn hweird hdef hchk

-- Generic 4-prime-base branch closer (for Q19+Q29 and Q19+Q31)
private lemma closeBranch3 {q r L maxD dropIdx pStart : ℕ} {seed evMiss : List ℕ}
    {e7 eq er : ℕ} {ys : List (ℕ × ℕ)}
    (hqP : q.Prime) (hqOdd : Odd q) (hrP : r.Prime) (hrOdd : Odd r) (hqr_ge : 5373459 * 17 ≤ 3 ^ 10 * 7 * q * r)
    (hL55 : L ≤ 55) (he7_lo : 1 ≤ e7) (heq_lo : 1 ≤ eq) (her_lo : 1 ≤ er)
    (hlen5 : ys.length = 5)
    (hseed_ok : checkInc seed = true ∧ checkSeed seed L evMiss = true)
    (hev_ok : evMiss.all (fun m => decide (m ≤ maxD) && decide (4914 % m = 0)) = true)
    (hhead_eq : (primesNo23.drop dropIdx).head? = some pStart)
    (hpStart17 : 17 ≤ pStart)
    (hys_P : ∀ y ∈ ys, y.1.Prime ∧ Odd y.1 ∧ pStart ≤ y.1 ∧ 1 ≤ y.2)
    (hpw_all : ([(3, 10), (7, e7), (q, eq), (r, er)] ++ ys).Pairwise (fun x y => x.1 < y.1))
    (hdiv_chk : checkBaseDivs seed L [(3, 10), (7, e7), (q, eq), (r, er)] = true)
    (hn : (([(3, 10), (7, e7), (q, eq), (r, er)] ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod < BOUND)
    (hweird : (([(3, 10), (7, e7), (q, eq), (r, er)] ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod.Weird)
    (hdef : ∀ d ∈ (([(3, 10), (7, e7), (q, eq), (r, er)] ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod.properDivisors, d.Deficient)
    (hdfs : checkBase3 q r (81 * 7 * q * r) maxD dropIdx evMiss e7 eq er = true) :
    False := by
  set base : List (ℕ × ℕ) := [(3, 10), (7, e7), (q, eq), (r, er)]
  have hM'_eq : (base.map fun x => x.1 ^ x.2).prod = 3 ^ 10 * 7 ^ e7 * q ^ eq * r ^ er := by
    simp only [base, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
  have hs0_eq : (base.map fun x => sigmaPE x.1 x.2).prod = sigmaPE 3 10 * sigmaPE 7 e7 * sigmaPE q eq * sigmaPE r er := by
    simp only [base, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
  have hP_all : ∀ x ∈ base ++ ys, x.1.Prime := by
    intro x hx; rcases List.mem_append.mp hx with hb | hy
    · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · dsimp only; decide
      · dsimp only; decide
      · exact hqP
      · exact hrP
    · exact (hys_P x hy).1
  have hodd_all : ∀ x ∈ base ++ ys, Odd x.1 := by
    intro x hx; rcases List.mem_append.mp hx with hb | hy
    · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact ⟨1, by dsimp only; decide⟩
      · exact ⟨3, by dsimp only; decide⟩
      · exact hqOdd
      · exact hrOdd
    · exact (hys_P x hy).2.1
  have he1_all : ∀ x ∈ base ++ ys, 1 ≤ x.2 := by
    intro x hx; rcases List.mem_append.mp hx with hb | hy
    · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> omega
    · exact (hys_P x hy).2.2.2
  have hys_pw : ys.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hpw_all).2.1
  have hpw_ne : (base ++ ys).Pairwise (fun x y => x.1 ≠ y.1) := hpw_all.imp fun h => Nat.ne_of_lt h
  have hbase_cop : ∀ y ∈ ys, Nat.Coprime (base.map fun x => x.1 ^ x.2).prod y.1 := by
    intro y hy; rw [hM'_eq]
    have hyP := (hys_P y hy).1
    have hlt_b := (List.pairwise_append.mp hpw_all).2.2
    have h3 : Nat.Coprime (3 ^ 10) y.1 :=
      Nat.Coprime.pow_left 10 ((Nat.coprime_primes (by decide) hyP).mpr (Nat.ne_of_lt (hlt_b (3, 10) (by simp [base]) y hy)))
    have h7 : Nat.Coprime (7 ^ e7) y.1 :=
      Nat.Coprime.pow_left e7 ((Nat.coprime_primes (by decide) hyP).mpr (Nat.ne_of_lt (hlt_b (7, e7) (by simp [base]) y hy)))
    have hq : Nat.Coprime (q ^ eq) y.1 :=
      Nat.Coprime.pow_left eq ((Nat.coprime_primes hqP hyP).mpr (Nat.ne_of_lt (hlt_b (q, eq) (by simp [base]) y hy)))
    have hr : Nat.Coprime (r ^ er) y.1 :=
      Nat.Coprime.pow_left er ((Nat.coprime_primes hrP hyP).mpr (Nat.ne_of_lt (hlt_b (r, er) (by simp [base]) y hy)))
    exact ((h3.mul_left h7).mul_left hq).mul_left hr
  have hM'_ge : 5373459 * 17 ^ 1 ≤ (base.map fun x => x.1 ^ x.2).prod := by
    rw [hM'_eq, pow_one]
    exact le_trans hqr_ge (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (3 ^ 10) (Nat.le_self_pow (by omega) 7))
      (Nat.le_self_pow (by omega) q)) (Nat.le_self_pow (by omega) r))
  have hmodN_dvd : 81 * 7 * q * r ∣ (base.map fun x => x.1 ^ x.2).prod := by
    rw [hM'_eq]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (by decide : 81 ∣ 3 ^ 10) (dvd_pow_self 7 (by omega)))
      (dvd_pow_self q (by omega))) (dvd_pow_self r (by omega))
  have h23_s0 : 23 ∣ (base.map fun x => sigmaPE x.1 x.2).prod := by
    rw [hs0_eq]; exact dvd_trans (by decide : 23 ∣ sigmaPE 3 10) ⟨sigmaPE 7 e7 * sigmaPE q eq * sigmaPE r er, by ring⟩
  have hseed := checkSeed_sound hseed_ok.1 hseed_ok.2
  have hcov0 := checkBaseDivs_sound hseed.1 hseed.2.1 hseed.2.2.1 hdiv_chk
  have hev_prop : ∀ m ∈ evMiss, m ≤ maxD ∧ m ∣ 4914 := by
    intro m hm; have h1 := (List.all_eq_true.mp hev_ok) m hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact ⟨h1.1, Nat.dvd_of_mod_eq_zero h1.2⟩
  have hys_hd : ∀ p ∈ (primesNo23.drop dropIdx).head?, ∀ y ∈ ys.head?, p ≤ y.1 := by
    intro p hp y hy; rw [hhead_eq, Option.mem_some_iff] at hp; subst hp
    exact (hys_P y (List.mem_of_head? hy)).2.2.1
  have hnsq : (∀ x ∈ base ++ ys, 2 ≤ x.2) → BOUND ≤ ((base ++ ys).map fun x => x.1 ^ x.2).prod := by
    intro hall
    have hys_2 : ∀ y ∈ ys, 2 ≤ y.2 := fun y hy => hall y (List.mem_append_right _ hy)
    have h17_5 : 17 ^ 5 ≤ (ys.map fun z => z.1).prod := by
      have h1 := pow_length_le_prod (L := ys.map fun z => (z.1, 1)) (m := 17) (fun z hz => by
        rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩; exact ⟨by have := (hys_P w hw).2.2.1; omega, le_refl 1⟩)
      rw [List.length_map, hlen5, map_prod_pair_one ys] at h1; exact h1
    have hP_sq : (17 ^ 5) ^ 2 ≤ (ys.map fun z => z.1 ^ z.2).prod :=
      le_trans (Nat.pow_le_pow_left h17_5 2) (sq_le_prod_of_ge2 ys hys_2)
    have he7_2 : 2 ≤ e7 := hall (7, e7) (List.mem_append_left _ (by simp [base]))
    have hM_sq2 : 5373459 * 17 * 7 ≤ (base.map fun x => x.1 ^ x.2).prod := by
      rw [hM'_eq]
      have h7 : 7 * 7 ≤ 7 ^ e7 := by rw [← sq]; exact Nat.pow_le_pow_right (by decide) he7_2
      have h1 : 3 ^ 10 * 7 * q * r * 7 ≤ 3 ^ 10 * 7 ^ e7 * q ^ eq * r ^ er := by
        calc
          3 ^ 10 * 7 * q * r * 7 = 3 ^ 10 * (7 * 7) * q * r := by ring
          _ ≤ 3 ^ 10 * 7 ^ e7 * q ^ eq * r ^ er :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (3 ^ 10) h7) (Nat.le_self_pow (by omega) q))
              (Nat.le_self_pow (by omega) r)
      exact le_trans (Nat.mul_le_mul_right 7 hqr_ge) h1
    rw [List.map_append, List.prod_append]
    exact le_trans (by decide +kernel : BOUND ≤ 5373459 * 17 * 7 * (17 ^ 5) ^ 2) (Nat.mul_le_mul hM_sq2 hP_sq)
  have hchk : checkPrefix (81 * 7 * q * r) evMiss maxD ys.length (primesNo23.drop dropIdx) []
      (base.map fun x => x.1 ^ x.2).prod (base.map fun x => sigmaPE x.1 x.2).prod = true := by
    rw [hlen5, hM'_eq, hs0_eq]
    unfold checkBase3 at hdfs
    by_cases h1 : 2 * (3 ^ 10 * 7 ^ e7 * q ^ eq * r ^ er) ≤ sigmaPE 3 10 * sigmaPE 7 e7 * sigmaPE q eq * sigmaPE r er
    · exfalso
      have hM'_pos : 0 < 3 ^ 10 * 7 ^ e7 * q ^ eq * r ^ er :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _)) (pow_pos hqP.pos _)) (pow_pos hrP.pos _)
      have hP_gt1 : 1 < (ys.map fun x => x.1 ^ x.2).prod := by
        have h17 : 17 ^ 5 ≤ (ys.map fun x => x.1 ^ x.2).prod := by
          rw [← hlen5]; exact pow_length_le_prod (fun z hz => ⟨by have := (hys_P z hz).2.2.1; omega, (hys_P z hz).2.2.2⟩)
        exact lt_of_lt_of_le (by decide : 1 < 17 ^ 5) h17
      have hM'_prop : 3 ^ 10 * 7 ^ e7 * q ^ eq * r ^ er ∈
          (([(3, 10), (7, e7), (q, eq), (r, er)] ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod.properDivisors := by
        rw [List.map_append, List.prod_append, ← hM'_eq]
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right (hM'_eq.symm ▸ hM'_pos) hP_gt1⟩
      have hsig0 : ∑ m ∈ (3 ^ 10 * 7 ^ e7 * q ^ eq * r ^ er).divisors, m =
          sigmaPE 3 10 * sigmaPE 7 e7 * sigmaPE q eq * sigmaPE r er := by
        rw [← hM'_eq, ← hs0_eq]
        exact sum_divisors_pair_list base (fun x hx => hP_all x (List.mem_append_left _ hx))
          (List.pairwise_append.mp hpw_ne).1
      have hlt := sum_divisors_lt_two_mul_of_deficient hM'_pos (hdef _ hM'_prop)
      omega
    · simp only [h1, ↓reduceIte] at hdfs
      by_cases h2 : gcdOk (81 * 7 * q * r) evMiss (sigmaPE 3 10 * sigmaPE 7 e7 * sigmaPE q eq * sigmaPE r er) = false
      · exfalso
        obtain ⟨hΔ_mem, _, hsig_n⟩ := force_delta_in_evMiss hL55 (by omega) hP_all hpw_ne hys_pw
          hodd_all he1_all (fun y hy => by have := (hys_P y hy).2.2.1; omega) hM'_ge hbase_cop hcov0 hseed.2.2.2 hnsq hn hweird
        set n := ((base ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod
        have hn_eq : n = (base.map fun x => x.1 ^ x.2).prod * (ys.map fun x => x.1 ^ x.2).prod := by
          simp only [n, List.map_append, List.prod_append]
        have hs0_dvd : (base.map fun x => sigmaPE x.1 x.2).prod ∣ ∑ m ∈ n.divisors, m := ⟨_, hsig_n⟩
        have hg_Δ : Nat.gcd (sigmaPE 3 10 * sigmaPE 7 e7 * sigmaPE q eq * sigmaPE r er) (81 * 7 * q * r) ∣
            (∑ m ∈ n.divisors, m) - 2 * n := by
          apply Nat.dvd_sub
          · exact dvd_trans (Nat.gcd_dvd_left _ _) (hs0_eq ▸ hs0_dvd)
          · exact dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_right (dvd_trans hmodN_dvd ⟨_, hn_eq⟩) 2)
        have htrue : gcdOk (81 * 7 * q * r) evMiss (sigmaPE 3 10 * sigmaPE 7 e7 * sigmaPE q eq * sigmaPE r er) = true := by
          simp only [gcdOk, List.any_eq_true, decide_eq_true_eq]
          exact ⟨_, hΔ_mem, Nat.mod_eq_zero_of_dvd hg_Δ⟩
        rw [htrue] at h2; cases h2
      · have h2t : gcdOk (81 * 7 * q * r) evMiss (sigmaPE 3 10 * sigmaPE 7 e7 * sigmaPE q eq * sigmaPE r er) = true :=
          Bool.eq_true_of_not_eq_false h2
        simp only [h2t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdfs
        exact hdfs
  exact closeBox_core hL55 (by omega) (by omega) hP_all hpw_ne hys_pw hodd_all he1_all
    (fun y hy => by have := (hys_P y hy).2.2.1; omega) hys_hd hM'_ge hbase_cop hmodN_dvd h23_s0
    hcov0 hseed.2.2.2 hev_prop hnsq hn hweird hdef hchk

/- ### Section 6: Abundancy Exclusions, `23 ∣ n` Exclusion, and Main Dispatch -/

private lemma foldr_props :
    ∀ (ys : List (ℕ × ℕ)) (c : ℕ),
      ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) c →
      ∀ y ∈ ys, c ≤ y.1 ∧ y.1.Prime ∧ Odd y.1 ∧ 1 ≤ y.2
  | [], _, _, _, h => nomatch h
  | a :: rest, c, hf, y, hy => by
    simp only [List.foldr_cons] at hf
    rcases hf with ⟨hca, _, haP, haOdd, haE, hrest⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨hca, haP, haOdd, haE⟩
    · have hrec := foldr_props rest (a.1 + 2) hrest y hy'
      exact ⟨by omega, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩

private lemma close_23_dvd {e7 e23 : ℕ} {ys6 : List (ℕ × ℕ)}
    (he7 : 1 ≤ e7) (he23 : 1 ≤ e23) (hlen6 : ys6.length = 6)
    (hys_P : ∀ y ∈ ys6, y.1.Prime ∧ Odd y.1 ∧ 19 ≤ y.1 ∧ y.1 ≠ 23 ∧ 1 ≤ y.2)
    (hys_pw : ys6.Pairwise (fun x y => x.1 < y.1))
    (hpw_ne : ([(3, 10), (7, e7), (23, e23)] ++ ys6).Pairwise (fun x y : ℕ × ℕ => x.1 ≠ y.1))
    (hmin : 19 * 29 * 31 * 37 * 41 * 43 ≤ (ys6.map fun y => y.1 ^ y.2).prod)
    (hn : (([(3, 10), (7, e7), (23, e23)] ++ ys6).map fun x : ℕ × ℕ => x.1 ^ x.2).prod < BOUND)
    (hweird : (([(3, 10), (7, e7), (23, e23)] ++ ys6).map fun x : ℕ × ℕ => x.1 ^ x.2).prod.Weird) :
    False := by
  set base : List (ℕ × ℕ) := [(3, 10), (7, e7), (23, e23)]
  have hM'_eq : (base.map fun x => x.1 ^ x.2).prod = 3 ^ 10 * 7 ^ e7 * 23 ^ e23 := by
    simp only [base, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
  have hs0_eq : (base.map fun x => sigmaPE x.1 x.2).prod = sigmaPE 3 10 * sigmaPE 7 e7 * sigmaPE 23 e23 := by
    simp only [base, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
  have hlt_b : 3 ^ 10 * 7 ^ e7 * 23 ^ e23 * (19 * 29 * 31 * 37 * 41 * 43) < BOUND := by
    rw [List.map_append, List.prod_append, hM'_eq] at hn
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin) hn
  have hmem23 : (e7, e23) ∈ pairs23 :=
    mem_pairs_of_bound (minE7 := 1) (maxE7 := 6) (maxEq := 4)
      (by decide +kernel) he7 he23 (by decide +kernel) (by decide +kernel) (by decide) hlt_b
  have hdiv23 : checkBaseDivs seed23 19 base = true :=
    (List.all_eq_true.mp checkBaseDivs_q23) (e7, e23) hmem23
  have hsd := checkSeed_sound seed23_ok.1 seed23_ok.2
  have hcov0 := checkBaseDivs_sound hsd.1 hsd.2.1 hsd.2.2.1 hdiv23
  have hP_all : ∀ x ∈ base ++ ys6, x.1.Prime := by
    intro x hx; rcases List.mem_append.mp hx with hb | hy
    · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> (dsimp only; decide)
    · exact (hys_P x hy).1
  have hodd_all : ∀ x ∈ base ++ ys6, Odd x.1 := by
    intro x hx; rcases List.mem_append.mp hx with hb | hy
    · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact ⟨1, by dsimp only; decide⟩
      · exact ⟨3, by dsimp only; decide⟩
      · exact ⟨11, by dsimp only; decide⟩
    · exact (hys_P x hy).2.1
  have he1_all : ∀ x ∈ base ++ ys6, 1 ≤ x.2 := by
    intro x hx; rcases List.mem_append.mp hx with hb | hy
    · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> omega
    · exact (hys_P x hy).2.2.2.2
  have hM'_ge : 5373459 * 17 ^ 0 ≤ (base.map fun x => x.1 ^ x.2).prod := by
    rw [hM'_eq, pow_zero, mul_one, show (5373459 : ℕ) = 3 ^ 10 * 7 * 13 by decide]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left (3 ^ 10) (Nat.le_self_pow (by omega) 7))
      (le_trans (by decide : 13 ≤ 23) (Nat.le_self_pow (by omega) 23))
  have hbase_cop : ∀ y ∈ ys6, Nat.Coprime (base.map fun x => x.1 ^ x.2).prod y.1 := by
    intro y hy; rw [hM'_eq]
    have hyP := (hys_P y hy).1; have hy19 := (hys_P y hy).2.2.1; have hy23 := (hys_P y hy).2.2.2.1
    exact ((Nat.Coprime.pow_left 10 ((Nat.coprime_primes (by decide) hyP).mpr (by omega))).mul_left
      (Nat.Coprime.pow_left e7 ((Nat.coprime_primes (by decide) hyP).mpr (by omega)))).mul_left
      (Nat.Coprime.pow_left e23 ((Nat.coprime_primes (by decide) hyP).mpr (by omega)))
  have hnsq : (∀ x ∈ base ++ ys6, 2 ≤ x.2) → BOUND ≤ ((base ++ ys6).map fun x => x.1 ^ x.2).prod := by
    intro hall
    have h17_6 : 17 ^ 6 ≤ (ys6.map fun z => z.1).prod := by
      have h1 := pow_length_le_prod (L := ys6.map fun z => (z.1, 1)) (m := 17) (fun z hz => by
        rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩; exact ⟨by have := (hys_P w hw).2.2.1; omega, le_refl 1⟩)
      rw [List.length_map, hlen6, map_prod_pair_one ys6] at h1; exact h1
    have hP_sq : (17 ^ 6) ^ 2 ≤ (ys6.map fun z => z.1 ^ z.2).prod :=
      le_trans (Nat.pow_le_pow_left h17_6 2) (sq_le_prod_of_ge2 ys6 (fun y hy => hall y (List.mem_append_right _ hy)))
    have hM_sq : 3 ^ 10 * 7 ^ 2 * 13 ^ 2 ≤ (base.map fun x => x.1 ^ x.2).prod := by
      rw [hM'_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left (3 ^ 10) (Nat.pow_le_pow_right (by decide) (hall (7, e7) (List.mem_append_left _ (by simp [base])))))
        (le_trans (by decide : 13 ^ 2 ≤ 23 ^ 2) (Nat.pow_le_pow_right (by decide) (hall (23, e23) (List.mem_append_left _ (by simp [base])))))
    rw [List.map_append, List.prod_append]
    exact le_trans (by decide +kernel : BOUND ≤ 3 ^ 10 * 7 ^ 2 * 13 ^ 2 * (17 ^ 6) ^ 2) (Nat.mul_le_mul hM_sq hP_sq)
  obtain ⟨hΔ_mem, _, hsig_n⟩ := force_delta_in_evMiss (by decide) (by omega) hP_all hpw_ne hys_pw
    hodd_all he1_all (fun y hy => by have := (hys_P y hy).2.2.1; omega) hM'_ge hbase_cop hcov0 hsd.2.2.2 hnsq hn hweird
  set n := ((base ++ ys6).map fun x : ℕ × ℕ => x.1 ^ x.2).prod
  have h23_sig : 23 ∣ ∑ m ∈ n.divisors, m := by
    rw [hsig_n, hs0_eq]
    exact dvd_trans (by decide : 23 ∣ sigmaPE 3 10) ⟨sigmaPE 7 e7 * sigmaPE 23 e23 * (ys6.map fun x => sigmaPE x.1 x.2).prod, by ring⟩
  have h23_n : 23 ∣ n := by
    rw [show n = (base.map fun x => x.1 ^ x.2).prod * (ys6.map fun x => x.1 ^ x.2).prod by simp only [n, List.map_append, List.prod_append], hM'_eq]
    have h23p : 23 ∣ 23 ^ e23 := dvd_pow_self 23 (by omega)
    exact dvd_trans h23p ⟨3 ^ 10 * 7 ^ e7 * (ys6.map fun x => x.1 ^ x.2).prod, by ring⟩
  have h23_Δ : 23 ∣ (∑ m ∈ n.divisors, m) - 2 * n := Nat.dvd_sub h23_sig (dvd_mul_of_dvd_right h23_n 2)
  have hΔ_4914 : (∑ m ∈ n.divisors, m) - 2 * n ∣ 4914 := by
    have hall : ev23.all (fun m => decide (4914 % m = 0)) = true := by decide
    exact Nat.dvd_of_mod_eq_zero (decide_eq_true_eq.mp ((List.all_eq_true.mp hall) _ hΔ_mem))
  exact (by decide : ¬ (23 ∣ 4914)) (dvd_trans h23_Δ hΔ_4914)

private lemma prime_cases_13_41 {p : ℕ} (hp : p.Prime) (h13 : 13 ≤ p) (h43 : p < 43) :
    p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 := by
  interval_cases p <;> (try norm_num at hp) <;> omega

private lemma prime_cases_23_37 {p : ℕ} (hp : p.Prime) (h19 : 19 < p) (h37 : p < 37) :
    p = 23 ∨ p = 29 ∨ p = 31 := by
  interval_cases p <;> (try norm_num at hp) <;> omega

private lemma prime_ge17_of_gt13 {p : ℕ} (hp : p.Prime) (h : 13 < p) : 17 ≤ p := by
  by_contra hlt; interval_cases p <;> norm_num at hp

private lemma prime_ge19_of_gt17 {p : ℕ} (hp : p.Prime) (h : 17 < p) : 19 ≤ p := by
  by_contra hlt; interval_cases p; norm_num at hp

private lemma prime_ge29_of_gt23 {p : ℕ} (hp : p.Prime) (h : 23 < p) : 29 ≤ p := by
  by_contra hlt; interval_cases p <;> norm_num at hp

private lemma prime_ge31_of_gt29 {p : ℕ} (hp : p.Prime) (h : 29 < p) : 31 ≤ p := by
  by_contra hlt; interval_cases p; norm_num at hp

private lemma prime_ge37_of_gt31 {p : ℕ} (hp : p.Prime) (h : 31 < p) : 37 ≤ p := by
  by_contra hlt; interval_cases p <;> norm_num at hp

private lemma prime_ge41_of_gt37 {p : ℕ} (hp : p.Prime) (h : 37 < p) : 41 ≤ p := by
  by_contra hlt; interval_cases p <;> norm_num at hp

private lemma prime_ge43_of_gt41 {p : ℕ} (hp : p.Prime) (h : 41 < p) : 43 ≤ p := by
  by_contra hlt; interval_cases p; norm_num at hp

private lemma drop_head_0 : (primesNo23.drop 0).head? = some 17 := rfl
private lemma drop_head_1 : (primesNo23.drop 1).head? = some 19 := rfl
private lemma drop_head_3 : (primesNo23.drop 3).head? = some 31 := rfl
private lemma drop_head_4 : (primesNo23.drop 4).head? = some 37 := rfl
private lemma drop_head_5 : (primesNo23.drop 5).head? = some 41 := rfl
private lemma drop_head_6 : (primesNo23.drop 6).head? = some 43 := rfl

private lemma abundancy_cut {e7 dropIdx pStart : ℕ} {ys : List (ℕ × ℕ)} {num7 den7 : ℕ}
    (hlen7 : ys.length = 7) (hdrop_len : 7 ≤ (primesNo23.drop dropIdx).length)
    (hhead : (primesNo23.drop dropIdx).head? = some pStart) (hp24 : 24 ≤ pStart)
    (hys_P : ∀ y ∈ ys, y.1.Prime ∧ Odd y.1 ∧ pStart ≤ y.1 ∧ 1 ≤ y.2)
    (hP_all : ∀ x ∈ [(3, 10), (7, e7)] ++ ys, x.1.Prime)
    (hpw_all : ([(3, 10), (7, e7)] ++ ys).Pairwise (fun x y : ℕ × ℕ => x.1 < y.1))
    (h7rat : den7 * sigmaPE 7 e7 ≤ num7 * 7 ^ e7) (hden7 : 0 < den7) (hnum7 : 0 < num7)
    (hnum : sigmaPE 3 10 * num7 * ((primesNo23.drop dropIdx).take 7).prod ≤
      2 * 3 ^ 10 * den7 * (((primesNo23.drop dropIdx).take 7).map (· - 1)).prod)
    (hweird : (([(3, 10), (7, e7)] ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod.Weird) :
    False := by
  set n := (([(3, 10), (7, e7)] ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod
  have hsig_n : ∑ m ∈ n.divisors, m =
      sigmaPE 3 10 * sigmaPE 7 e7 * (ys.map fun x => sigmaPE x.1 x.2).prod := by
    have h1 := sum_divisors_pair_list ([(3, 10), (7, e7)] ++ ys) hP_all (hpw_all.imp fun h => Nat.ne_of_lt h)
    simp only [List.cons_append, List.nil_append, List.map_cons, List.prod_cons] at h1
    change ∑ m ∈ n.divisors, m = sigmaPE 3 10 * (sigmaPE 7 e7 * (ys.map fun x => sigmaPE x.1 x.2).prod) at h1
    rw [h1]; ring
  have hn_eq : n = 3 ^ 10 * 7 ^ e7 * (ys.map fun x => x.1 ^ x.2).prod := by
    simp only [n, List.cons_append, List.nil_append, List.map_cons, List.prod_cons]; ring
  have hn_pos : 0 < n := (odd_prod_of_odd ([(3, 10), (7, e7)] ++ ys) (fun x hx => by
    rcases List.mem_append.mp hx with hb | hy
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
      · exact ⟨1, by dsimp only; decide⟩
      · exact ⟨3, by dsimp only; decide⟩
    · exact (hys_P x hy).2.1)).pos
  have hab : 2 * n < ∑ m ∈ n.divisors, m := by
    have hsplit : ∑ m ∈ n.divisors, m = (∑ m ∈ n.properDivisors, m) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; exact add_comm _ _
    have hAb : n < ∑ m ∈ n.properDivisors, m := hweird.1
    omega
  have hys_pw : ys.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hpw_all).2.1
  have hlen_le : ys.length ≤ (primesNo23.drop dropIdx).length := by rw [hlen7]; exact hdrop_len
  have hstep := prime_step_list_no23 (checkPrimeChainNo23_drop dropIdx checkPrimeChain_primesNo23) hlen_le
    (fun z hz => ⟨(hys_P z hz).1, by have := (hys_P z hz).2.2.1; omega, (hys_P z hz).2.2.2⟩)
    hys_pw (by intro p hp z hz; rw [hhead, Option.mem_some_iff] at hp; subst hp; exact (hys_P z (List.mem_of_head? hz)).2.2.1)
  rcases hstep.2 with h0 | hstrict
  · omega
  · rw [hlen7] at hstrict
    set T := ((primesNo23.drop dropIdx).take 7).prod
    set Tm1 := (((primesNo23.drop dropIdx).take 7).map (· - 1)).prod
    have hTm1_pos : 0 < Tm1 := List.prod_pos fun x hx => by
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      have hq2 := checkPrimeChainNo23_mem_ge2 (checkPrimeChainNo23_drop dropIdx checkPrimeChain_primesNo23) q (List.mem_of_mem_take hq)
      omega
    have hposS : 0 < (ys.map fun x => sigmaPE x.1 x.2).prod :=
      List.prod_pos fun x hx => by rcases List.mem_map.mp hx with ⟨w, _, rfl⟩; exact sigmaPE_pos w.1 w.2
    have hposP : 0 < 7 ^ e7 := pow_pos (by decide) _
    have h1 : den7 * Tm1 * (∑ m ∈ n.divisors, m) < num7 * T * sigmaPE 3 10 * 7 ^ e7 * (ys.map fun x => x.1 ^ x.2).prod := by
      rw [hsig_n]
      calc
        den7 * Tm1 * (sigmaPE 3 10 * sigmaPE 7 e7 * (ys.map fun x => sigmaPE x.1 x.2).prod)
            = sigmaPE 3 10 * (den7 * sigmaPE 7 e7) * (Tm1 * (ys.map fun x => sigmaPE x.1 x.2).prod) := by ring
        _ ≤ sigmaPE 3 10 * (num7 * 7 ^ e7) * (Tm1 * (ys.map fun x => sigmaPE x.1 x.2).prod) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h7rat)
        _ < sigmaPE 3 10 * (num7 * 7 ^ e7) * (T * (ys.map fun x => x.1 ^ x.2).prod) :=
            Nat.mul_lt_mul_of_pos_left hstrict (Nat.mul_pos (sigmaPE_pos 3 10) (Nat.mul_pos hnum7 hposP))
        _ = num7 * T * sigmaPE 3 10 * 7 ^ e7 * (ys.map fun x => x.1 ^ x.2).prod := by ring
    have h2 : num7 * T * sigmaPE 3 10 * 7 ^ e7 * (ys.map fun x => x.1 ^ x.2).prod ≤ den7 * Tm1 * (2 * n) := by
      rw [hn_eq]
      calc
        num7 * T * sigmaPE 3 10 * 7 ^ e7 * (ys.map fun x => x.1 ^ x.2).prod
            = (sigmaPE 3 10 * num7 * T) * (7 ^ e7 * (ys.map fun x => x.1 ^ x.2).prod) := by ring
        _ ≤ (2 * 3 ^ 10 * den7 * Tm1) * (7 ^ e7 * (ys.map fun x => x.1 ^ x.2).prod) := Nat.mul_le_mul_right _ hnum
        _ = den7 * Tm1 * (2 * (3 ^ 10 * 7 ^ e7 * (ys.map fun x => x.1 ^ x.2).prod)) := by ring
    have h3 : den7 * Tm1 * (2 * n) < den7 * Tm1 * (∑ m ∈ n.divisors, m) :=
      Nat.mul_lt_mul_of_pos_left hab (Nat.mul_pos hden7 hTm1_pos)
    omega

private lemma r2_h2_main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H3_R2.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H3_R2.H2]
  intro xs ys ⟨hslots, hfold, hlen7⟩ ⟨hP_all, hpw_all⟩ hn hweird hdef
  rcases hslots with _ | ⟨h3, hslots7⟩
  rcases hslots7 with _ | ⟨h7, hslotsNil⟩
  cases hslotsNil
  rename_i x3 x7
  rcases x3 with ⟨p3, e3⟩; rcases x7 with ⟨p7, e7⟩
  have hp3 : p3 = 3 := h3.2.1.symm
  have he3 : e3 = 10 := (h3.2.2.2 rfl).symm
  have hp7 : p7 = 7 := h7.2.1.symm
  have he7 : 1 ≤ e7 := h7.2.2.1
  subst hp3; subst he3; subst hp7
  change (([(3, 10), (7, e7)] ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod < BOUND at hn
  have hys_fold := foldr_props ys 13 hfold
  cases ys with
  | nil => simp at hlen7
  | cons y1 yrest =>
    have hlen6 : yrest.length = 6 := by simp at hlen7; omega
    have hy1 := hys_fold y1 (List.mem_cons_self ..)
    have hys_pw : (y1 :: yrest).Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hpw_all).2.1
    have hy1_lt : ∀ z ∈ yrest, y1.1 < z.1 := (List.pairwise_cons.mp hys_pw).1
    have hyrest_pw : yrest.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_cons.mp hys_pw).2
    -- Case A: 43 ≤ y1.1 -> abundancy cut
    by_cases h43 : 43 ≤ y1.1
    · exact abundancy_cut (dropIdx := 6) (pStart := 43) (num7 := 7) (den7 := 6) hlen7 (by decide +kernel) drop_head_6 (by decide)
        (fun z hz => by
          have hf := hys_fold z hz
          have hge : 43 ≤ z.1 := by rcases List.mem_cons.mp hz with rfl | hz'; exact h43; have := hy1_lt z hz'; omega
          exact ⟨hf.2.1, hf.2.2.1, hge, hf.2.2.2⟩)
        hP_all hpw_all (Nat.le_of_lt (sigmaPE_lt_ratio (by decide : 1 < 7) (le_refl 7) e7)) (by decide) (by decide)
        (by decide +kernel) hweird
    have hy1_cases := prime_cases_13_41 hy1.2.1 hy1.1 (by omega)
    rcases y1 with ⟨q1, eq1⟩
    have heq1 : 1 ≤ eq1 := hy1.2.2.2
    rcases hy1_cases with hq | hq | hq | hq | hq | hq | hq | hq
    · -- Branch 1: q1 = 13
      subst hq
      have hge17 : ∀ z ∈ yrest, 17 ≤ z.1 := fun z hz => prime_ge17_of_gt13 (hys_fold z (List.mem_cons_of_mem _ hz)).2.1 (hy1_lt z hz)
      have hmin := prime_min_prod_6_ge17 hlen6 (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ hz)).2.1, hge17 z hz, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.2⟩) hyrest_pw
      have hlt_b : 3 ^ 10 * 7 ^ e7 * 13 ^ eq1 * (17 * 19 * 23 * 29 * 31 * 37) < BOUND := by
        have hn' : 3 ^ 10 * 7 ^ e7 * 13 ^ eq1 * (yrest.map fun y => y.1 ^ y.2).prod < BOUND := by
          simpa [List.cons_append, List.map_cons, List.prod_cons, mul_assoc] using hn
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin) hn'
      have hmem : (e7, eq1) ∈ pairs13 := mem_pairs_of_bound (minE7 := 1) (maxE7 := 7) (maxEq := 6)
        (by decide +kernel) he7 heq1 (by decide +kernel) (by decide +kernel) (by decide) hlt_b
      have hdfs : checkBase2 13 (81 * 7 * 13) 18 0 ev13 e7 eq1 = true := by
        by_cases h12 : e7 = 1 ∧ eq1 = 2
        · rcases h12 with ⟨rfl, rfl⟩; exact dfs_q13_1_2
        · have hm2 : (e7, eq1) ∈ pairs13Other := by
            have hall : pairs13.all (fun p => decide (p = (1, 2)) || pairs13Other.contains p) = true := by decide
            have h1 := (List.all_eq_true.mp hall) (e7, eq1) hmem
            simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h1
            rcases h1 with heq | hm; · exfalso; exact h12 ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
            · exact hm
          exact (List.all_eq_true.mp dfs_q13_other) (e7, eq1) hm2
      exact closeBranch2 (by decide) ⟨6, by decide⟩ (by decide) (by decide) he7 heq1 hlen6
        seed13_ok (by decide) drop_head_0 (by decide)
        (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ hz)).2.1, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.1, hge17 z hz, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.2⟩)
        hpw_all ((List.all_eq_true.mp checkBaseDivs_q13) (e7, eq1) hmem) hn hweird hdef hdfs
    · -- Branch 2: q1 = 17
      subst hq
      have hge19 : ∀ z ∈ yrest, 19 ≤ z.1 := fun z hz => prime_ge19_of_gt17 (hys_fold z (List.mem_cons_of_mem _ hz)).2.1 (hy1_lt z hz)
      have hmin := prime_min_prod_6_ge19 hlen6 (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ hz)).2.1, hge19 z hz, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.2⟩) hyrest_pw
      have hlt_b : 3 ^ 10 * 7 ^ e7 * 17 ^ eq1 * (19 * 23 * 29 * 31 * 37 * 41) < BOUND := by
        have hn' : 3 ^ 10 * 7 ^ e7 * 17 ^ eq1 * (yrest.map fun y => y.1 ^ y.2).prod < BOUND := by
          simpa [List.cons_append, List.map_cons, List.prod_cons, mul_assoc] using hn
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin) hn'
      have hmem : (e7, eq1) ∈ pairs17 := mem_pairs_of_bound (minE7 := 1) (maxE7 := 7) (maxEq := 5)
        (by decide +kernel) he7 heq1 (by decide +kernel) (by decide +kernel) (by decide) hlt_b
      have hdfs : checkBase2 17 (81 * 7 * 17) 14 1 ev17 e7 eq1 = true := by
        by_cases h12 : e7 = 1 ∧ eq1 = 2
        · rcases h12 with ⟨rfl, rfl⟩; exact dfs_q17_1_2
        · have hm2 : (e7, eq1) ∈ pairs17Other := by
            have hall : pairs17.all (fun p => decide (p = (1, 2)) || pairs17Other.contains p) = true := by decide
            have h1 := (List.all_eq_true.mp hall) (e7, eq1) hmem
            simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h1
            rcases h1 with heq | hm; · exfalso; exact h12 ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
            · exact hm
          exact (List.all_eq_true.mp dfs_q17_other) (e7, eq1) hm2
      exact closeBranch2 (by decide) ⟨8, by decide⟩ (by decide) (by decide) he7 heq1 hlen6
        seed17_ok (by decide) drop_head_1 (by decide)
        (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ hz)).2.1, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.1, hge19 z hz, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.2⟩)
        hpw_all ((List.all_eq_true.mp checkBaseDivs_q17) (e7, eq1) hmem) hn hweird hdef hdfs
    · -- Branch 3: q1 = 19 (sub-split on y2 ∈ {23, 29, 31} vs 37 ≤ y2)
      subst hq
      cases yrest with
      | nil => simp at hlen6
      | cons y2 yrest5 =>
        have hlen5 : yrest5.length = 5 := by simp at hlen6; omega
        have hy2 := hys_fold y2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hy2_gt19 : 19 < y2.1 := hy1_lt y2 (List.mem_cons_self ..)
        have hy2_lt : ∀ z ∈ yrest5, y2.1 < z.1 := (List.pairwise_cons.mp hyrest_pw).1
        have hyrest5_pw : yrest5.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_cons.mp hyrest_pw).2
        by_cases h37 : 37 ≤ y2.1
        · -- Subbranch 3d: q1 = 19, 37 ≤ y2 (cutoff 33)
          have hge37 : ∀ z ∈ y2 :: yrest5, 37 ≤ z.1 := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'; exact h37; have := hy2_lt z hz'; omega
          have hst := prime_step_list_no23 (checkPrimeChainNo23_drop 4 checkPrimeChain_primesNo23)
            (by rw [List.length_cons, hlen5]; decide +kernel)
            (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ hz)).2.1, by have := hge37 z hz; omega, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.2⟩)
            hyrest_pw (by intro p hp z hz; rw [drop_head_4, Option.mem_some_iff] at hp; subst hp
                          simp only [List.head?_cons, Option.mem_some_iff] at hz; subst hz; exact h37)
          have htk : ((primesNo23.drop 4).take 6).prod = 37 * 41 * 43 * 47 * 53 * 59 := by decide +kernel
          rw [List.length_cons, hlen5, htk] at hst
          have hlt_b : 3 ^ 10 * 7 ^ e7 * 19 ^ eq1 * (37 * 41 * 43 * 47 * 53 * 59) < BOUND := by
            have hn' : 3 ^ 10 * 7 ^ e7 * 19 ^ eq1 * ((y2 :: yrest5).map fun y => y.1 ^ y.2).prod < BOUND := by
              simpa [List.cons_append, List.map_cons, List.prod_cons, mul_assoc] using hn
            exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hst.1) hn'
          have hmem : (e7, eq1) ∈ pairs19c := mem_pairs_of_bound (minE7 := 1) (maxE7 := 5) (maxEq := 4)
            (by decide +kernel) he7 heq1 (by decide +kernel) (by decide +kernel) (by decide) hlt_b
          exact closeBranch2 (by decide) ⟨9, by decide⟩ (by decide) (by decide) he7 heq1 (by simp [hlen5])
            seed19_ok (by decide) drop_head_4 (by decide)
            (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ hz)).2.1, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.1, hge37 z hz, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.2⟩)
            hpw_all ((List.all_eq_true.mp checkBaseDivs_q19c) (e7, eq1) hmem) hn hweird hdef
            ((List.all_eq_true.mp dfs_q19c) (e7, eq1) hmem)
        · rcases y2 with ⟨q2, eq2⟩
          have heq2 : 1 ≤ eq2 := hy2.2.2.2
          rcases prime_cases_23_37 hy2.2.1 hy2_gt19 (by omega) with hq2 | hq2 | hq2
          · -- Subbranch 3a: q1 = 19, q2 = 23 -> instant 23 | 88573 exclusion via close_23_dvd!
            subst hq2
            have hge29 : ∀ z ∈ yrest5, 29 ≤ z.1 := fun z hz => prime_ge29_of_gt23 (hys_fold z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).2.1 (hy2_lt z hz)
            set ys6 := (19, eq1) :: yrest5
            have hys6_P : ∀ z ∈ ys6, z.1.Prime ∧ Odd z.1 ∧ 19 ≤ z.1 ∧ z.1 ≠ 23 ∧ 1 ≤ z.2 := by
              intro z hz; rcases List.mem_cons.mp hz with rfl | hz'
              · exact ⟨by dsimp only; decide, ⟨9, by dsimp only; decide⟩, le_refl 19, by dsimp only; decide, heq1⟩
              · have hf := hys_fold z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz'))
                have h29 := hge29 z hz'
                exact ⟨hf.2.1, hf.2.2.1, by omega, by omega, hf.2.2.2⟩
            have hys6_pw : ys6.Pairwise (fun x y => x.1 < y.1) :=
              List.pairwise_cons.mpr ⟨fun z hz => by have := hge29 z hz; omega, hyrest5_pw⟩
            have hpw_ne : ([(3, 10), (7, e7), (23, eq2)] ++ ys6).Pairwise (fun x y : ℕ × ℕ => x.1 ≠ y.1) := by
              rw [List.pairwise_append]
              refine ⟨List.pairwise_cons.mpr ⟨fun a ha => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                  rcases ha with rfl | rfl <;> (dsimp only; decide),
                List.pairwise_cons.mpr ⟨fun a ha => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                  rcases ha with rfl; dsimp only; decide,
                List.pairwise_singleton _ _⟩⟩,
                hys6_pw.imp fun h => Nat.ne_of_lt h, fun a ha b hb => ?_⟩
              have hb19 := (hys6_P b hb).2.2.1; have hb23 := (hys6_P b hb).2.2.2.1
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl | rfl <;> omega
            have hst := prime_step_list_no23 (checkPrimeChainNo23_drop 1 checkPrimeChain_primesNo23)
              (by simp only [ys6, List.length_cons, hlen5]; decide +kernel)
              (fun z hz => ⟨(hys6_P z hz).1, (hys6_P z hz).2.2.2.1, (hys6_P z hz).2.2.2.2⟩)
              hys6_pw (by intro p hp z hz; rw [drop_head_1, Option.mem_some_iff] at hp; subst hp
                          simp only [ys6, List.head?_cons, Option.mem_some_iff] at hz; subst hz; exact le_refl 19)
            have htk : ((primesNo23.drop 1).take 6).prod = 19 * 29 * 31 * 37 * 41 * 43 := by decide +kernel
            rw [show ys6.length = 6 by simp [ys6, hlen5], htk] at hst
            have hprod_eq : (([(3, 10), (7, e7), (23, eq2)] ++ ys6).map fun x : ℕ × ℕ => x.1 ^ x.2).prod =
                (([(3, 10), (7, e7)] ++ (19, eq1) :: (23, eq2) :: yrest5).map fun x : ℕ × ℕ => x.1 ^ x.2).prod := by
              simp only [ys6, List.cons_append, List.nil_append, List.map_cons, List.prod_cons]; ring
            exact close_23_dvd he7 heq2 (by simp [ys6, hlen5]) hys6_P hys6_pw hpw_ne hst.1
              (hprod_eq.symm ▸ hn) (hprod_eq.symm ▸ hweird)
          · -- Subbranch 3b: q1 = 19, q2 = 29
            subst hq2
            have hge31 : ∀ z ∈ yrest5, 31 ≤ z.1 := fun z hz => prime_ge31_of_gt29 (hys_fold z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).2.1 (hy2_lt z hz)
            have hst := prime_step_list_no23 (checkPrimeChainNo23_drop 3 checkPrimeChain_primesNo23)
              (by rw [hlen5]; decide +kernel)
              (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).2.1, by have := hge31 z hz; omega, (hys_fold z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).2.2.2⟩)
              hyrest5_pw (by intro p hp z hz; rw [drop_head_3, Option.mem_some_iff] at hp; subst hp; exact hge31 z (List.mem_of_head? hz))
            have htk : ((primesNo23.drop 3).take 5).prod = 31 * 37 * 41 * 43 * 47 := by decide +kernel
            rw [hlen5, htk] at hst
            have hlt_b : 3 ^ 10 * 7 ^ e7 * 19 ^ eq1 * 29 ^ eq2 * (31 * 37 * 41 * 43 * 47) < BOUND := by
              have hn' : 3 ^ 10 * 7 ^ e7 * 19 ^ eq1 * 29 ^ eq2 * (yrest5.map fun y => y.1 ^ y.2).prod < BOUND := by
                simpa [List.cons_append, List.map_cons, List.prod_cons, mul_assoc] using hn
              exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hst.1) hn'
            have hmem : (e7, eq1, eq2) ∈ triples19_29 := mem_triples_of_bound (maxE7 := 6) (maxEq := 4) (maxEr := 4)
              (by decide +kernel) he7 heq1 heq2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) hlt_b
            have hdfs : checkBase3 19 29 (81 * 7 * 19 * 29) 18 3 ev19_29 e7 eq1 eq2 = true := by
              by_cases h111 : e7 = 1 ∧ eq1 = 1 ∧ eq2 = 1
              · rcases h111 with ⟨rfl, rfl, rfl⟩; exact dfs_q19_29_111
              · by_cases h311 : e7 = 3 ∧ eq1 = 1 ∧ eq2 = 1
                · rcases h311 with ⟨rfl, rfl, rfl⟩; exact dfs_q19_29_311
                · have hm2 : (e7, eq1, eq2) ∈ triples19_29Other := by
                    have hall : triples19_29.all (fun t => decide (t = (1, 1, 1)) || decide (t = (3, 1, 1)) || triples19_29Other.contains t) = true := by decide
                    have h1 := (List.all_eq_true.mp hall) (e7, eq1, eq2) hmem
                    simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h1
                    rcases h1 with (heq | heq) | hm
                    · exfalso; exact h111 ⟨congrArg Prod.fst heq, congrArg (fun x => x.2.1) heq, congrArg (fun x => x.2.2) heq⟩
                    · exfalso; exact h311 ⟨congrArg Prod.fst heq, congrArg (fun x => x.2.1) heq, congrArg (fun x => x.2.2) heq⟩
                    · exact hm
                  exact (List.all_eq_true.mp dfs_q19_29_other) (e7, eq1, eq2) hm2
            exact closeBranch3 (by decide) ⟨9, by decide⟩ (by decide) ⟨14, by decide⟩ (by decide) (by decide)
              he7 heq1 heq2 hlen5 seed19_29_ok (by decide) drop_head_3 (by decide)
              (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).2.1, (hys_fold z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).2.2.1, hge31 z hz, (hys_fold z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).2.2.2⟩)
              hpw_all ((List.all_eq_true.mp checkBaseDivs_t19_29) (e7, eq1, eq2) hmem) hn hweird hdef hdfs
          · -- Subbranch 3c: q1 = 19, q2 = 31
            subst hq2
            have hge37 : ∀ z ∈ yrest5, 37 ≤ z.1 := fun z hz => prime_ge37_of_gt31 (hys_fold z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).2.1 (hy2_lt z hz)
            have hst := prime_step_list_no23 (checkPrimeChainNo23_drop 4 checkPrimeChain_primesNo23)
              (by rw [hlen5]; decide +kernel)
              (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).2.1, by have := hge37 z hz; omega, (hys_fold z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).2.2.2⟩)
              hyrest5_pw (by intro p hp z hz; rw [drop_head_4, Option.mem_some_iff] at hp; subst hp; exact hge37 z (List.mem_of_head? hz))
            have htk : ((primesNo23.drop 4).take 5).prod = 37 * 41 * 43 * 47 * 53 := by decide +kernel
            rw [hlen5, htk] at hst
            have hlt_b : 3 ^ 10 * 7 ^ e7 * 19 ^ eq1 * 31 ^ eq2 * (37 * 41 * 43 * 47 * 53) < BOUND := by
              have hn' : 3 ^ 10 * 7 ^ e7 * 19 ^ eq1 * 31 ^ eq2 * (yrest5.map fun y => y.1 ^ y.2).prod < BOUND := by
                simpa [List.cons_append, List.map_cons, List.prod_cons, mul_assoc] using hn
              exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hst.1) hn'
            have hmem : (e7, eq1, eq2) ∈ triples19_31 := mem_triples_of_bound (maxE7 := 6) (maxEq := 4) (maxEr := 3)
              (by decide +kernel) he7 heq1 heq2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) hlt_b
            have hdfs : checkBase3 19 31 (81 * 7 * 19 * 31) 18 4 ev19_31 e7 eq1 eq2 = true := by
              by_cases h311 : e7 = 3 ∧ eq1 = 1 ∧ eq2 = 1
              · rcases h311 with ⟨rfl, rfl, rfl⟩; exact dfs_q19_31_311
              · have hm2 : (e7, eq1, eq2) ∈ triples19_31Other := by
                  have hall : triples19_31.all (fun t => decide (t = (3, 1, 1)) || triples19_31Other.contains t) = true := by decide
                  have h1 := (List.all_eq_true.mp hall) (e7, eq1, eq2) hmem
                  simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h1
                  rcases h1 with heq | hm
                  · exfalso; exact h311 ⟨congrArg Prod.fst heq, congrArg (fun x => x.2.1) heq, congrArg (fun x => x.2.2) heq⟩
                  · exact hm
                exact (List.all_eq_true.mp dfs_q19_31_other) (e7, eq1, eq2) hm2
            exact closeBranch3 (by decide) ⟨9, by decide⟩ (by decide) ⟨15, by decide⟩ (by decide) (by decide)
              he7 heq1 heq2 hlen5 seed19_31_ok (by decide) drop_head_4 (by decide)
              (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).2.1, (hys_fold z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).2.2.1, hge37 z hz, (hys_fold z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).2.2.2⟩)
              hpw_all ((List.all_eq_true.mp checkBaseDivs_t19_31) (e7, eq1, eq2) hmem) hn hweird hdef hdfs
    · -- Branch 4: q1 = 23 -> instant 23 | 88573 exclusion via close_23_dvd!
      subst hq
      have hge29 : ∀ z ∈ yrest, 29 ≤ z.1 := fun z hz => prime_ge29_of_gt23 (hys_fold z (List.mem_cons_of_mem _ hz)).2.1 (hy1_lt z hz)
      have hst := prime_step_list_no23 (checkPrimeChainNo23_drop 1 checkPrimeChain_primesNo23)
        (by rw [hlen6]; decide +kernel)
        (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ hz)).2.1, by have := hge29 z hz; omega, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.2⟩)
        hyrest_pw (by intro p hp z hz; rw [drop_head_1, Option.mem_some_iff] at hp; subst hp
                      have := hge29 z (List.mem_of_head? hz); omega)
      have htk : ((primesNo23.drop 1).take 6).prod = 19 * 29 * 31 * 37 * 41 * 43 := by decide +kernel
      rw [hlen6, htk] at hst
      exact close_23_dvd he7 heq1 hlen6
        (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ hz)).2.1, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.1, by have := hge29 z hz; omega, by have := hge29 z hz; omega, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.2⟩)
        hyrest_pw (hpw_all.imp fun h => Nat.ne_of_lt h) hst.1 hn hweird
    · -- Branch 5: q1 = 29
      subst hq
      have hge31 : ∀ z ∈ yrest, 31 ≤ z.1 := fun z hz => prime_ge31_of_gt29 (hys_fold z (List.mem_cons_of_mem _ hz)).2.1 (hy1_lt z hz)
      have hst := prime_step_list_no23 (checkPrimeChainNo23_drop 3 checkPrimeChain_primesNo23)
        (by rw [hlen6]; decide +kernel)
        (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ hz)).2.1, by have := hge31 z hz; omega, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.2⟩)
        hyrest_pw (by intro p hp z hz; rw [drop_head_3, Option.mem_some_iff] at hp; subst hp; exact hge31 z (List.mem_of_head? hz))
      have htk : ((primesNo23.drop 3).take 6).prod = 31 * 37 * 41 * 43 * 47 * 53 := by decide +kernel
      rw [hlen6, htk] at hst
      have hlt_b : 3 ^ 10 * 7 ^ e7 * 29 ^ eq1 * (31 * 37 * 41 * 43 * 47 * 53) < BOUND := by
        have hn' : 3 ^ 10 * 7 ^ e7 * 29 ^ eq1 * (yrest.map fun y => y.1 ^ y.2).prod < BOUND := by
          simpa [List.cons_append, List.map_cons, List.prod_cons, mul_assoc] using hn
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hst.1) hn'
      have hmem : (e7, eq1) ∈ pairs29 := mem_pairs_of_bound (minE7 := 1) (maxE7 := 5) (maxEq := 3)
        (by decide +kernel) he7 heq1 (by decide +kernel) (by decide +kernel) (by decide) hlt_b
      exact closeBranch2 (by decide) ⟨14, by decide⟩ (by decide) (by decide) he7 heq1 hlen6
        seed29_ok (by decide) drop_head_3 (by decide)
        (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ hz)).2.1, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.1, hge31 z hz, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.2⟩)
        hpw_all ((List.all_eq_true.mp checkBaseDivs_q29) (e7, eq1) hmem) hn hweird hdef
        ((List.all_eq_true.mp dfs_q29) (e7, eq1) hmem)
    · -- Branch 6: q1 = 31
      subst hq
      have hge37 : ∀ z ∈ yrest, 37 ≤ z.1 := fun z hz => prime_ge37_of_gt31 (hys_fold z (List.mem_cons_of_mem _ hz)).2.1 (hy1_lt z hz)
      have hst := prime_step_list_no23 (checkPrimeChainNo23_drop 4 checkPrimeChain_primesNo23)
        (by rw [hlen6]; decide +kernel)
        (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ hz)).2.1, by have := hge37 z hz; omega, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.2⟩)
        hyrest_pw (by intro p hp z hz; rw [drop_head_4, Option.mem_some_iff] at hp; subst hp; exact hge37 z (List.mem_of_head? hz))
      have htk : ((primesNo23.drop 4).take 6).prod = 37 * 41 * 43 * 47 * 53 * 59 := by decide +kernel
      rw [hlen6, htk] at hst
      have hlt_b : 3 ^ 10 * 7 ^ e7 * 31 ^ eq1 * (37 * 41 * 43 * 47 * 53 * 59) < BOUND := by
        have hn' : 3 ^ 10 * 7 ^ e7 * 31 ^ eq1 * (yrest.map fun y => y.1 ^ y.2).prod < BOUND := by
          simpa [List.cons_append, List.map_cons, List.prod_cons, mul_assoc] using hn
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hst.1) hn'
      have hmem : (e7, eq1) ∈ pairs31 := mem_pairs_of_bound (minE7 := 1) (maxE7 := 5) (maxEq := 3)
        (by decide +kernel) he7 heq1 (by decide +kernel) (by decide +kernel) (by decide) hlt_b
      exact closeBranch2 (by decide) ⟨15, by decide⟩ (by decide) (by decide) he7 heq1 hlen6
        seed31_ok (by decide) drop_head_4 (by decide)
        (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ hz)).2.1, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.1, hge37 z hz, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.2⟩)
        hpw_all ((List.all_eq_true.mp checkBaseDivs_q31) (e7, eq1) hmem) hn hweird hdef
        ((List.all_eq_true.mp dfs_q31) (e7, eq1) hmem)
    · -- Branch 7: q1 = 37
      subst hq
      have hge41 : ∀ z ∈ yrest, 41 ≤ z.1 := fun z hz => prime_ge41_of_gt37 (hys_fold z (List.mem_cons_of_mem _ hz)).2.1 (hy1_lt z hz)
      have hst := prime_step_list_no23 (checkPrimeChainNo23_drop 5 checkPrimeChain_primesNo23)
        (by rw [hlen6]; decide +kernel)
        (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ hz)).2.1, by have := hge41 z hz; omega, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.2⟩)
        hyrest_pw (by intro p hp z hz; rw [drop_head_5, Option.mem_some_iff] at hp; subst hp; exact hge41 z (List.mem_of_head? hz))
      have htk : ((primesNo23.drop 5).take 6).prod = 41 * 43 * 47 * 53 * 59 * 61 := by decide +kernel
      rw [hlen6, htk] at hst
      have hlt_b : 3 ^ 10 * 7 ^ e7 * 37 ^ eq1 * (41 * 43 * 47 * 53 * 59 * 61) < BOUND := by
        have hn' : 3 ^ 10 * 7 ^ e7 * 37 ^ eq1 * (yrest.map fun y => y.1 ^ y.2).prod < BOUND := by
          simpa [List.cons_append, List.map_cons, List.prod_cons, mul_assoc] using hn
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hst.1) hn'
      have hmem : (e7, eq1) ∈ pairs37 := mem_pairs_of_bound (minE7 := 1) (maxE7 := 5) (maxEq := 3)
        (by decide +kernel) he7 heq1 (by decide +kernel) (by decide +kernel) (by decide) hlt_b
      exact closeBranch2 (by decide) ⟨18, by decide⟩ (by decide) (by decide) he7 heq1 hlen6
        seed37_ok (by decide) drop_head_5 (by decide)
        (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ hz)).2.1, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.1, hge41 z hz, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.2⟩)
        hpw_all ((List.all_eq_true.mp checkBaseDivs_q37) (e7, eq1) hmem) hn hweird hdef
        ((List.all_eq_true.mp dfs_q37) (e7, eq1) hmem)
    · -- Branch 8: q1 = 41 (e7 = 1 abundancy cut; 2 ≤ e7 -> Q41 DFS)
      subst hq
      by_cases he7_1 : e7 = 1
      · subst he7_1
        exact abundancy_cut (dropIdx := 5) (pStart := 41) (num7 := 8) (den7 := 7) hlen7 (by decide +kernel) drop_head_5 (by decide)
          (fun z hz => by
            have hf := hys_fold z hz
            have hge : 41 ≤ z.1 := by rcases List.mem_cons.mp hz with rfl | hz'; exact le_refl 41; have := hy1_lt z hz'; omega
            exact ⟨hf.2.1, hf.2.2.1, hge, hf.2.2.2⟩)
          hP_all hpw_all (by decide) (by decide) (by decide) (by decide +kernel) hweird
      · have he7_2 : 2 ≤ e7 := by omega
        have hge43 : ∀ z ∈ yrest, 43 ≤ z.1 := fun z hz => prime_ge43_of_gt41 (hys_fold z (List.mem_cons_of_mem _ hz)).2.1 (hy1_lt z hz)
        have hst := prime_step_list_no23 (checkPrimeChainNo23_drop 6 checkPrimeChain_primesNo23)
          (by rw [hlen6]; decide +kernel)
          (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ hz)).2.1, by have := hge43 z hz; omega, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.2⟩)
          hyrest_pw (by intro p hp z hz; rw [drop_head_6, Option.mem_some_iff] at hp; subst hp; exact hge43 z (List.mem_of_head? hz))
        have htk : ((primesNo23.drop 6).take 6).prod = 43 * 47 * 53 * 59 * 61 * 67 := by decide +kernel
        rw [hlen6, htk] at hst
        have hlt_b : 3 ^ 10 * 7 ^ e7 * 41 ^ eq1 * (43 * 47 * 53 * 59 * 61 * 67) < BOUND := by
          have hn' : 3 ^ 10 * 7 ^ e7 * 41 ^ eq1 * (yrest.map fun y => y.1 ^ y.2).prod < BOUND := by
            simpa [List.cons_append, List.map_cons, List.prod_cons, mul_assoc] using hn
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hst.1) hn'
        have hmem : (e7, eq1) ∈ pairs41 := mem_pairs_of_bound (minE7 := 2) (maxE7 := 4) (maxEq := 2)
          (by decide +kernel) he7_2 heq1 (by decide +kernel) (by decide +kernel) (by decide) hlt_b
        exact closeBranch2 (maxD := 26) (by decide) ⟨20, by decide⟩ (by decide) (by decide) he7 heq1 hlen6
          seed41_ok (by decide) drop_head_6 (by decide)
          (fun z hz => ⟨(hys_fold z (List.mem_cons_of_mem _ hz)).2.1, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.1, hge43 z hz, (hys_fold z (List.mem_cons_of_mem _ hz)).2.2.2⟩)
          hpw_all ((List.all_eq_true.mp checkBaseDivs_q41) (e7, eq1) hmem) hn hweird hdef
          ((List.all_eq_true.mp dfs_q41) (e7, eq1) hmem)

end Erdos470Box310R2H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H3_R2.H2 :=
  Erdos470Box310R2H2.r2_h2_main
