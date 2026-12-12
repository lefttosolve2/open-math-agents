import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H4.R1.H3:
-- hypothesis H3 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H4.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction PR #230551 by @AndrewRegnier
-- (canonical main c561fe59d0f15793e4883fd928581c20d3fc08aa, blob 9f9dbbaa0715460d7ee7745ffddbb3731b39f279);
-- reuses the lane's verified pure-Nat Master Interval-Coverage and certified DFS framework.

/-!
# Box Closure for `[(3, 3, true), (7, 2, false), (11, 1, true), (19, 1, false)]` + 4 Primes ≥ 169 (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1.H3`:
`closes [(3, 3, true), (7, 2, false), (11, 1, true), (19, 1, false)] 169 4 (10 ^ 21)`.

## Proof outline
1. **Base coverage & unique excess `Δ = 6`:**
   Across all `27` admissible `(e₇, e₁₉)` pairs (`2 ≤ e₇ ≤ 9`, `1 ≤ e₁₉ ≤ 6`, `M · 173·179·181·191 < 10^21`),
   the seed `[1, 3, 7, 9, 11, 19, 21]` (`sum = 71`, `L = 7`, even missing `{2, 6}`) extends over proper
   divisors of `M = 3^3 · 7^e₇ · 11 · 19^e₁₉` (starting at `M₀ = 276,507`, `S₀ = 270,693`, covering `[7, 270686]`)
   to `Covered A₀ 7 3` with `270,000 ≤ ∑ A₀` and `3 · M ≤ 4 · ∑ A₀`, and lifts multiplicatively across the
   four tail primes `173 ≤ p₁ < p₂ < p₃ < p₄` to `Covered n.properDivisors 7 3`.
   Since `σ(3^3) · σ(11) = 40 · 12 = 480 ∣ σ(n)` and `27 ∣ n`, we get `Even Δ` and `3 ∣ Δ`, rejecting `Δ = 2`
   and forcing **`Δ = 6` uniquely**.
2. **Exact divisibility pruning (`9, 7, 11, 19, p_i ∤ σ(n)`):**
   From `σ(n) = 2n + 6` and `27 ∣ n`, `9 ∤ σ(n)` (excluding `e₇ ∈ {2, 5, 8}`, `e₁₉ ∈ {2, 5}`, and forcing
   `3 ∤ σ(p_i^{a_i})` for every tail prime), and `7, 11, 19, p_i ∤ σ(n)`. Only `9` pairs `(e₇, e₁₉)` survive.
3. **Hybrid certified prefix DFS + `O(1)` unique-`p₄` leaf:**
   Over `278` sieve-certified primes `primes173` (`173..2099`) for `p₁, p₂` and `p₃ ≤ 2099`, plus a telescoping
   `p₃ ≡ 1 (mod 6)` sweep above `2099` (where `a₃ = 1` is forced by `d · 2101² · 2103 ≥ 10^21`) and an `O(1)`
   unique-root leaf check (`q = (s₁ - 6)/(2d₁ - s₁)` for `a₄ = 1`, `q = s₁/(2d₁ - s₁) + 1` for all `a₄ ≥ 2`),
   all `9` surviving bases close with `0` survivors.
-/

namespace Erdos470Box33H3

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

private lemma sigmaPE_ge_pow_add_one {p : ℕ} (_hp : 0 < p) : ∀ e, 1 ≤ e → p ^ e + 1 ≤ sigmaPE p e
  | 0, h => by omega
  | 1, _ => by simp [sigmaPE]
  | e + 2, _ => by
      have h1 : 1 ≤ sigmaPE p (e + 1) := sigmaPE_pos p (e + 1)
      change p ^ (e + 2) + 1 ≤ sigmaPE p (e + 1) + p ^ (e + 2)
      omega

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
  have h1 : (p - 1) * q * sigmaPE q e ≤ (q - 1) * p * sigmaPE q e :=
    Nat.mul_le_mul_right (sigmaPE q e) hle
  have h2 : (q - 1) * p * sigmaPE q e < p * (q * q ^ e) := by
    calc
      (q - 1) * p * sigmaPE q e = p * ((q - 1) * sigmaPE q e) := by ring
      _ < p * (q * q ^ e) := Nat.mul_lt_mul_of_pos_left hsub (Nat.lt_trans Nat.zero_lt_one hp)
  have h3 : q * ((p - 1) * sigmaPE q e) < q * (p * q ^ e) := by
    calc
      q * ((p - 1) * sigmaPE q e) = (p - 1) * q * sigmaPE q e := by ring
      _ < p * (q * q ^ e) := lt_of_le_of_lt h1 h2
      _ = q * (p * q ^ e) := by ring
  exact Nat.lt_of_mul_lt_mul_left h3

private lemma odd_prod_of_odd :
    ∀ (L : List (ℕ × ℕ)), (∀ x ∈ L, Odd x.1) → Odd (L.map fun x => x.1 ^ x.2).prod
  | [], _ => by simp
  | a :: rest, h => by
    rw [List.map_cons, List.prod_cons]
    exact (h a (List.mem_cons_self ..)).pow.mul
      (odd_prod_of_odd rest fun x hx => h x (List.mem_cons_of_mem _ hx))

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

/- ### Section 2: Master Interval-Coverage (`Covered A 7 3`), Base Seeds & Multiplicative Lifting -/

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

private lemma covered_add_rest {A S : Finset ℕ} {n : ℕ}
    (hAS : A ⊆ S) (hA : Covered A 7 3)
    (hLG : 10 ≤ ∑ a ∈ A, a) (hS : ∀ r ∈ S, 3 * r ≤ n)
    (hsum : 3 * n ≤ 4 * ∑ a ∈ A, a) (hn : 276507 ≤ n) :
    Covered S 7 3 := by
  have haux : ∀ R : Finset ℕ, Disjoint A R → (∀ r ∈ R, 3 * r ≤ n) → Covered (A ∪ R) 7 3 := by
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

private lemma mulPowList_props :
    ∀ (ys : List (ℕ × ℕ)) {A : Finset ℕ} {d k : ℕ},
      k + ys.length = 4 →
      276507 * 173 ^ k ≤ d →
      d * (ys.map fun y => y.1 ^ y.2).prod < BOUND →
      (∀ y ∈ ys, y.1.Prime ∧ 173 ≤ y.1 ∧ 1 ≤ y.2) →
      ys.Pairwise (fun x y => x.1 < y.1) →
      (∀ y ∈ ys, Nat.Coprime d y.1) →
      (∀ a ∈ A, a ∣ d ∧ a < d) →
      Covered A 7 3 →
      270000 ≤ ∑ a ∈ A, a →
      3 * d ≤ 4 * ∑ a ∈ A, a →
      let P := (ys.map fun y => y.1 ^ y.2).prod
      ∃ B : Finset ℕ, (∀ x ∈ B, x ∣ d * P ∧ x < d * P) ∧
        Covered B 7 3 ∧ 270000 ≤ ∑ x ∈ B, x ∧ 3 * (d * P) ≤ 4 * ∑ x ∈ B, x
  | [], A, d, _, _, _, _, _, _, _, hAdvd, hAcov, hA270, hAratio =>
    ⟨A, by simpa using hAdvd, hAcov, hA270, by simpa using hAratio⟩
  | y :: yrest, A, d, k, hklen, hdk, hb, hP, hpw, hcop, hAdvd, hAcov, hA270, hAratio => by
    rw [List.pairwise_cons] at hpw
    have hy := hP y (List.mem_cons_self ..)
    have hcop_y : Nat.Coprime d y.1 := hcop y (List.mem_cons_self ..)
    have hLG : 7 + 3 ≤ ∑ a ∈ A, a := by omega
    have hGp : 4 * y.1 ≤ (∑ a ∈ A, a) - 2 * 7 + 1 := by
      cases yrest with
      | nil =>
        have hk3 : k = 3 := by simp at hklen; omega
        subst hk3
        have hd12 : 1431674994519 ≤ d := le_trans (by decide +kernel : 1431674994519 ≤ 276507 * 173 ^ 3) hdk
        have h1 : 1431674994519 * y.1 < 10 ^ 21 := by
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hb
          exact lt_of_le_of_lt (Nat.mul_le_mul hd12 (Nat.le_self_pow (by omega) y.1)) hb
        have hy_cap : y.1 ≤ 698482549 := by
          by_contra hge
          have h2 : 1431674994519 * 698482550 ≤ 1431674994519 * y.1 := Nat.mul_le_mul_left _ (by omega)
          have hnum : 10 ^ 21 ≤ 1431674994519 * 698482550 := by decide +kernel
          omega
        have hS12 : 1073756245889 ≤ ∑ a ∈ A, a := by
          have : 3 * 1431674994519 ≤ 4 * ∑ a ∈ A, a := le_trans (Nat.mul_le_mul_left 3 hd12) hAratio
          omega
        omega
      | cons z zrest =>
        by_cases hk0 : k = 0
        · subst hk0
          have hpow4 : y.1 ^ 4 ≤ ((y :: z :: zrest).map fun w => w.1 ^ w.2).prod := by
            have hlen4 : (y :: z :: zrest).length = 4 := by omega
            rw [← hlen4]
            apply pow_length_le_prod
            intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact ⟨le_refl _, hy.2.2⟩
            · exact ⟨Nat.le_of_lt (hpw.1 w hw'), (hP w (List.mem_cons_of_mem _ hw')).2.2⟩
          have hd0 : 276507 ≤ d := by simpa using hdk
          have h1 : 276507 * y.1 ^ 4 < 10 ^ 21 := lt_of_le_of_lt (Nat.mul_le_mul hd0 hpow4) hb
          have hy_cap : y.1 ≤ 7754 := by
            by_contra hgt
            have h2 : 276507 * 7755 ^ 4 ≤ 276507 * y.1 ^ 4 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4)
            have hnum : 10 ^ 21 ≤ 276507 * 7755 ^ 4 := by decide +kernel
            omega
          omega
        · have hk1 : 1 ≤ k := by omega
          have hd7 : 47835711 ≤ d := by
            have h173 : 173 ^ 1 ≤ 173 ^ k := Nat.pow_le_pow_right (by decide) hk1
            have h1 : 47835711 ≤ 276507 * 173 ^ 1 := by decide
            exact le_trans h1 (le_trans (Nat.mul_le_mul_left 276507 h173) hdk)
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
          have h1 : 47835711 * y.1 ^ 2 < 10 ^ 21 := lt_of_le_of_lt (Nat.mul_le_mul hd7 hpow2) hb
          have hy_cap : y.1 ≤ 4572185 := by
            by_contra hgt
            have h2 : 47835711 * 4572186 ^ 2 ≤ 47835711 * y.1 ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
            have hnum : 10 ^ 21 ≤ 47835711 * 4572186 ^ 2 := by decide +kernel
            omega
          have hS7 : 35876783 ≤ ∑ a ∈ A, a := by
            have : 3 * 47835711 ≤ 4 * ∑ a ∈ A, a := le_trans (Nat.mul_le_mul_left 3 hd7) hAratio
            omega
          omega
    have hmp := mulPowSet_props (fun a ha => (hAdvd a ha).1) (fun a ha => (hAdvd a ha).2)
      hcop_y hy.1 hAcov hLG hGp y.2
    have hA1_270 : 270000 ≤ ∑ x ∈ mulPowSet A y.1 y.2, x := by
      rw [hmp.2.1]; exact le_trans hA270 (Nat.le_mul_of_pos_right _ (sigmaPE_pos y.1 y.2))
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
    have hdk' : 276507 * 173 ^ (k + 1) ≤ d * y.1 ^ y.2 := by
      rw [pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul hdk (le_trans hy.2.1 (Nat.le_self_pow (by omega) y.1))
    have hb' : d * y.1 ^ y.2 * (yrest.map fun z => z.1 ^ z.2).prod < BOUND := by
      simp only [List.map_cons, List.prod_cons] at hb; linarith
    have hrec := mulPowList_props yrest (k := k + 1) (by simp at hklen; omega) hdk' hb'
      (fun z hz => hP z (List.mem_cons_of_mem _ hz))
      hpw.2 hcop_rest hmp.1 hmp.2.2 hA1_270 hA1_ratio
    rcases hrec with ⟨B, hBdvd, hBcov, hB270, hBratio⟩
    simp only [List.map_cons, List.prod_cons]
    rw [show d * (y.1 ^ y.2 * (yrest.map fun z => z.1 ^ z.2).prod) =
        d * y.1 ^ y.2 * (yrest.map fun z => z.1 ^ z.2).prod by ring]
    exact ⟨B, hBdvd, hBcov, hB270, hBratio⟩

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
  decide (270000 ≤ seed.sum + big.sum) &&
  decide (3 * M' ≤ 4 * (seed.sum + big.sum))

private lemma checkBaseDivs_sound {seed : List ℕ} {L : ℕ} {base : List (ℕ × ℕ)}
    (hcov0 : Covered seed.toFinset L 3) (hsum0 : ∑ x ∈ seed.toFinset, x = seed.sum)
    (hLG0 : L + 3 ≤ ∑ x ∈ seed.toFinset, x)
    (hchk : checkBaseDivs seed L base = true) :
    let M' := (base.map fun x => x.1 ^ x.2).prod
    ∃ A : Finset ℕ, seed.toFinset ⊆ A ∧
      (∀ x ∈ A, x ∣ M' ∧ x < M') ∧
      Covered A L 3 ∧ 270000 ≤ ∑ x ∈ A, x ∧ 3 * M' ≤ 4 * ∑ x ∈ A, x := by
  set M' := (base.map fun x => x.1 ^ x.2).prod
  set big := sortList ((divsOfList base).filter fun x => !seed.contains x && decide (x < M'))
  simp only [checkBaseDivs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hinc, hseedD⟩, hbigD⟩, hstep⟩, h270⟩, hrat⟩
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
  · rw [hcov.2, hsum0]; exact h270
  · rw [hcov.2, hsum0]; exact hrat

/- ### Section 3: Certified Prime Chain `primes173` (`173..2099`, 278 primes) & Hybrid DFS -/

private def primes173 : List ℕ :=
  [173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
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
   2069, 2081, 2083, 2087, 2089, 2099]

private def hasSmallFactor (m : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any fun d =>
    decide (d < m) && decide (m % d = 0)

private lemma not_prime_of_hasSmallFactor {m : ℕ} (h : hasSmallFactor m = true) : ¬ m.Prime := by
  simp only [hasSmallFactor, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨d, hdmem, hdlt, hdmod⟩
  have hd2 : 2 ≤ d := by
    have hall : [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].all
        (fun k => decide (2 ≤ k)) = true := by decide
    exact decide_eq_true_eq.mp ((List.all_eq_true.mp hall) d hdmem)
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdmod) with h1 | h2 <;> omega

private def checkPrimeChain : List ℕ → Bool
  | [] => true
  | [p] => decide (p = 2099)
  | p :: q :: rest =>
    decide (2 ≤ p) && decide (p < q) &&
    ((List.range (q - p - 1)).all fun i => hasSmallFactor (p + 1 + i)) &&
    checkPrimeChain (q :: rest)

private lemma checkPrimeChain_primes173 : checkPrimeChain primes173 = true := by decide +kernel

private lemma checkPrimeChain_tail :
    ∀ {p : ℕ} {rest : List ℕ}, checkPrimeChain (p :: rest) = true → checkPrimeChain rest = true
  | _, [], _ => rfl
  | _, _ :: _, h => by simp only [checkPrimeChain, Bool.and_eq_true] at h; exact h.2

private lemma checkPrimeChain_drop :
    ∀ (k : ℕ) {L : List ℕ}, checkPrimeChain L = true → checkPrimeChain (L.drop k) = true
  | 0, _, h => h
  | _ + 1, [], _ => rfl
  | k + 1, _ :: _, h => checkPrimeChain_drop k (checkPrimeChain_tail h)

private lemma checkPrimeChain_head_ge2 :
    ∀ {p : ℕ} {rest : List ℕ}, checkPrimeChain (p :: rest) = true → 2 ≤ p
  | _, [], h => by simp only [checkPrimeChain, decide_eq_true_eq] at h; omega
  | _, _ :: _, h => by simp only [checkPrimeChain, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1

private lemma checkPrimeChain_singleton {p : ℕ} (h : checkPrimeChain [p] = true) : p = 2099 := by
  simpa [checkPrimeChain] using h

private lemma checkPrimeChain_mem_ge2 :
    ∀ {L : List ℕ}, checkPrimeChain L = true → ∀ q ∈ L, 2 ≤ q
  | [], _, _, h => by cases h
  | a :: as, hchk, q, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hm'
    · exact checkPrimeChain_head_ge2 hchk
    · exact checkPrimeChain_mem_ge2 (checkPrimeChain_tail hchk) q hm'

private lemma checkPrimeChain_next {p q : ℕ} {_rest : List ℕ}
    (hchk : checkPrimeChain (p :: q :: _rest) = true) {r : ℕ} (hr : r.Prime)
    (hge : p ≤ r) (hne : r ≠ p) : q ≤ r := by
  simp only [checkPrimeChain, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  by_contra hlt
  have hfac := hchk.1.2 (r - p - 1) (List.mem_range.mpr (by omega))
  rw [show p + 1 + (r - p - 1) = r by omega] at hfac
  exact not_prime_of_hasSmallFactor hfac hr

private lemma prime_step_list :
    ∀ {ps : List ℕ} {ys : List (ℕ × ℕ)},
      checkPrimeChain ps = true →
      ys.length ≤ ps.length →
      (∀ y ∈ ys, y.1.Prime ∧ 1 ≤ y.2) →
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
    have hp2 : 2 ≤ p := checkPrimeChain_head_ge2 hchk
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
          exact checkPrimeChain_next hchk hz'.1 (by omega) (by omega)
    have hrec := prime_step_list (checkPrimeChain_tail hchk) (by simp at hlen; omega)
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
          have hq2 := checkPrimeChain_mem_ge2 (checkPrimeChain_tail hchk) q (List.mem_of_mem_take hq)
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

private lemma fst_of_ite_not_false {a b : Bool} (h : (if !a then false else b) = true) : a = true := by
  cases a <;> simp at h ⊢

private lemma snd_of_ite_not_false {a b : Bool} (h : (if !a then false else b) = true) : b = true := by
  cases a <;> simp at h ⊢; exact h

private lemma primes173_head : primes173.head? = some 173 := rfl

-- O(1) unique-q leaf checker for rem = 1 (Δ = 6)
private def checkLeafA2 (d1 s1 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, qa, sp =>
    if BOUND ≤ d1 * qa then true
    else if s1 * sp = 2 * d1 * qa + 6 then false
    else checkLeafA2 d1 s1 q fuel (qa * q) (sp + qa * q)

private lemma checkLeafA2_sound {d1 s1 q : ℕ} (hq : 0 < q) :
    ∀ (fuel e : ℕ),
      checkLeafA2 d1 s1 q fuel (q ^ e) (sigmaPE q e) = true →
      ∀ a, e ≤ a → a < e + fuel → d1 * q ^ a < BOUND →
        s1 * sigmaPE q a ≠ 2 * d1 * q ^ a + 6
  | 0, _, hchk, _, _, _, _ => by simp [checkLeafA2] at hchk
  | fuel + 1, e, hchk, a, hae, halt, hbd => by
      simp only [checkLeafA2] at hchk
      by_cases hstop : BOUND ≤ d1 * q ^ e
      · have hle : d1 * q ^ e ≤ d1 * q ^ a :=
          Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hq hae)
        omega
      · simp only [hstop, ↓reduceIte] at hchk
        by_cases heq : s1 * sigmaPE q e = 2 * d1 * q ^ e + 6
        · simp only [heq, ↓reduceIte] at hchk; cases hchk
        · simp only [heq, ↓reduceIte] at hchk
          by_cases ha : a = e
          · subst ha; exact heq
          · have hnext : q ^ e * q = q ^ (e + 1) := by rw [pow_succ]
            rw [hnext] at hchk
            exact checkLeafA2_sound hq fuel (e + 1) hchk a (by omega) (by omega) hbd

private def checkLeaf (d1 s1 pLo : ℕ) : Bool :=
  let denom := 2 * d1 - s1
  if denom = 0 then true
  else
    let ok1 :=
      if s1 ≤ 6 then true
      else if (s1 - 6) % denom ≠ 0 then true
      else
        let q := (s1 - 6) / denom
        if q < pLo || BOUND ≤ d1 * q || q % 6 ≠ 1 ||
           (q + 1) % 7 = 0 || (q + 1) % 11 = 0 || (q + 1) % 19 = 0 || s1 % q = 0 then true
        else false
    if !ok1 then false
    else
      let q := s1 / denom + 1
      if q < pLo || BOUND ≤ d1 * q * q then true
      else checkLeafA2 d1 s1 q 10 (q * q) (1 + q + q * q)

private lemma checkLeaf_sound {d1 s1 pLo q a : ℕ}
    (hchk : checkLeaf d1 s1 pLo = true)
    (hs1_def : s1 < 2 * d1) (hs1_gt6 : 6 < s1)
    (hqP : q.Prime) (hqOdd : Odd q) (hq173 : 173 ≤ q) (hq_lo : pLo ≤ q) (ha1 : 1 ≤ a)
    (hbd : d1 * q ^ a < BOUND)
    (hsp3 : sigmaPE q a % 3 ≠ 0) (hsp7 : sigmaPE q a % 7 ≠ 0)
    (hsp11 : sigmaPE q a % 11 ≠ 0) (hsp19 : sigmaPE q a % 19 ≠ 0)
    (hs1q : s1 % q ≠ 0)
    (heq : s1 * sigmaPE q a = 2 * d1 * q ^ a + 6) :
    False := by
  set denom := 2 * d1 - s1
  have hden_pos : 0 < denom := by omega
  have hden_ne : denom ≠ 0 := by omega
  unfold checkLeaf at hchk
  simp only [show 2 * d1 - s1 = denom from rfl, hden_ne, ↓reduceIte] at hchk
  by_cases ha_eq1 : a = 1
  · subst ha_eq1
    have hsig1 : sigmaPE q 1 = q + 1 := by simp [sigmaPE]; ring
    rw [hsig1] at heq hsp3 hsp7 hsp11 hsp19
    rw [pow_one] at heq hbd
    have hmul : denom * q = s1 - 6 := by
      have h1 : denom * q + s1 * q = 2 * d1 * q := by
        change (2 * d1 - s1) * q + s1 * q = 2 * d1 * q
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : s1 * (q + 1) = s1 * q + s1 := by ring
      omega
    have hmod0 : (s1 - 6) % denom = 0 := by rw [← hmul, Nat.mul_mod_right]
    have hdiv_eq : (s1 - 6) / denom = q := by rw [← hmul, Nat.mul_div_cancel_left q hden_pos]
    have hq_mod6 : q % 6 = 1 := by
      have h3m : q % 3 ≠ 0 := fun h0 => by
        rcases hqP.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
      have h3_1 : q % 3 = 1 := by omega
      have h2_1 : q % 2 = 1 := by rcases hqOdd with ⟨k, hk⟩; omega
      omega
    have hs1_notle : ¬ (s1 ≤ 6) := by omega
    have hok1_false : (if s1 ≤ 6 then true
      else if (s1 - 6) % denom ≠ 0 then true
      else
        let q0 := (s1 - 6) / denom
        if q0 < pLo || BOUND ≤ d1 * q0 || q0 % 6 ≠ 1 ||
           (q0 + 1) % 7 = 0 || (q0 + 1) % 11 = 0 || (q0 + 1) % 19 = 0 || s1 % q0 = 0 then true
        else false) = false := by
      simp only [hs1_notle, hmod0, ne_eq, not_true_eq_false, ↓reduceIte, hdiv_eq]
      have h1 : ¬ (q < pLo) := by omega
      have h2 : ¬ (BOUND ≤ d1 * q) := by omega
      have h3 : ¬ (q % 6 ≠ 1) := by omega
      simp only [h1, h2, h3, hsp7, hsp11, hsp19, hs1q, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    simp only [hok1_false, Bool.not_false, ↓reduceIte] at hchk
    cases hchk
  · have ha2 : 2 ≤ a := by omega
    have hok2 : (let q0 := s1 / denom + 1
      if q0 < pLo || BOUND ≤ d1 * q0 * q0 then true
      else checkLeafA2 d1 s1 q0 10 (q0 * q0) (1 + q0 + q0 * q0)) = true :=
      snd_of_ite_not_false hchk
    -- Prove q = s1 / denom + 1 uniquely for ALL a ≥ 2!
    have hsig_split : sigmaPE q a = sigmaPE q (a - 1) + q ^ a := by
      cases a with
      | zero => omega
      | succ k => simp [sigmaPE]
    have hden_eq : denom * q ^ a + 6 = s1 * sigmaPE q (a - 1) := by
      rw [hsig_split] at heq
      have h2d : denom * q ^ a + s1 * q ^ a = 2 * d1 * q ^ a := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have hmul : s1 * (sigmaPE q (a - 1) + q ^ a) = s1 * sigmaPE q (a - 1) + s1 * q ^ a := by ring
      omega
    have hlo_mul : s1 < denom * q := by
      have hge1 : q ^ (a - 1) + 1 ≤ sigmaPE q (a - 1) := sigmaPE_ge_pow_add_one hqP.pos (a - 1) (by omega)
      have h1 : s1 * q ^ (a - 1) + s1 ≤ denom * q ^ a + 6 := by
        calc
          s1 * q ^ (a - 1) + s1 = s1 * (q ^ (a - 1) + 1) := by ring
          _ ≤ s1 * sigmaPE q (a - 1) := Nat.mul_le_mul_left s1 hge1
          _ = denom * q ^ a + 6 := hden_eq.symm
      have hqpow : q ^ a = q ^ (a - 1) * q := by
        cases a with
        | zero => omega
        | succ k => simp [pow_succ]
      rw [hqpow] at h1
      have h2 : q ^ (a - 1) * s1 < q ^ (a - 1) * (denom * q) := by
        have : s1 * q ^ (a - 1) < denom * (q ^ (a - 1) * q) := by omega
        linarith
      exact Nat.lt_of_mul_lt_mul_left h2
    have hhi_mul : (q - 1) * denom < s1 := by
      have hsub := sigmaPE_mul_sub hqP.one_lt (a - 1)
      rw [show a - 1 + 1 = a by omega] at hsub
      have h1 : (q - 1) * (denom * q ^ a + 6) = s1 * ((q - 1) * sigmaPE q (a - 1)) := by
        rw [hden_eq]; ring
      have h2 : (q - 1) * denom * q ^ a < s1 * q ^ a := by
        have h3 : (q - 1) * sigmaPE q (a - 1) < q ^ a := by omega
        have h4 : s1 * ((q - 1) * sigmaPE q (a - 1)) < s1 * q ^ a := Nat.mul_lt_mul_of_pos_left h3 (by omega)
        have h5 : (q - 1) * denom * q ^ a ≤ (q - 1) * (denom * q ^ a + 6) := by
          have : (q - 1) * (denom * q ^ a + 6) = (q - 1) * denom * q ^ a + (q - 1) * 6 := by ring
          omega
        omega
      exact Nat.lt_of_mul_lt_mul_right h2
    have hq_unique : q = s1 / denom + 1 := by
      have hdm : denom * (s1 / denom) + s1 % denom = s1 := Nat.div_add_mod s1 denom
      have hmlt : s1 % denom < denom := Nat.mod_lt s1 hden_pos
      have hge : s1 / denom + 1 ≤ q := by
        by_contra hlt
        have : q ≤ s1 / denom := by omega
        have : denom * q ≤ denom * (s1 / denom) := Nat.mul_le_mul_left denom this
        omega
      have hle : q ≤ s1 / denom + 1 := by
        by_contra hgt
        have : s1 / denom + 1 ≤ q - 1 := by omega
        have : (s1 / denom + 1) * denom ≤ (q - 1) * denom := Nat.mul_le_mul_right denom this
        have : (s1 / denom + 1) * denom = denom * (s1 / denom) + denom := by ring
        omega
      omega
    rw [← hq_unique] at hok2
    have hd1_pos : 0 < d1 := by omega
    have hq2_bd : d1 * q * q < BOUND := by
      have hq2_le : q ^ 2 ≤ q ^ a := Nat.pow_le_pow_right hqP.pos ha2
      have : d1 * q * q = d1 * q ^ 2 := by ring
      rw [this]; exact lt_of_le_of_lt (Nat.mul_le_mul_left d1 hq2_le) hbd
    have ha_lt12 : a < 12 := by
      by_contra hge12
      have h1 : 173 ^ 12 ≤ q ^ a := le_trans (Nat.pow_le_pow_left hq173 12) (Nat.pow_le_pow_right hqP.pos (by omega))
      have h2 : BOUND ≤ 173 ^ 12 := by decide +kernel
      have h3 : q ^ a ≤ d1 * q ^ a := Nat.le_mul_of_pos_left _ hd1_pos
      omega
    have hnot_or : ¬ (q < pLo ∨ BOUND ≤ d1 * q * q) := by omega
    simp only [Bool.or_eq_true, decide_eq_true_eq, hnot_or, ↓reduceIte] at hok2
    have hq2_eq : q * q = q ^ 2 := by ring
    have hs2_eq : 1 + q + q ^ 2 = sigmaPE q 2 := by simp [sigmaPE]
    rw [hq2_eq, hs2_eq] at hok2
    exact checkLeafA2_sound hqP.pos 10 2 hok2 a ha2 (by omega) hbd heq

-- Telescoping p3 ≡ 1 (mod 6) loop above 2099 (rem = 2, a3 = 1)
private def checkAboveLoop (d0 s0 p : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if BOUND ≤ d0 * p * (p + 2) then true
    else if 2 * s0 ≤ (2 * d0 - s0) * p then true
    else
      let ok :=
        if (p + 1) % 7 = 0 || (p + 1) % 11 = 0 || (p + 1) % 19 = 0 || s0 % p = 0 then true
        else
          let d1 := d0 * p
          let s1 := s0 * (p + 1)
          if 2 * d1 ≤ s1 then true
          else checkLeaf d1 s1 (p + 2)
      if !ok then false
      else checkAboveLoop d0 s0 (p + 6) fuel

private lemma checkAboveLoop_sound {d0 s0 : ℕ} :
    ∀ (fuel p : ℕ),
      checkAboveLoop d0 s0 p fuel = true →
      ∀ (k : ℕ), k < fuel →
        let p' := p + 6 * k
        d0 * p' * (p' + 2) < BOUND →
        (2 * d0 - s0) * p' < 2 * s0 →
        (p' + 1) % 7 ≠ 0 → (p' + 1) % 11 ≠ 0 → (p' + 1) % 19 ≠ 0 → s0 % p' ≠ 0 →
        s0 * (p' + 1) < 2 * (d0 * p') →
        checkLeaf (d0 * p') (s0 * (p' + 1)) (p' + 2) = true
  | 0, _, _, _, hk, _, _, _, _, _, _, _ => by omega
  | fuel + 1, p, hchk, k, hk, hbd, hab, h7, h11, h19, hs0p, hdef1 => by
      simp only [checkAboveLoop] at hchk
      have hle_p : p ≤ p + 6 * k := by omega
      have hbd0 : ¬ (BOUND ≤ d0 * p * (p + 2)) := by
        have h1 : d0 * p * (p + 2) ≤ d0 * (p + 6 * k) * (p + 6 * k + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left d0 hle_p) (by omega)
        omega
      have hab0 : ¬ (2 * s0 ≤ (2 * d0 - s0) * p) := by
        have h1 : (2 * d0 - s0) * p ≤ (2 * d0 - s0) * (p + 6 * k) := Nat.mul_le_mul_left _ hle_p
        omega
      simp only [hbd0, hab0, ↓reduceIte] at hchk
      cases k with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero] at h7 h11 h19 hs0p hdef1 ⊢
        have hok := fst_of_ite_not_false hchk
        have hskip : ¬ ((((p + 1) % 7 = 0 ∨ (p + 1) % 11 = 0) ∨ (p + 1) % 19 = 0) ∨ s0 % p = 0) := by omega
        have hnotab : ¬ (2 * (d0 * p) ≤ s0 * (p + 1)) := by omega
        simpa only [Bool.or_eq_true, decide_eq_true_eq, hskip, hnotab, ↓reduceIte] using hok
      | succ k' =>
        have hrec_chk : checkAboveLoop d0 s0 (p + 6) fuel = true := snd_of_ite_not_false hchk
        have hrew : p + 6 + 6 * k' = p + 6 * (k' + 1) := by ring
        rw [← hrew] at hbd hab h7 h11 h19 hs0p hdef1 ⊢
        exact checkAboveLoop_sound fuel (p + 6) hrec_chk k' (by omega) hbd hab h7 h11 h19 hs0p hdef1

private def checkAbove2101 (d0 s0 : ℕ) : Bool :=
  if BOUND ≤ d0 * 2101 * 2103 then true
  else if 2 * s0 ≤ (2 * d0 - s0) * 2101 then true
  else if 2 * d0 ≤ s0 then true
  else
    let pCap := min (Nat.sqrt (BOUND / d0)) ((2 * s0 - 1) / (2 * d0 - s0))
    checkAboveLoop d0 s0 2101 ((pCap - 2101) / 6 + 1)

private lemma checkAbove2101_sound {d0 s0 p3 p4 a4 : ℕ}
    (hchk : checkAbove2101 d0 s0 = true)
    (hs0_def : s0 < 2 * d0) (hs0_gt6 : 6 < s0)
    (hp3P : p3.Prime) (hp3Odd : Odd p3) (hp3_ge : 2101 ≤ p3)
    (hp4P : p4.Prime) (hp4Odd : Odd p4) (hp34 : p3 < p4) (ha4 : 1 ≤ a4)
    (hbd : d0 * (p3 * p4 ^ a4) < BOUND)
    (hdef1 : s0 * (p3 + 1) < 2 * (d0 * p3))
    (hp3_3 : (p3 + 1) % 3 ≠ 0) (hp3_7 : (p3 + 1) % 7 ≠ 0)
    (hp3_11 : (p3 + 1) % 11 ≠ 0) (hp3_19 : (p3 + 1) % 19 ≠ 0) (hs0_p3 : s0 % p3 ≠ 0)
    (hp4_3 : sigmaPE p4 a4 % 3 ≠ 0) (hp4_7 : sigmaPE p4 a4 % 7 ≠ 0)
    (hp4_11 : sigmaPE p4 a4 % 11 ≠ 0) (hp4_19 : sigmaPE p4 a4 % 19 ≠ 0)
    (hs1_p4 : (s0 * (p3 + 1)) % p4 ≠ 0)
    (heq : s0 * ((p3 + 1) * sigmaPE p4 a4) = 2 * (d0 * (p3 * p4 ^ a4)) + 6) :
    False := by
  have hp4_ge : p3 + 2 ≤ p4 := by rcases hp3Odd with ⟨a, ha⟩; rcases hp4Odd with ⟨b, hb⟩; omega
  have hbd_p3 : d0 * p3 * (p3 + 2) < BOUND := by
    have h1 : p3 + 2 ≤ p4 ^ a4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
    have h2 : d0 * p3 * (p3 + 2) ≤ d0 * (p3 * p4 ^ a4) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left d0 (Nat.mul_le_mul_left p3 h1)
    omega
  -- Telescoping abundancy: (p3+1)*sigmaPE p4 a4 < (p3+2)*p4^a4 -> (2*d0 - s0)*p3 < 2*s0
  have hab_p3 : (2 * d0 - s0) * p3 < 2 * s0 := by
    have hrat := sigmaPE_lt_ratio (p := p3 + 2) (q := p4) (by omega) hp4_ge a4
    rw [show p3 + 2 - 1 = p3 + 1 by omega] at hrat
    have h1 : 2 * (d0 * (p3 * p4 ^ a4)) < s0 * ((p3 + 1) * sigmaPE p4 a4) := by omega
    have h2 : s0 * ((p3 + 1) * sigmaPE p4 a4) < s0 * ((p3 + 2) * p4 ^ a4) :=
      Nat.mul_lt_mul_of_pos_left hrat (by omega)
    have h3 : (2 * d0 * p3) * p4 ^ a4 < (s0 * (p3 + 2)) * p4 ^ a4 := by
      have : 2 * (d0 * (p3 * p4 ^ a4)) = (2 * d0 * p3) * p4 ^ a4 := by ring
      have : s0 * ((p3 + 2) * p4 ^ a4) = (s0 * (p3 + 2)) * p4 ^ a4 := by ring
      omega
    have h4 : 2 * d0 * p3 < s0 * (p3 + 2) := Nat.lt_of_mul_lt_mul_right h3
    have h5 : (2 * d0 - s0) * p3 + s0 * p3 = 2 * d0 * p3 := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have h6 : s0 * (p3 + 2) = s0 * p3 + 2 * s0 := by ring
    omega
  have h1 : ¬ (BOUND ≤ d0 * 2101 * 2103) := by
    have : d0 * 2101 * 2103 ≤ d0 * p3 * (p3 + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left d0 hp3_ge) (by omega)
    omega
  have h2 : ¬ (2 * s0 ≤ (2 * d0 - s0) * 2101) := by
    have : (2 * d0 - s0) * 2101 ≤ (2 * d0 - s0) * p3 := Nat.mul_le_mul_left _ hp3_ge
    omega
  have h3 : ¬ (2 * d0 ≤ s0) := by omega
  unfold checkAbove2101 at hchk
  simp only [h1, h2, h3, ↓reduceIte] at hchk
  set pCap := min (Nat.sqrt (BOUND / d0)) ((2 * s0 - 1) / (2 * d0 - s0))
  have hd0_pos : 0 < d0 := by omega
  have hp3_le_cap : p3 ≤ pCap := by
    apply le_min
    · rw [Nat.le_sqrt]
      rw [Nat.le_div_iff_mul_le hd0_pos]
      have : p3 * p3 * d0 ≤ d0 * p3 * (p3 + 2) := by
        calc
          p3 * p3 * d0 = d0 * p3 * p3 := by ring
          _ ≤ d0 * p3 * (p3 + 2) := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * d0 - s0)]
      have : p3 * (2 * d0 - s0) = (2 * d0 - s0) * p3 := by ring
      omega
  have hp3_mod6 : p3 % 6 = 1 := by
    have h3m : p3 % 3 ≠ 0 := fun h0 => by
      rcases hp3P.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have h3_1 : p3 % 3 = 1 := by omega
    have h2_1 : p3 % 2 = 1 := by rcases hp3Odd with ⟨m, hm⟩; omega
    omega
  set k := (p3 - 2101) / 6
  have hp3_eq : 2101 + 6 * k = p3 := by omega
  have hk_lt : k < (pCap - 2101) / 6 + 1 := by omega
  have hleaf := checkAboveLoop_sound ((pCap - 2101) / 6 + 1) 2101 hchk k hk_lt
    (hp3_eq.symm ▸ hbd_p3) (hp3_eq.symm ▸ hab_p3) (hp3_eq.symm ▸ hp3_7) (hp3_eq.symm ▸ hp3_11)
    (hp3_eq.symm ▸ hp3_19) (hp3_eq.symm ▸ hs0_p3) (hp3_eq.symm ▸ hdef1)
  rw [hp3_eq] at hleaf
  exact checkLeaf_sound hleaf hdef1 (by nlinarith) hp4P hp4Odd (by omega) hp4_ge ha4
    (by rw [mul_assoc]; exact hbd) hp4_3 hp4_7 hp4_11 hp4_19 hs1_p4
    (by convert heq using 1 <;> ring)

-- Hybrid rem = 2 checker (primes in ps up to 2099, then checkAbove2101)
private def checkExpRem2 (p d0 s0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pa, sp =>
    if BOUND ≤ d0 * pa * (p + 2) then true
    else
      let ok :=
        if sp % 3 = 0 || sp % 7 = 0 || sp % 11 = 0 || sp % 19 = 0 then true
        else
          let d1 := d0 * pa
          let s1 := s0 * sp
          if 2 * d1 ≤ s1 then true
          else checkLeaf d1 s1 (p + 2)
      if !ok then false
      else checkExpRem2 p d0 s0 fuel (pa * p) (sp + pa * p)

private lemma checkExpRem2_sound {p d0 s0 : ℕ} (hp : 173 ≤ p) :
    ∀ (fuel e : ℕ),
      checkExpRem2 p d0 s0 fuel (p ^ e) (sigmaPE p e) = true →
      ∀ a, e ≤ a → a < e + fuel → d0 * p ^ a * (p + 2) < BOUND →
        sigmaPE p a % 3 ≠ 0 → sigmaPE p a % 7 ≠ 0 → sigmaPE p a % 11 ≠ 0 → sigmaPE p a % 19 ≠ 0 →
        s0 * sigmaPE p a < 2 * (d0 * p ^ a) →
        checkLeaf (d0 * p ^ a) (s0 * sigmaPE p a) (p + 2) = true
  | 0, _, hchk, _, _, _, _, _, _, _, _, _ => by simp [checkExpRem2] at hchk
  | fuel + 1, e, hchk, a, hae, halt, hbd, h3, h7, h11, h19, hdef1 => by
      simp only [checkExpRem2] at hchk
      by_cases hstop : BOUND ≤ d0 * p ^ e * (p + 2)
      · have hle : d0 * p ^ e * (p + 2) ≤ d0 * p ^ a * (p + 2) :=
          Nat.mul_le_mul_right (p + 2) (Nat.mul_le_mul_left d0 (Nat.pow_le_pow_right (by omega) hae))
        omega
      · simp only [hstop, ↓reduceIte] at hchk
        by_cases ha : a = e
        · subst ha
          have hok := fst_of_ite_not_false hchk
          have hskip : ¬ (((sigmaPE p a % 3 = 0 ∨ sigmaPE p a % 7 = 0) ∨ sigmaPE p a % 11 = 0) ∨ sigmaPE p a % 19 = 0) := by omega
          have hnotab : ¬ (2 * (d0 * p ^ a) ≤ s0 * sigmaPE p a) := by omega
          simpa only [Bool.or_eq_true, decide_eq_true_eq, hskip, hnotab, ↓reduceIte] using hok
        · have hrec_chk : checkExpRem2 p d0 s0 fuel (p ^ e * p) (sigmaPE p e + p ^ e * p) = true :=
            snd_of_ite_not_false hchk
          have hnext : p ^ e * p = p ^ (e + 1) := by rw [pow_succ]
          rw [hnext] at hrec_chk
          exact checkExpRem2_sound hp fuel (e + 1) hrec_chk a (by omega) (by omega) hbd h3 h7 h11 h19 hdef1

private def checkRem2 : List ℕ → ℕ → ℕ → Bool
  | [], d0, s0 =>
      decide (BOUND ≤ d0 * 2101 * 2101 * 2103) && checkAbove2101 d0 s0
  | p :: rest, d0, s0 =>
      if BOUND ≤ d0 * p * (p + 2) then true
      else if s0 * p * (p + 2) ≤ 2 * d0 * (p - 1) * (p + 1) then true
      else
        let ok := if s0 % p = 0 then true else checkExpRem2 p d0 s0 10 p (1 + p)
        if !ok then false
        else checkRem2 rest d0 s0

private lemma checkRem2_sound :
    ∀ (ps : List ℕ) {d0 s0 p3 a3 p4 a4 : ℕ},
      checkPrimeChain ps = true →
      checkRem2 ps d0 s0 = true →
      (∀ p ∈ ps.head?, p ≤ p3) →
      (ps = [] → 2101 ≤ p3) →
      s0 < 2 * d0 → 6 < s0 →
      p3.Prime → Odd p3 → 173 ≤ p3 → 1 ≤ a3 →
      p4.Prime → Odd p4 → p3 < p4 → 1 ≤ a4 →
      d0 * (p3 ^ a3 * p4 ^ a4) < BOUND →
      s0 * sigmaPE p3 a3 < 2 * (d0 * p3 ^ a3) →
      sigmaPE p3 a3 % 3 ≠ 0 → sigmaPE p3 a3 % 7 ≠ 0 → sigmaPE p3 a3 % 11 ≠ 0 → sigmaPE p3 a3 % 19 ≠ 0 →
      s0 % p3 ≠ 0 →
      sigmaPE p4 a4 % 3 ≠ 0 → sigmaPE p4 a4 % 7 ≠ 0 → sigmaPE p4 a4 % 11 ≠ 0 → sigmaPE p4 a4 % 19 ≠ 0 →
      (s0 * sigmaPE p3 a3) % p4 ≠ 0 →
      s0 * (sigmaPE p3 a3 * sigmaPE p4 a4) = 2 * (d0 * (p3 ^ a3 * p4 ^ a4)) + 6 →
      False
  | [], d0, s0, p3, a3, p4, a4, _, hchk, _, h2101, hs0_def, hs0_gt6, hp3P, hp3Odd, _, ha3,
      hp4P, hp4Odd, hp34, ha4, hbd, hdef1, h3_3, h3_7, h3_11, h3_19, hs0_p3, h4_3, h4_7, h4_11, h4_19, hs1_p4, heq => by
      have hp3_ge : 2101 ≤ p3 := h2101 rfl
      have hp4_ge : p3 + 2 ≤ p4 := by rcases hp3Odd with ⟨x, hx⟩; rcases hp4Odd with ⟨y, hy⟩; omega
      simp only [checkRem2, Bool.and_eq_true, decide_eq_true_eq] at hchk
      by_cases ha3_1 : a3 = 1
      · subst ha3_1
        have hs1 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
        rw [hs1] at hdef1 h3_3 h3_7 h3_11 h3_19 hs1_p4 heq
        rw [pow_one] at hbd hdef1 heq
        exact checkAbove2101_sound hchk.2 hs0_def hs0_gt6 hp3P hp3Odd hp3_ge hp4P hp4Odd hp34 ha4
          hbd hdef1 h3_3 h3_7 h3_11 h3_19 hs0_p3 h4_3 h4_7 h4_11 h4_19 hs1_p4 heq
      · have ha3_2 : 2 ≤ a3 := by omega
        have h1 : 2101 * 2101 ≤ p3 ^ a3 := by
          rw [← sq]; exact le_trans (Nat.pow_le_pow_left hp3_ge 2) (Nat.pow_le_pow_right hp3P.pos ha3_2)
        have h2 : 2103 ≤ p4 ^ a4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h3 : d0 * 2101 * 2101 * 2103 ≤ d0 * (p3 ^ a3 * p4 ^ a4) := by
          calc
            d0 * 2101 * 2101 * 2103 = d0 * ((2101 * 2101) * 2103) := by ring
            _ ≤ d0 * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left d0 (Nat.mul_le_mul h1 h2)
        omega
  | p :: rest, d0, s0, p3, a3, p4, a4, hchain, hchk, hhd, _, hs0_def, hs0_gt6, hp3P, hp3Odd, hp3_173, ha3,
      hp4P, hp4Odd, hp34, ha4, hbd, hdef1, h3_3, h3_7, h3_11, h3_19, hs0_p3, h4_3, h4_7, h4_11, h4_19, hs1_p4, heq => by
      have hp_le : p ≤ p3 := hhd p rfl
      have hp4_ge : p3 + 2 ≤ p4 := by rcases hp3Odd with ⟨x, hx⟩; rcases hp4Odd with ⟨y, hy⟩; omega
      have hp_ge2 : 2 ≤ p := checkPrimeChain_head_ge2 hchain
      simp only [checkRem2] at hchk
      have hnot_bd : ¬ (BOUND ≤ d0 * p * (p + 2)) := by
        have h1 : p ≤ p3 ^ a3 := le_trans hp_le (Nat.le_self_pow (by omega) p3)
        have h2 : p + 2 ≤ p4 ^ a4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
        have h3 : d0 * p * (p + 2) ≤ d0 * (p3 ^ a3 * p4 ^ a4) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left d0 (Nat.mul_le_mul h1 h2)
        omega
      have hnot_ab : ¬ (s0 * p * (p + 2) ≤ 2 * d0 * (p - 1) * (p + 1)) := by
        intro hab_le
        have hr1 : (p - 1) * sigmaPE p3 a3 < p * p3 ^ a3 := sigmaPE_lt_ratio (by omega) hp_le a3
        have hr2 : (p + 1) * sigmaPE p4 a4 < (p + 2) * p4 ^ a4 := by
          have := sigmaPE_lt_ratio (p := p + 2) (q := p4) (by omega) (by omega) a4
          rwa [show p + 2 - 1 = p + 1 by omega] at this
        have hprod : ((p - 1) * (p + 1)) * (sigmaPE p3 a3 * sigmaPE p4 a4) <
            (p * (p + 2)) * (p3 ^ a3 * p4 ^ a4) := by
          have hpos1 : 0 < (p + 1) * sigmaPE p4 a4 := Nat.mul_pos (by omega) (sigmaPE_pos p4 a4)
          have hpos2 : 0 < p * p3 ^ a3 := Nat.mul_pos (by omega) (pow_pos hp3P.pos a3)
          calc
            ((p - 1) * (p + 1)) * (sigmaPE p3 a3 * sigmaPE p4 a4)
                = ((p - 1) * sigmaPE p3 a3) * ((p + 1) * sigmaPE p4 a4) := by ring
            _ < (p * p3 ^ a3) * ((p + 1) * sigmaPE p4 a4) := Nat.mul_lt_mul_of_pos_right hr1 hpos1
            _ < (p * p3 ^ a3) * ((p + 2) * p4 ^ a4) := Nat.mul_lt_mul_of_pos_left hr2 hpos2
            _ = (p * (p + 2)) * (p3 ^ a3 * p4 ^ a4) := by ring
        have h1 : ((p - 1) * (p + 1)) * (s0 * (sigmaPE p3 a3 * sigmaPE p4 a4)) <
            (s0 * p * (p + 2)) * (p3 ^ a3 * p4 ^ a4) := by
          have := Nat.mul_lt_mul_of_pos_left hprod (by omega : 0 < s0)
          linarith
        have h2 : (s0 * p * (p + 2)) * (p3 ^ a3 * p4 ^ a4) ≤
            ((p - 1) * (p + 1)) * (2 * (d0 * (p3 ^ a3 * p4 ^ a4))) := by
          have := Nat.mul_le_mul_right (p3 ^ a3 * p4 ^ a4) hab_le
          linarith
        have h3 : 2 * (d0 * (p3 ^ a3 * p4 ^ a4)) < s0 * (sigmaPE p3 a3 * sigmaPE p4 a4) := by omega
        have h4 : ((p - 1) * (p + 1)) * (2 * (d0 * (p3 ^ a3 * p4 ^ a4))) <
            ((p - 1) * (p + 1)) * (s0 * (sigmaPE p3 a3 * sigmaPE p4 a4)) :=
          Nat.mul_lt_mul_of_pos_left h3 (Nat.mul_pos (by omega) (by omega))
        omega
      simp only [hnot_bd, hnot_ab, ↓reduceIte] at hchk
      by_cases hp_eq : p3 = p
      · subst hp_eq
        have hexp : checkExpRem2 p3 d0 s0 10 p3 (1 + p3) = true := by
          have hok := fst_of_ite_not_false hchk
          simpa only [hs0_p3, ↓reduceIte] using hok
        have ha3_lt11 : a3 < 11 := by
          by_contra hge11
          have h1 : 173 ^ 11 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_left hp3_173 11) (Nat.pow_le_pow_right hp3P.pos (by omega))
          have h2 : BOUND ≤ 173 ^ 11 := by decide +kernel
          have hd0_pos : 0 < d0 := by omega
          have h3 : p3 ^ a3 ≤ d0 * (p3 ^ a3 * p4 ^ a4) := by
            have hp4_pos : 1 ≤ p4 ^ a4 := Nat.one_le_pow _ _ hp4P.pos
            calc p3 ^ a3 = 1 * (p3 ^ a3 * 1) := by ring
              _ ≤ d0 * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul hd0_pos (Nat.mul_le_mul_left _ hp4_pos)
          omega
        have hbd_e : d0 * p3 ^ a3 * (p3 + 2) < BOUND := by
          have h1 : p3 + 2 ≤ p4 ^ a4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
          have h2 : d0 * p3 ^ a3 * (p3 + 2) ≤ d0 * (p3 ^ a3 * p4 ^ a4) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left d0 (Nat.mul_le_mul_left _ h1)
          omega
        have hexp' : checkExpRem2 p3 d0 s0 10 (p3 ^ 1) (sigmaPE p3 1) = true := by
          have hs1 : sigmaPE p3 1 = 1 + p3 := by simp [sigmaPE]
          rw [pow_one, hs1]; exact hexp
        have hleaf := checkExpRem2_sound hp3_173 10 1 hexp' a3 ha3 (by omega) hbd_e h3_3 h3_7 h3_11 h3_19 hdef1
        exact checkLeaf_sound hleaf hdef1 (by
          have : 1 ≤ sigmaPE p3 a3 := sigmaPE_pos p3 a3
          nlinarith) hp4P hp4Odd (by omega) hp4_ge ha4 (by rw [mul_assoc]; exact hbd)
          h4_3 h4_7 h4_11 h4_19 hs1_p4 (by convert heq using 1 <;> ring)
      · have hrest_chk : checkRem2 rest d0 s0 = true := snd_of_ite_not_false hchk
        have hrest_hd : ∀ q ∈ rest.head?, q ≤ p3 := by
          intro q hq
          cases rest with
          | nil => simp at hq
          | cons q0 rrest =>
            simp only [List.head?_cons, Option.mem_some_iff] at hq; subst hq
            exact checkPrimeChain_next hchain hp3P hp_le hp_eq
        have hrest_nil : rest = [] → 2101 ≤ p3 := by
          intro hnil; subst hnil
          have hp2099 : p = 2099 := checkPrimeChain_singleton hchain
          rcases hp3Odd with ⟨m, hm⟩
          omega
        exact checkRem2_sound rest (checkPrimeChain_tail hchain) hrest_chk hrest_hd hrest_nil
          hs0_def hs0_gt6 hp3P hp3Odd hp3_173 ha3 hp4P hp4Odd hp34 ha4 hbd hdef1
          h3_3 h3_7 h3_11 h3_19 hs0_p3 h4_3 h4_7 h4_11 h4_19 hs1_p4 heq

-- Structurally recursive exponent loop and step DFS (for rem = 3 and rem = 4)
private def checkStepExp (next : List ℕ → ℕ → ℕ → Bool) (p : ℕ) (rest : List ℕ) (d s minRest : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pa, sp =>
    if BOUND ≤ d * pa * minRest then true
    else
      let okA :=
        if sp % 3 = 0 || sp % 7 = 0 || sp % 11 = 0 || sp % 19 = 0 then true
        else
          let d1 := d * pa
          let s1 := s * sp
          if 2 * d1 ≤ s1 then true
          else next rest d1 s1
      if !okA then false
      else checkStepExp next p rest d s minRest fuel (pa * p) (sp + pa * p)

private lemma checkStepExp_sound {next : List ℕ → ℕ → ℕ → Bool} {p : ℕ} {rest : List ℕ} {d s minRest : ℕ}
    (hp173 : 173 ≤ p) :
    ∀ (fuel e : ℕ),
      checkStepExp next p rest d s minRest fuel (p ^ e) (sigmaPE p e) = true →
      ∀ a, e ≤ a → a < e + fuel → d * p ^ a * minRest < BOUND →
        sigmaPE p a % 3 ≠ 0 → sigmaPE p a % 7 ≠ 0 → sigmaPE p a % 11 ≠ 0 → sigmaPE p a % 19 ≠ 0 →
        s * sigmaPE p a < 2 * (d * p ^ a) →
        next rest (d * p ^ a) (s * sigmaPE p a) = true
  | 0, _, hchk, _, _, _, _, _, _, _, _, _ => by simp [checkStepExp] at hchk
  | fuel + 1, e, hchk, a, hae, halt, hbd, h3, h7, h11, h19, hdef1 => by
      simp only [checkStepExp] at hchk
      by_cases hstop : BOUND ≤ d * p ^ e * minRest
      · have hle : d * p ^ e * minRest ≤ d * p ^ a * minRest :=
          Nat.mul_le_mul_right minRest (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) hae))
        omega
      · simp only [hstop, ↓reduceIte] at hchk
        by_cases ha : a = e
        · subst ha
          have hok := fst_of_ite_not_false hchk
          have hskip : ¬ (((sigmaPE p a % 3 = 0 ∨ sigmaPE p a % 7 = 0) ∨ sigmaPE p a % 11 = 0) ∨ sigmaPE p a % 19 = 0) := by omega
          have hnotab : ¬ (2 * (d * p ^ a) ≤ s * sigmaPE p a) := by omega
          simpa only [Bool.or_eq_true, decide_eq_true_eq, hskip, hnotab, ↓reduceIte] using hok
        · have hrec : checkStepExp next p rest d s minRest fuel (p ^ e * p) (sigmaPE p e + p ^ e * p) = true :=
            snd_of_ite_not_false hchk
          have hnext : p ^ e * p = p ^ (e + 1) := by rw [pow_succ]
          rw [hnext] at hrec
          exact checkStepExp_sound hp173 fuel (e + 1) hrec a (by omega) (by omega) hbd h3 h7 h11 h19 hdef1

private def checkStepRem (k : ℕ) (next : List ℕ → ℕ → ℕ → Bool) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => false
  | p :: rest, d, s =>
    if (p :: rest).length < k then false
    else
      let tk := (p :: rest).take k
      if BOUND ≤ d * tk.prod then true
      else if s * tk.prod ≤ 2 * d * (tk.map (· - 1)).prod then true
      else
        let minRest := (rest.take (k - 1)).prod
        let okP := if s % p = 0 then true else checkStepExp next p rest d s minRest 10 p (1 + p)
        if !okP then false
        else checkStepRem k next rest d s

private def checkStepRemHead (k : ℕ) (next : List ℕ → ℕ → ℕ → Bool) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | _ + 1, [], _, _ => false
  | m + 1, p :: rest, d, s =>
    if (p :: rest).length < k then false
    else
      let tk := (p :: rest).take k
      if BOUND ≤ d * tk.prod then true
      else if s * tk.prod ≤ 2 * d * (tk.map (· - 1)).prod then true
      else
        let minRest := (rest.take (k - 1)).prod
        let okP := if s % p = 0 then true else checkStepExp next p rest d s minRest 10 p (1 + p)
        if !okP then false
        else checkStepRemHead k next m rest d s

private lemma checkStepRem_of_head_and_drop (k : ℕ) (next : List ℕ → ℕ → ℕ → Bool) :
    ∀ (m : ℕ) (ps : List ℕ) (d s : ℕ),
      checkStepRemHead k next m ps d s = true →
      checkStepRem k next (ps.drop m) d s = true →
      checkStepRem k next ps d s = true
  | 0, _, _, _, _, hdrop => by simpa using hdrop
  | _ + 1, [], _, _, hhead, _ => by simp [checkStepRemHead] at hhead
  | m + 1, p :: rest, d, s, hhead, hdrop => by
      simp only [checkStepRemHead] at hhead
      simp only [checkStepRem]
      by_cases h1 : (p :: rest).length < k
      · simp only [h1, ↓reduceIte] at hhead; cases hhead
      · simp only [h1, ↓reduceIte] at hhead ⊢
        by_cases h2 : BOUND ≤ d * ((p :: rest).take k).prod
        · simp only [h2, ↓reduceIte]
        · simp only [h2, ↓reduceIte] at hhead ⊢
          by_cases h3 : s * ((p :: rest).take k).prod ≤ 2 * d * (((p :: rest).take k).map (· - 1)).prod
          · simp only [h3, ↓reduceIte]
          · simp only [h3, ↓reduceIte] at hhead ⊢
            have hok := fst_of_ite_not_false hhead
            have hnext := snd_of_ite_not_false hhead
            simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact checkStepRem_of_head_and_drop k next m rest d s hnext (by simpa using hdrop)

private lemma checkStepRem_sound {k : ℕ} {next : List ℕ → ℕ → ℕ → Bool} (hk3 : 3 ≤ k)
    (hnext_sound : ∀ (ps : List ℕ) (d s : ℕ) (ys : List (ℕ × ℕ)),
      checkPrimeChain ps = true → next ps d s = true →
      ys.length = k - 1 →
      (∀ y ∈ ys, y.1.Prime ∧ Odd y.1 ∧ 173 ≤ y.1 ∧ 1 ≤ y.2) →
      ys.Pairwise (fun x y => x.1 < y.1) →
      (∀ p ∈ ps.head?, ∀ y ∈ ys.head?, p ≤ y.1) →
      (ps = [] → ∀ y ∈ ys.head?, 2101 ≤ y.1) →
      d * (ys.map fun y => y.1 ^ y.2).prod < BOUND →
      s < 2 * d → 6 < s →
      (∀ y ∈ ys, sigmaPE y.1 y.2 % 3 ≠ 0 ∧ sigmaPE y.1 y.2 % 7 ≠ 0 ∧
        sigmaPE y.1 y.2 % 11 ≠ 0 ∧ sigmaPE y.1 y.2 % 19 ≠ 0) →
      (∀ y ∈ ys, s % y.1 ≠ 0) →
      (∀ j, j < ys.length →
        let d' := d * ((ys.take (j + 1)).map fun y => y.1 ^ y.2).prod
        let s' := s * ((ys.take (j + 1)).map fun y => sigmaPE y.1 y.2).prod
        (j + 1 < ys.length → s' < 2 * d') ∧ ∀ y ∈ ys, s' % y.1 ≠ 0) →
      s * (ys.map fun y => sigmaPE y.1 y.2).prod = 2 * (d * (ys.map fun y => y.1 ^ y.2).prod) + 6 →
      False) :
    ∀ (ps : List ℕ) (d s : ℕ) (ys : List (ℕ × ℕ)),
      checkPrimeChain ps = true →
      checkStepRem k next ps d s = true →
      ys.length = k →
      (∀ y ∈ ys, y.1.Prime ∧ Odd y.1 ∧ 173 ≤ y.1 ∧ 1 ≤ y.2) →
      ys.Pairwise (fun x y => x.1 < y.1) →
      (∀ p ∈ ps.head?, ∀ y ∈ ys.head?, p ≤ y.1) →
      (ps = [] → ∀ y ∈ ys.head?, 2101 ≤ y.1) →
      d * (ys.map fun y => y.1 ^ y.2).prod < BOUND →
      s < 2 * d → 6 < s →
      (∀ y ∈ ys, sigmaPE y.1 y.2 % 3 ≠ 0 ∧ sigmaPE y.1 y.2 % 7 ≠ 0 ∧
        sigmaPE y.1 y.2 % 11 ≠ 0 ∧ sigmaPE y.1 y.2 % 19 ≠ 0) →
      (∀ y ∈ ys, s % y.1 ≠ 0) →
      (∀ j, j < ys.length →
        let d' := d * ((ys.take (j + 1)).map fun y => y.1 ^ y.2).prod
        let s' := s * ((ys.take (j + 1)).map fun y => sigmaPE y.1 y.2).prod
        (j + 1 < ys.length → s' < 2 * d') ∧ ∀ y ∈ ys, s' % y.1 ≠ 0) →
      s * (ys.map fun y => sigmaPE y.1 y.2).prod = 2 * (d * (ys.map fun y => y.1 ^ y.2).prod) + 6 →
      False
  | [], _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkStepRem] at hchk
  | p :: rest, d, s, ys, hchain, hchk, hlen, hP, hpw, hhd, _, hbd, hs_def, hs_gt6, hsp, hsy, hpref, heq => by
      simp only [checkStepRem] at hchk
      have hps_len : k ≤ (p :: rest).length := by
        by_contra hlt
        simp only [show (p :: rest).length < k by omega, ↓reduceIte] at hchk; cases hchk
      simp only [show ¬ ((p :: rest).length < k) by omega, ↓reduceIte] at hchk
      have hstep := prime_step_list hchain (by omega)
        (fun y hy => ⟨(hP y hy).1, (hP y hy).2.2.2⟩) hpw hhd
      rw [hlen] at hstep
      have hnot_bd : ¬ (BOUND ≤ d * ((p :: rest).take k).prod) := by
        have := Nat.mul_le_mul_left d hstep.1; omega
      have hnot_ab : ¬ (s * ((p :: rest).take k).prod ≤ 2 * d * (((p :: rest).take k).map (· - 1)).prod) := by
        intro hab_le
        rcases hstep.2 with h0 | hstrict
        · omega
        · have hTm1_pos : 0 < (((p :: rest).take k).map (· - 1)).prod := by
            apply List.prod_pos; intro x hx; rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
            have hq2 := checkPrimeChain_mem_ge2 hchain q (List.mem_of_mem_take hq)
            omega
          have h1 : (((p :: rest).take k).map (· - 1)).prod * (s * (ys.map fun y => sigmaPE y.1 y.2).prod) <
              (s * ((p :: rest).take k).prod) * (ys.map fun y => y.1 ^ y.2).prod := by
            have := Nat.mul_lt_mul_of_pos_left hstrict (by omega : 0 < s)
            linarith
          have h2 : (s * ((p :: rest).take k).prod) * (ys.map fun y => y.1 ^ y.2).prod ≤
              (((p :: rest).take k).map (· - 1)).prod * (2 * (d * (ys.map fun y => y.1 ^ y.2).prod)) := by
            have := Nat.mul_le_mul_right (ys.map fun y => y.1 ^ y.2).prod hab_le
            linarith
          have h3 : 2 * (d * (ys.map fun y => y.1 ^ y.2).prod) < s * (ys.map fun y => sigmaPE y.1 y.2).prod := by omega
          have h4 := Nat.mul_lt_mul_of_pos_left h3 hTm1_pos
          omega
      simp only [hnot_bd, hnot_ab, ↓reduceIte] at hchk
      cases ys with
      | nil => simp at hlen; omega
      | cons y yrest =>
        have hy := hP y (List.mem_cons_self ..)
        have hpy : p ≤ y.1 := hhd p rfl y rfl
        by_cases hyeq : y.1 = p
        · subst hyeq
          have hsy_y : s % y.1 ≠ 0 := hsy y (List.mem_cons_self ..)
          have hgo : checkStepExp next y.1 rest d s (rest.take (k - 1)).prod 10 y.1 (1 + y.1) = true := by
            have hok := fst_of_ite_not_false hchk
            simpa only [hsy_y, ↓reduceIte] using hok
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
                have hyz : y.1 < z0.1 := (List.pairwise_cons.mp hpw).1 z0 (List.mem_cons_self ..)
                exact checkPrimeChain_next hchain hz'.1 (by omega) (by omega)
          have hrest_step := prime_step_list (checkPrimeChain_tail hchain) (by simp at hlen hps_len; omega)
            (fun z hz => ⟨(hP z (List.mem_cons_of_mem _ hz)).1, (hP z (List.mem_cons_of_mem _ hz)).2.2.2⟩)
            (List.pairwise_cons.mp hpw).2 hrest_hd
          rw [show yrest.length = k - 1 by simp at hlen; omega] at hrest_step
          have hbd_e : d * y.1 ^ y.2 * (rest.take (k - 1)).prod < BOUND := by
            simp only [List.map_cons, List.prod_cons] at hbd
            have h1 : d * y.1 ^ y.2 * (rest.take (k - 1)).prod ≤ d * (y.1 ^ y.2 * (yrest.map fun z => z.1 ^ z.2).prod) := by
              rw [mul_assoc]; exact Nat.mul_le_mul_left d (Nat.mul_le_mul_left _ hrest_step.1)
            omega
          have hy2_lt11 : y.2 < 11 := by
            by_contra hge11
            have h1 : 173 ^ 11 ≤ y.1 ^ y.2 := le_trans (Nat.pow_le_pow_left hy.2.2.1 11) (Nat.pow_le_pow_right hy.1.pos (by omega))
            have h2 : BOUND ≤ 173 ^ 11 := by decide +kernel
            have hd_pos : 0 < d := by omega
            have hrest_pos : 1 ≤ (yrest.map fun z => z.1 ^ z.2).prod := Nat.succ_le_of_lt (List.prod_pos fun x hx => by
              rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩; exact pow_pos (hP w (List.mem_cons_of_mem _ hw)).1.pos w.2)
            simp only [List.map_cons, List.prod_cons] at hbd
            have h3 : y.1 ^ y.2 ≤ d * (y.1 ^ y.2 * (yrest.map fun z => z.1 ^ z.2).prod) := by
              calc y.1 ^ y.2 = 1 * (y.1 ^ y.2 * 1) := by ring
                _ ≤ d * (y.1 ^ y.2 * (yrest.map fun z => z.1 ^ z.2).prod) := Nat.mul_le_mul hd_pos (Nat.mul_le_mul_left _ hrest_pos)
            omega
          have hp0 := hpref 0 (by simp)
          simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hp0
          have hdef1 : s * sigmaPE y.1 y.2 < 2 * (d * y.1 ^ y.2) := hp0.1 (by rw [hlen]; omega)
          have hspy := hsp y (List.mem_cons_self ..)
          have hgo' : checkStepExp next y.1 rest d s (rest.take (k - 1)).prod 10 (y.1 ^ 1) (sigmaPE y.1 1) = true := by
            have hs1 : sigmaPE y.1 1 = 1 + y.1 := by simp [sigmaPE]
            rw [pow_one, hs1]; exact hgo
          have hsub := checkStepExp_sound hy.2.2.1 10 1 hgo' y.2 hy.2.2.2 (by omega) hbd_e
            hspy.1 hspy.2.1 hspy.2.2.1 hspy.2.2.2 hdef1
          have hrest_nil : rest = [] → ∀ z ∈ yrest.head?, 2101 ≤ z.1 := by
            intro hnil; simp [hnil] at hps_len; omega
          have hpref' : ∀ j, j < yrest.length →
              let d' := (d * y.1 ^ y.2) * ((yrest.take (j + 1)).map fun z => z.1 ^ z.2).prod
              let s' := (s * sigmaPE y.1 y.2) * ((yrest.take (j + 1)).map fun z => sigmaPE z.1 z.2).prod
              (j + 1 < yrest.length → s' < 2 * d') ∧ ∀ z ∈ yrest, s' % z.1 ≠ 0 := by
            intro j hj
            have hpk := hpref (j + 1) (by simp; omega)
            simp only [List.take_succ_cons, List.map_cons, List.prod_cons, List.length_cons] at hpk
            have hd_rw : d * (y.1 ^ y.2 * ((yrest.take (j + 1)).map fun z => z.1 ^ z.2).prod) =
                d * y.1 ^ y.2 * ((yrest.take (j + 1)).map fun z => z.1 ^ z.2).prod := by ring
            have hs_rw : s * (sigmaPE y.1 y.2 * ((yrest.take (j + 1)).map fun z => sigmaPE z.1 z.2).prod) =
                s * sigmaPE y.1 y.2 * ((yrest.take (j + 1)).map fun z => sigmaPE z.1 z.2).prod := by ring
            rw [hd_rw, hs_rw] at hpk
            exact ⟨fun hlt => hpk.1 (by omega), fun z hz => hpk.2 z (List.mem_cons_of_mem _ hz)⟩
          simp only [List.map_cons, List.prod_cons] at hbd heq
          exact hnext_sound rest (d * y.1 ^ y.2) (s * sigmaPE y.1 y.2) yrest
            (checkPrimeChain_tail hchain) hsub (by simp at hlen; omega)
            (fun z hz => hP z (List.mem_cons_of_mem _ hz)) (List.pairwise_cons.mp hpw).2
            hrest_hd hrest_nil (by linarith) hdef1 (by have := sigmaPE_pos y.1 y.2; nlinarith)
            (fun z hz => hsp z (List.mem_cons_of_mem _ hz))
            (fun z hz => hp0.2 z (List.mem_cons_of_mem _ hz)) hpref' (by linarith)
        · have hrest_chk : checkStepRem k next rest d s = true := snd_of_ite_not_false hchk
          have hrest_hd : ∀ q ∈ rest.head?, ∀ z ∈ (y :: yrest).head?, q ≤ z.1 := by
            intro q hq z hz
            simp only [List.head?_cons, Option.mem_some_iff] at hz; subst hz
            cases rest with
            | nil => simp at hq
            | cons q0 rrest =>
              simp only [List.head?_cons, Option.mem_some_iff] at hq; subst hq
              exact checkPrimeChain_next hchain hy.1 hpy hyeq
          have hrest_nil : rest = [] → ∀ z ∈ (y :: yrest).head?, 2101 ≤ z.1 := by
            intro hnil; subst hnil
            have hp2099 : p = 2099 := checkPrimeChain_singleton hchain
            intro z hz; simp only [List.head?_cons, Option.mem_some_iff] at hz; subst hz
            rcases hy.2.1 with ⟨m, hm⟩; omega
          exact checkStepRem_sound hk3 hnext_sound rest d s (y :: yrest)
            (checkPrimeChain_tail hchain) hrest_chk hlen hP hpw hrest_hd hrest_nil
            hbd hs_def hs_gt6 hsp hsy hpref heq

private def checkRem3 : List ℕ → ℕ → ℕ → Bool := checkStepRem 3 checkRem2
private def checkRem4 : List ℕ → ℕ → ℕ → Bool := checkStepRem 4 checkRem3
private def checkRem4Head : ℕ → List ℕ → ℕ → ℕ → Bool := checkStepRemHead 4 checkRem3

private lemma checkRem3_sound :
    ∀ (ps : List ℕ) (d s : ℕ) (ys : List (ℕ × ℕ)),
      checkPrimeChain ps = true → checkRem3 ps d s = true → ys.length = 3 →
      (∀ y ∈ ys, y.1.Prime ∧ Odd y.1 ∧ 173 ≤ y.1 ∧ 1 ≤ y.2) →
      ys.Pairwise (fun x y => x.1 < y.1) →
      (∀ p ∈ ps.head?, ∀ y ∈ ys.head?, p ≤ y.1) →
      (ps = [] → ∀ y ∈ ys.head?, 2101 ≤ y.1) →
      d * (ys.map fun y => y.1 ^ y.2).prod < BOUND →
      s < 2 * d → 6 < s →
      (∀ y ∈ ys, sigmaPE y.1 y.2 % 3 ≠ 0 ∧ sigmaPE y.1 y.2 % 7 ≠ 0 ∧
        sigmaPE y.1 y.2 % 11 ≠ 0 ∧ sigmaPE y.1 y.2 % 19 ≠ 0) →
      (∀ y ∈ ys, s % y.1 ≠ 0) →
      (∀ j, j < ys.length →
        let d' := d * ((ys.take (j + 1)).map fun y => y.1 ^ y.2).prod
        let s' := s * ((ys.take (j + 1)).map fun y => sigmaPE y.1 y.2).prod
        (j + 1 < ys.length → s' < 2 * d') ∧ ∀ y ∈ ys, s' % y.1 ≠ 0) →
      s * (ys.map fun y => sigmaPE y.1 y.2).prod = 2 * (d * (ys.map fun y => y.1 ^ y.2).prod) + 6 →
      False :=
  checkStepRem_sound (by decide) fun ps d s ys hchain hchk hlen hP hpw hhd hnil hbd hs_def hs_gt6 hsp hsy hpref heq => by
    rcases ys with _ | ⟨y3, _ | ⟨y4, _ | _⟩⟩
    all_goals try (simp at hlen)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hbd heq
    have hy3 := hP y3 (List.mem_cons_self ..)
    have hy4 := hP y4 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h34 : y3.1 < y4.1 := (List.pairwise_cons.mp hpw).1 y4 (List.mem_cons_self ..)
    have hsp3 := hsp y3 (List.mem_cons_self ..)
    have hsp4 := hsp y4 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hp0 := hpref 0 (by simp)
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hp0
    have hdef1 : s * sigmaPE y3.1 y3.2 < 2 * (d * y3.1 ^ y3.2) := hp0.1 (by simp)
    have hs1_p4 : (s * sigmaPE y3.1 y3.2) % y4.1 ≠ 0 := hp0.2 y4 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact checkRem2_sound ps hchain hchk (fun p hp => hhd p hp y3 rfl) (fun h => hnil h y3 rfl)
      hs_def hs_gt6 hy3.1 hy3.2.1 hy3.2.2.1 hy3.2.2.2 hy4.1 hy4.2.1 h34 hy4.2.2.2 hbd hdef1
      hsp3.1 hsp3.2.1 hsp3.2.2.1 hsp3.2.2.2 (hsy y3 (List.mem_cons_self ..))
      hsp4.1 hsp4.2.1 hsp4.2.2.1 hsp4.2.2.2 hs1_p4 heq

private lemma checkRem4_sound :
    ∀ (ps : List ℕ) (d s : ℕ) (ys : List (ℕ × ℕ)),
      checkPrimeChain ps = true → checkRem4 ps d s = true → ys.length = 4 →
      (∀ y ∈ ys, y.1.Prime ∧ Odd y.1 ∧ 173 ≤ y.1 ∧ 1 ≤ y.2) →
      ys.Pairwise (fun x y => x.1 < y.1) →
      (∀ p ∈ ps.head?, ∀ y ∈ ys.head?, p ≤ y.1) →
      (ps = [] → ∀ y ∈ ys.head?, 2101 ≤ y.1) →
      d * (ys.map fun y => y.1 ^ y.2).prod < BOUND →
      s < 2 * d → 6 < s →
      (∀ y ∈ ys, sigmaPE y.1 y.2 % 3 ≠ 0 ∧ sigmaPE y.1 y.2 % 7 ≠ 0 ∧
        sigmaPE y.1 y.2 % 11 ≠ 0 ∧ sigmaPE y.1 y.2 % 19 ≠ 0) →
      (∀ y ∈ ys, s % y.1 ≠ 0) →
      (∀ j, j < ys.length →
        let d' := d * ((ys.take (j + 1)).map fun y => y.1 ^ y.2).prod
        let s' := s * ((ys.take (j + 1)).map fun y => sigmaPE y.1 y.2).prod
        (j + 1 < ys.length → s' < 2 * d') ∧ ∀ y ∈ ys, s' % y.1 ≠ 0) →
      s * (ys.map fun y => sigmaPE y.1 y.2).prod = 2 * (d * (ys.map fun y => y.1 ^ y.2).prod) + 6 →
      False :=
  checkStepRem_sound (by decide) checkRem3_sound

/- ### Section 4: Seed, Base Divisor Certificates, and Balanced DFS Chunks -/

private def seed7 : List ℕ := [1, 3, 7, 9, 11, 19, 21]
private def ev7 : List ℕ := [2, 6]

private lemma seed7_ok : checkInc seed7 = true ∧ checkSeed seed7 7 ev7 = true :=
  ⟨by decide, by decide +kernel⟩

private def pairs27 : List (ℕ × ℕ) := [(2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (4, 1), (4, 2), (4, 3), (4, 4), (5, 1), (5, 2), (5, 3), (5, 4), (6, 1), (6, 2), (6, 3), (7, 1), (7, 2), (8, 1), (8, 2), (9, 1)]
private def minorPairs : List (ℕ × ℕ) := [(7, 1), (4, 3), (3, 4), (4, 4), (6, 3)]

private lemma checkBaseDivs_pairs27 :
    pairs27.all (fun p => checkBaseDivs seed7 7 [(3, 3), (7, p.1), (11, 1), (19, p.2)]) = true := by
  decide +kernel

private def baseM (e7 e19 : ℕ) : ℕ := 3 ^ 3 * 7 ^ e7 * 11 * 19 ^ e19
private def baseS (e7 e19 : ℕ) : ℕ := sigmaPE 3 3 * sigmaPE 7 e7 * sigmaPE 11 1 * sigmaPE 19 e19

-- Balanced DFS chunks across all 9 surviving (e7, e19) pairs (each ≤ 22.2k steps)
private lemma dfs_3_1_c1 : checkRem4Head 6 primes173 (baseM 3 1) (baseS 3 1) = true := by decide +kernel
private lemma dfs_3_1_c2 : checkRem4Head 1 (primes173.drop 6) (baseM 3 1) (baseS 3 1) = true := by decide +kernel
private lemma dfs_3_1_c3 : checkRem4Head 3 (primes173.drop 7) (baseM 3 1) (baseS 3 1) = true := by decide +kernel
private lemma dfs_3_1_c4 : checkRem4Head 1 (primes173.drop 10) (baseM 3 1) (baseS 3 1) = true := by decide +kernel
private lemma dfs_3_1_c5 : checkRem4 (primes173.drop 11) (baseM 3 1) (baseS 3 1) = true := by decide +kernel

private lemma dfs_3_1 : checkRem4 primes173 (baseM 3 1) (baseS 3 1) = true := by
  have h4 : checkRem4 (primes173.drop 10) (baseM 3 1) (baseS 3 1) = true := by
    have hd : (primes173.drop 10).drop 1 = primes173.drop 11 := by simp [List.drop_drop]
    exact checkStepRem_of_head_and_drop 4 checkRem3 1 (primes173.drop 10) _ _ dfs_3_1_c4 (hd ▸ dfs_3_1_c5)
  have h3 : checkRem4 (primes173.drop 7) (baseM 3 1) (baseS 3 1) = true := by
    have hd : (primes173.drop 7).drop 3 = primes173.drop 10 := by simp [List.drop_drop]
    exact checkStepRem_of_head_and_drop 4 checkRem3 3 (primes173.drop 7) _ _ dfs_3_1_c3 (hd ▸ h4)
  have h2 : checkRem4 (primes173.drop 6) (baseM 3 1) (baseS 3 1) = true := by
    have hd : (primes173.drop 6).drop 1 = primes173.drop 7 := by simp [List.drop_drop]
    exact checkStepRem_of_head_and_drop 4 checkRem3 1 (primes173.drop 6) _ _ dfs_3_1_c2 (hd ▸ h3)
  exact checkStepRem_of_head_and_drop 4 checkRem3 6 primes173 _ _ dfs_3_1_c1 h2

private lemma dfs_4_1_c1 : checkRem4Head 7 primes173 (baseM 4 1) (baseS 4 1) = true := by decide +kernel
private lemma dfs_4_1_c2 : checkRem4 (primes173.drop 7) (baseM 4 1) (baseS 4 1) = true := by decide +kernel

private lemma dfs_4_1 : checkRem4 primes173 (baseM 4 1) (baseS 4 1) = true :=
  checkStepRem_of_head_and_drop 4 checkRem3 7 primes173 _ _ dfs_4_1_c1 dfs_4_1_c2

private lemma dfs_3_3_c1 : checkRem4Head 27 primes173 (baseM 3 3) (baseS 3 3) = true := by decide +kernel
private lemma dfs_3_3_c2 : checkRem4 (primes173.drop 27) (baseM 3 3) (baseS 3 3) = true := by decide +kernel

private lemma dfs_3_3 : checkRem4 primes173 (baseM 3 3) (baseS 3 3) = true :=
  checkStepRem_of_head_and_drop 4 checkRem3 27 primes173 _ _ dfs_3_3_c1 dfs_3_3_c2

private lemma dfs_6_1 : checkRem4 primes173 (baseM 6 1) (baseS 6 1) = true := by decide +kernel

private lemma dfs_minor :
    minorPairs.all (fun p => checkRem4 primes173 (baseM p.1 p.2) (baseS p.1 p.2)) = true := by
  decide +kernel

/- ### Section 5: Main Theorem Dispatch -/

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

private lemma prime_ge173_of_ge169 {p : ℕ} (hp : p.Prime) (h : 169 ≤ p) : 173 ≤ p := by
  by_contra hlt; interval_cases p <;> norm_num at hp

private lemma mem_pairs27_of_bound {e7 e19 : ℕ} (he7 : 2 ≤ e7) (he19 : 1 ≤ e19)
    (hlt : baseM e7 e19 * (173 * 179 * 181 * 191) < BOUND) :
    (e7, e19) ∈ pairs27 := by
  have he7_hi : e7 ≤ 9 := by
    by_contra hgt
    have h7 : 7 ^ 10 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) (by omega)
    have h19 : 19 ≤ 19 ^ e19 := Nat.le_self_pow (by omega) 19
    have hle : 3 ^ 3 * 7 ^ 10 * 11 * 19 * (173 * 179 * 181 * 191) ≤ baseM e7 e19 * (173 * 179 * 181 * 191) := by
      unfold baseM
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_left 27 h7)) h19)
    have hcap : BOUND ≤ 3 ^ 3 * 7 ^ 10 * 11 * 19 * (173 * 179 * 181 * 191) := by decide +kernel
    omega
  have he19_hi : e19 ≤ 6 := by
    by_contra hgt
    have h7 : 7 ^ 2 ≤ 7 ^ e7 := Nat.pow_le_pow_right (by decide) he7
    have h19 : 19 ^ 7 ≤ 19 ^ e19 := Nat.pow_le_pow_right (by decide) (by omega)
    have hle : 3 ^ 3 * 7 ^ 2 * 11 * 19 ^ 7 * (173 * 179 * 181 * 191) ≤ baseM e7 e19 * (173 * 179 * 181 * 191) := by
      unfold baseM
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_left 27 h7)) h19)
    have hcap : BOUND ≤ 3 ^ 3 * 7 ^ 2 * 11 * 19 ^ 7 * (173 * 179 * 181 * 191) := by decide +kernel
    omega
  have hchk : (List.range 10).all (fun a =>
      (List.range 7).all fun b =>
        !(decide (2 ≤ a) && decide (1 ≤ b) &&
          decide (baseM a b * (173 * 179 * 181 * 191) < BOUND)) || pairs27.contains (a, b)) = true := by
    decide +kernel
  have h1 := (List.all_eq_true.mp hchk) e7 (List.mem_range.mpr (by omega))
  have h2 := (List.all_eq_true.mp h1) e19 (List.mem_range.mpr (by omega))
  simp only [he7, he19, hlt, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    List.contains_eq_mem, decide_eq_true_eq] at h2
  exact h2

private lemma r1_h4_r1_h3_main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1.H3 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1.H3]
  intro xs ys ⟨hslots, hfold, hlen4⟩ ⟨hP_all, hpw_all⟩ hn hweird hdef
  rcases hslots with _ | ⟨h3, hslots7⟩
  rcases hslots7 with _ | ⟨h7, hslots11⟩
  rcases hslots11 with _ | ⟨h11, hslots19⟩
  rcases hslots19 with _ | ⟨h19, hslotsNil⟩
  cases hslotsNil
  rename_i x3 x7 x11 x19
  rcases x3 with ⟨p3, e3⟩; rcases x7 with ⟨p7, e7⟩; rcases x11 with ⟨p11, e11⟩; rcases x19 with ⟨p19, e19⟩
  have hp3 : p3 = 3 := h3.2.1.symm
  have he3 : e3 = 3 := (h3.2.2.2 rfl).symm
  have hp7 : p7 = 7 := h7.2.1.symm
  have he7 : 2 ≤ e7 := h7.2.2.1
  have hp11 : p11 = 11 := h11.2.1.symm
  have he11 : e11 = 1 := (h11.2.2.2 rfl).symm
  have hp19 : p19 = 19 := h19.2.1.symm
  have he19 : 1 ≤ e19 := h19.2.2.1
  subst hp3; subst he3; subst hp7; subst hp11; subst he11; subst hp19
  set base : List (ℕ × ℕ) := [(3, 3), (7, e7), (11, 1), (19, e19)]
  set n := ((base ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod
  have hnB : n < BOUND := hn
  have hM'_eq : (base.map fun x => x.1 ^ x.2).prod = baseM e7 e19 := by
    simp only [base, baseM, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]; ring
  have hs0_eq : (base.map fun x => sigmaPE x.1 x.2).prod = baseS e7 e19 := by
    simp only [base, baseS, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
  have hys_fold := foldr_props ys 169 hfold
  have hys_P : ∀ y ∈ ys, y.1.Prime ∧ Odd y.1 ∧ 173 ≤ y.1 ∧ 1 ≤ y.2 := fun y hy => by
    have hf := hys_fold y hy
    exact ⟨hf.2.1, hf.2.2.1, prime_ge173_of_ge169 hf.2.1 hf.1, hf.2.2.2⟩
  have hys_pw : ys.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hpw_all).2.1
  have hpw_ne : (base ++ ys).Pairwise (fun x y => x.1 ≠ y.1) := hpw_all.imp fun h => Nat.ne_of_lt h
  have hys_hd : ∀ p ∈ primes173.head?, ∀ y ∈ ys.head?, p ≤ y.1 := by
    intro p hp y hy
    rw [primes173_head, Option.mem_some_iff] at hp; subst hp
    exact (hys_P y (List.mem_of_head? hy)).2.2.1
  -- Minimum tail product 173 * 179 * 181 * 191 ≤ P4
  have hstep0 := prime_step_list checkPrimeChain_primes173 (by rw [hlen4]; decide +kernel)
    (fun y hy => ⟨(hys_P y hy).1, (hys_P y hy).2.2.2⟩) hys_pw hys_hd
  have htk4 : (primes173.take 4).prod = 173 * 179 * 181 * 191 := by decide +kernel
  rw [hlen4, htk4] at hstep0
  set P := (ys.map fun x => x.1 ^ x.2).prod
  set S := (ys.map fun x => sigmaPE x.1 x.2).prod
  have hn_eq : n = baseM e7 e19 * P := by
    simp only [n, P, List.map_append, List.prod_append, hM'_eq]
  have hmem27 : (e7, e19) ∈ pairs27 := mem_pairs27_of_bound he7 he19 (by
    rw [hn_eq] at hnB; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hstep0.1) hnB)
  -- Base coverage + multiplicative lifting -> Covered n.properDivisors 7 3
  have hdiv_chk : checkBaseDivs seed7 7 base = true := (List.all_eq_true.mp checkBaseDivs_pairs27) (e7, e19) hmem27
  have hsd := checkSeed_sound seed7_ok.1 seed7_ok.2
  obtain ⟨A0, hseedSub, hA0dvd, hA0cov, hA0_270, hA0_rat⟩ := checkBaseDivs_sound hsd.1 hsd.2.1 hsd.2.2.1 hdiv_chk
  have hM'_ge : 276507 * 173 ^ 0 ≤ baseM e7 e19 := by
    rw [pow_zero, mul_one, show (276507 : ℕ) = 3 ^ 3 * 7 ^ 2 * 11 * 19 by decide]
    unfold baseM
    exact Nat.mul_le_mul (Nat.mul_le_mul_right 11 (Nat.mul_le_mul_left 27 (Nat.pow_le_pow_right (by decide) he7)))
      (Nat.le_self_pow (by omega) 19)
  have hbase_cop : ∀ y ∈ ys, Nat.Coprime (baseM e7 e19) y.1 := by
    intro y hy; unfold baseM
    have hyP := (hys_P y hy).1; have hy173 := (hys_P y hy).2.2.1
    exact (((Nat.Coprime.pow_left 3 ((Nat.coprime_primes (by decide) hyP).mpr (by omega))).mul_left
      (Nat.Coprime.pow_left e7 ((Nat.coprime_primes (by decide) hyP).mpr (by omega)))).mul_left
      ((Nat.coprime_primes (by decide) hyP).mpr (by omega))).mul_left
      (Nat.Coprime.pow_left e19 ((Nat.coprime_primes (by decide) hyP).mpr (by omega)))
  rw [hM'_eq] at hA0dvd hA0_rat
  obtain ⟨Acop, hAcop_dvd, hAcop_cov, hAcop_270, hAcop_rat⟩ :=
    mulPowList_props ys (k := 0) (by omega) hM'_ge (hn_eq ▸ hnB)
      (fun y hy => ⟨(hys_P y hy).1, (hys_P y hy).2.2.1, (hys_P y hy).2.2.2⟩)
      hys_pw hbase_cop hA0dvd hA0cov hA0_270 hA0_rat
  have hodd_all : ∀ x ∈ base ++ ys, Odd x.1 := by
    intro x hx; rcases List.mem_append.mp hx with hb | hy
    · simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact ⟨1, by dsimp only; decide⟩
      · exact ⟨3, by dsimp only; decide⟩
      · exact ⟨5, by dsimp only; decide⟩
      · exact ⟨9, by dsimp only; decide⟩
    · exact (hys_P x hy).2.1
  have hn_odd : Odd n := odd_prod_of_odd (base ++ ys) hodd_all
  have hn_pos : 0 < n := hn_odd.pos
  have hAcop_sub : Acop ⊆ n.properDivisors := fun x hx =>
    Nat.mem_properDivisors.mpr (by rw [hn_eq]; exact hAcop_dvd x hx)
  have hP_pos : 1 ≤ P := Nat.succ_le_of_lt (List.prod_pos fun x hx => by
    rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩; exact pow_pos (hys_P w hw).1.pos w.2)
  have hn_ge : 276507 ≤ n := by
    rw [hn_eq]; exact le_trans (by simpa using hM'_ge) (Nat.le_mul_of_pos_right _ hP_pos)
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
  have hcov_n : Covered n.properDivisors 7 3 :=
    covered_add_rest hAcop_sub hAcop_cov (by omega) h3r (hn_eq ▸ hAcop_rat) hn_ge
  -- Force Δ = σ(n) - 2*n = 6 uniquely!
  have hsig_n : ∑ m ∈ n.divisors, m = baseS e7 e19 * S := by
    have h1 := sum_divisors_pair_list (base ++ ys) hP_all hpw_ne
    have hprod_eq : ((base ++ ys).map fun x : ℕ × ℕ => x.1 ^ x.2).prod = n := rfl
    rw [hprod_eq, List.map_append, List.prod_append, hs0_eq] at h1
    exact h1
  have hdiv_split : ∑ m ∈ n.divisors, m = (∑ m ∈ n.properDivisors, m) + n := by
    rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; exact add_comm _ _
  have hab_n : 2 * n < ∑ m ∈ n.divisors, m := by
    have hAb : n < ∑ m ∈ n.properDivisors, m := hweird.1; omega
  have hnot_pp : ¬ ∃ B ⊆ n.properDivisors, ∑ m ∈ B, m = n := fun ⟨B, hBs, hBe⟩ => hweird.2 ⟨hn_pos, B, hBs, hBe⟩
  set Δ := (∑ m ∈ n.divisors, m) - 2 * n
  have hΔ_le6 : Δ ≤ 6 := by
    by_contra hgt
    exact hnot_pp (hcov_n.2.1 n (by omega) (by omega))
  have hseed_sub_n : seed7.toFinset ⊆ n.properDivisors := by
    intro x hx; have h1 := hA0dvd x (hseedSub hx)
    have hM_dvd : baseM e7 e19 ∣ n := ⟨P, hn_eq⟩
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans h1.1 hM_dvd, lt_of_lt_of_le h1.2 (Nat.le_of_dvd hn_pos hM_dvd)⟩
  have hΔ_not_seed : ¬ ∃ B ⊆ seed7.toFinset, ∑ x ∈ B, x = Δ := by
    intro ⟨B, hBs, hBe⟩
    have hBn := Finset.Subset.trans hBs hseed_sub_n
    have hsdiff := Finset.sum_sdiff (f := fun x => x) hBn
    exact hnot_pp ⟨n.properDivisors \ B, Finset.sdiff_subset, by omega⟩
  have h480_dvd_s0 : 480 ∣ baseS e7 e19 := by
    unfold baseS
    have h40_12 : sigmaPE 3 3 * sigmaPE 11 1 = 480 := by decide
    exact ⟨sigmaPE 7 e7 * sigmaPE 19 e19, by rw [← h40_12]; ring⟩
  have h480_sig : 480 ∣ ∑ m ∈ n.divisors, m := dvd_trans h480_dvd_s0 ⟨S, hsig_n⟩
  have hΔ_even : Even Δ := by
    obtain ⟨k, hk⟩ := dvd_trans (by decide : 2 ∣ 480) h480_sig
    exact ⟨k - n, by omega⟩
  have hΔ_mem : Δ ∈ ev7 := hsd.2.2.2 Δ (by omega) hΔ_le6 hΔ_even hΔ_not_seed
  have h3_dvd_n : 3 ∣ n := by
    rw [hn_eq]; unfold baseM; exact ⟨3 ^ 2 * 7 ^ e7 * 11 * 19 ^ e19 * P, by ring⟩
  have h3_dvd_Δ : 3 ∣ Δ := Nat.dvd_sub (dvd_trans (by decide : 3 ∣ 480) h480_sig) (dvd_mul_of_dvd_right h3_dvd_n 2)
  have hΔ_eq6 : Δ = 6 := by
    simp only [ev7, List.mem_cons, List.not_mem_nil, or_false] at hΔ_mem
    rcases hΔ_mem with h2 | h6
    · rw [h2] at h3_dvd_Δ; exact False.elim ((by decide : ¬ (3 ∣ 2)) h3_dvd_Δ)
    · exact h6
  have heq_main : baseS e7 e19 * S = 2 * (baseM e7 e19 * P) + 6 := by omega
  -- Exact divisibility constraints from σ(n) = 2*n + 6
  have h9_ndvd_sig : ¬ (9 ∣ ∑ m ∈ n.divisors, m) := by
    intro h9s
    have h9n : 9 ∣ 2 * n := by
      rw [hn_eq]; unfold baseM; exact ⟨2 * 3 * 7 ^ e7 * 11 * 19 ^ e19 * P, by ring⟩
    have h9_6 : 9 ∣ 6 := by rw [← hΔ_eq6]; exact Nat.dvd_sub h9s h9n
    exact (by decide : ¬ (9 ∣ 6)) h9_6
  have h7_ndvd_sig : ¬ (7 ∣ ∑ m ∈ n.divisors, m) := by
    intro h7s
    have h7n : 7 ∣ 2 * n := by
      rw [hn_eq]; unfold baseM
      have h7p : 7 ∣ 7 ^ e7 := dvd_pow_self 7 (by omega)
      exact dvd_mul_of_dvd_right (dvd_trans h7p ⟨3 ^ 3 * 11 * 19 ^ e19 * P, by ring⟩) 2
    have h7_6 : 7 ∣ 6 := by rw [← hΔ_eq6]; exact Nat.dvd_sub h7s h7n
    exact (by decide : ¬ (7 ∣ 6)) h7_6
  have h11_ndvd_sig : ¬ (11 ∣ ∑ m ∈ n.divisors, m) := by
    intro h11s
    have h11n : 11 ∣ 2 * n := by
      rw [hn_eq]; unfold baseM; exact ⟨2 * 3 ^ 3 * 7 ^ e7 * 19 ^ e19 * P, by ring⟩
    have h11_6 : 11 ∣ 6 := by rw [← hΔ_eq6]; exact Nat.dvd_sub h11s h11n
    exact (by decide : ¬ (11 ∣ 6)) h11_6
  have h19_ndvd_sig : ¬ (19 ∣ ∑ m ∈ n.divisors, m) := by
    intro h19s
    have h19n : 19 ∣ 2 * n := by
      rw [hn_eq]; unfold baseM
      have h19p : 19 ∣ 19 ^ e19 := dvd_pow_self 19 (by omega)
      exact dvd_mul_of_dvd_right (dvd_trans h19p ⟨3 ^ 3 * 7 ^ e7 * 11 * P, by ring⟩) 2
    have h19_6 : 19 ∣ 6 := by rw [← hΔ_eq6]; exact Nat.dvd_sub h19s h19n
    exact (by decide : ¬ (19 ∣ 6)) h19_6
  have hs0_dvd_sig : baseS e7 e19 ∣ ∑ m ∈ n.divisors, m := ⟨S, hsig_n⟩
  have hbase_ok : baseS e7 e19 % 9 ≠ 0 ∧ baseS e7 e19 % 7 ≠ 0 ∧ baseS e7 e19 % 11 ≠ 0 ∧ baseS e7 e19 % 19 ≠ 0 :=
    ⟨fun h => h9_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h) hs0_dvd_sig),
     fun h => h7_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h) hs0_dvd_sig),
     fun h => h11_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h) hs0_dvd_sig),
     fun h => h19_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h) hs0_dvd_sig)⟩
  -- Eliminate all 18 bad pairs in pairs27, leaving only the 9 surviving pairs
  have hdfs : checkRem4 primes173 (baseM e7 e19) (baseS e7 e19) = true := by
    have hclass : pairs27.all (fun p =>
        decide (baseS p.1 p.2 % 9 = 0) || decide (baseS p.1 p.2 % 7 = 0) ||
        decide (baseS p.1 p.2 % 11 = 0) || decide (baseS p.1 p.2 % 19 = 0) ||
        decide (p = (3, 1)) || decide (p = (4, 1)) || decide (p = (3, 3)) ||
        decide (p = (6, 1)) || minorPairs.contains p) = true := by decide +kernel
    have h1 := (List.all_eq_true.mp hclass) (e7, e19) hmem27
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h1
    rcases h1 with (((((((h9 | h7) | h11) | h19) | h31) | h41) | h33) | h61) | hmin
    · exact False.elim (hbase_ok.1 h9)
    · exact False.elim (hbase_ok.2.1 h7)
    · exact False.elim (hbase_ok.2.2.1 h11)
    · exact False.elim (hbase_ok.2.2.2 h19)
    · cases h31; exact dfs_3_1
    · cases h41; exact dfs_4_1
    · cases h33; exact dfs_3_3
    · cases h61; exact dfs_6_1
    · exact (List.all_eq_true.mp dfs_minor) (e7, e19) hmin
  -- Verify all hypotheses of checkPrefix_sound
  have hM'_pos : 0 < baseM e7 e19 := by unfold baseM; positivity
  have hP_gt1 : 1 < P := lt_of_lt_of_le (by decide +kernel : 1 < 173 * 179 * 181 * 191) hstep0.1
  have hs0_def : baseS e7 e19 < 2 * baseM e7 e19 := by
    have hsig0 : ∑ m ∈ (baseM e7 e19).divisors, m = baseS e7 e19 := by
      rw [← hM'_eq, ← hs0_eq]
      exact sum_divisors_pair_list base (fun x hx => hP_all x (List.mem_append_left _ hx))
        (List.pairwise_append.mp hpw_ne).1
    rw [← hsig0]
    exact sum_divisors_lt_two_mul_of_deficient hM'_pos
      (hdef _ (Nat.mem_properDivisors.mpr ⟨⟨P, hn_eq⟩, by rw [hn_eq]; exact lt_mul_of_one_lt_right hM'_pos hP_gt1⟩))
  have hs0_gt6 : 6 < baseS e7 e19 := by
    have : 0 < baseS e7 e19 := by unfold baseS; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (sigmaPE_pos _ _) (sigmaPE_pos _ _)) (sigmaPE_pos _ _)) (sigmaPE_pos _ _)
    obtain ⟨k, hk⟩ := h480_dvd_s0
    omega
  have hsp_ok : ∀ y ∈ ys, sigmaPE y.1 y.2 % 3 ≠ 0 ∧ sigmaPE y.1 y.2 % 7 ≠ 0 ∧
      sigmaPE y.1 y.2 % 11 ≠ 0 ∧ sigmaPE y.1 y.2 % 19 ≠ 0 := by
    intro y hy
    have hsp_dvd_S : sigmaPE y.1 y.2 ∣ S := List.dvd_prod (List.mem_map.mpr ⟨y, hy, rfl⟩)
    refine ⟨fun h3 => ?_, fun h7 => ?_, fun h11 => ?_, fun h19 => ?_⟩
    · apply h9_ndvd_sig
      rw [hsig_n]
      exact Nat.mul_dvd_mul (dvd_trans (by decide : 3 ∣ 480) h480_dvd_s0) (dvd_trans (Nat.dvd_of_mod_eq_zero h3) hsp_dvd_S)
    · exact h7_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h7) (dvd_trans hsp_dvd_S (by rw [hsig_n]; exact dvd_mul_left S _)))
    · exact h11_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h11) (dvd_trans hsp_dvd_S (by rw [hsig_n]; exact dvd_mul_left S _)))
    · exact h19_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h19) (dvd_trans hsp_dvd_S (by rw [hsig_n]; exact dvd_mul_left S _)))
  have hnot_dvd_sig : ∀ y ∈ ys, ∀ s' : ℕ, s' ∣ ∑ m ∈ n.divisors, m → s' % y.1 ≠ 0 := by
    intro y hy s' hs' hmod0
    have hy_sig : y.1 ∣ ∑ m ∈ n.divisors, m := dvd_trans (Nat.dvd_of_mod_eq_zero hmod0) hs'
    have hy_pow : y.1 ∣ y.1 ^ y.2 := dvd_pow_self y.1 (by have := (hys_P y hy).2.2.2; omega)
    have hy_n : y.1 ∣ n := dvd_trans hy_pow (dvd_trans (List.dvd_prod (List.mem_map.mpr ⟨y, hy, rfl⟩)) (by rw [hn_eq]; exact dvd_mul_left P _))
    have hy_6 : y.1 ∣ 6 := by rw [← hΔ_eq6]; exact Nat.dvd_sub hy_sig (dvd_mul_of_dvd_right hy_n 2)
    have hy173 := (hys_P y hy).2.2.1
    have hle6 : y.1 ≤ 6 := Nat.le_of_dvd (by decide) hy_6
    omega
  have hpref_all : ∀ k, k < ys.length →
      let d' := baseM e7 e19 * ((ys.take (k + 1)).map fun y => y.1 ^ y.2).prod
      let s' := baseS e7 e19 * ((ys.take (k + 1)).map fun y => sigmaPE y.1 y.2).prod
      (k + 1 < ys.length → s' < 2 * d') ∧ ∀ y ∈ ys, s' % y.1 ≠ 0 := by
    intro k hk
    set pref := ys.take (k + 1); set suff := ys.drop (k + 1)
    have hys_split : ys = pref ++ suff := (List.take_append_drop (k + 1) ys).symm
    have hP_split : P = (pref.map fun y => y.1 ^ y.2).prod * (suff.map fun y => y.1 ^ y.2).prod := by
      conv_lhs => rw [show P = (ys.map fun y => y.1 ^ y.2).prod from rfl, hys_split, List.map_append, List.prod_append]
    have hS_split : S = (pref.map fun y => sigmaPE y.1 y.2).prod * (suff.map fun y => sigmaPE y.1 y.2).prod := by
      conv_lhs => rw [show S = (ys.map fun y => sigmaPE y.1 y.2).prod from rfl, hys_split, List.map_append, List.prod_append]
    have hs'_dvd : baseS e7 e19 * (pref.map fun y => sigmaPE y.1 y.2).prod ∣ ∑ m ∈ n.divisors, m :=
      ⟨(suff.map fun y => sigmaPE y.1 y.2).prod, by rw [hsig_n, hS_split]; ring⟩
    refine ⟨?_, fun y hy => hnot_dvd_sig y hy _ hs'_dvd⟩
    intro hlt
    set d' := baseM e7 e19 * (pref.map fun y => y.1 ^ y.2).prod
    set s' := baseS e7 e19 * (pref.map fun y => sigmaPE y.1 y.2).prod
    have hsuff_ne : suff ≠ [] := by
      intro hnil; have : (ys.drop (k + 1)).length = 0 := by simp [suff, hnil]
      rw [List.length_drop] at this; omega
    have hsuff_gt1 : 1 < (suff.map fun y => y.1 ^ y.2).prod := by
      cases hs : suff with
      | nil => exact False.elim (hsuff_ne hs)
      | cons z zrest =>
        have hz_mem : z ∈ ys := by rw [hys_split, hs]; exact List.mem_append_right pref (List.mem_cons_self ..)
        have hzP := (hys_P z hz_mem).1; have hzE := (hys_P z hz_mem).2.2.2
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
      rw [List.map_append, List.prod_append, List.map_append, List.prod_append, hM'_eq, hs0_eq] at h1
      exact h1
    rw [← hd'_sig]
    exact sum_divisors_lt_two_mul_of_deficient hd'_pos (hdef d' hd'_prop)
  exact checkRem4_sound primes173 (baseM e7 e19) (baseS e7 e19) ys checkPrimeChain_primes173 hdfs
    hlen4 hys_P hys_pw hys_hd (fun h => by cases h) (hn_eq ▸ hnB) hs0_def hs0_gt6
    hsp_ok (fun y hy => hnot_dvd_sig y hy _ hs0_dvd_sig) hpref_all heq_main

end Erdos470Box33H3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1.H3 :=
  Erdos470Box33H3.r1_h4_r1_h3_main
