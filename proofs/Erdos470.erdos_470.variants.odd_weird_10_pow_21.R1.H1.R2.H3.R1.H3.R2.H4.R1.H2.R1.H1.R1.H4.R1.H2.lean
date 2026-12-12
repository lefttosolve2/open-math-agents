import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H4.R1.H2:
-- hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H2.R1.H1.R1.H4.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction PR #230551 by @AndrewRegnier
-- (canonical main 3a300a13ace942af9ad698b6f8df658636f60945, blob 9f9dbbaa0715460d7ee7745ffddbb3731b39f279);
-- reuses Math Neon 3's verified cutoff-169 sibling (R1.H4.R1.H3) interval-coverage and certified DFS framework.

/-!
# Box Closure for `[(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false)]` + 4 Primes ≥ 53 (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1.H2`:
`closes [(3, 3, false), (7, 1, true), (11, 1, false), (19, 1, false)] 53 4 (10 ^ 21)`.

## Proof outline
1. **Abundancy cap `p₁ < 839` & Base coverage (`Δ ∈ {2, 6}`):**
   The prefix ratio is strictly below `(3/2)·(8/7)·(11/10)·(19/18) = 209/105`, forcing `p₁ ≤ 838`.
   Across all `320` admissible `(e₃, e₁₁, e₁₉)` triples (`3 ≤ e₃ ≤ 22`, `1 ≤ e₁₁ ≤ 9`, `1 ≤ e₁₉ ≤ 8`,
   `M · 53·59·61·67 < 10^21`), the seed `[1, 3, 7, 9, 11, 19, 21]` (`sum = 71`, `L = 7`, even missing `{2, 6}`)
   extends over proper divisors of `M = 3^e₃ · 7 · 11^e₁₁ · 19^e₁₉` (starting at `M₀ = 39,501`, `S₀ = 37,299`,
   covering `[7, 37292]`) to `Covered A₀ 7 3` with `37,000 ≤ ∑ A₀` and `3·M ≤ 4·∑ A₀`.
   Multiplicative lifting over `p₁, p₂, p₃` plus `covered_add_rest` gives `Covered d₃.properDivisors 7 3`
   for `d₃ = M · p₁^a₁ · p₂^a₂ · p₃^a₃`, and a direct last-prime case split (`4·p₄ ≤ S₃ - 13` vs `S₃ - 13 < 4·p₄`,
   using `a₄ = 1` and `d₃, p₄ ∈ n.properDivisors`) forces `Δ = σ(n) - 2n ≤ 6`. Since `8 = σ(7) ∣ σ(n)`,
   `Even Δ` gives **`Δ ∈ {2, 6}`**.
2. **Exact `v₃(σ(n))` and `{7, 11, 19}` pruning:**
   - `Δ = 2`: `3, 7, 11, 19 ∤ σ(n)` (`24` bases, `need3 = false`).
   - `Δ = 6`: `27 ∣ n` forces `v₃(σ(n)) = 1` (`3 ∣ σ(n)` and `9 ∤ σ(n)`), splitting into
     `Δ = 6a` (`3 ∣ sM ∧ 9 ∤ sM`, `74` bases, `need3 = false`) and
     `Δ = 6b` (`3 ∤ sM`, `24` bases, `need3 = true`).
3. **Hybrid certified prefix DFS + quadratic-bounded `a₃ = a₄ = 1` sweep + `O(1)` unique-`p₄` leaf:**
   Over `555` sieve-certified primes `primes53` (`53..4139`), high-exponent pairs (`a₃ ≥ 2 ∨ a₄ ≥ 2`) reduce
   in `O(1)` per leaf via `q = (B - Δ)/A` (`a₄ = 1`) and `q = B/A + 1` (`a₄ ≥ 2`), while `a₃ = a₄ = 1`
   is bounded by the exact discriminant interval `[pLoQ, pHiQ]` and checked directly for `(A·p - B) ∤ (B·p + B - Δ)`.
   All three branches close with `0` survivors.
-/

namespace Erdos470Box371119H2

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
    (hsum : 3 * n ≤ 4 * ∑ a ∈ A, a) (hn : 39501 ≤ n) :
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


private lemma delta_le6_of_last_prime {d3 p4 a4 : ℕ}
    (hd3_ge : 5880790377 ≤ d3) (hd3_odd : Odd d3)
    (hp4P : p4.Prime) (hp4_ge : 53 ≤ p4) (hp4_odd : Odd p4) (ha4 : 1 ≤ a4)
    (hcop : Nat.Coprime d3 p4)
    (hn_bd : d3 * p4 ^ a4 < BOUND)
    (hcov3 : Covered d3.properDivisors 7 3)
    (h37 : 37000 ≤ ∑ x ∈ d3.properDivisors, x)
    (hrat3 : 3 * d3 ≤ 4 * ∑ x ∈ d3.properDivisors, x)
    (hdef3 : ∑ x ∈ d3.properDivisors, x < d3)
    (heven_sig3 : Even (∑ x ∈ d3.divisors, x))
    (hsig_n : ∑ m ∈ (d3 * p4 ^ a4).divisors, m = (∑ m ∈ d3.divisors, m) * sigmaPE p4 a4)
    (hab_n : 2 * (d3 * p4 ^ a4) < ∑ m ∈ (d3 * p4 ^ a4).divisors, m)
    (hnot_pp : ¬ ∃ B ⊆ (d3 * p4 ^ a4).properDivisors, ∑ m ∈ B, m = d3 * p4 ^ a4) :
    (∑ m ∈ (d3 * p4 ^ a4).divisors, m) - 2 * (d3 * p4 ^ a4) ≤ 6 := by
  set n := d3 * p4 ^ a4
  set S3 := ∑ x ∈ d3.properDivisors, x
  set Δ := (∑ m ∈ n.divisors, m) - 2 * n
  have hd3_pos : 0 < d3 := by omega
  have hp4_pos : 0 < p4 := hp4P.pos
  have hn_odd : Odd n := hd3_odd.mul (hp4_odd.pow)
  have hn_pos : 0 < n := hn_odd.pos
  have hdiv3_split : ∑ m ∈ d3.divisors, m = S3 + d3 := by
    rw [← Nat.insert_self_properDivisors hd3_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    exact add_comm _ _
  have hdivn_split : ∑ m ∈ n.divisors, m = (∑ m ∈ n.properDivisors, m) + n := by
    rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    exact add_comm _ _
  have hsub_pp : ∀ B ⊆ n.properDivisors, ∑ m ∈ B, m = Δ → False := by
    intro B hBs hBe
    have hsdiff := Finset.sum_sdiff (f := fun x => x) hBs
    exact hnot_pp ⟨n.properDivisors \ B, Finset.sdiff_subset, by omega⟩
  by_cases hGp : 4 * p4 ≤ S3 - 2 * 7 + 1
  · have hmp := mulPowSet_props
      (fun a ha => (Nat.mem_properDivisors.mp ha).1)
      (fun a ha => (Nat.mem_properDivisors.mp ha).2)
      hcop hp4P hcov3 (by omega) hGp a4
    have hAcop_sub : mulPowSet d3.properDivisors p4 a4 ⊆ n.properDivisors := fun x hx =>
      Nat.mem_properDivisors.mpr (hmp.1 x hx)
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
    have hrat_n : 3 * n ≤ 4 * ∑ x ∈ mulPowSet d3.properDivisors p4 a4, x := by
      rw [hmp.2.1]
      calc 3 * (d3 * p4 ^ a4) = (3 * d3) * p4 ^ a4 := by ring
        _ ≤ (4 * S3) * p4 ^ a4 := Nat.mul_le_mul_right _ hrat3
        _ ≤ (4 * S3) * sigmaPE p4 a4 := Nat.mul_le_mul_left _ (sigmaPE_ge_pow p4 a4)
        _ = 4 * (S3 * sigmaPE p4 a4) := by ring
    have hsum_ge : 10 ≤ ∑ x ∈ mulPowSet d3.properDivisors p4 a4, x := by
      rw [hmp.2.1]; exact le_trans (by omega) (Nat.le_mul_of_pos_right S3 (sigmaPE_pos p4 a4))
    have hn_ge : d3 ≤ n := Nat.le_mul_of_pos_right d3 (Nat.succ_le_of_lt (pow_pos hp4_pos a4))
    have hcov_n : Covered n.properDivisors 7 3 :=
      covered_add_rest hAcop_sub hmp.2.2 hsum_ge h3r hrat_n (by omega)
    by_contra hgt
    exact hnot_pp (hcov_n.2.1 n (by omega) (by omega))
  · -- Large p4: S3 - 13 < 4 * p4 -> p4 ≥ 1102648193 -> a4 = 1 forced!
    have hS3_ge : 4410592783 ≤ S3 := by omega
    have hp4_big : 1102648193 ≤ p4 := by omega
    have ha4_eq1 : a4 = 1 := by
      by_contra hne
      have ha4_2 : 2 ≤ a4 := by omega
      have h1 : 1102648193 ^ 2 ≤ p4 ^ a4 :=
        le_trans (Nat.pow_le_pow_left hp4_big 2) (Nat.pow_le_pow_right hp4_pos ha4_2)
      have h2 : 5880790377 * 1102648193 ^ 2 ≤ d3 * p4 ^ a4 := Nat.mul_le_mul hd3_ge h1
      have h3 : BOUND ≤ 5880790377 * 1102648193 ^ 2 := by decide +kernel
      omega
    subst ha4_eq1
    have hn_eq1 : n = d3 * p4 := by simp [n]
    have hsig_eq1 : ∑ m ∈ n.divisors, m = (S3 + d3) * (p4 + 1) := by
      rw [hsig_n, hdiv3_split, show sigmaPE p4 1 = p4 + 1 by simp [sigmaPE]; ring]
    have hdiff_ge2 : 2 ≤ d3 - S3 := by
      obtain ⟨k, hk⟩ := hd3_odd
      obtain ⟨m, hm⟩ := heven_sig3
      omega
    have hΔ_rel : Δ + (d3 - S3) * p4 = S3 + d3 := by
      have h1 : (S3 + d3) * (p4 + 1) = (S3 + d3) * p4 + (S3 + d3) := by ring
      have h2 : (d3 - S3) * p4 + (S3 + d3) * p4 = 2 * (d3 * p4) := by
        have : (d3 - S3) + (S3 + d3) = 2 * d3 := by omega
        calc (d3 - S3) * p4 + (S3 + d3) * p4 = ((d3 - S3) + (S3 + d3)) * p4 := by ring
          _ = (2 * d3) * p4 := by rw [this]
          _ = 2 * (d3 * p4) := by ring
      omega
    have hd3_sub_n : d3.properDivisors ⊆ n.properDivisors := fun x hx => by
      rw [Nat.mem_properDivisors] at hx ⊢
      exact ⟨dvd_trans hx.1 ⟨p4, hn_eq1⟩, lt_of_lt_of_le hx.2 (by rw [hn_eq1]; exact Nat.le_mul_of_pos_right d3 hp4_pos)⟩
    by_contra hgt
    have hΔ7 : 7 ≤ Δ := by omega
    by_cases hcase1 : Δ ≤ S3 - 7
    · obtain ⟨B, hBs, hBe⟩ := hcov3.2.1 Δ hΔ7 hcase1
      exact hsub_pp B (Finset.Subset.trans hBs hd3_sub_n) hBe
    · by_cases hcase2 : d3 + 7 ≤ Δ
      · have hprod_ge : 106 ≤ (d3 - S3) * p4 := by
          calc 106 = 2 * 53 := by decide
            _ ≤ (d3 - S3) * p4 := Nat.mul_le_mul hdiff_ge2 hp4_ge
        obtain ⟨B, hBs, hBe⟩ := hcov3.2.1 (Δ - d3) (by omega) (by omega)
        have hd3_not : d3 ∉ B := fun hm => Nat.lt_irrefl d3 (Nat.mem_properDivisors.mp (hBs hm)).2
        have hd3_mem : d3 ∈ n.properDivisors :=
          Nat.mem_properDivisors.mpr ⟨⟨p4, hn_eq1⟩, by rw [hn_eq1]; exact lt_mul_of_one_lt_right hd3_pos hp4P.one_lt⟩
        refine hsub_pp (insert d3 B) ?_ ?_
        · intro x hx; rw [Finset.mem_insert] at hx
          rcases hx with rfl | hxB
          · exact hd3_mem
          · exact hd3_sub_n (hBs hxB)
        · rw [Finset.sum_insert hd3_not, hBe]; omega
      · -- Case 3: S3 - 7 < Δ ∧ Δ < d3 + 7 -> represent Δ - p4 by B ⊆ d3.properDivisors, then insert p4!
        have hmul_lt : (d3 - S3) * p4 < d3 + 7 := by omega
        have h2p4_lt : 2 * p4 < d3 + 7 :=
          lt_of_le_of_lt (Nat.mul_le_mul_right p4 hdiff_ge2) hmul_lt
        have hp4_le_S3 : p4 + 14 ≤ S3 := by omega
        have hdiff_le5 : d3 - S3 ≤ 5 := by
          by_contra hge6
          have h1 : 6 * p4 ≤ (d3 - S3) * p4 := Nat.mul_le_mul_right p4 (by omega)
          -- S3 - 13 < 4 * p4 and 3 * d3 ≤ 4 * S3 -> 3 * d3 - 52 < 16 * p4 -> 6 * (3*d3 - 52) < 16 * (6*p4) < 16 * (d3 + 7)
          omega
        obtain ⟨B, hBs, hBe⟩ := hcov3.2.1 (Δ - p4) (by omega) (by omega)
        have hp4_not : p4 ∉ B := by
          intro hm
          have hdvd := (Nat.mem_properDivisors.mp (hBs hm)).1
          have h1 : p4 ∣ Nat.gcd d3 p4 := Nat.dvd_gcd hdvd (dvd_refl p4)
          rw [hcop.gcd_eq_one] at h1
          exact hp4P.ne_one (Nat.dvd_one.mp h1)
        have hp4_mem : p4 ∈ n.properDivisors :=
          Nat.mem_properDivisors.mpr ⟨⟨d3, by rw [hn_eq1]; ring⟩,
            by rw [hn_eq1]; exact lt_mul_of_one_lt_left hp4_pos (by omega)⟩
        refine hsub_pp (insert p4 B) ?_ ?_
        · intro x hx; rw [Finset.mem_insert] at hx
          rcases hx with rfl | hxB
          · exact hp4_mem
          · exact hd3_sub_n (hBs hxB)
        · rw [Finset.sum_insert hp4_not, hBe]; omega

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
  decide (37000 ≤ seed.sum + big.sum) &&
  decide (3 * M' ≤ 4 * (seed.sum + big.sum))

private lemma checkBaseDivs_sound {seed : List ℕ} {L : ℕ} {base : List (ℕ × ℕ)}
    (hcov0 : Covered seed.toFinset L 3) (hsum0 : ∑ x ∈ seed.toFinset, x = seed.sum)
    (hLG0 : L + 3 ≤ ∑ x ∈ seed.toFinset, x)
    (hchk : checkBaseDivs seed L base = true) :
    let M' := (base.map fun x => x.1 ^ x.2).prod
    ∃ A : Finset ℕ, seed.toFinset ⊆ A ∧
      (∀ x ∈ A, x ∣ M' ∧ x < M') ∧
      Covered A L 3 ∧ 37000 ≤ ∑ x ∈ A, x ∧ 3 * M' ≤ 4 * ∑ x ∈ A, x := by
  set M' := (base.map fun x => x.1 ^ x.2).prod
  set big := sortList ((divsOfList base).filter fun x => !seed.contains x && decide (x < M'))
  simp only [checkBaseDivs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hinc, hseedD⟩, hbigD⟩, hstep⟩, h37⟩, hrat⟩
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
  · rw [hcov.2, hsum0]; exact h37
  · rw [hcov.2, hsum0]; exact hrat


/- ### Section 3: Certified Prime Chain `primes53` (`53..4139`, 555 primes) & Hybrid DFS -/

private def primes53 : List ℕ :=
  [53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127,
   131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
   223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401,
   409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499,
   503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607,
   613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709,
   719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823,
   827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937,
   941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039,
   1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153,
   1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279,
   1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409,
   1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499,
   1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613,
   1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741,
   1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873,
   1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999,
   2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113,
   2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251,
   2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371,
   2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477,
   2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647,
   2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731,
   2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857,
   2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001,
   3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163,
   3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299,
   3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407,
   3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539,
   3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659,
   3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793,
   3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919,
   3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051,
   4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139]

private def smallPrimes61 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def hasSmallFactor (m : ℕ) : Bool :=
  smallPrimes61.any fun d => decide (d < m) && decide (m % d = 0)

private lemma not_prime_of_hasSmallFactor {m : ℕ} (h : hasSmallFactor m = true) : ¬ m.Prime := by
  simp only [hasSmallFactor, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨d, hdmem, hdlt, hdmod⟩
  have hd2 : 2 ≤ d := by
    have hall : smallPrimes61.all (fun k => decide (2 ≤ k)) = true := by decide
    exact decide_eq_true_eq.mp ((List.all_eq_true.mp hall) d hdmem)
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdmod) with h1 | h2 <;> omega

private def checkPrimeChain : List ℕ → Bool
  | [] => true
  | [p] => decide (p = 4139)
  | p :: q :: rest =>
    decide (2 ≤ p) && decide (p < q) &&
    ((List.range (q - p - 1)).all fun i => hasSmallFactor (p + 1 + i)) &&
    checkPrimeChain (q :: rest)

private lemma checkPrimeChain_primes53 : checkPrimeChain primes53 = true := by decide +kernel

private lemma checkPrimeChain_tail :
    ∀ {p : ℕ} {rest : List ℕ}, checkPrimeChain (p :: rest) = true → checkPrimeChain rest = true
  | _, [], _ => rfl
  | _, _ :: _, h => by simp only [checkPrimeChain, Bool.and_eq_true] at h; exact h.2

private lemma checkPrimeChain_head_ge2 :
    ∀ {p : ℕ} {rest : List ℕ}, checkPrimeChain (p :: rest) = true → 2 ≤ p
  | _, [], h => by simp only [checkPrimeChain, decide_eq_true_eq] at h; omega
  | _, _ :: _, h => by simp only [checkPrimeChain, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1

private lemma checkPrimeChain_singleton {p : ℕ} (h : checkPrimeChain [p] = true) : p = 4139 := by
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
      (ps.take ys.length).prod ≤ (ys.map fun y => y.1 ^ y.2).prod
  | _, [], _, _, _, _, _ => by simp
  | [], _ :: _, _, hlen, _, _, _ => by simp at hlen
  | p :: rest, y :: yrest, hchk, hlen, hP, hpw, hhd => by
    rw [List.pairwise_cons] at hpw
    have hy := hP y (List.mem_cons_self ..)
    have hpy : p ≤ y.1 := hhd p rfl y rfl
    have hhead_pow : p ≤ y.1 ^ y.2 := le_trans hpy (Nat.le_self_pow (by omega) y.1)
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
    exact Nat.mul_le_mul hhead_pow hrec

private lemma fst_of_ite_not_false {a b : Bool} (h : (if !a then false else b) = true) : a = true := by
  cases a <;> simp at h ⊢

private lemma snd_of_ite_not_false {a b : Bool} (h : (if !a then false else b) = true) : b = true := by
  cases a <;> simp at h ⊢; exact h

private lemma primes53_head : primes53.head? = some 53 := rfl
private lemma primes53_len_ge4 : 4 ≤ primes53.length := by decide +kernel
private lemma primes53_take4_prod : (primes53.take 4).prod = 53 * 59 * 61 * 67 := by decide

-- Semantic invariant tracking v3(σ(tail)):
-- need3 = false => 3 ∤ s
-- need3 = true  => 3 ∣ s ∧ 9 ∤ s
private def Need3Ok (need3 : Bool) (s : ℕ) : Prop :=
  if need3 then s % 3 = 0 ∧ s % 9 ≠ 0 else s % 3 ≠ 0

private lemma need3Ok_mul {need3 : Bool} {a b : ℕ} (h : Need3Ok need3 (a * b)) :
    (a % 3 = 0 → need3 = true ∧ a % 9 ≠ 0 ∧ Need3Ok false b) ∧
    (a % 3 ≠ 0 → Need3Ok need3 b) := by
  have h3p : Nat.Prime 3 := by decide
  have hmul3_l : a % 3 = 0 → (a * b) % 3 = 0 := fun ha => by rw [Nat.mul_mod, ha]; simp
  have hmul3_r : b % 3 = 0 → (a * b) % 3 = 0 := fun hb => by rw [Nat.mul_mod, hb]; simp
  have hmul9_l : a % 9 = 0 → (a * b) % 9 = 0 := fun ha => by rw [Nat.mul_mod, ha]; simp
  have hmul9_r : b % 9 = 0 → (a * b) % 9 = 0 := fun hb => by rw [Nat.mul_mod, hb]; simp
  cases need3 with
  | false =>
    simp only [Need3Ok, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact ⟨fun ha3 => False.elim (h (hmul3_l ha3)), fun _ hb3 => h (hmul3_r hb3)⟩
  | true =>
    simp only [Need3Ok, ↓reduceIte] at h ⊢
    rcases h with ⟨h3, h9⟩
    refine ⟨fun ha3 => ⟨trivial, fun ha9 => h9 (hmul9_l ha9), fun hb3 => ?_⟩, fun ha3 => ⟨?_, fun hb9 => h9 (hmul9_r hb9)⟩⟩
    · have ha : 3 ∣ a := Nat.dvd_of_mod_eq_zero ha3
      have hb : 3 ∣ b := Nat.dvd_of_mod_eq_zero hb3
      have h9ab : 9 ∣ a * b := by
        rw [show (9 : ℕ) = 3 * 3 by decide]
        exact Nat.mul_dvd_mul ha hb
      exact h9 (Nat.mod_eq_zero_of_dvd h9ab)
    · have hdvd : 3 ∣ a * b := Nat.dvd_of_mod_eq_zero h3
      rcases h3p.dvd_mul.mp hdvd with ha | hb
      · exact False.elim (ha3 (Nat.mod_eq_zero_of_dvd ha))
      · exact Nat.mod_eq_zero_of_dvd hb

private def bad71119 (sp : ℕ) : Bool :=
  decide (sp % 7 = 0) || decide (sp % 11 = 0) || decide (sp % 19 = 0)

private lemma bad71119_eq_false {sp : ℕ} (h7 : sp % 7 ≠ 0) (h11 : sp % 11 ≠ 0) (h19 : sp % 19 ≠ 0) :
    bad71119 sp = false := by
  simp only [bad71119, Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨⟨h7, h11⟩, h19⟩

private def checkOk3 (need3 : Bool) (sp : ℕ) : Bool :=
  if need3 then decide (sp % 3 = 0) && decide (sp % 9 ≠ 0) else decide (sp % 3 ≠ 0)

private lemma checkOk3_eq_true {need3 : Bool} {sp : ℕ} (h : Need3Ok need3 sp) :
    checkOk3 need3 sp = true := by
  cases need3 <;> simp only [Need3Ok, checkOk3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢ <;> exact h

-- Abundancy tail inequalities for 2, 3, and 4 odd primes
private lemma abundancy_contradiction_2 {d0 s0 P p3 a3 p4 a4 : ℕ}
    (hP : 2 ≤ P) (hp3_ge : P ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp3P : p3.Prime) (_hp4P : p4.Prime)
    (hhab : 2 * (d0 * (p3 ^ a3 * p4 ^ a4)) < s0 * (sigmaPE p3 a3 * sigmaPE p4 a4))
    (hle : s0 * P * (P + 2) ≤ 2 * d0 * (P - 1) * (P + 1)) : False := by
  have hr1 : (P - 1) * sigmaPE p3 a3 < P * p3 ^ a3 := sigmaPE_lt_ratio (by omega) hp3_ge a3
  have hr2 : (P + 1) * sigmaPE p4 a4 < (P + 2) * p4 ^ a4 := by
    have := sigmaPE_lt_ratio (p := P + 2) (q := p4) (by omega) (by omega) a4
    rwa [show P + 2 - 1 = P + 1 by omega] at this
  have hpos1 : 0 < (P + 1) * sigmaPE p4 a4 := Nat.mul_pos (by omega) (sigmaPE_pos p4 a4)
  have hpos2 : 0 < P * p3 ^ a3 := Nat.mul_pos (by omega) (pow_pos hp3P.pos a3)
  have hprod : ((P - 1) * (P + 1)) * (sigmaPE p3 a3 * sigmaPE p4 a4) <
      (P * (P + 2)) * (p3 ^ a3 * p4 ^ a4) := by
    calc ((P - 1) * (P + 1)) * (sigmaPE p3 a3 * sigmaPE p4 a4)
        = ((P - 1) * sigmaPE p3 a3) * ((P + 1) * sigmaPE p4 a4) := by ring
      _ < (P * p3 ^ a3) * ((P + 1) * sigmaPE p4 a4) := Nat.mul_lt_mul_of_pos_right hr1 hpos1
      _ < (P * p3 ^ a3) * ((P + 2) * p4 ^ a4) := Nat.mul_lt_mul_of_pos_left hr2 hpos2
      _ = (P * (P + 2)) * (p3 ^ a3 * p4 ^ a4) := by ring
  have hs0_pos : 0 < s0 := by
    by_contra h0; have : s0 = 0 := by omega
    rw [this] at hhab; simp at hhab
  have h1 : ((P - 1) * (P + 1)) * (s0 * (sigmaPE p3 a3 * sigmaPE p4 a4)) <
      (s0 * P * (P + 2)) * (p3 ^ a3 * p4 ^ a4) := by
    have := Nat.mul_lt_mul_of_pos_left hprod hs0_pos
    calc ((P - 1) * (P + 1)) * (s0 * (sigmaPE p3 a3 * sigmaPE p4 a4))
        = s0 * (((P - 1) * (P + 1)) * (sigmaPE p3 a3 * sigmaPE p4 a4)) := by ring
      _ < s0 * ((P * (P + 2)) * (p3 ^ a3 * p4 ^ a4)) := this
      _ = (s0 * P * (P + 2)) * (p3 ^ a3 * p4 ^ a4) := by ring
  have h2 : (s0 * P * (P + 2)) * (p3 ^ a3 * p4 ^ a4) ≤
      ((P - 1) * (P + 1)) * (2 * (d0 * (p3 ^ a3 * p4 ^ a4))) := by
    calc (s0 * P * (P + 2)) * (p3 ^ a3 * p4 ^ a4)
        ≤ (2 * d0 * (P - 1) * (P + 1)) * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_right _ hle
      _ = ((P - 1) * (P + 1)) * (2 * (d0 * (p3 ^ a3 * p4 ^ a4))) := by ring
  have h3 : ((P - 1) * (P + 1)) * (2 * (d0 * (p3 ^ a3 * p4 ^ a4))) <
      ((P - 1) * (P + 1)) * (s0 * (sigmaPE p3 a3 * sigmaPE p4 a4)) :=
    Nat.mul_lt_mul_of_pos_left hhab (Nat.mul_pos (by omega) (by omega))
  omega

private lemma abundancy_contradiction_3 {d0 s0 P p2 a2 p3 a3 p4 a4 : ℕ}
    (hP : 2 ≤ P) (hp2_ge : P ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp2P : p2.Prime) (hp3P : p3.Prime) (_hp4P : p4.Prime)
    (hhab : 2 * (d0 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) < s0 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4)))
    (hle : s0 * P * (P + 2) * (P + 4) ≤ 2 * d0 * (P - 1) * (P + 1) * (P + 3)) : False := by
  have hr1 : (P - 1) * sigmaPE p2 a2 < P * p2 ^ a2 := sigmaPE_lt_ratio (by omega) hp2_ge a2
  have hr2 : (P + 1) * sigmaPE p3 a3 < (P + 2) * p3 ^ a3 := by
    have := sigmaPE_lt_ratio (p := P + 2) (q := p3) (by omega) (by omega) a3
    rwa [show P + 2 - 1 = P + 1 by omega] at this
  have hr3 : (P + 3) * sigmaPE p4 a4 < (P + 4) * p4 ^ a4 := by
    have := sigmaPE_lt_ratio (p := P + 4) (q := p4) (by omega) (by omega) a4
    rwa [show P + 4 - 1 = P + 3 by omega] at this
  have h23 : ((P + 1) * (P + 3)) * (sigmaPE p3 a3 * sigmaPE p4 a4) <
      ((P + 2) * (P + 4)) * (p3 ^ a3 * p4 ^ a4) := by
    calc ((P + 1) * (P + 3)) * (sigmaPE p3 a3 * sigmaPE p4 a4)
        = ((P + 1) * sigmaPE p3 a3) * ((P + 3) * sigmaPE p4 a4) := by ring
      _ < ((P + 2) * p3 ^ a3) * ((P + 3) * sigmaPE p4 a4) :=
          Nat.mul_lt_mul_of_pos_right hr2 (Nat.mul_pos (by omega) (sigmaPE_pos p4 a4))
      _ < ((P + 2) * p3 ^ a3) * ((P + 4) * p4 ^ a4) :=
          Nat.mul_lt_mul_of_pos_left hr3 (Nat.mul_pos (by omega) (pow_pos hp3P.pos a3))
      _ = ((P + 2) * (P + 4)) * (p3 ^ a3 * p4 ^ a4) := by ring
  have hprod : ((P - 1) * (P + 1) * (P + 3)) * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4)) <
      (P * (P + 2) * (P + 4)) * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := by
    calc ((P - 1) * (P + 1) * (P + 3)) * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4))
        = ((P - 1) * sigmaPE p2 a2) * (((P + 1) * (P + 3)) * (sigmaPE p3 a3 * sigmaPE p4 a4)) := by ring
      _ < (P * p2 ^ a2) * (((P + 1) * (P + 3)) * (sigmaPE p3 a3 * sigmaPE p4 a4)) :=
          Nat.mul_lt_mul_of_pos_right hr1 (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
            (Nat.mul_pos (sigmaPE_pos p3 a3) (sigmaPE_pos p4 a4)))
      _ < (P * p2 ^ a2) * (((P + 2) * (P + 4)) * (p3 ^ a3 * p4 ^ a4)) :=
          Nat.mul_lt_mul_of_pos_left h23 (Nat.mul_pos (by omega) (pow_pos hp2P.pos a2))
      _ = (P * (P + 2) * (P + 4)) * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := by ring
  have hs0_pos : 0 < s0 := by
    by_contra h0; have : s0 = 0 := by omega
    rw [this] at hhab; simp at hhab
  have h1 : ((P - 1) * (P + 1) * (P + 3)) * (s0 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4))) <
      (s0 * P * (P + 2) * (P + 4)) * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := by
    have := Nat.mul_lt_mul_of_pos_left hprod hs0_pos
    calc ((P - 1) * (P + 1) * (P + 3)) * (s0 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4)))
        = s0 * (((P - 1) * (P + 1) * (P + 3)) * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4))) := by ring
      _ < s0 * ((P * (P + 2) * (P + 4)) * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) := this
      _ = (s0 * P * (P + 2) * (P + 4)) * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := by ring
  have h2 : (s0 * P * (P + 2) * (P + 4)) * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) ≤
      ((P - 1) * (P + 1) * (P + 3)) * (2 * (d0 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)))) := by
    calc (s0 * P * (P + 2) * (P + 4)) * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))
        ≤ (2 * d0 * (P - 1) * (P + 1) * (P + 3)) * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := Nat.mul_le_mul_right _ hle
      _ = ((P - 1) * (P + 1) * (P + 3)) * (2 * (d0 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)))) := by ring
  have h3 : ((P - 1) * (P + 1) * (P + 3)) * (2 * (d0 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)))) <
      ((P - 1) * (P + 1) * (P + 3)) * (s0 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4))) :=
    Nat.mul_lt_mul_of_pos_left hhab (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  omega

private lemma abundancy_contradiction_4 {d0 s0 P p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hP : 2 ≤ P) (hp1_ge : P ≤ p1) (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hp1P : p1.Prime) (hp2P : p2.Prime) (hp3P : p3.Prime) (_hp4P : p4.Prime)
    (hhab : 2 * (d0 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)))) <
      s0 * (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4))))
    (hle : s0 * P * (P + 2) * (P + 4) * (P + 6) ≤ 2 * d0 * (P - 1) * (P + 1) * (P + 3) * (P + 5)) : False := by
  have hr1 : (P - 1) * sigmaPE p1 a1 < P * p1 ^ a1 := sigmaPE_lt_ratio (by omega) hp1_ge a1
  have hr2 : (P + 1) * sigmaPE p2 a2 < (P + 2) * p2 ^ a2 := by
    have := sigmaPE_lt_ratio (p := P + 2) (q := p2) (by omega) (by omega) a2
    rwa [show P + 2 - 1 = P + 1 by omega] at this
  have hr3 : (P + 3) * sigmaPE p3 a3 < (P + 4) * p3 ^ a3 := by
    have := sigmaPE_lt_ratio (p := P + 4) (q := p3) (by omega) (by omega) a3
    rwa [show P + 4 - 1 = P + 3 by omega] at this
  have hr4 : (P + 5) * sigmaPE p4 a4 < (P + 6) * p4 ^ a4 := by
    have := sigmaPE_lt_ratio (p := P + 6) (q := p4) (by omega) (by omega) a4
    rwa [show P + 6 - 1 = P + 5 by omega] at this
  have h34 : ((P + 3) * (P + 5)) * (sigmaPE p3 a3 * sigmaPE p4 a4) <
      ((P + 4) * (P + 6)) * (p3 ^ a3 * p4 ^ a4) := by
    calc ((P + 3) * (P + 5)) * (sigmaPE p3 a3 * sigmaPE p4 a4)
        = ((P + 3) * sigmaPE p3 a3) * ((P + 5) * sigmaPE p4 a4) := by ring
      _ < ((P + 4) * p3 ^ a3) * ((P + 5) * sigmaPE p4 a4) :=
          Nat.mul_lt_mul_of_pos_right hr3 (Nat.mul_pos (by omega) (sigmaPE_pos p4 a4))
      _ < ((P + 4) * p3 ^ a3) * ((P + 6) * p4 ^ a4) :=
          Nat.mul_lt_mul_of_pos_left hr4 (Nat.mul_pos (by omega) (pow_pos hp3P.pos a3))
      _ = ((P + 4) * (P + 6)) * (p3 ^ a3 * p4 ^ a4) := by ring
  have h234 : ((P + 1) * (P + 3) * (P + 5)) * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4)) <
      ((P + 2) * (P + 4) * (P + 6)) * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := by
    calc ((P + 1) * (P + 3) * (P + 5)) * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4))
        = ((P + 1) * sigmaPE p2 a2) * (((P + 3) * (P + 5)) * (sigmaPE p3 a3 * sigmaPE p4 a4)) := by ring
      _ < ((P + 2) * p2 ^ a2) * (((P + 3) * (P + 5)) * (sigmaPE p3 a3 * sigmaPE p4 a4)) :=
          Nat.mul_lt_mul_of_pos_right hr2 (Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
            (Nat.mul_pos (sigmaPE_pos p3 a3) (sigmaPE_pos p4 a4)))
      _ < ((P + 2) * p2 ^ a2) * (((P + 4) * (P + 6)) * (p3 ^ a3 * p4 ^ a4)) :=
          Nat.mul_lt_mul_of_pos_left h34 (Nat.mul_pos (by omega) (pow_pos hp2P.pos a2))
      _ = ((P + 2) * (P + 4) * (P + 6)) * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := by ring
  have hprod : ((P - 1) * (P + 1) * (P + 3) * (P + 5)) *
        (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4))) <
      (P * (P + 2) * (P + 4) * (P + 6)) * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) := by
    calc ((P - 1) * (P + 1) * (P + 3) * (P + 5)) *
          (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4)))
        = ((P - 1) * sigmaPE p1 a1) *
          (((P + 1) * (P + 3) * (P + 5)) * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4))) := by ring
      _ < (P * p1 ^ a1) *
          (((P + 1) * (P + 3) * (P + 5)) * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4))) :=
          Nat.mul_lt_mul_of_pos_right hr1 (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
            (Nat.mul_pos (sigmaPE_pos p2 a2) (Nat.mul_pos (sigmaPE_pos p3 a3) (sigmaPE_pos p4 a4))))
      _ < (P * p1 ^ a1) * (((P + 2) * (P + 4) * (P + 6)) * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) :=
          Nat.mul_lt_mul_of_pos_left h234 (Nat.mul_pos (by omega) (pow_pos hp1P.pos a1))
      _ = (P * (P + 2) * (P + 4) * (P + 6)) * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) := by ring
  have hs0_pos : 0 < s0 := by
    by_contra h0; have : s0 = 0 := by omega
    rw [this] at hhab; simp at hhab
  have h1 : ((P - 1) * (P + 1) * (P + 3) * (P + 5)) *
        (s0 * (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4)))) <
      (s0 * P * (P + 2) * (P + 4) * (P + 6)) * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) := by
    have := Nat.mul_lt_mul_of_pos_left hprod hs0_pos
    calc ((P - 1) * (P + 1) * (P + 3) * (P + 5)) *
          (s0 * (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4))))
        = s0 * (((P - 1) * (P + 1) * (P + 3) * (P + 5)) *
          (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4)))) := by ring
      _ < s0 * ((P * (P + 2) * (P + 4) * (P + 6)) * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)))) := this
      _ = (s0 * P * (P + 2) * (P + 4) * (P + 6)) * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) := by ring
  have h2 : (s0 * P * (P + 2) * (P + 4) * (P + 6)) * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) ≤
      ((P - 1) * (P + 1) * (P + 3) * (P + 5)) * (2 * (d0 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))))) := by
    calc (s0 * P * (P + 2) * (P + 4) * (P + 6)) * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)))
        ≤ (2 * d0 * (P - 1) * (P + 1) * (P + 3) * (P + 5)) * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) :=
          Nat.mul_le_mul_right _ hle
      _ = ((P - 1) * (P + 1) * (P + 3) * (P + 5)) * (2 * (d0 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))))) := by ring
  have h3 : ((P - 1) * (P + 1) * (P + 3) * (P + 5)) * (2 * (d0 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))))) <
      ((P - 1) * (P + 1) * (P + 3) * (P + 5)) *
        (s0 * (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4)))) :=
    Nat.mul_lt_mul_of_pos_left hhab (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
  omega

-- O(1) unique-q leaf checkers for rem = 1 (parameterized by delta, need3)
private def checkLeafA2 (delta : ℕ) (need3 : Bool) (d1 s1 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, qa, sp =>
    if BOUND ≤ d1 * qa then true
    else if !bad71119 sp && checkOk3 need3 sp && decide (s1 * sp = 2 * d1 * qa + delta) then false
    else checkLeafA2 delta need3 d1 s1 q fuel (qa * q) (sp + qa * q)

private lemma checkLeafA2_sound {delta : ℕ} {need3 : Bool} {d1 s1 q : ℕ} (hq : 0 < q) :
    ∀ (fuel e : ℕ),
      checkLeafA2 delta need3 d1 s1 q fuel (q ^ e) (sigmaPE q e) = true →
      ∀ a, e ≤ a → a < e + fuel → d1 * q ^ a < BOUND →
        sigmaPE q a % 7 ≠ 0 → sigmaPE q a % 11 ≠ 0 → sigmaPE q a % 19 ≠ 0 →
        Need3Ok need3 (sigmaPE q a) →
        s1 * sigmaPE q a ≠ 2 * d1 * q ^ a + delta
  | 0, _, hchk, _, _, _, _, _, _, _, _ => by simp [checkLeafA2] at hchk
  | fuel + 1, e, hchk, a, hae, halt, hbd, h7, h11, h19, hok3 => by
      simp only [checkLeafA2] at hchk
      by_cases hstop : BOUND ≤ d1 * q ^ e
      · have hle : d1 * q ^ e ≤ d1 * q ^ a := Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hq hae)
        omega
      · simp only [hstop, ↓reduceIte] at hchk
        by_cases ha : a = e
        · subst ha
          intro heq
          have hb : bad71119 (sigmaPE q a) = false := bad71119_eq_false h7 h11 h19
          have h3 : checkOk3 need3 (sigmaPE q a) = true := checkOk3_eq_true hok3
          simp only [hb, Bool.not_false, h3, heq, decide_true, Bool.and_self, ↓reduceIte] at hchk
          cases hchk
        · have hrec_chk : checkLeafA2 delta need3 d1 s1 q fuel (q ^ e * q) (sigmaPE q e + q ^ e * q) = true := by
            by_cases hhit : (!bad71119 (sigmaPE q e) && checkOk3 need3 (sigmaPE q e) &&
                decide (s1 * sigmaPE q e = 2 * d1 * q ^ e + delta)) = true
            · simp only [hhit, ↓reduceIte] at hchk; cases hchk
            · simp only [Bool.not_eq_true] at hhit; simpa only [hhit, Bool.false_eq_true, ↓reduceIte] using hchk
          have hnext : q ^ e * q = q ^ (e + 1) := by rw [pow_succ]
          rw [hnext] at hrec_chk
          exact checkLeafA2_sound hq fuel (e + 1) hrec_chk a (by omega) (by omega) hbd h7 h11 h19 hok3

private def checkLeafQGe2 (delta : ℕ) (need3 : Bool) (d1 s1 : ℕ) : Bool :=
  if 2 * d1 ≤ s1 then true
  else
    let denom := 2 * d1 - s1
    if s1 % denom = 0 then true
    else
      let q := s1 / denom + 1
      if q < 53 || q % 2 = 0 || BOUND ≤ d1 * q * q then true
      else checkLeafA2 delta need3 d1 s1 q 12 (q * q) (1 + q + q * q)

private lemma checkLeafQGe2_sound {delta : ℕ} {need3 : Bool} {d1 s1 q a : ℕ}
    (hchk : checkLeafQGe2 delta need3 d1 s1 = true)
    (hs1_def : s1 < 2 * d1) (hs1_gt : delta < s1)
    (hqP : q.Prime) (hqOdd : Odd q) (hq53 : 53 ≤ q) (ha2 : 2 ≤ a)
    (hbd : d1 * q ^ a < BOUND)
    (hsp7 : sigmaPE q a % 7 ≠ 0) (hsp11 : sigmaPE q a % 11 ≠ 0) (hsp19 : sigmaPE q a % 19 ≠ 0)
    (hok3 : Need3Ok need3 (sigmaPE q a))
    (heq : s1 * sigmaPE q a = 2 * d1 * q ^ a + delta) :
    False := by
  set denom := 2 * d1 - s1
  have hden_pos : 0 < denom := by omega
  have hnot_ab : ¬ (2 * d1 ≤ s1) := by omega
  unfold checkLeafQGe2 at hchk
  simp only [hnot_ab, ↓reduceIte, show 2 * d1 - s1 = denom from rfl] at hchk
  have hsig_split : sigmaPE q a = sigmaPE q (a - 1) + q ^ a := by
    cases a with
    | zero => omega
    | succ k => simp [sigmaPE]
  have hden_eq : denom * q ^ a + delta = s1 * sigmaPE q (a - 1) := by
    rw [hsig_split] at heq
    have h2d : denom * q ^ a + s1 * q ^ a = 2 * d1 * q ^ a := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have hmul : s1 * (sigmaPE q (a - 1) + q ^ a) = s1 * sigmaPE q (a - 1) + s1 * q ^ a := by ring
    omega
  have hlo_mul : s1 < denom * q := by
    have hge1 : q ^ (a - 1) + 1 ≤ sigmaPE q (a - 1) := sigmaPE_ge_pow_add_one hqP.pos (a - 1) (by omega)
    have h1 : s1 * q ^ (a - 1) + s1 ≤ denom * q ^ a + delta := by
      calc s1 * q ^ (a - 1) + s1 = s1 * (q ^ (a - 1) + 1) := by ring
        _ ≤ s1 * sigmaPE q (a - 1) := Nat.mul_le_mul_left s1 hge1
        _ = denom * q ^ a + delta := hden_eq.symm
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
    have h1 : (q - 1) * (denom * q ^ a + delta) = s1 * ((q - 1) * sigmaPE q (a - 1)) := by
      rw [hden_eq]; ring
    have h2 : (q - 1) * denom * q ^ a < s1 * q ^ a := by
      have h3 : (q - 1) * sigmaPE q (a - 1) < q ^ a := by omega
      have h4 : s1 * ((q - 1) * sigmaPE q (a - 1)) < s1 * q ^ a := Nat.mul_lt_mul_of_pos_left h3 (by omega)
      have h5 : (q - 1) * denom * q ^ a ≤ (q - 1) * (denom * q ^ a + delta) := by
        have : (q - 1) * (denom * q ^ a + delta) = (q - 1) * denom * q ^ a + (q - 1) * delta := by ring
        omega
      omega
    exact Nat.lt_of_mul_lt_mul_right h2
  have hdm : denom * (s1 / denom) + s1 % denom = s1 := Nat.div_add_mod s1 denom
  have hmlt : s1 % denom < denom := Nat.mod_lt s1 hden_pos
  have hmod_ne0 : s1 % denom ≠ 0 := by
    intro h0
    have h1 : denom * (s1 / denom) = s1 := by omega
    have hge : s1 / denom + 1 ≤ q := by
      by_contra hlt; have : q ≤ s1 / denom := by omega
      have : denom * q ≤ denom * (s1 / denom) := Nat.mul_le_mul_left denom this
      omega
    have hle : (s1 / denom) * denom ≤ (q - 1) * denom := Nat.mul_le_mul_right denom (by omega)
    have : (s1 / denom) * denom = denom * (s1 / denom) := by ring
    omega
  have hq_unique : q = s1 / denom + 1 := by
    have hge : s1 / denom + 1 ≤ q := by
      by_contra hlt; have : q ≤ s1 / denom := by omega
      have : denom * q ≤ denom * (s1 / denom) := Nat.mul_le_mul_left denom this
      omega
    have hle : q ≤ s1 / denom + 1 := by
      by_contra hgt; have : s1 / denom + 1 ≤ q - 1 := by omega
      have : (s1 / denom + 1) * denom ≤ (q - 1) * denom := Nat.mul_le_mul_right denom this
      have : (s1 / denom + 1) * denom = denom * (s1 / denom) + denom := by ring
      omega
    omega
  simp only [hmod_ne0, ↓reduceIte, ← hq_unique] at hchk
  have hd1_pos : 0 < d1 := by omega
  have hq2_bd : d1 * q * q < BOUND := by
    have hq2_le : q ^ 2 ≤ q ^ a := Nat.pow_le_pow_right hqP.pos ha2
    have : d1 * q * q = d1 * q ^ 2 := by ring
    rw [this]; exact lt_of_le_of_lt (Nat.mul_le_mul_left d1 hq2_le) hbd
  have hq_mod2 : q % 2 ≠ 0 := by rcases hqOdd with ⟨m, hm⟩; omega
  have ha_lt14 : a < 14 := by
    by_contra hge14
    have h1 : 53 ^ 14 ≤ q ^ a := le_trans (Nat.pow_le_pow_left hq53 14) (Nat.pow_le_pow_right hqP.pos (by omega))
    have h2 : BOUND ≤ 53 ^ 14 := by decide +kernel
    have h3 : q ^ a ≤ d1 * q ^ a := Nat.le_mul_of_pos_left _ hd1_pos
    omega
  have hnot_or : ¬ ((q < 53 ∨ q % 2 = 0) ∨ BOUND ≤ d1 * q * q) := by omega
  simp only [Bool.or_eq_true, decide_eq_true_eq, hnot_or, ↓reduceIte] at hchk
  have hq2_eq : q * q = q ^ 2 := by ring
  have hs2_eq : 1 + q + q ^ 2 = sigmaPE q 2 := by simp [sigmaPE]
  rw [hq2_eq, hs2_eq] at hchk
  exact checkLeafA2_sound hqP.pos 12 2 hchk a ha2 (by omega) hbd hsp7 hsp11 hsp19 hok3 heq

private def checkLeaf (delta : ℕ) (need3 : Bool) (d1 s1 : ℕ) : Bool :=
  if 2 * d1 ≤ s1 then true
  else
    let denom := 2 * d1 - s1
    let ok1 :=
      if s1 ≤ delta then true
      else if (s1 - delta) % denom ≠ 0 then true
      else
        let q := (s1 - delta) / denom
        if q < 53 || q % 2 = 0 || BOUND ≤ d1 * q || bad71119 (q + 1) || !checkOk3 need3 (q + 1) then true
        else false
    if !ok1 then false
    else checkLeafQGe2 delta need3 d1 s1

private lemma checkLeaf_sound {delta : ℕ} {need3 : Bool} {d1 s1 q a : ℕ}
    (hchk : checkLeaf delta need3 d1 s1 = true)
    (hs1_def : s1 < 2 * d1) (hs1_gt : delta < s1)
    (hqP : q.Prime) (hqOdd : Odd q) (hq53 : 53 ≤ q) (ha1 : 1 ≤ a)
    (hbd : d1 * q ^ a < BOUND)
    (hsp7 : sigmaPE q a % 7 ≠ 0) (hsp11 : sigmaPE q a % 11 ≠ 0) (hsp19 : sigmaPE q a % 19 ≠ 0)
    (hok3 : Need3Ok need3 (sigmaPE q a))
    (heq : s1 * sigmaPE q a = 2 * d1 * q ^ a + delta) :
    False := by
  set denom := 2 * d1 - s1
  have hden_pos : 0 < denom := by omega
  have hnot_ab : ¬ (2 * d1 ≤ s1) := by omega
  unfold checkLeaf at hchk
  simp only [hnot_ab, ↓reduceIte, show 2 * d1 - s1 = denom from rfl] at hchk
  by_cases ha_eq1 : a = 1
  · subst ha_eq1
    have hsig1 : sigmaPE q 1 = q + 1 := by simp [sigmaPE]; ring
    rw [hsig1] at heq hsp7 hsp11 hsp19 hok3
    rw [pow_one] at heq hbd
    have hmul : denom * q = s1 - delta := by
      have h1 : denom * q + s1 * q = 2 * d1 * q := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : s1 * (q + 1) = s1 * q + s1 := by ring
      omega
    have hmod0 : (s1 - delta) % denom = 0 := by rw [← hmul, Nat.mul_mod_right]
    have hdiv_eq : (s1 - delta) / denom = q := by rw [← hmul, Nat.mul_div_cancel_left q hden_pos]
    have hs1_notle : ¬ (s1 ≤ delta) := by omega
    have hq_mod2 : ¬ (q % 2 = 0) := by rcases hqOdd with ⟨m, hm⟩; omega
    have hb : bad71119 (q + 1) = false := bad71119_eq_false hsp7 hsp11 hsp19
    have h3 : checkOk3 need3 (q + 1) = true := checkOk3_eq_true hok3
    have hok1 := fst_of_ite_not_false hchk
    simp only [hs1_notle, hmod0, ne_eq, not_true_eq_false, ↓reduceIte, hdiv_eq,
      hb, h3, Bool.not_true, Bool.or_false] at hok1
    have hnot_or : ¬ ((q < 53 ∨ q % 2 = 0) ∨ BOUND ≤ d1 * q) := by omega
    simp only [Bool.or_eq_true, decide_eq_true_eq, hnot_or, ↓reduceIte] at hok1
    cases hok1
  · have hok2 : checkLeafQGe2 delta need3 d1 s1 = true := snd_of_ite_not_false hchk
    exact checkLeafQGe2_sound hok2 hs1_def hs1_gt hqP hqOdd hq53 (by omega) hbd hsp7 hsp11 hsp19 hok3 heq

-- High-exponent rem = 2 checker (handles a3 ≥ 2 ∨ a4 ≥ 2)
private def checkExpGe2Rem2 (delta : ℕ) (need3 : Bool) (p d0 s0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pa, sp =>
    if BOUND ≤ d0 * pa * (p + 2) then true
    else
      let ok :=
        if bad71119 sp then true
        else if sp % 3 = 0 then
          if need3 && decide (sp % 9 ≠ 0) then checkLeaf delta false (d0 * pa) (s0 * sp)
          else true
        else checkLeaf delta need3 (d0 * pa) (s0 * sp)
      if !ok then false
      else checkExpGe2Rem2 delta need3 p d0 s0 fuel (pa * p) (sp + pa * p)

private lemma checkExpGe2Rem2_sound {delta : ℕ} {need3 : Bool} {p d0 s0 : ℕ} (hp : 53 ≤ p) :
    ∀ (fuel e : ℕ),
      checkExpGe2Rem2 delta need3 p d0 s0 fuel (p ^ e) (sigmaPE p e) = true →
      ∀ a, e ≤ a → a < e + fuel → d0 * p ^ a * (p + 2) < BOUND →
        sigmaPE p a % 7 ≠ 0 → sigmaPE p a % 11 ≠ 0 → sigmaPE p a % 19 ≠ 0 →
        ∀ Srest, Need3Ok need3 (sigmaPE p a * Srest) →
        (sigmaPE p a % 3 = 0 → checkLeaf delta false (d0 * p ^ a) (s0 * sigmaPE p a) = true) ∧
        (sigmaPE p a % 3 ≠ 0 → checkLeaf delta need3 (d0 * p ^ a) (s0 * sigmaPE p a) = true)
  | 0, _, hchk, _, _, _, _, _, _, _, _, _ => by simp [checkExpGe2Rem2] at hchk
  | fuel + 1, e, hchk, a, hae, halt, hbd, h7, h11, h19, Srest, hok3 => by
      simp only [checkExpGe2Rem2] at hchk
      by_cases hstop : BOUND ≤ d0 * p ^ e * (p + 2)
      · have hle : d0 * p ^ e * (p + 2) ≤ d0 * p ^ a * (p + 2) :=
          Nat.mul_le_mul_right (p + 2) (Nat.mul_le_mul_left d0 (Nat.pow_le_pow_right (by omega) hae))
        omega
      · simp only [hstop, ↓reduceIte] at hchk
        by_cases ha : a = e
        · subst ha
          have hok := fst_of_ite_not_false hchk
          have hb : bad71119 (sigmaPE p a) = false := bad71119_eq_false h7 h11 h19
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hok
          have hmul3 := need3Ok_mul hok3
          refine ⟨fun h3 => ?_, fun h3 => ?_⟩
          · obtain ⟨hn3, h9, _⟩ := hmul3.1 h3
            have h9b : decide (sigmaPE p a % 9 ≠ 0) = true := decide_eq_true h9
            simpa only [h3, hn3, h9b, Bool.and_self, ↓reduceIte] using hok
          · simpa only [h3, ↓reduceIte] using hok
        · have hrec := snd_of_ite_not_false hchk
          have hnext : p ^ e * p = p ^ (e + 1) := by rw [pow_succ]
          rw [hnext] at hrec
          exact checkExpGe2Rem2_sound hp fuel (e + 1) hrec a (by omega) (by omega) hbd h7 h11 h19 Srest hok3

private def checkRem2High (delta : ℕ) (need3 : Bool) : List ℕ → ℕ → ℕ → Bool
  | [], d0, s0 =>
      decide (2 * d0 ≤ s0) || decide (BOUND ≤ d0 * 4141 * 4141 * 4143) ||
      decide (s0 * 4141 * 4143 ≤ 2 * d0 * 4140 * 4142)
  | p :: rest, d0, s0 =>
      if 2 * d0 ≤ s0 then true
      else if BOUND ≤ d0 * p * p * (p + 2) then true
      else if s0 * p * (p + 2) ≤ 2 * d0 * (p - 1) * (p + 1) then true
      else
        let ok1 :=
          let d1 := d0 * p
          if BOUND ≤ d1 * (p + 2) * (p + 2) then true
          else
            let sp := p + 1
            if bad71119 sp then true
            else if sp % 3 = 0 then
              if need3 && decide (sp % 9 ≠ 0) then checkLeafQGe2 delta false d1 (s0 * sp)
              else true
            else checkLeafQGe2 delta need3 d1 (s0 * sp)
        if !ok1 then false
        else
          let ok2 := checkExpGe2Rem2 delta need3 p d0 s0 12 (p * p) (1 + p + p * p)
          if !ok2 then false
          else checkRem2High delta need3 rest d0 s0

private lemma checkRem2High_sound {delta : ℕ} {need3 : Bool} (hdelta_pos : 0 < delta) :
    ∀ (ps : List ℕ) {d0 s0 p3 a3 p4 a4 : ℕ},
      checkPrimeChain ps = true →
      checkRem2High delta need3 ps d0 s0 = true →
      (∀ p ∈ ps.head?, p ≤ p3) →
      (ps = [] → 4141 ≤ p3) →
      s0 < 2 * d0 → delta < s0 →
      p3.Prime → Odd p3 → 53 ≤ p3 → 1 ≤ a3 →
      p4.Prime → Odd p4 → p3 < p4 → 1 ≤ a4 →
      (2 ≤ a3 ∨ 2 ≤ a4) →
      d0 * (p3 ^ a3 * p4 ^ a4) < BOUND →
      s0 * sigmaPE p3 a3 < 2 * (d0 * p3 ^ a3) →
      sigmaPE p3 a3 % 7 ≠ 0 → sigmaPE p3 a3 % 11 ≠ 0 → sigmaPE p3 a3 % 19 ≠ 0 →
      sigmaPE p4 a4 % 7 ≠ 0 → sigmaPE p4 a4 % 11 ≠ 0 → sigmaPE p4 a4 % 19 ≠ 0 →
      Need3Ok need3 (sigmaPE p3 a3 * sigmaPE p4 a4) →
      s0 * (sigmaPE p3 a3 * sigmaPE p4 a4) = 2 * (d0 * (p3 ^ a3 * p4 ^ a4)) + delta →
      False
  | [], d0, s0, p3, a3, p4, a4, _, hchk, _, h4141, hs0_def, _, hp3P, hp3Odd, _, ha3,
      hp4P, hp4Odd, hp34, ha4, hhigh, hbd, _, _, _, _, _, _, _, _, heq => by
      have hp3_ge : 4141 ≤ p3 := h4141 rfl
      have hp4_ge : p3 + 2 ≤ p4 := by rcases hp3Odd with ⟨x, hx⟩; rcases hp4Odd with ⟨y, hy⟩; omega
      simp only [checkRem2High, Bool.or_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with (hdef_bad | hbd_bad) | hab_bad
      · omega
      · have hprod_ge : 4141 * 4141 * 4143 ≤ p3 ^ a3 * p4 ^ a4 := by
          rcases hhigh with ha3_2 | ha4_2
          · have h1 : 4141 * 4141 ≤ p3 ^ a3 := by
              rw [← sq]; exact le_trans (Nat.pow_le_pow_left hp3_ge 2) (Nat.pow_le_pow_right hp3P.pos ha3_2)
            have h2 : 4143 ≤ p4 ^ a4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
            exact Nat.mul_le_mul h1 h2
          · have h1 : 4141 ≤ p3 ^ a3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
            have h2 : 4143 * 4143 ≤ p4 ^ a4 := by
              rw [← sq]; exact le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hp4P.pos ha4_2)
            have h3 : 4141 * 4141 * 4143 ≤ 4141 * (4143 * 4143) := by decide
            exact le_trans h3 (Nat.mul_le_mul h1 h2)
        have : d0 * 4141 * 4141 * 4143 ≤ d0 * (p3 ^ a3 * p4 ^ a4) := by
          calc d0 * 4141 * 4141 * 4143 = d0 * (4141 * 4141 * 4143) := by ring
            _ ≤ d0 * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left d0 hprod_ge
        omega
      · have hhab : 2 * (d0 * (p3 ^ a3 * p4 ^ a4)) < s0 * (sigmaPE p3 a3 * sigmaPE p4 a4) := by omega
        exact abundancy_contradiction_2 (P := 4141) (a3 := a3) (a4 := a4) (by decide) hp3_ge hp4_ge hp3P hp4P hhab hab_bad
  | p :: rest, d0, s0, p3, a3, p4, a4, hchain, hchk, hhd, _, hs0_def, hs0_gt, hp3P, hp3Odd, hp3_53, ha3,
      hp4P, hp4Odd, hp34, ha4, hhigh, hbd, hdef1, h3_7, h3_11, h3_19, h4_7, h4_11, h4_19, hok3, heq => by
      have hp_le : p ≤ p3 := hhd p rfl
      have hp4_ge : p3 + 2 ≤ p4 := by rcases hp3Odd with ⟨x, hx⟩; rcases hp4Odd with ⟨y, hy⟩; omega
      have hp_ge2 : 2 ≤ p := checkPrimeChain_head_ge2 hchain
      simp only [checkRem2High] at hchk
      have hnot_def : ¬ (2 * d0 ≤ s0) := by omega
      have hnot_bd : ¬ (BOUND ≤ d0 * p * p * (p + 2)) := by
        have hprod_ge : p * p * (p + 2) ≤ p3 ^ a3 * p4 ^ a4 := by
          rcases hhigh with ha3_2 | ha4_2
          · have h1 : p * p ≤ p3 ^ a3 := by
              rw [← sq]; exact le_trans (Nat.pow_le_pow_left hp_le 2) (Nat.pow_le_pow_right hp3P.pos ha3_2)
            have h2 : p + 2 ≤ p4 ^ a4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
            exact Nat.mul_le_mul h1 h2
          · have h1 : p ≤ p3 ^ a3 := le_trans hp_le (Nat.le_self_pow (by omega) p3)
            have h2 : (p + 2) * (p + 2) ≤ p4 ^ a4 := by
              rw [← sq]; exact le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hp4P.pos ha4_2)
            have h3 : p * p * (p + 2) ≤ p * ((p + 2) * (p + 2)) := by nlinarith
            exact le_trans h3 (Nat.mul_le_mul h1 h2)
        have : d0 * p * p * (p + 2) ≤ d0 * (p3 ^ a3 * p4 ^ a4) := by
          calc d0 * p * p * (p + 2) = d0 * (p * p * (p + 2)) := by ring
            _ ≤ d0 * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul_left d0 hprod_ge
        omega
      have hnot_ab : ¬ (s0 * p * (p + 2) ≤ 2 * d0 * (p - 1) * (p + 1)) := by
        intro hab_le
        have hhab : 2 * (d0 * (p3 ^ a3 * p4 ^ a4)) < s0 * (sigmaPE p3 a3 * sigmaPE p4 a4) := by omega
        exact abundancy_contradiction_2 hp_ge2 hp_le hp4_ge hp3P hp4P hhab hab_le
      simp only [hnot_def, hnot_bd, hnot_ab, ↓reduceIte] at hchk
      have hok1 := fst_of_ite_not_false hchk
      have hchk2 := snd_of_ite_not_false hchk
      have hok2 := fst_of_ite_not_false hchk2
      have hrec_chk := snd_of_ite_not_false hchk2
      by_cases hpeq : p3 = p
      · subst hpeq
        have hmul3 := need3Ok_mul hok3
        by_cases ha3_1 : a3 = 1
        · subst ha3_1
          have ha4_2 : 2 ≤ a4 := by rcases hhigh with h | h <;> omega
          have hsig1 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
          rw [hsig1] at hdef1 h3_7 h3_11 h3_19 hok3 hmul3 heq
          rw [pow_one] at hbd hdef1 heq
          have hbd1 : ¬ (BOUND ≤ d0 * p3 * (p3 + 2) * (p3 + 2)) := by
            have h1 : (p3 + 2) * (p3 + 2) ≤ p4 ^ a4 := by
              rw [← sq]; exact le_trans (Nat.pow_le_pow_left hp4_ge 2) (Nat.pow_le_pow_right hp4P.pos ha4_2)
            have h2 : d0 * p3 * (p3 + 2) * (p3 + 2) ≤ d0 * (p3 * p4 ^ a4) := by
              calc d0 * p3 * (p3 + 2) * (p3 + 2) = d0 * (p3 * ((p3 + 2) * (p3 + 2))) := by ring
                _ ≤ d0 * (p3 * p4 ^ a4) := Nat.mul_le_mul_left d0 (Nat.mul_le_mul_left p3 h1)
            omega
          have hb : bad71119 (p3 + 1) = false := bad71119_eq_false h3_7 h3_11 h3_19
          simp only [hbd1, hb, Bool.false_eq_true, ↓reduceIte] at hok1
          by_cases hm3 : (p3 + 1) % 3 = 0
          · obtain ⟨hn3, h9, hok4⟩ := hmul3.1 hm3
            have h9b : decide ((p3 + 1) % 9 ≠ 0) = true := decide_eq_true h9
            simp only [hm3, hn3, h9b, Bool.and_self, ↓reduceIte] at hok1
            exact checkLeafQGe2_sound hok1 hdef1 (by nlinarith) hp4P hp4Odd (by omega) ha4_2
              (by rw [mul_assoc]; exact hbd) h4_7 h4_11 h4_19 hok4 (by convert heq using 1 <;> ring)
          · have hok4 := hmul3.2 hm3
            simp only [hm3, ↓reduceIte] at hok1
            exact checkLeafQGe2_sound hok1 hdef1 (by nlinarith) hp4P hp4Odd (by omega) ha4_2
              (by rw [mul_assoc]; exact hbd) h4_7 h4_11 h4_19 hok4 (by convert heq using 1 <;> ring)
        · have ha3_2 : 2 ≤ a3 := by omega
          have hd0_pos : 0 < d0 := by omega
          have ha3_lt14 : a3 < 14 := by
            by_contra hge14
            have h1 : 53 ^ 14 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_left hp3_53 14) (Nat.pow_le_pow_right hp3P.pos (by omega))
            have h2 : BOUND ≤ 53 ^ 14 := by decide +kernel
            have h3 : p3 ^ a3 ≤ d0 * (p3 ^ a3 * p4 ^ a4) := by
              have hp4a : 1 ≤ p4 ^ a4 := Nat.succ_le_of_lt (pow_pos hp4P.pos a4)
              have : p3 ^ a3 ≤ p3 ^ a3 * p4 ^ a4 := Nat.le_mul_of_pos_right _ hp4a
              exact le_trans this (Nat.le_mul_of_pos_left _ hd0_pos)
            omega
          have hbd_a3 : d0 * p3 ^ a3 * (p3 + 2) < BOUND := by
            have h1 : p3 + 2 ≤ p4 ^ a4 := le_trans hp4_ge (Nat.le_self_pow (by omega) p4)
            have h2 : d0 * p3 ^ a3 * (p3 + 2) ≤ d0 * (p3 ^ a3 * p4 ^ a4) := by
              rw [mul_assoc]; exact Nat.mul_le_mul_left d0 (Nat.mul_le_mul_left _ h1)
            omega
          have hp2_eq : p3 * p3 = p3 ^ 2 := by ring
          have hs2_eq : 1 + p3 + p3 ^ 2 = sigmaPE p3 2 := by simp [sigmaPE]
          rw [hp2_eq, hs2_eq] at hok2
          have hleaf_pair := checkExpGe2Rem2_sound hp3_53 12 2 hok2 a3 ha3_2 (by omega) hbd_a3 h3_7 h3_11 h3_19 (sigmaPE p4 a4) hok3
          by_cases hm3 : sigmaPE p3 a3 % 3 = 0
          · obtain ⟨_, _, hok4⟩ := hmul3.1 hm3
            exact checkLeaf_sound (hleaf_pair.1 hm3) hdef1 (by
              have : 1 ≤ sigmaPE p3 a3 := sigmaPE_pos p3 a3; nlinarith)
              hp4P hp4Odd (by omega) ha4 (by rw [mul_assoc]; exact hbd) h4_7 h4_11 h4_19 hok4
              (by convert heq using 1 <;> ring)
          · have hok4 := hmul3.2 hm3
            exact checkLeaf_sound (hleaf_pair.2 hm3) hdef1 (by
              have : 1 ≤ sigmaPE p3 a3 := sigmaPE_pos p3 a3; nlinarith)
              hp4P hp4Odd (by omega) ha4 (by rw [mul_assoc]; exact hbd) h4_7 h4_11 h4_19 hok4
              (by convert heq using 1 <;> ring)
      · have hnext_hd : ∀ q ∈ rest.head?, q ≤ p3 := by
          intro q hq; cases rest with
          | nil => simp at hq
          | cons q0 rrest =>
            simp only [List.head?_cons, Option.mem_some_iff] at hq; subst hq
            exact checkPrimeChain_next hchain hp3P hp_le hpeq
        have hnext_nil : rest = [] → 4141 ≤ p3 := by
          intro hnil; subst hnil
          have hp4139 := checkPrimeChain_singleton hchain
          rcases hp3Odd with ⟨m, hm⟩; omega
        exact checkRem2High_sound hdelta_pos rest (checkPrimeChain_tail hchain) hrec_chk hnext_hd hnext_nil
          hs0_def hs0_gt hp3P hp3Odd hp3_53 ha3 hp4P hp4Odd hp34 ha4 hhigh hbd hdef1
          h3_7 h3_11 h3_19 h4_7 h4_11 h4_19 hok3 heq


-- Addition-only linear divisibility loop for a3 = a4 = 1 above 4139
private def checkLinearMod (stepD stepN : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | count + 1, denom, num =>
    if num % denom = 0 then false
    else checkLinearMod stepD stepN count (denom + stepD) (num + stepN)

private lemma checkLinearMod_sound {stepD stepN : ℕ} :
    ∀ (count denom num : ℕ),
      checkLinearMod stepD stepN count denom num = true →
      ∀ k, k < count → (num + k * stepN) % (denom + k * stepD) ≠ 0
  | 0, _, _, _, _, hk => by omega
  | count + 1, denom, num, hchk, k, hk => by
      simp only [checkLinearMod] at hchk
      by_cases h0 : num % denom = 0
      · simp only [h0, ↓reduceIte] at hchk; cases hchk
      · simp only [h0, ↓reduceIte] at hchk
        cases k with
        | zero => simpa using h0
        | succ k' =>
          have hrec := checkLinearMod_sound count (denom + stepD) (num + stepN) hchk k' (by omega)
          have h1 : num + stepN + k' * stepN = num + (k' + 1) * stepN := by ring
          have h2 : denom + stepD + k' * stepD = denom + (k' + 1) * stepD := by ring
          rwa [h1, h2] at hrec

private def checkLinearRes (A B delta pLo pHi r : ℕ) : Bool :=
  let start := pLo + (r + 6 - pLo % 6) % 6
  if pHi < start then true
  else
    let count := (pHi - start) / 6 + 1
    checkLinearMod (6 * A) (6 * B) count (A * start - B) (B * start + B - delta)

private lemma checkLinearRes_sound {A B delta pLo pHi r p : ℕ}
    (hchk : checkLinearRes A B delta pLo pHi r = true)
    (hr : r < 6) (hlo : pLo ≤ p) (hhi : p ≤ pHi) (hmod : p % 6 = r)
    (hAB : B < A * pLo) (hBd : delta ≤ B) :
    (B * p + B - delta) % (A * p - B) ≠ 0 := by
  unfold checkLinearRes at hchk
  set start := pLo + (r + 6 - pLo % 6) % 6
  have hstart_mod : start % 6 = r := by omega
  have hstart_le : start ≤ p := by omega
  have hnot_lt : ¬ (pHi < start) := by omega
  simp only [hnot_lt, ↓reduceIte] at hchk
  set k := (p - start) / 6
  have hp_eq : start + 6 * k = p := by omega
  have hk_lt : k < (pHi - start) / 6 + 1 := by omega
  have hres := checkLinearMod_sound ((pHi - start) / 6 + 1) (A * start - B) (B * start + B - delta) hchk k hk_lt
  have hB_le : B ≤ A * start := le_trans (Nat.le_of_lt hAB) (Nat.mul_le_mul_left A (by omega))
  have hden_eq : A * start - B + k * (6 * A) = A * p - B := by
    have h1 : A * p = A * start + k * (6 * A) := by rw [← hp_eq]; ring
    omega
  have hnum_eq : B * start + B - delta + k * (6 * B) = B * p + B - delta := by
    have h1 : B * p = B * start + k * (6 * B) := by rw [← hp_eq]; ring
    omega
  rwa [hden_eq, hnum_eq] at hres

private def checkLinearPrimes (delta : ℕ) (need3 : Bool) (A B pLoQ pHiQ : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest =>
    if pHiQ < p then true
    else if p < pLoQ then checkLinearPrimes delta need3 A B pLoQ pHiQ rest
    else
      let ok :=
        if bad71119 (p + 1) then true
        else if (if need3 then decide (p % 9 = 8) else decide (p % 3 ≠ 1)) then true
        else decide ((B * p + B - delta) % (A * p - B) ≠ 0)
      if !ok then false
      else checkLinearPrimes delta need3 A B pLoQ pHiQ rest

private lemma checkLinearPrimes_sound {delta : ℕ} {need3 : Bool} {A B pLoQ pHiQ : ℕ} :
    ∀ (ps : List ℕ) {p : ℕ},
      checkPrimeChain ps = true →
      checkLinearPrimes delta need3 A B pLoQ pHiQ ps = true →
      (∀ q ∈ ps.head?, q ≤ p) →
      (ps = [] → 4141 ≤ p) →
      p.Prime → Odd p → p ≤ 4139 →
      pLoQ ≤ p → p ≤ pHiQ →
      (p + 1) % 7 ≠ 0 → (p + 1) % 11 ≠ 0 → (p + 1) % 19 ≠ 0 →
      (if need3 then p % 9 ≠ 8 else p % 3 = 1) →
      (B * p + B - delta) % (A * p - B) ≠ 0
  | [], p, _, _, _, hnil, _, _, hp_le, _, _, _, _, _, _ => by
      have := hnil rfl; omega
  | q :: rest, p, hchain, hchk, hhd, _, hpP, hpOdd, hp4139, hlo, hhi, h7, h11, h19, hm3 => by
      have hqp : q ≤ p := hhd q rfl
      simp only [checkLinearPrimes] at hchk
      have hnot_gt : ¬ (pHiQ < q) := by omega
      simp only [hnot_gt, ↓reduceIte] at hchk
      by_cases hpeq : p = q
      · subst hpeq
        have hnot_lt : ¬ (p < pLoQ) := by omega
        simp only [hnot_lt, ↓reduceIte] at hchk
        have hok := fst_of_ite_not_false hchk
        have hb : bad71119 (p + 1) = false := bad71119_eq_false h7 h11 h19
        have hskip3 : (if need3 then decide (p % 9 = 8) else decide (p % 3 ≠ 1)) = false := by
          cases need3 <;> simp at hm3 ⊢ <;> omega
        simpa only [hb, Bool.false_eq_true, hskip3, ↓reduceIte, decide_eq_true_eq] using hok
      · have hrec_chk : checkLinearPrimes delta need3 A B pLoQ pHiQ rest = true := by
          by_cases hlt : q < pLoQ
          · simpa only [hlt, ↓reduceIte] using hchk
          · simp only [hlt, ↓reduceIte] at hchk
            exact snd_of_ite_not_false hchk
        have hnext_hd : ∀ r ∈ rest.head?, r ≤ p := by
          intro r hr; cases rest with
          | nil => simp at hr
          | cons r0 rrest =>
            simp only [List.head?_cons, Option.mem_some_iff] at hr; subst hr
            exact checkPrimeChain_next hchain hpP hqp hpeq
        cases rest with
        | nil =>
          have hq4139 := checkPrimeChain_singleton hchain
          omega
        | cons r0 rrest =>
          exact checkLinearPrimes_sound (r0 :: rrest) (checkPrimeChain_tail hchain) hrec_chk
            hnext_hd (fun h => by cases h) hpP hpOdd hp4139 hlo hhi h7 h11 h19 hm3

private def checkRem2Linear (delta : ℕ) (need3 : Bool) (ps : List ℕ) (d0 s0 minP : ℕ) : Bool :=
  if 2 * d0 ≤ s0 then true
  else
    let A := 2 * d0 - s0
    let B := s0
    if BOUND * A ≤ d0 * (B - delta) then true
    else
      let c2 := d0 * B
      let c1 := BOUND * A - d0 * (B - delta)
      let c0 := BOUND * B
      if c1 * c1 ≤ 4 * c2 * c0 then true
      else
        let sd := Nat.sqrt (c1 * c1 - 4 * c2 * c0)
        let pLoQ := max (max (B / A + 1) ((c1 - sd) / (2 * c2))) minP
        let pHiQ := min (min (Nat.sqrt (BOUND / d0)) ((2 * B + B / 53) / A)) ((c1 + sd) / (2 * c2))
        if pHiQ < pLoQ then true
        else
          let okP := checkLinearPrimes delta need3 A B pLoQ pHiQ ps
          if !okP then false
          else
            let pLo := max 4141 pLoQ
            if pHiQ < pLo then true
            else if need3 then
              checkLinearRes A B delta pLo pHiQ 1 && checkLinearRes A B delta pLo pHiQ 5
            else
              checkLinearRes A B delta pLo pHiQ 1

private lemma checkRem2Linear_sound {delta : ℕ} {need3 : Bool} {ps : List ℕ} {d0 s0 minP p3 p4 : ℕ}
    (hchain : checkPrimeChain ps = true)
    (hchk : checkRem2Linear delta need3 ps d0 s0 minP = true)
    (hhd : ∀ q ∈ ps.head?, q ≤ p3)
    (hnil : ps = [] → 4141 ≤ p3)
    (hminP : minP ≤ p3)
    (hs0_def : s0 < 2 * d0) (hs0_gt : delta < s0)
    (hp3P : p3.Prime) (hp3Odd : Odd p3) (hp3_53 : 53 ≤ p3)
    (hp34 : p3 < p4)
    (hbd : d0 * (p3 * p4) < BOUND)
    (h3_7 : (p3 + 1) % 7 ≠ 0) (h3_11 : (p3 + 1) % 11 ≠ 0) (h3_19 : (p3 + 1) % 19 ≠ 0)
    (hok3 : Need3Ok need3 ((p3 + 1) * (p4 + 1)))
    (heq : s0 * ((p3 + 1) * (p4 + 1)) = 2 * (d0 * (p3 * p4)) + delta) :
    False := by
  set A := 2 * d0 - s0
  set B := s0
  have hA_pos : 0 < A := by omega
  have hd0_pos : 0 < d0 := by omega
  have hB_pos : 0 < B := by omega
  have hnot_def : ¬ (2 * d0 ≤ s0) := by omega
  -- Exact equation (A * p3 - B) * p4 = B * p3 + B - delta
  have hAp_gt_B : B < A * p3 := by
    have h1 : A * p3 + B * p3 = 2 * d0 * p3 := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have h2 : B * ((p3 + 1) * (p4 + 1)) = B * p3 * p4 + B * p4 + B * p3 + B := by ring
    have h3 : 2 * (d0 * (p3 * p4)) = (2 * d0 * p3) * p4 := by ring
    have h4 : (2 * d0 * p3) * p4 = A * p3 * p4 + B * p3 * p4 := by rw [← h1]; ring
    nlinarith
  have hlin_eq : (A * p3 - B) * p4 = B * p3 + B - delta := by
    have h1 : (A * p3 - B) * p4 + B * p4 = A * p3 * p4 := by
      rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt hAp_gt_B)]
    have h2 : A * p3 * p4 + B * p3 * p4 = 2 * (d0 * (p3 * p4)) := by
      have : A + B = 2 * d0 := by omega
      calc A * p3 * p4 + B * p3 * p4 = (A + B) * (p3 * p4) := by ring
        _ = 2 * d0 * (p3 * p4) := by rw [this]
        _ = 2 * (d0 * (p3 * p4)) := by ring
    have h3 : B * ((p3 + 1) * (p4 + 1)) = B * p3 * p4 + B * p4 + B * p3 + B := by ring
    omega
  have hmod0 : (B * p3 + B - delta) % (A * p3 - B) = 0 := by
    rw [← hlin_eq, Nat.mul_mod_right]
  -- Quadratic inequality from d0 * p3 * p4 < BOUND:
  -- d0 * p3 * (B * p3 + B - delta) < BOUND * (A * p3 - B)
  have hquad_raw : d0 * p3 * (B * p3 + B - delta) < BOUND * (A * p3 - B) := by
    have h1 : d0 * p3 * ((A * p3 - B) * p4) = (A * p3 - B) * (d0 * (p3 * p4)) := by ring
    have h2 : (A * p3 - B) * (d0 * (p3 * p4)) < (A * p3 - B) * BOUND :=
      Nat.mul_lt_mul_of_pos_left hbd (by omega)
    rw [hlin_eq] at h1
    linarith
  have hBA_lt : d0 * (B - delta) < BOUND * A := by
    have h1 : d0 * p3 * (B * p3 + B - delta) = d0 * B * p3 * p3 + d0 * (B - delta) * p3 := by
      have : B * p3 + B - delta = B * p3 + (B - delta) := by omega
      rw [this]; ring
    have h2 : BOUND * (A * p3 - B) ≤ BOUND * (A * p3) := Nat.mul_le_mul_left BOUND (Nat.sub_le _ _)
    have h2' : BOUND * (A * p3) = BOUND * A * p3 := by ring
    have h3 : d0 * (B - delta) * p3 < BOUND * A * p3 := by omega
    exact Nat.lt_of_mul_lt_mul_right h3
  set c2 := d0 * B
  set c1 := BOUND * A - d0 * (B - delta)
  set c0 := BOUND * B
  have hc2_pos : 0 < c2 := Nat.mul_pos hd0_pos hB_pos
  have hquad : c2 * p3 * p3 + c0 < c1 * p3 := by
    have h1 : d0 * p3 * (B * p3 + B - delta) = c2 * p3 * p3 + d0 * (B - delta) * p3 := by
      have : B * p3 + B - delta = B * p3 + (B - delta) := by omega
      rw [this]; ring
    have h2 : BOUND * (A * p3 - B) + c0 = BOUND * A * p3 := by
      have : BOUND * (A * p3 - B) + BOUND * B = BOUND * (A * p3 - B + B) := by ring
      rw [this, Nat.sub_add_cancel (Nat.le_of_lt hAp_gt_B)]; ring
    have h3 : c1 * p3 + d0 * (B - delta) * p3 = BOUND * A * p3 := by
      rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt hBA_lt)]
    omega
  have hdisc_pos : 4 * c2 * c0 < c1 * c1 := by
    have hsq : (2 * c2 * p3 : ℤ) ^ 2 - 4 * c2 * c1 * p3 + c1 ^ 2 = (2 * c2 * p3 - c1 : ℤ) ^ 2 := by ring
    have hnn : (0 : ℤ) ≤ (2 * c2 * p3 - c1 : ℤ) ^ 2 := sq_nonneg _
    have hqz : (c2 : ℤ) * p3 * p3 + c0 < c1 * p3 := by exact_mod_cast hquad
    have hc2z : (0 : ℤ) < c2 := by exact_mod_cast hc2_pos
    have h4 : (4 : ℤ) * c2 * c0 < c1 * c1 := by nlinarith
    exact_mod_cast h4
  set sd := Nat.sqrt (c1 * c1 - 4 * c2 * c0)
  have hsd_lt : c1 * c1 - 4 * c2 * c0 < (sd + 1) * (sd + 1) := Nat.lt_succ_sqrt _
  have habs_le : (2 * c2 * p3 ≤ c1 + sd) ∧ (c1 ≤ 2 * c2 * p3 + sd) := by
    have hqz : (c2 : ℤ) * p3 * p3 + c0 < c1 * p3 := by exact_mod_cast hquad
    have hc2z : (0 : ℤ) < c2 := by exact_mod_cast hc2_pos
    have hsdz : (c1 : ℤ) * c1 - 4 * c2 * c0 < ((sd : ℤ) + 1) * ((sd : ℤ) + 1) := by
      have : (c1 * c1 - 4 * c2 * c0 : ℕ) < (sd + 1) * (sd + 1) := hsd_lt
      have hle : 4 * c2 * c0 ≤ c1 * c1 := Nat.le_of_lt hdisc_pos
      zify [hle] at this; linarith
    have hdiff_sq : (2 * (c2 : ℤ) * p3 - c1) ^ 2 < ((sd : ℤ) + 1) ^ 2 := by nlinarith only [hqz, hc2z, hsdz]
    have hsd0 : (0 : ℤ) ≤ (sd : ℤ) + 1 := by omega
    have h1 : 2 * (c2 : ℤ) * p3 - c1 < (sd : ℤ) + 1 := by nlinarith only [hdiff_sq, hsd0]
    have h2 : c1 - 2 * (c2 : ℤ) * p3 < (sd : ℤ) + 1 := by nlinarith only [hdiff_sq, hsd0]
    exact ⟨by exact_mod_cast (show (2 * (c2 : ℤ) * p3) ≤ c1 + sd by omega),
           by exact_mod_cast (show (c1 : ℤ) ≤ 2 * (c2 : ℤ) * p3 + sd by omega)⟩
  -- Check pLoQ ≤ p3 ≤ pHiQ
  have hp3_lo1 : B / A + 1 ≤ p3 := by
    have hdm := Nat.div_add_mod B A
    have hmlt := Nat.mod_lt B hA_pos
    by_contra hlt; have : p3 ≤ B / A := by omega
    have : A * p3 ≤ A * (B / A) := Nat.mul_le_mul_left A this
    omega
  have hp3_lo2 : (c1 - sd) / (2 * c2) ≤ p3 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < 2 * c2)]
    omega
  have hp3_hi1 : p3 ≤ Nat.sqrt (BOUND / d0) := by
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le hd0_pos]
    have h1 : p3 * p3 * d0 ≤ d0 * (p3 * p4) := by
      calc p3 * p3 * d0 = d0 * (p3 * p3) := by ring
        _ ≤ d0 * (p3 * p4) := Nat.mul_le_mul_left d0 (Nat.mul_le_mul_left p3 (Nat.le_of_lt hp34))
    omega
  have hp3_hi2 : p3 ≤ (2 * B + B / 53) / A := by
    rw [Nat.le_div_iff_mul_le hA_pos]
    -- From (A * p3 - B) * p3 < (A * p3 - B) * p4 = B * p3 + B - delta:
    have h1 : (A * p3 - B) * p3 < B * p3 + B := by
      have : (A * p3 - B) * p3 < (A * p3 - B) * p4 := Nat.mul_lt_mul_of_pos_left hp34 (by omega)
      omega
    have h2 : A * p3 * p3 < 2 * B * p3 + B := by
      have ha : (A * p3 - B) * p3 + B * p3 = A * p3 * p3 := by
        rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt hAp_gt_B)]
      have hb : 2 * B * p3 = B * p3 + B * p3 := by ring
      omega
    have h3 : 53 * (A * p3) ≤ 53 * (2 * B) + B := by
      by_contra hgt
      have h4 : 53 * (2 * B) + B + 1 ≤ 53 * (A * p3) := by omega
      have h5 : (53 * (2 * B) + B + 1) * p3 ≤ 53 * (A * p3) * p3 := Nat.mul_le_mul_right p3 h4
      have h6 : 53 * (A * p3 * p3) < 53 * (2 * B * p3 + B) := Nat.mul_lt_mul_of_pos_left h2 (by decide)
      have h7 : 53 * (A * p3) * p3 = 53 * (A * p3 * p3) := by ring
      have h8 : (53 * (2 * B) + B + 1) * p3 = 53 * (2 * B * p3) + B * p3 + p3 := by ring
      have h9 : 53 * (2 * B * p3 + B) = 53 * (2 * B * p3) + 53 * B := by ring
      have h10 : 53 * B ≤ B * p3 := by rw [mul_comm]; exact Nat.mul_le_mul_left B hp3_53
      omega
    have hdm53 := Nat.div_add_mod B 53
    have hmlt53 := Nat.mod_lt B (by decide : 0 < 53)
    have h4 : p3 * A = A * p3 := by ring
    omega
  have hp3_hi3 : p3 ≤ (c1 + sd) / (2 * c2) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * c2)]
    have : p3 * (2 * c2) = 2 * c2 * p3 := by ring
    omega
  set pLoQ := max (max (B / A + 1) ((c1 - sd) / (2 * c2))) minP
  set pHiQ := min (min (Nat.sqrt (BOUND / d0)) ((2 * B + B / 53) / A)) ((c1 + sd) / (2 * c2))
  have hp3_lo : pLoQ ≤ p3 := max_le (max_le hp3_lo1 hp3_lo2) hminP
  have hp3_hi : p3 ≤ pHiQ := le_min (le_min hp3_hi1 hp3_hi2) hp3_hi3
  unfold checkRem2Linear at hchk
  dsimp only at hchk
  rw [if_neg hnot_def, if_neg (by omega : ¬ (BOUND * A ≤ d0 * (B - delta))),
      if_neg (by omega : ¬ (c1 * c1 ≤ 4 * c2 * c0)),
      if_neg (by omega : ¬ (pHiQ < pLoQ))] at hchk
  have hokP := fst_of_ite_not_false hchk
  have hokAbv := snd_of_ite_not_false hchk
  by_cases hp_small : p3 ≤ 4139
  · cases ps with
    | nil => have := hnil rfl; omega
    | cons q rest =>
      have hm3 : (if need3 then p3 % 9 ≠ 8 else p3 % 3 = 1) := by
        have hmul3 := need3Ok_mul hok3
        cases need3 with
        | false =>
          have h3ne : (p3 + 1) % 3 ≠ 0 := fun h0 => by
            have := (hmul3.1 h0).1; cases this
          have hp3_3 : p3 % 3 ≠ 0 := fun h0 => by
            rcases hp3P.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
          simp; omega
        | true =>
          simp only [↓reduceIte]
          intro h98
          have h30 : (p3 + 1) % 3 = 0 := by omega
          have h90 : (p3 + 1) % 9 = 0 := by omega
          exact (hmul3.1 h30).2.1 h90
      exact checkLinearPrimes_sound (q :: rest) hchain hokP hhd (fun h => by cases h) hp3P hp3Odd hp_small
        hp3_lo hp3_hi h3_7 h3_11 h3_19 hm3 hmod0
  · have hp3_ge4141 : 4141 ≤ p3 := by rcases hp3Odd with ⟨m, hm⟩; omega
    set pLo := max 4141 pLoQ
    have hp3_lo' : pLo ≤ p3 := max_le hp3_ge4141 hp3_lo
    have hnot_lt_abv : ¬ (pHiQ < pLo) := by omega
    rw [if_neg hnot_lt_abv] at hokAbv
    have hAB_lo : B < A * pLo := by
      have h1 : B / A + 1 ≤ pLo := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
      have hdm := Nat.div_add_mod B A
      have hmlt := Nat.mod_lt B hA_pos
      have : A * (B / A + 1) ≤ A * pLo := Nat.mul_le_mul_left A h1
      have : A * (B / A + 1) = A * (B / A) + A := by ring
      omega
    have hp3_mod3_ne0 : p3 % 3 ≠ 0 := fun h0 => by
      rcases hp3P.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    have hp3_mod2 : p3 % 2 = 1 := by rcases hp3Odd with ⟨m, hm⟩; omega
    cases need3 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hokAbv
      have hmul3 := need3Ok_mul hok3
      have h3ne : (p3 + 1) % 3 ≠ 0 := fun h0 => by have := (hmul3.1 h0).1; cases this
      have hp3_3_1 : p3 % 3 = 1 := by omega
      have hp3_mod6 : p3 % 6 = 1 := by omega
      exact checkLinearRes_sound hokAbv (by decide) hp3_lo' hp3_hi hp3_mod6 hAB_lo (by omega) hmod0
    | true =>
      simp only [↓reduceIte, Bool.and_eq_true] at hokAbv
      have hmod6 : p3 % 6 = 1 ∨ p3 % 6 = 5 := by omega
      rcases hmod6 with h1 | h5
      · exact checkLinearRes_sound hokAbv.1 (by decide) hp3_lo' hp3_hi h1 hAB_lo (by omega) hmod0
      · exact checkLinearRes_sound hokAbv.2 (by decide) hp3_lo' hp3_hi h5 hAB_lo (by omega) hmod0

-- rem = 3 above 4139 (ONLY triggered for (6,1,1), p1=61 in d6a with need3=false, a2=a3=a4=1)
private def checkRem3Above (delta d0 s0 : ℕ) : ℕ → ℕ → Bool
  | 0, p2 =>
      decide (BOUND ≤ d0 * p2 * (p2 + 2) * (p2 + 4)) ||
      decide (s0 * p2 * (p2 + 2) * (p2 + 4) ≤ 2 * d0 * (p2 - 1) * (p2 + 1) * (p2 + 3))
  | fuel + 1, p2 =>
      if BOUND ≤ d0 * p2 * (p2 + 2) * (p2 + 4) then true
      else if s0 * p2 * (p2 + 2) * (p2 + 4) ≤ 2 * d0 * (p2 - 1) * (p2 + 1) * (p2 + 3) then true
      else
        let ok :=
          if bad71119 (p2 + 1) then true
          else checkRem2Linear delta false [] (d0 * p2) (s0 * (p2 + 1)) (p2 + 2)
        if !ok then false
        else checkRem3Above delta d0 s0 fuel (p2 + 6)

private lemma checkRem3Above_sound {delta d0 s0 : ℕ} (hdelta_pos : 0 < delta) :
    ∀ (fuel p20 : ℕ),
      checkRem3Above delta d0 s0 fuel p20 = true →
      ∀ (k p3 p4 : ℕ),
        let p2 := p20 + 6 * k
        2 ≤ p20 → 4141 ≤ p2 → p2.Prime → Odd p2 →
        p3.Prime → Odd p3 → p2 < p3 →
        p4.Prime → Odd p4 → p3 < p4 →
        s0 < 2 * d0 → delta < s0 →
        d0 * (p2 * (p3 * p4)) < BOUND →
        s0 * (p2 + 1) < 2 * (d0 * p2) →
        (p2 + 1) % 7 ≠ 0 → (p2 + 1) % 11 ≠ 0 → (p2 + 1) % 19 ≠ 0 →
        (p3 + 1) % 7 ≠ 0 → (p3 + 1) % 11 ≠ 0 → (p3 + 1) % 19 ≠ 0 →
        Need3Ok false ((p3 + 1) * (p4 + 1)) →
        s0 * ((p2 + 1) * ((p3 + 1) * (p4 + 1))) = 2 * (d0 * (p2 * (p3 * p4))) + delta →
        False
  | 0, p20, hchk, k, p3, p4, hp20_2, hp2_4141, hp2P, hp2Odd, hp3P, hp3Odd, hp23, hp4P, hp4Odd, hp34,
      _, _, hbd, _, _, _, _, _, _, _, _, heq => by
      set p2 := p20 + 6 * k
      have hp20_le : p20 ≤ p2 := by omega
      have hp3_ge : p2 + 2 ≤ p3 := by rcases hp2Odd with ⟨x, hx⟩; rcases hp3Odd with ⟨y, hy⟩; omega
      have hp4_ge : p3 + 2 ≤ p4 := by rcases hp3Odd with ⟨x, hx⟩; rcases hp4Odd with ⟨y, hy⟩; omega
      simp only [checkRem3Above, Bool.or_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with hbd_bad | hab_bad
      · have h1 : d0 * p20 * (p20 + 2) * (p20 + 4) ≤ d0 * (p2 * (p3 * p4)) := by
          calc d0 * p20 * (p20 + 2) * (p20 + 4) = d0 * (p20 * ((p20 + 2) * (p20 + 4))) := by ring
            _ ≤ d0 * (p2 * (p3 * p4)) := Nat.mul_le_mul_left d0
                (Nat.mul_le_mul hp20_le (Nat.mul_le_mul (by omega) (by omega)))
        omega
      · have hsig1_2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
        have hsig1_3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
        have hsig1_4 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
        exact abundancy_contradiction_3 (P := p20) (a2 := 1) (a3 := 1) (a4 := 1) hp20_2 hp20_le hp3_ge hp4_ge
          hp2P hp3P hp4P (by rw [hsig1_2, hsig1_3, hsig1_4, pow_one, pow_one, pow_one]; omega) hab_bad
  | fuel + 1, p20, hchk, k, p3, p4, hp20_2, hp2_4141, hp2P, hp2Odd, hp3P, hp3Odd, hp23, hp4P, hp4Odd, hp34,
      hs0_def, hs0_gt, hbd, hdef1, h2_7, h2_11, h2_19, h3_7, h3_11, h3_19, hok3, heq => by
      set p2 := p20 + 6 * k
      have hp20_le : p20 ≤ p2 := by omega
      have hp3_ge : p2 + 2 ≤ p3 := by rcases hp2Odd with ⟨x, hx⟩; rcases hp3Odd with ⟨y, hy⟩; omega
      have hp4_ge : p3 + 2 ≤ p4 := by rcases hp3Odd with ⟨x, hx⟩; rcases hp4Odd with ⟨y, hy⟩; omega
      simp only [checkRem3Above] at hchk
      have hnot_bd : ¬ (BOUND ≤ d0 * p20 * (p20 + 2) * (p20 + 4)) := by
        have h1 : d0 * p20 * (p20 + 2) * (p20 + 4) ≤ d0 * (p2 * (p3 * p4)) := by
          calc d0 * p20 * (p20 + 2) * (p20 + 4) = d0 * (p20 * ((p20 + 2) * (p20 + 4))) := by ring
            _ ≤ d0 * (p2 * (p3 * p4)) := Nat.mul_le_mul_left d0
                (Nat.mul_le_mul hp20_le (Nat.mul_le_mul (by omega) (by omega)))
        omega
      have hnot_ab : ¬ (s0 * p20 * (p20 + 2) * (p20 + 4) ≤ 2 * d0 * (p20 - 1) * (p20 + 1) * (p20 + 3)) := by
        intro hab_bad
        have hsig1_2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
        have hsig1_3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
        have hsig1_4 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
        exact abundancy_contradiction_3 (P := p20) (a2 := 1) (a3 := 1) (a4 := 1) hp20_2 hp20_le hp3_ge hp4_ge
          hp2P hp3P hp4P (by rw [hsig1_2, hsig1_3, hsig1_4, pow_one, pow_one, pow_one]; omega) hab_bad
      simp only [hnot_bd, hnot_ab, ↓reduceIte] at hchk
      cases k with
      | zero =>
        have hp2_eq : p2 = p20 := by simp [p2]
        rw [hp2_eq] at hp2_4141 hp3_ge hbd hdef1 h2_7 h2_11 h2_19 heq
        have hok := fst_of_ite_not_false hchk
        have hb : bad71119 (p20 + 1) = false := bad71119_eq_false h2_7 h2_11 h2_19
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hok
        exact checkRem2Linear_sound rfl hok (fun _ h => by simp at h) (fun _ => by omega) hp3_ge
          hdef1 (by nlinarith) hp3P hp3Odd (by omega) hp34 (by rw [mul_assoc]; exact hbd)
          h3_7 h3_11 h3_19 hok3 (by convert heq using 1 <;> ring)
      | succ k' =>
        have hrec := snd_of_ite_not_false hchk
        have hrew : p20 + 6 + 6 * k' = p20 + 6 * (k' + 1) := by ring
        have hp2' : p2 = p20 + 6 + 6 * k' := by omega
        exact checkRem3Above_sound hdelta_pos fuel (p20 + 6) hrec k' p3 p4
          (by omega) (hp2' ▸ hp2_4141) (hp2' ▸ hp2P) (hp2' ▸ hp2Odd) hp3P hp3Odd (hp2' ▸ hp23)
          hp4P hp4Odd hp34 hs0_def hs0_gt (hp2' ▸ hbd) (hp2' ▸ hdef1)
          (hp2' ▸ h2_7) (hp2' ▸ h2_11) (hp2' ▸ h2_19) h3_7 h3_11 h3_19 hok3 (hp2' ▸ heq)

-- Generic rem = 3 and rem = 4 checkers
private def checkExpRem3 (delta : ℕ) (need3 : Bool) (p : ℕ) (rest : List ℕ) (d0 s0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pa, sp =>
    if BOUND ≤ d0 * pa * (p + 2) * (p + 4) then true
    else
      let ok :=
        if bad71119 sp then true
        else if sp % 3 = 0 then
          if need3 && decide (sp % 9 ≠ 0) then
            checkRem2High delta false rest (d0 * pa) (s0 * sp) &&
            checkRem2Linear delta false rest (d0 * pa) (s0 * sp) 0
          else true
        else
          checkRem2High delta need3 rest (d0 * pa) (s0 * sp) &&
          checkRem2Linear delta need3 rest (d0 * pa) (s0 * sp) 0
      if !ok then false
      else checkExpRem3 delta need3 p rest d0 s0 fuel (pa * p) (sp + pa * p)

private lemma checkExpRem3_sound {delta : ℕ} {need3 : Bool} {p : ℕ} {rest : List ℕ} {d0 s0 : ℕ} (hp : 53 ≤ p) :
    ∀ (fuel e : ℕ),
      checkExpRem3 delta need3 p rest d0 s0 fuel (p ^ e) (sigmaPE p e) = true →
      ∀ a, e ≤ a → a < e + fuel → d0 * p ^ a * (p + 2) * (p + 4) < BOUND →
        sigmaPE p a % 7 ≠ 0 → sigmaPE p a % 11 ≠ 0 → sigmaPE p a % 19 ≠ 0 →
        ∀ Srest, Need3Ok need3 (sigmaPE p a * Srest) →
        (sigmaPE p a % 3 = 0 →
          checkRem2High delta false rest (d0 * p ^ a) (s0 * sigmaPE p a) = true ∧
          checkRem2Linear delta false rest (d0 * p ^ a) (s0 * sigmaPE p a) 0 = true) ∧
        (sigmaPE p a % 3 ≠ 0 →
          checkRem2High delta need3 rest (d0 * p ^ a) (s0 * sigmaPE p a) = true ∧
          checkRem2Linear delta need3 rest (d0 * p ^ a) (s0 * sigmaPE p a) 0 = true)
  | 0, _, hchk, _, _, _, _, _, _, _, _, _ => by simp [checkExpRem3] at hchk
  | fuel + 1, e, hchk, a, hae, halt, hbd, h7, h11, h19, Srest, hok3 => by
      simp only [checkExpRem3] at hchk
      by_cases hstop : BOUND ≤ d0 * p ^ e * (p + 2) * (p + 4)
      · have hle : d0 * p ^ e * (p + 2) * (p + 4) ≤ d0 * p ^ a * (p + 2) * (p + 4) :=
          Nat.mul_le_mul_right (p + 4) (Nat.mul_le_mul_right (p + 2)
            (Nat.mul_le_mul_left d0 (Nat.pow_le_pow_right (by omega) hae)))
        omega
      · simp only [hstop, ↓reduceIte] at hchk
        by_cases ha : a = e
        · subst ha
          have hok := fst_of_ite_not_false hchk
          have hb : bad71119 (sigmaPE p a) = false := bad71119_eq_false h7 h11 h19
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hok
          have hmul3 := need3Ok_mul hok3
          refine ⟨fun h3 => ?_, fun h3 => ?_⟩
          · obtain ⟨hn3, h9, _⟩ := hmul3.1 h3
            have h9b : decide (sigmaPE p a % 9 ≠ 0) = true := decide_eq_true h9
            simpa only [h3, hn3, h9b, Bool.and_self, ↓reduceIte, Bool.and_eq_true] using hok
          · simpa only [h3, ↓reduceIte, Bool.and_eq_true] using hok
        · have hrec := snd_of_ite_not_false hchk
          have hnext : p ^ e * p = p ^ (e + 1) := by rw [pow_succ]
          rw [hnext] at hrec
          exact checkExpRem3_sound hp fuel (e + 1) hrec a (by omega) (by omega) hbd h7 h11 h19 Srest hok3

private def checkRem3 (delta : ℕ) (need3 : Bool) : List ℕ → ℕ → ℕ → Bool
  | [], d0, s0 =>
      if 2 * d0 ≤ s0 then true
      else if BOUND ≤ d0 * 4141 * 4143 * 4145 then true
      else if s0 * 4141 * 4143 * 4145 ≤ 2 * d0 * 4140 * 4142 * 4144 then true
      else if BOUND ≤ d0 * 4141 * 4141 * 4143 * 4145 && !need3 then
        checkRem3Above delta d0 s0 3500 4141
      else false
  | p :: rest, d0, s0 =>
      if 2 * d0 ≤ s0 then true
      else if BOUND ≤ d0 * p * (p + 2) * (p + 4) then true
      else if s0 * p * (p + 2) * (p + 4) ≤ 2 * d0 * (p - 1) * (p + 1) * (p + 3) then true
      else
        let ok := checkExpRem3 delta need3 p rest d0 s0 13 p (1 + p)
        if !ok then false
        else checkRem3 delta need3 rest d0 s0

private lemma checkRem3_sound {delta : ℕ} {need3 : Bool} (hdelta_pos : 0 < delta) :
    ∀ (ps : List ℕ) {d0 s0 p2 a2 p3 a3 p4 a4 : ℕ},
      checkPrimeChain ps = true →
      checkRem3 delta need3 ps d0 s0 = true →
      (∀ p ∈ ps.head?, p ≤ p2) →
      (ps = [] → 4141 ≤ p2) →
      s0 < 2 * d0 → delta < s0 →
      p2.Prime → Odd p2 → 53 ≤ p2 → 1 ≤ a2 →
      p3.Prime → Odd p3 → p2 < p3 → 1 ≤ a3 →
      p4.Prime → Odd p4 → p3 < p4 → 1 ≤ a4 →
      d0 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) < BOUND →
      s0 * sigmaPE p2 a2 < 2 * (d0 * p2 ^ a2) →
      s0 * (sigmaPE p2 a2 * sigmaPE p3 a3) < 2 * (d0 * (p2 ^ a2 * p3 ^ a3)) →
      sigmaPE p2 a2 % 7 ≠ 0 → sigmaPE p2 a2 % 11 ≠ 0 → sigmaPE p2 a2 % 19 ≠ 0 →
      sigmaPE p3 a3 % 7 ≠ 0 → sigmaPE p3 a3 % 11 ≠ 0 → sigmaPE p3 a3 % 19 ≠ 0 →
      sigmaPE p4 a4 % 7 ≠ 0 → sigmaPE p4 a4 % 11 ≠ 0 → sigmaPE p4 a4 % 19 ≠ 0 →
      Need3Ok need3 (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4)) →
      s0 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4)) =
        2 * (d0 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) + delta →
      False
  | [], d0, s0, p2, a2, p3, a3, p4, a4, _, hchk, _, h4141, hs0_def, hs0_gt,
      hp2P, hp2Odd, _, ha2, hp3P, hp3Odd, hp23, ha3, hp4P, hp4Odd, hp34, ha4,
      hbd, hdef2, _, h2_7, h2_11, h2_19, h3_7, h3_11, h3_19, _, _, _, hok3, heq => by
      have hp2_ge : 4141 ≤ p2 := h4141 rfl
      have hp3_ge : p2 + 2 ≤ p3 := by rcases hp2Odd with ⟨x, hx⟩; rcases hp3Odd with ⟨y, hy⟩; omega
      have hp4_ge : p3 + 2 ≤ p4 := by rcases hp3Odd with ⟨x, hx⟩; rcases hp4Odd with ⟨y, hy⟩; omega
      simp only [checkRem3] at hchk
      have hnot_def : ¬ (2 * d0 ≤ s0) := by omega
      have hnot_bd : ¬ (BOUND ≤ d0 * 4141 * 4143 * 4145) := by
        have h1 : 4141 * (4143 * 4145) ≤ p2 ^ a2 * (p3 ^ a3 * p4 ^ a4) :=
          Nat.mul_le_mul (le_trans hp2_ge (Nat.le_self_pow (by omega) p2))
            (Nat.mul_le_mul (le_trans (by omega) (Nat.le_self_pow (by omega) p3))
              (le_trans (by omega) (Nat.le_self_pow (by omega) p4)))
        have h2 : d0 * 4141 * 4143 * 4145 ≤ d0 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := by
          calc d0 * 4141 * 4143 * 4145 = d0 * (4141 * (4143 * 4145)) := by ring
            _ ≤ d0 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := Nat.mul_le_mul_left d0 h1
        omega
      have hnot_ab : ¬ (s0 * 4141 * 4143 * 4145 ≤ 2 * d0 * 4140 * 4142 * 4144) := fun hab_bad => by
        have hhab : 2 * (d0 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) <
            s0 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4)) := by omega
        exact abundancy_contradiction_3 (P := 4141) (a2 := a2) (a3 := a3) (a4 := a4) (by decide) hp2_ge hp3_ge hp4_ge hp2P hp3P hp4P hhab hab_bad
      simp only [hnot_def, hnot_bd, hnot_ab, ↓reduceIte] at hchk
      by_cases hcond : (decide (BOUND ≤ d0 * 4141 * 4141 * 4143 * 4145) && !need3) = true
      · simp only [hcond, ↓reduceIte] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
        rcases hcond with ⟨hsq_bd, hn3⟩
        subst hn3
        -- Force a2 = 1, a3 = 1, a4 = 1 from d0 * 4141^2 * 4143 * 4145 ≥ BOUND!
        have hall1 : a2 = 1 ∧ a3 = 1 ∧ a4 = 1 := by
          by_contra hnot
          have hge : 4141 * 4141 * 4143 * 4145 ≤ p2 ^ a2 * (p3 ^ a3 * p4 ^ a4) := by
            by_cases h2 : 2 ≤ a2
            · have ha : 4141 * 4141 ≤ p2 ^ a2 := by
                rw [← sq]; exact le_trans (Nat.pow_le_pow_left hp2_ge 2) (Nat.pow_le_pow_right hp2P.pos h2)
              have hb : 4143 * 4145 ≤ p3 ^ a3 * p4 ^ a4 :=
                Nat.mul_le_mul (le_trans (by omega) (Nat.le_self_pow (by omega) p3))
                  (le_trans (by omega) (Nat.le_self_pow (by omega) p4))
              calc 4141 * 4141 * 4143 * 4145 = (4141 * 4141) * (4143 * 4145) := by ring
                _ ≤ p2 ^ a2 * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul ha hb
            · by_cases h3 : 2 ≤ a3
              · have ha : 4141 ≤ p2 ^ a2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
                have hb : 4143 * 4143 ≤ p3 ^ a3 := by
                  rw [← sq]; exact le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hp3P.pos h3)
                have hc : 4145 ≤ p4 ^ a4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
                have hnum : 4141 * 4141 * 4143 * 4145 ≤ 4141 * (4143 * 4143 * 4145) := by decide
                exact le_trans hnum (Nat.mul_le_mul ha (Nat.mul_le_mul hb hc))
              · have h4 : 2 ≤ a4 := by omega
                have ha : 4141 ≤ p2 ^ a2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
                have hb : 4143 ≤ p3 ^ a3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
                have hc : 4145 * 4145 ≤ p4 ^ a4 := by
                  rw [← sq]; exact le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hp4P.pos h4)
                have hnum : 4141 * 4141 * 4143 * 4145 ≤ 4141 * (4143 * (4145 * 4145)) := by decide
                exact le_trans hnum (Nat.mul_le_mul ha (Nat.mul_le_mul hb hc))
          have : d0 * 4141 * 4141 * 4143 * 4145 ≤ d0 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := by
            calc d0 * 4141 * 4141 * 4143 * 4145 = d0 * (4141 * 4141 * 4143 * 4145) := by ring
              _ ≤ d0 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := Nat.mul_le_mul_left d0 hge
          omega
        rcases hall1 with ⟨rfl, rfl, rfl⟩
        have hs1_2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
        have hs1_3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
        have hs1_4 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
        simp only [pow_one] at hbd hdef2 heq
        simp only [hs1_2, hs1_3, hs1_4] at hdef2 h2_7 h2_11 h2_19 h3_7 h3_11 h3_19 hok3 heq
        have hmul3 := need3Ok_mul hok3
        have hp2_3ne : (p2 + 1) % 3 ≠ 0 := fun h0 => by have := (hmul3.1 h0).1; cases this
        have hok3_rest := hmul3.2 hp2_3ne
        have hp2_mod3_ne0 : p2 % 3 ≠ 0 := fun h0 => by
          rcases hp2P.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
        have hp2_3_1 : p2 % 3 = 1 := by omega
        have hp2_mod2 : p2 % 2 = 1 := by rcases hp2Odd with ⟨m, hm⟩; omega
        have hp2_mod6 : p2 % 6 = 1 := by omega
        set k := (p2 - 4141) / 6
        have hp2_eq : 4141 + 6 * k = p2 := by omega
        exact checkRem3Above_sound hdelta_pos 3500 4141 hchk k p3 p4
          (by decide) (hp2_eq.symm ▸ hp2_ge) (hp2_eq.symm ▸ hp2P) (hp2_eq.symm ▸ hp2Odd)
          hp3P hp3Odd (hp2_eq.symm ▸ hp23) hp4P hp4Odd hp34 hs0_def hs0_gt
          (hp2_eq.symm ▸ hbd) (hp2_eq.symm ▸ hdef2) (hp2_eq.symm ▸ h2_7) (hp2_eq.symm ▸ h2_11)
          (hp2_eq.symm ▸ h2_19) h3_7 h3_11 h3_19 hok3_rest (hp2_eq.symm ▸ heq)
      · simp only [hcond] at hchk; cases hchk
  | p :: rest, d0, s0, p2, a2, p3, a3, p4, a4, hchain, hchk, hhd, _, hs0_def, hs0_gt,
      hp2P, hp2Odd, hp2_53, ha2, hp3P, hp3Odd, hp23, ha3, hp4P, hp4Odd, hp34, ha4,
      hbd, hdef2, hdef3, h2_7, h2_11, h2_19, h3_7, h3_11, h3_19, h4_7, h4_11, h4_19, hok3, heq => by
      have hp_le : p ≤ p2 := hhd p rfl
      have hp3_ge : p2 + 2 ≤ p3 := by rcases hp2Odd with ⟨x, hx⟩; rcases hp3Odd with ⟨y, hy⟩; omega
      have hp4_ge : p3 + 2 ≤ p4 := by rcases hp3Odd with ⟨x, hx⟩; rcases hp4Odd with ⟨y, hy⟩; omega
      have hp_ge2 : 2 ≤ p := checkPrimeChain_head_ge2 hchain
      simp only [checkRem3] at hchk
      have hnot_def : ¬ (2 * d0 ≤ s0) := by omega
      have hnot_bd : ¬ (BOUND ≤ d0 * p * (p + 2) * (p + 4)) := by
        have h1 : p * ((p + 2) * (p + 4)) ≤ p2 ^ a2 * (p3 ^ a3 * p4 ^ a4) :=
          Nat.mul_le_mul (le_trans hp_le (Nat.le_self_pow (by omega) p2))
            (Nat.mul_le_mul (le_trans (by omega) (Nat.le_self_pow (by omega) p3))
              (le_trans (by omega) (Nat.le_self_pow (by omega) p4)))
        have h2 : d0 * p * (p + 2) * (p + 4) ≤ d0 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := by
          calc d0 * p * (p + 2) * (p + 4) = d0 * (p * ((p + 2) * (p + 4))) := by ring
            _ ≤ d0 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := Nat.mul_le_mul_left d0 h1
        omega
      have hnot_ab : ¬ (s0 * p * (p + 2) * (p + 4) ≤ 2 * d0 * (p - 1) * (p + 1) * (p + 3)) := fun hab_bad => by
        have hhab : 2 * (d0 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) <
            s0 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4)) := by omega
        exact abundancy_contradiction_3 (a2 := a2) (a3 := a3) (a4 := a4) hp_ge2 hp_le hp3_ge hp4_ge hp2P hp3P hp4P hhab hab_bad
      simp only [hnot_def, hnot_bd, hnot_ab, ↓reduceIte] at hchk
      have hok := fst_of_ite_not_false hchk
      have hrec_chk := snd_of_ite_not_false hchk
      by_cases hpeq : p2 = p
      · subst hpeq
        have hd0_pos : 0 < d0 := by omega
        have ha2_lt14 : a2 < 14 := by
          by_contra hge14
          have h1 : 53 ^ 14 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_left hp2_53 14) (Nat.pow_le_pow_right hp2P.pos (by omega))
          have h2 : BOUND ≤ 53 ^ 14 := by decide +kernel
          have h3 : p2 ^ a2 ≤ d0 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := by
            have hrest : 1 ≤ p3 ^ a3 * p4 ^ a4 := Nat.succ_le_of_lt (Nat.mul_pos (pow_pos hp3P.pos a3) (pow_pos hp4P.pos a4))
            exact le_trans (Nat.le_mul_of_pos_right _ hrest) (Nat.le_mul_of_pos_left _ hd0_pos)
          omega
        have hbd_a2 : d0 * p2 ^ a2 * (p2 + 2) * (p2 + 4) < BOUND := by
          have h1 : (p2 + 2) * (p2 + 4) ≤ p3 ^ a3 * p4 ^ a4 :=
            Nat.mul_le_mul (le_trans hp3_ge (Nat.le_self_pow (by omega) p3))
              (le_trans (by omega) (Nat.le_self_pow (by omega) p4))
          have h2 : d0 * p2 ^ a2 * (p2 + 2) * (p2 + 4) ≤ d0 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := by
            calc d0 * p2 ^ a2 * (p2 + 2) * (p2 + 4) = d0 * (p2 ^ a2 * ((p2 + 2) * (p2 + 4))) := by ring
              _ ≤ d0 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) := Nat.mul_le_mul_left d0 (Nat.mul_le_mul_left _ h1)
          omega
        have hok' : checkExpRem3 delta need3 p2 rest d0 s0 13 (p2 ^ 1) (sigmaPE p2 1) = true := by
          simpa [sigmaPE, pow_one] using hok
        have hpair := checkExpRem3_sound hp2_53 13 1 hok' a2 ha2 (by omega) hbd_a2 h2_7 h2_11 h2_19
          (sigmaPE p3 a3 * sigmaPE p4 a4) hok3
        have hnext_hd : ∀ q ∈ rest.head?, q ≤ p3 := by
          intro q hq; cases rest with
          | nil => simp at hq
          | cons q0 rrest =>
            simp only [List.head?_cons, Option.mem_some_iff] at hq; subst hq
            exact checkPrimeChain_next hchain hp3P (by omega) (by omega)
        have hnext_nil : rest = [] → 4141 ≤ p3 := by
          intro hnil; subst hnil
          have hp4139 := checkPrimeChain_singleton hchain
          omega
        have hmul3 := need3Ok_mul hok3
        have hgo : ∀ (n3' : Bool),
            checkRem2High delta n3' rest (d0 * p2 ^ a2) (s0 * sigmaPE p2 a2) = true →
            checkRem2Linear delta n3' rest (d0 * p2 ^ a2) (s0 * sigmaPE p2 a2) 0 = true →
            Need3Ok n3' (sigmaPE p3 a3 * sigmaPE p4 a4) → False := by
          intro n3' hH hL hok'
          by_cases hhigh : 2 ≤ a3 ∨ 2 ≤ a4
          · exact checkRem2High_sound hdelta_pos rest (checkPrimeChain_tail hchain) hH hnext_hd hnext_nil
              hdef2 (by have := sigmaPE_pos p2 a2; nlinarith) hp3P hp3Odd (by omega) ha3 hp4P hp4Odd hp34 ha4
              hhigh (by rw [mul_assoc]; exact hbd) (by convert hdef3 using 1 <;> ring)
              h3_7 h3_11 h3_19 h4_7 h4_11 h4_19 hok' (by convert heq using 1 <;> ring)
          · have ha3_1 : a3 = 1 := by omega
            have ha4_1 : a4 = 1 := by omega
            subst ha3_1; subst ha4_1
            have hs3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
            have hs4 : sigmaPE p4 1 = p4 + 1 := by simp [sigmaPE]; ring
            simp only [hs3, hs4, pow_one] at hbd h3_7 h3_11 h3_19 hok' heq
            exact checkRem2Linear_sound (checkPrimeChain_tail hchain) hL hnext_hd hnext_nil (Nat.zero_le _)
              hdef2 (by have := sigmaPE_pos p2 a2; nlinarith) hp3P hp3Odd (by omega) hp34
              (by rw [mul_assoc]; exact hbd) h3_7 h3_11 h3_19 hok' (by convert heq using 1 <;> ring)
        by_cases hm3 : sigmaPE p2 a2 % 3 = 0
        · obtain ⟨_, _, hok'⟩ := hmul3.1 hm3
          exact hgo false (hpair.1 hm3).1 (hpair.1 hm3).2 hok'
        · exact hgo need3 (hpair.2 hm3).1 (hpair.2 hm3).2 (hmul3.2 hm3)
      · have hnext_hd : ∀ q ∈ rest.head?, q ≤ p2 := by
          intro q hq; cases rest with
          | nil => simp at hq
          | cons q0 rrest =>
            simp only [List.head?_cons, Option.mem_some_iff] at hq; subst hq
            exact checkPrimeChain_next hchain hp2P hp_le hpeq
        have hnext_nil : rest = [] → 4141 ≤ p2 := by
          intro hnil; subst hnil
          have hp4139 := checkPrimeChain_singleton hchain
          rcases hp2Odd with ⟨m, hm⟩; omega
        exact checkRem3_sound hdelta_pos rest (checkPrimeChain_tail hchain) hrec_chk hnext_hd hnext_nil
          hs0_def hs0_gt hp2P hp2Odd hp2_53 ha2 hp3P hp3Odd hp23 ha3 hp4P hp4Odd hp34 ha4
          hbd hdef2 hdef3 h2_7 h2_11 h2_19 h3_7 h3_11 h3_19 h4_7 h4_11 h4_19 hok3 heq

-- rem = 4 checker (walks p1 < 839 in primes53)
private def checkExpRem4 (delta : ℕ) (need3 : Bool) (p : ℕ) (rest : List ℕ) (d0 s0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pa, sp =>
    if BOUND ≤ d0 * pa * (p + 2) * (p + 4) * (p + 6) then true
    else
      let ok :=
        if bad71119 sp then true
        else if sp % 3 = 0 then
          if need3 && decide (sp % 9 ≠ 0) then checkRem3 delta false rest (d0 * pa) (s0 * sp)
          else true
        else checkRem3 delta need3 rest (d0 * pa) (s0 * sp)
      if !ok then false
      else checkExpRem4 delta need3 p rest d0 s0 fuel (pa * p) (sp + pa * p)

private lemma checkExpRem4_sound {delta : ℕ} {need3 : Bool} {p : ℕ} {rest : List ℕ} {d0 s0 : ℕ} (hp : 53 ≤ p) :
    ∀ (fuel e : ℕ),
      checkExpRem4 delta need3 p rest d0 s0 fuel (p ^ e) (sigmaPE p e) = true →
      ∀ a, e ≤ a → a < e + fuel → d0 * p ^ a * (p + 2) * (p + 4) * (p + 6) < BOUND →
        sigmaPE p a % 7 ≠ 0 → sigmaPE p a % 11 ≠ 0 → sigmaPE p a % 19 ≠ 0 →
        ∀ Srest, Need3Ok need3 (sigmaPE p a * Srest) →
        (sigmaPE p a % 3 = 0 → checkRem3 delta false rest (d0 * p ^ a) (s0 * sigmaPE p a) = true) ∧
        (sigmaPE p a % 3 ≠ 0 → checkRem3 delta need3 rest (d0 * p ^ a) (s0 * sigmaPE p a) = true)
  | 0, _, hchk, _, _, _, _, _, _, _, _, _ => by simp [checkExpRem4] at hchk
  | fuel + 1, e, hchk, a, hae, halt, hbd, h7, h11, h19, Srest, hok3 => by
      simp only [checkExpRem4] at hchk
      by_cases hstop : BOUND ≤ d0 * p ^ e * (p + 2) * (p + 4) * (p + 6)
      · have hle : d0 * p ^ e * (p + 2) * (p + 4) * (p + 6) ≤ d0 * p ^ a * (p + 2) * (p + 4) * (p + 6) :=
          Nat.mul_le_mul_right (p + 6) (Nat.mul_le_mul_right (p + 4) (Nat.mul_le_mul_right (p + 2)
            (Nat.mul_le_mul_left d0 (Nat.pow_le_pow_right (by omega) hae))))
        omega
      · simp only [hstop, ↓reduceIte] at hchk
        by_cases ha : a = e
        · subst ha
          have hok := fst_of_ite_not_false hchk
          have hb : bad71119 (sigmaPE p a) = false := bad71119_eq_false h7 h11 h19
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at hok
          have hmul3 := need3Ok_mul hok3
          refine ⟨fun h3 => ?_, fun h3 => ?_⟩
          · obtain ⟨hn3, h9, _⟩ := hmul3.1 h3
            have h9b : decide (sigmaPE p a % 9 ≠ 0) = true := decide_eq_true h9
            simpa only [h3, hn3, h9b, Bool.and_self, ↓reduceIte] using hok
          · simpa only [h3, ↓reduceIte] using hok
        · have hrec := snd_of_ite_not_false hchk
          have hnext : p ^ e * p = p ^ (e + 1) := by rw [pow_succ]
          rw [hnext] at hrec
          exact checkExpRem4_sound hp fuel (e + 1) hrec a (by omega) (by omega) hbd h7 h11 h19 Srest hok3

private def checkRem4 (delta : ℕ) (need3 : Bool) : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | p :: rest, d0, s0 =>
      if 839 ≤ p then true
      else if BOUND ≤ d0 * p * (p + 2) * (p + 4) * (p + 6) then true
      else if s0 * p * (p + 2) * (p + 4) * (p + 6) ≤ 2 * d0 * (p - 1) * (p + 1) * (p + 3) * (p + 5) then true
      else
        let ok := checkExpRem4 delta need3 p rest d0 s0 13 p (1 + p)
        if !ok then false
        else checkRem4 delta need3 rest d0 s0

private lemma checkRem4_sound {delta : ℕ} {need3 : Bool} (hdelta_pos : 0 < delta) :
    ∀ (ps : List ℕ) {d0 s0 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ},
      checkPrimeChain ps = true →
      checkRem4 delta need3 ps d0 s0 = true →
      (∀ p ∈ ps.head?, p ≤ p1) →
      (ps = [] → 4141 ≤ p1) →
      p1 < 839 →
      s0 < 2 * d0 → delta < s0 →
      p1.Prime → Odd p1 → 53 ≤ p1 → 1 ≤ a1 →
      p2.Prime → Odd p2 → p1 < p2 → 1 ≤ a2 →
      p3.Prime → Odd p3 → p2 < p3 → 1 ≤ a3 →
      p4.Prime → Odd p4 → p3 < p4 → 1 ≤ a4 →
      d0 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) < BOUND →
      s0 * sigmaPE p1 a1 < 2 * (d0 * p1 ^ a1) →
      s0 * (sigmaPE p1 a1 * sigmaPE p2 a2) < 2 * (d0 * (p1 ^ a1 * p2 ^ a2)) →
      s0 * (sigmaPE p1 a1 * (sigmaPE p2 a2 * sigmaPE p3 a3)) < 2 * (d0 * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3))) →
      sigmaPE p1 a1 % 7 ≠ 0 → sigmaPE p1 a1 % 11 ≠ 0 → sigmaPE p1 a1 % 19 ≠ 0 →
      sigmaPE p2 a2 % 7 ≠ 0 → sigmaPE p2 a2 % 11 ≠ 0 → sigmaPE p2 a2 % 19 ≠ 0 →
      sigmaPE p3 a3 % 7 ≠ 0 → sigmaPE p3 a3 % 11 ≠ 0 → sigmaPE p3 a3 % 19 ≠ 0 →
      sigmaPE p4 a4 % 7 ≠ 0 → sigmaPE p4 a4 % 11 ≠ 0 → sigmaPE p4 a4 % 19 ≠ 0 →
      Need3Ok need3 (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4))) →
      s0 * (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4))) =
        2 * (d0 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)))) + delta →
      False
  | [], _, _, p1, _, _, _, _, _, _, _, _, _, _, h4141, hp1_839, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
      have := h4141 rfl; omega
  | p :: rest, d0, s0, p1, a1, p2, a2, p3, a3, p4, a4, hchain, hchk, hhd, _, hp1_839,
      hs0_def, hs0_gt, hp1P, hp1Odd, hp1_53, ha1, hp2P, hp2Odd, hp12, ha2,
      hp3P, hp3Odd, hp23, ha3, hp4P, hp4Odd, hp34, ha4,
      hbd, hdef1, hdef2, hdef3, h1_7, h1_11, h1_19, h2_7, h2_11, h2_19,
      h3_7, h3_11, h3_19, h4_7, h4_11, h4_19, hok3, heq => by
      have hp_le : p ≤ p1 := hhd p rfl
      have hp2_ge : p1 + 2 ≤ p2 := by rcases hp1Odd with ⟨x, hx⟩; rcases hp2Odd with ⟨y, hy⟩; omega
      have hp3_ge : p2 + 2 ≤ p3 := by rcases hp2Odd with ⟨x, hx⟩; rcases hp3Odd with ⟨y, hy⟩; omega
      have hp4_ge : p3 + 2 ≤ p4 := by rcases hp3Odd with ⟨x, hx⟩; rcases hp4Odd with ⟨y, hy⟩; omega
      have hp_ge2 : 2 ≤ p := checkPrimeChain_head_ge2 hchain
      simp only [checkRem4] at hchk
      have hnot_839 : ¬ (839 ≤ p) := by omega
      have hnot_bd : ¬ (BOUND ≤ d0 * p * (p + 2) * (p + 4) * (p + 6)) := by
        have h1 : p * ((p + 2) * ((p + 4) * (p + 6))) ≤ p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) :=
          Nat.mul_le_mul (le_trans hp_le (Nat.le_self_pow (by omega) p1))
            (Nat.mul_le_mul (le_trans (by omega) (Nat.le_self_pow (by omega) p2))
              (Nat.mul_le_mul (le_trans (by omega) (Nat.le_self_pow (by omega) p3))
                (le_trans (by omega) (Nat.le_self_pow (by omega) p4))))
        have h2 : d0 * p * (p + 2) * (p + 4) * (p + 6) ≤ d0 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) := by
          calc d0 * p * (p + 2) * (p + 4) * (p + 6) = d0 * (p * ((p + 2) * ((p + 4) * (p + 6)))) := by ring
            _ ≤ d0 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) := Nat.mul_le_mul_left d0 h1
        omega
      have hnot_ab : ¬ (s0 * p * (p + 2) * (p + 4) * (p + 6) ≤ 2 * d0 * (p - 1) * (p + 1) * (p + 3) * (p + 5)) := fun hab_bad => by
        have hhab : 2 * (d0 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)))) <
            s0 * (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4))) := by omega
        exact abundancy_contradiction_4 (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) hp_ge2 hp_le hp2_ge hp3_ge hp4_ge hp1P hp2P hp3P hp4P hhab hab_bad
      simp only [hnot_839, hnot_bd, hnot_ab, ↓reduceIte] at hchk
      have hok := fst_of_ite_not_false hchk
      have hrec_chk := snd_of_ite_not_false hchk
      by_cases hpeq : p1 = p
      · subst hpeq
        have hd0_pos : 0 < d0 := by omega
        have ha1_lt14 : a1 < 14 := by
          by_contra hge14
          have h1 : 53 ^ 14 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_left hp1_53 14) (Nat.pow_le_pow_right hp1P.pos (by omega))
          have h2 : BOUND ≤ 53 ^ 14 := by decide +kernel
          have h3 : p1 ^ a1 ≤ d0 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) := by
            have hrest : 1 ≤ p2 ^ a2 * (p3 ^ a3 * p4 ^ a4) :=
              Nat.succ_le_of_lt (Nat.mul_pos (pow_pos hp2P.pos a2) (Nat.mul_pos (pow_pos hp3P.pos a3) (pow_pos hp4P.pos a4)))
            exact le_trans (Nat.le_mul_of_pos_right _ hrest) (Nat.le_mul_of_pos_left _ hd0_pos)
          omega
        have hbd_a1 : d0 * p1 ^ a1 * (p1 + 2) * (p1 + 4) * (p1 + 6) < BOUND := by
          have h1 : (p1 + 2) * ((p1 + 4) * (p1 + 6)) ≤ p2 ^ a2 * (p3 ^ a3 * p4 ^ a4) :=
            Nat.mul_le_mul (le_trans hp2_ge (Nat.le_self_pow (by omega) p2))
              (Nat.mul_le_mul (le_trans (by omega) (Nat.le_self_pow (by omega) p3))
                (le_trans (by omega) (Nat.le_self_pow (by omega) p4)))
          have h2 : d0 * p1 ^ a1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ d0 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) := by
            calc d0 * p1 ^ a1 * (p1 + 2) * (p1 + 4) * (p1 + 6) = d0 * (p1 ^ a1 * ((p1 + 2) * ((p1 + 4) * (p1 + 6)))) := by ring
              _ ≤ d0 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))) := Nat.mul_le_mul_left d0 (Nat.mul_le_mul_left _ h1)
          omega
        have hok' : checkExpRem4 delta need3 p1 rest d0 s0 13 (p1 ^ 1) (sigmaPE p1 1) = true := by
          simpa [sigmaPE, pow_one] using hok
        have hrem3_pair := checkExpRem4_sound hp1_53 13 1 hok' a1 ha1 (by omega) hbd_a1 h1_7 h1_11 h1_19
          (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4)) hok3
        have hnext_hd : ∀ q ∈ rest.head?, q ≤ p2 := by
          intro q hq; cases rest with
          | nil => simp at hq
          | cons q0 rrest =>
            simp only [List.head?_cons, Option.mem_some_iff] at hq; subst hq
            exact checkPrimeChain_next hchain hp2P (by omega) (by omega)
        have hnext_nil : rest = [] → 4141 ≤ p2 := by
          intro hnil; subst hnil
          have hp4139 := checkPrimeChain_singleton hchain
          omega
        have hmul3 := need3Ok_mul hok3
        by_cases hm3 : sigmaPE p1 a1 % 3 = 0
        · obtain ⟨_, _, hok'⟩ := hmul3.1 hm3
          exact checkRem3_sound hdelta_pos rest (checkPrimeChain_tail hchain) (hrem3_pair.1 hm3)
            hnext_hd hnext_nil hdef1 (by have := sigmaPE_pos p1 a1; nlinarith)
            hp2P hp2Odd (by omega) ha2 hp3P hp3Odd hp23 ha3 hp4P hp4Odd hp34 ha4
            (by rw [mul_assoc]; exact hbd) (by convert hdef2 using 1 <;> ring) (by convert hdef3 using 1 <;> ring)
            h2_7 h2_11 h2_19 h3_7 h3_11 h3_19 h4_7 h4_11 h4_19 hok' (by convert heq using 1 <;> ring)
        · exact checkRem3_sound hdelta_pos rest (checkPrimeChain_tail hchain) (hrem3_pair.2 hm3)
            hnext_hd hnext_nil hdef1 (by have := sigmaPE_pos p1 a1; nlinarith)
            hp2P hp2Odd (by omega) ha2 hp3P hp3Odd hp23 ha3 hp4P hp4Odd hp34 ha4
            (by rw [mul_assoc]; exact hbd) (by convert hdef2 using 1 <;> ring) (by convert hdef3 using 1 <;> ring)
            h2_7 h2_11 h2_19 h3_7 h3_11 h3_19 h4_7 h4_11 h4_19 (hmul3.2 hm3) (by convert heq using 1 <;> ring)
      · have hnext_hd : ∀ q ∈ rest.head?, q ≤ p1 := by
          intro q hq; cases rest with
          | nil => simp at hq
          | cons q0 rrest =>
            simp only [List.head?_cons, Option.mem_some_iff] at hq; subst hq
            exact checkPrimeChain_next hchain hp1P hp_le hpeq
        have hnext_nil : rest = [] → 4141 ≤ p1 := by
          intro hnil; subst hnil
          have hp4139 := checkPrimeChain_singleton hchain
          rcases hp1Odd with ⟨m, hm⟩; omega
        exact checkRem4_sound hdelta_pos rest (checkPrimeChain_tail hchain) hrec_chk hnext_hd hnext_nil hp1_839
          hs0_def hs0_gt hp1P hp1Odd hp1_53 ha1 hp2P hp2Odd hp12 ha2 hp3P hp3Odd hp23 ha3 hp4P hp4Odd hp34 ha4
          hbd hdef1 hdef2 hdef3 h1_7 h1_11 h1_19 h2_7 h2_11 h2_19 h3_7 h3_11 h3_19 h4_7 h4_11 h4_19 hok3 heq


/- ### Section 4: Base Seed, 320 Admissible Triples, Kernel Certificates & Main Theorem -/

private def seed7 : List ℕ := [1, 3, 7, 9, 11, 19, 21]
private def ev7 : List ℕ := [2, 6]

private lemma seed7_ok : checkInc seed7 = true ∧ checkSeed seed7 7 ev7 = true := by decide +kernel

private def baseM (e3 e11 e19 : ℕ) : ℕ := 3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19
private def baseS (e3 e11 e19 : ℕ) : ℕ := sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19

private def triplesA : List (ℕ × ℕ × ℕ) :=
  [(3, 1, 1), (3, 1, 2), (3, 1, 3), (3, 1, 4), (3, 1, 5), (3, 1, 6), (3, 1, 7), (3, 1, 8),
   (3, 2, 1), (3, 2, 2), (3, 2, 3), (3, 2, 4), (3, 2, 5), (3, 2, 6), (3, 2, 7), (3, 3, 1),
   (3, 3, 2), (3, 3, 3), (3, 3, 4), (3, 3, 5), (3, 3, 6), (3, 4, 1), (3, 4, 2), (3, 4, 3),
   (3, 4, 4), (3, 4, 5), (3, 5, 1), (3, 5, 2), (3, 5, 3), (3, 5, 4), (3, 5, 5), (3, 6, 1),
   (3, 6, 2), (3, 6, 3), (3, 6, 4), (3, 7, 1), (3, 7, 2), (3, 7, 3), (3, 8, 1), (3, 8, 2),
   (3, 9, 1), (4, 1, 1), (4, 1, 2), (4, 1, 3), (4, 1, 4), (4, 1, 5), (4, 1, 6), (4, 1, 7),
   (4, 2, 1), (4, 2, 2), (4, 2, 3), (4, 2, 4), (4, 2, 5), (4, 2, 6), (4, 2, 7), (4, 3, 1),
   (4, 3, 2), (4, 3, 3), (4, 3, 4), (4, 3, 5), (4, 3, 6), (4, 4, 1), (4, 4, 2), (4, 4, 3),
   (4, 4, 4), (4, 4, 5), (4, 5, 1), (4, 5, 2), (4, 5, 3), (4, 5, 4), (4, 6, 1), (4, 6, 2),
   (4, 6, 3), (4, 7, 1), (4, 7, 2), (4, 7, 3), (4, 8, 1), (4, 8, 2), (4, 9, 1), (5, 1, 1)]

private def triplesB : List (ℕ × ℕ × ℕ) :=
  [(5, 1, 2), (5, 1, 3), (5, 1, 4), (5, 1, 5), (5, 1, 6), (5, 1, 7), (5, 2, 1), (5, 2, 2),
   (5, 2, 3), (5, 2, 4), (5, 2, 5), (5, 2, 6), (5, 3, 1), (5, 3, 2), (5, 3, 3), (5, 3, 4),
   (5, 3, 5), (5, 4, 1), (5, 4, 2), (5, 4, 3), (5, 4, 4), (5, 4, 5), (5, 5, 1), (5, 5, 2),
   (5, 5, 3), (5, 5, 4), (5, 6, 1), (5, 6, 2), (5, 6, 3), (5, 7, 1), (5, 7, 2), (5, 8, 1),
   (5, 9, 1), (6, 1, 1), (6, 1, 2), (6, 1, 3), (6, 1, 4), (6, 1, 5), (6, 1, 6), (6, 1, 7),
   (6, 2, 1), (6, 2, 2), (6, 2, 3), (6, 2, 4), (6, 2, 5), (6, 2, 6), (6, 3, 1), (6, 3, 2),
   (6, 3, 3), (6, 3, 4), (6, 3, 5), (6, 4, 1), (6, 4, 2), (6, 4, 3), (6, 4, 4), (6, 5, 1),
   (6, 5, 2), (6, 5, 3), (6, 6, 1), (6, 6, 2), (6, 6, 3), (6, 7, 1), (6, 7, 2), (6, 8, 1),
   (7, 1, 1), (7, 1, 2), (7, 1, 3), (7, 1, 4), (7, 1, 5), (7, 1, 6), (7, 2, 1), (7, 2, 2),
   (7, 2, 3), (7, 2, 4), (7, 2, 5), (7, 3, 1), (7, 3, 2), (7, 3, 3), (7, 3, 4), (7, 3, 5)]

private def triplesC : List (ℕ × ℕ × ℕ) :=
  [(7, 4, 1), (7, 4, 2), (7, 4, 3), (7, 4, 4), (7, 5, 1), (7, 5, 2), (7, 5, 3), (7, 6, 1),
   (7, 6, 2), (7, 7, 1), (7, 8, 1), (8, 1, 1), (8, 1, 2), (8, 1, 3), (8, 1, 4), (8, 1, 5),
   (8, 1, 6), (8, 2, 1), (8, 2, 2), (8, 2, 3), (8, 2, 4), (8, 2, 5), (8, 3, 1), (8, 3, 2),
   (8, 3, 3), (8, 3, 4), (8, 4, 1), (8, 4, 2), (8, 4, 3), (8, 5, 1), (8, 5, 2), (8, 5, 3),
   (8, 6, 1), (8, 6, 2), (8, 7, 1), (9, 1, 1), (9, 1, 2), (9, 1, 3), (9, 1, 4), (9, 1, 5),
   (9, 1, 6), (9, 2, 1), (9, 2, 2), (9, 2, 3), (9, 2, 4), (9, 2, 5), (9, 3, 1), (9, 3, 2),
   (9, 3, 3), (9, 3, 4), (9, 4, 1), (9, 4, 2), (9, 4, 3), (9, 5, 1), (9, 5, 2), (9, 6, 1),
   (9, 7, 1), (10, 1, 1), (10, 1, 2), (10, 1, 3), (10, 1, 4), (10, 1, 5), (10, 2, 1), (10, 2, 2),
   (10, 2, 3), (10, 2, 4), (10, 3, 1), (10, 3, 2), (10, 3, 3), (10, 3, 4), (10, 4, 1), (10, 4, 2),
   (10, 4, 3), (10, 5, 1), (10, 5, 2), (10, 6, 1), (11, 1, 1), (11, 1, 2), (11, 1, 3), (11, 1, 4)]

private def triplesD : List (ℕ × ℕ × ℕ) :=
  [(11, 1, 5), (11, 2, 1), (11, 2, 2), (11, 2, 3), (11, 2, 4), (11, 3, 1), (11, 3, 2), (11, 3, 3),
   (11, 4, 1), (11, 4, 2), (11, 5, 1), (11, 5, 2), (11, 6, 1), (12, 1, 1), (12, 1, 2), (12, 1, 3),
   (12, 1, 4), (12, 2, 1), (12, 2, 2), (12, 2, 3), (12, 2, 4), (12, 3, 1), (12, 3, 2), (12, 3, 3),
   (12, 4, 1), (12, 4, 2), (12, 5, 1), (13, 1, 1), (13, 1, 2), (13, 1, 3), (13, 1, 4), (13, 2, 1),
   (13, 2, 2), (13, 2, 3), (13, 3, 1), (13, 3, 2), (13, 4, 1), (13, 4, 2), (13, 5, 1), (14, 1, 1),
   (14, 1, 2), (14, 1, 3), (14, 1, 4), (14, 2, 1), (14, 2, 2), (14, 2, 3), (14, 3, 1), (14, 3, 2),
   (14, 4, 1), (15, 1, 1), (15, 1, 2), (15, 1, 3), (15, 2, 1), (15, 2, 2), (15, 3, 1), (15, 3, 2),
   (15, 4, 1), (16, 1, 1), (16, 1, 2), (16, 1, 3), (16, 2, 1), (16, 2, 2), (16, 3, 1), (17, 1, 1),
   (17, 1, 2), (17, 1, 3), (17, 2, 1), (17, 2, 2), (17, 3, 1), (18, 1, 1), (18, 1, 2), (18, 2, 1),
   (18, 3, 1), (19, 1, 1), (19, 1, 2), (19, 2, 1), (20, 1, 1), (20, 2, 1), (21, 1, 1), (22, 1, 1)]

private def triples320 : List (ℕ × ℕ × ℕ) := triplesA ++ triplesB ++ triplesC ++ triplesD

private lemma checkBaseDivs_A :
    triplesA.all (fun t => checkBaseDivs seed7 7 [(3, t.1), (7, 1), (11, t.2.1), (19, t.2.2)]) = true := by
  decide +kernel

private lemma checkBaseDivs_B :
    triplesB.all (fun t => checkBaseDivs seed7 7 [(3, t.1), (7, 1), (11, t.2.1), (19, t.2.2)]) = true := by
  decide +kernel

private lemma checkBaseDivs_C :
    triplesC.all (fun t => checkBaseDivs seed7 7 [(3, t.1), (7, 1), (11, t.2.1), (19, t.2.2)]) = true := by
  decide +kernel

private lemma checkBaseDivs_D :
    triplesD.all (fun t => checkBaseDivs seed7 7 [(3, t.1), (7, 1), (11, t.2.1), (19, t.2.2)]) = true := by
  decide +kernel

private lemma checkBaseDivs_triples320 :
    triples320.all (fun t => checkBaseDivs seed7 7 [(3, t.1), (7, 1), (11, t.2.1), (19, t.2.2)]) = true := by
  simp only [triples320, List.all_append, checkBaseDivs_A, checkBaseDivs_B, checkBaseDivs_C, checkBaseDivs_D, Bool.and_self]

private lemma mem_triples320_of_bound {e3 e11 e19 : ℕ}
    (he3 : 3 ≤ e3) (he11 : 1 ≤ e11) (he19 : 1 ≤ e19)
    (hbd : baseM e3 e11 e19 * (53 * 59 * 61 * 67) < BOUND) :
    (e3, e11, e19) ∈ triples320 := by
  have he3_le : e3 ≤ 22 := by
    by_contra hgt
    have h1 : baseM 23 1 1 * (53 * 59 * 61 * 67) ≤ baseM e3 e11 e19 * (53 * 59 * 61 * 67) := by
      unfold baseM
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_right 7 (Nat.pow_le_pow_right (by decide) (by omega)))
          (Nat.le_self_pow (by omega) 11))
        (Nat.le_self_pow (by omega) 19))
    have h2 : BOUND ≤ baseM 23 1 1 * (53 * 59 * 61 * 67) := by decide +kernel
    omega
  have he11_le : e11 ≤ 9 := by
    by_contra hgt
    have h1 : baseM 3 10 1 * (53 * 59 * 61 * 67) ≤ baseM e3 e11 e19 * (53 * 59 * 61 * 67) := by
      unfold baseM
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_right 7 (Nat.pow_le_pow_right (by decide) he3))
          (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.le_self_pow (by omega) 19))
    have h2 : BOUND ≤ baseM 3 10 1 * (53 * 59 * 61 * 67) := by decide +kernel
    omega
  have he19_le : e19 ≤ 8 := by
    by_contra hgt
    have h1 : baseM 3 1 9 * (53 * 59 * 61 * 67) ≤ baseM e3 e11 e19 * (53 * 59 * 61 * 67) := by
      unfold baseM
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul_right 7 (Nat.pow_le_pow_right (by decide) he3))
          (Nat.le_self_pow (by omega) 11))
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : BOUND ≤ baseM 3 1 9 * (53 * 59 * 61 * 67) := by decide +kernel
    omega
  have hall : (List.range 20).all (fun i => (List.range 9).all (fun j => (List.range 8).all fun k =>
      decide (BOUND ≤ baseM (i + 3) (j + 1) (k + 1) * (53 * 59 * 61 * 67)) ||
      triples320.contains (i + 3, j + 1, k + 1))) = true := by decide +kernel
  have h1 := (List.all_eq_true.mp hall) (e3 - 3) (List.mem_range.mpr (by omega))
  have h2 := (List.all_eq_true.mp h1) (e11 - 1) (List.mem_range.mpr (by omega))
  have h3 := (List.all_eq_true.mp h2) (e19 - 1) (List.mem_range.mpr (by omega))
  rw [show e3 - 3 + 3 = e3 by omega, show e11 - 1 + 1 = e11 by omega, show e19 - 1 + 1 = e19 by omega] at h3
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h3
  rcases h3 with hge | hmem
  · omega
  · exact hmem

-- Surviving base lists & balanced kernel certificates
private def d2Triples : List (ℕ × ℕ × ℕ) :=
  [(3, 4, 1), (3, 4, 3), (3, 4, 4), (3, 6, 1), (3, 6, 3), (3, 6, 4), (6, 4, 1), (6, 4, 3),
   (6, 4, 4), (6, 6, 1), (6, 6, 3), (7, 4, 1), (7, 4, 3), (7, 4, 4), (7, 6, 1), (8, 4, 1),
   (8, 4, 3), (8, 6, 1), (10, 4, 1), (10, 4, 3), (10, 6, 1), (12, 4, 1), (13, 4, 1), (15, 4, 1)]

private def d6bRestTriples : List (ℕ × ℕ × ℕ) :=
  [(3, 4, 3), (3, 4, 4), (3, 6, 1), (3, 6, 3), (3, 6, 4), (6, 4, 1), (6, 4, 3), (6, 4, 4),
   (6, 6, 1), (6, 6, 3), (7, 4, 1), (7, 4, 3), (7, 4, 4), (7, 6, 1), (8, 4, 1), (8, 4, 3),
   (8, 6, 1), (10, 4, 1), (10, 4, 3), (10, 6, 1), (12, 4, 1), (13, 4, 1), (15, 4, 1)]

private def d6aC4Triples : List (ℕ × ℕ × ℕ) :=
  [(10, 1, 1), (3, 3, 1)]

private def d6aC5Triples : List (ℕ × ℕ × ℕ) :=
  [(6, 3, 1), (7, 3, 1), (8, 3, 1)]

private def d6aRestTriples : List (ℕ × ℕ × ℕ) :=
  [(3, 1, 1), (3, 1, 3), (3, 1, 4), (3, 1, 6), (3, 1, 7), (3, 3, 3), (3, 3, 4), (3, 3, 6),
   (3, 4, 2), (3, 6, 2), (3, 7, 1), (3, 7, 3), (3, 9, 1), (6, 1, 3), (6, 1, 4), (6, 1, 6),
   (6, 1, 7), (6, 3, 3), (6, 3, 4), (6, 4, 2), (6, 6, 2), (6, 7, 1), (7, 1, 3), (7, 1, 4),
   (7, 1, 6), (7, 3, 3), (7, 3, 4), (7, 4, 2), (7, 6, 2), (7, 7, 1), (8, 1, 3), (8, 1, 4),
   (8, 1, 6), (8, 3, 3), (8, 3, 4), (8, 4, 2), (8, 6, 2), (8, 7, 1), (10, 1, 3), (10, 1, 4),
   (10, 3, 1), (10, 3, 3), (10, 3, 4), (10, 4, 2), (12, 1, 1), (12, 1, 3), (12, 1, 4), (12, 3, 1),
   (12, 3, 3), (12, 4, 2), (13, 1, 1), (13, 1, 3), (13, 1, 4), (13, 3, 1), (13, 4, 2), (15, 1, 1),
   (15, 1, 3), (15, 3, 1), (16, 1, 1), (16, 1, 3), (16, 3, 1), (18, 1, 1), (18, 3, 1), (20, 1, 1),
   (21, 1, 1), (22, 1, 1)]

private lemma dfs_d2 :
    d2Triples.all (fun t => checkRem4 2 false primes53 (baseM t.1 t.2.1 t.2.2) (baseS t.1 t.2.1 t.2.2)) = true := by
  decide +kernel

private lemma dfs_d6b_341 :
    checkRem4 6 true primes53 (baseM 3 4 1) (baseS 3 4 1) = true := by decide +kernel

private lemma dfs_d6b_rest :
    d6bRestTriples.all (fun t => checkRem4 6 true primes53 (baseM t.1 t.2.1 t.2.2) (baseS t.1 t.2.1 t.2.2)) = true := by
  decide +kernel

private lemma dfs_d6a_711 :
    checkRem4 6 false primes53 (baseM 7 1 1) (baseS 7 1 1) = true := by decide +kernel

private lemma dfs_d6a_611 :
    checkRem4 6 false primes53 (baseM 6 1 1) (baseS 6 1 1) = true := by decide +kernel

private lemma dfs_d6a_811 :
    checkRem4 6 false primes53 (baseM 8 1 1) (baseS 8 1 1) = true := by decide +kernel

private lemma dfs_d6a_c4 :
    d6aC4Triples.all (fun t => checkRem4 6 false primes53 (baseM t.1 t.2.1 t.2.2) (baseS t.1 t.2.1 t.2.2)) = true := by
  decide +kernel

private lemma dfs_d6a_c5 :
    d6aC5Triples.all (fun t => checkRem4 6 false primes53 (baseM t.1 t.2.1 t.2.2) (baseS t.1 t.2.1 t.2.2)) = true := by
  decide +kernel

private lemma dfs_d6a_rest :
    d6aRestTriples.all (fun t => checkRem4 6 false primes53 (baseM t.1 t.2.1 t.2.2) (baseS t.1 t.2.1 t.2.2)) = true := by
  decide +kernel

private lemma base_ratio_bound (e3 e11 e19 : ℕ) :
    105 * baseS e3 e11 e19 < 209 * baseM e3 e11 e19 := by
  unfold baseS baseM
  have h3 := sigmaPE_lt_ratio (p := 3) (q := 3) (by decide) (le_refl 3) e3
  have h11 := sigmaPE_lt_ratio (p := 11) (q := 11) (by decide) (le_refl 11) e11
  have h19 := sigmaPE_lt_ratio (p := 19) (q := 19) (by decide) (le_refl 19) e19
  have h3_11 : 20 * (sigmaPE 3 e3 * sigmaPE 11 e11) < 33 * (3 ^ e3 * 11 ^ e11) := by
    calc 20 * (sigmaPE 3 e3 * sigmaPE 11 e11)
        = (2 * sigmaPE 3 e3) * (10 * sigmaPE 11 e11) := by ring
      _ < (3 * 3 ^ e3) * (10 * sigmaPE 11 e11) :=
          Nat.mul_lt_mul_of_pos_right h3 (Nat.mul_pos (by decide) (sigmaPE_pos 11 e11))
      _ < (3 * 3 ^ e3) * (11 * 11 ^ e11) :=
          Nat.mul_lt_mul_of_pos_left h11 (Nat.mul_pos (by decide) (pow_pos (by decide) e3))
      _ = 33 * (3 ^ e3 * 11 ^ e11) := by ring
  have hall : 360 * (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 19 e19) <
      627 * (3 ^ e3 * 11 ^ e11 * 19 ^ e19) := by
    calc 360 * (sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 19 e19)
        = (20 * (sigmaPE 3 e3 * sigmaPE 11 e11)) * (18 * sigmaPE 19 e19) := by ring
      _ < (33 * (3 ^ e3 * 11 ^ e11)) * (18 * sigmaPE 19 e19) :=
          Nat.mul_lt_mul_of_pos_right h3_11 (Nat.mul_pos (by decide) (sigmaPE_pos 19 e19))
      _ < (33 * (3 ^ e3 * 11 ^ e11)) * (19 * 19 ^ e19) :=
          Nat.mul_lt_mul_of_pos_left h19 (Nat.mul_pos (by decide) (Nat.mul_pos (pow_pos (by decide) e3) (pow_pos (by decide) e11)))
      _ = 627 * (3 ^ e3 * 11 ^ e11 * 19 ^ e19) := by ring
  have h1 : 24 * (105 * (sigmaPE 3 e3 * 8 * sigmaPE 11 e11 * sigmaPE 19 e19)) <
      24 * (209 * (3 ^ e3 * 7 * 11 ^ e11 * 19 ^ e19)) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hall (by decide : 0 < 56)
    linarith
  exact Nat.lt_of_mul_lt_mul_left h1

private theorem r1_h4_r1_h2_main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro xs ys ⟨hslots, hfold, hlen4⟩ ⟨hP_all, hpw⟩
  dsimp only
  intro hnB hweird hdef
  -- Unpack xs = [(3, e3), (7, 1), (11, e11), (19, e19)]
  rcases hslots with _ | ⟨hs3, hslots⟩
  rcases hslots with _ | ⟨hs7, hslots⟩
  rcases hslots with _ | ⟨hs11, hslots⟩
  rcases hslots with _ | ⟨hs19, hslots⟩
  rcases hslots with _ | _
  rename_i x3 x7 x11 x19
  rcases x3 with ⟨p3b, e3⟩; rcases x7 with ⟨p7b, e7⟩; rcases x11 with ⟨p11b, e11⟩; rcases x19 with ⟨p19b, e19⟩
  dsimp only at hs3 hs7 hs11 hs19
  rcases hs3 with ⟨_, rfl, he3, _⟩
  rcases hs7 with ⟨_, rfl, he7_ge, he7_eq⟩
  rcases hs11 with ⟨_, rfl, he11, _⟩
  rcases hs19 with ⟨_, rfl, he19, _⟩
  have he7 : e7 = 1 := (he7_eq rfl).symm
  subst he7
  -- Unpack ys = [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen4
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen4
  rcases ys with _ | ⟨y3, ys⟩; · simp at hlen4
  rcases ys with _ | ⟨y4, ys⟩; · simp at hlen4
  rcases ys with _ | ⟨_, _⟩
  swap; · simp at hlen4
  clear hlen4
  rcases y1 with ⟨p1, a1⟩; rcases y2 with ⟨p2, a2⟩; rcases y3 with ⟨p3, a3⟩; rcases y4 with ⟨p4, a4⟩
  dsimp only [List.foldr] at hfold
  rcases hfold with ⟨hp1_53, _, hp1P, hp1Odd, ha1, hp2_ge, _, hp2P, hp2Odd, ha2,
    hp3_ge, _, hp3P, hp3Odd, ha3, hp4_ge, _, hp4P, hp4Odd, ha4, _⟩
  set base : List (ℕ × ℕ) := [(3, e3), (7, 1), (11, e11), (19, e19)]
  set tail : List (ℕ × ℕ) := [(p1, a1), (p2, a2), (p3, a3), (p4, a4)]
  set n := ((base ++ tail).map fun (p, e) => p ^ e).prod
  have hpw_ne : (base ++ tail).Pairwise (fun x y => x.1 ≠ y.1) := hpw.imp (fun hlt => Nat.ne_of_lt hlt)
  have hM_eq : (base.map fun x => x.1 ^ x.2).prod = baseM e3 e11 e19 := by
    simp only [base, baseM, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]
    ring
  have hsM_eq : (base.map fun x => sigmaPE x.1 x.2).prod = baseS e3 e11 e19 := by
    simp only [base, baseS, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have h8 : sigmaPE 7 1 = 8 := by decide
    rw [h8]; ring
  set P := p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))
  set S := sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4))
  have hn_eq : n = baseM e3 e11 e19 * P := by
    simp only [n, tail, P, List.map_append, List.prod_append, hM_eq, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
  have hsig_n : ∑ m ∈ n.divisors, m = baseS e3 e11 e19 * S := by
    have h1 := sum_divisors_pair_list (base ++ tail) hP_all hpw_ne
    have hprod_eq : ((base ++ tail).map fun x : ℕ × ℕ => x.1 ^ x.2).prod = n := rfl
    rw [hprod_eq, List.map_append, List.prod_append, hsM_eq] at h1
    simpa only [tail, S, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using h1
  have hodd_base : Odd (baseM e3 e11 e19) := by
    unfold baseM
    exact (((Odd.pow ⟨1, by decide⟩).mul ⟨3, by decide⟩).mul (Odd.pow ⟨5, by decide⟩)).mul (Odd.pow ⟨9, by decide⟩)
  have hn_odd : Odd n := by
    rw [hn_eq]
    exact hodd_base.mul (hp1Odd.pow.mul (hp2Odd.pow.mul (hp3Odd.pow.mul hp4Odd.pow)))
  have hn_pos : 0 < n := hn_odd.pos
  have hdiv_split : ∑ m ∈ n.divisors, m = (∑ m ∈ n.properDivisors, m) + n := by
    rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; exact add_comm _ _
  have hab_n : 2 * n < ∑ m ∈ n.divisors, m := by
    have hAb : n < ∑ m ∈ n.properDivisors, m := hweird.1; omega
  have hnot_pp : ¬ ∃ B ⊆ n.properDivisors, ∑ m ∈ B, m = n := fun ⟨B, hBs, hBe⟩ => hweird.2 ⟨hn_pos, B, hBs, hBe⟩
  -- 1. Abundancy cap: p1 < 839
  have hp1_lt839 : p1 < 839 := by
    by_contra hge
    have hp1_839 : 839 ≤ p1 := by omega
    have hbr := base_ratio_bound e3 e11 e19
    have hhab' : 2 * (baseM e3 e11 e19 * P) < baseS e3 e11 e19 * S := by rw [← hn_eq, ← hsig_n]; exact hab_n
    have h4bad : baseS e3 e11 e19 * 839 * 841 * 843 * 845 ≤
        2 * baseM e3 e11 e19 * 838 * 840 * 842 * 844 := by
      have hnum : 209 * 839 * 841 * 843 * 845 ≤ 2 * 105 * 838 * 840 * 842 * 844 := by decide +kernel
      have h1 : 105 * (baseS e3 e11 e19 * 839 * 841 * 843 * 845) ≤
          105 * (2 * baseM e3 e11 e19 * 838 * 840 * 842 * 844) := by
        calc 105 * (baseS e3 e11 e19 * 839 * 841 * 843 * 845)
            = (105 * baseS e3 e11 e19) * (839 * 841 * 843 * 845) := by ring
          _ ≤ (209 * baseM e3 e11 e19) * (839 * 841 * 843 * 845) := Nat.mul_le_mul_right _ (Nat.le_of_lt hbr)
          _ = baseM e3 e11 e19 * (209 * 839 * 841 * 843 * 845) := by ring
          _ ≤ baseM e3 e11 e19 * (2 * 105 * 838 * 840 * 842 * 844) := Nat.mul_le_mul_left _ hnum
          _ = 105 * (2 * baseM e3 e11 e19 * 838 * 840 * 842 * 844) := by ring
      exact Nat.le_of_mul_le_mul_left h1 (by decide)
    exact abundancy_contradiction_4 (P := 839) (by decide) hp1_839 hp2_ge hp3_ge hp4_ge hp1P hp2P hp3P hp4P hhab' h4bad
  -- 2. Base triple membership & coverage on d3 = baseM * p1^a1 * p2^a2 * p3^a3
  have hP_ge_min : 53 * 59 * 61 * 67 ≤ P := by
    have hlen_tail : tail.length = 4 := rfl
    have hstep := prime_step_list (ps := primes53) (ys := tail) checkPrimeChain_primes53
      (by rw [hlen_tail]; exact primes53_len_ge4)
      (fun y hy => by
        simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> exact ⟨‹_›, by omega⟩)
      (by
        simp only [tail, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun _ h => by cases h⟩
        · rcases hx with rfl | rfl | rfl <;> dsimp only <;> omega
        · rcases hx with rfl | rfl <;> dsimp only <;> omega
        · rcases hx with rfl; dsimp only; omega)
      (fun p hp y hy => by
        rw [primes53_head] at hp; simp only [Option.mem_some_iff] at hp; subst hp
        simp only [tail, List.head?_cons, Option.mem_some_iff] at hy; subst hy; exact hp1_53)
    have htk : (primes53.take tail.length).prod = 53 * 59 * 61 * 67 := by rw [hlen_tail]; exact primes53_take4_prod
    rw [htk] at hstep
    simpa only [tail, P, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using hstep
  have hmem320 : (e3, e11, e19) ∈ triples320 := mem_triples320_of_bound he3 he11 he19 (by
    rw [hn_eq] at hnB; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hP_ge_min) hnB)
  have hdiv_chk : checkBaseDivs seed7 7 base = true :=
    (List.all_eq_true.mp checkBaseDivs_triples320) (e3, e11, e19) hmem320
  have hsd := checkSeed_sound seed7_ok.1 seed7_ok.2
  obtain ⟨A0, hseedSub, hA0dvd, hA0cov, hA0_37, hA0_rat⟩ := checkBaseDivs_sound hsd.1 hsd.2.1 hsd.2.2.1 hdiv_chk
  rw [hM_eq] at hA0dvd hA0_rat
  have hM_ge : 39501 ≤ baseM e3 e11 e19 := by
    rw [show (39501 : ℕ) = 3 ^ 3 * 7 * 11 * 19 by decide]; unfold baseM
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right 7 (Nat.pow_le_pow_right (by decide) he3))
      (Nat.le_self_pow (by omega) 11)) (Nat.le_self_pow (by omega) 19)
  have hcop_base : ∀ q, q.Prime → 53 ≤ q → Nat.Coprime (baseM e3 e11 e19) q := by
    intro q hqP hq53; unfold baseM
    exact (((Nat.Coprime.pow_left e3 ((Nat.coprime_primes (by decide) hqP).mpr (by omega))).mul_left
      ((Nat.coprime_primes (by decide) hqP).mpr (by omega))).mul_left
      (Nat.Coprime.pow_left e11 ((Nat.coprime_primes (by decide) hqP).mpr (by omega)))).mul_left
      (Nat.Coprime.pow_left e19 ((Nat.coprime_primes (by decide) hqP).mpr (by omega)))
  -- Lift coverage across p1, p2, p3 explicitly (3 steps)
  have hmp1 := mulPowSet_props (fun a ha => (hA0dvd a ha).1) (fun a ha => (hA0dvd a ha).2)
    (hcop_base p1 hp1P hp1_53) hp1P hA0cov (by omega) (by omega) a1
  set d1 := baseM e3 e11 e19 * p1 ^ a1
  set A1 := mulPowSet A0 p1 a1
  have hd1_ge : 2093553 ≤ d1 := by
    calc 2093553 = 39501 * 53 := by decide
      _ ≤ baseM e3 e11 e19 * p1 ^ a1 := Nat.mul_le_mul hM_ge (le_trans hp1_53 (Nat.le_self_pow (by omega) p1))
  have hA1_37 : 37000 ≤ ∑ x ∈ A1, x := by
    rw [hmp1.2.1]; exact le_trans hA0_37 (Nat.le_mul_of_pos_right _ (sigmaPE_pos p1 a1))
  have hA1_rat : 3 * d1 ≤ 4 * ∑ x ∈ A1, x := by
    rw [hmp1.2.1]
    calc 3 * (baseM e3 e11 e19 * p1 ^ a1) = (3 * baseM e3 e11 e19) * p1 ^ a1 := by ring
      _ ≤ (4 * ∑ a ∈ A0, a) * p1 ^ a1 := Nat.mul_le_mul_right _ hA0_rat
      _ ≤ (4 * ∑ a ∈ A0, a) * sigmaPE p1 a1 := Nat.mul_le_mul_left _ (sigmaPE_ge_pow p1 a1)
      _ = 4 * ((∑ a ∈ A0, a) * sigmaPE p1 a1) := by ring
  have hp2_cap : p2 ≤ 78169 := by
    by_contra hgt
    have h1 : 78170 ^ 3 ≤ p2 ^ a2 * (p3 ^ a3 * p4 ^ a4) := by
      have hp2' : 78170 ≤ p2 ^ a2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
      have hp3' : 78170 ≤ p3 ^ a3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
      have hp4' : 78170 ≤ p4 ^ a4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
      calc 78170 ^ 3 = 78170 * (78170 * 78170) := by ring
        _ ≤ p2 ^ a2 * (p3 ^ a3 * p4 ^ a4) := Nat.mul_le_mul hp2' (Nat.mul_le_mul hp3' hp4')
    have h2 : 2093553 * 78170 ^ 3 ≤ n := by
      rw [hn_eq]; change 2093553 * 78170 ^ 3 ≤ baseM e3 e11 e19 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)))
      rw [← mul_assoc]; exact Nat.mul_le_mul hd1_ge h1
    have h3 : BOUND ≤ 2093553 * 78170 ^ 3 := by decide +kernel
    omega
  have hcop_d1_p2 : Nat.Coprime d1 p2 :=
    (hcop_base p2 hp2P (by omega)).mul_left (Nat.Coprime.pow_left a1 ((Nat.coprime_primes hp1P hp2P).mpr (by omega)))
  have hmp2 := mulPowSet_props (fun a ha => (hmp1.1 a ha).1) (fun a ha => (hmp1.1 a ha).2)
    hcop_d1_p2 hp2P hmp1.2.2 (by omega) (by omega) a2
  set d2 := d1 * p2 ^ a2
  set A2 := mulPowSet A1 p2 a2
  have hd2_ge : 110958309 ≤ d2 := by
    calc 110958309 = 2093553 * 53 := by decide
      _ ≤ d1 * p2 ^ a2 := Nat.mul_le_mul hd1_ge (le_trans (by omega) (Nat.le_self_pow (by omega) p2))
  have hA2_37 : 37000 ≤ ∑ x ∈ A2, x := by
    rw [hmp2.2.1]; exact le_trans hA1_37 (Nat.le_mul_of_pos_right _ (sigmaPE_pos p2 a2))
  have hA2_rat : 3 * d2 ≤ 4 * ∑ x ∈ A2, x := by
    rw [hmp2.2.1]
    calc 3 * (d1 * p2 ^ a2) = (3 * d1) * p2 ^ a2 := by ring
      _ ≤ (4 * ∑ a ∈ A1, a) * p2 ^ a2 := Nat.mul_le_mul_right _ hA1_rat
      _ ≤ (4 * ∑ a ∈ A1, a) * sigmaPE p2 a2 := Nat.mul_le_mul_left _ (sigmaPE_ge_pow p2 a2)
      _ = 4 * ((∑ a ∈ A1, a) * sigmaPE p2 a2) := by ring
  have hp3_cap : p3 ≤ 3002064 := by
    by_contra hgt
    have h1 : 3002065 ^ 2 ≤ p3 ^ a3 * p4 ^ a4 := by
      have hp3' : 3002065 ≤ p3 ^ a3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
      have hp4' : 3002065 ≤ p4 ^ a4 := le_trans (by omega) (Nat.le_self_pow (by omega) p4)
      calc 3002065 ^ 2 = 3002065 * 3002065 := by ring
        _ ≤ p3 ^ a3 * p4 ^ a4 := Nat.mul_le_mul hp3' hp4'
    have h2 : 110958309 * 3002065 ^ 2 ≤ n := by
      have : n = d2 * (p3 ^ a3 * p4 ^ a4) := by rw [hn_eq]; simp only [d2, d1, P]; ring
      rw [this]; exact Nat.mul_le_mul hd2_ge h1
    have h3 : BOUND ≤ 110958309 * 3002065 ^ 2 := by decide +kernel
    omega
  have hcop_d2_p3 : Nat.Coprime d2 p3 :=
    ((hcop_base p3 hp3P (by omega)).mul_left (Nat.Coprime.pow_left a1 ((Nat.coprime_primes hp1P hp3P).mpr (by omega)))).mul_left
      (Nat.Coprime.pow_left a2 ((Nat.coprime_primes hp2P hp3P).mpr (by omega)))
  have hmp3 := mulPowSet_props (fun a ha => (hmp2.1 a ha).1) (fun a ha => (hmp2.1 a ha).2)
    hcop_d2_p3 hp3P hmp2.2.2 (by omega) (by omega) a3
  set d3 := d2 * p3 ^ a3
  set A3 := mulPowSet A2 p3 a3
  have hd3_ge : 5880790377 ≤ d3 := by
    calc 5880790377 = 110958309 * 53 := by decide
      _ ≤ d2 * p3 ^ a3 := Nat.mul_le_mul hd2_ge (le_trans (by omega) (Nat.le_self_pow (by omega) p3))
  have hA3_37 : 37000 ≤ ∑ x ∈ A3, x := by
    rw [hmp3.2.1]; exact le_trans hA2_37 (Nat.le_mul_of_pos_right _ (sigmaPE_pos p3 a3))
  have hA3_rat : 3 * d3 ≤ 4 * ∑ x ∈ A3, x := by
    rw [hmp3.2.1]
    calc 3 * (d2 * p3 ^ a3) = (3 * d2) * p3 ^ a3 := by ring
      _ ≤ (4 * ∑ a ∈ A2, a) * p3 ^ a3 := Nat.mul_le_mul_right _ hA2_rat
      _ ≤ (4 * ∑ a ∈ A2, a) * sigmaPE p3 a3 := Nat.mul_le_mul_left _ (sigmaPE_ge_pow p3 a3)
      _ = 4 * ((∑ a ∈ A2, a) * sigmaPE p3 a3) := by ring
  have hd3_odd : Odd d3 := ((hodd_base.mul hp1Odd.pow).mul hp2Odd.pow).mul hp3Odd.pow
  have hd3_pos : 0 < d3 := hd3_odd.pos
  have hA3_sub : A3 ⊆ d3.properDivisors := fun x hx => Nat.mem_properDivisors.mpr (hmp3.1 x hx)
  have h3r_d3 : ∀ r ∈ d3.properDivisors, 3 * r ≤ d3 := by
    intro r hr; rw [Nat.mem_properDivisors] at hr; rcases hr.1 with ⟨q, hq⟩
    have hq3 : 3 ≤ q := by
      by_contra hlt; have : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simp at hq; omega
      · rw [mul_one] at hq; exact Nat.lt_irrefl r (hq ▸ hr.2)
      · obtain ⟨k, hk⟩ := hd3_odd; omega
    calc 3 * r = r * 3 := by ring
      _ ≤ r * q := Nat.mul_le_mul_left r hq3
      _ = d3 := hq.symm
  have hcov_d3 : Covered d3.properDivisors 7 3 :=
    covered_add_rest hA3_sub hmp3.2.2 (by omega) h3r_d3 hA3_rat (by omega)
  have hA3_le_S3 : ∑ x ∈ A3, x ≤ ∑ x ∈ d3.properDivisors, x := Finset.sum_le_sum_of_subset hA3_sub
  -- Deficiencies of proper divisors d0, d1, d2, d3
  have hM_pos : 0 < baseM e3 e11 e19 := by unfold baseM; positivity
  have hsig_base : ∑ m ∈ (baseM e3 e11 e19).divisors, m = baseS e3 e11 e19 := by
    rw [← hM_eq, ← hsM_eq]
    exact sum_divisors_pair_list base (fun x hx => hP_all x (List.mem_append_left _ hx))
      (List.pairwise_append.mp hpw_ne).1
  have hcop_d3_p4 : Nat.Coprime d3 p4 :=
    (((hcop_base p4 hp4P (by omega)).mul_left (Nat.Coprime.pow_left a1 ((Nat.coprime_primes hp1P hp4P).mpr (by omega)))).mul_left
      (Nat.Coprime.pow_left a2 ((Nat.coprime_primes hp2P hp4P).mpr (by omega)))).mul_left
      (Nat.Coprime.pow_left a3 ((Nat.coprime_primes hp3P hp4P).mpr (by omega)))
  have hn_eq_d3 : n = d3 * p4 ^ a4 := by rw [hn_eq]; simp only [d3, d2, d1, P]; ring
  have hsig_d1 : ∑ m ∈ d1.divisors, m = baseS e3 e11 e19 * sigmaPE p1 a1 := by
    rw [Nat.Coprime.sum_divisors_mul ((hcop_base p1 hp1P hp1_53).pow_right a1), hsig_base, sum_divisors_prime_pow_eq_sigmaPE hp1P]
  have hsig_d2 : ∑ m ∈ d2.divisors, m = baseS e3 e11 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    rw [Nat.Coprime.sum_divisors_mul (hcop_d1_p2.pow_right a2), hsig_d1, sum_divisors_prime_pow_eq_sigmaPE hp2P]
  have hsig_d3 : ∑ m ∈ d3.divisors, m = baseS e3 e11 e19 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [Nat.Coprime.sum_divisors_mul (hcop_d2_p3.pow_right a3), hsig_d2, sum_divisors_prime_pow_eq_sigmaPE hp3P]
  have hdef_d0 : baseS e3 e11 e19 < 2 * baseM e3 e11 e19 := by
    rw [← hsig_base]
    exact sum_divisors_lt_two_mul_of_deficient hM_pos (hdef _ (Nat.mem_properDivisors.mpr
      ⟨⟨P, hn_eq⟩, by rw [hn_eq]; exact lt_mul_of_one_lt_right hM_pos (lt_of_lt_of_le (by decide) hP_ge_min)⟩))
  have hdef_d1 : baseS e3 e11 e19 * sigmaPE p1 a1 < 2 * d1 := by
    rw [← hsig_d1]
    have hrest_gt1 : 1 < p2 ^ a2 * (p3 ^ a3 * p4 ^ a4) := by
      have h1 : 53 ≤ p2 ^ a2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
      have h2 : 1 ≤ p3 ^ a3 * p4 ^ a4 := Nat.succ_le_of_lt (Nat.mul_pos (pow_pos hp3P.pos a3) (pow_pos hp4P.pos a4))
      exact lt_of_lt_of_le (by decide : 1 < 53) (le_trans h1 (Nat.le_mul_of_pos_right _ h2))
    exact sum_divisors_lt_two_mul_of_deficient (by omega) (hdef _ (Nat.mem_properDivisors.mpr
      ⟨⟨p2 ^ a2 * (p3 ^ a3 * p4 ^ a4), by rw [hn_eq]; simp only [d1, P]; ring⟩,
       by rw [show n = d1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4)) by rw [hn_eq]; simp only [d1, P]; ring]
          exact lt_mul_of_one_lt_right (by omega) hrest_gt1⟩))
  have hdef_d2 : baseS e3 e11 e19 * (sigmaPE p1 a1 * sigmaPE p2 a2) < 2 * (baseM e3 e11 e19 * (p1 ^ a1 * p2 ^ a2)) := by
    have h1 : ∑ m ∈ d2.divisors, m < 2 * d2 := by
      have hrest_gt1 : 1 < p3 ^ a3 * p4 ^ a4 := by
        have h1 : 53 ≤ p3 ^ a3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
        have h2 : 1 ≤ p4 ^ a4 := Nat.succ_le_of_lt (pow_pos hp4P.pos a4)
        exact lt_of_lt_of_le (by decide : 1 < 53) (le_trans h1 (Nat.le_mul_of_pos_right _ h2))
      exact sum_divisors_lt_two_mul_of_deficient (by omega) (hdef _ (Nat.mem_properDivisors.mpr
        ⟨⟨p3 ^ a3 * p4 ^ a4, by rw [hn_eq]; simp only [d2, d1, P]; ring⟩,
         by rw [show n = d2 * (p3 ^ a3 * p4 ^ a4) by rw [hn_eq]; simp only [d2, d1, P]; ring]
            exact lt_mul_of_one_lt_right (by omega) hrest_gt1⟩))
    rw [hsig_d2] at h1; simp only [d2, d1] at h1; linarith
  have hdef_d3_prop : ∑ x ∈ d3.properDivisors, x < d3 := by
    have h1 : 1 < p4 ^ a4 := lt_of_lt_of_le (by omega : 1 < p4) (Nat.le_self_pow (by omega) p4)
    have h2 : d3 ∈ n.properDivisors := Nat.mem_properDivisors.mpr
      ⟨⟨p4 ^ a4, hn_eq_d3⟩, by rw [hn_eq_d3]; exact lt_mul_of_one_lt_right hd3_pos h1⟩
    exact hdef d3 h2
  have hdef_d3 : baseS e3 e11 e19 * (sigmaPE p1 a1 * (sigmaPE p2 a2 * sigmaPE p3 a3)) <
      2 * (baseM e3 e11 e19 * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3))) := by
    have h1 : ∑ m ∈ d3.divisors, m < 2 * d3 := by
      have hsplit : ∑ m ∈ d3.divisors, m = (∑ m ∈ d3.properDivisors, m) + d3 := by
        rw [← Nat.insert_self_properDivisors hd3_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; exact add_comm _ _
      omega
    rw [hsig_d3] at h1; simp only [d3, d2, d1] at h1; linarith
  -- 3. Force Δ ∈ {2, 6}
  have h8_dvd_sM : 8 ∣ baseS e3 e11 e19 := by
    unfold baseS; exact ⟨sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 19 e19, by ring⟩
  have heven_sig3 : Even (∑ m ∈ d3.divisors, m) := by
    rw [hsig_d3]
    obtain ⟨k, hk⟩ := dvd_trans (by decide : 2 ∣ 8) h8_dvd_sM
    exact ⟨k * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3, by rw [hk]; ring⟩
  set Δ := (∑ m ∈ n.divisors, m) - 2 * n
  have hΔ_le6 : Δ ≤ 6 := by
    have hsig_n' : ∑ m ∈ (d3 * p4 ^ a4).divisors, m = (∑ m ∈ d3.divisors, m) * sigmaPE p4 a4 := by
      rw [← hn_eq_d3, hsig_n, hsig_d3]; simp only [S]; ring
    have := delta_le6_of_last_prime hd3_ge hd3_odd hp4P (by omega) hp4Odd ha4 hcop_d3_p4
      (hn_eq_d3 ▸ hnB) hcov_d3 (le_trans hA3_37 hA3_le_S3) (by omega) hdef_d3_prop heven_sig3
      hsig_n' (hn_eq_d3 ▸ hab_n) (hn_eq_d3 ▸ hnot_pp)
    rwa [← hn_eq_d3] at this
  have hseed_sub_n : seed7.toFinset ⊆ n.properDivisors := by
    intro x hx; have h1 := hA0dvd x (hseedSub hx)
    have hM_dvd : baseM e3 e11 e19 ∣ n := ⟨P, hn_eq⟩
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans h1.1 hM_dvd, lt_of_lt_of_le h1.2 (Nat.le_of_dvd hn_pos hM_dvd)⟩
  have hΔ_not_seed : ¬ ∃ B ⊆ seed7.toFinset, ∑ x ∈ B, x = Δ := by
    intro ⟨B, hBs, hBe⟩
    have hBn := Finset.Subset.trans hBs hseed_sub_n
    have hsdiff := Finset.sum_sdiff (f := fun x => x) hBn
    exact hnot_pp ⟨n.properDivisors \ B, Finset.sdiff_subset, by omega⟩
  have h8_sig : 8 ∣ ∑ m ∈ n.divisors, m := dvd_trans h8_dvd_sM ⟨S, hsig_n⟩
  have hΔ_even : Even Δ := by
    obtain ⟨k, hk⟩ := dvd_trans (by decide : 2 ∣ 8) h8_sig
    exact ⟨k - n, by omega⟩
  have hΔ_mem : Δ ∈ ev7 := hsd.2.2.2 Δ (by omega) hΔ_le6 hΔ_even hΔ_not_seed
  -- Common divisibility constraints: 7, 11, 19 ∤ σ(n) (for both Δ = 2 and Δ = 6)
  have hndvd_7_11_19 : ¬ (7 ∣ ∑ m ∈ n.divisors, m) ∧ ¬ (11 ∣ ∑ m ∈ n.divisors, m) ∧ ¬ (19 ∣ ∑ m ∈ n.divisors, m) := by
    have hΔ_pos : 1 ≤ Δ := by omega
    refine ⟨fun h7s => ?_, fun h11s => ?_, fun h19s => ?_⟩
    · have h7n : 7 ∣ 2 * n := by rw [hn_eq]; unfold baseM; exact ⟨2 * 3 ^ e3 * 11 ^ e11 * 19 ^ e19 * P, by ring⟩
      have h7d : 7 ∣ Δ := Nat.dvd_sub h7s h7n
      have := Nat.le_of_dvd hΔ_pos h7d; omega
    · have h11p : 11 ∣ 11 ^ e11 := dvd_pow_self 11 (by omega)
      have h11n : 11 ∣ 2 * n := dvd_mul_of_dvd_right (by rw [hn_eq]; unfold baseM; exact dvd_trans h11p ⟨3 ^ e3 * 7 * 19 ^ e19 * P, by ring⟩) 2
      have h11d : 11 ∣ Δ := Nat.dvd_sub h11s h11n
      have := Nat.le_of_dvd hΔ_pos h11d; omega
    · have h19p : 19 ∣ 19 ^ e19 := dvd_pow_self 19 (by omega)
      have h19n : 19 ∣ 2 * n := dvd_mul_of_dvd_right (by rw [hn_eq]; unfold baseM; exact dvd_trans h19p ⟨3 ^ e3 * 7 * 11 ^ e11 * P, by ring⟩) 2
      have h19d : 19 ∣ Δ := Nat.dvd_sub h19s h19n
      have := Nat.le_of_dvd hΔ_pos h19d; omega
  have hfactor_ndvd : ∀ f, f ∣ ∑ m ∈ n.divisors, m → f % 7 ≠ 0 ∧ f % 11 ≠ 0 ∧ f % 19 ≠ 0 := fun f hf =>
    ⟨fun h => hndvd_7_11_19.1 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf),
     fun h => hndvd_7_11_19.2.1 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf),
     fun h => hndvd_7_11_19.2.2 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)⟩
  have hM_f := hfactor_ndvd (baseS e3 e11 e19) ⟨S, hsig_n⟩
  have h1_f := hfactor_ndvd (sigmaPE p1 a1) ⟨baseS e3 e11 e19 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4)), by rw [hsig_n]; simp only [S]; ring⟩
  have h2_f := hfactor_ndvd (sigmaPE p2 a2) ⟨baseS e3 e11 e19 * (sigmaPE p1 a1 * (sigmaPE p3 a3 * sigmaPE p4 a4)), by rw [hsig_n]; simp only [S]; ring⟩
  have h3_f := hfactor_ndvd (sigmaPE p3 a3) ⟨baseS e3 e11 e19 * (sigmaPE p1 a1 * (sigmaPE p2 a2 * sigmaPE p4 a4)), by rw [hsig_n]; simp only [S]; ring⟩
  have h4_f := hfactor_ndvd (sigmaPE p4 a4) ⟨baseS e3 e11 e19 * (sigmaPE p1 a1 * (sigmaPE p2 a2 * sigmaPE p3 a3)), by rw [hsig_n]; simp only [S]; ring⟩
  have hsM_gt6 : 6 < baseS e3 e11 e19 := by
    have : 0 < baseS e3 e11 e19 := by unfold baseS; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (sigmaPE_pos _ _) (by decide)) (sigmaPE_pos _ _)) (sigmaPE_pos _ _)
    obtain ⟨k, hk⟩ := h8_dvd_sM; omega
  have h9_dvd_n : 9 ∣ 2 * n := by
    have h9p : 9 ∣ 3 ^ e3 := by
      have : 3 ^ 2 ∣ 3 ^ e3 := Nat.pow_dvd_pow 3 (by omega)
      simpa using this
    exact dvd_mul_of_dvd_right (by rw [hn_eq]; unfold baseM; exact dvd_trans h9p ⟨7 * 11 ^ e11 * 19 ^ e19 * P, by ring⟩) 2
  have h3_dvd_n : 3 ∣ 2 * n := dvd_trans (by decide : 3 ∣ 9) h9_dvd_n
  -- Split on Δ = 2 vs Δ = 6!
  simp only [ev7, List.mem_cons, List.not_mem_nil, or_false] at hΔ_mem
  rcases hΔ_mem with hΔ2 | hΔ6
  · -- Branch Δ = 2: 3 ∤ σ(n)
    have h3_ndvd_sig : ¬ (3 ∣ ∑ m ∈ n.divisors, m) := fun h3s => by
      have h3_2 : 3 ∣ 2 := by rw [← hΔ2]; exact Nat.dvd_sub h3s h3_dvd_n
      exact (by decide : ¬ (3 ∣ 2)) h3_2
    have hok_all : Need3Ok false (baseS e3 e11 e19 * S) := by
      simp only [Need3Ok, Bool.false_eq_true, ↓reduceIte]
      intro h0; exact h3_ndvd_sig (by rw [hsig_n]; exact Nat.dvd_of_mod_eq_zero h0)
    have hmul3 := need3Ok_mul hok_all
    have hsM_3 : baseS e3 e11 e19 % 3 ≠ 0 := fun h0 => by have := (hmul3.1 h0).1; cases this
    have hok_S := hmul3.2 hsM_3
    have hclass : triples320.all (fun t =>
        decide (baseS t.1 t.2.1 t.2.2 % 3 = 0) || decide (baseS t.1 t.2.1 t.2.2 % 7 = 0) ||
        decide (baseS t.1 t.2.1 t.2.2 % 11 = 0) || decide (baseS t.1 t.2.1 t.2.2 % 19 = 0) ||
        d2Triples.contains t) = true := by decide +kernel
    have h1 := (List.all_eq_true.mp hclass) (e3, e11, e19) hmem320
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h1
    rcases h1 with (((h3 | h7) | h11) | h19) | hmem
    · exact False.elim (hsM_3 h3)
    · exact False.elim (hM_f.1 h7)
    · exact False.elim (hM_f.2.1 h11)
    · exact False.elim (hM_f.2.2 h19)
    · have hdfs := (List.all_eq_true.mp dfs_d2) (e3, e11, e19) hmem
      have heq2 : baseS e3 e11 e19 * S = 2 * (baseM e3 e11 e19 * P) + 2 := by rw [← hsig_n, ← hn_eq]; omega
      exact checkRem4_sound (by decide) primes53 checkPrimeChain_primes53 hdfs
        (fun p hp => by rw [primes53_head] at hp; simp at hp; subst hp; exact hp1_53)
        (fun h => by cases h) hp1_lt839 hdef_d0 (lt_trans (by decide : 2 < 6) hsM_gt6)
        hp1P hp1Odd hp1_53 ha1 hp2P hp2Odd (by omega) ha2 hp3P hp3Odd (by omega) ha3 hp4P hp4Odd (by omega) ha4
        (hn_eq ▸ hnB) hdef_d1 hdef_d2 hdef_d3 h1_f.1 h1_f.2.1 h1_f.2.2 h2_f.1 h2_f.2.1 h2_f.2.2
        h3_f.1 h3_f.2.1 h3_f.2.2 h4_f.1 h4_f.2.1 h4_f.2.2 hok_S heq2
  · -- Branch Δ = 6: 3 ∣ σ(n) ∧ 9 ∤ σ(n) -> Need3Ok true (baseS * S)
    have heq6 : baseS e3 e11 e19 * S = 2 * (baseM e3 e11 e19 * P) + 6 := by rw [← hsig_n, ← hn_eq]; omega
    have h3_dvd_sig : 3 ∣ ∑ m ∈ n.divisors, m := by
      have h1 : ∑ m ∈ n.divisors, m = 2 * n + 6 := by omega
      rw [h1]; exact Nat.dvd_add h3_dvd_n (by decide)
    have h9_ndvd_sig : ¬ (9 ∣ ∑ m ∈ n.divisors, m) := fun h9s => by
      have h9_6 : 9 ∣ 6 := by rw [← hΔ6]; exact Nat.dvd_sub h9s h9_dvd_n
      exact (by decide : ¬ (9 ∣ 6)) h9_6
    have hok_all : Need3Ok true (baseS e3 e11 e19 * S) := by
      simp only [Need3Ok, ↓reduceIte]
      exact ⟨by rw [← hsig_n]; exact Nat.mod_eq_zero_of_dvd h3_dvd_sig,
             fun h0 => h9_ndvd_sig (by rw [hsig_n]; exact Nat.dvd_of_mod_eq_zero h0)⟩
    have hmul3 := need3Ok_mul hok_all
    by_cases hsM_3 : baseS e3 e11 e19 % 3 = 0
    · -- Subbranch Δ = 6a: 3 ∣ baseS ∧ 9 ∤ baseS -> Need3Ok false S
      obtain ⟨_, hsM_9, hok_S⟩ := hmul3.1 hsM_3
      have hclass : triples320.all (fun t =>
          decide (baseS t.1 t.2.1 t.2.2 % 3 ≠ 0) || decide (baseS t.1 t.2.1 t.2.2 % 9 = 0) ||
          decide (baseS t.1 t.2.1 t.2.2 % 7 = 0) || decide (baseS t.1 t.2.1 t.2.2 % 11 = 0) ||
          decide (baseS t.1 t.2.1 t.2.2 % 19 = 0) ||
          decide (t = (7, 1, 1)) || decide (t = (6, 1, 1)) || decide (t = (8, 1, 1)) ||
          d6aC4Triples.contains t || d6aC5Triples.contains t || d6aRestTriples.contains t) = true := by
        decide +kernel
      have h1 := (List.all_eq_true.mp hclass) (e3, e11, e19) hmem320
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h1
      have hdfs : checkRem4 6 false primes53 (baseM e3 e11 e19) (baseS e3 e11 e19) = true := by
        rcases h1 with (((((((((h3n | h9) | h7) | h11) | h19) | h711) | h611) | h811) | hc4) | hc5) | hrest
        · exact False.elim (h3n hsM_3)
        · exact False.elim (hsM_9 h9)
        · exact False.elim (hM_f.1 h7)
        · exact False.elim (hM_f.2.1 h11)
        · exact False.elim (hM_f.2.2 h19)
        · cases h711; exact dfs_d6a_711
        · cases h611; exact dfs_d6a_611
        · cases h811; exact dfs_d6a_811
        · exact (List.all_eq_true.mp dfs_d6a_c4) (e3, e11, e19) hc4
        · exact (List.all_eq_true.mp dfs_d6a_c5) (e3, e11, e19) hc5
        · exact (List.all_eq_true.mp dfs_d6a_rest) (e3, e11, e19) hrest
      exact checkRem4_sound (by decide) primes53 checkPrimeChain_primes53 hdfs
        (fun p hp => by rw [primes53_head] at hp; simp at hp; subst hp; exact hp1_53)
        (fun h => by cases h) hp1_lt839 hdef_d0 hsM_gt6
        hp1P hp1Odd hp1_53 ha1 hp2P hp2Odd (by omega) ha2 hp3P hp3Odd (by omega) ha3 hp4P hp4Odd (by omega) ha4
        (hn_eq ▸ hnB) hdef_d1 hdef_d2 hdef_d3 h1_f.1 h1_f.2.1 h1_f.2.2 h2_f.1 h2_f.2.1 h2_f.2.2
        h3_f.1 h3_f.2.1 h3_f.2.2 h4_f.1 h4_f.2.1 h4_f.2.2 hok_S heq6
    · -- Subbranch Δ = 6b: 3 ∤ baseS -> Need3Ok true S
      have hok_S := hmul3.2 hsM_3
      have hclass : triples320.all (fun t =>
          decide (baseS t.1 t.2.1 t.2.2 % 3 = 0) || decide (baseS t.1 t.2.1 t.2.2 % 7 = 0) ||
          decide (baseS t.1 t.2.1 t.2.2 % 11 = 0) || decide (baseS t.1 t.2.1 t.2.2 % 19 = 0) ||
          decide (t = (3, 4, 1)) || d6bRestTriples.contains t) = true := by decide +kernel
      have h1 := (List.all_eq_true.mp hclass) (e3, e11, e19) hmem320
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h1
      have hdfs : checkRem4 6 true primes53 (baseM e3 e11 e19) (baseS e3 e11 e19) = true := by
        rcases h1 with ((((h3 | h7) | h11) | h19) | h341) | hrest
        · exact False.elim (hsM_3 h3)
        · exact False.elim (hM_f.1 h7)
        · exact False.elim (hM_f.2.1 h11)
        · exact False.elim (hM_f.2.2 h19)
        · cases h341; exact dfs_d6b_341
        · exact (List.all_eq_true.mp dfs_d6b_rest) (e3, e11, e19) hrest
      exact checkRem4_sound (by decide) primes53 checkPrimeChain_primes53 hdfs
        (fun p hp => by rw [primes53_head] at hp; simp at hp; subst hp; exact hp1_53)
        (fun h => by cases h) hp1_lt839 hdef_d0 hsM_gt6
        hp1P hp1Odd hp1_53 ha1 hp2P hp2Odd (by omega) ha2 hp3P hp3Odd (by omega) ha3 hp4P hp4Odd (by omega) ha4
        (hn_eq ▸ hnB) hdef_d1 hdef_d2 hdef_d3 h1_f.1 h1_f.2.1 h1_f.2.2 h2_f.1 h2_f.2.1 h2_f.2.2
        h3_f.1 h3_f.2.1 h3_f.2.2 h4_f.1 h4_f.2.1 h4_f.2.2 hok_S heq6

end Erdos470Box371119H2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H4_R1.H2 :=
  Erdos470Box371119H2.r1_h4_r1_h2_main
