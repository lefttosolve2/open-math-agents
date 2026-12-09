import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H4.R1.H1:
-- hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H4.R1
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21, W. Fang 2022, arXiv:2207.12906);
-- defining reduction by @AndrewRegnier
-- (canonical main 0279d7b5dd3bbb3d2fe01f4ae202e7db91d91124, blob 56089778051d51c4dfd0b51d7abe0de28d4fdd5f);
-- reuses Math Neon 3's verified cutoff-104955 (H2) and cutoff-53 interval-lifting and certified DFS framework.

/-!
# Box Closure for `[(3, 1, true), (5, 2, true), (7, 1, true), (23, 2, false), (97, 1, false)]` + 3 Primes ≥ 693 (`n < 10^21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H4_R1.H1`:
`closes [(3, 1, true), (5, 2, true), (7, 1, true), (23, 2, false), (97, 1, false)] 693 3 (10 ^ 21)`.

## Proof outline
1. **Abundancy cap `p₁ < 1493` & 8 admissible `(e₂₃, e₉₇)` pairs:**
   The prefix ratio is strictly below `(4/3)·(31/25)·(8/7)·(23/22)·(97/96) = 69161/34650`, forcing `p₁ ≤ 1492`.
   With minimum tail product `701·709·719 = 357,349,471`, only `8` pairs `(e₂₃, e₉₇)` (`2 ≤ e₂₃ ≤ 5`, `1 ≤ e₉₇ ≤ 3`)
   satisfy `baseM e₂₃ e₉₇ · 357,349,471 < 10^21`.
2. **Base coverage (`L = 18, G = 1`) & 3-prime multiplicative lifting (`Δ ∈ {2, 14}`):**
   Across all `8` admissible bases (starting at `M₀ = 26,939,325`, `S₀ = 26,821,123`, covering `[18, 26821105]`),
   the 7-divisor seed `[1, 3, 5, 7, 15, 21, 23]` (`sum = 75`, gap `1`, even missing `{2, 14}`) extends over
   proper divisors to `Covered A₀ 18 1` with `26,800,000 ≤ ∑ A₀` and `3·M ≤ 4·∑ A₀`.
   Three multiplicative lifts (`p₁ ≤ 1492`, `p₂ ≤ 230,116`, `p₃ ≤ 74,687,691`) and `covered_add_rest` yield
   `Covered n.properDivisors 18 1`, forcing `Δ = σ(n) - 2n ≤ 17`, and `32 ∣ σ(n)` forces `Δ ∈ {2, 14}`.
3. **Varying-exponent modular pruning & unique `Δ = 14`:**
   Since `3, 5 ∣ n` and `3, 5 ∤ 2, 14`, both `3 ∤ σ(M)` and `5 ∤ σ(M)` hold for any residual excess, eliminating
   `6` of the `8` pairs immediately and leaving only `(2, 1)` and `(4, 1)`. Both surviving pairs satisfy `7 ∣ σ(M)`
   (since `e₉₇ = 1` gives `7 ∣ 98`), which forces `7 ∣ Δ`, immediately rejecting `Δ = 2` and forcing **`Δ = 14` uniquely**.
   Moreover `3, 5, 23, 97 ∤ σ(p_i^{a_i})` for every tail prime.
4. **Certified hybrid DFS (`0` raw hits):**
   Over `393` sieve-certified primes `primes701` (`701..3709`), high-exponent pairs (`a₂ ≥ 2 ∨ a₃ ≥ 2`) close via
   `O(1)` unique-`p₃` leaves (`413` checks on `(2, 1)`, `0` on `(4, 1)`), while `a₂ = a₃ = 1` closes via exact
   discriminant bounds and addition-only `p₂ ≡ 1 (mod 6)` sweeps (`8,158` steps on `(2, 1)`, `3,997` on `(4, 1)`).
-/

namespace Erdos470Cutoff693H1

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
    (hA : Covered A L 1) (hLG : L + 1 ≤ ∑ a ∈ A, a)
    (hGp : 2 * p ≤ (∑ a ∈ A, a) - 2 * L + 1) (e : ℕ) :
    (∀ x ∈ mulPowSet A p e, x ∣ d * p ^ e ∧ x < d * p ^ e) ∧
    (∑ x ∈ mulPowSet A p e, x = (∑ a ∈ A, a) * sigmaPE p e) ∧
    Covered (mulPowSet A p e) L 1 := by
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
    (hAS : A ⊆ S) (hA : Covered A 18 1)
    (hLG : 19 ≤ ∑ a ∈ A, a) (hS : ∀ r ∈ S, 3 * r ≤ n)
    (hsum : 3 * n ≤ 4 * ∑ a ∈ A, a) (hn : 26939325 ≤ n) :
    Covered S 18 1 := by
  have haux : ∀ R : Finset ℕ, Disjoint A R → (∀ r ∈ R, 3 * r ≤ n) → Covered (A ∪ R) 18 1 := by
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

private def checkSeedG1 (seed : List ℕ) (L : ℕ) (evMiss : List ℕ) : Bool :=
  let S := seed.sum
  let m := subsetMask seed
  decide (2 * L ≤ S) &&
  decide (L + 1 ≤ S) &&
  (List.range (S - 2 * L + 1)).all (fun i => m.testBit (L + i)) &&
  (List.range S).all (fun t => m.testBit t || m.testBit (t + 1)) &&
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

private lemma checkSeedG1_sound {seed evMiss : List ℕ} {L : ℕ}
    (hinc : checkInc seed = true) (hchk : checkSeedG1 seed L evMiss = true) :
    Covered seed.toFinset L 1 ∧
    ∑ x ∈ seed.toFinset, x = seed.sum ∧
    L + 1 ≤ ∑ x ∈ seed.toFinset, x ∧
    (∀ t, 1 ≤ t → t ≤ L - 1 → Even t →
      (¬ ∃ B ⊆ seed.toFinset, ∑ x ∈ B, x = t) → t ∈ evMiss) := by
  have hnd : seed.Nodup := (pairwise_lt_of_checkInc hinc).imp (fun hlt => Nat.ne_of_lt hlt)
  have hsum : ∑ x ∈ seed.toFinset, x = seed.sum := sum_toFinset_of_nodup hnd
  simp only [checkSeedG1, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨h2L, hL1⟩, hint_b⟩, hgap_b⟩, hev_b⟩
  refine ⟨⟨by rw [hsum]; exact h2L, ?_, ?_⟩, hsum, by rw [hsum]; exact hL1, ?_⟩
  · rw [hsum]; intro t ht1 ht2
    have hm := hint_b (t - L) (List.mem_range.mpr (by omega))
    rw [show L + (t - L) = t by omega] at hm
    exact subsetMask_sound hnd t hm
  · rw [hsum]; intro t htG
    have hm := hgap_b t (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true] at hm
    rcases hm with h0 | h1
    · obtain ⟨B, hBs, hBe⟩ := subsetMask_sound hnd t h0
      exact ⟨B, hBs, by omega, by omega⟩
    · obtain ⟨B, hBs, hBe⟩ := subsetMask_sound hnd (t + 1) h1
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

private lemma covered_of_checkStep_G1 {A : Finset ℕ} {L : ℕ} (hA : Covered A L 1) (hLG : L + 1 ≤ ∑ a ∈ A, a) :
    ∀ {xs : List ℕ}, xs.Nodup → (∀ x ∈ xs, x ∉ A) →
      checkStep L (∑ a ∈ A, a) xs = true →
      Covered (A ∪ xs.toFinset) L 1 ∧ ∑ x ∈ A ∪ xs.toFinset, x = (∑ a ∈ A, a) + xs.sum
  | [], _, _, _ => by simp [hA]
  | v :: rest, hnd, hdisj, hchk => by
    rw [List.nodup_cons] at hnd
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hvA : v ∉ A := hdisj v (List.mem_cons_self ..)
    have hcov1 : Covered (insert v A) L 1 := covered_insert hA hvA hLG (by have := hA.1; omega)
    have hsum1 : ∑ a ∈ insert v A, a = (∑ a ∈ A, a) + v := by rw [Finset.sum_insert hvA]; exact add_comm _ _
    have hdisj' : ∀ x ∈ rest, x ∉ insert v A := by
      intro x hx hmem; rw [Finset.mem_insert] at hmem
      rcases hmem with rfl | hxA
      · exact hnd.1 hx
      · exact hdisj x (List.mem_cons_of_mem v hx) hxA
    have hrec := covered_of_checkStep_G1 hcov1 (by omega) hnd.2 hdisj' (by rw [hsum1]; exact hchk.2)
    have heq : A ∪ (v :: rest).toFinset = insert v A ∪ rest.toFinset := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]; tauto
    rw [heq, List.sum_cons, hrec.2, hsum1]
    exact ⟨hrec.1, by omega⟩

private def divsOfList : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
    let ds := divsOfList rest
    (List.range (e + 1)).flatMap fun k => ds.map (p ^ k * ·)


/- ### Section 3: Certified Prime Chain `primes701` (`701..3709`, 392 primes) & Hybrid DFS -/

private def primes701 : List ℕ :=
  [701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811,
   821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919,
   929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031,
   1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129,
   1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259,
   1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381,
   1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489,
   1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607,
   1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723,
   1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867,
   1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993,
   1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099,
   2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239,
   2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351,
   2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467,
   2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621,
   2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719,
   2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843,
   2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971,
   2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121,
   3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259,
   3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389,
   3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529,
   3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637,
   3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709]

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
  | [p] => decide (p = 3709)
  | p :: q :: rest =>
    decide (2 ≤ p) && decide (p < q) &&
    ((List.range (q - p - 1)).all fun i => hasSmallFactor (p + 1 + i)) &&
    checkPrimeChain (q :: rest)

private lemma checkPrimeChain_primes701 : checkPrimeChain primes701 = true := by decide +kernel

private lemma checkPrimeChain_tail :
    ∀ {p : ℕ} {rest : List ℕ}, checkPrimeChain (p :: rest) = true → checkPrimeChain rest = true
  | _, [], _ => rfl
  | _, _ :: _, h => by simp only [checkPrimeChain, Bool.and_eq_true] at h; exact h.2

private lemma checkPrimeChain_head_ge2 :
    ∀ {p : ℕ} {rest : List ℕ}, checkPrimeChain (p :: rest) = true → 2 ≤ p
  | _, [], h => by simp only [checkPrimeChain, decide_eq_true_eq] at h; omega
  | _, _ :: _, h => by simp only [checkPrimeChain, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1

private lemma checkPrimeChain_singleton {p : ℕ} (h : checkPrimeChain [p] = true) : p = 3709 := by
  simpa [checkPrimeChain] using h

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

private lemma primes701_head : primes701.head? = some 701 := rfl
private lemma primes701_len_ge3 : 3 ≤ primes701.length := by decide +kernel
private lemma primes701_take3_prod : (primes701.take 3).prod = 701 * 709 * 719 := by decide +kernel

private def bad352397 (sp : ℕ) : Bool :=
  decide (sp % 3 = 0) || decide (sp % 5 = 0) || decide (sp % 23 = 0) || decide (sp % 97 = 0)

private lemma bad352397_eq_false {sp : ℕ}
    (h3 : sp % 3 ≠ 0) (h5 : sp % 5 ≠ 0) (h23 : sp % 23 ≠ 0) (h97 : sp % 97 ≠ 0) :
    bad352397 sp = false := by
  simp only [bad352397, Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨⟨⟨h3, h5⟩, h23⟩, h97⟩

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


-- O(1) unique-q leaf checkers for Δ = 14
private def checkLeafA2 (d1 s1 q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, qa, sp =>
    if BOUND ≤ d1 * qa then true
    else if !bad352397 sp && decide (s1 * sp = 2 * d1 * qa + 14) then false
    else checkLeafA2 d1 s1 q fuel (qa * q) (sp + qa * q)

private lemma checkLeafA2_sound {d1 s1 q : ℕ} (hq : 0 < q) :
    ∀ (fuel e : ℕ),
      checkLeafA2 d1 s1 q fuel (q ^ e) (sigmaPE q e) = true →
      ∀ a, e ≤ a → a < e + fuel → d1 * q ^ a < BOUND →
        sigmaPE q a % 3 ≠ 0 → sigmaPE q a % 5 ≠ 0 → sigmaPE q a % 23 ≠ 0 → sigmaPE q a % 97 ≠ 0 →
        s1 * sigmaPE q a ≠ 2 * d1 * q ^ a + 14
  | 0, _, hchk, _, _, _, _, _, _, _, _ => by simp [checkLeafA2] at hchk
  | fuel + 1, e, hchk, a, hae, halt, hbd, h3, h5, h23, h97 => by
      simp only [checkLeafA2] at hchk
      by_cases hstop : BOUND ≤ d1 * q ^ e
      · have hle : d1 * q ^ e ≤ d1 * q ^ a := Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hq hae)
        omega
      · simp only [hstop, ↓reduceIte] at hchk
        by_cases ha : a = e
        · subst ha
          intro heq
          have hb : bad352397 (sigmaPE q a) = false := bad352397_eq_false h3 h5 h23 h97
          simp only [hb, Bool.not_false, heq, decide_true, Bool.and_self, ↓reduceIte] at hchk
          cases hchk
        · have hrec_chk : checkLeafA2 d1 s1 q fuel (q ^ e * q) (sigmaPE q e + q ^ e * q) = true := by
            by_cases hhit : (!bad352397 (sigmaPE q e) && decide (s1 * sigmaPE q e = 2 * d1 * q ^ e + 14)) = true
            · simp only [hhit, ↓reduceIte] at hchk; cases hchk
            · simp only [Bool.not_eq_true] at hhit; simpa only [hhit, Bool.false_eq_true, ↓reduceIte] using hchk
          have hnext : q ^ e * q = q ^ (e + 1) := by rw [pow_succ]
          rw [hnext] at hrec_chk
          exact checkLeafA2_sound hq fuel (e + 1) hrec_chk a (by omega) (by omega) hbd h3 h5 h23 h97

private def checkLeafQGe2 (d1 s1 : ℕ) : Bool :=
  if 2 * d1 ≤ s1 then true
  else
    let denom := 2 * d1 - s1
    if s1 % denom = 0 then true
    else
      let q := s1 / denom + 1
      if q < 701 || q % 2 = 0 || BOUND ≤ d1 * q * q then true
      else checkLeafA2 d1 s1 q 7 (q * q) (1 + q + q * q)

private lemma checkLeafQGe2_sound {d1 s1 q a : ℕ}
    (hchk : checkLeafQGe2 d1 s1 = true)
    (hs1_def : s1 < 2 * d1) (hs1_gt : 14 < s1)
    (hqP : q.Prime) (hqOdd : Odd q) (hq701 : 701 ≤ q) (ha2 : 2 ≤ a)
    (hbd : d1 * q ^ a < BOUND)
    (h3 : sigmaPE q a % 3 ≠ 0) (h5 : sigmaPE q a % 5 ≠ 0)
    (h23 : sigmaPE q a % 23 ≠ 0) (h97 : sigmaPE q a % 97 ≠ 0)
    (heq : s1 * sigmaPE q a = 2 * d1 * q ^ a + 14) :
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
  have hden_eq : denom * q ^ a + 14 = s1 * sigmaPE q (a - 1) := by
    rw [hsig_split] at heq
    have h2d : denom * q ^ a + s1 * q ^ a = 2 * d1 * q ^ a := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have hmul : s1 * (sigmaPE q (a - 1) + q ^ a) = s1 * sigmaPE q (a - 1) + s1 * q ^ a := by ring
    omega
  have hlo_mul : s1 < denom * q := by
    have hge1 : q ^ (a - 1) + 1 ≤ sigmaPE q (a - 1) := sigmaPE_ge_pow_add_one hqP.pos (a - 1) (by omega)
    have h1 : s1 * q ^ (a - 1) + s1 ≤ denom * q ^ a + 14 := by
      calc s1 * q ^ (a - 1) + s1 = s1 * (q ^ (a - 1) + 1) := by ring
        _ ≤ s1 * sigmaPE q (a - 1) := Nat.mul_le_mul_left s1 hge1
        _ = denom * q ^ a + 14 := hden_eq.symm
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
    have h1 : (q - 1) * (denom * q ^ a + 14) = s1 * ((q - 1) * sigmaPE q (a - 1)) := by
      rw [hden_eq]; ring
    have h2 : (q - 1) * denom * q ^ a < s1 * q ^ a := by
      have h3' : (q - 1) * sigmaPE q (a - 1) < q ^ a := by omega
      have h4 : s1 * ((q - 1) * sigmaPE q (a - 1)) < s1 * q ^ a := Nat.mul_lt_mul_of_pos_left h3' (by omega)
      have h5' : (q - 1) * denom * q ^ a ≤ (q - 1) * (denom * q ^ a + 14) := by
        have : (q - 1) * (denom * q ^ a + 14) = (q - 1) * denom * q ^ a + (q - 1) * 14 := by ring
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
  have ha_lt9 : a < 9 := by
    by_contra hge9
    have h1 : 701 ^ 8 ≤ q ^ a := le_trans (Nat.pow_le_pow_left hq701 8) (Nat.pow_le_pow_right hqP.pos (by omega))
    have h2 : BOUND ≤ 701 ^ 8 := by decide +kernel
    have h3' : q ^ a ≤ d1 * q ^ a := Nat.le_mul_of_pos_left _ hd1_pos
    omega
  have hnot_or : ¬ ((q < 701 ∨ q % 2 = 0) ∨ BOUND ≤ d1 * q * q) := by omega
  simp only [Bool.or_eq_true, decide_eq_true_eq, hnot_or, ↓reduceIte] at hchk
  have hq2_eq : q * q = q ^ 2 := by ring
  have hs2_eq : 1 + q + q ^ 2 = sigmaPE q 2 := by simp [sigmaPE]
  rw [hq2_eq, hs2_eq] at hchk
  exact checkLeafA2_sound hqP.pos 7 2 hchk a ha2 (by omega) hbd h3 h5 h23 h97 heq

private def checkLeaf (d1 s1 : ℕ) : Bool :=
  if 2 * d1 ≤ s1 then true
  else
    let denom := 2 * d1 - s1
    let ok1 :=
      if s1 ≤ 14 then true
      else if (s1 - 14) % denom ≠ 0 then true
      else
        let q := (s1 - 14) / denom
        if q < 701 || q % 2 = 0 || BOUND ≤ d1 * q || bad352397 (q + 1) then true
        else false
    if !ok1 then false
    else checkLeafQGe2 d1 s1

private lemma checkLeaf_sound {d1 s1 q a : ℕ}
    (hchk : checkLeaf d1 s1 = true)
    (hs1_def : s1 < 2 * d1) (hs1_gt : 14 < s1)
    (hqP : q.Prime) (hqOdd : Odd q) (hq701 : 701 ≤ q) (ha1 : 1 ≤ a)
    (hbd : d1 * q ^ a < BOUND)
    (h3 : sigmaPE q a % 3 ≠ 0) (h5 : sigmaPE q a % 5 ≠ 0)
    (h23 : sigmaPE q a % 23 ≠ 0) (h97 : sigmaPE q a % 97 ≠ 0)
    (heq : s1 * sigmaPE q a = 2 * d1 * q ^ a + 14) :
    False := by
  set denom := 2 * d1 - s1
  have hden_pos : 0 < denom := by omega
  have hnot_ab : ¬ (2 * d1 ≤ s1) := by omega
  unfold checkLeaf at hchk
  simp only [hnot_ab, ↓reduceIte, show 2 * d1 - s1 = denom from rfl] at hchk
  by_cases ha_eq1 : a = 1
  · subst ha_eq1
    have hsig1 : sigmaPE q 1 = q + 1 := by simp [sigmaPE]; ring
    rw [hsig1] at heq h3 h5 h23 h97
    rw [pow_one] at heq hbd
    have hmul : denom * q = s1 - 14 := by
      have h1 : denom * q + s1 * q = 2 * d1 * q := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : s1 * (q + 1) = s1 * q + s1 := by ring
      omega
    have hmod0 : (s1 - 14) % denom = 0 := by rw [← hmul, Nat.mul_mod_right]
    have hdiv_eq : (s1 - 14) / denom = q := by rw [← hmul, Nat.mul_div_cancel_left q hden_pos]
    have hs1_notle : ¬ (s1 ≤ 14) := by omega
    have hq_mod2 : ¬ (q % 2 = 0) := by rcases hqOdd with ⟨m, hm⟩; omega
    have hb : bad352397 (q + 1) = false := bad352397_eq_false h3 h5 h23 h97
    have hok1 := fst_of_ite_not_false hchk
    simp only [hs1_notle, hmod0, ne_eq, not_true_eq_false, ↓reduceIte, hdiv_eq, hb, Bool.or_false] at hok1
    have hnot_or : ¬ ((q < 701 ∨ q % 2 = 0) ∨ BOUND ≤ d1 * q) := by omega
    simp only [Bool.or_eq_true, decide_eq_true_eq, hnot_or, ↓reduceIte] at hok1
    cases hok1
  · exact checkLeafQGe2_sound (snd_of_ite_not_false hchk) hs1_def hs1_gt hqP hqOdd hq701 (by omega) hbd h3 h5 h23 h97 heq

-- High-exponent rem = 2 checker (a2 ≥ 2 ∨ a3 ≥ 2)
private def checkExpGe2Rem2 (p d0 s0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pa, sp =>
    if BOUND ≤ d0 * pa * (p + 2) then true
    else
      let ok := if bad352397 sp then true else checkLeaf (d0 * pa) (s0 * sp)
      if !ok then false
      else checkExpGe2Rem2 p d0 s0 fuel (pa * p) (sp + pa * p)

private lemma checkExpGe2Rem2_sound {p d0 s0 : ℕ} (hp : 701 ≤ p) :
    ∀ (fuel e : ℕ),
      checkExpGe2Rem2 p d0 s0 fuel (p ^ e) (sigmaPE p e) = true →
      ∀ a, e ≤ a → a < e + fuel → d0 * p ^ a * (p + 2) < BOUND →
        sigmaPE p a % 3 ≠ 0 → sigmaPE p a % 5 ≠ 0 → sigmaPE p a % 23 ≠ 0 → sigmaPE p a % 97 ≠ 0 →
        checkLeaf (d0 * p ^ a) (s0 * sigmaPE p a) = true
  | 0, _, hchk, _, _, _, _, _, _, _, _ => by simp [checkExpGe2Rem2] at hchk
  | fuel + 1, e, hchk, a, hae, halt, hbd, h3, h5, h23, h97 => by
      simp only [checkExpGe2Rem2] at hchk
      by_cases hstop : BOUND ≤ d0 * p ^ e * (p + 2)
      · have hle : d0 * p ^ e * (p + 2) ≤ d0 * p ^ a * (p + 2) :=
          Nat.mul_le_mul_right (p + 2) (Nat.mul_le_mul_left d0 (Nat.pow_le_pow_right (by omega) hae))
        omega
      · simp only [hstop, ↓reduceIte] at hchk
        by_cases ha : a = e
        · subst ha
          have hok := fst_of_ite_not_false hchk
          have hb : bad352397 (sigmaPE p a) = false := bad352397_eq_false h3 h5 h23 h97
          simpa only [hb, Bool.false_eq_true, ↓reduceIte] using hok
        · have hrec := snd_of_ite_not_false hchk
          have hnext : p ^ e * p = p ^ (e + 1) := by rw [pow_succ]
          rw [hnext] at hrec
          exact checkExpGe2Rem2_sound hp fuel (e + 1) hrec a (by omega) (by omega) hbd h3 h5 h23 h97

private def checkRem2High : List ℕ → ℕ → ℕ → Bool
  | [], d0, s0 =>
      decide (2 * d0 ≤ s0) || decide (BOUND ≤ d0 * 3711 * 3711 * 3713) ||
      decide (s0 * 3711 * 3713 ≤ 2 * d0 * 3710 * 3712)
  | p :: rest, d0, s0 =>
      if 2 * d0 ≤ s0 then true
      else if BOUND ≤ d0 * p * p * (p + 2) then true
      else if s0 * p * (p + 2) ≤ 2 * d0 * (p - 1) * (p + 1) then true
      else
        let ok1 :=
          let d1 := d0 * p
          if BOUND ≤ d1 * (p + 2) * (p + 2) then true
          else if bad352397 (p + 1) then true
          else checkLeafQGe2 d1 (s0 * (p + 1))
        if !ok1 then false
        else
          let ok2 := checkExpGe2Rem2 p d0 s0 7 (p * p) (1 + p + p * p)
          if !ok2 then false
          else checkRem2High rest d0 s0

private lemma checkRem2High_sound (ps : List ℕ) {d0 s0 p2 a2 p3 a3 : ℕ}
    (hchain : checkPrimeChain ps = true)
    (hchk : checkRem2High ps d0 s0 = true)
    (hhd : ∀ p ∈ ps.head?, p ≤ p2)
    (h3711 : ps = [] → 3711 ≤ p2)
    (hs0_def : s0 < 2 * d0) (hs0_gt : 14 < s0)
    (hp2P : p2.Prime) (hp2Odd : Odd p2) (hp2_701 : 701 ≤ p2) (ha2 : 1 ≤ a2)
    (hp3P : p3.Prime) (hp3Odd : Odd p3) (hp23 : p2 < p3) (ha3 : 1 ≤ a3)
    (hhigh : 2 ≤ a2 ∨ 2 ≤ a3)
    (hbd : d0 * (p2 ^ a2 * p3 ^ a3) < BOUND)
    (hdef1 : s0 * sigmaPE p2 a2 < 2 * (d0 * p2 ^ a2))
    (h2_3 : sigmaPE p2 a2 % 3 ≠ 0) (h2_5 : sigmaPE p2 a2 % 5 ≠ 0)
    (h2_23 : sigmaPE p2 a2 % 23 ≠ 0) (h2_97 : sigmaPE p2 a2 % 97 ≠ 0)
    (h3_3 : sigmaPE p3 a3 % 3 ≠ 0) (h3_5 : sigmaPE p3 a3 % 5 ≠ 0)
    (h3_23 : sigmaPE p3 a3 % 23 ≠ 0) (h3_97 : sigmaPE p3 a3 % 97 ≠ 0)
    (heq : s0 * (sigmaPE p2 a2 * sigmaPE p3 a3) = 2 * (d0 * (p2 ^ a2 * p3 ^ a3)) + 14) :
    False := by
  induction ps with
  | nil =>
      have hp2_ge : 3711 ≤ p2 := h3711 rfl
      have hp3_ge : p2 + 2 ≤ p3 := by rcases hp2Odd with ⟨x, hx⟩; rcases hp3Odd with ⟨y, hy⟩; omega
      simp only [checkRem2High, Bool.or_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with (hdef_bad | hbd_bad) | hab_bad
      · omega
      · have hprod_ge : 3711 * 3711 * 3713 ≤ p2 ^ a2 * p3 ^ a3 := by
          rcases hhigh with ha2_2 | ha3_2
          · have h1 : 3711 * 3711 ≤ p2 ^ a2 := by
              rw [← sq]; exact le_trans (Nat.pow_le_pow_left hp2_ge 2) (Nat.pow_le_pow_right hp2P.pos ha2_2)
            have h2 : 3713 ≤ p3 ^ a3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
            exact Nat.mul_le_mul h1 h2
          · have h1 : 3711 ≤ p2 ^ a2 := le_trans hp2_ge (Nat.le_self_pow (by omega) p2)
            have h2 : 3713 * 3713 ≤ p3 ^ a3 := by
              rw [← sq]; exact le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hp3P.pos ha3_2)
            have h3 : 3711 * 3711 * 3713 ≤ 3711 * (3713 * 3713) := by norm_num
            exact le_trans h3 (Nat.mul_le_mul h1 h2)
        have : d0 * 3711 * 3711 * 3713 ≤ d0 * (p2 ^ a2 * p3 ^ a3) := by
          calc d0 * 3711 * 3711 * 3713 = d0 * (3711 * 3711 * 3713) := by ring
            _ ≤ d0 * (p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_left d0 hprod_ge
        omega
      · have hhab : 2 * (d0 * (p2 ^ a2 * p3 ^ a3)) < s0 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by omega
        exact abundancy_contradiction_2 (P := 3711) (a3 := a2) (a4 := a3) (by decide) hp2_ge hp3_ge hp2P hp3P hhab hab_bad
  | cons p rest ih =>
      have hp_le : p ≤ p2 := hhd p rfl
      have hp3_ge : p2 + 2 ≤ p3 := by rcases hp2Odd with ⟨x, hx⟩; rcases hp3Odd with ⟨y, hy⟩; omega
      have hp_ge2 : 2 ≤ p := checkPrimeChain_head_ge2 hchain
      simp only [checkRem2High] at hchk
      have hnot_def : ¬ (2 * d0 ≤ s0) := by omega
      have hnot_bd : ¬ (BOUND ≤ d0 * p * p * (p + 2)) := by
        have hprod_ge : p * p * (p + 2) ≤ p2 ^ a2 * p3 ^ a3 := by
          rcases hhigh with ha2_2 | ha3_2
          · have h1 : p * p ≤ p2 ^ a2 := by
              rw [← sq]; exact le_trans (Nat.pow_le_pow_left hp_le 2) (Nat.pow_le_pow_right hp2P.pos ha2_2)
            have h2 : p + 2 ≤ p3 ^ a3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
            exact Nat.mul_le_mul h1 h2
          · have h1 : p ≤ p2 ^ a2 := le_trans hp_le (Nat.le_self_pow (by omega) p2)
            have h2 : (p + 2) * (p + 2) ≤ p3 ^ a3 := by
              rw [← sq]; exact le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hp3P.pos ha3_2)
            have h3 : p * p * (p + 2) ≤ p * ((p + 2) * (p + 2)) := by
              rw [mul_assoc]; exact Nat.mul_le_mul_left p (Nat.mul_le_mul_right (p + 2) (by omega))
            exact le_trans h3 (Nat.mul_le_mul h1 h2)
        have : d0 * p * p * (p + 2) ≤ d0 * (p2 ^ a2 * p3 ^ a3) := by
          calc d0 * p * p * (p + 2) = d0 * (p * p * (p + 2)) := by ring
            _ ≤ d0 * (p2 ^ a2 * p3 ^ a3) := Nat.mul_le_mul_left d0 hprod_ge
        omega
      have hnot_ab : ¬ (s0 * p * (p + 2) ≤ 2 * d0 * (p - 1) * (p + 1)) := fun hab_le =>
        abundancy_contradiction_2 (a3 := a2) (a4 := a3) hp_ge2 hp_le hp3_ge hp2P hp3P (by omega) hab_le
      simp only [hnot_def, hnot_bd, hnot_ab, ↓reduceIte] at hchk
      have hok1 := fst_of_ite_not_false hchk
      have hchk2 := snd_of_ite_not_false hchk
      have hok2 := fst_of_ite_not_false hchk2
      have hrec_chk := snd_of_ite_not_false hchk2
      by_cases hpeq : p2 = p
      · subst hpeq
        by_cases ha2_1 : a2 = 1
        · subst ha2_1
          have ha3_2 : 2 ≤ a3 := by rcases hhigh with h | h <;> omega
          have hsig1 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
          rw [hsig1] at hdef1 h2_3 h2_5 h2_23 h2_97 heq
          rw [pow_one] at hbd hdef1 heq
          have hbd1 : ¬ (BOUND ≤ d0 * p2 * (p2 + 2) * (p2 + 2)) := by
            have h1 : (p2 + 2) * (p2 + 2) ≤ p3 ^ a3 := by
              rw [← sq]; exact le_trans (Nat.pow_le_pow_left hp3_ge 2) (Nat.pow_le_pow_right hp3P.pos ha3_2)
            have h2 : d0 * p2 * (p2 + 2) * (p2 + 2) ≤ d0 * (p2 * p3 ^ a3) := by
              calc d0 * p2 * (p2 + 2) * (p2 + 2) = d0 * (p2 * ((p2 + 2) * (p2 + 2))) := by ring
                _ ≤ d0 * (p2 * p3 ^ a3) := Nat.mul_le_mul_left d0 (Nat.mul_le_mul_left p2 h1)
            omega
          have hb : bad352397 (p2 + 1) = false := bad352397_eq_false h2_3 h2_5 h2_23 h2_97
          simp only [hbd1, hb, Bool.false_eq_true, ↓reduceIte] at hok1
          exact checkLeafQGe2_sound hok1 hdef1 (lt_of_lt_of_le hs0_gt (Nat.le_mul_of_pos_right s0 (by omega))) hp3P hp3Odd (by omega) ha3_2
            (by rw [mul_assoc]; exact hbd) h3_3 h3_5 h3_23 h3_97 (by convert heq using 1 <;> ring)
        · have ha2_2 : 2 ≤ a2 := by omega
          have hd0_pos : 0 < d0 := by omega
          have ha2_lt9 : a2 < 9 := by
            by_contra hge9
            have h1 : 701 ^ 8 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_left hp2_701 8) (Nat.pow_le_pow_right hp2P.pos (by omega))
            have h2 : BOUND ≤ 701 ^ 8 := by decide +kernel
            have h3 : p2 ^ a2 ≤ d0 * (p2 ^ a2 * p3 ^ a3) :=
              le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_le_of_lt (pow_pos hp3P.pos a3))) (Nat.le_mul_of_pos_left _ hd0_pos)
            omega
          have hbd_a2 : d0 * p2 ^ a2 * (p2 + 2) < BOUND := by
            have h1 : p2 + 2 ≤ p3 ^ a3 := le_trans hp3_ge (Nat.le_self_pow (by omega) p3)
            have h2 : d0 * p2 ^ a2 * (p2 + 2) ≤ d0 * (p2 ^ a2 * p3 ^ a3) := by
              rw [mul_assoc]; exact Nat.mul_le_mul_left d0 (Nat.mul_le_mul_left _ h1)
            omega
          have hok2' : checkExpGe2Rem2 p2 d0 s0 7 (p2 ^ 2) (sigmaPE p2 2) = true := by
            simpa [sigmaPE, sq] using hok2
          have hleaf := checkExpGe2Rem2_sound hp2_701 7 2 hok2' a2 ha2_2 (by omega) hbd_a2 h2_3 h2_5 h2_23 h2_97
          exact checkLeaf_sound hleaf hdef1 (lt_of_lt_of_le hs0_gt (Nat.le_mul_of_pos_right s0 (sigmaPE_pos p2 a2)))
            hp3P hp3Odd (by omega) ha3 (by rw [mul_assoc]; exact hbd) h3_3 h3_5 h3_23 h3_97
            (by convert heq using 1 <;> ring)
      · have hnext_hd : ∀ q ∈ rest.head?, q ≤ p2 := by
          intro q hq; cases rest with
          | nil => simp at hq
          | cons q0 rrest =>
            simp only [List.head?_cons, Option.mem_some_iff] at hq; subst hq
            exact checkPrimeChain_next hchain hp2P hp_le hpeq
        have hnext_nil : rest = [] → 3711 ≤ p2 := by
          intro hnil; subst hnil
          have hp3709 := checkPrimeChain_singleton hchain
          rcases hp2Odd with ⟨m, hm⟩; omega
        exact ih (checkPrimeChain_tail hchain) hrec_chk hnext_hd hnext_nil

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


private def checkRem2Linear (d0 s0 minP : ℕ) : Bool :=
  if 2 * d0 ≤ s0 then true
  else
    let A := 2 * d0 - s0
    let B := s0
    if BOUND * A ≤ d0 * (B - 14) then true
    else
      let c2 := d0 * B
      let c1 := BOUND * A - d0 * (B - 14)
      let c0 := BOUND * B
      if c1 * c1 ≤ 4 * c2 * c0 then true
      else
        let sd := Nat.sqrt (c1 * c1 - 4 * c2 * c0)
        let pLo := max (max (B / A + 1) ((c1 - sd) / (2 * c2))) minP
        let pHi := min (min (Nat.sqrt (BOUND / d0)) ((2 * B + B / 701) / A)) ((c1 + sd) / (2 * c2))
        if pHi < pLo then true
        else checkLinearRes A B 14 pLo pHi 1

private lemma checkRem2Linear_sound {d0 s0 minP p2 p3 : ℕ}
    (hchk : checkRem2Linear d0 s0 minP = true)
    (hminP : minP ≤ p2)
    (hs0_def : s0 < 2 * d0) (hs0_gt : 14 < s0)
    (hp2P : p2.Prime) (hp2Odd : Odd p2) (hp2_701 : 701 ≤ p2)
    (hp23 : p2 < p3)
    (hbd : d0 * (p2 * p3) < BOUND)
    (h2_3 : (p2 + 1) % 3 ≠ 0)
    (heq : s0 * ((p2 + 1) * (p3 + 1)) = 2 * (d0 * (p2 * p3)) + 14) :
    False := by
  set A := 2 * d0 - s0
  set B := s0
  have hA_pos : 0 < A := by omega
  have hd0_pos : 0 < d0 := by omega
  have hB_pos : 0 < B := by omega
  have hnot_def : ¬ (2 * d0 ≤ s0) := by omega
  have hAp_gt_B : B < A * p2 := by
    have h1 : A * p2 + B * p2 = 2 * d0 * p2 := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    have h2 : B * ((p2 + 1) * (p3 + 1)) = B * p2 * p3 + B * p3 + B * p2 + B := by ring
    have h3 : 2 * (d0 * (p2 * p3)) = (2 * d0 * p2) * p3 := by ring
    have h4 : (2 * d0 * p2) * p3 = A * p2 * p3 + B * p2 * p3 := by rw [← h1]; ring
    nlinarith
  have hlin_eq : (A * p2 - B) * p3 = B * p2 + B - 14 := by
    have h1 : (A * p2 - B) * p3 + B * p3 = A * p2 * p3 := by
      rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt hAp_gt_B)]
    have h2 : A * p2 * p3 + B * p2 * p3 = 2 * (d0 * (p2 * p3)) := by
      have : A + B = 2 * d0 := by omega
      calc A * p2 * p3 + B * p2 * p3 = (A + B) * (p2 * p3) := by ring
        _ = 2 * d0 * (p2 * p3) := by rw [this]
        _ = 2 * (d0 * (p2 * p3)) := by ring
    have h3 : B * ((p2 + 1) * (p3 + 1)) = B * p2 * p3 + B * p3 + B * p2 + B := by ring
    omega
  have hmod0 : (B * p2 + B - 14) % (A * p2 - B) = 0 := by rw [← hlin_eq, Nat.mul_mod_right]
  have hquad_raw : d0 * p2 * (B * p2 + B - 14) < BOUND * (A * p2 - B) := by
    have h1 : d0 * p2 * ((A * p2 - B) * p3) = (A * p2 - B) * (d0 * (p2 * p3)) := by ring
    have h2 : (A * p2 - B) * (d0 * (p2 * p3)) < (A * p2 - B) * BOUND :=
      Nat.mul_lt_mul_of_pos_left hbd (by omega)
    rw [hlin_eq] at h1; linarith
  have hBA_lt : d0 * (B - 14) < BOUND * A := by
    have h1 : d0 * p2 * (B * p2 + B - 14) = d0 * B * p2 * p2 + d0 * (B - 14) * p2 := by
      have : B * p2 + B - 14 = B * p2 + (B - 14) := by omega
      rw [this]; ring
    have h2 : BOUND * (A * p2 - B) ≤ BOUND * (A * p2) := Nat.mul_le_mul_left BOUND (Nat.sub_le _ _)
    have h2' : BOUND * (A * p2) = BOUND * A * p2 := by ring
    have h3 : d0 * (B - 14) * p2 < BOUND * A * p2 := by omega
    exact Nat.lt_of_mul_lt_mul_right h3
  set c2 := d0 * B
  set c1 := BOUND * A - d0 * (B - 14)
  set c0 := BOUND * B
  have hc2_pos : 0 < c2 := Nat.mul_pos hd0_pos hB_pos
  have hquad : c2 * p2 * p2 + c0 < c1 * p2 := by
    have h1 : d0 * p2 * (B * p2 + B - 14) = c2 * p2 * p2 + d0 * (B - 14) * p2 := by
      have : B * p2 + B - 14 = B * p2 + (B - 14) := by omega
      rw [this]; ring
    have h2 : BOUND * (A * p2 - B) + c0 = BOUND * A * p2 := by
      have : BOUND * (A * p2 - B) + BOUND * B = BOUND * (A * p2 - B + B) := by ring
      rw [this, Nat.sub_add_cancel (Nat.le_of_lt hAp_gt_B)]; ring
    have h3 : c1 * p2 + d0 * (B - 14) * p2 = BOUND * A * p2 := by
      rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt hBA_lt)]
    omega
  have hdisc_pos : 4 * c2 * c0 < c1 * c1 := by
    have hsq : (2 * c2 * p2 : ℤ) ^ 2 - 4 * c2 * c1 * p2 + c1 ^ 2 = (2 * c2 * p2 - c1 : ℤ) ^ 2 := by ring
    have hnn : (0 : ℤ) ≤ (2 * c2 * p2 - c1 : ℤ) ^ 2 := sq_nonneg _
    have hqz : (c2 : ℤ) * p2 * p2 + c0 < c1 * p2 := by exact_mod_cast hquad
    have hc2z : (0 : ℤ) < c2 := by exact_mod_cast hc2_pos
    have h4 : (4 : ℤ) * c2 * c0 < c1 * c1 := by nlinarith only [hsq, hnn, hqz, hc2z]
    exact_mod_cast h4
  set sd := Nat.sqrt (c1 * c1 - 4 * c2 * c0)
  have hsd_lt : c1 * c1 - 4 * c2 * c0 < (sd + 1) * (sd + 1) := Nat.lt_succ_sqrt _
  have habs_le : (2 * c2 * p2 ≤ c1 + sd) ∧ (c1 ≤ 2 * c2 * p2 + sd) := by
    have hqz : (c2 : ℤ) * p2 * p2 + c0 < c1 * p2 := by exact_mod_cast hquad
    have hc2z : (0 : ℤ) < c2 := by exact_mod_cast hc2_pos
    have hsdz : (c1 : ℤ) * c1 - 4 * c2 * c0 < ((sd : ℤ) + 1) * ((sd : ℤ) + 1) := by
      have : (c1 * c1 - 4 * c2 * c0 : ℕ) < (sd + 1) * (sd + 1) := hsd_lt
      have hle : 4 * c2 * c0 ≤ c1 * c1 := Nat.le_of_lt hdisc_pos
      zify [hle] at this; linarith
    have hdiff_sq : (2 * (c2 : ℤ) * p2 - c1) ^ 2 < ((sd : ℤ) + 1) ^ 2 := by nlinarith only [hqz, hc2z, hsdz]
    have hsd0 : (0 : ℤ) ≤ (sd : ℤ) + 1 := by omega
    have h1 : 2 * (c2 : ℤ) * p2 - c1 < (sd : ℤ) + 1 := by nlinarith only [hdiff_sq, hsd0]
    have h2 : c1 - 2 * (c2 : ℤ) * p2 < (sd : ℤ) + 1 := by nlinarith only [hdiff_sq, hsd0]
    exact ⟨by exact_mod_cast (show (2 * (c2 : ℤ) * p2) ≤ c1 + sd by omega),
           by exact_mod_cast (show (c1 : ℤ) ≤ 2 * (c2 : ℤ) * p2 + sd by omega)⟩
  have hp2_lo1 : B / A + 1 ≤ p2 := by
    have hdm := Nat.div_add_mod B A
    have hmlt := Nat.mod_lt B hA_pos
    by_contra hlt; have : p2 ≤ B / A := by omega
    have : A * p2 ≤ A * (B / A) := Nat.mul_le_mul_left A this
    omega
  have hp2_lo2 : (c1 - sd) / (2 * c2) ≤ p2 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < 2 * c2)]; omega
  have hp2_hi1 : p2 ≤ Nat.sqrt (BOUND / d0) := by
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le hd0_pos]
    have h1 : p2 * p2 * d0 ≤ d0 * (p2 * p3) := by
      calc p2 * p2 * d0 = d0 * (p2 * p2) := by ring
        _ ≤ d0 * (p2 * p3) := Nat.mul_le_mul_left d0 (Nat.mul_le_mul_left p2 (Nat.le_of_lt hp23))
    omega
  have hp2_hi2 : p2 ≤ (2 * B + B / 701) / A := by
    rw [Nat.le_div_iff_mul_le hA_pos]
    have h1 : (A * p2 - B) * p2 < B * p2 + B := by
      have : (A * p2 - B) * p2 < (A * p2 - B) * p3 := Nat.mul_lt_mul_of_pos_left hp23 (by omega)
      omega
    have h2 : A * p2 * p2 < 2 * B * p2 + B := by
      have ha : (A * p2 - B) * p2 + B * p2 = A * p2 * p2 := by
        rw [← add_mul, Nat.sub_add_cancel (Nat.le_of_lt hAp_gt_B)]
      have hb : 2 * B * p2 = B * p2 + B * p2 := by ring
      omega
    have h3 : 701 * (A * p2) ≤ 701 * (2 * B) + B := by
      by_contra hgt
      have h4 : 701 * (2 * B) + B + 1 ≤ 701 * (A * p2) := by omega
      have h5 : (701 * (2 * B) + B + 1) * p2 ≤ 701 * (A * p2) * p2 := Nat.mul_le_mul_right p2 h4
      have h6 : 701 * (A * p2 * p2) < 701 * (2 * B * p2 + B) := Nat.mul_lt_mul_of_pos_left h2 (by decide)
      have h7 : 701 * (A * p2) * p2 = 701 * (A * p2 * p2) := by ring
      have h8 : (701 * (2 * B) + B + 1) * p2 = 701 * (2 * B * p2) + B * p2 + p2 := by ring
      have h9 : 701 * (2 * B * p2 + B) = 701 * (2 * B * p2) + 701 * B := by ring
      have h10 : 701 * B ≤ B * p2 := by rw [mul_comm]; exact Nat.mul_le_mul_left B hp2_701
      omega
    have hdm701 := Nat.div_add_mod B 701
    have hmlt701 := Nat.mod_lt B (by decide : 0 < 701)
    have h4 : p2 * A = A * p2 := by ring
    omega
  have hp2_hi3 : p2 ≤ (c1 + sd) / (2 * c2) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * c2)]
    have : p2 * (2 * c2) = 2 * c2 * p2 := by ring
    omega
  set pLo := max (max (B / A + 1) ((c1 - sd) / (2 * c2))) minP
  set pHi := min (min (Nat.sqrt (BOUND / d0)) ((2 * B + B / 701) / A)) ((c1 + sd) / (2 * c2))
  have hp2_lo : pLo ≤ p2 := max_le (max_le hp2_lo1 hp2_lo2) hminP
  have hp2_hi : p2 ≤ pHi := le_min (le_min hp2_hi1 hp2_hi2) hp2_hi3
  unfold checkRem2Linear at hchk
  dsimp only at hchk
  rw [if_neg hnot_def, if_neg (by omega : ¬ (BOUND * A ≤ d0 * (B - 14))),
      if_neg (by omega : ¬ (c1 * c1 ≤ 4 * c2 * c0)),
      if_neg (by omega : ¬ (pHi < pLo))] at hchk
  have hAB_lo : B < A * pLo := by
    have h1 : B / A + 1 ≤ pLo := le_trans (le_max_left _ _) (le_max_left _ _)
    have hdm := Nat.div_add_mod B A
    have hmlt := Nat.mod_lt B hA_pos
    have : A * (B / A + 1) ≤ A * pLo := Nat.mul_le_mul_left A h1
    have : A * (B / A + 1) = A * (B / A) + A := by ring
    omega
  have hp2_mod3_ne0 : p2 % 3 ≠ 0 := fun h0 => by
    rcases hp2P.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
  have hp2_3_1 : p2 % 3 = 1 := by omega
  have hp2_2_1 : p2 % 2 = 1 := by rcases hp2Odd with ⟨m, hm⟩; omega
  have hp2_mod6 : p2 % 6 = 1 := by omega
  exact checkLinearRes_sound hchk (by decide) hp2_lo hp2_hi hp2_mod6 hAB_lo (by omega) hmod0

-- rem = 3 checker (walks p1 < 1493 in primes701)
private def checkExpRem3 (p : ℕ) (rest : List ℕ) (d0 s0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pa, sp =>
    if BOUND ≤ d0 * pa * (p + 2) * (p + 4) then true
    else
      let ok :=
        if bad352397 sp then true
        else checkRem2High rest (d0 * pa) (s0 * sp) && checkRem2Linear (d0 * pa) (s0 * sp) (p + 2)
      if !ok then false
      else checkExpRem3 p rest d0 s0 fuel (pa * p) (sp + pa * p)

private lemma checkExpRem3_sound {p : ℕ} {rest : List ℕ} {d0 s0 : ℕ} (hp : 701 ≤ p) :
    ∀ (fuel e : ℕ),
      checkExpRem3 p rest d0 s0 fuel (p ^ e) (sigmaPE p e) = true →
      ∀ a, e ≤ a → a < e + fuel → d0 * p ^ a * (p + 2) * (p + 4) < BOUND →
        sigmaPE p a % 3 ≠ 0 → sigmaPE p a % 5 ≠ 0 → sigmaPE p a % 23 ≠ 0 → sigmaPE p a % 97 ≠ 0 →
        checkRem2High rest (d0 * p ^ a) (s0 * sigmaPE p a) = true ∧
        checkRem2Linear (d0 * p ^ a) (s0 * sigmaPE p a) (p + 2) = true
  | 0, _, hchk, _, _, _, _, _, _, _, _ => by simp [checkExpRem3] at hchk
  | fuel + 1, e, hchk, a, hae, halt, hbd, h3, h5, h23, h97 => by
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
          have hb : bad352397 (sigmaPE p a) = false := bad352397_eq_false h3 h5 h23 h97
          simpa only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] using hok
        · have hrec := snd_of_ite_not_false hchk
          have hnext : p ^ e * p = p ^ (e + 1) := by rw [pow_succ]
          rw [hnext] at hrec
          exact checkExpRem3_sound hp fuel (e + 1) hrec a (by omega) (by omega) hbd h3 h5 h23 h97

private def checkRem3 : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => false
  | p :: rest, d0, s0 =>
      if 1493 ≤ p then true
      else if BOUND ≤ d0 * p * (p + 2) * (p + 4) then true
      else if s0 * p * (p + 2) * (p + 4) ≤ 2 * d0 * (p - 1) * (p + 1) * (p + 3) then true
      else
        let ok := checkExpRem3 p rest d0 s0 8 p (1 + p)
        if !ok then false
        else checkRem3 rest d0 s0

private lemma checkRem3_sound (ps : List ℕ) {d0 s0 p1 a1 p2 a2 p3 a3 : ℕ}
    (hchain : checkPrimeChain ps = true)
    (hchk : checkRem3 ps d0 s0 = true)
    (hhd : ∀ p ∈ ps.head?, p ≤ p1)
    (_h3711 : ps = [] → 3711 ≤ p1)
    (hp1_1493 : p1 < 1493)
    (hs0_def : s0 < 2 * d0) (hs0_gt : 14 < s0)
    (hp1P : p1.Prime) (hp1Odd : Odd p1) (hp1_701 : 701 ≤ p1) (ha1 : 1 ≤ a1)
    (hp2P : p2.Prime) (hp2Odd : Odd p2) (hp12 : p1 < p2) (ha2 : 1 ≤ a2)
    (hp3P : p3.Prime) (hp3Odd : Odd p3) (hp23 : p2 < p3) (ha3 : 1 ≤ a3)
    (hbd : d0 * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3)) < BOUND)
    (hdef1 : s0 * sigmaPE p1 a1 < 2 * (d0 * p1 ^ a1))
    (hdef2 : s0 * (sigmaPE p1 a1 * sigmaPE p2 a2) < 2 * (d0 * (p1 ^ a1 * p2 ^ a2)))
    (h1_3 : sigmaPE p1 a1 % 3 ≠ 0) (h1_5 : sigmaPE p1 a1 % 5 ≠ 0)
    (h1_23 : sigmaPE p1 a1 % 23 ≠ 0) (h1_97 : sigmaPE p1 a1 % 97 ≠ 0)
    (h2_3 : sigmaPE p2 a2 % 3 ≠ 0) (h2_5 : sigmaPE p2 a2 % 5 ≠ 0)
    (h2_23 : sigmaPE p2 a2 % 23 ≠ 0) (h2_97 : sigmaPE p2 a2 % 97 ≠ 0)
    (h3_3 : sigmaPE p3 a3 % 3 ≠ 0) (h3_5 : sigmaPE p3 a3 % 5 ≠ 0)
    (h3_23 : sigmaPE p3 a3 % 23 ≠ 0) (h3_97 : sigmaPE p3 a3 % 97 ≠ 0)
    (heq : s0 * (sigmaPE p1 a1 * (sigmaPE p2 a2 * sigmaPE p3 a3)) =
      2 * (d0 * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3))) + 14) :
    False := by
  induction ps with
  | nil =>
      simp [checkRem3] at hchk
  | cons p rest ih =>
      have hp_le : p ≤ p1 := hhd p rfl
      have hp2_ge : p1 + 2 ≤ p2 := by rcases hp1Odd with ⟨x, hx⟩; rcases hp2Odd with ⟨y, hy⟩; omega
      have hp3_ge : p2 + 2 ≤ p3 := by rcases hp2Odd with ⟨x, hx⟩; rcases hp3Odd with ⟨y, hy⟩; omega
      have hp_ge2 : 2 ≤ p := checkPrimeChain_head_ge2 hchain
      simp only [checkRem3] at hchk
      have hnot_1493 : ¬ (1493 ≤ p) := by omega
      have hnot_bd : ¬ (BOUND ≤ d0 * p * (p + 2) * (p + 4)) := by
        have h1 : p * ((p + 2) * (p + 4)) ≤ p1 ^ a1 * (p2 ^ a2 * p3 ^ a3) :=
          Nat.mul_le_mul (le_trans hp_le (Nat.le_self_pow (by omega) p1))
            (Nat.mul_le_mul (le_trans (by omega) (Nat.le_self_pow (by omega) p2))
              (le_trans (by omega) (Nat.le_self_pow (by omega) p3)))
        have h2 : d0 * p * (p + 2) * (p + 4) ≤ d0 * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3)) := by
          calc d0 * p * (p + 2) * (p + 4) = d0 * (p * ((p + 2) * (p + 4))) := by ring
            _ ≤ d0 * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3)) := Nat.mul_le_mul_left d0 h1
        omega
      have hnot_ab : ¬ (s0 * p * (p + 2) * (p + 4) ≤ 2 * d0 * (p - 1) * (p + 1) * (p + 3)) := fun hab_bad =>
        abundancy_contradiction_3 (a2 := a1) (a3 := a2) (a4 := a3) hp_ge2 hp_le hp2_ge hp3_ge hp1P hp2P hp3P
          (by omega) hab_bad
      simp only [hnot_1493, hnot_bd, hnot_ab, ↓reduceIte] at hchk
      have hok := fst_of_ite_not_false hchk
      have hrec_chk := snd_of_ite_not_false hchk
      by_cases hpeq : p1 = p
      · subst hpeq
        have hd0_pos : 0 < d0 := by omega
        have ha1_lt9 : a1 < 9 := by
          by_contra hge9
          have h1 : 701 ^ 8 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_left hp1_701 8) (Nat.pow_le_pow_right hp1P.pos (by omega))
          have h2 : BOUND ≤ 701 ^ 8 := by decide +kernel
          have h3 : p1 ^ a1 ≤ d0 * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3)) :=
            le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_le_of_lt (Nat.mul_pos (pow_pos hp2P.pos a2) (pow_pos hp3P.pos a3))))
              (Nat.le_mul_of_pos_left _ hd0_pos)
          omega
        have hbd_a1 : d0 * p1 ^ a1 * (p1 + 2) * (p1 + 4) < BOUND := by
          have h1 : (p1 + 2) * (p1 + 4) ≤ p2 ^ a2 * p3 ^ a3 :=
            Nat.mul_le_mul (le_trans hp2_ge (Nat.le_self_pow (by omega) p2))
              (le_trans (by omega) (Nat.le_self_pow (by omega) p3))
          have h2 : d0 * p1 ^ a1 * (p1 + 2) * (p1 + 4) ≤ d0 * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3)) := by
            calc d0 * p1 ^ a1 * (p1 + 2) * (p1 + 4) = d0 * (p1 ^ a1 * ((p1 + 2) * (p1 + 4))) := by ring
              _ ≤ d0 * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3)) := Nat.mul_le_mul_left d0 (Nat.mul_le_mul_left _ h1)
          omega
        have hok' : checkExpRem3 p1 rest d0 s0 8 (p1 ^ 1) (sigmaPE p1 1) = true := by
          simpa [sigmaPE, pow_one] using hok
        have hpair := checkExpRem3_sound hp1_701 8 1 hok' a1 ha1 (by omega) hbd_a1 h1_3 h1_5 h1_23 h1_97
        have hnext_hd : ∀ q ∈ rest.head?, q ≤ p2 := by
          intro q hq; cases rest with
          | nil => simp at hq
          | cons q0 rrest =>
            simp only [List.head?_cons, Option.mem_some_iff] at hq; subst hq
            exact checkPrimeChain_next hchain hp2P (by omega) (by omega)
        have hnext_nil : rest = [] → 3711 ≤ p2 := by
          intro hnil; subst hnil
          have hp3709 := checkPrimeChain_singleton hchain; omega
        by_cases hhigh : 2 ≤ a2 ∨ 2 ≤ a3
        · exact checkRem2High_sound rest (checkPrimeChain_tail hchain) hpair.1 hnext_hd hnext_nil
            hdef1 (lt_of_lt_of_le hs0_gt (Nat.le_mul_of_pos_right s0 (sigmaPE_pos p1 a1))) hp2P hp2Odd (by omega) ha2 hp3P hp3Odd hp23 ha3
            hhigh (by rw [mul_assoc]; exact hbd) (by convert hdef2 using 1 <;> ring)
            h2_3 h2_5 h2_23 h2_97 h3_3 h3_5 h3_23 h3_97 (by convert heq using 1 <;> ring)
        · have ha2_1 : a2 = 1 := by omega
          have ha3_1 : a3 = 1 := by omega
          subst ha2_1; subst ha3_1
          have hs2 : sigmaPE p2 1 = p2 + 1 := by simp [sigmaPE]; ring
          have hs3 : sigmaPE p3 1 = p3 + 1 := by simp [sigmaPE]; ring
          simp only [hs2, hs3, pow_one] at hbd h2_3 heq
          exact checkRem2Linear_sound hpair.2 hp2_ge hdef1 (lt_of_lt_of_le hs0_gt (Nat.le_mul_of_pos_right s0 (sigmaPE_pos p1 a1)))
            hp2P hp2Odd (by omega) hp23 (by rw [mul_assoc]; exact hbd) h2_3 (by convert heq using 1 <;> ring)
      · have hnext_hd : ∀ q ∈ rest.head?, q ≤ p1 := by
          intro q hq; cases rest with
          | nil => simp at hq
          | cons q0 rrest =>
            simp only [List.head?_cons, Option.mem_some_iff] at hq; subst hq
            exact checkPrimeChain_next hchain hp1P hp_le hpeq
        have hnext_nil : rest = [] → 3711 ≤ p1 := by
          intro hnil; subst hnil
          have hp3709 := checkPrimeChain_singleton hchain
          rcases hp1Odd with ⟨m, hm⟩; omega
        exact ih (checkPrimeChain_tail hchain) hrec_chk hnext_hd hnext_nil

/- ### Section 4: Base Seed, 8 Admissible Pairs, Kernel Certificates & Main Theorem -/

private def seed18 : List ℕ := [1, 3, 5, 7, 15, 21, 23]
private def ev18 : List ℕ := [2, 14]

private lemma seed18_ok : checkInc seed18 = true ∧ checkSeedG1 seed18 18 ev18 = true := by decide +kernel

private def baseM (e23 e97 : ℕ) : ℕ := 525 * 23 ^ e23 * 97 ^ e97
private def baseS (e23 e97 : ℕ) : ℕ := 992 * sigmaPE 23 e23 * sigmaPE 97 e97

private def checkBaseDivs (base : List (ℕ × ℕ)) : Bool :=
  let M' := (base.map fun x => x.1 ^ x.2).prod
  let big := sortList ((divsOfList base).filter fun x => !seed18.contains x && decide (x < M'))
  checkInc big &&
  seed18.all (fun a => decide (M' % a = 0) && decide (a < M')) &&
  big.all (fun x => !seed18.contains x && decide (x < M') && decide (M' % x = 0)) &&
  checkStep 18 seed18.sum big &&
  decide (26800000 ≤ seed18.sum + big.sum) &&
  decide (3 * M' ≤ 4 * (seed18.sum + big.sum))

private lemma checkBaseDivs_sound {base : List (ℕ × ℕ)} (hchk : checkBaseDivs base = true) :
    let M' := (base.map fun x => x.1 ^ x.2).prod
    ∃ A : Finset ℕ, seed18.toFinset ⊆ A ∧
      (∀ x ∈ A, x ∣ M' ∧ x < M') ∧
      Covered A 18 1 ∧ 26800000 ≤ ∑ x ∈ A, x ∧ 3 * M' ≤ 4 * ∑ x ∈ A, x := by
  have hsd := checkSeedG1_sound seed18_ok.1 seed18_ok.2
  set M' := (base.map fun x => x.1 ^ x.2).prod
  set big := sortList ((divsOfList base).filter fun x => !seed18.contains x && decide (x < M'))
  simp only [checkBaseDivs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hinc, hseedD⟩, hbigD⟩, hstep⟩, h26⟩, hrat⟩
  have hnd : big.Nodup := (pairwise_lt_of_checkInc hinc).imp (fun hlt => Nat.ne_of_lt hlt)
  have hdisj : ∀ x ∈ big, x ∉ seed18.toFinset := by
    intro x hx hm
    have h1 := (hbigD x hx).1.1
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
    exact h1 (List.mem_toFinset.mp hm)
  have hcov := covered_of_checkStep_G1 hsd.1 hsd.2.2.1 hnd hdisj (by rw [hsd.2.1]; exact hstep)
  refine ⟨seed18.toFinset ∪ big.toFinset, Finset.subset_union_left, ?_, hcov.1, ?_, ?_⟩
  · intro x hx; rw [Finset.mem_union] at hx
    rcases hx with hs | hb
    · have h1 := hseedD x (List.mem_toFinset.mp hs)
      exact ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩
    · have h1 := hbigD x (List.mem_toFinset.mp hb)
      exact ⟨Nat.dvd_of_mod_eq_zero h1.2, h1.1.2⟩
  · rw [hcov.2, hsd.2.1]; exact h26
  · rw [hcov.2, hsd.2.1]; exact hrat

private def pairs8 : List (ℕ × ℕ) :=
  [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1), (4, 2), (5, 1)]

private lemma checkBaseDivs_pairs8 :
    pairs8.all (fun p => checkBaseDivs [(3, 1), (5, 2), (7, 1), (23, p.1), (97, p.2)]) = true := by
  decide +kernel

private lemma mem_pairs8_of_bound {e23 e97 : ℕ}
    (he23 : 2 ≤ e23) (he97 : 1 ≤ e97)
    (hbd : baseM e23 e97 * (701 * 709 * 719) < BOUND) :
    (e23, e97) ∈ pairs8 := by
  have he23_le : e23 ≤ 5 := by
    by_contra hgt
    have h1 : baseM 6 1 * (701 * 709 * 719) ≤ baseM e23 e97 * (701 * 709 * 719) := by
      unfold baseM
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left 525 (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.le_self_pow (by omega) 97))
    have h2 : BOUND ≤ baseM 6 1 * (701 * 709 * 719) := by decide +kernel
    omega
  have he97_le : e97 ≤ 3 := by
    by_contra hgt
    have h1 : baseM 2 4 * (701 * 709 * 719) ≤ baseM e23 e97 * (701 * 709 * 719) := by
      unfold baseM
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left 525 (Nat.pow_le_pow_right (by decide) he23))
        (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : BOUND ≤ baseM 2 4 * (701 * 709 * 719) := by decide +kernel
    omega
  have hall : (List.range 4).all (fun i => (List.range 3).all fun j =>
      decide (BOUND ≤ baseM (i + 2) (j + 1) * (701 * 709 * 719)) ||
      pairs8.contains (i + 2, j + 1)) = true := by decide +kernel
  have h1 := (List.all_eq_true.mp hall) (e23 - 2) (List.mem_range.mpr (by omega))
  have h2 := (List.all_eq_true.mp h1) (e97 - 1) (List.mem_range.mpr (by omega))
  rw [show e23 - 2 + 2 = e23 by omega, show e97 - 1 + 1 = e97 by omega] at h2
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h2
  rcases h2 with hge | hmem
  · omega
  · exact hmem

private lemma dfs_2_1 : checkRem3 primes701 (baseM 2 1) (baseS 2 1) = true := by decide +kernel
private lemma dfs_4_1 : checkRem3 primes701 (baseM 4 1) (baseS 4 1) = true := by decide +kernel

private lemma base_ratio_bound (e23 e97 : ℕ) :
    34650 * baseS e23 e97 < 69161 * baseM e23 e97 := by
  unfold baseS baseM
  have h23 := sigmaPE_lt_ratio (p := 23) (q := 23) (by decide) (le_refl 23) e23
  have h97 := sigmaPE_lt_ratio (p := 97) (q := 97) (by decide) (le_refl 97) e97
  have hprod : 2112 * (sigmaPE 23 e23 * sigmaPE 97 e97) < 2231 * (23 ^ e23 * 97 ^ e97) := by
    calc 2112 * (sigmaPE 23 e23 * sigmaPE 97 e97)
        = (22 * sigmaPE 23 e23) * (96 * sigmaPE 97 e97) := by ring
      _ < (23 * 23 ^ e23) * (96 * sigmaPE 97 e97) :=
          Nat.mul_lt_mul_of_pos_right h23 (Nat.mul_pos (by decide) (sigmaPE_pos 97 e97))
      _ < (23 * 23 ^ e23) * (97 * 97 ^ e97) :=
          Nat.mul_lt_mul_of_pos_left h97 (Nat.mul_pos (by decide) (pow_pos (by decide) e23))
      _ = 2231 * (23 ^ e23 * 97 ^ e97) := by ring
  have h1 : 32 * (34650 * (992 * sigmaPE 23 e23 * sigmaPE 97 e97)) <
      32 * (69161 * (525 * 23 ^ e23 * 97 ^ e97)) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 520800)
    linarith
  exact Nat.lt_of_mul_lt_mul_left h1

private lemma prime_97 : Nat.Prime 97 := by decide +kernel

private theorem r1_h4_r1_h1_cutoff693_main :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro xs ys ⟨hslots, hfold, hlen3⟩ ⟨hP_all, hpw⟩
  dsimp only
  intro hnB hweird hdef
  -- 1. Unpack xs = [(3,1), (5,2), (7,1), (23,e23), (97,e97)] and ys = [(p1,a1), (p2,a2), (p3,a3)]
  have hlen_xs : xs.length = 5 := by simpa using hslots.length_eq.symm
  rcases xs with _ | ⟨⟨_, e3⟩, xs⟩; · simp at hlen_xs
  rcases xs with _ | ⟨⟨_, e5⟩, xs⟩; · simp at hlen_xs
  rcases xs with _ | ⟨⟨_, e7⟩, xs⟩; · simp at hlen_xs
  rcases xs with _ | ⟨⟨_, e23⟩, xs⟩; · simp at hlen_xs
  rcases xs with _ | ⟨⟨_, e97⟩, xs⟩; · simp at hlen_xs
  rcases xs with _ | _; swap; · simp at hlen_xs
  clear hlen_xs
  rcases hslots with _ | ⟨hs3, hslots⟩
  rcases hslots with _ | ⟨hs5, hslots⟩
  rcases hslots with _ | ⟨hs7, hslots⟩
  rcases hslots with _ | ⟨hs23, hslots⟩
  rcases hslots with _ | ⟨hs97, hnil_slots⟩
  clear hnil_slots
  dsimp only at hs3 hs5 hs7 hs23 hs97
  rcases hs3 with ⟨_, rfl, _, he3⟩; have : e3 = 1 := (he3 rfl).symm; subst this; clear he3
  rcases hs5 with ⟨_, rfl, _, he5⟩; have : e5 = 2 := (he5 rfl).symm; subst this; clear he5
  rcases hs7 with ⟨_, rfl, _, he7⟩; have : e7 = 1 := (he7 rfl).symm; subst this; clear he7
  rcases hs23 with ⟨_, rfl, he23, _⟩
  rcases hs97 with ⟨_, rfl, he97, _⟩
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen3
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen3
  rcases ys with _ | ⟨y3, ys⟩; · simp at hlen3
  rcases ys with _ | ⟨_, _⟩
  swap; · simp at hlen3
  clear hlen3
  rcases y1 with ⟨p1, a1⟩; rcases y2 with ⟨p2, a2⟩; rcases y3 with ⟨p3, a3⟩
  dsimp only [List.foldr] at hfold
  rcases hfold with ⟨hp1_693, _, hp1P, hp1Odd, ha1, hp2_ge, _, hp2P, hp2Odd, ha2,
    hp3_ge, _, hp3P, hp3Odd, ha3, _⟩
  have hp1_701 : 701 ≤ p1 := by
    by_contra hlt
    have h693_700 : p1 = 693 ∨ p1 = 695 ∨ p1 = 697 ∨ p1 = 699 := by rcases hp1Odd with ⟨m, hm⟩; omega
    rcases h693_700 with rfl | rfl | rfl | rfl
    · exact not_prime_of_hasSmallFactor (by decide) hp1P
    · exact not_prime_of_hasSmallFactor (by decide) hp1P
    · exact not_prime_of_hasSmallFactor (by decide) hp1P
    · exact not_prime_of_hasSmallFactor (by decide) hp1P
  set base : List (ℕ × ℕ) := [(3, 1), (5, 2), (7, 1), (23, e23), (97, e97)]
  set tail : List (ℕ × ℕ) := [(p1, a1), (p2, a2), (p3, a3)]
  have hpw_ne : (base ++ tail).Pairwise (fun x y => x.1 ≠ y.1) := hpw.imp (fun hlt => Nat.ne_of_lt hlt)
  have hM_eq : (base.map fun x => x.1 ^ x.2).prod = baseM e23 e97 := by
    simp only [base, baseM, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  have hsM_eq : (base.map fun x => sigmaPE x.1 x.2).prod = baseS e23 e97 := by
    simp only [base, baseS, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have h992 : sigmaPE 3 1 * (sigmaPE 5 2 * sigmaPE 7 1) = 992 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 2 * (sigmaPE 7 1 * (sigmaPE 23 e23 * sigmaPE 97 e97)))
        = (sigmaPE 3 1 * (sigmaPE 5 2 * sigmaPE 7 1)) * (sigmaPE 23 e23 * sigmaPE 97 e97) := by ring
      _ = 992 * (sigmaPE 23 e23 * sigmaPE 97 e97) := by rw [h992]
      _ = 992 * sigmaPE 23 e23 * sigmaPE 97 e97 := by ring
  set n := ((base ++ tail).map fun x : ℕ × ℕ => x.1 ^ x.2).prod
  set P := p1 ^ a1 * (p2 ^ a2 * p3 ^ a3)
  set S := sigmaPE p1 a1 * (sigmaPE p2 a2 * sigmaPE p3 a3)
  have hn_eq : n = baseM e23 e97 * P := by
    simp only [n, tail, P, List.map_append, List.prod_append, hM_eq, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
  have hsig_n : ∑ m ∈ n.divisors, m = baseS e23 e97 * S := by
    have h1 := sum_divisors_pair_list (base ++ tail) hP_all hpw_ne
    have hprod_eq : ((base ++ tail).map fun x : ℕ × ℕ => x.1 ^ x.2).prod = n := rfl
    rw [hprod_eq, List.map_append, List.prod_append, hsM_eq] at h1
    simpa only [tail, S, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using h1
  have hodd_base : Odd (baseM e23 e97) := by
    unfold baseM
    exact ((show Odd 525 from ⟨262, by decide⟩).mul (Odd.pow ⟨11, by decide⟩)).mul (Odd.pow ⟨48, by decide⟩)
  have hn_odd : Odd n := by rw [hn_eq]; exact hodd_base.mul (hp1Odd.pow.mul (hp2Odd.pow.mul hp3Odd.pow))
  have hn_pos : 0 < n := hn_odd.pos
  have hdiv_split : ∑ m ∈ n.divisors, m = (∑ m ∈ n.properDivisors, m) + n := by
    rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
    exact add_comm _ _
  have hab_n : 2 * n < ∑ m ∈ n.divisors, m := by
    have hAb : n < ∑ m ∈ n.properDivisors, m := hweird.1; omega
  have hnot_pp : ¬ ∃ B ⊆ n.properDivisors, ∑ m ∈ B, m = n :=
    fun ⟨B, hBs, hBe⟩ => hweird.2 ⟨hn_pos, B, hBs, hBe⟩
  -- 2. Abundancy cap: p1 < 1493
  have hp1_lt1493 : p1 < 1493 := by
    by_contra hge
    have hp1_1493 : 1493 ≤ p1 := by omega
    have hbr := base_ratio_bound e23 e97
    have hhab' : 2 * (baseM e23 e97 * P) < baseS e23 e97 * S := by rw [← hn_eq, ← hsig_n]; exact hab_n
    have h3bad : baseS e23 e97 * 1493 * 1495 * 1497 ≤ 2 * baseM e23 e97 * 1492 * 1494 * 1496 := by
      have hnum : 69161 * 1493 * 1495 * 1497 ≤ 2 * 34650 * 1492 * 1494 * 1496 := by decide +kernel
      have h1 : 34650 * (baseS e23 e97 * 1493 * 1495 * 1497) ≤
          34650 * (2 * baseM e23 e97 * 1492 * 1494 * 1496) := by
        calc 34650 * (baseS e23 e97 * 1493 * 1495 * 1497)
            = (34650 * baseS e23 e97) * (1493 * 1495 * 1497) := by ring
          _ ≤ (69161 * baseM e23 e97) * (1493 * 1495 * 1497) := Nat.mul_le_mul_right _ (Nat.le_of_lt hbr)
          _ = baseM e23 e97 * (69161 * 1493 * 1495 * 1497) := by ring
          _ ≤ baseM e23 e97 * (2 * 34650 * 1492 * 1494 * 1496) := Nat.mul_le_mul_left _ hnum
          _ = 34650 * (2 * baseM e23 e97 * 1492 * 1494 * 1496) := by ring
      exact Nat.le_of_mul_le_mul_left h1 (by decide)
    exact abundancy_contradiction_3 (P := 1493) (by decide) hp1_1493 hp2_ge hp3_ge hp1P hp2P hp3P hhab' h3bad
  -- 3. Base pair membership & 3-prime multiplicative coverage lifting
  have hP_ge_min : 701 * 709 * 719 ≤ P := by
    have hlen_tail : tail.length = 3 := rfl
    have hstep := prime_step_list (ps := primes701) (ys := tail) checkPrimeChain_primes701
      (by rw [hlen_tail]; exact primes701_len_ge3)
      (fun y hy => by
        simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl <;> exact ⟨‹_›, by omega⟩)
      (by
        simp only [tail, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, and_true]
        refine ⟨fun x hx => ?_, fun x hx => ?_, fun _ h => by cases h⟩
        · rcases hx with rfl | rfl <;> dsimp only <;> omega
        · rcases hx with rfl; dsimp only; omega)
      (fun p hp y hy => by
        rw [primes701_head] at hp; simp only [Option.mem_some_iff] at hp; subst hp
        simp only [tail, List.head?_cons, Option.mem_some_iff] at hy; subst hy; exact hp1_701)
    have htk : (primes701.take tail.length).prod = 701 * 709 * 719 := by rw [hlen_tail]; exact primes701_take3_prod
    rw [htk] at hstep
    simpa only [tail, P, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using hstep
  have hmem8 : (e23, e97) ∈ pairs8 := mem_pairs8_of_bound he23 he97 (by
    rw [hn_eq] at hnB; exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hP_ge_min) hnB)
  have hdiv_chk : checkBaseDivs base = true := (List.all_eq_true.mp checkBaseDivs_pairs8) (e23, e97) hmem8
  obtain ⟨A0, hseedSub, hA0dvd, hA0cov, hA0_26, hA0_rat⟩ := checkBaseDivs_sound hdiv_chk
  rw [hM_eq] at hA0dvd hA0_rat
  have hM_ge : 26939325 ≤ baseM e23 e97 := by
    rw [show (26939325 : ℕ) = 525 * 23 ^ 2 * 97 by norm_num]; unfold baseM
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 525 (Nat.pow_le_pow_right (by decide) he23))
      (Nat.le_self_pow (by omega) 97)
  have hcop_base : ∀ q, q.Prime → 701 ≤ q → Nat.Coprime (baseM e23 e97) q := by
    intro q hqP hq701; unfold baseM
    have h525 : (525 : ℕ) = 3 * 5 ^ 2 * 7 := by decide
    rw [h525]
    exact (((((Nat.coprime_primes (by decide) hqP).mpr (by omega)).mul_left
      (Nat.Coprime.pow_left 2 ((Nat.coprime_primes (by decide) hqP).mpr (by omega)))).mul_left
      ((Nat.coprime_primes (by decide) hqP).mpr (by omega))).mul_left
      (Nat.Coprime.pow_left e23 ((Nat.coprime_primes (by decide) hqP).mpr (by omega)))).mul_left
      (Nat.Coprime.pow_left e97 ((Nat.coprime_primes prime_97 hqP).mpr (by omega)))
  have hmp1 := mulPowSet_props (fun a ha => (hA0dvd a ha).1) (fun a ha => (hA0dvd a ha).2)
    (hcop_base p1 hp1P hp1_701) hp1P hA0cov (by omega) (by omega) a1
  set d1 := baseM e23 e97 * p1 ^ a1
  set A1 := mulPowSet A0 p1 a1
  have hd1_ge : 18884466825 ≤ d1 := by
    calc 18884466825 = 26939325 * 701 := by norm_num
      _ ≤ baseM e23 e97 * p1 ^ a1 := Nat.mul_le_mul hM_ge (le_trans hp1_701 (Nat.le_self_pow (by omega) p1))
  have hA1_26 : 26800000 ≤ ∑ x ∈ A1, x := by
    rw [hmp1.2.1]; exact le_trans hA0_26 (Nat.le_mul_of_pos_right _ (sigmaPE_pos p1 a1))
  have hA1_rat : 3 * d1 ≤ 4 * ∑ x ∈ A1, x := by
    rw [hmp1.2.1]
    calc 3 * (baseM e23 e97 * p1 ^ a1) = (3 * baseM e23 e97) * p1 ^ a1 := by ring
      _ ≤ (4 * ∑ a ∈ A0, a) * p1 ^ a1 := Nat.mul_le_mul_right _ hA0_rat
      _ ≤ (4 * ∑ a ∈ A0, a) * sigmaPE p1 a1 := Nat.mul_le_mul_left _ (sigmaPE_ge_pow p1 a1)
      _ = 4 * ((∑ a ∈ A0, a) * sigmaPE p1 a1) := by ring
  have hp2_cap : p2 ≤ 230116 := by
    by_contra hgt
    have h1 : 230117 ^ 2 ≤ p2 ^ a2 * p3 ^ a3 := by
      calc 230117 ^ 2 = 230117 * 230117 := by ring
        _ ≤ p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul (le_trans (by omega) (Nat.le_self_pow (by omega) p2))
            (le_trans (by omega) (Nat.le_self_pow (by omega) p3))
    have h2 : 18884466825 * 230117 ^ 2 ≤ n := by
      rw [hn_eq]; change 18884466825 * 230117 ^ 2 ≤ baseM e23 e97 * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3))
      rw [← mul_assoc]; exact Nat.mul_le_mul hd1_ge h1
    have h3 : BOUND ≤ 18884466825 * 230117 ^ 2 := by decide +kernel
    omega
  have hcop_d1_p2 : Nat.Coprime d1 p2 :=
    (hcop_base p2 hp2P (by omega)).mul_left (Nat.Coprime.pow_left a1 ((Nat.coprime_primes hp1P hp2P).mpr (by omega)))
  have hmp2 := mulPowSet_props (fun a ha => (hmp1.1 a ha).1) (fun a ha => (hmp1.1 a ha).2)
    hcop_d1_p2 hp2P hmp1.2.2 (by omega) (by omega) a2
  set d2 := d1 * p2 ^ a2
  set A2 := mulPowSet A1 p2 a2
  have hd2_ge : 13389086978925 ≤ d2 := by
    have hp2_709 : 709 ≤ p2 := by
      by_contra hlt
      have h703_707 : p2 = 703 ∨ p2 = 705 ∨ p2 = 707 := by rcases hp2Odd with ⟨m, hm⟩; omega
      rcases h703_707 with rfl | rfl | rfl
      · exact not_prime_of_hasSmallFactor (by decide) hp2P
      · exact not_prime_of_hasSmallFactor (by decide) hp2P
      · exact not_prime_of_hasSmallFactor (by decide) hp2P
    calc 13389086978925 = 18884466825 * 709 := by norm_num
      _ ≤ d1 * p2 ^ a2 := Nat.mul_le_mul hd1_ge (le_trans hp2_709 (Nat.le_self_pow (by omega) p2))
  have hA2_26 : 26800000 ≤ ∑ x ∈ A2, x := by
    rw [hmp2.2.1]; exact le_trans hA1_26 (Nat.le_mul_of_pos_right _ (sigmaPE_pos p2 a2))
  have hA2_rat : 3 * d2 ≤ 4 * ∑ x ∈ A2, x := by
    rw [hmp2.2.1]
    calc 3 * (d1 * p2 ^ a2) = (3 * d1) * p2 ^ a2 := by ring
      _ ≤ (4 * ∑ a ∈ A1, a) * p2 ^ a2 := Nat.mul_le_mul_right _ hA1_rat
      _ ≤ (4 * ∑ a ∈ A1, a) * sigmaPE p2 a2 := Nat.mul_le_mul_left _ (sigmaPE_ge_pow p2 a2)
      _ = 4 * ((∑ a ∈ A1, a) * sigmaPE p2 a2) := by ring
  have hp3_cap : p3 ≤ 74687691 := by
    by_contra hgt
    have h1 : 74687692 ≤ p3 ^ a3 := le_trans (by omega) (Nat.le_self_pow (by omega) p3)
    have h2 : 13389086978925 * 74687692 ≤ n := by
      have : n = d2 * p3 ^ a3 := by rw [hn_eq]; simp only [d2, d1, P]; ring
      rw [this]; exact Nat.mul_le_mul hd2_ge h1
    have h3 : BOUND ≤ 13389086978925 * 74687692 := by decide +kernel
    omega
  have hcop_d2_p3 : Nat.Coprime d2 p3 :=
    ((hcop_base p3 hp3P (by omega)).mul_left (Nat.Coprime.pow_left a1 ((Nat.coprime_primes hp1P hp3P).mpr (by omega)))).mul_left
      (Nat.Coprime.pow_left a2 ((Nat.coprime_primes hp2P hp3P).mpr (by omega)))
  have hmp3 := mulPowSet_props (fun a ha => (hmp2.1 a ha).1) (fun a ha => (hmp2.1 a ha).2)
    hcop_d2_p3 hp3P hmp2.2.2 (by omega) (by omega) a3
  set A3 := mulPowSet A2 p3 a3
  have hn_eq_d2 : n = d2 * p3 ^ a3 := by rw [hn_eq]; simp only [d2, d1, P]; ring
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
  have hcov_n : Covered n.properDivisors 18 1 :=
    covered_add_rest hA3_sub hmp3.2.2 (by
      rw [hmp3.2.1]; have := le_trans hA2_26 (Nat.le_mul_of_pos_right _ (sigmaPE_pos p3 a3)); omega)
      h3r hA3_rat (by rw [hn_eq]; exact le_trans hM_ge (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by norm_num) hP_ge_min)))
  -- 4. Force Δ ∈ {2, 14}, prune 6 of 8 pairs via 3,5 ∤ σ(n), force Δ = 14 uniquely via 7 ∣ σ(M)!
  set Δ := (∑ m ∈ n.divisors, m) - 2 * n
  have hΔ_le17 : Δ ≤ 17 := by
    by_contra hgt
    have hn_ge18 : 18 ≤ n := by rw [hn_eq]; have := le_trans hM_ge (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by norm_num) hP_ge_min)); omega
    exact hnot_pp (hcov_n.2.1 n hn_ge18 (by omega))
  have hseed_sub_n : seed18.toFinset ⊆ n.properDivisors := by
    intro x hx; have h1 := hA0dvd x (hseedSub hx)
    have hM_dvd : baseM e23 e97 ∣ n := ⟨P, hn_eq⟩
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans h1.1 hM_dvd, lt_of_lt_of_le h1.2 (Nat.le_of_dvd hn_pos hM_dvd)⟩
  have hΔ_not_seed : ¬ ∃ B ⊆ seed18.toFinset, ∑ x ∈ B, x = Δ := by
    intro ⟨B, hBs, hBe⟩
    have hBn := Finset.Subset.trans hBs hseed_sub_n
    have hsdiff := Finset.sum_sdiff (f := fun x => x) hBn
    exact hnot_pp ⟨n.properDivisors \ B, Finset.sdiff_subset, by omega⟩
  have h32_sM : 32 ∣ baseS e23 e97 := by
    unfold baseS; exact ⟨31 * sigmaPE 23 e23 * sigmaPE 97 e97, by ring⟩
  have h32_sig : 32 ∣ ∑ m ∈ n.divisors, m := dvd_trans h32_sM ⟨S, hsig_n⟩
  have hΔ_even : Even Δ := by
    obtain ⟨k, hk⟩ := dvd_trans (by decide : 2 ∣ 32) h32_sig
    exact ⟨k - n, by omega⟩
  have hsd := checkSeedG1_sound seed18_ok.1 seed18_ok.2
  have hΔ_mem : Δ ∈ ev18 := hsd.2.2.2 Δ (by omega) hΔ_le17 hΔ_even hΔ_not_seed
  have h3_ndvd_sig : ¬ (3 ∣ ∑ m ∈ n.divisors, m) := fun h3s => by
    have h3n : 3 ∣ 2 * n := by rw [hn_eq]; unfold baseM; exact ⟨2 * 175 * 23 ^ e23 * 97 ^ e97 * P, by ring⟩
    have h3d : 3 ∣ Δ := Nat.dvd_sub h3s h3n
    simp only [ev18, List.mem_cons, List.not_mem_nil, or_false] at hΔ_mem
    rcases hΔ_mem with h2 | h14
    · rw [h2] at h3d; exact (by decide : ¬ (3 ∣ 2)) h3d
    · rw [h14] at h3d; exact (by decide : ¬ (3 ∣ 14)) h3d
  have h5_ndvd_sig : ¬ (5 ∣ ∑ m ∈ n.divisors, m) := fun h5s => by
    have h5n : 5 ∣ 2 * n := by rw [hn_eq]; unfold baseM; exact ⟨2 * 105 * 23 ^ e23 * 97 ^ e97 * P, by ring⟩
    have h5d : 5 ∣ Δ := Nat.dvd_sub h5s h5n
    simp only [ev18, List.mem_cons, List.not_mem_nil, or_false] at hΔ_mem
    rcases hΔ_mem with h2 | h14
    · rw [h2] at h5d; exact (by decide : ¬ (5 ∣ 2)) h5d
    · rw [h14] at h5d; exact (by decide : ¬ (5 ∣ 14)) h5d
  have h23_ndvd_sig : ¬ (23 ∣ ∑ m ∈ n.divisors, m) := fun h23s => by
    have h23p : 23 ∣ 23 ^ e23 := dvd_pow_self 23 (by omega)
    have h23n : 23 ∣ 2 * n := dvd_mul_of_dvd_right (by rw [hn_eq]; unfold baseM; exact dvd_trans h23p ⟨525 * 97 ^ e97 * P, by ring⟩) 2
    have h23d : 23 ∣ Δ := Nat.dvd_sub h23s h23n
    have := Nat.le_of_dvd (by omega : 0 < Δ) h23d; omega
  have h97_ndvd_sig : ¬ (97 ∣ ∑ m ∈ n.divisors, m) := fun h97s => by
    have h97p : 97 ∣ 97 ^ e97 := dvd_pow_self 97 (by omega)
    have h97n : 97 ∣ 2 * n := dvd_mul_of_dvd_right (by rw [hn_eq]; unfold baseM; exact dvd_trans h97p ⟨525 * 23 ^ e23 * P, by ring⟩) 2
    have h97d : 97 ∣ Δ := Nat.dvd_sub h97s h97n
    have := Nat.le_of_dvd (by omega : 0 < Δ) h97d; omega
  have hfactor_ndvd : ∀ f, f ∣ ∑ m ∈ n.divisors, m → f % 3 ≠ 0 ∧ f % 5 ≠ 0 ∧ f % 23 ≠ 0 ∧ f % 97 ≠ 0 := fun f hf =>
    ⟨fun h => h3_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf),
     fun h => h5_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf),
     fun h => h23_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf),
     fun h => h97_ndvd_sig (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)⟩
  have hM_f := hfactor_ndvd (baseS e23 e97) ⟨S, hsig_n⟩
  have h1_f := hfactor_ndvd (sigmaPE p1 a1) ⟨baseS e23 e97 * (sigmaPE p2 a2 * sigmaPE p3 a3), by rw [hsig_n]; simp only [S]; ring⟩
  have h2_f := hfactor_ndvd (sigmaPE p2 a2) ⟨baseS e23 e97 * (sigmaPE p1 a1 * sigmaPE p3 a3), by rw [hsig_n]; simp only [S]; ring⟩
  have h3_f := hfactor_ndvd (sigmaPE p3 a3) ⟨baseS e23 e97 * (sigmaPE p1 a1 * sigmaPE p2 a2), by rw [hsig_n]; simp only [S]; ring⟩
  -- Only (2, 1) and (4, 1) survive 3,5 ∤ baseS!
  have hsurv : (e23, e97) = (2, 1) ∨ (e23, e97) = (4, 1) := by
    have hclass : pairs8.all (fun q =>
        decide (baseS q.1 q.2 % 3 = 0) || decide (baseS q.1 q.2 % 5 = 0) ||
        decide (q = (2, 1)) || decide (q = (4, 1))) = true := by decide +kernel
    have h1 := (List.all_eq_true.mp hclass) (e23, e97) hmem8
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ((h3 | h5) | h21) | h41
    · exact False.elim (hM_f.1 h3)
    · exact False.elim (hM_f.2.1 h5)
    · exact Or.inl h21
    · exact Or.inr h41
  -- In both surviving pairs e97 = 1, so 7 ∣ baseS ∣ σ(n) and 7 ∣ M ∣ n -> 7 ∣ Δ -> Δ = 14 uniquely!
  have h7_sM : 7 ∣ baseS e23 e97 := by
    rcases hsurv with h21 | h41
    · rcases Prod.mk.inj h21 with ⟨rfl, rfl⟩; decide +kernel
    · rcases Prod.mk.inj h41 with ⟨rfl, rfl⟩; decide +kernel
  have h7_dvd_Δ : 7 ∣ Δ := by
    have h7s : 7 ∣ ∑ m ∈ n.divisors, m := dvd_trans h7_sM ⟨S, hsig_n⟩
    have h7n : 7 ∣ 2 * n := by rw [hn_eq]; unfold baseM; exact ⟨2 * 75 * 23 ^ e23 * 97 ^ e97 * P, by ring⟩
    exact Nat.dvd_sub h7s h7n
  have hΔ_eq14 : Δ = 14 := by
    simp only [ev18, List.mem_cons, List.not_mem_nil, or_false] at hΔ_mem
    rcases hΔ_mem with h2 | h14
    · rw [h2] at h7_dvd_Δ; exact False.elim ((by decide : ¬ (7 ∣ 2)) h7_dvd_Δ)
    · exact h14
  have heq14 : baseS e23 e97 * S = 2 * (baseM e23 e97 * P) + 14 := by rw [← hsig_n, ← hn_eq]; omega
  -- 5. Deficiencies of d0, d1, d2 and close via dfs_2_1 / dfs_4_1!
  have hM_pos : 0 < baseM e23 e97 := by unfold baseM; positivity
  have hsig_base : ∑ m ∈ (baseM e23 e97).divisors, m = baseS e23 e97 := by
    rw [← hM_eq, ← hsM_eq]
    exact sum_divisors_pair_list base (fun x hx => hP_all x (List.mem_append_left _ hx))
      (List.pairwise_append.mp hpw_ne).1
  have hsig_d1 : ∑ m ∈ d1.divisors, m = baseS e23 e97 * sigmaPE p1 a1 := by
    rw [Nat.Coprime.sum_divisors_mul ((hcop_base p1 hp1P hp1_701).pow_right a1), hsig_base, sum_divisors_prime_pow_eq_sigmaPE hp1P]
  have hsig_d2 : ∑ m ∈ d2.divisors, m = baseS e23 e97 * sigmaPE p1 a1 * sigmaPE p2 a2 := by
    rw [Nat.Coprime.sum_divisors_mul (hcop_d1_p2.pow_right a2), hsig_d1, sum_divisors_prime_pow_eq_sigmaPE hp2P]
  have hdef_d0 : baseS e23 e97 < 2 * baseM e23 e97 := by
    rw [← hsig_base]
    exact sum_divisors_lt_two_mul_of_deficient hM_pos (hdef _ (Nat.mem_properDivisors.mpr
      ⟨⟨P, hn_eq⟩, by rw [hn_eq]; exact lt_mul_of_one_lt_right hM_pos (lt_of_lt_of_le (by norm_num) hP_ge_min)⟩))
  have hdef_d1 : baseS e23 e97 * sigmaPE p1 a1 < 2 * d1 := by
    rw [← hsig_d1]
    have hrest_gt1 : 1 < p2 ^ a2 * p3 ^ a3 := by
      have h1 : 701 ≤ p2 ^ a2 := le_trans (by omega) (Nat.le_self_pow (by omega) p2)
      have h2 : 1 ≤ p3 ^ a3 := Nat.succ_le_of_lt (pow_pos hp3P.pos a3)
      exact lt_of_lt_of_le (by decide : 1 < 701) (le_trans h1 (Nat.le_mul_of_pos_right _ h2))
    exact sum_divisors_lt_two_mul_of_deficient (by omega) (hdef _ (Nat.mem_properDivisors.mpr
      ⟨⟨p2 ^ a2 * p3 ^ a3, by rw [hn_eq]; simp only [d1, P]; ring⟩,
       by rw [show n = d1 * (p2 ^ a2 * p3 ^ a3) by rw [hn_eq]; simp only [d1, P]; ring]
          exact lt_mul_of_one_lt_right (by omega) hrest_gt1⟩))
  have hdef_d2 : baseS e23 e97 * (sigmaPE p1 a1 * sigmaPE p2 a2) < 2 * (baseM e23 e97 * (p1 ^ a1 * p2 ^ a2)) := by
    have h1 : ∑ m ∈ d2.divisors, m < 2 * d2 := by
      have hrest_gt1 : 1 < p3 ^ a3 := lt_of_lt_of_le (by omega : 1 < p3) (Nat.le_self_pow (by omega) p3)
      exact sum_divisors_lt_two_mul_of_deficient (by omega) (hdef _ (Nat.mem_properDivisors.mpr
        ⟨⟨p3 ^ a3, hn_eq_d2⟩, by rw [hn_eq_d2]; exact lt_mul_of_one_lt_right (by omega) hrest_gt1⟩))
    rw [hsig_d2] at h1; simp only [d2, d1] at h1; simpa only [mul_assoc] using h1
  have hsM_gt14 : 14 < baseS e23 e97 := by
    have : 0 < baseS e23 e97 := by unfold baseS; exact Nat.mul_pos (Nat.mul_pos (by decide) (sigmaPE_pos _ _)) (sigmaPE_pos _ _)
    obtain ⟨k, hk⟩ := h32_sM; omega
  have hdfs : checkRem3 primes701 (baseM e23 e97) (baseS e23 e97) = true := by
    rcases hsurv with h21 | h41
    · rcases Prod.mk.inj h21 with ⟨rfl, rfl⟩; exact dfs_2_1
    · rcases Prod.mk.inj h41 with ⟨rfl, rfl⟩; exact dfs_4_1
  exact checkRem3_sound primes701 checkPrimeChain_primes701 hdfs
    (fun p hp => by rw [primes701_head] at hp; simp at hp; subst hp; exact hp1_701)
    (fun h => by cases h) hp1_lt1493 hdef_d0 hsM_gt14
    hp1P hp1Odd hp1_701 ha1 hp2P hp2Odd (by omega) ha2 hp3P hp3Odd (by omega) ha3
    (hn_eq ▸ hnB) hdef_d1 hdef_d2
    h1_f.1 h1_f.2.1 h1_f.2.2.1 h1_f.2.2.2 h2_f.1 h2_f.2.1 h2_f.2.2.1 h2_f.2.2.2
    h3_f.1 h3_f.2.1 h3_f.2.2.1 h3_f.2.2.2 heq14

end Erdos470Cutoff693H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H4_R1.H1 :=
  Erdos470Cutoff693H1.r1_h4_r1_h1_cutoff693_main
