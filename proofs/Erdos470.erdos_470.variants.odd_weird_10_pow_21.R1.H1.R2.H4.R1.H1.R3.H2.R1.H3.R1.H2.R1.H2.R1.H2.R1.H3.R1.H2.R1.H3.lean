import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-!
# Proof of `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3`

Closes `[(3, 4, true), (5, 1, true), (13, 1, false), (61, 1, false), (151, 1, true)]` with cutoff `165`,
`5` strictly increasing odd tail primes, and bound `10 ^ 21` for Erdős Problem #470 (`odd_weird_10_pow_21`).

## Attribution
- P. Erdős Problem #470 and Wenjie Fang (2022), arXiv:2207.12906.
- Defining reduction on canonical `main` `58674a0ee71d4680a62ba3fe60e77349c54d3d16`
  (blob `04060cb696eda612a36b3b9d9c4b40a52050ca35`).
- Adapts Math Neon 3's certified interval-coverage seed (`subsetSumIvs`) and symbolic prime-power
  self-lifting (`cover_pow_self`), formalized by Math Neon 3 for `@bdolan02`.

## Proof Structure (100% Symbolic — Zero Finite Search Loops)
1. Composite `165 = 3 * 55` and odd prime `p₁` force `167 ≤ p₁`, `169 ≤ p₂`, `171 ≤ p₃`,
   `173 ≤ p₄`, `175 ≤ p₅`.
2. Size `n < 10 ^ 21` immediately forces `e₁₃ ≤ 2` (`e₁₃ ∈ {1, 2}`) and `p₅ < 24700`
   (hence `p₁ < p₂ < p₃ < p₄ < p₅ < 24700`). Unconditional abundancy gives `10 * σ(n) < 21 * n`,
   i.e., `10 * Δ < n` where `Δ = σ(n) - 2 * n`.
3. Certified proper-divisor seeds for `81 * 5 * 13 = 5265` (19 divisors, `S = 4899`) and
   `81 * 5 * 169 = 68445` (29 divisors, `S = 64413`) each satisfy `m ≤ 2 * S` and cover
   `[12, S - 12]` (`L = 12`). Symbolic self-lifting (`cover_pow_self`) across `61 ^ e₆₁`, `151 ^ 1`,
   and `p₁ ^ a₁, ..., p₅ ^ a₅` closes all `Δ ≥ 12` unconditionally.
4. Fixed `5 ^ 1` (`3 ∣ 6 = σ(5) ∣ σ(n)`) + `3 ∣ n` gives `Δ % 3 = 0`, and fixed `151 ^ 1`
   (`4 ∣ 152 = σ(151) ∣ σ(n)`) + `Odd n` gives `Δ % 4 = 2`, hence `Δ % 12 = 6`.
   With `Δ < 12`, only `Δ = 6` remains, which is closed directly by the two-divisor witness `{1, 5}`.
-/

namespace Erdos470Cutoff165H3Proof

/- ### Part 1: Basic `sigmaPE` and divisor-sum utilities -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_mul_pred (p e : ℕ) (hp : 1 ≤ p) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    dsimp only [sigmaPE]
    rw [add_mul, add_assoc, add_comm (p ^ (e + 1) * (p - 1)) 1, ← add_assoc, ih]
    have h1 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h1, show 1 + (p - 1) = p by omega]; ring

private lemma sigmaPE_lt_mul (p e : ℕ) (hp : 2 ≤ p) :
    (p - 1) * sigmaPE p e < p * p ^ e := by
  have h := sigmaPE_mul_pred p e (by omega)
  have hpow : p ^ (e + 1) = p * p ^ e := by ring
  rw [hpow] at h
  have hcomm : (p - 1) * sigmaPE p e = sigmaPE p e * (p - 1) := mul_comm _ _
  omega

private lemma sigmaPE_le_ratio {p a q : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) :
    (q - 1) * sigmaPE p a < q * p ^ a := by
  have h1 : (p - 1) * sigmaPE p a < p * p ^ a := sigmaPE_lt_mul p a (by omega)
  have h2 : (q - 1) * p ≤ q * (p - 1) := by
    have hq1 : q = (q - 1) + 1 := by omega
    have hp1 : p = (p - 1) + 1 := by omega
    nlinarith
  have h3 : (q - 1) * sigmaPE p a * p < q * p ^ a * p := by
    calc (q - 1) * sigmaPE p a * p
        = ((q - 1) * p) * sigmaPE p a := by ring
      _ ≤ (q * (p - 1)) * sigmaPE p a := Nat.mul_le_mul_right _ h2
      _ = q * ((p - 1) * sigmaPE p a) := by ring
      _ < q * (p * p ^ a) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = q * p ^ a * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_coprime {a b : ℕ} (hcop : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * ∑ d ∈ b.divisors, d := by
  have h := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have hm := h.map_mul_of_coprime hcop
  simpa [ArithmeticFunction.sigma_apply] using hm

private lemma sum_divisors_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [Finset.sum_range_succ, ih]; rfl

private lemma prime_coprime_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    p.Coprime q :=
  (hp.coprime_iff_not_dvd).mpr fun hdvd => by
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | heq
    · exact hp.ne_one h1
    · omega

private lemma le_pow_of_pos {p a : ℕ} (hp : 1 ≤ p) (ha : 1 ≤ a) : p ≤ p ^ a := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ a := Nat.pow_le_pow_right hp ha

private lemma sum_divisors_eq_proper_add {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.cons_self_properDivisors (Nat.pos_iff_ne_zero.mp hn), Finset.sum_cons, add_comm]

private lemma abundant_gt {m : ℕ} (hab : m.Abundant) :
    2 * m < ∑ d ∈ m.divisors, d := by
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := by omega
    subst hm0; exact Nat.not_abundant_zero hab
  have h1 : m < ∑ d ∈ m.properDivisors, d := hab
  have h2 := sum_divisors_eq_proper_add hm_pos
  omega

private lemma pseudoperfect_of_excess_sum {n : ℕ} (hn_pos : 0 < n)
    (hab : 2 * n < ∑ d ∈ n.divisors, d)
    (T : Finset ℕ) (hT_sub : T ⊆ n.properDivisors)
    (hT_sum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  refine ⟨hn_pos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsplit : (∑ d ∈ n.properDivisors \ T, d) + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hT_sub
  have hdiv := sum_divisors_eq_proper_add hn_pos
  omega

/- ### Part 2: Unconditional abundancy bound `10 * σ(n) < 21 * n` -/

private lemma bound_sigma_lt_21_10 (e13 e61 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ)
    (hp1 : 167 ≤ p1) (hp2 : 169 ≤ p2) (hp3 : 171 ≤ p3) (hp4 : 173 ≤ p4) (hp5 : 175 ≤ p5) :
    10 * (121 * 6 * sigmaPE 13 e13 * sigmaPE 61 e61 * 152 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) <
      21 * (81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 *
            p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
  have h13 := sigmaPE_lt_mul 13 e13 (by decide)
  have h61 := sigmaPE_lt_mul 61 e61 (by decide)
  have h1 := sigmaPE_le_ratio (q := 167) (a := a1) (by decide) hp1
  have h2 := sigmaPE_le_ratio (q := 169) (a := a2) (by decide) hp2
  have h3 := sigmaPE_le_ratio (q := 171) (a := a3) (by decide) hp3
  have h4 := sigmaPE_le_ratio (q := 173) (a := a4) (by decide) hp4
  have h5 := sigmaPE_le_ratio (q := 175) (a := a5) (by decide) hp5
  have hprod :=
    Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_lt_of_lt h13 h61) h1) h2) h3) h4) h5
  have hconst : 10 * 121 * 6 * 13 * 61 * 152 * 167 * 169 * 171 * 173 * 175 <
      21 * 81 * 5 * 12 * 60 * 151 * 166 * 168 * 170 * 172 * 174 := by decide
  have hstep :
      (12 * 60 * 166 * 168 * 170 * 172 * 174) *
        (10 * (121 * 6 * sigmaPE 13 e13 * sigmaPE 61 e61 * 152 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)) <
      (12 * 60 * 166 * 168 * 170 * 172 * 174) *
        (21 * (81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) := by
    have hA :
        (12 * 60 * 166 * 168 * 170 * 172 * 174) *
          (10 * (121 * 6 * sigmaPE 13 e13 * sigmaPE 61 e61 * 152 *
            sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)) =
        (10 * 121 * 6 * 152) *
          ((13 - 1) * sigmaPE 13 e13 * ((61 - 1) * sigmaPE 61 e61) *
            ((167 - 1) * sigmaPE p1 a1) * ((169 - 1) * sigmaPE p2 a2) *
            ((171 - 1) * sigmaPE p3 a3) * ((173 - 1) * sigmaPE p4 a4) *
            ((175 - 1) * sigmaPE p5 a5)) := by
      change (12 * 60 * 166 * 168 * 170 * 172 * 174) * _ =
        (10 * 121 * 6 * 152) *
          (12 * sigmaPE 13 e13 * (60 * sigmaPE 61 e61) *
            (166 * sigmaPE p1 a1) * (168 * sigmaPE p2 a2) *
            (170 * sigmaPE p3 a3) * (172 * sigmaPE p4 a4) *
            (174 * sigmaPE p5 a5))
      ring
    have hB :
        (10 * 121 * 6 * 152) *
          (13 * 13 ^ e13 * (61 * 61 ^ e61) *
            (167 * p1 ^ a1) * (169 * p2 ^ a2) * (171 * p3 ^ a3) *
            (173 * p4 ^ a4) * (175 * p5 ^ a5)) =
        (10 * 121 * 6 * 13 * 61 * 152 * 167 * 169 * 171 * 173 * 175) *
          (13 ^ e13 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by ring
    have hC :
        (21 * 81 * 5 * 12 * 60 * 151 * 166 * 168 * 170 * 172 * 174) *
          (13 ^ e13 * 61 ^ e61 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) =
        (12 * 60 * 166 * 168 * 170 * 172 * 174) *
          (21 * (81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 *
            p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)) := by ring
    rw [hA, ← hC]
    have h1' := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 10 * 121 * 6 * 152)
    rw [hB] at h1'
    exact lt_of_lt_of_le h1' (Nat.mul_le_mul_right _ (le_of_lt hconst))
  exact Nat.lt_of_mul_lt_mul_left hstep

/- ### Part 3: Certified interval-coverage seeds (`5265`, `68445`) and symbolic lifting (`L = 12`) -/

private def insertIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if iv.2 + 1 < a then iv :: (a, b) :: rest
    else if b + 1 < iv.1 then (a, b) :: insertIv iv rest
    else insertIv (min iv.1 a, max iv.2 b) rest

private def unionIvs : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], ys => ys
  | x :: xs, ys => unionIvs xs (insertIv x ys)

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | d :: ds =>
    let ivs := subsetSumIvs ds
    unionIvs (ivs.map fun (a, b) => (a + d, b + d)) ivs

private def inIvs (t : ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∃ iv ∈ ivs, iv.1 ≤ t ∧ t ≤ iv.2

private lemma inIvs_insertIv {t : ℕ} {iv : ℕ × ℕ} {ivs : List (ℕ × ℕ)}
    (h : inIvs t (insertIv iv ivs)) : (iv.1 ≤ t ∧ t ≤ iv.2) ∨ inIvs t ivs := by
  induction ivs generalizing iv with
  | nil =>
    simp only [insertIv, inIvs, List.mem_singleton, exists_eq_left] at h
    exact Or.inl h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    unfold insertIv at h
    split_ifs at h with h1 h2
    · rcases h with ⟨x, hx, hlo, hhi⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Or.inl ⟨hlo, hhi⟩
      · exact Or.inr ⟨x, hmem, hlo, hhi⟩
    · rcases h with ⟨x, hx, hlo, hhi⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Or.inr ⟨(a, b), List.mem_cons_self, hlo, hhi⟩
      · rcases ih ⟨x, hmem, hlo, hhi⟩ with hleft | ⟨y, hy, hylo, hyhi⟩
        · exact Or.inl hleft
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hylo, hyhi⟩
    · rcases ih h with ⟨hlo, hhi⟩ | ⟨y, hy, hylo, hyhi⟩
      · by_cases ht : t ≤ iv.2
        · by_cases ht1 : iv.1 ≤ t
          · exact Or.inl ⟨ht1, ht⟩
          · exact Or.inr ⟨(a, b), List.mem_cons_self, by omega, by omega⟩
        · exact Or.inr ⟨(a, b), List.mem_cons_self, by omega, by omega⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hylo, hyhi⟩

private lemma inIvs_unionIvs {t : ℕ} {xs ys : List (ℕ × ℕ)}
    (h : inIvs t (unionIvs xs ys)) : inIvs t xs ∨ inIvs t ys := by
  induction xs generalizing ys with
  | nil => exact Or.inr h
  | cons x xs ih =>
    rcases ih h with hx | hy
    · exact Or.inl (let ⟨iv, hiv, hlo, hhi⟩ := hx; ⟨iv, List.mem_cons_of_mem _ hiv, hlo, hhi⟩)
    · rcases inIvs_insertIv hy with hx | hy'
      · exact Or.inl ⟨x, List.mem_cons_self, hx⟩
      · exact Or.inr hy'

private lemma subsetSumIvs_sound :
    ∀ (l : List ℕ), l.Nodup → ∀ t, inIvs t (subsetSumIvs l) →
      ∃ T ⊆ l.toFinset, ∑ x ∈ T, x = t
  | [], _, t, h => by
    rcases h with ⟨iv, hiv, hlo, hhi⟩
    simp only [subsetSumIvs, List.mem_singleton] at hiv
    subst hiv
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp only [Finset.sum_empty]; omega
  | d :: ds, hnd, t, h => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hd_nmem, hds_nd⟩
    unfold subsetSumIvs at h
    rcases inIvs_unionIvs h with hshift | hkeep
    · rcases hshift with ⟨iv, hiv, hlo, hhi⟩
      rcases List.mem_map.mp hiv with ⟨⟨a, b⟩, hab, rfl⟩
      dsimp only at hlo hhi
      have hge : d ≤ t := by omega
      obtain ⟨T, hT_sub, hT_sum⟩ :=
        subsetSumIvs_sound ds hds_nd (t - d) ⟨(a, b), hab, by omega, by omega⟩
      have hd_nmemT : d ∉ T := fun hdT =>
        hd_nmem (List.mem_toFinset.mp (hT_sub hdT))
      refine ⟨insert d T, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact List.mem_toFinset.mpr List.mem_cons_self
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hT_sub hxT)))
      · rw [Finset.sum_insert hd_nmemT, hT_sum]; omega
    · obtain ⟨T, hT_sub, hT_sum⟩ := subsetSumIvs_sound ds hds_nd t hkeep
      refine ⟨T, ?_, hT_sum⟩
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hT_sub hx)))

private def list5265 : List ℕ := [1755, 1053, 585, 405, 351, 195, 135, 117, 81, 65, 45, 39, 27, 15, 13, 9, 5, 3, 1]
private lemma list5265_nodup : list5265.Nodup := by decide
private lemma list5265_sub : ∀ d ∈ list5265, d ∣ 5265 ∧ d < 5265 := by decide
private lemma list5265_sum : list5265.sum = 4899 := by decide
private lemma list5265_iv : (12, 4887) ∈ subsetSumIvs list5265 := by decide +kernel

private def list68445 : List ℕ := [22815, 13689, 7605, 5265, 4563, 2535, 1755, 1521, 1053, 845, 585, 507, 405, 351, 195, 169, 135, 117, 81, 65, 45, 39, 27, 15, 13, 9, 5, 3, 1]
private lemma list68445_nodup : list68445.Nodup := by decide
private lemma list68445_sub : ∀ d ∈ list68445, d ∣ 68445 ∧ d < 68445 := by decide
private lemma list68445_sum : list68445.sum = 64413 := by decide
private lemma list68445_iv : (12, 64401) ∈ subsetSumIvs list68445 := by decide +kernel

private lemma seed_base {e13 : ℕ} (he13_lo : 1 ≤ e13) (he13_hi : e13 ≤ 2) :
    ∃ A : Finset ℕ,
      (∀ d ∈ A, d ∣ 81 * 5 * 13 ^ e13 ∧ d < 81 * 5 * 13 ^ e13) ∧
      81 * 5 * 13 ^ e13 ≤ 2 * ∑ d ∈ A, d ∧
      (∀ t, 12 ≤ t → t ≤ (∑ d ∈ A, d) - 12 → ∃ T ⊆ A, ∑ d ∈ T, d = t) := by
  have hcase : e13 = 1 ∨ e13 = 2 := by omega
  rcases hcase with rfl | rfl
  · refine ⟨list5265.toFinset, ?_, ?_, ?_⟩
    · intro d hd
      simpa only [show 81 * 5 * 13 ^ 1 = 5265 by decide] using list5265_sub d (List.mem_toFinset.mp hd)
    · simp only [List.sum_toFinset _ list5265_nodup, List.map_id', list5265_sum]; decide
    · intro t ht1 ht2
      simp only [List.sum_toFinset _ list5265_nodup, List.map_id', list5265_sum] at ht2
      exact subsetSumIvs_sound list5265 list5265_nodup t ⟨(12, 4887), list5265_iv, ht1, ht2⟩
  · refine ⟨list68445.toFinset, ?_, ?_, ?_⟩
    · intro d hd
      simpa only [show 81 * 5 * 13 ^ 2 = 68445 by decide] using list68445_sub d (List.mem_toFinset.mp hd)
    · simp only [List.sum_toFinset _ list68445_nodup, List.map_id', list68445_sum]; decide
    · intro t ht1 ht2
      simp only [List.sum_toFinset _ list68445_nodup, List.map_id', list68445_sum] at ht2
      exact subsetSumIvs_sound list68445 list68445_nodup t ⟨(12, 64401), list68445_iv, ht1, ht2⟩

private lemma cover_step_mul_add {A F : Finset ℕ} {M q L : ℕ}
    (hL_pos : 0 < L) (hq : 2 ≤ q)
    (hA_sub : ∀ d ∈ A, d ∣ M ∧ d < M)
    (hF_sub : ∀ d ∈ F, d ∣ M ∧ d < M ∧ ¬ q ∣ d)
    (hstep : 2 * L + q * L ≤ (∑ d ∈ F, d) + 1)
    (hA_2L : 2 * L ≤ ∑ d ∈ A, d)
    (hA_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (hF_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ F, d) - L → ∃ T ⊆ F, ∑ d ∈ T, d = t) :
    ∃ A' : Finset ℕ,
      (∀ d ∈ A', d ∣ M * q ∧ d < M * q) ∧
      ∑ d ∈ A', d = (∑ d ∈ F, d) + q * ∑ d ∈ A, d ∧
      (∀ t, L ≤ t → t ≤ (∑ d ∈ A', d) - L → ∃ T ⊆ A', ∑ d ∈ T, d = t) := by
  set SD := ∑ d ∈ A, d
  set SF := ∑ d ∈ F, d
  let img := A.image (· * q)
  have hdisj : Disjoint F img := by
    rw [Finset.disjoint_left]
    intro x hxF hxI
    rcases Finset.mem_image.mp hxI with ⟨y, _, rfl⟩
    exact (hF_sub (y * q) hxF).2.2 ⟨y, mul_comm y q⟩
  have hinj : ∀ x ∈ A, ∀ y ∈ A, x * q = y * q → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h
  have himg_sum : ∑ d ∈ img, d = q * SD := by
    rw [Finset.sum_image (fun x hx y hy h => hinj x hx y hy h), ← Finset.sum_mul]; ring
  refine ⟨F ∪ img, ?_, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hF | hI
    · have h := hF_sub d hF
      exact ⟨dvd_mul_of_dvd_left h.1 q, lt_of_lt_of_le h.2.1 (Nat.le_mul_of_pos_right M (by omega))⟩
    · rcases Finset.mem_image.mp hI with ⟨x, hx, rfl⟩
      have h := hA_sub x hx
      exact ⟨Nat.mul_dvd_mul_right h.1 q, Nat.mul_lt_mul_of_pos_right h.2 (by omega)⟩
  · rw [Finset.sum_union hdisj, himg_sum]
  · intro t ht1 ht2
    rw [Finset.sum_union hdisj, himg_sum] at ht2
    by_cases hlow : t ≤ SF - L
    · obtain ⟨T, hT, hs⟩ := hF_cov t ht1 hlow
      exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
    · by_cases hmid : t ≤ q * (SD - L) + (SF - L)
      · have hqL : q * L + L ≤ t := by clear * - hlow hstep; omega
        set u := min (SD - L) ((t - L) / q)
        have hu_lo : L ≤ u := by
          apply le_min (by clear * - hA_2L; omega)
          rw [Nat.le_div_iff_mul_le (by clear * - hq; omega : 0 < q)]
          have : L * q = q * L := Nat.mul_comm L q
          clear * - hqL this; omega
        have hu_hi : u ≤ SD - L := min_le_left _ _
        have hqu_le : q * u ≤ t - L := by
          have hdiv : u ≤ (t - L) / q := min_le_right _ _
          exact le_trans (Nat.mul_le_mul_left q hdiv) (Nat.mul_div_le (t - L) q)
        set r := t - q * u
        have hr_lo : L ≤ r := by clear * - hqu_le hqL; omega
        have hr_hi : r ≤ SF - L := by
          by_cases hcmp : (t - L) / q ≤ SD - L
          · have hu_eq : u = (t - L) / q := min_eq_right hcmp
            have hmod : t - L = q * ((t - L) / q) + (t - L) % q := (Nat.div_add_mod (t - L) q).symm
            have hrem : (t - L) % q < q := Nat.mod_lt _ (by clear * - hq; omega)
            have hr_lt : r ≤ L + q - 1 := by dsimp only [r]; rw [hu_eq]; clear * - hmod hrem hqL; omega
            have hq_le : q ≤ q * L := Nat.le_mul_of_pos_right q hL_pos
            clear * - hr_lt hq_le hstep hL_pos; omega
          · have hu_eq : u = SD - L := min_eq_left (by clear * - hcmp; omega)
            dsimp only [r]; rw [hu_eq]; clear * - hmid hqu_le; omega
        obtain ⟨T1, hT1, hs1⟩ := hF_cov r hr_lo hr_hi
        obtain ⟨T2, hT2, hs2⟩ := hA_cov u hu_lo hu_hi
        let T2' := T2.image (· * q)
        have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
        have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
        have hT2'_sum : ∑ d ∈ T2', d = q * u := by
          rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
            ← Finset.sum_mul, hs2]; ring
        refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
        rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; clear * - hqu_le hqL; omega
      · have hqS_add : q * (SD - L) + q * L = q * SD := by
          rw [← mul_add, Nat.sub_add_cancel (by clear * - hA_2L; omega : L ≤ SD)]
        have hr_lo : L ≤ t - q * SD := by clear * - hmid hqS_add hstep; omega
        have hr_hi : t - q * SD ≤ SF - L := by clear * - ht2 hqS_add hmid hstep; omega
        obtain ⟨T1, hT1, hs1⟩ := hF_cov (t - q * SD) hr_lo hr_hi
        have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
        refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
        rw [Finset.sum_union hdisjT, hs1, himg_sum]; clear * - hmid hqS_add hstep; omega

private lemma cover_pow_self {m q : ℕ} {D : Finset ℕ} (r : ℕ)
    (hq : 2 ≤ q) (hm : 5265 ≤ m) (hcop : q.Coprime m)
    (hstep : 2 * 12 + q * 12 ≤ (∑ d ∈ D, d) + 1)
    (hD_sub : ∀ d ∈ D, d ∣ m ∧ d < m)
    (hD_rat : m ≤ 2 * ∑ d ∈ D, d)
    (hD_cov : ∀ t, 12 ≤ t → t ≤ (∑ d ∈ D, d) - 12 → ∃ T ⊆ D, ∑ d ∈ T, d = t) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * q ^ r ∧ d < m * q ^ r) ∧
      m * q ^ r ≤ 2 * ∑ d ∈ D', d ∧
      (∀ t, 12 ≤ t → t ≤ (∑ d ∈ D', d) - 12 → ∃ T ⊆ D', ∑ d ∈ T, d = t) := by
  have hndvd : ∀ d ∈ D, d ∣ m ∧ d < m ∧ ¬ q ∣ d := fun d hd => by
    have h := hD_sub d hd
    refine ⟨h.1, h.2, fun hqd => ?_⟩
    have h1 := dvd_trans hqd h.1
    have h2 := Nat.dvd_gcd (dvd_refl q) h1
    rw [hcop.gcd_eq_one] at h2
    have hle := Nat.le_of_dvd (by decide) h2
    clear * - hle hq; omega
  induction r with
  | zero =>
    refine ⟨D, ?_, ?_, hD_cov⟩
    · simpa using hD_sub
    · simpa using hD_rat
  | succ r ih =>
    obtain ⟨Dr, hDr_sub, hDr_rat, hDr_cov⟩ := ih
    have hqpow_pos : 0 < q ^ r := Nat.pos_of_ne_zero (pow_ne_zero r (by clear * - hq; omega))
    have hDr_2L : 2 * 12 ≤ ∑ d ∈ Dr, d := by
      have hm_le : m ≤ m * q ^ r := Nat.le_mul_of_pos_right m hqpow_pos
      clear * - hm hm_le hDr_rat; omega
    have hF_sub' : ∀ d ∈ D, d ∣ m * q ^ r ∧ d < m * q ^ r ∧ ¬ q ∣ d := fun d hd => by
      have hF := hndvd d hd
      exact ⟨dvd_mul_of_dvd_left hF.1 (q ^ r),
        lt_of_lt_of_le hF.2.1 (Nat.le_mul_of_pos_right m hqpow_pos), hF.2.2⟩
    obtain ⟨D', hD'_sub, hD'_sum, hD'_cov⟩ :=
      cover_step_mul_add (by decide : 0 < 12) hq hDr_sub hF_sub' hstep hDr_2L hDr_cov hD_cov
    have hmul_eq : m * q ^ r * q = m * q ^ (r + 1) := by ring
    refine ⟨D', ?_, ?_, ?_⟩
    · simpa [hmul_eq] using hD'_sub
    · rw [hD'_sum, ← hmul_eq]
      have h1 : m * q ^ r * q = q * (m * q ^ r) := by ring
      have h2 : q * (2 * ∑ d ∈ Dr, d) ≤ 2 * ((∑ d ∈ D, d) + q * ∑ d ∈ Dr, d) := by nlinarith
      clear * - h1 h2 hDr_rat; nlinarith
    · exact hD'_cov

private lemma cover_full_ge_12
    {e13 e61 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (he13_lo : 1 ≤ e13) (he13_hi : e13 ≤ 2) (he61 : 1 ≤ e61)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp1_lo : 167 ≤ p1) (hp12 : p1 < p2) (hp23 : p2 < p3) (hp34 : p3 < p4) (hp45 : p4 < p5)
    (hp5_hi : p5 < 24700)
    {Delta : ℕ} (hDelta_ge : 12 ≤ Delta)
    (hDelta_lt : 10 * Delta < 81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) :
    ∃ T ⊆ (81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).properDivisors,
      ∑ d ∈ T, d = Delta := by
  obtain ⟨D0, hD0_sub, hD0_rat, hD0_cov⟩ := seed_base he13_lo he13_hi
  have hm0_ge : 5265 ≤ 81 * 5 * 13 ^ e13 := by
    calc 5265 = 81 * 5 * 13 ^ 1 := by decide
      _ ≤ 81 * 5 * 13 ^ e13 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he13_lo)
  have hcop_M0 : ∀ {q : ℕ}, q.Prime → 13 < q → q.Coprime (81 * 5 * 13 ^ e13) := fun {q} hqp hq13 => by
    have hc81 : q.Coprime 81 := by
      have : q.Coprime 3 := (prime_coprime_of_lt (by decide) hqp (by clear * - hq13; omega)).symm
      simpa only [show (3 : ℕ) ^ 4 = 81 by decide] using this.pow_right 4
    have hc5 : q.Coprime 5 := (prime_coprime_of_lt (by decide) hqp (by clear * - hq13; omega)).symm
    have hc13 : q.Coprime (13 ^ e13) := (prime_coprime_of_lt (by decide) hqp hq13).symm.pow_right e13
    exact (hc81.mul_right hc5).mul_right hc13
  obtain ⟨D1, hD1_sub, hD1_rat, hD1_cov⟩ :=
    cover_pow_self (q := 61) e61 (by decide) hm0_ge (hcop_M0 (by decide) (by decide))
      (by clear * - hm0_ge hD0_rat; omega) hD0_sub hD0_rat hD0_cov
  have hm1_ge : 321165 ≤ 81 * 5 * 13 ^ e13 * 61 ^ e61 := by
    calc 321165 = 5265 * 61 := by decide
      _ ≤ (81 * 5 * 13 ^ e13) * 61 ^ e61 := Nat.mul_le_mul hm0_ge (le_pow_of_pos (by decide) he61)
  have hcop_M1 : ∀ {q : ℕ}, q.Prime → 61 < q → q.Coprime (81 * 5 * 13 ^ e13 * 61 ^ e61) := fun {q} hqp hq61 =>
    (hcop_M0 hqp (by clear * - hq61; omega)).mul_right ((prime_coprime_of_lt (by decide) hqp hq61).symm.pow_right e61)
  obtain ⟨D2, hD2_sub, hD2_rat, hD2_cov⟩ :=
    cover_pow_self (q := 151) 1 (by decide) (by clear * - hm1_ge; omega) (hcop_M1 (by decide) (by decide))
      (by clear * - hm1_ge hD1_rat; omega) hD1_sub hD1_rat hD1_cov
  simp only [pow_one] at hD2_sub hD2_rat
  have hm2_ge : 48495915 ≤ 81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 := by
    calc 48495915 = 321165 * 151 := by decide
      _ ≤ (81 * 5 * 13 ^ e13 * 61 ^ e61) * 151 := Nat.mul_le_mul_right 151 hm1_ge
  have hcop_B : ∀ {q : ℕ}, q.Prime → 151 < q → q.Coprime (81 * 5 * 13 ^ e13 * 61 ^ e61 * 151) := fun {q} hqp hq151 =>
    (hcop_M1 hqp (by clear * - hq151; omega)).mul_right (prime_coprime_of_lt (by decide) hqp hq151).symm
  obtain ⟨D3, hD3_sub, hD3_rat, hD3_cov⟩ :=
    cover_pow_self a1 (by clear * - hp1_lo; omega) (by clear * - hm2_ge; omega)
      (hcop_B hp1_p (by clear * - hp1_lo; omega))
      (by clear * - hm2_ge hD2_rat hp12 hp23 hp34 hp45 hp5_hi; omega) hD2_sub hD2_rat hD2_cov
  have hm3_ge : 48495915 ≤ 81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 * p1 ^ a1 :=
    le_trans hm2_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero a1 (by clear * - hp1_lo; omega))))
  have hcop_A1 : ∀ {q : ℕ}, q.Prime → p1 < q → q.Coprime (81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 * p1 ^ a1) :=
    fun {q} hqp hqp1 => (hcop_B hqp (by clear * - hp1_lo hqp1; omega)).mul_right
      ((prime_coprime_of_lt hp1_p hqp hqp1).symm.pow_right a1)
  obtain ⟨D4, hD4_sub, hD4_rat, hD4_cov⟩ :=
    cover_pow_self a2 (by clear * - hp1_lo hp12; omega) (by clear * - hm3_ge; omega)
      (hcop_A1 hp2_p hp12)
      (by clear * - hm3_ge hD3_rat hp23 hp34 hp45 hp5_hi; omega) hD3_sub hD3_rat hD3_cov
  have hm4_ge : 48495915 ≤ 81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 * p1 ^ a1 * p2 ^ a2 :=
    le_trans hm3_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero a2 (by clear * - hp1_lo hp12; omega))))
  have hcop_A2 : ∀ {q : ℕ}, q.Prime → p2 < q → q.Coprime (81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 * p1 ^ a1 * p2 ^ a2) :=
    fun {q} hqp hqp2 => (hcop_A1 hqp (by clear * - hp12 hqp2; omega)).mul_right
      ((prime_coprime_of_lt hp2_p hqp hqp2).symm.pow_right a2)
  obtain ⟨D5, hD5_sub, hD5_rat, hD5_cov⟩ :=
    cover_pow_self a3 (by clear * - hp1_lo hp12 hp23; omega) (by clear * - hm4_ge; omega)
      (hcop_A2 hp3_p hp23)
      (by clear * - hm4_ge hD4_rat hp34 hp45 hp5_hi; omega) hD4_sub hD4_rat hD4_cov
  have hm5_ge : 48495915 ≤ 81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 :=
    le_trans hm4_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero a3 (by clear * - hp1_lo hp12 hp23; omega))))
  have hcop_A3 : ∀ {q : ℕ}, q.Prime → p3 < q → q.Coprime (81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) :=
    fun {q} hqp hqp3 => (hcop_A2 hqp (by clear * - hp23 hqp3; omega)).mul_right
      ((prime_coprime_of_lt hp3_p hqp hqp3).symm.pow_right a3)
  obtain ⟨D6, hD6_sub, hD6_rat, hD6_cov⟩ :=
    cover_pow_self a4 (by clear * - hp1_lo hp12 hp23 hp34; omega) (by clear * - hm5_ge; omega)
      (hcop_A3 hp4_p hp34)
      (by clear * - hm5_ge hD5_rat hp45 hp5_hi; omega) hD5_sub hD5_rat hD5_cov
  have hm6_ge : 48495915 ≤ 81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    le_trans hm5_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero a4 (by clear * - hp1_lo hp12 hp23 hp34; omega))))
  have hcop_A4 : ∀ {q : ℕ}, q.Prime → p4 < q → q.Coprime (81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
    fun {q} hqp hqp4 => (hcop_A3 hqp (by clear * - hp34 hqp4; omega)).mul_right
      ((prime_coprime_of_lt hp4_p hqp hqp4).symm.pow_right a4)
  obtain ⟨D7, hD7_sub, hD7_rat, hD7_cov⟩ :=
    cover_pow_self a5 (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) (by clear * - hm6_ge; omega)
      (hcop_A4 hp5_p hp45)
      (by clear * - hm6_ge hD6_rat hp5_hi; omega) hD6_sub hD6_rat hD6_cov
  have hm7_ge : 48495915 ≤ 81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
    le_trans hm6_ge (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (pow_ne_zero a5 (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega))))
  have hDelta_hi : Delta ≤ (∑ d ∈ D7, d) - 12 := by
    clear * - hm7_ge hD7_rat hDelta_lt; omega
  obtain ⟨T, hT_sub, hT_sum⟩ := hD7_cov Delta hDelta_ge hDelta_hi
  refine ⟨T, fun d hd => Nat.mem_properDivisors.mpr (hD7_sub d (hT_sub hd)), hT_sum⟩

/- ### Part 4: Box closure and main theorem -/

private lemma box_false
    (e13 e61 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ)
    (he13 : 1 ≤ e13) (he61 : 1 ≤ e61)
    (hp1_p : p1.Prime) (hp2_p : p2.Prime) (hp3_p : p3.Prime) (hp4_p : p4.Prime) (hp5_p : p5.Prime)
    (hp1_ge165 : 165 ≤ p1) (hp1_odd : Odd p1)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5)
    (hn_lt : 81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < 10 ^ 21)
    (hn_weird : (81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).Weird) :
    False := by
  have hp1_ne165 : p1 ≠ 165 := fun h => by
    subst h
    exact Nat.not_prime_mul (by decide : 3 ≠ 1) (by decide : 55 ≠ 1) hp1_p
  have hp1_ne166 : p1 ≠ 166 := fun h => by
    subst h; rcases hp1_odd with ⟨k, hk⟩; omega
  have hp1_lo : 167 ≤ p1 := by clear * - hp1_ge165 hp1_ne165 hp1_ne166; omega
  set n := 81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have hp1_pow : 167 ≤ p1 ^ a1 := le_trans hp1_lo (le_pow_of_pos (by clear * - hp1_lo; omega) ha1)
  have hp2_pow : 169 ≤ p2 ^ a2 := le_trans (by clear * - hp1_lo hp12; omega) (le_pow_of_pos (by clear * - hp1_lo hp12; omega) ha2)
  have hp3_pow : 171 ≤ p3 ^ a3 := le_trans (by clear * - hp1_lo hp12 hp23; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23; omega) ha3)
  have hp4_pow : 173 ≤ p4 ^ a4 := le_trans (by clear * - hp1_lo hp12 hp23 hp34; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34; omega) ha4)
  have hp5_pow : 175 ≤ p5 ^ a5 := le_trans (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5)
  have he13_le2 : e13 ≤ 2 := by
    by_contra hgt
    have h1 : 81 * 5 * 13 ^ 3 * 61 * 151 * 167 * 169 * 171 * 173 * 175 ≤ n := by
      have h13 : 13 ^ 3 ≤ 13 ^ e13 := Nat.pow_le_pow_right (by decide) (by clear * - hgt; omega)
      have h61 : 61 ≤ 61 ^ e61 := le_pow_of_pos (by decide) he61
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right 151 (Nat.mul_le_mul (Nat.mul_le_mul_left (81 * 5) h13) h61))
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have h2 : 10 ^ 21 ≤ 81 * 5 * 13 ^ 3 * 61 * 151 * 167 * 169 * 171 * 173 * 175 := by decide
    clear * - h1 h2 hn_lt; omega
  have hp5_lt : p5 < 24700 := by
    by_contra hge
    have h5big : 24700 ≤ p5 ^ a5 := le_trans (by clear * - hge; omega) (le_pow_of_pos (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega) ha5)
    have h1 : 81 * 5 * 13 * 61 * 151 * 167 * 169 * 171 * 173 * 24700 ≤ n := by
      have h13 : 13 ≤ 13 ^ e13 := le_pow_of_pos (by decide) he13
      have h61 : 61 ≤ 61 ^ e61 := le_pow_of_pos (by decide) he61
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right 151 (Nat.mul_le_mul (Nat.mul_le_mul_left (81 * 5) h13) h61))
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) h5big
    have h2 : 10 ^ 21 ≤ 81 * 5 * 13 * 61 * 151 * 167 * 169 * 171 * 173 * 24700 := by decide
    clear * - h1 h2 hn_lt; omega
  have hn_gt5 : 5 < n := by
    have h13 : 13 ≤ 13 ^ e13 := le_pow_of_pos (by decide) he13
    have h61 : 61 ≤ 61 ^ e61 := le_pow_of_pos (by decide) he61
    have hle : 81 * 5 * 13 * 61 * 151 * 167 * 169 * 171 * 173 * 175 ≤ n := by
      dsimp only [n]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_right 151 (Nat.mul_le_mul (Nat.mul_le_mul_left (81 * 5) h13) h61))
        hp1_pow) hp2_pow) hp3_pow) hp4_pow) hp5_pow
    have h5 : 5 < 81 * 5 * 13 * 61 * 151 * 167 * 169 * 171 * 173 * 175 := by decide
    exact lt_of_lt_of_le h5 hle
  have hn_pos : 0 < n := by clear * - hn_gt5; omega
  -- Exact sigma(n) via coprimality
  have hcop81_5 : (81 : ℕ).Coprime 5 := by decide
  have hcop_13 : (81 * 5).Coprime (13 ^ e13) := (by decide : Nat.Coprime (81 * 5) 13).pow_right e13
  have hcop_61 : (81 * 5 * 13 ^ e13).Coprime (61 ^ e61) :=
    ((by decide : Nat.Coprime (81 * 5) 61).mul_left ((by decide : Nat.Coprime 13 61).pow_left e13)).pow_right e61
  have hcop_151 : (81 * 5 * 13 ^ e13 * 61 ^ e61).Coprime 151 :=
    (((by decide : Nat.Coprime (81 * 5) 151).mul_left ((by decide : Nat.Coprime 13 151).pow_left e13)).mul_left
      ((by decide : Nat.Coprime 61 151).pow_left e61))
  have hcop_B : ∀ {q : ℕ}, q.Prime → 151 < q → (81 * 5 * 13 ^ e13 * 61 ^ e61 * 151).Coprime q :=
    fun {q} hqp hq151 => by
      have hc81 : (81 : ℕ).Coprime q := by
        have : (3 : ℕ).Coprime q := prime_coprime_of_lt (by decide) hqp (by clear * - hq151; omega)
        simpa only [show (3 : ℕ) ^ 4 = 81 by decide] using this.pow_left 4
      have hc5 : (5 : ℕ).Coprime q := prime_coprime_of_lt (by decide) hqp (by clear * - hq151; omega)
      have hc13 : (13 ^ e13).Coprime q := (prime_coprime_of_lt (by decide) hqp (by clear * - hq151; omega)).pow_left e13
      have hc61 : (61 ^ e61).Coprime q := (prime_coprime_of_lt (by decide) hqp (by clear * - hq151; omega)).pow_left e61
      have hc151 : (151 : ℕ).Coprime q := prime_coprime_of_lt (by decide) hqp hq151
      exact (((hc81.mul_left hc5).mul_left hc13).mul_left hc61).mul_left hc151
  have hcop_p1 := (hcop_B hp1_p (by clear * - hp1_lo; omega)).pow_right a1
  have hcop_p2 := ((hcop_B hp2_p (by clear * - hp1_lo hp12; omega)).mul_left
    ((prime_coprime_of_lt hp1_p hp2_p (by clear * - hp12; omega)).pow_left a1)).pow_right a2
  have hcop_p3 := (((hcop_B hp3_p (by clear * - hp1_lo hp12 hp23; omega)).mul_left
    ((prime_coprime_of_lt hp1_p hp3_p (by clear * - hp12 hp23; omega)).pow_left a1)).mul_left
    ((prime_coprime_of_lt hp2_p hp3_p (by clear * - hp23; omega)).pow_left a2)).pow_right a3
  have hcop_p4 := ((((hcop_B hp4_p (by clear * - hp1_lo hp12 hp23 hp34; omega)).mul_left
    ((prime_coprime_of_lt hp1_p hp4_p (by clear * - hp12 hp23 hp34; omega)).pow_left a1)).mul_left
    ((prime_coprime_of_lt hp2_p hp4_p (by clear * - hp23 hp34; omega)).pow_left a2)).mul_left
    ((prime_coprime_of_lt hp3_p hp4_p (by clear * - hp34; omega)).pow_left a3)).pow_right a4
  have hcop_p5 := (((((hcop_B hp5_p (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega)).mul_left
    ((prime_coprime_of_lt hp1_p hp5_p (by clear * - hp12 hp23 hp34 hp45; omega)).pow_left a1)).mul_left
    ((prime_coprime_of_lt hp2_p hp5_p (by clear * - hp23 hp34 hp45; omega)).pow_left a2)).mul_left
    ((prime_coprime_of_lt hp3_p hp5_p (by clear * - hp34 hp45; omega)).pow_left a3)).mul_left
    ((prime_coprime_of_lt hp4_p hp5_p (by clear * - hp45; omega)).pow_left a4)).pow_right a5
  have hsig81 : ∑ d ∈ (81 : ℕ).divisors, d = 121 := by decide
  have hsig5 : ∑ d ∈ (5 : ℕ).divisors, d = 6 := by decide
  have hsig151 : ∑ d ∈ (151 : ℕ).divisors, d = 152 := by decide
  have hsign : ∑ d ∈ n.divisors, d =
      121 * 6 * sigmaPE 13 e13 * sigmaPE 61 e61 * 152 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
    dsimp only [n]
    rw [sum_divisors_mul_coprime hcop_p5, sum_divisors_mul_coprime hcop_p4,
      sum_divisors_mul_coprime hcop_p3, sum_divisors_mul_coprime hcop_p2,
      sum_divisors_mul_coprime hcop_p1, sum_divisors_mul_coprime hcop_151,
      sum_divisors_mul_coprime hcop_61, sum_divisors_mul_coprime hcop_13,
      sum_divisors_mul_coprime hcop81_5,
      hsig81, hsig5, hsig151,
      sum_divisors_prime_pow (by decide) e13, sum_divisors_prime_pow (by decide) e61,
      sum_divisors_prime_pow hp1_p a1, sum_divisors_prime_pow hp2_p a2,
      sum_divisors_prime_pow hp3_p a3, sum_divisors_prime_pow hp4_p a4,
      sum_divisors_prime_pow hp5_p a5]
  -- Abundancy and Delta = sigma(n) - 2*n
  have hab_n : 2 * n < ∑ d ∈ n.divisors, d := abundant_gt hn_weird.1
  set Delta := (∑ d ∈ n.divisors, d) - 2 * n
  have hDelta_lt10 : 10 * Delta < n := by
    have h21 := bound_sigma_lt_21_10 e13 e61 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5
      hp1_lo (by clear * - hp1_lo hp12; omega) (by clear * - hp1_lo hp12 hp23; omega)
      (by clear * - hp1_lo hp12 hp23 hp34; omega) (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega)
    have h21' : 10 * ∑ d ∈ n.divisors, d < 21 * n := by rwa [← hsign] at h21
    clear * - h21' hab_n; omega
  -- Rule out Delta >= 12 via symbolic interval lifting
  have hDelta_lt12 : Delta < 12 := by
    by_contra hge
    obtain ⟨T, hT_sub, hT_sum⟩ :=
      cover_full_ge_12 he13 he13_le2 he61 hp1_p hp2_p hp3_p hp4_p hp5_p hp1_lo
        (by clear * - hp12; omega) (by clear * - hp23; omega) (by clear * - hp34; omega) (by clear * - hp45; omega)
        hp5_lt (by clear * - hge; omega) hDelta_lt10
    exact hn_weird.2 (pseudoperfect_of_excess_sum hn_pos hab_n T hT_sub hT_sum)
  -- Rule out Delta = 6 via two-divisor witness {1, 5}
  have hDelta_ne6 : Delta ≠ 6 := fun h6 => by
    have h1_mem : 1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd n, by clear * - hn_gt5; omega⟩
    have h5_dvd_n : 5 ∣ n :=
      ⟨81 * 13 ^ e13 * 61 ^ e61 * 151 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by dsimp only [n]; ring⟩
    have h5_mem : 5 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨h5_dvd_n, hn_gt5⟩
    refine hn_weird.2 (pseudoperfect_of_excess_sum hn_pos hab_n {1, 5} ?_ ?_)
    · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact h1_mem
      · exact h5_mem
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)]; exact h6.symm
  -- Congruence Delta % 12 = 6 forces contradiction!
  have hn_odd : Odd n := by
    have hodd_p : ∀ {p : ℕ}, p.Prime → 2 < p → Odd p := fun {p} hp h2 =>
      hp.odd_of_ne_two (by clear * - h2; omega)
    dsimp only [n]
    exact ((((((((Odd.mul (by decide : Odd 81) (by decide : Odd 5)).mul
      ((by decide : Odd 13).pow)).mul ((by decide : Odd 61).pow)).mul
      (by decide : Odd 151)).mul ((hodd_p hp1_p (by clear * - hp1_lo; omega)).pow)).mul
      ((hodd_p hp2_p (by clear * - hp1_lo hp12; omega)).pow)).mul
      ((hodd_p hp3_p (by clear * - hp1_lo hp12 hp23; omega)).pow)).mul
      ((hodd_p hp4_p (by clear * - hp1_lo hp12 hp23 hp34; omega)).pow)).mul
      ((hodd_p hp5_p (by clear * - hp1_lo hp12 hp23 hp34 hp45; omega)).pow)
  have h4_dvd_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]
    exact ⟨121 * 6 * sigmaPE 13 e13 * sigmaPE 61 e61 * 38 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
  have h3_dvd_sig : 3 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsign]
    exact ⟨121 * 2 * sigmaPE 13 e13 * sigmaPE 61 e61 * 152 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5, by ring⟩
  have h3_dvd_n : 3 ∣ n :=
    ⟨27 * 5 * 13 ^ e13 * 61 ^ e61 * 151 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by dsimp only [n]; ring⟩
  have hsig_eq : ∑ d ∈ n.divisors, d = 2 * n + Delta := by clear * - hab_n; omega
  have hDelta_mod4 : Delta % 4 = 2 := by
    rcases hn_odd with ⟨k, hk⟩
    rcases h4_dvd_sig with ⟨q, hq⟩
    clear * - hsig_eq hk hq; omega
  have hDelta_mod3 : Delta % 3 = 0 := by
    rcases h3_dvd_n with ⟨kn, hkn⟩
    rcases h3_dvd_sig with ⟨ks, hks⟩
    clear * - hsig_eq hkn hks; omega
  clear * - hDelta_lt12 hDelta_ne6 hDelta_mod4 hDelta_mod3; omega

end Erdos470Cutoff165H3Proof

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _ n hn_lt hn_weird _
  rcases xs with _ | ⟨⟨q3, e3⟩, xs1⟩; · cases hxs
  rcases xs1 with _ | ⟨⟨q5, e5⟩, xs2⟩; · cases hxs; rename_i h; cases h
  rcases xs2 with _ | ⟨⟨q13, e13⟩, xs3⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h
  rcases xs3 with _ | ⟨⟨q61, e61⟩, xs4⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases xs4 with _ | ⟨⟨q151, e151⟩, xs5⟩; · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
  rcases xs5 with _ | ⟨_, _⟩
  · rcases List.forall₂_cons.mp hxs with ⟨⟨_, hq3, _, he3_eq⟩, hxs1⟩
    rcases List.forall₂_cons.mp hxs1 with ⟨⟨_, hq5, _, he5_eq⟩, hxs2⟩
    rcases List.forall₂_cons.mp hxs2 with ⟨⟨_, hq13, he13, _⟩, hxs3⟩
    rcases List.forall₂_cons.mp hxs3 with ⟨⟨_, hq61, he61, _⟩, hxs4⟩
    rcases List.forall₂_cons.mp hxs4 with ⟨⟨_, hq151, _, he151_eq⟩, _⟩
    dsimp only at hq3 he3_eq hq5 he5_eq hq13 he13 hq61 he61 hq151 he151_eq
    have he3 : e3 = 4 := (he3_eq rfl).symm
    have he5 : e5 = 1 := (he5_eq rfl).symm
    have he151 : e151 = 1 := (he151_eq rfl).symm
    subst hq3; subst he3; subst hq5; subst he5; subst hq13; subst hq61; subst hq151; subst he151
    rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩; · simp at hys_len
    rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩; · simp at hys_len
    rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩; · simp at hys_len
    rcases ys3 with _ | ⟨⟨p4, a4⟩, ys4⟩; · simp at hys_len
    rcases ys4 with _ | ⟨⟨p5, a5⟩, ys5⟩; · simp at hys_len
    rcases ys5 with _ | ⟨_, _⟩
    · dsimp only [List.foldr] at hys_fold
      rcases hys_fold with ⟨hp1_ge165, _, hp1_p, hp1_odd, ha1,
        hp12, _, hp2_p, _, ha2,
        hp23, _, hp3_p, _, ha3,
        hp34, _, hp4_p, _, ha4,
        hp45, _, hp5_p, _, ha5, _⟩
      have hprod :
          n = 81 * 5 * 13 ^ e13 * 61 ^ e61 * 151 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, pow_one]
        ring
      rw [hprod] at hn_lt hn_weird
      exact Erdos470Cutoff165H3Proof.box_false e13 e61 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5
        he13 he61 hp1_p hp2_p hp3_p hp4_p hp5_p hp1_ge165 hp1_odd hp12 hp23 hp34 hp45 ha1 ha2 ha3 ha4 ha5
        hn_lt hn_weird
    · simp at hys_len
  · cases hxs; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h; rename_i h; cases h
