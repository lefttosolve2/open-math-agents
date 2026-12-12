import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-!
# Erdős Problem #470 (`odd_weird_10_pow_21`) — Cutoff-129 `H4` Closure (100% Symbolic)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4`:
`closes [(3, 2, true), (7, 1, true), (11, 2, false), (23, 1, false), (29, 1, false)] 129 5 (10 ^ 21)`.

## Attribution
- Erdős Problem #470 (odd weird numbers).
- Wenjie Fang, *Odd weird numbers up to 10^21* (2022, arXiv:2207.12906).
- Defining upstream reduction (`main 4c6d8e72e09f`, blob `0a7fb5a1c0c2d410f93d300b96801fd4e1820544`).
- Adapts certified interval-seed lifting (`subsetSumIvs`, `cover_mul_prime_pow_sym`,
  `cover_mul_fixed_pow_sym`) and `9 ∣ n` / `7 ∣ n` modular excess exclusion from earlier
  accepted Erdős #470 proofs (cutoff-81 / cutoff-83 / cutoff-129).
-/

namespace Erdos470Cutoff129H4

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Divisor-sum arithmetic and unconditional prefix/tail bounds -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_mul_pred_lt {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ k ih =>
    have h1 : sigmaPE p (k + 1) = sigmaPE p k + p ^ (k + 1) := rfl
    rw [h1, add_mul]
    have h2 : p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1 + 1) := by
      have : p - 1 + 1 = p := by omega
      calc p ^ (k + 1) * (p - 1) + p ^ (k + 1) = p ^ (k + 1) * (p - 1 + 1) := by ring
        _ = p ^ (k + 1) * p := by rw [this]
        _ = p ^ (k + 1 + 1) := by rw [← pow_succ]
    omega

private lemma sigmaPE_ratio_le {p lo : ℕ} (hlo : 2 ≤ lo) (hle : lo ≤ p) (e : ℕ) :
    sigmaPE p e * (lo - 1) < p ^ e * lo := by
  have hp : 2 ≤ p := le_trans hlo hle
  have h1 : sigmaPE p e * (p - 1) < p ^ e * p := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt hp e
  have h2 : sigmaPE p e * (p - 1) * (lo - 1) < p ^ e * p * (lo - 1) :=
    Nat.mul_lt_mul_of_pos_right h1 (by omega)
  have h3 : p * (lo - 1) ≤ (p - 1) * lo := by
    have hpl : p * (lo - 1) + p = p * lo := by
      calc p * (lo - 1) + p = p * (lo - 1 + 1) := by ring
        _ = p * lo := by rw [show lo - 1 + 1 = lo by omega]
    have hlp : (p - 1) * lo + lo = p * lo := by
      calc (p - 1) * lo + lo = (p - 1 + 1) * lo := by ring
        _ = p * lo := by rw [show p - 1 + 1 = p by omega]
    omega
  have h4 : p ^ e * p * (lo - 1) ≤ p ^ e * lo * (p - 1) := by
    have := Nat.mul_le_mul_left (p ^ e) h3
    calc p ^ e * p * (lo - 1) = p ^ e * (p * (lo - 1)) := by ring
      _ ≤ p ^ e * ((p - 1) * lo) := this
      _ = p ^ e * lo * (p - 1) := by ring
  have h5 : sigmaPE p e * (lo - 1) * (p - 1) < p ^ e * lo * (p - 1) := by
    calc sigmaPE p e * (lo - 1) * (p - 1) = sigmaPE p e * (p - 1) * (lo - 1) := by ring
      _ < p ^ e * p * (lo - 1) := h2
      _ ≤ p ^ e * lo * (p - 1) := h4
  exact Nat.lt_of_mul_lt_mul_right h5

private lemma sigmaPE_eq_sum_divisors {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    change (∑ x ∈ Finset.range (k + 1), p ^ x) + p ^ (k + 1) = sigmaPE p k + p ^ (k + 1)
    rw [ih]

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have hm := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using hm

private lemma coprime_list_prod_right {p : ℕ} :
    ∀ (l : List ℕ), (∀ x ∈ l, Nat.Coprime p x) → Nat.Coprime p l.prod
  | [], _ => Nat.coprime_one_right p
  | x :: xs, h =>
    Nat.Coprime.mul_right (h x (List.mem_cons_self ..))
      (coprime_list_prod_right xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private lemma sum_divisors_eq_prod_sigmaPE :
    ∀ (l : List (ℕ × ℕ)),
      (∀ x ∈ l, x.1.Prime) →
      l.Pairwise (fun x y => x.1 < y.1) →
      ∑ d ∈ (Nat.divisors (l.map fun x => x.1 ^ x.2).prod), d =
        (l.map fun x => sigmaPE x.1 x.2).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hpr, hpw => by
    have hp : p.Prime := hpr (p, e) (List.mem_cons_self ..)
    have htl_pr : ∀ x ∈ tl, x.1.Prime := fun x hx => hpr x (List.mem_cons_of_mem _ hx)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hlt : ∀ x ∈ tl, p < x.1 := hpw_cons.1
    have hcop : Nat.Coprime (p ^ e) (tl.map fun x => x.1 ^ x.2).prod := by
      apply Nat.Coprime.pow_left
      apply coprime_list_prod_right
      intro y hy
      rcases List.mem_map.mp hy with ⟨⟨q, f⟩, hqf, rfl⟩
      apply Nat.Coprime.pow_right
      have hq : q.Prime := htl_pr (q, f) hqf
      have hne : p ≠ q := ne_of_lt (hlt (q, f) hqf)
      exact (hp.coprime_iff_not_dvd).mpr (fun hdvd => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd))
    simp only [List.map_cons, List.prod_cons]
    rw [sum_divisors_mul_coprime hcop, sigmaPE_eq_sum_divisors hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_pr hpw_cons.2]

private lemma abund_lo_strict5 {M sM p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 lo : ℕ}
    (hlo : 2 ≤ lo) (hp1 : lo ≤ p1) (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5)
    (hAb : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) <
      sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) :
    2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) * (lo + 7) <
      sM * lo * (lo + 2) * (lo + 4) * (lo + 6) * (lo + 8) := by
  have hp2 : lo + 2 ≤ p2 := by omega
  have hp3 : lo + 4 ≤ p3 := by omega
  have hp4 : lo + 6 ≤ p4 := by omega
  have hp5 : lo + 8 ≤ p5 := by omega
  have h1 := sigmaPE_ratio_le (p := p1) hlo hp1 a1
  have h2 := sigmaPE_ratio_le (p := p2) (lo := lo + 2) (by omega) hp2 a2
  have h3 := sigmaPE_ratio_le (p := p3) (lo := lo + 4) (by omega) hp3 a3
  have h4 := sigmaPE_ratio_le (p := p4) (lo := lo + 6) (by omega) hp4 a4
  have h5 := sigmaPE_ratio_le (p := p5) (lo := lo + 8) (by omega) hp5 a5
  have h2' : sigmaPE p2 a2 * (lo + 1) < p2 ^ a2 * (lo + 2) := by
    have : lo + 2 - 1 = lo + 1 := by omega
    rwa [this] at h2
  have h3' : sigmaPE p3 a3 * (lo + 3) < p3 ^ a3 * (lo + 4) := by
    have : lo + 4 - 1 = lo + 3 := by omega
    rwa [this] at h3
  have h4' : sigmaPE p4 a4 * (lo + 5) < p4 ^ a4 * (lo + 6) := by
    have : lo + 6 - 1 = lo + 5 := by omega
    rwa [this] at h4
  have h5' : sigmaPE p5 a5 * (lo + 7) < p5 ^ a5 * (lo + 8) := by
    have : lo + 8 - 1 = lo + 7 := by omega
    rwa [this] at h5
  have hsM_pos : 0 < sM := by
    rcases Nat.eq_zero_or_pos sM with rfl | h
    · simp at hAb
    · exact h
  have hmul : sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 *
      (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) * (lo + 7) <
      sM * lo * (lo + 2) * (lo + 4) * (lo + 6) * (lo + 8) *
        (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
    have ha := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h1 h2') h3') h4') h5'
    have hb := Nat.mul_lt_mul_of_pos_left ha hsM_pos
    calc sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 *
          (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) * (lo + 7)
        = sM * (sigmaPE p1 a1 * (lo - 1) * (sigmaPE p2 a2 * (lo + 1)) *
          (sigmaPE p3 a3 * (lo + 3)) * (sigmaPE p4 a4 * (lo + 5)) * (sigmaPE p5 a5 * (lo + 7))) := by ring
      _ < sM * (p1 ^ a1 * lo * (p2 ^ a2 * (lo + 2)) * (p3 ^ a3 * (lo + 4)) *
          (p4 ^ a4 * (lo + 6)) * (p5 ^ a5 * (lo + 8))) := hb
      _ = sM * lo * (lo + 2) * (lo + 4) * (lo + 6) * (lo + 8) *
          (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by ring
  have hlo1 : 0 < (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) * (lo + 7) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega)
  have hL : 2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) * (lo + 7) *
      (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) <
      sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 *
      (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) * (lo + 7) := by
    have h1 := Nat.mul_lt_mul_of_pos_right hAb hlo1
    calc 2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) * (lo + 7) *
          (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
        = 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) *
          ((lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) * (lo + 7)) := by ring
      _ < sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 *
          ((lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) * (lo + 7)) := h1
      _ = sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 *
          (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) * (lo + 7) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_trans hL hmul)

private lemma prime_ge_131 {p : ℕ} (h129 : 129 ≤ p) (hp : p.Prime) (hodd : Odd p) : 131 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 64 := by omega
  subst hm; norm_num at hp

private lemma prime_ge_137 {p : ℕ} (h133 : 133 ≤ p) (hp : p.Prime) (hodd : Odd p) : 137 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 66 ∨ m = 67 := by omega
  rcases hm with rfl | rfl <;> norm_num at hp

private lemma prime_ge_149 {p : ℕ} (h141 : 141 ≤ p) (hp : p.Prime) (hodd : Odd p) : 149 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 70 ∨ m = 71 ∨ m = 72 ∨ m = 73 := by omega
  rcases hm with rfl | rfl | rfl | rfl <;> norm_num at hp

private lemma sigma_B_lt (e11 e23 e29 : ℕ) :
    4410 * (104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 29 e29) <
      8671 * (63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29) := by
  have h11 : sigmaPE 11 e11 * 10 < 11 ^ e11 * 11 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 11) (by omega) e11
  have h23 : sigmaPE 23 e23 * 22 < 23 ^ e23 * 23 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 23) (by omega) e23
  have h29 : sigmaPE 29 e29 * 28 < 29 ^ e29 * 29 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 29) (by omega) e29
  have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h11 h23) h29
  have hscale := Nat.mul_lt_mul_of_pos_left hprod (by omega : 0 < 104 * 63)
  have hL : 88 * (4410 * (104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 29 e29)) =
      104 * 63 * (sigmaPE 11 e11 * 10 * (sigmaPE 23 e23 * 22) * (sigmaPE 29 e29 * 28)) := by ring
  have hR : 88 * (8671 * (63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29)) =
      104 * 63 * (11 ^ e11 * 11 * (23 ^ e23 * 23) * (29 ^ e29 * 29)) := by ring
  rw [← hL, ← hR] at hscale
  exact Nat.lt_of_mul_lt_mul_left hscale

private lemma sigma_n_lt_21_10 {e11 e23 e29 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (hp1 : 131 ≤ p1) (hp2 : 137 ≤ p2) (hp3 : 139 ≤ p3) (hp4 : 149 ≤ p4) (hp5 : 151 ≤ p5) :
    10 * (104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 29 e29 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) <
      21 * (63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
  have hB := sigma_B_lt e11 e23 e29
  have h1 := sigmaPE_ratio_le (p := p1) (lo := 131) (by omega) hp1 a1
  have h2 := sigmaPE_ratio_le (p := p2) (lo := 137) (by omega) hp2 a2
  have h3 := sigmaPE_ratio_le (p := p3) (lo := 139) (by omega) hp3 a3
  have h4 := sigmaPE_ratio_le (p := p4) (lo := 149) (by omega) hp4 a4
  have h5 := sigmaPE_ratio_le (p := p5) (lo := 151) (by omega) hp5 a5
  have h1' : sigmaPE p1 a1 * 130 < p1 ^ a1 * 131 := by simpa using h1
  have h2' : sigmaPE p2 a2 * 136 < p2 ^ a2 * 137 := by simpa using h2
  have h3' : sigmaPE p3 a3 * 138 < p3 ^ a3 * 139 := by simpa using h3
  have h4' : sigmaPE p4 a4 * 148 < p4 ^ a4 * 149 := by simpa using h4
  have h5' : sigmaPE p5 a5 * 150 < p5 ^ a5 * 151 := by simpa using h5
  have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hB h1') h2') h3') h4') h5'
  have hconst : 10 * (8671 * 131 * 137 * 139 * 149 * 151) ≤
      21 * (4410 * 130 * 136 * 138 * 148 * 150) := by decide
  set B := 63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29
  set sB := 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 29 e29
  set N := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  set sN := sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5
  have hA : (4410 * 130 * 136 * 138 * 148 * 150) * (10 * sN) <
      (8671 * 131 * 137 * 139 * 149 * 151) * (10 * N) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hprod (by omega : 0 < 10)
    calc (4410 * 130 * 136 * 138 * 148 * 150) * (10 * sN)
        = 10 * (4410 * sB * (sigmaPE p1 a1 * 130) * (sigmaPE p2 a2 * 136) *
            (sigmaPE p3 a3 * 138) * (sigmaPE p4 a4 * 148) * (sigmaPE p5 a5 * 150)) := by ring
      _ < 10 * (8671 * B * (p1 ^ a1 * 131) * (p2 ^ a2 * 137) *
            (p3 ^ a3 * 139) * (p4 ^ a4 * 149) * (p5 ^ a5 * 151)) := hmul
      _ = (8671 * 131 * 137 * 139 * 149 * 151) * (10 * N) := by ring
  have hB' : (8671 * 131 * 137 * 139 * 149 * 151) * (10 * N) ≤
      (4410 * 130 * 136 * 138 * 148 * 150) * (21 * N) := by
    have := Nat.mul_le_mul_right N hconst
    calc (8671 * 131 * 137 * 139 * 149 * 151) * (10 * N)
        = (10 * (8671 * 131 * 137 * 139 * 149 * 151)) * N := by ring
      _ ≤ (21 * (4410 * 130 * 136 * 138 * 148 * 150)) * N := this
      _ = (4410 * 130 * 136 * 138 * 148 * 150) * (21 * N) := by ring
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hA hB')

private lemma p1_le_289 {e11 e23 e29 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (hp1_odd : Odd p1) (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5)
    (hAb : 2 * (63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) <
      104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 29 e29 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) :
    p1 ≤ 289 := by
  by_contra hgt
  rcases hp1_odd with ⟨m, hm⟩
  have hp1 : 291 ≤ p1 := by omega
  set B := 63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29
  set sB := 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 29 e29
  have hstr := abund_lo_strict5 (lo := 291) (by omega) hp1 h12 h23 h34 h45 hAb
  simp only [Nat.reduceSub, Nat.reduceAdd] at hstr
  have hB_lt := sigma_B_lt e11 e23 e29
  have h1 : 4410 * (2 * B * 290 * 292 * 294 * 296 * 298) <
      4410 * (sB * 291 * 293 * 295 * 297 * 299) :=
    Nat.mul_lt_mul_of_pos_left hstr (by omega)
  have h2 : 4410 * (sB * 291 * 293 * 295 * 297 * 299) <
      8671 * B * (291 * 293 * 295 * 297 * 299) := by
    have := Nat.mul_lt_mul_of_pos_right hB_lt (by omega : 0 < 291 * 293 * 295 * 297 * 299)
    calc 4410 * (sB * 291 * 293 * 295 * 297 * 299)
        = 4410 * sB * (291 * 293 * 295 * 297 * 299) := by ring
      _ < 8671 * B * (291 * 293 * 295 * 297 * 299) := this
  have h3 : 8671 * (291 * 293 * 295 * 297 * 299) ≤
      4410 * (2 * 290 * 292 * 294 * 296 * 298) := by decide
  have h4 : 8671 * B * (291 * 293 * 295 * 297 * 299) ≤
      4410 * (2 * B * 290 * 292 * 294 * 296 * 298) := by
    have := Nat.mul_le_mul_left B h3
    calc 8671 * B * (291 * 293 * 295 * 297 * 299)
        = B * (8671 * (291 * 293 * 295 * 297 * 299)) := by ring
      _ ≤ B * (4410 * (2 * 290 * 292 * 294 * 296 * 298)) := this
      _ = 4410 * (2 * B * 290 * 292 * 294 * 296 * 298) := by ring
  exact not_lt_of_ge h4 (lt_trans h1 h2)

/- ### Part 2: Certified interval seeds (`15,939`, `7,623`, `T11`) and symmetric lifting -/

private lemma pseudoperfect_of_complement {n Δ : ℕ} (hn : 0 < n)
    (hDelta : ∑ d ∈ n.divisors, d = 2 * n + Δ)
    (T : Finset ℕ) (hT : T ⊆ n.properDivisors) (hsum : ∑ d ∈ T, d = Δ) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have h1 : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  have h2 : ∑ d ∈ n.properDivisors \ T, d + ∑ d ∈ T, d = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff hT
  omega

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if iv.2 + 1 < a then iv :: (a, b) :: rest
    else if b + 1 < iv.1 then (a, b) :: pushIv iv rest
    else pushIv (min iv.1 a, max iv.2 b) rest

private def mergeIvs : List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], acc => acc
  | iv :: rest, acc => mergeIvs rest (pushIv iv acc)

private def stepIvs (ivs : List (ℕ × ℕ)) (d : ℕ) : List (ℕ × ℕ) :=
  mergeIvs (ivs.map fun (a, b) => (a + d, b + d)) ivs

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  induction acc generalizing iv with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj; exact hiv t ht1 ht2
  | cons ab rest ih =>
    rcases ab with ⟨a, b⟩
    have hab : ∀ t, a ≤ t → t ≤ b → ∃ T ⊆ S, ∑ d ∈ T, d = t := hacc (a, b) (List.mem_cons_self ..)
    have hrest : ValidIvs S rest := fun j hj => hacc j (List.mem_cons_of_mem _ hj)
    unfold pushIv
    split_ifs with h1 h2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact hiv t ht1 ht2
      · exact hacc j hj' t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact hab t ht1 ht2
      · exact ih hiv hrest j hj' t ht1 ht2
    · apply ih _ hrest
      intro t ht1 ht2
      by_cases hle : t ≤ iv.2
      · by_cases hge : iv.1 ≤ t
        · exact hiv t hge hle
        · exact hab t (by omega) (by omega)
      · exact hab t (by omega) (by omega)

private lemma validIvs_mergeIvs {S : Finset ℕ} :
    ∀ {xs acc : List (ℕ × ℕ)}, ValidIvs S xs → ValidIvs S acc → ValidIvs S (mergeIvs xs acc)
  | [], _, _, hacc => hacc
  | iv :: rest, _acc, hxs, hacc =>
    validIvs_mergeIvs (xs := rest)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hxs iv (List.mem_cons_self ..)) hacc)

private lemma validIvs_stepIvs {S : Finset ℕ} {ivs : List (ℕ × ℕ)} {d : ℕ}
    (hd : d ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert d S) (stepIvs ivs d) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    rcases List.mem_map.mp hj with ⟨⟨a, b⟩, hab, rfl⟩
    dsimp only at ht1 ht2
    have ht_sub : a ≤ t - d ∧ t - d ≤ b := by omega
    obtain ⟨T, hT, hsum⟩ := h (a, b) hab (t - d) ht_sub.1 ht_sub.2
    refine ⟨insert d T, Finset.insert_subset_insert d hT, ?_⟩
    have hdT : d ∉ T := fun hm => hd (hT hm)
    rw [Finset.sum_insert hdT, hsum]; omega
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hsum⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert d S), hsum⟩

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs :
    ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

private def checkSeed (B sumB lo hi : ℕ) (L : List ℕ) : Bool :=
  let ivs := subsetSumIvs L
  nodupBool L &&
  L.all (fun d => decide (B % d = 0) && decide (d < B)) &&
  decide (L.sum = sumB) &&
  ivs.any (fun iv => decide (iv.1 ≤ lo) && decide (hi ≤ iv.2))

private lemma seed_sound {B sumB lo hi : ℕ} {L : List ℕ} (h : checkSeed B sumB lo hi L = true) :
    (∀ d ∈ L.toFinset, d ∣ B ∧ d < B) ∧
    ∑ d ∈ L.toFinset, d = sumB ∧
    ∀ t, lo ≤ t → t ≤ hi → ∃ T ⊆ L.toFinset, ∑ d ∈ T, d = t := by
  simp only [checkSeed, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hnd_b, hdvd_b⟩, hsum_eq⟩, ⟨iv, hiv_mem, hiv_lo, hiv_hi⟩⟩
  have hnd : L.Nodup := nodup_of_nodupBool hnd_b
  have hvalid := validIvs_subsetSumIvs L hnd
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    have hmem : d ∈ L := List.mem_toFinset.mp hd
    have hpair := hdvd_b d hmem
    exact ⟨Nat.dvd_of_mod_eq_zero hpair.1, hpair.2⟩
  · rw [List.sum_toFinset _ hnd]; simpa using hsum_eq
  · intro t ht1 ht2
    exact hvalid iv hiv_mem t (le_trans hiv_lo ht1) (le_trans ht2 hiv_hi)

private def divs15939 : List ℕ :=
[5313, 2277, 1771, 1449, 759, 693, 483, 253, 231, 207, 161, 99,
  77, 69, 63, 33, 23, 21, 11, 9, 7, 3, 1]

private def divs7623 : List ℕ :=
[2541, 1089, 847, 693, 363, 231, 121, 99, 77, 63, 33, 21,
  11, 9, 7, 3, 1]

private def divsT11 : List ℕ :=
[207, 203, 161, 87, 69, 63, 29, 23, 21, 9, 7, 3, 1]

private lemma seed_15939_ok : checkSeed 15939 14013 7 14006 divs15939 = true := by decide +kernel
private lemma seed_7623_ok : checkSeed 7623 6209 60 6149 divs7623 = true := by decide +kernel
private lemma seed_t11_ok : checkSeed 42021 883 60 823 divsT11 = true := by decide +kernel

private lemma symCov_mul_prime_disjoint {U A : Finset ℕ} {L q : ℕ}
    (hL : 0 < L) (hq : 2 ≤ q)
    (hndvd : ∀ u ∈ U, ¬ q ∣ u)
    (hstep : 2 * L + q * L ≤ (∑ d ∈ U, d) + 1)
    (h2L_A : 2 * L ≤ ∑ d ∈ A, d)
    (hU : ∀ t, L ≤ t → t ≤ (∑ d ∈ U, d) - L → ∃ T ⊆ U, ∑ d ∈ T, d = t)
    (hA : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t) :
    ∃ A' : Finset ℕ,
      (∀ d ∈ A', d ∈ U ∨ ∃ x ∈ A, d = x * q) ∧
      ∑ d ∈ A', d = (∑ d ∈ U, d) + q * (∑ d ∈ A, d) ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ U, d) + q * (∑ d ∈ A, d) - L → ∃ T ⊆ A', ∑ d ∈ T, d = t := by
  set SU := ∑ d ∈ U, d
  set SA := ∑ d ∈ A, d
  let img := A.image (· * q)
  have hdisj : Disjoint U img := by
    rw [Finset.disjoint_left]
    intro d hd himg
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
    exact hndvd (y * q) hd (dvd_mul_left q y)
  have hinj : ∀ x ∈ A, ∀ y ∈ A, x * q = y * q → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) h
  have himg_sum : ∑ d ∈ img, d = q * SA := by
    rw [Finset.sum_image hinj, ← Finset.sum_mul]; dsimp only [SA]; ring
  refine ⟨U ∪ img, ?_, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hdU | hdI
    · exact Or.inl hdU
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
      exact Or.inr ⟨y, hy, rfl⟩
  · rw [Finset.sum_union hdisj, himg_sum]
  · intro t ht1 ht2
    by_cases hlow : t ≤ SU - L
    · obtain ⟨T, hT, hs⟩ := hU t ht1 hlow
      exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
    · by_cases hmid : t ≤ q * (SA - L) + (SU - L)
      · have hqL : q * L + L ≤ t := by omega
        set a := min (SA - L) ((t - L) / q)
        have ha_lo : L ≤ a := by
          apply le_min (by omega)
          rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
          have : L * q = q * L := Nat.mul_comm L q
          omega
        have ha_hi : a ≤ SA - L := min_le_left _ _
        have hqa_le : q * a ≤ t - L := by
          have hdiv : a ≤ (t - L) / q := min_le_right _ _
          exact le_trans (Nat.mul_le_mul_left q hdiv) (Nat.mul_div_le (t - L) q)
        set r := t - q * a
        have hr_lo : L ≤ r := by omega
        have hr_hi : r ≤ SU - L := by
          by_cases hcmp : (t - L) / q ≤ SA - L
          · have ha_eq : a = (t - L) / q := min_eq_right hcmp
            have hmod : t - L = q * ((t - L) / q) + (t - L) % q := (Nat.div_add_mod (t - L) q).symm
            have hrem : (t - L) % q < q := Nat.mod_lt _ (by omega)
            have hr_lt : r ≤ L + q - 1 := by dsimp only [r]; rw [ha_eq]; omega
            have hq_le : q ≤ q * L := Nat.le_mul_of_pos_right q hL
            omega
          · have ha_eq : a = SA - L := min_eq_left (by omega)
            dsimp only [r]; rw [ha_eq]; omega
        obtain ⟨T1, hT1, hs1⟩ := hU r hr_lo hr_hi
        obtain ⟨T2, hT2, hs2⟩ := hA a ha_lo ha_hi
        let T2' := T2.image (· * q)
        have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
        have hTdisj : Disjoint T1 T2' :=
          Finset.disjoint_of_subset_left hT1 (Finset.disjoint_of_subset_right hT2'_sub hdisj)
        have hT2'_sum : ∑ d ∈ T2', d = q * a := by
          have hinj2 : ∀ x ∈ T2, ∀ y ∈ T2, x * q = y * q → x = y := fun x hx y hy =>
            hinj x (hT2 hx) y (hT2 hy)
          rw [Finset.sum_image hinj2, ← Finset.sum_mul, hs2]; ring
        refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
        rw [Finset.sum_union hTdisj, hs1, hT2'_sum]; omega
      · set s := SU + q * SA - t
        have hs1 : L ≤ s := by omega
        have hqL_le : q * L ≤ SU := by omega
        have hs2 : s ≤ q * (SA - L) + (SU - L) := by
          have hqL2 : q * (SA - L) + q * L = q * SA := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ SA)]
          omega
        by_cases hslow : s ≤ SU - L
        · obtain ⟨T, hT, hs⟩ := hU s hs1 hslow
          have hTsub : T ⊆ U ∪ img := Finset.Subset.trans hT Finset.subset_union_left
          refine ⟨(U ∪ img) \ T, Finset.sdiff_subset, ?_⟩
          have hsd : ∑ d ∈ (U ∪ img) \ T, d + ∑ d ∈ T, d = ∑ d ∈ U ∪ img, d := Finset.sum_sdiff hTsub
          rw [Finset.sum_union hdisj, himg_sum, hs] at hsd
          omega
        · have hqLs : q * L + L ≤ s := by omega
          set a := min (SA - L) ((s - L) / q)
          have ha_lo : L ≤ a := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
            have : L * q = q * L := Nat.mul_comm L q
            omega
          have ha_hi : a ≤ SA - L := min_le_left _ _
          have hqa_le : q * a ≤ s - L := by
            have hdiv : a ≤ (s - L) / q := min_le_right _ _
            exact le_trans (Nat.mul_le_mul_left q hdiv) (Nat.mul_div_le (s - L) q)
          set r := s - q * a
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ SU - L := by
            by_cases hcmp : (s - L) / q ≤ SA - L
            · have ha_eq : a = (s - L) / q := min_eq_right hcmp
              have hmod : s - L = q * ((s - L) / q) + (s - L) % q := (Nat.div_add_mod (s - L) q).symm
              have hrem : (s - L) % q < q := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + q - 1 := by dsimp only [r]; rw [ha_eq]; omega
              have hq_le : q ≤ q * L := Nat.le_mul_of_pos_right q hL
              omega
            · have ha_eq : a = SA - L := min_eq_left (by omega)
              dsimp only [r]; rw [ha_eq]; omega
          obtain ⟨T1, hT1, hs1'⟩ := hU r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2'⟩ := hA a ha_lo ha_hi
          let T2' := T2.image (· * q)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hTdisj : Disjoint T1 T2' :=
            Finset.disjoint_of_subset_left hT1 (Finset.disjoint_of_subset_right hT2'_sub hdisj)
          have hT2'_sum : ∑ d ∈ T2', d = q * a := by
            have hinj2 : ∀ x ∈ T2, ∀ y ∈ T2, x * q = y * q → x = y := fun x hx y hy =>
              hinj x (hT2 hx) y (hT2 hy)
            rw [Finset.sum_image hinj2, ← Finset.sum_mul, hs2']; ring
          have hTsub : T1 ∪ T2' ⊆ U ∪ img := Finset.union_subset_union hT1 hT2'_sub
          refine ⟨(U ∪ img) \ (T1 ∪ T2'), Finset.sdiff_subset, ?_⟩
          have hsd : ∑ d ∈ (U ∪ img) \ (T1 ∪ T2'), d + ∑ d ∈ T1 ∪ T2', d = ∑ d ∈ U ∪ img, d :=
            Finset.sum_sdiff hTsub
          rw [Finset.sum_union hdisj, himg_sum, Finset.sum_union hTdisj, hs1', hT2'_sum] at hsd
          omega

private lemma cover_mul_prime_pow_sym {M L q : ℕ} (hL : 0 < L) (hq : q.Prime) (hcop : Nat.Coprime q M)
    {A0 : Finset ℕ} (hA0_dvd : ∀ d ∈ A0, d ∣ M ∧ d < M)
    (hstep : 2 * L + q * L ≤ (∑ d ∈ A0, d) + 1)
    (h2L : 2 * L ≤ ∑ d ∈ A0, d)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A0, d) - L → ∃ T ⊆ A0, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∃ Ak : Finset ℕ,
      (∀ d ∈ Ak, d ∣ M * q ^ k ∧ d < M * q ^ k) ∧
      q ^ k * (∑ d ∈ A0, d) ≤ ∑ d ∈ Ak, d ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ Ak, d) - L → ∃ T ⊆ Ak, ∑ d ∈ T, d = t := by
  intro k
  induction k with
  | zero =>
    refine ⟨A0, by simpa using hA0_dvd, by simp, hcov⟩
  | succ j ih =>
    obtain ⟨Aj, hAj_dvd, hAj_sum, hAj_cov⟩ := ih
    have hndvd : ∀ u ∈ A0, ¬ q ∣ u := by
      intro u hu hqu
      have hqM : q ∣ M := dvd_trans hqu (hA0_dvd u hu).1
      have hq1 : q ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd (dvd_refl q) hqM
      exact hq.not_dvd_one hq1
    have h2L_Aj : 2 * L ≤ ∑ d ∈ Aj, d := by
      have h1 : 1 ≤ q ^ j := Nat.one_le_pow j q hq.pos
      have h2 : ∑ d ∈ A0, d ≤ q ^ j * (∑ d ∈ A0, d) := Nat.le_mul_of_pos_left _ h1
      omega
    obtain ⟨A', hA'_mem, hA'_sum, hA'_cov⟩ :=
      symCov_mul_prime_disjoint hL hq.two_le hndvd hstep h2L_Aj hcov hAj_cov
    refine ⟨A', ?_, ?_, by rwa [hA'_sum]⟩
    · intro d hd
      have hpow : M * q ^ (j + 1) = (M * q ^ j) * q := by rw [pow_succ]; ring
      rw [hpow]
      rcases hA'_mem d hd with hd0 | ⟨x, hx, rfl⟩
      · have h0 := hA0_dvd d hd0
        have hM_le : M ≤ M * q ^ j := Nat.le_mul_of_pos_right M (Nat.one_le_pow j q hq.pos)
        have hlt : M * q ^ j < (M * q ^ j) * q := by
          have hpos : 0 < M * q ^ j := lt_of_le_of_lt (Nat.zero_le d) (lt_of_lt_of_le h0.2 hM_le)
          exact lt_mul_of_one_lt_right hpos hq.one_lt
        exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h0.1 _) q,
          lt_trans (lt_of_lt_of_le h0.2 hM_le) hlt⟩
      · have hx' := hAj_dvd x hx
        exact ⟨mul_dvd_mul_right hx'.1 q, Nat.mul_lt_mul_of_pos_right hx'.2 hq.pos⟩
    · rw [hA'_sum]
      have hmul : q ^ (j + 1) * (∑ d ∈ A0, d) = q * (q ^ j * (∑ d ∈ A0, d)) := by
        rw [pow_succ']; ring
      rw [hmul]
      have := Nat.mul_le_mul_left q hAj_sum
      omega

private lemma cover_mul_fixed_pow_sym {M C L q : ℕ} (hL : 0 < L) (hq : q.Prime) (hC_dvd : C ∣ M)
    (hcop : Nat.Coprime q C)
    {U A0 : Finset ℕ}
    (hU_dvd : ∀ u ∈ U, u ∣ C ∧ u < M)
    (hU_step : 2 * L + q * L ≤ (∑ d ∈ U, d) + 1)
    (hU_cov : ∀ t, L ≤ t → t ≤ (∑ d ∈ U, d) - L → ∃ T ⊆ U, ∑ d ∈ T, d = t)
    (hA0_dvd : ∀ d ∈ A0, d ∣ M ∧ d < M)
    (h2L : 2 * L ≤ ∑ d ∈ A0, d)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A0, d) - L → ∃ T ⊆ A0, ∑ d ∈ T, d = t) :
    ∀ k : ℕ, ∃ Ak : Finset ℕ,
      (∀ d ∈ Ak, d ∣ M * q ^ k ∧ d < M * q ^ k) ∧
      q ^ k * (∑ d ∈ A0, d) ≤ ∑ d ∈ Ak, d ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ Ak, d) - L → ∃ T ⊆ Ak, ∑ d ∈ T, d = t := by
  intro k
  induction k with
  | zero =>
    refine ⟨A0, by simpa using hA0_dvd, by simp, hcov⟩
  | succ j ih =>
    obtain ⟨Aj, hAj_dvd, hAj_sum, hAj_cov⟩ := ih
    have hndvd : ∀ u ∈ U, ¬ q ∣ u := by
      intro u hu hqu
      have hqC : q ∣ C := dvd_trans hqu (hU_dvd u hu).1
      have hq1 : q ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd (dvd_refl q) hqC
      exact hq.not_dvd_one hq1
    have h2L_Aj : 2 * L ≤ ∑ d ∈ Aj, d := by
      have h1 : 1 ≤ q ^ j := Nat.one_le_pow j q hq.pos
      have h2 : ∑ d ∈ A0, d ≤ q ^ j * (∑ d ∈ A0, d) := Nat.le_mul_of_pos_left _ h1
      omega
    obtain ⟨A', hA'_mem, hA'_sum, hA'_cov⟩ :=
      symCov_mul_prime_disjoint hL hq.two_le hndvd hU_step h2L_Aj hU_cov hAj_cov
    refine ⟨A', ?_, ?_, by rwa [hA'_sum]⟩
    · intro d hd
      have hpow : M * q ^ (j + 1) = (M * q ^ j) * q := by rw [pow_succ]; ring
      rw [hpow]
      rcases hA'_mem d hd with hdU | ⟨x, hx, rfl⟩
      · have h0 := hU_dvd d hdU
        have hM_le : M ≤ M * q ^ j := Nat.le_mul_of_pos_right M (Nat.one_le_pow j q hq.pos)
        have hlt : M * q ^ j < (M * q ^ j) * q := by
          have hpos : 0 < M * q ^ j := lt_of_le_of_lt (Nat.zero_le d) (lt_of_lt_of_le h0.2 hM_le)
          exact lt_mul_of_one_lt_right hpos hq.one_lt
        exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h0.1 hC_dvd) (q ^ j)) q,
          lt_trans (lt_of_lt_of_le h0.2 hM_le) hlt⟩
      · have hx' := hAj_dvd x hx
        exact ⟨mul_dvd_mul_right hx'.1 q, Nat.mul_lt_mul_of_pos_right hx'.2 hq.pos⟩
    · rw [hA'_sum]
      have hmul : q ^ (j + 1) * (∑ d ∈ A0, d) = q * (q ^ j * (∑ d ∈ A0, d)) := by
        rw [pow_succ']; ring
      rw [hmul]
      have := Nat.mul_le_mul_left q hAj_sum
      omega

private lemma close_7_59 {e11 e23 e29 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 Δ : ℕ}
    (he11 : 2 ≤ e11) (he23 : 1 ≤ e23)
    (hp1_131 : 131 ≤ p1) (hp2_137 : 137 ≤ p2) (hp3_139 : 139 ≤ p3) (hp4_149 : 149 ≤ p4) (hp5_151 : 151 ≤ p5)
    (hDelta : ∑ d ∈ (63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      2 * (63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ)
    (hlo : 7 ≤ Δ) (hhi : Δ ≤ 59) :
    (63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).Pseudoperfect := by
  set n := 63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have hn_pos : 0 < n := by positivity
  have h15939_dvd : 15939 ∣ n := by
    have h11 : 11 ^ e11 = 11 * 11 ^ (e11 - 1) := by
      rw [← pow_succ', show e11 - 1 + 1 = e11 by omega]
    have h23 : 23 ^ e23 = 23 * 23 ^ (e23 - 1) := by
      rw [← pow_succ', show e23 - 1 + 1 = e23 by omega]
    refine ⟨11 ^ (e11 - 1) * 23 ^ (e23 - 1) * 29 ^ e29 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, ?_⟩
    dsimp only [n]; rw [h11, h23]; ring
  obtain ⟨h0_dvd, _, h0_cov⟩ := seed_sound seed_15939_ok
  obtain ⟨T, hT_sub, hT_sum⟩ := h0_cov Δ hlo (by omega)
  have hT_pd : T ⊆ n.properDivisors := by
    intro d hd
    have hpair := h0_dvd d (hT_sub hd)
    rw [Nat.mem_properDivisors]
    refine ⟨dvd_trans hpair.1 h15939_dvd, ?_⟩
    have hle : 15939 ≤ n := Nat.le_of_dvd hn_pos h15939_dvd
    omega
  exact pseudoperfect_of_complement hn_pos hDelta T hT_pd hT_sum

private lemma close_ge60 {e11 e23 e29 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 Δ : ℕ}
    (he11 : 2 ≤ e11) (he23 : 1 ≤ e23) (he29 : 1 ≤ e29)
    (hp1_131 : 131 ≤ p1) (hp1_p : p1.Prime) (hp1_odd : Odd p1) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_137 : 137 ≤ p2) (hp2_p : p2.Prime) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_139 : 139 ≤ p3) (hp3_p : p3.Prime) (ha3 : 1 ≤ a3)
    (hp34 : p3 + 2 ≤ p4) (hp4_149 : 149 ≤ p4) (hp4_p : p4.Prime) (ha4 : 1 ≤ a4)
    (hp45 : p4 + 2 ≤ p5) (hp5_151 : 151 ≤ p5) (hp5_p : p5.Prime) (ha5 : 1 ≤ a5)
    (hn_lt : 63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < LIMIT)
    (hsum_eq : ∑ d ∈ (63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 29 e29 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hDelta : ∑ d ∈ (63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      2 * (63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ)
    (hΔ_ge : 60 ≤ Δ) :
    (63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).Pseudoperfect := by
  set B := 63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29
  set n := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have hn_pos : 0 < n := by positivity
  -- Step 1: 10 * Δ < n
  have h10Δ : 10 * Δ < n := by
    have h21 := sigma_n_lt_21_10 (e11 := e11) (e23 := e23) (e29 := e29)
      (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5) hp1_131 hp2_137 hp3_139 hp4_149 hp5_151
    rw [← hsum_eq, hDelta] at h21
    dsimp only [n, B] at h21 ⊢
    omega
  -- Step 2: Unconditional upper bounds on p1..p4
  have hAb : 2 * n < 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 29 e29 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
    rw [← hsum_eq, hDelta]; dsimp only [n, B]; omega
  have hp1_le : p1 ≤ 289 := p1_le_289 hp1_odd hp12 hp23 hp34 hp45 hAb
  have h11g : 121 ≤ 11 ^ e11 := le_trans (by decide : 121 ≤ 11 ^ 2) (Nat.pow_le_pow_right (by omega : 0 < 11) he11)
  have h23g : 23 ≤ 23 ^ e23 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 23) he23
  have h29g : 29 ≤ 29 ^ e29 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 29) he29
  have hB_ge : 5084541 ≤ B :=
    le_trans (by decide : 5084541 ≤ 63 * 121 * 23 * 29)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 63 h11g) h23g) h29g)
  have hp1g : 131 ≤ p1 ^ a1 := le_trans hp1_131 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2g : 137 ≤ p2 ^ a2 := le_trans hp2_137 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3g : 139 ≤ p3 ^ a3 := le_trans hp3_139 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4g : 149 ≤ p4 ^ a4 := le_trans hp4_149 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  have hp5g : 151 ≤ p5 ^ a5 := le_trans hp5_151 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5)
  have hp2a : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2
  have hp3a : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3
  have hp4a : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4
  have hp5a : p5 ≤ p5 ^ a5 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5
  have hp2_le : p2 ≤ 1106 := by
    by_contra hgt
    have h2 : 1107 ≤ p2 ^ a2 := le_trans (by omega) hp2a
    have h3 : 1107 ≤ p3 ^ a3 := le_trans (by omega) hp3a
    have h4 : 1107 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 1107 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) h2) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 5084541 * 131 * 1107 * 1107 * 1107 * 1107) hmul) hn_lt
  have hp3_le : p3 ≤ 2221 := by
    by_contra hgt
    have h3 : 2222 ≤ p3 ^ a3 := le_trans (by omega) hp3a
    have h4 : 2222 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 2222 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 5084541 * 131 * 137 * 2222 * 2222 * 2222) hmul) hn_lt
  have hp4_le : p4 ≤ 8879 := by
    by_contra hgt
    have h4 : 8880 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 8880 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) hp3g) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 5084541 * 131 * 137 * 139 * 8880 * 8880) hmul) hn_lt
  -- Step 3: Build [60, SA - 60] seed for B = 63 * 11^e11 * 23^e23 * 29^e29 with B ≤ 2 * SA
  obtain ⟨h0_dvd, h0_sum, h0_cov⟩ := seed_sound seed_7623_ok
  have h0_cov60 : ∀ t, 60 ≤ t → t ≤ (∑ d ∈ divs7623.toFinset, d) - 60 →
      ∃ T ⊆ divs7623.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 =>
    h0_cov t ht1 (by rw [h0_sum] at ht2; omega)
  -- Lift 23^e23 onto 7623 = 63 * 11^2
  obtain ⟨A23, hA23_dvd, hA23_sum, hA23_cov⟩ :=
    cover_mul_prime_pow_sym (M := 7623) (L := 60) (q := 23) (by omega) (by norm_num) (by decide)
      h0_dvd (by rw [h0_sum]; omega) (by rw [h0_sum]; omega) h0_cov60 e23
  rw [h0_sum] at hA23_sum
  have hSA23_ge : 6209 * 23 ≤ ∑ d ∈ A23, d :=
    le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_right 6209 h23g) hA23_sum
  -- Lift 29^e29 onto 7623 * 23^e23
  have hcop29 : Nat.Coprime 29 (7623 * 23 ^ e23) :=
    Nat.Coprime.mul_right (by decide) (Nat.Coprime.pow_right e23 (by decide))
  obtain ⟨A29, hA29_dvd, hA29_sum, hA29_cov⟩ :=
    cover_mul_prime_pow_sym (M := 7623 * 23 ^ e23) (L := 60) (q := 29) (by omega) (by norm_num) hcop29
      hA23_dvd (by omega) (by omega) hA23_cov e29
  have hSA29_ge : 6209 * 23 ^ e23 * 29 ^ e29 ≤ ∑ d ∈ A29, d := by
    calc 6209 * 23 ^ e23 * 29 ^ e29 = 29 ^ e29 * (23 ^ e23 * 6209) := by ring
      _ ≤ 29 ^ e29 * (∑ d ∈ A23, d) := Nat.mul_le_mul_left _ hA23_sum
      _ ≤ ∑ d ∈ A29, d := hA29_sum
  -- Lift 11^(e11 - 2) onto M29 = 7623 * 23^e23 * 29^e29 using divsT11 ⊆ divisors(42021 = 63*23*29)
  set M29 := 7623 * 23 ^ e23 * 29 ^ e29
  have h42021_dvd : 42021 ∣ M29 := by
    have h23 : 23 ^ e23 = 23 * 23 ^ (e23 - 1) := by
      rw [← pow_succ', show e23 - 1 + 1 = e23 by omega]
    have h29 : 29 ^ e29 = 29 * 29 ^ (e29 - 1) := by
      rw [← pow_succ', show e29 - 1 + 1 = e29 by omega]
    refine ⟨121 * 23 ^ (e23 - 1) * 29 ^ (e29 - 1), ?_⟩
    dsimp only [M29]; rw [h23, h29]; ring
  obtain ⟨ht11_dvd, ht11_sum, ht11_cov⟩ := seed_sound seed_t11_ok
  have hM29_ge : 42021 ≤ M29 := Nat.le_of_dvd (by positivity) h42021_dvd
  have ht11_dvd' : ∀ u ∈ divsT11.toFinset, u ∣ 42021 ∧ u < M29 := fun u hu =>
    ⟨(ht11_dvd u hu).1, lt_of_lt_of_le (ht11_dvd u hu).2 hM29_ge⟩
  have ht11_cov' : ∀ t, 60 ≤ t → t ≤ (∑ d ∈ divsT11.toFinset, d) - 60 →
      ∃ T ⊆ divsT11.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 =>
    ht11_cov t ht1 (by rw [ht11_sum] at ht2; omega)
  have hSA29_lo : 6209 ≤ ∑ d ∈ A29, d := by
    have h1 : 1 ≤ 23 ^ e23 * 29 ^ e29 := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
    have h2 : 6209 ≤ 6209 * (23 ^ e23 * 29 ^ e29) := Nat.le_mul_of_pos_right 6209 h1
    calc 6209 ≤ 6209 * (23 ^ e23 * 29 ^ e29) := h2
      _ = 6209 * 23 ^ e23 * 29 ^ e29 := by ring
      _ ≤ ∑ d ∈ A29, d := hSA29_ge
  obtain ⟨AB, hAB_dvd0, hAB_sum0, hAB_cov⟩ :=
    cover_mul_fixed_pow_sym (M := M29) (C := 42021) (L := 60) (q := 11) (by omega) (by norm_num)
      h42021_dvd (by decide) ht11_dvd' (by rw [ht11_sum]; omega) ht11_cov'
      hA29_dvd (by omega) hA29_cov (e11 - 2)
  have h11_split : 121 * 11 ^ (e11 - 2) = 11 ^ e11 := by
    have : 11 ^ 2 * 11 ^ (e11 - 2) = 11 ^ (2 + (e11 - 2)) := (pow_add 11 2 (e11 - 2)).symm
    have hsum2 : 2 + (e11 - 2) = e11 := by omega
    rw [hsum2] at this
    simpa using this
  have hB_eq : M29 * 11 ^ (e11 - 2) = B := by
    dsimp only [M29, B]
    calc 7623 * 23 ^ e23 * 29 ^ e29 * 11 ^ (e11 - 2)
        = 63 * (121 * 11 ^ (e11 - 2)) * 23 ^ e23 * 29 ^ e29 := by ring
      _ = 63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29 := by rw [h11_split]
  rw [hB_eq] at hAB_dvd0
  have hB_le_2SAB : B ≤ 2 * (∑ d ∈ AB, d) := by
    have hchain : 6209 * (11 ^ (e11 - 2) * 23 ^ e23 * 29 ^ e29) ≤ ∑ d ∈ AB, d := by
      calc 6209 * (11 ^ (e11 - 2) * 23 ^ e23 * 29 ^ e29)
          = 11 ^ (e11 - 2) * (6209 * 23 ^ e23 * 29 ^ e29) := by ring
        _ ≤ 11 ^ (e11 - 2) * (∑ d ∈ A29, d) := Nat.mul_le_mul_left _ hSA29_ge
        _ ≤ ∑ d ∈ AB, d := hAB_sum0
    have hB_fac : B = 7623 * (11 ^ (e11 - 2) * 23 ^ e23 * 29 ^ e29) := by
      dsimp only [B]
      calc 63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29
          = 63 * (121 * 11 ^ (e11 - 2)) * 23 ^ e23 * 29 ^ e29 := by rw [h11_split]
        _ = 7623 * (11 ^ (e11 - 2) * 23 ^ e23 * 29 ^ e29) := by ring
    rw [hB_fac]
    have hmul := Nat.mul_le_mul_left 2 hchain
    have h2 : 7623 ≤ 2 * 6209 := by omega
    calc 7623 * (11 ^ (e11 - 2) * 23 ^ e23 * 29 ^ e29)
        ≤ 2 * 6209 * (11 ^ (e11 - 2) * 23 ^ e23 * 29 ^ e29) := Nat.mul_le_mul_right _ h2
      _ = 2 * (6209 * (11 ^ (e11 - 2) * 23 ^ e23 * 29 ^ e29)) := by ring
      _ ≤ 2 * (∑ d ∈ AB, d) := hmul
  -- Step 4: Lift across p1^a1..p5^a5
  have hcopB : ∀ {p : ℕ}, p.Prime → 131 ≤ p → Nat.Coprime p B := by
    intro p hp h131
    have hne : ∀ q : ℕ, q.Prime → q < 131 → Nat.Coprime p q := fun q hq hq131 =>
      (hp.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd; omega)
    dsimp only [B]
    have h63 : (63 : ℕ) = 3 ^ 2 * 7 := by norm_num
    rw [h63]
    exact Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right
          (Nat.Coprime.mul_right
            (Nat.Coprime.pow_right 2 (hne 3 (by norm_num) (by omega)))
            (hne 7 (by norm_num) (by omega)))
          (Nat.Coprime.pow_right e11 (hne 11 (by norm_num) (by omega))))
        (Nat.Coprime.pow_right e23 (hne 23 (by norm_num) (by omega))))
      (Nat.Coprime.pow_right e29 (hne 29 (by norm_num) (by omega)))
  obtain ⟨A1, hA1_dvd, hA1_sum, hA1_cov⟩ :=
    cover_mul_prime_pow_sym (M := B) (L := 60) (q := p1) (by omega) hp1_p (hcopB hp1_p hp1_131)
      hAB_dvd0 (by omega) (by omega) hAB_cov a1
  have hM1_le_2SA1 : B * p1 ^ a1 ≤ 2 * (∑ d ∈ A1, d) := by
    have h1 := Nat.mul_le_mul_left (p1 ^ a1) hB_le_2SAB
    have h2 := Nat.mul_le_mul_left 2 hA1_sum
    calc B * p1 ^ a1 = p1 ^ a1 * B := by ring
      _ ≤ p1 ^ a1 * (2 * (∑ d ∈ AB, d)) := h1
      _ = 2 * (p1 ^ a1 * (∑ d ∈ AB, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A1, d) := h2
  have hM1_ge : 5084541 * 131 ≤ B * p1 ^ a1 := Nat.mul_le_mul hB_ge hp1g
  have hcop2 : Nat.Coprime p2 (B * p1 ^ a1) :=
    Nat.Coprime.mul_right (hcopB hp2_p (by omega))
      (Nat.Coprime.pow_right a1 ((hp2_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp hd; omega)))
  obtain ⟨A2, hA2_dvd, hA2_sum, hA2_cov⟩ :=
    cover_mul_prime_pow_sym (M := B * p1 ^ a1) (L := 60) (q := p2) (by omega) hp2_p hcop2
      hA1_dvd (by omega) (by omega) hA1_cov a2
  have hM2_le_2SA2 : B * p1 ^ a1 * p2 ^ a2 ≤ 2 * (∑ d ∈ A2, d) := by
    have h1 := Nat.mul_le_mul_left (p2 ^ a2) hM1_le_2SA1
    have h2 := Nat.mul_le_mul_left 2 hA2_sum
    calc B * p1 ^ a1 * p2 ^ a2 = p2 ^ a2 * (B * p1 ^ a1) := by ring
      _ ≤ p2 ^ a2 * (2 * (∑ d ∈ A1, d)) := h1
      _ = 2 * (p2 ^ a2 * (∑ d ∈ A1, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A2, d) := h2
  have hM2_ge : 5084541 * 131 * 137 ≤ B * p1 ^ a1 * p2 ^ a2 := Nat.mul_le_mul hM1_ge hp2g
  have hcop3 : Nat.Coprime p3 (B * p1 ^ a1 * p2 ^ a2) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (hcopB hp3_p (by omega))
        (Nat.Coprime.pow_right a1 ((hp3_p.coprime_iff_not_dvd).mpr (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp hd; omega))))
      (Nat.Coprime.pow_right a2 ((hp3_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp hd; omega)))
  obtain ⟨A3, hA3_dvd, hA3_sum, hA3_cov⟩ :=
    cover_mul_prime_pow_sym (M := B * p1 ^ a1 * p2 ^ a2) (L := 60) (q := p3) (by omega) hp3_p hcop3
      hA2_dvd (by omega) (by omega) hA2_cov a3
  have hM3_le_2SA3 : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 ≤ 2 * (∑ d ∈ A3, d) := by
    have h1 := Nat.mul_le_mul_left (p3 ^ a3) hM2_le_2SA2
    have h2 := Nat.mul_le_mul_left 2 hA3_sum
    calc B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 = p3 ^ a3 * (B * p1 ^ a1 * p2 ^ a2) := by ring
      _ ≤ p3 ^ a3 * (2 * (∑ d ∈ A2, d)) := h1
      _ = 2 * (p3 ^ a3 * (∑ d ∈ A2, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A3, d) := h2
  have hM3_ge : 5084541 * 131 * 137 * 139 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul hM2_ge hp3g
  have hcop4 : Nat.Coprime p4 (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right (hcopB hp4_p (by omega))
          (Nat.Coprime.pow_right a1 ((hp4_p.coprime_iff_not_dvd).mpr (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq hp4_p hp1_p).mp hd; omega))))
        (Nat.Coprime.pow_right a2 ((hp4_p.coprime_iff_not_dvd).mpr (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp4_p hp2_p).mp hd; omega))))
      (Nat.Coprime.pow_right a3 ((hp4_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp4_p hp3_p).mp hd; omega)))
  obtain ⟨A4, hA4_dvd, hA4_sum, hA4_cov⟩ :=
    cover_mul_prime_pow_sym (M := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) (L := 60) (q := p4)
      (by omega) hp4_p hcop4 hA3_dvd (by omega) (by omega) hA3_cov a4
  have hM4_le_2SA4 : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 ≤ 2 * (∑ d ∈ A4, d) := by
    have h1 := Nat.mul_le_mul_left (p4 ^ a4) hM3_le_2SA3
    have h2 := Nat.mul_le_mul_left 2 hA4_sum
    calc B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 = p4 ^ a4 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
      _ ≤ p4 ^ a4 * (2 * (∑ d ∈ A3, d)) := h1
      _ = 2 * (p4 ^ a4 * (∑ d ∈ A3, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A4, d) := h2
  have hM4_ge : 5084541 * 131 * 137 * 139 * 149 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    Nat.mul_le_mul hM3_ge hp4g
  have hp5_step : 2 * 60 + p5 * 60 ≤ (∑ d ∈ A4, d) + 1 := by
    set M4 := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
    have hM4p5 : M4 * p5 < LIMIT := lt_of_le_of_lt (Nat.mul_le_mul_left M4 hp5a) hn_lt
    have h120 : (240 + 120 * p5) * M4 < M4 * M4 := by
      have hsq : 240 * M4 + 120 * LIMIT < M4 * M4 := by
        have hM4_lo : 10 ^ 15 ≤ M4 := le_trans (by decide : 10 ^ 15 ≤ 5084541 * 131 * 137 * 139 * 149) hM4_ge
        have hsq1 : 240 * M4 + 120 * LIMIT ≤ 240 * M4 + (120 * 10 ^ 6) * M4 := by
          have : 120 * LIMIT ≤ (120 * 10 ^ 6) * M4 :=
            le_trans (by decide : 120 * LIMIT ≤ (120 * 10 ^ 6) * 10 ^ 15) (Nat.mul_le_mul_left (120 * 10 ^ 6) hM4_lo)
          omega
        have hsq2 : (240 + 120 * 10 ^ 6) * M4 < M4 * M4 :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        have hsq3 : 240 * M4 + (120 * 10 ^ 6) * M4 = (240 + 120 * 10 ^ 6) * M4 := by ring
        omega
      have hmul := Nat.mul_lt_mul_of_pos_left hM4p5 (by omega : 0 < 120)
      calc (240 + 120 * p5) * M4 = 240 * M4 + 120 * (M4 * p5) := by ring
        _ < 240 * M4 + 120 * LIMIT := by omega
        _ < M4 * M4 := hsq
    have hlt : 240 + 120 * p5 < M4 := Nat.lt_of_mul_lt_mul_right h120
    omega
  have hcop5 : Nat.Coprime p5 (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right
          (Nat.Coprime.mul_right (hcopB hp5_p (by omega))
            (Nat.Coprime.pow_right a1 ((hp5_p.coprime_iff_not_dvd).mpr (fun hd => by
              have := (Nat.prime_dvd_prime_iff_eq hp5_p hp1_p).mp hd; omega))))
          (Nat.Coprime.pow_right a2 ((hp5_p.coprime_iff_not_dvd).mpr (fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq hp5_p hp2_p).mp hd; omega))))
        (Nat.Coprime.pow_right a3 ((hp5_p.coprime_iff_not_dvd).mpr (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp5_p hp3_p).mp hd; omega))))
      (Nat.Coprime.pow_right a4 ((hp5_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp5_p hp4_p).mp hd; omega)))
  obtain ⟨A5, hA5_dvd, hA5_sum, hA5_cov⟩ :=
    cover_mul_prime_pow_sym (M := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) (L := 60) (q := p5)
      (by omega) hp5_p hcop5 hA4_dvd hp5_step (by omega) hA4_cov a5
  have hn_le_2SA5 : n ≤ 2 * (∑ d ∈ A5, d) := by
    have h1 := Nat.mul_le_mul_left (p5 ^ a5) hM4_le_2SA4
    have h2 := Nat.mul_le_mul_left 2 hA5_sum
    calc n = p5 ^ a5 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by dsimp only [n]; ring
      _ ≤ p5 ^ a5 * (2 * (∑ d ∈ A4, d)) := h1
      _ = 2 * (p5 ^ a5 * (∑ d ∈ A4, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A5, d) := h2
  have hn_ge : 1000 ≤ n := le_trans (by decide : 1000 ≤ 5084541 * 131 * 137 * 139 * 149 * 151)
    (Nat.mul_le_mul hM4_ge hp5g)
  obtain ⟨T, hT_sub, hT_sum⟩ := hA5_cov Δ hΔ_ge (by omega)
  have hT_pd : T ⊆ n.properDivisors := by
    intro d hd
    have hpair := hA5_dvd d (hT_sub hd)
    exact Nat.mem_properDivisors.mpr hpair
  exact pseudoperfect_of_complement hn_pos hDelta T hT_pd hT_sum

/- ### Part 3: Pure modular exclusion for `Δ ∈ {2, 6}` (zero search loops) -/

private lemma dvd_delta_of_dvd {n s Δ d : ℕ} (hDelta : s = 2 * n + Δ) (hdn : d ∣ n) (hds : d ∣ s) :
    d ∣ Δ := by
  have hd2n : d ∣ 2 * n := dvd_mul_of_dvd_right hdn 2
  have hsub : s - 2 * n = Δ := by omega
  rw [← hsub]
  exact Nat.dvd_sub hds hd2n

private def checkPrefix (e11 e23 e29 : ℕ) : Bool :=
  let B := 63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29
  let sB := 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 29 e29
  decide (LIMIT ≤ B * 131 * 137 * 139 * 149 * 151) || (sB % 9 == 0) || (sB % 7 == 0)

private lemma all_36_killed :
    ([2, 3, 4, 5].all fun e11 =>
     [1, 2, 3].all fun e23 =>
     [1, 2, 3].all fun e29 => checkPrefix e11 e23 e29) = true := by decide +kernel

private lemma eq_2_5 {x : ℕ} (h1 : 2 ≤ x) (h2 : x ≤ 5) : x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
private lemma eq_1_3 {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 3) : x = 1 ∨ x = 2 ∨ x = 3 := by omega

private theorem h4_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨hAllPr, hAllPw⟩
  dsimp only
  intro hn_lt hWeird _hPrim
  -- Unpack xs (5 prefix slots)
  rcases hxs with _ | ⟨hs3, hxs⟩
  rcases hxs with _ | ⟨hs7, hxs⟩
  rcases hxs with _ | ⟨hs11, hxs⟩
  rcases hxs with _ | ⟨hs23, hxs⟩
  rcases hxs with _ | ⟨hs29, hxs⟩
  cases hxs
  rename_i x3 x7 x11 x23 x29
  rcases x3 with ⟨p3_, e3⟩; rcases x7 with ⟨p7_, e7⟩; rcases x11 with ⟨p11_, e11⟩
  rcases x23 with ⟨p23_, e23⟩; rcases x29 with ⟨p29_, e29⟩
  rcases hs3 with ⟨_, rfl, _, he3_eq⟩; have he3 : e3 = 2 := (he3_eq rfl).symm; subst he3
  rcases hs7 with ⟨_, rfl, _, he7_eq⟩; have he7 : e7 = 1 := (he7_eq rfl).symm; subst he7
  rcases hs11 with ⟨_, rfl, he11, _⟩
  rcases hs23 with ⟨_, rfl, he23, _⟩
  rcases hs29 with ⟨_, rfl, he29, _⟩
  -- Unpack ys (5 tail primes)
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | _⟩⟩⟩⟩⟩ <;> simp at hys_len
  rcases y1 with ⟨p1, a1⟩; rcases y2 with ⟨p2, a2⟩; rcases y3 with ⟨p3, a3⟩
  rcases y4 with ⟨p4, a4⟩; rcases y5 with ⟨p5, a5⟩
  simp only [List.foldr] at hys_fold
  rcases hys_fold with ⟨hp1_129, _, hp1_p, hp1_odd, ha1,
    hp12, _, hp2_p, hp2_odd, ha2,
    hp23, _, hp3_p, hp3_odd, ha3,
    hp34, _, hp4_p, hp4_odd, ha4,
    hp45, _, hp5_p, hp5_odd, ha5, _⟩
  have hp1_131 : 131 ≤ p1 := prime_ge_131 hp1_129 hp1_p hp1_odd
  have hp2_137 : 137 ≤ p2 := prime_ge_137 (by omega) hp2_p hp2_odd
  have hp3_139 : 139 ≤ p3 := by omega
  have hp4_149 : 149 ≤ p4 := prime_ge_149 (by omega) hp4_p hp4_odd
  have hp5_151 : 151 ≤ p5 := by omega
  -- Normalize n and ∑ d ∈ n.divisors, d
  set L : List (ℕ × ℕ) := [(3, 2), (7, 1), (11, e11), (23, e23), (29, e29), (p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5)]
  have hn_eq : (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod =
      63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
    dsimp only [L]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
  set n := 63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  change (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod < LIMIT at hn_lt
  change Nat.Weird (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod at hWeird
  rw [hn_eq] at hn_lt hWeird
  have hsum_eq : ∑ d ∈ n.divisors, d =
      104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 29 e29 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
    have hs := sum_divisors_eq_prod_sigmaPE L hAllPr hAllPw
    rw [hn_eq] at hs
    have h104 : sigmaPE 3 2 * sigmaPE 7 1 = 104 := by decide
    rw [hs]; dsimp only [L]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← h104]; ring
  -- Unpack Weird → Abundant ∧ ¬ Pseudoperfect
  rcases hWeird with ⟨hAbund, hNotPP⟩
  rw [Nat.Abundant] at hAbund
  have hn_pos : 0 < n := by positivity
  have hsum_gt : 2 * n < ∑ d ∈ n.divisors, d := by
    have h2 : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    omega
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDelta : ∑ d ∈ n.divisors, d = 2 * n + Δ := by omega
  -- Case 1: Δ ≥ 60 → Pseudoperfect via certified [60, S - 60] lifting
  by_cases h60 : 60 ≤ Δ
  · exact hNotPP (close_ge60 he11 he23 he29 hp1_131 hp1_p hp1_odd ha1 hp12 hp2_137 hp2_p ha2
      hp23 hp3_139 hp3_p ha3 hp34 hp4_149 hp4_p ha4 hp45 hp5_151 hp5_p ha5 hn_lt hsum_eq hDelta h60)
  -- Case 2: 7 ≤ Δ ≤ 59 → Pseudoperfect directly from 15939 ∣ n seed [7, 14006]
  by_cases h7 : 7 ≤ Δ
  · exact hNotPP (close_7_59 he11 he23 hp1_131 hp2_137 hp3_139 hp4_149 hp5_151 hDelta h7 (by omega))
  -- Case 3: Δ < 7; since 4 ∣ 104 ∣ σ(n) and Odd n, Δ % 4 = 2 → Δ ∈ {2, 6}
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsum_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 4 ∣ 104) _) _) _) _) _) _) _) _
  have hn_odd : Odd n := by
    dsimp only [n]
    have h63 : Odd 63 := ⟨31, by norm_num⟩
    have h11 : Odd (11 ^ e11) := Odd.pow ⟨5, by norm_num⟩
    have h23 : Odd (23 ^ e23) := Odd.pow ⟨11, by norm_num⟩
    have h29 : Odd (29 ^ e29) := Odd.pow ⟨14, by norm_num⟩
    exact (((((((h63.mul h11).mul h23).mul h29).mul (hp1_odd.pow)).mul (hp2_odd.pow)).mul (hp3_odd.pow)).mul (hp4_odd.pow)).mul (hp5_odd.pow)
  have hΔ_mod4 : Δ % 4 = 2 := by
    rcases h4_sig with ⟨q, hq⟩
    rcases hn_odd with ⟨m, hm⟩
    omega
  have hΔ_26 : Δ = 2 ∨ Δ = 6 := by omega
  -- Size caps force e11 ≤ 5, e23 ≤ 3, e29 ≤ 3; all 36 triples violate LIMIT or have 9 ∣ sB or 7 ∣ sB
  have h11g : 121 ≤ 11 ^ e11 := le_trans (by decide : 121 ≤ 11 ^ 2) (Nat.pow_le_pow_right (by omega : 0 < 11) he11)
  have h23g : 23 ≤ 23 ^ e23 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 23) he23
  have h29g : 29 ≤ 29 ^ e29 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 29) he29
  have hp1g : 131 ≤ p1 ^ a1 := le_trans hp1_131 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2g : 137 ≤ p2 ^ a2 := le_trans hp2_137 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3g : 139 ≤ p3 ^ a3 := le_trans hp3_139 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4g : 149 ≤ p4 ^ a4 := le_trans hp4_149 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  have hp5g : 151 ≤ p5 ^ a5 := le_trans hp5_151 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5)
  have he11_le : e11 ≤ 5 := by
    by_contra hgt
    have hpow : 11 ^ 6 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by omega) (by omega)
    have h8 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 63 hpow) h23g) h29g) hp1g) hp2g) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 63 * 11 ^ 6 * 23 * 29 * 131 * 137 * 139 * 149 * 151) h8) hn_lt
  have he23_le : e23 ≤ 3 := by
    by_contra hgt
    have hpow : 23 ^ 4 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by omega) (by omega)
    have h8 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 63 h11g) hpow) h29g) hp1g) hp2g) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 63 * 121 * 23 ^ 4 * 29 * 131 * 137 * 139 * 149 * 151) h8) hn_lt
  have he29_le : e29 ≤ 3 := by
    by_contra hgt
    have hpow : 29 ^ 4 ≤ 29 ^ e29 := Nat.pow_le_pow_right (by omega) (by omega)
    have h8 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 63 h11g) h23g) hpow) hp1g) hp2g) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 63 * 121 * 23 * 29 ^ 4 * 131 * 137 * 139 * 149 * 151) h8) hn_lt
  have hckP : checkPrefix e11 e23 e29 = true := by
    have hall := all_36_killed
    simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hall
    exact hall e11 (eq_2_5 he11 he11_le) e23 (eq_1_3 he23 he23_le) e29 (eq_1_3 he29 he29_le)
  unfold checkPrefix at hckP
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hckP
  set B := 63 * 11 ^ e11 * 23 ^ e23 * 29 ^ e29
  set sB := 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 29 e29
  have hsB_dvd : sB ∣ ∑ d ∈ n.divisors, d := by
    rw [hsum_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl sB) _) _) _) _) _
  have h9n : 9 ∣ n :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 9 ∣ 63) _) _) _) _) _) _) _) _
  have h7n : 7 ∣ n :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 7 ∣ 63) _) _) _) _) _) _) _) _
  rcases hckP with (hlim | hmod9) | hmod7
  · have hle : B * 131 * 137 * 139 * 149 * 151 ≤ n :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp1g) hp2g) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans hlim hle) hn_lt
  · have h9d : 9 ∣ Δ := dvd_delta_of_dvd hDelta h9n (dvd_trans (Nat.dvd_of_mod_eq_zero hmod9) hsB_dvd)
    rcases hΔ_26 with hEq | hEq <;> (rw [hEq] at h9d; exact absurd h9d (by decide))
  · have h7d : 7 ∣ Δ := dvd_delta_of_dvd hDelta h7n (dvd_trans (Nat.dvd_of_mod_eq_zero hmod7) hsB_dvd)
    rcases hΔ_26 with hEq | hEq <;> (rw [hEq] at h7d; exact absurd h7d (by decide))

end Erdos470Cutoff129H4

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := Erdos470Cutoff129H4.h4_proof
