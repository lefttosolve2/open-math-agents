import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1

/-!
# Erdős Problem #470 (`odd_weird_10_pow_21`) — Cutoff-81 `H1` Closure

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1`:
`closes [(3, 2, true), (7, 1, true), (11, 1, false), (23, 1, false), (31, 1, false), (79, 1, false)] 81 4 (10 ^ 21)`.

## Attribution
- Erdős Problem #470 (odd weird numbers).
- Wenjie Fang, *Odd weird numbers up to 10^21* (2022, arXiv:2207.12906).
- Defining upstream reduction (`main 638e1a870def`, blob `de51706aa2d457b3ce0e976487db0aa166b4dccc`).
- Adapts certified interval-seed lifting (`subsetSumIvs`, `symCov_mul_prime_disjoint`),
  small-divisor exclusion lists, and `9 ∣ n` / `7 ∣ n` / `11,23,31,79 ∣ n` modular excess
  pruning from earlier accepted Erdős #470 proofs (cutoff-81 / cutoff-83 / cutoff-91 / cutoff-295).
-/

namespace Erdos470Cutoff81H1

private def LIMIT : ℕ := 10 ^ 21

/- ### Part 1: Divisor-sum arithmetic and unconditional prefix/tail bounds -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_zero (p : ℕ) : sigmaPE p 0 = 1 := rfl
private lemma sigmaPE_one (p : ℕ) : sigmaPE p 1 = 1 + p := by simp [sigmaPE]

private lemma sigmaPE_succ_eq (p e : ℕ) : sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    have h1 : sigmaPE p (k + 2) = sigmaPE p (k + 1) + p ^ (k + 2) := rfl
    have h2 : sigmaPE p (k + 1) = sigmaPE p k + p ^ (k + 1) := rfl
    calc sigmaPE p (k + 2) = sigmaPE p (k + 1) + p ^ (k + 2) := h1
      _ = (1 + p * sigmaPE p k) + p * p ^ (k + 1) := by rw [ih, pow_succ']
      _ = 1 + p * (sigmaPE p k + p ^ (k + 1)) := by ring
      _ = 1 + p * sigmaPE p (k + 1) := by rw [h2]

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ k ih =>
    have h1 : sigmaPE p (k + 1) = sigmaPE p k + p ^ (k + 1) := rfl
    omega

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

private lemma abund_lo_strict2 {M sM p3 a3 p4 a4 lo : ℕ}
    (hlo : 2 ≤ lo) (hp3 : lo ≤ p3) (h34 : p3 + 2 ≤ p4)
    (_hM_pos : 0 < M)
    (hAb : 2 * (M * p3 ^ a3 * p4 ^ a4) < sM * sigmaPE p3 a3 * sigmaPE p4 a4) :
    2 * M * (lo - 1) * (lo + 1) < sM * lo * (lo + 2) := by
  have hp4 : lo + 2 ≤ p4 := by omega
  have h3 := sigmaPE_ratio_le (p := p3) hlo hp3 a3
  have h4 := sigmaPE_ratio_le (p := p4) (lo := lo + 2) (by omega) hp4 a4
  have h4' : sigmaPE p4 a4 * (lo + 1) < p4 ^ a4 * (lo + 2) := by
    have : lo + 2 - 1 = lo + 1 := by omega
    rwa [this] at h4
  have hsM_pos : 0 < sM := by
    rcases Nat.eq_zero_or_pos sM with rfl | h
    · simp at hAb
    · exact h
  have hmul : sM * sigmaPE p3 a3 * sigmaPE p4 a4 * (lo - 1) * (lo + 1) <
      sM * lo * (lo + 2) * (p3 ^ a3 * p4 ^ a4) := by
    have ha : sigmaPE p3 a3 * (lo - 1) * (sigmaPE p4 a4 * (lo + 1)) <
        p3 ^ a3 * lo * (p4 ^ a4 * (lo + 2)) :=
      Nat.mul_lt_mul'' h3 h4'
    have hb := Nat.mul_lt_mul_of_pos_left ha hsM_pos
    calc sM * sigmaPE p3 a3 * sigmaPE p4 a4 * (lo - 1) * (lo + 1)
        = sM * (sigmaPE p3 a3 * (lo - 1) * (sigmaPE p4 a4 * (lo + 1))) := by ring
      _ < sM * (p3 ^ a3 * lo * (p4 ^ a4 * (lo + 2))) := hb
      _ = sM * lo * (lo + 2) * (p3 ^ a3 * p4 ^ a4) := by ring
  have hlo1 : 0 < (lo - 1) * (lo + 1) := Nat.mul_pos (by omega) (by omega)
  have hL : 2 * M * (lo - 1) * (lo + 1) * (p3 ^ a3 * p4 ^ a4) <
      sM * sigmaPE p3 a3 * sigmaPE p4 a4 * (lo - 1) * (lo + 1) := by
    have h1 := Nat.mul_lt_mul_of_pos_right hAb hlo1
    calc 2 * M * (lo - 1) * (lo + 1) * (p3 ^ a3 * p4 ^ a4)
        = 2 * (M * p3 ^ a3 * p4 ^ a4) * ((lo - 1) * (lo + 1)) := by ring
      _ < sM * sigmaPE p3 a3 * sigmaPE p4 a4 * ((lo - 1) * (lo + 1)) := h1
      _ = sM * sigmaPE p3 a3 * sigmaPE p4 a4 * (lo - 1) * (lo + 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_trans hL hmul)

private lemma abund_lo_strict3 {M sM p2 a2 p3 a3 p4 a4 lo : ℕ}
    (hlo : 2 ≤ lo) (hp2 : lo ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4)
    (_hM_pos : 0 < M)
    (hAb : 2 * (M * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) < sM * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    2 * M * (lo - 1) * (lo + 1) * (lo + 3) < sM * lo * (lo + 2) * (lo + 4) := by
  have hp3 : lo + 2 ≤ p3 := by omega
  have hp4 : lo + 4 ≤ p4 := by omega
  have h2 := sigmaPE_ratio_le (p := p2) hlo hp2 a2
  have h3 := sigmaPE_ratio_le (p := p3) (lo := lo + 2) (by omega) hp3 a3
  have h4 := sigmaPE_ratio_le (p := p4) (lo := lo + 4) (by omega) hp4 a4
  have h3' : sigmaPE p3 a3 * (lo + 1) < p3 ^ a3 * (lo + 2) := by
    have : lo + 2 - 1 = lo + 1 := by omega
    rwa [this] at h3
  have h4' : sigmaPE p4 a4 * (lo + 3) < p4 ^ a4 * (lo + 4) := by
    have : lo + 4 - 1 = lo + 3 := by omega
    rwa [this] at h4
  have hsM_pos : 0 < sM := by
    rcases Nat.eq_zero_or_pos sM with rfl | h
    · simp at hAb
    · exact h
  have hmul : sM * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (lo - 1) * (lo + 1) * (lo + 3) <
      sM * lo * (lo + 2) * (lo + 4) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
    have ha := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h2 h3') h4'
    have hb := Nat.mul_lt_mul_of_pos_left ha hsM_pos
    calc sM * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (lo - 1) * (lo + 1) * (lo + 3)
        = sM * (sigmaPE p2 a2 * (lo - 1) * (sigmaPE p3 a3 * (lo + 1)) * (sigmaPE p4 a4 * (lo + 3))) := by ring
      _ < sM * (p2 ^ a2 * lo * (p3 ^ a3 * (lo + 2)) * (p4 ^ a4 * (lo + 4))) := hb
      _ = sM * lo * (lo + 2) * (lo + 4) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
  have hlo1 : 0 < (lo - 1) * (lo + 1) * (lo + 3) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hL : 2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sM * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (lo - 1) * (lo + 1) * (lo + 3) := by
    have h1 := Nat.mul_lt_mul_of_pos_right hAb hlo1
    calc 2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
        = 2 * (M * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * ((lo - 1) * (lo + 1) * (lo + 3)) := by ring
      _ < sM * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * ((lo - 1) * (lo + 1) * (lo + 3)) := h1
      _ = sM * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (lo - 1) * (lo + 1) * (lo + 3) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_trans hL hmul)

private lemma abund_lo_strict4 {M sM p1 a1 p2 a2 p3 a3 p4 a4 lo : ℕ}
    (hlo : 2 ≤ lo) (hp1 : lo ≤ p1) (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4)
    (_hM_pos : 0 < M)
    (hAb : 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) < sM * lo * (lo + 2) * (lo + 4) * (lo + 6) := by
  have hp2 : lo + 2 ≤ p2 := by omega
  have hp3 : lo + 4 ≤ p3 := by omega
  have hp4 : lo + 6 ≤ p4 := by omega
  have h1 := sigmaPE_ratio_le (p := p1) hlo hp1 a1
  have h2 := sigmaPE_ratio_le (p := p2) (lo := lo + 2) (by omega) hp2 a2
  have h3 := sigmaPE_ratio_le (p := p3) (lo := lo + 4) (by omega) hp3 a3
  have h4 := sigmaPE_ratio_le (p := p4) (lo := lo + 6) (by omega) hp4 a4
  have h2' : sigmaPE p2 a2 * (lo + 1) < p2 ^ a2 * (lo + 2) := by
    have : lo + 2 - 1 = lo + 1 := by omega
    rwa [this] at h2
  have h3' : sigmaPE p3 a3 * (lo + 3) < p3 ^ a3 * (lo + 4) := by
    have : lo + 4 - 1 = lo + 3 := by omega
    rwa [this] at h3
  have h4' : sigmaPE p4 a4 * (lo + 5) < p4 ^ a4 * (lo + 6) := by
    have : lo + 6 - 1 = lo + 5 := by omega
    rwa [this] at h4
  have hsM_pos : 0 < sM := by
    rcases Nat.eq_zero_or_pos sM with rfl | h
    · simp at hAb
    · exact h
  have hmul : sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 *
      (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) <
      sM * lo * (lo + 2) * (lo + 4) * (lo + 6) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
    have ha := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h1 h2') h3') h4'
    have hb := Nat.mul_lt_mul_of_pos_left ha hsM_pos
    calc sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 *
          (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5)
        = sM * (sigmaPE p1 a1 * (lo - 1) * (sigmaPE p2 a2 * (lo + 1)) *
          (sigmaPE p3 a3 * (lo + 3)) * (sigmaPE p4 a4 * (lo + 5))) := by ring
      _ < sM * (p1 ^ a1 * lo * (p2 ^ a2 * (lo + 2)) * (p3 ^ a3 * (lo + 4)) * (p4 ^ a4 * (lo + 6))) := hb
      _ = sM * lo * (lo + 2) * (lo + 4) * (lo + 6) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by ring
  have hlo1 : 0 < (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hL : 2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 *
      (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) := by
    have h1 := Nat.mul_lt_mul_of_pos_right hAb hlo1
    calc 2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)
        = 2 * (M * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) * ((lo - 1) * (lo + 1) * (lo + 3) * (lo + 5)) := by ring
      _ < sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 *
          ((lo - 1) * (lo + 1) * (lo + 3) * (lo + 5)) := h1
      _ = sM * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 *
          (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_trans hL hmul)

private lemma prime_ge_83 {p : ℕ} (h81 : 81 ≤ p) (hp : p.Prime) (hodd : Odd p) : 83 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 40 := by omega
  subst hm; norm_num at hp

private lemma prime_ge_89 {p : ℕ} (h85 : 85 ≤ p) (hp : p.Prime) (hodd : Odd p) : 89 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 42 ∨ m = 43 := by omega
  rcases hm with rfl | rfl <;> norm_num at hp

private lemma prime_ge_97 {p : ℕ} (h91 : 91 ≤ p) (hp : p.Prime) (hodd : Odd p) : 97 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 45 ∨ m = 46 ∨ m = 47 := by omega
  rcases hm with rfl | rfl | rfl <;> norm_num at hp

private lemma prime_ge_101 {p : ℕ} (h99 : 99 ≤ p) (hp : p.Prime) (hodd : Odd p) : 101 ≤ p := by
  by_contra hlt
  rcases hodd with ⟨m, rfl⟩
  have hm : m = 49 := by omega
  subst hm; norm_num at hp

private lemma sigma_B_lt (e11 e23 e31 e79 : ℕ) :
    28350 * (104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79) <
      56327 * (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79) := by
  have h11 : sigmaPE 11 e11 * 10 < 11 ^ e11 * 11 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 11) (by omega) e11
  have h23 : sigmaPE 23 e23 * 22 < 23 ^ e23 * 23 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 23) (by omega) e23
  have h31 : sigmaPE 31 e31 * 30 < 31 ^ e31 * 31 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 31) (by omega) e31
  have h79 : sigmaPE 79 e79 * 78 < 79 ^ e79 * 79 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 79) (by omega) e79
  have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h11 h23) h31) h79
  have hscale := Nat.mul_lt_mul_of_pos_left hprod (by omega : 0 < 104 * 63)
  have hL : 1144 * (28350 * (104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79)) =
      104 * 63 * (sigmaPE 11 e11 * 10 * (sigmaPE 23 e23 * 22) * (sigmaPE 31 e31 * 30) * (sigmaPE 79 e79 * 78)) := by ring
  have hR : 1144 * (56327 * (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79)) =
      104 * 63 * (11 ^ e11 * 11 * (23 ^ e23 * 23) * (31 ^ e31 * 31) * (79 ^ e79 * 79)) := by ring
  rw [← hL, ← hR] at hscale
  exact Nat.lt_of_mul_lt_mul_left hscale

private lemma sigma_n_lt_21_10 {e11 e23 e31 e79 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1 : 83 ≤ p1) (hp2 : 89 ≤ p2) (hp3 : 97 ≤ p3) (hp4 : 101 ≤ p4) :
    10 * (104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) <
      21 * (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
  have hB := sigma_B_lt e11 e23 e31 e79
  have h1 := sigmaPE_ratio_le (p := p1) (lo := 83) (by omega) hp1 a1
  have h2 := sigmaPE_ratio_le (p := p2) (lo := 89) (by omega) hp2 a2
  have h3 := sigmaPE_ratio_le (p := p3) (lo := 97) (by omega) hp3 a3
  have h4 := sigmaPE_ratio_le (p := p4) (lo := 101) (by omega) hp4 a4
  have h1' : sigmaPE p1 a1 * 82 < p1 ^ a1 * 83 := by simpa using h1
  have h2' : sigmaPE p2 a2 * 88 < p2 ^ a2 * 89 := by simpa using h2
  have h3' : sigmaPE p3 a3 * 96 < p3 ^ a3 * 97 := by simpa using h3
  have h4' : sigmaPE p4 a4 * 100 < p4 ^ a4 * 101 := by simpa using h4
  have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hB h1') h2') h3') h4'
  have hconst : 10 * (56327 * 83 * 89 * 97 * 101) ≤ 21 * (28350 * 82 * 88 * 96 * 100) := by decide
  set B := 63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79
  set sB := 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79
  set N := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  set sN := sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4
  have hA : (28350 * 82 * 88 * 96 * 100) * (10 * sN) < (56327 * 83 * 89 * 97 * 101) * (10 * N) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hprod (by omega : 0 < 10)
    calc (28350 * 82 * 88 * 96 * 100) * (10 * sN)
        = 10 * (28350 * sB * (sigmaPE p1 a1 * 82) * (sigmaPE p2 a2 * 88) *
            (sigmaPE p3 a3 * 96) * (sigmaPE p4 a4 * 100)) := by ring
      _ < 10 * (56327 * B * (p1 ^ a1 * 83) * (p2 ^ a2 * 89) *
            (p3 ^ a3 * 97) * (p4 ^ a4 * 101)) := hmul
      _ = (56327 * 83 * 89 * 97 * 101) * (10 * N) := by ring
  have hB' : (56327 * 83 * 89 * 97 * 101) * (10 * N) ≤ (28350 * 82 * 88 * 96 * 100) * (21 * N) := by
    have := Nat.mul_le_mul_right N hconst
    calc (56327 * 83 * 89 * 97 * 101) * (10 * N) = (10 * (56327 * 83 * 89 * 97 * 101)) * N := by ring
      _ ≤ (21 * (28350 * 82 * 88 * 96 * 100)) * N := this
      _ = (28350 * 82 * 88 * 96 * 100) * (21 * N) := by ring
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hA hB')

private lemma p1_le_603 {e11 e23 e31 e79 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1_odd : Odd p1) (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4)
    (hAb : 2 * (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4) :
    p1 ≤ 603 := by
  by_contra hgt
  rcases hp1_odd with ⟨m, hm⟩
  have hp1 : 605 ≤ p1 := by omega
  set B := 63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79
  set sB := 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79
  have hB_pos : 0 < B := by positivity
  have hstr := abund_lo_strict4 (lo := 605) (by omega) hp1 h12 h23 h34 hB_pos hAb
  simp only [Nat.reduceSub, Nat.reduceAdd] at hstr
  have hB_lt := sigma_B_lt e11 e23 e31 e79
  have h1 : 28350 * (2 * B * 604 * 606 * 608 * 610) < 28350 * (sB * 605 * 607 * 609 * 611) :=
    Nat.mul_lt_mul_of_pos_left hstr (by omega)
  have h2 : 28350 * (sB * 605 * 607 * 609 * 611) < 56327 * B * (605 * 607 * 609 * 611) := by
    have := Nat.mul_lt_mul_of_pos_right hB_lt (by omega : 0 < 605 * 607 * 609 * 611)
    calc 28350 * (sB * 605 * 607 * 609 * 611) = 28350 * sB * (605 * 607 * 609 * 611) := by ring
      _ < 56327 * B * (605 * 607 * 609 * 611) := this
  have h3 : 56327 * (605 * 607 * 609 * 611) ≤ 28350 * (2 * 604 * 606 * 608 * 610) := by decide
  have h4 : 56327 * B * (605 * 607 * 609 * 611) ≤ 28350 * (2 * B * 604 * 606 * 608 * 610) := by
    have := Nat.mul_le_mul_left B h3
    calc 56327 * B * (605 * 607 * 609 * 611) = B * (56327 * (605 * 607 * 609 * 611)) := by ring
      _ ≤ B * (28350 * (2 * 604 * 606 * 608 * 610)) := this
      _ = 28350 * (2 * B * 604 * 606 * 608 * 610) := by ring
  exact not_lt_of_ge h4 (lt_trans h1 h2)

/- ### Part 2: Certified interval seeds (`[7, 14006]`, `[50, 638]`, `[50, 1466]`) and symmetric lifting -/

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

private def divsBase : List ℕ :=
[5313, 2277, 1771, 1449, 759, 693, 483, 253, 231, 207, 161, 99,
  77, 69, 63, 33, 23, 21, 11, 9, 7, 3, 1]

private def divsT11 : List ℕ :=
[207, 161, 93, 69, 63, 31, 23, 21, 9, 7, 3, 1]

private def divsT23 : List ℕ :=
[341, 279, 231, 217, 99, 93, 77, 63, 33, 31, 21, 11,
  9, 7, 3, 1]

private lemma seed_base_ok : checkSeed 15939 14013 7 14006 divsBase = true := by decide +kernel
private lemma seed_t11_ok : checkSeed 44919 688 50 638 divsT11 = true := by decide +kernel
private lemma seed_t23_ok : checkSeed 21483 1516 50 1466 divsT23 = true := by decide +kernel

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
    have hq_ge : 2 ≤ q := hq.two_le
    have h2L_Aj : 2 * L ≤ ∑ d ∈ Aj, d := by
      have h1 : 1 ≤ q ^ j := Nat.one_le_pow j q hq.pos
      have h2 : ∑ d ∈ A0, d ≤ q ^ j * (∑ d ∈ A0, d) := Nat.le_mul_of_pos_left _ h1
      omega
    obtain ⟨A', hA'_mem, hA'_sum, hA'_cov⟩ :=
      symCov_mul_prime_disjoint hL hq_ge hndvd hstep h2L_Aj hcov hAj_cov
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
        exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h0.1 (q ^ j) |> fun _ => dvd_mul_of_dvd_left h0.1 _) q,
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

private lemma close_7_49 {e11 e23 e31 e79 p1 a1 p2 a2 p3 a3 p4 a4 Δ : ℕ}
    (he11 : 1 ≤ e11) (he23 : 1 ≤ e23)
    (hp1_83 : 83 ≤ p1) (hp2_89 : 89 ≤ p2) (hp3_97 : 97 ≤ p3) (hp4_101 : 101 ≤ p4)
    (hDelta : ∑ d ∈ (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d =
      2 * (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 *
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + Δ)
    (hlo : 7 ≤ Δ) (hhi : Δ ≤ 49) :
    (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).Pseudoperfect := by
  set n := 63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  have hn_pos : 0 < n := by positivity
  have h15939_dvd : 15939 ∣ n := by
    have h11 : 11 ^ e11 = 11 * 11 ^ (e11 - 1) := by
      rw [← pow_succ', show e11 - 1 + 1 = e11 by omega]
    have h23 : 23 ^ e23 = 23 * 23 ^ (e23 - 1) := by
      rw [← pow_succ', show e23 - 1 + 1 = e23 by omega]
    refine ⟨11 ^ (e11 - 1) * 23 ^ (e23 - 1) * 31 ^ e31 * 79 ^ e79 *
      p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, ?_⟩
    dsimp only [n]; rw [h11, h23]; ring
  obtain ⟨h0_dvd, _, h0_cov⟩ := seed_sound seed_base_ok
  obtain ⟨T, hT_sub, hT_sum⟩ := h0_cov Δ hlo (by omega)
  have hT_pd : T ⊆ n.properDivisors := by
    intro d hd
    have hpair := h0_dvd d (hT_sub hd)
    rw [Nat.mem_properDivisors]
    refine ⟨dvd_trans hpair.1 h15939_dvd, ?_⟩
    have hle : 15939 ≤ n := Nat.le_of_dvd hn_pos h15939_dvd
    omega
  exact pseudoperfect_of_complement hn_pos hDelta T hT_pd hT_sum

private lemma close_ge50 {e11 e23 e31 e79 p1 a1 p2 a2 p3 a3 p4 a4 Δ : ℕ}
    (he11 : 1 ≤ e11) (he23 : 1 ≤ e23) (he31 : 1 ≤ e31) (he79 : 1 ≤ e79)
    (hp1_83 : 83 ≤ p1) (hp1_p : p1.Prime) (hp1_odd : Odd p1) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_89 : 89 ≤ p2) (hp2_p : p2.Prime) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_97 : 97 ≤ p3) (hp3_p : p3.Prime) (ha3 : 1 ≤ a3)
    (hp34 : p3 + 2 ≤ p4) (hp4_101 : 101 ≤ p4) (hp4_p : p4.Prime) (ha4 : 1 ≤ a4)
    (hn_lt : 63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hsum_eq : ∑ d ∈ (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d =
      104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4)
    (hDelta : ∑ d ∈ (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).divisors, d =
      2 * (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + Δ)
    (_hΔ_pos : 0 < Δ) (hΔ_ge : 50 ≤ Δ) :
    (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).Pseudoperfect := by
  set B := 63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79
  set n := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  have hn_pos : 0 < n := by positivity
  -- Step 1: 10 * Δ < n
  have h10Δ : 10 * Δ < n := by
    have h21 := sigma_n_lt_21_10 (e11 := e11) (e23 := e23) (e31 := e31) (e79 := e79)
      (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) hp1_83 hp2_89 hp3_97 hp4_101
    rw [← hsum_eq, hDelta] at h21
    dsimp only [n, B] at h21 ⊢
    omega
  -- Step 2: Unconditional upper bounds on p1, p2, p3, p4
  have hAb : 2 * n < 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
    rw [← hsum_eq, hDelta]; dsimp only [n, B]; omega
  have hp1_le : p1 ≤ 603 := p1_le_603 hp1_odd hp12 hp23 hp34 hAb
  have h11g : 11 ≤ 11 ^ e11 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 11) he11
  have h23g : 23 ≤ 23 ^ e23 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 23) he23
  have h31g : 31 ≤ 31 ^ e31 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 31) he31
  have h79g : 79 ≤ 79 ^ e79 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 79) he79
  have hB_ge : 39034611 ≤ B :=
    le_trans (by decide : 39034611 ≤ 63 * 11 * 23 * 31 * 79)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 63 h11g) h23g) h31g) h79g)
  have hp1g : 83 ≤ p1 ^ a1 := le_trans hp1_83 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2g : 89 ≤ p2 ^ a2 := le_trans hp2_89 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3g : 97 ≤ p3 ^ a3 := le_trans hp3_97 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4g : 101 ≤ p4 ^ a4 := le_trans hp4_101 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  have hp2a : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2
  have hp3a : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3
  have hp4a : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4
  have hp2_le : p2 ≤ 6759 := by
    by_contra hgt
    have h2 : 6760 ≤ p2 ^ a2 := le_trans (by omega) hp2a
    have h3 : 6760 ≤ p3 ^ a3 := le_trans (by omega) hp3a
    have h4 : 6760 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) h2) h3) h4
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 39034611 * 83 * 6760 * 6760 * 6760) hmul) hn_lt
  have hp3_le : p3 ≤ 58889 := by
    by_contra hgt
    have h3 : 58890 ≤ p3 ^ a3 := le_trans (by omega) hp3a
    have h4 : 58890 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) h3) h4
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 39034611 * 83 * 89 * 58890 * 58890) hmul) hn_lt
  -- Step 3: Build [50, SA - 50] seed for B = 63 * 11^e11 * 23^e23 * 31^e31 * 79^e79 with B ≤ 2 * SA
  obtain ⟨h0_dvd, h0_sum, h0_cov⟩ := seed_sound seed_base_ok
  have h0_cov50 : ∀ t, 50 ≤ t → t ≤ (∑ d ∈ divsBase.toFinset, d) - 50 →
      ∃ T ⊆ divsBase.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 =>
    h0_cov t (by omega) (by rw [h0_sum] at ht2; omega)
  -- Lift 31^e31 onto 15939 = 63 * 11 * 23
  obtain ⟨A31, hA31_dvd, hA31_sum, hA31_cov⟩ :=
    cover_mul_prime_pow_sym (M := 15939) (L := 50) (q := 31) (by omega) (by norm_num) (by decide)
      h0_dvd (by rw [h0_sum]; omega) (by rw [h0_sum]; omega) h0_cov50 e31
  rw [h0_sum] at hA31_sum
  have hSA31_ge : 14013 * 31 ≤ ∑ d ∈ A31, d :=
    le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_right 14013 h31g) hA31_sum
  -- Lift 79^e79 onto 15939 * 31^e31
  have hcop79 : Nat.Coprime 79 (15939 * 31 ^ e31) :=
    Nat.Coprime.mul_right (by decide) (Nat.Coprime.pow_right e31 (by decide))
  obtain ⟨A79, hA79_dvd, hA79_sum, hA79_cov⟩ :=
    cover_mul_prime_pow_sym (M := 15939 * 31 ^ e31) (L := 50) (q := 79) (by omega) (by norm_num) hcop79
      hA31_dvd (by omega) (by omega) hA31_cov e79
  have hSA79_ge : 14013 * 31 ^ e31 * 79 ^ e79 ≤ ∑ d ∈ A79, d := by
    calc 14013 * 31 ^ e31 * 79 ^ e79 = 79 ^ e79 * (31 ^ e31 * 14013) := by ring
      _ ≤ 79 ^ e79 * (∑ d ∈ A31, d) := Nat.mul_le_mul_left _ hA31_sum
      _ ≤ ∑ d ∈ A79, d := hA79_sum
  -- Lift 11^(e11 - 1) onto M79 = 15939 * 31^e31 * 79^e79 using divsT11 ⊆ divisors(44919 = 63*23*31)
  set M79 := 15939 * 31 ^ e31 * 79 ^ e79
  have h44919_dvd : 44919 ∣ M79 := by
    have h31 : 31 ^ e31 = 31 * 31 ^ (e31 - 1) := by
      rw [← pow_succ', show e31 - 1 + 1 = e31 by omega]
    refine ⟨11 * 31 ^ (e31 - 1) * 79 ^ e79, ?_⟩
    dsimp only [M79]; rw [h31]; ring
  obtain ⟨ht11_dvd, ht11_sum, ht11_cov⟩ := seed_sound seed_t11_ok
  have hM79_ge : 44919 ≤ M79 := Nat.le_of_dvd (by positivity) h44919_dvd
  have ht11_dvd' : ∀ u ∈ divsT11.toFinset, u ∣ 44919 ∧ u < M79 := fun u hu =>
    ⟨(ht11_dvd u hu).1, lt_of_lt_of_le (ht11_dvd u hu).2 hM79_ge⟩
  have ht11_cov' : ∀ t, 50 ≤ t → t ≤ (∑ d ∈ divsT11.toFinset, d) - 50 →
      ∃ T ⊆ divsT11.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 =>
    ht11_cov t ht1 (by rw [ht11_sum] at ht2; omega)
  have hSA79_pos_ge : 14013 ≤ ∑ d ∈ A79, d := by
    have h1 : 1 ≤ 31 ^ e31 * 79 ^ e79 := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
    have h2 : 14013 ≤ 14013 * (31 ^ e31 * 79 ^ e79) := Nat.le_mul_of_pos_right 14013 h1
    calc 14013 ≤ 14013 * (31 ^ e31 * 79 ^ e79) := h2
      _ = 14013 * 31 ^ e31 * 79 ^ e79 := by ring
      _ ≤ ∑ d ∈ A79, d := hSA79_ge
  obtain ⟨A11, hA11_dvd, hA11_sum, hA11_cov⟩ :=
    cover_mul_fixed_pow_sym (M := M79) (C := 44919) (L := 50) (q := 11) (by omega) (by norm_num)
      h44919_dvd (by decide) ht11_dvd' (by rw [ht11_sum]; omega) ht11_cov'
      hA79_dvd (by omega) hA79_cov (e11 - 1)
  -- Lift 23^(e23 - 1) onto M11 = M79 * 11^(e11 - 1) using divsT23 ⊆ divisors(21483 = 63*11*31)
  set M11 := M79 * 11 ^ (e11 - 1)
  have h21483_dvd : 21483 ∣ M11 := by
    have h31 : 31 ^ e31 = 31 * 31 ^ (e31 - 1) := by
      rw [← pow_succ', show e31 - 1 + 1 = e31 by omega]
    refine ⟨23 * 31 ^ (e31 - 1) * 79 ^ e79 * 11 ^ (e11 - 1), ?_⟩
    dsimp only [M11, M79]; rw [h31]; ring
  obtain ⟨ht23_dvd, ht23_sum, ht23_cov⟩ := seed_sound seed_t23_ok
  have hM11_ge : 21483 ≤ M11 := Nat.le_of_dvd (by positivity) h21483_dvd
  have ht23_dvd' : ∀ u ∈ divsT23.toFinset, u ∣ 21483 ∧ u < M11 := fun u hu =>
    ⟨(ht23_dvd u hu).1, lt_of_lt_of_le (ht23_dvd u hu).2 hM11_ge⟩
  have ht23_cov' : ∀ t, 50 ≤ t → t ≤ (∑ d ∈ divsT23.toFinset, d) - 50 →
      ∃ T ⊆ divsT23.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 =>
    ht23_cov t ht1 (by rw [ht23_sum] at ht2; omega)
  have hSA11_ge : 14013 ≤ ∑ d ∈ A11, d :=
    le_trans hSA79_pos_ge (le_trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by omega))) hA11_sum)
  obtain ⟨AB, hAB_dvd0, hAB_sum0, hAB_cov⟩ :=
    cover_mul_fixed_pow_sym (M := M11) (C := 21483) (L := 50) (q := 23) (by omega) (by norm_num)
      h21483_dvd (by decide) ht23_dvd' (by rw [ht23_sum]; omega) ht23_cov'
      hA11_dvd (by omega) hA11_cov (e23 - 1)
  have hB_eq : M11 * 23 ^ (e23 - 1) = B := by
    have h11 : 11 * 11 ^ (e11 - 1) = 11 ^ e11 := by
      rw [← pow_succ', show e11 - 1 + 1 = e11 by omega]
    have h23 : 23 * 23 ^ (e23 - 1) = 23 ^ e23 := by
      rw [← pow_succ', show e23 - 1 + 1 = e23 by omega]
    dsimp only [M11, M79, B]
    calc 15939 * 31 ^ e31 * 79 ^ e79 * 11 ^ (e11 - 1) * 23 ^ (e23 - 1)
        = 63 * (11 * 11 ^ (e11 - 1)) * (23 * 23 ^ (e23 - 1)) * 31 ^ e31 * 79 ^ e79 := by ring
      _ = 63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 := by rw [h11, h23]
  rw [hB_eq] at hAB_dvd0
  -- Establish B ≤ 2 * (∑ d ∈ AB, d)
  have hB_le_2SAB : B ≤ 2 * (∑ d ∈ AB, d) := by
    have h11 : 11 * 11 ^ (e11 - 1) = 11 ^ e11 := by
      rw [← pow_succ', show e11 - 1 + 1 = e11 by omega]
    have h23 : 23 * 23 ^ (e23 - 1) = 23 ^ e23 := by
      rw [← pow_succ', show e23 - 1 + 1 = e23 by omega]
    have hchain : 14013 * (11 ^ (e11 - 1) * 23 ^ (e23 - 1) * 31 ^ e31 * 79 ^ e79) ≤ ∑ d ∈ AB, d := by
      calc 14013 * (11 ^ (e11 - 1) * 23 ^ (e23 - 1) * 31 ^ e31 * 79 ^ e79)
          = 23 ^ (e23 - 1) * (11 ^ (e11 - 1) * (14013 * 31 ^ e31 * 79 ^ e79)) := by ring
        _ ≤ 23 ^ (e23 - 1) * (11 ^ (e11 - 1) * (∑ d ∈ A79, d)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSA79_ge)
        _ ≤ 23 ^ (e23 - 1) * (∑ d ∈ A11, d) := Nat.mul_le_mul_left _ hA11_sum
        _ ≤ ∑ d ∈ AB, d := hAB_sum0
    have hB_fac : B = 15939 * (11 ^ (e11 - 1) * 23 ^ (e23 - 1) * 31 ^ e31 * 79 ^ e79) := by
      dsimp only [B]
      calc 63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79
          = 63 * (11 * 11 ^ (e11 - 1)) * (23 * 23 ^ (e23 - 1)) * 31 ^ e31 * 79 ^ e79 := by rw [h11, h23]
        _ = 15939 * (11 ^ (e11 - 1) * 23 ^ (e23 - 1) * 31 ^ e31 * 79 ^ e79) := by ring
    rw [hB_fac]
    have hmul := Nat.mul_le_mul_left 2 hchain
    have h2 : 15939 ≤ 2 * 14013 := by omega
    calc 15939 * (11 ^ (e11 - 1) * 23 ^ (e23 - 1) * 31 ^ e31 * 79 ^ e79)
        ≤ 2 * 14013 * (11 ^ (e11 - 1) * 23 ^ (e23 - 1) * 31 ^ e31 * 79 ^ e79) :=
          Nat.mul_le_mul_right _ h2
      _ = 2 * (14013 * (11 ^ (e11 - 1) * 23 ^ (e23 - 1) * 31 ^ e31 * 79 ^ e79)) := by ring
      _ ≤ 2 * (∑ d ∈ AB, d) := hmul
  -- Step 4: Lift across p1^a1, p2^a2, p3^a3, p4^a4
  have hcopB : ∀ {p : ℕ}, p.Prime → 83 ≤ p → Nat.Coprime p B := by
    intro p hp h83
    have hne : ∀ q : ℕ, q.Prime → q < 83 → Nat.Coprime p q := fun q hq hq83 =>
      (hp.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd; omega)
    dsimp only [B]
    have h63 : (63 : ℕ) = 3 * 3 * 7 := by norm_num
    rw [h63]
    exact Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right
          (Nat.Coprime.mul_right
            (Nat.Coprime.mul_right (Nat.Coprime.mul_right (hne 3 (by norm_num) (by omega)) (hne 3 (by norm_num) (by omega)))
              (hne 7 (by norm_num) (by omega)))
            (Nat.Coprime.pow_right e11 (hne 11 (by norm_num) (by omega))))
          (Nat.Coprime.pow_right e23 (hne 23 (by norm_num) (by omega))))
        (Nat.Coprime.pow_right e31 (hne 31 (by norm_num) (by omega))))
      (Nat.Coprime.pow_right e79 (hne 79 (by norm_num) (by omega)))
  obtain ⟨A1, hA1_dvd, hA1_sum, hA1_cov⟩ :=
    cover_mul_prime_pow_sym (M := B) (L := 50) (q := p1) (by omega) hp1_p (hcopB hp1_p hp1_83)
      hAB_dvd0 (by omega) (by omega) hAB_cov a1
  have hM1_le_2SA1 : B * p1 ^ a1 ≤ 2 * (∑ d ∈ A1, d) := by
    have h1 := Nat.mul_le_mul_left (p1 ^ a1) hB_le_2SAB
    have h2 := Nat.mul_le_mul_left 2 hA1_sum
    calc B * p1 ^ a1 = p1 ^ a1 * B := by ring
      _ ≤ p1 ^ a1 * (2 * (∑ d ∈ AB, d)) := h1
      _ = 2 * (p1 ^ a1 * (∑ d ∈ AB, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A1, d) := h2
  have hM1_ge : 39034611 * 83 ≤ B * p1 ^ a1 := Nat.mul_le_mul hB_ge hp1g
  have hcop2 : Nat.Coprime p2 (B * p1 ^ a1) :=
    Nat.Coprime.mul_right (hcopB hp2_p (by omega))
      (Nat.Coprime.pow_right a1 ((hp2_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp hd; omega)))
  obtain ⟨A2, hA2_dvd, hA2_sum, hA2_cov⟩ :=
    cover_mul_prime_pow_sym (M := B * p1 ^ a1) (L := 50) (q := p2) (by omega) hp2_p hcop2
      hA1_dvd (by omega) (by omega) hA1_cov a2
  have hM2_le_2SA2 : B * p1 ^ a1 * p2 ^ a2 ≤ 2 * (∑ d ∈ A2, d) := by
    have h1 := Nat.mul_le_mul_left (p2 ^ a2) hM1_le_2SA1
    have h2 := Nat.mul_le_mul_left 2 hA2_sum
    calc B * p1 ^ a1 * p2 ^ a2 = p2 ^ a2 * (B * p1 ^ a1) := by ring
      _ ≤ p2 ^ a2 * (2 * (∑ d ∈ A1, d)) := h1
      _ = 2 * (p2 ^ a2 * (∑ d ∈ A1, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A2, d) := h2
  have hM2_ge : 39034611 * 83 * 89 ≤ B * p1 ^ a1 * p2 ^ a2 := Nat.mul_le_mul hM1_ge hp2g
  have hcop3 : Nat.Coprime p3 (B * p1 ^ a1 * p2 ^ a2) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (hcopB hp3_p (by omega))
        (Nat.Coprime.pow_right a1 ((hp3_p.coprime_iff_not_dvd).mpr (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp hd; omega))))
      (Nat.Coprime.pow_right a2 ((hp3_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp hd; omega)))
  obtain ⟨A3, hA3_dvd, hA3_sum, hA3_cov⟩ :=
    cover_mul_prime_pow_sym (M := B * p1 ^ a1 * p2 ^ a2) (L := 50) (q := p3) (by omega) hp3_p hcop3
      hA2_dvd (by omega) (by omega) hA2_cov a3
  have hM3_le_2SA3 : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 ≤ 2 * (∑ d ∈ A3, d) := by
    have h1 := Nat.mul_le_mul_left (p3 ^ a3) hM2_le_2SA2
    have h2 := Nat.mul_le_mul_left 2 hA3_sum
    calc B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 = p3 ^ a3 * (B * p1 ^ a1 * p2 ^ a2) := by ring
      _ ≤ p3 ^ a3 * (2 * (∑ d ∈ A2, d)) := h1
      _ = 2 * (p3 ^ a3 * (∑ d ∈ A2, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A3, d) := h2
  have hM3_ge : 39034611 * 83 * 89 * 97 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul hM2_ge hp3g
  have hp4_step : 2 * 50 + p4 * 50 ≤ (∑ d ∈ A3, d) + 1 := by
    set M3 := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3
    have hM3p4 : M3 * p4 < LIMIT := lt_of_le_of_lt (Nat.mul_le_mul_left M3 hp4a) hn_lt
    have h100 : (200 + 100 * p4) * M3 < M3 * M3 := by
      have hsq : 200 * M3 + 100 * LIMIT < M3 * M3 := by
        have hM3_lo : 10 ^ 13 ≤ M3 := le_trans (by decide : 10 ^ 13 ≤ 39034611 * 83 * 89 * 97) hM3_ge
        have hsq1 : 200 * M3 + 100 * LIMIT ≤ 200 * M3 + (10 ^ 12) * M3 := by
          have : 100 * LIMIT ≤ 10 ^ 12 * M3 :=
            le_trans (by decide : 100 * LIMIT ≤ 10 ^ 12 * 10 ^ 13) (Nat.mul_le_mul_left (10 ^ 12) hM3_lo)
          omega
        have hsq2 : (200 + 10 ^ 12) * M3 < M3 * M3 :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        have hsq3 : 200 * M3 + 10 ^ 12 * M3 = (200 + 10 ^ 12) * M3 := by ring
        omega
      have hmul := Nat.mul_lt_mul_of_pos_left hM3p4 (by omega : 0 < 100)
      calc (200 + 100 * p4) * M3 = 200 * M3 + 100 * (M3 * p4) := by ring
        _ < 200 * M3 + 100 * LIMIT := by omega
        _ < M3 * M3 := hsq
    have hlt : 200 + 100 * p4 < M3 := Nat.lt_of_mul_lt_mul_right h100
    omega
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
    cover_mul_prime_pow_sym (M := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) (L := 50) (q := p4)
      (by omega) hp4_p hcop4 hA3_dvd hp4_step (by omega) hA3_cov a4
  have hn_le_2SA4 : n ≤ 2 * (∑ d ∈ A4, d) := by
    have h1 := Nat.mul_le_mul_left (p4 ^ a4) hM3_le_2SA3
    have h2 := Nat.mul_le_mul_left 2 hA4_sum
    calc n = p4 ^ a4 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by dsimp only [n]; ring
      _ ≤ p4 ^ a4 * (2 * (∑ d ∈ A3, d)) := h1
      _ = 2 * (p4 ^ a4 * (∑ d ∈ A3, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A4, d) := h2
  have hn_ge : 1000 ≤ n := le_trans (by decide : 1000 ≤ 39034611 * 83 * 89 * 97 * 101)
    (Nat.mul_le_mul hM3_ge hp4g)
  obtain ⟨T, hT_sub, hT_sum⟩ := hA4_cov Δ hΔ_ge (by omega)
  have hT_pd : T ⊆ n.properDivisors := by
    intro d hd
    have hpair := hA4_dvd d (hT_sub hd)
    exact Nat.mem_properDivisors.mpr hpair
  exact pseudoperfect_of_complement hn_pos hDelta T hT_pd hT_sum

/- ### Part 3: Modular exclusions and pure-`ℕ` `decide +kernel` certificate for `Δ ∈ {2, 6}` -/

private lemma dvd_delta_of_dvd {n s Δ d : ℕ} (hDelta : s = 2 * n + Δ) (hdn : d ∣ n) (hds : d ∣ s) :
    d ∣ Δ := by
  have hd2n : d ∣ 2 * n := dvd_mul_of_dvd_right hdn 2
  have hsub : s - 2 * n = Δ := by omega
  rw [← hsub]
  exact Nat.dvd_sub hds hd2n

private def badMod (x : ℕ) : Bool :=
  x % 9 == 0 || x % 7 == 0 || x % 11 == 0 || x % 23 == 0 || x % 31 == 0 || x % 79 == 0

private structure PrefDvd (M : ℕ) : Prop where
  d9 : 9 ∣ M
  d7 : 7 ∣ M
  d11 : 11 ∣ M
  d23 : 23 ∣ M
  d31 : 31 ∣ M
  d79 : 79 ∣ M

private lemma PrefDvd.mul_right {M : ℕ} (h : PrefDvd M) (k : ℕ) : PrefDvd (M * k) :=
  ⟨dvd_mul_of_dvd_left h.d9 k, dvd_mul_of_dvd_left h.d7 k, dvd_mul_of_dvd_left h.d11 k,
   dvd_mul_of_dvd_left h.d23 k, dvd_mul_of_dvd_left h.d31 k, dvd_mul_of_dvd_left h.d79 k⟩

private lemma not_badMod_of_dvd_sigma {n s Δ x : ℕ}
    (hDelta : s = 2 * n + Δ) (hΔ : Δ = 2 ∨ Δ = 6)
    (hd : PrefDvd n)
    (hxs : x ∣ s) :
    badMod x = false := by
  by_contra h
  have ht : badMod x = true := by cases hb : badMod x <;> simp_all
  simp only [badMod, Bool.or_eq_true, beq_iff_eq] at ht
  have kill : ∀ {q : ℕ}, q ∣ n → x % q = 0 → (q ∣ 2 → False) → (q ∣ 6 → False) → False := by
    intro q hqn hmod h2 h6
    have hd' := dvd_delta_of_dvd hDelta hqn (dvd_trans (Nat.dvd_of_mod_eq_zero hmod) hxs)
    rcases hΔ with rfl | rfl
    · exact h2 hd'
    · exact h6 hd'
  rcases ht with (((((h0 | h0) | h0) | h0) | h0) | h0)
  · exact kill hd.d9 h0 (by decide) (by decide)
  · exact kill hd.d7 h0 (by decide) (by decide)
  · exact kill hd.d11 h0 (by decide) (by decide)
  · exact kill hd.d23 h0 (by decide) (by decide)
  · exact kill hd.d31 h0 (by decide) (by decide)
  · exact kill hd.d79 h0 (by decide) (by decide)

private def smallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def passesSieve (n : ℕ) : Bool :=
  n % 2 == 1 && smallDivs.all (fun q => n % q != 0)

private lemma passesSieve_of_prime_ge83 {p : ℕ} (hp : p.Prime) (h83 : 83 ≤ p) :
    passesSieve p = true := by
  simp only [passesSieve, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne]
  refine ⟨?_, ?_⟩
  · have hodd := hp.odd_of_ne_two (by omega)
    rcases hodd with ⟨m, rfl⟩; omega
  · intro q hq hmod
    have hq_pr : q.Prime ∧ q < 83 := by
      simp only [smallDivs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by norm_num, by omega⟩
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    have heq := (Nat.prime_dvd_prime_iff_eq hq_pr.1 hp).mp hdvd
    omega

private def checkOddCover (lo : ℕ) (L : List ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let x := lo + 2 * k
    (if smallDivs.any (fun q => x % q == 0) then true else L.contains x) &&
    checkOddCover lo L k

private lemma mem_of_checkOddCover {lo : ℕ} {L : List ℕ} :
    ∀ {k : ℕ}, checkOddCover lo L k = true →
    ∀ {j : ℕ}, j < k →
    (∀ q ∈ smallDivs, ¬ q ∣ (lo + 2 * j)) →
    lo + 2 * j ∈ L
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, hcov, j, hj, hnd => by
    unfold checkOddCover at hcov
    simp only [Bool.and_eq_true] at hcov
    by_cases hjk : j = k
    · subst hjk
      have h1 := hcov.1
      have hnone : smallDivs.any (fun q => (lo + 2 * j) % q == 0) = false := by
        by_contra h
        have ht : smallDivs.any (fun q => (lo + 2 * j) % q == 0) = true := by
          cases hb : smallDivs.any (fun q => (lo + 2 * j) % q == 0) <;> simp_all
        simp only [List.any_eq_true, beq_iff_eq] at ht
        rcases ht with ⟨q, hq, hmod⟩
        exact hnd q hq (Nat.dvd_of_mod_eq_zero hmod)
      simp only [hnone, Bool.false_eq_true, ↓reduceIte] at h1
      exact List.contains_iff_mem.mp h1
    · exact mem_of_checkOddCover hcov.2 (by omega) hnd

private lemma mem_bucket_of_bounds {lo hi k p : ℕ} {L : List ℕ}
    (hcov : checkOddCover lo L k = true)
    (hp_odd : Odd p) (hp_nd : ∀ q ∈ smallDivs, ¬ q ∣ p)
    (hlo_odd : lo % 2 = 1) (hhi : hi < lo + 2 * k) (h1 : lo ≤ p) (h2 : p ≤ hi) :
    p ∈ L := by
  rcases hp_odd with ⟨m, rfl⟩
  have heq : lo + 2 * ((2 * m + 1 - lo) / 2) = 2 * m + 1 := by omega
  have hk_lt : (2 * m + 1 - lo) / 2 < k := by omega
  rw [← heq] at hp_nd ⊢
  exact mem_of_checkOddCover hcov hk_lt hp_nd

private def checkLoop (p : ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, pw, spw => f pw spw && checkLoop p f k (pw * p) (spw + pw * p)

private lemma checkLoop_sound (p : ℕ) (f : ℕ → ℕ → Bool) :
    ∀ (k m : ℕ), checkLoop p f k (p ^ m) (sigmaPE p m) = true →
    ∀ j < k, f (p ^ (m + j)) (sigmaPE p (m + j)) = true
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, m, hck, j, hj => by
    unfold checkLoop at hck
    simp only [Bool.and_eq_true] at hck
    cases j with
    | zero => simpa using hck.1
    | succ j' =>
      have hpow : p ^ m * p = p ^ (m + 1) := by rw [pow_succ]
      have hsig : sigmaPE p m + p ^ (m + 1) = sigmaPE p (m + 1) := rfl
      rw [hpow, hsig] at hck
      have ih := checkLoop_sound p f k (m + 1) hck.2 j' (by omega)
      have heq : m + 1 + j' = m + (j' + 1) := by omega
      rwa [heq] at ih

private lemma unique_p4_of_ge2 {M3 sM3 p4 a4 Δ : ℕ}
    (hp4_pos : 0 < p4) (ha4 : 2 ≤ a4) (hM3_def : sM3 < 2 * M3)
    (hM3p4_def : sM3 * (p4 + 1) < 2 * (M3 * p4))
    (hDelta : sM3 * sigmaPE p4 a4 = 2 * (M3 * p4 ^ a4) + Δ) :
    p4 = sM3 / (2 * M3 - sM3) + 1 := by
  set D := 2 * M3 - sM3
  have hD_pos : 0 < D := by omega
  have hD_lt : sM3 < D * p4 := by
    have hmul : D * p4 + sM3 * p4 = 2 * (M3 * p4) := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hM3_def), mul_assoc]
    have hexp : sM3 * (p4 + 1) = sM3 * p4 + sM3 := by ring
    rw [hexp] at hM3p4_def; omega
  have hdiv_le : D * (sM3 / D) ≤ sM3 := Nat.mul_div_le sM3 D
  have hdiv_lt : sM3 < D * (sM3 / D + 1) := by
    have h1 := Nat.div_add_mod sM3 D
    have h2 := Nat.mod_lt sM3 hD_pos
    rw [mul_add, mul_one]; omega
  have hge : sM3 / D + 1 ≤ p4 := by
    by_contra hlt
    have : p4 ≤ sM3 / D := by omega
    have : D * p4 ≤ D * (sM3 / D) := Nat.mul_le_mul_left D this
    omega
  have hle : p4 ≤ sM3 / D + 1 := by
    by_contra hgt
    have h2 : sM3 / D + 2 ≤ p4 := by omega
    have h3 : D * (sM3 / D + 1) + D ≤ D * p4 := by
      have := Nat.mul_le_mul_left D h2
      have heq : D * (sM3 / D + 2) = D * (sM3 / D + 1) + D := by ring
      omega
    have hstep : sM3 + D < D * p4 := by omega
    have hind : ∀ k : ℕ, sM3 * sigmaPE p4 k + D < D * p4 ^ (k + 1) := by
      intro k
      induction k with
      | zero => simpa [sigmaPE_zero] using hstep
      | succ j ih =>
        have h1 : sM3 * sigmaPE p4 (j + 1) + D + D * p4 =
            (sM3 + D) + p4 * (sM3 * sigmaPE p4 j + D) := by
          rw [sigmaPE_succ_eq]; ring
        have h2' : p4 * (sM3 * sigmaPE p4 j + D) < p4 * (D * p4 ^ (j + 1)) :=
          Nat.mul_lt_mul_of_pos_left ih hp4_pos
        have h3' : D * p4 ^ (j + 1 + 1) = p4 * (D * p4 ^ (j + 1)) := by
          rw [pow_succ']; ring
        omega
    have hbound := hind (a4 - 1)
    have hsub : a4 - 1 + 1 = a4 := by omega
    rw [hsub] at hbound
    have hsig_split : sigmaPE p4 a4 = sigmaPE p4 (a4 - 1) + p4 ^ a4 := by
      conv_lhs => rw [← hsub]
      change sigmaPE p4 (a4 - 1) + p4 ^ (a4 - 1 + 1) = sigmaPE p4 (a4 - 1) + p4 ^ a4
      rw [hsub]
    have hmul_a4 : D * p4 ^ a4 + sM3 * p4 ^ a4 = 2 * (M3 * p4 ^ a4) := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hM3_def), mul_assoc]
    rw [hsig_split, mul_add] at hDelta
    omega
  omega

private def checkM3 (M3 sM3 p3 : ℕ) : Bool :=
  if LIMIT ≤ M3 * (p3 + 2) then true
  else if 2 * M3 ≤ sM3 then true
  else if badMod sM3 then true
  else if sM3 * (p3 + 2) ≤ 2 * M3 * (p3 + 1) then true
  else
    let D := 2 * M3 - sM3
    let ok1 :=
      if sM3 > 6 && (sM3 - 6) % D == 0 then
        let p4 := (sM3 - 6) / D
        if p3 + 2 ≤ p4 && M3 * p4 < LIMIT && passesSieve p4 && !(badMod (sM3 * (p4 + 1))) then false
        else true
      else true
    let p4 := sM3 / D + 1
    let ok2 :=
      if p3 + 2 ≤ p4 && M3 * p4 * p4 < LIMIT && passesSieve p4 then
        let sp2 := 1 + p4 + p4 * p4
        let c2 := sM3 * sp2 != 2 * (M3 * p4 * p4) + 6
        let c3 :=
          if M3 * p4 * p4 * p4 < LIMIT then
            let sp3 := sp2 + p4 * p4 * p4
            sM3 * sp3 != 2 * (M3 * p4 * p4 * p4) + 6
          else true
        c2 && c3
      else true
    ok1 && ok2

private lemma checkM3_sound {M3 sM3 p3 p4 a4 : ℕ}
    (hck : checkM3 M3 sM3 p3 = true)
    (hp34 : p3 + 2 ≤ p4) (hp4_83 : 83 ≤ p4) (hp4_p : p4.Prime)
    (ha4 : 1 ≤ a4) (ha4_le : a4 ≤ 3) (hsM3_gt6 : 6 < sM3)
    (hn_lt : M3 * p4 ^ a4 < LIMIT)
    (hM3_def : sM3 < 2 * M3)
    (hM3p4_def : 2 ≤ a4 → sM3 * (p4 + 1) < 2 * (M3 * p4))
    (hdM3 : PrefDvd M3)
    (hDelta : sM3 * sigmaPE p4 a4 = 2 * (M3 * p4 ^ a4) + 6) :
    False := by
  have hp4_le_pow : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4
  have hnot_lim : ¬ (LIMIT ≤ M3 * (p3 + 2)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul_left M3 (le_trans hp34 hp4_le_pow)) hn_lt)
  have hnot_def : ¬ (2 * M3 ≤ sM3) := not_le.mpr hM3_def
  have hnot_bm : badMod sM3 = false :=
    not_badMod_of_dvd_sigma hDelta (Or.inr rfl) (hdM3.mul_right (p4 ^ a4)) (dvd_mul_right sM3 _)
  have hnot_ab : ¬ (sM3 * (p3 + 2) ≤ 2 * M3 * (p3 + 1)) := by
    have h4 := sigmaPE_ratio_le (p := p4) (lo := p3 + 2) (by omega) hp34 a4
    have h4' : sigmaPE p4 a4 * (p3 + 1) < p4 ^ a4 * (p3 + 2) := by
      have : p3 + 2 - 1 = p3 + 1 := by omega
      rwa [this] at h4
    have h1 : 2 * M3 * (p3 + 1) * p4 ^ a4 < sM3 * sigmaPE p4 a4 * (p3 + 1) := by
      have : 2 * (M3 * p4 ^ a4) < sM3 * sigmaPE p4 a4 := by omega
      have hmul := Nat.mul_lt_mul_of_pos_right this (by omega : 0 < p3 + 1)
      calc 2 * M3 * (p3 + 1) * p4 ^ a4 = 2 * (M3 * p4 ^ a4) * (p3 + 1) := by ring
        _ < sM3 * sigmaPE p4 a4 * (p3 + 1) := hmul
    have h2 : sM3 * sigmaPE p4 a4 * (p3 + 1) < sM3 * (p3 + 2) * p4 ^ a4 := by
      have hmul := Nat.mul_lt_mul_of_pos_left h4' (by omega : 0 < sM3)
      calc sM3 * sigmaPE p4 a4 * (p3 + 1) = sM3 * (sigmaPE p4 a4 * (p3 + 1)) := by ring
        _ < sM3 * (p4 ^ a4 * (p3 + 2)) := hmul
        _ = sM3 * (p3 + 2) * p4 ^ a4 := by ring
    exact not_le.mpr (Nat.lt_of_mul_lt_mul_right (lt_trans h1 h2))
  unfold checkM3 at hck
  simp only [hnot_lim, hnot_def, hnot_bm, Bool.false_eq_true, hnot_ab, ↓reduceIte,
    Bool.and_eq_true] at hck
  set D := 2 * M3 - sM3
  have hD_pos : 0 < D := by omega
  have hps : passesSieve p4 = true := passesSieve_of_prime_ge83 hp4_p hp4_83
  by_cases ha4_1 : a4 = 1
  · subst ha4_1
    have h1 := hck.1
    rw [pow_one, sigmaPE_one] at hDelta
    rw [pow_one] at hn_lt
    have heq_mul : D * p4 = sM3 - 6 := by
      have hmul : D * p4 + sM3 * p4 = 2 * (M3 * p4) := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hM3_def), mul_assoc]
      have hexp : sM3 * (1 + p4) = sM3 + sM3 * p4 := by ring
      rw [hexp] at hDelta; omega
    have hmod0 : (sM3 - 6) % D = 0 := by rw [← heq_mul, Nat.mul_mod_right]
    have hdiv_eq : (sM3 - 6) / D = p4 := by rw [← heq_mul, Nat.mul_div_cancel_left p4 hD_pos]
    have hbm_all : badMod (sM3 * (p4 + 1)) = false := by
      have hD' : sM3 * (p4 + 1) = 2 * (M3 * p4) + 6 := by
        have : 1 + p4 = p4 + 1 := by omega
        rwa [this] at hDelta
      exact not_badMod_of_dvd_sigma hD' (Or.inr rfl) (hdM3.mul_right p4) (dvd_refl _)
    simp only [decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
      hsM3_gt6, hmod0, and_self, ↓reduceIte, hdiv_eq, hp34, hn_lt, hps, hbm_all] at h1
    cases h1
  · have ha4_ge2 : 2 ≤ a4 := by omega
    have hp4_eq : p4 = sM3 / D + 1 :=
      unique_p4_of_ge2 (by omega) ha4_ge2 hM3_def (hM3p4_def ha4_ge2) hDelta
    have h2 := hck.2
    have hM3p4_sq_lt : M3 * p4 * p4 < LIMIT := by
      have hsq : p4 * p4 ≤ p4 ^ a4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) ha4_ge2
      have hle : M3 * p4 * p4 ≤ M3 * p4 ^ a4 := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left M3 hsq
      exact lt_of_le_of_lt hle hn_lt
    rw [← hp4_eq] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, hp34, hM3p4_sq_lt, hps, and_self, ↓reduceIte,
      bne_iff_ne] at h2
    have hcases : a4 = 2 ∨ a4 = 3 := by omega
    rcases hcases with rfl | rfl
    · have hsp2 : sigmaPE p4 2 = 1 + p4 + p4 * p4 := by simp [sigmaPE]; ring
      have hpow2 : p4 ^ 2 = p4 * p4 := sq p4
      rw [hsp2, hpow2] at hDelta
      have hD' : sM3 * (1 + p4 + p4 * p4) = 2 * (M3 * p4 * p4) + 6 := by
        calc sM3 * (1 + p4 + p4 * p4) = 2 * (M3 * (p4 * p4)) + 6 := hDelta
          _ = 2 * (M3 * p4 * p4) + 6 := by ring
      exact h2.1 hD'
    · have hpow3 : p4 ^ 3 = p4 * p4 * p4 := by ring
      have hlt3 : M3 * p4 * p4 * p4 < LIMIT := by
        rw [hpow3] at hn_lt
        calc M3 * p4 * p4 * p4 = M3 * (p4 * p4 * p4) := by ring
          _ < LIMIT := hn_lt
      have h2' := h2.2
      simp only [hlt3, ↓reduceIte, bne_iff_ne] at h2'
      have hsp3 : sigmaPE p4 3 = 1 + p4 + p4 * p4 + p4 * p4 * p4 := by simp [sigmaPE]; ring
      rw [hsp3, hpow3] at hDelta
      have hD' : sM3 * (1 + p4 + p4 * p4 + p4 * p4 * p4) = 2 * (M3 * p4 * p4 * p4) + 6 := by
        calc sM3 * (1 + p4 + p4 * p4 + p4 * p4 * p4) = 2 * (M3 * (p4 * p4 * p4)) + 6 := hDelta
          _ = 2 * (M3 * p4 * p4 * p4) + 6 := by ring
      exact h2' hD'

private def L1 : List ℕ :=
[83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
  257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
  353, 359, 367]

private def L2 : List ℕ :=
[89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
  263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
  359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449,
  457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563,
  569, 571]

private def L3 : List ℕ :=
[97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
  269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359,
  367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
  461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569,
  571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643]

private lemma L1_cov : checkOddCover 83 L1 144 = true := by decide +kernel
private lemma L2_cov : checkOddCover 89 L2 242 = true := by decide +kernel
private lemma L3_cov : checkOddCover 97 L3 275 = true := by decide +kernel

private def checkB (B sB : ℕ) : Bool :=
  (decide (LIMIT ≤ B * 371 * 373 * 375 * 377) ||
   decide (sB * 371 * 373 * 375 * 377 ≤ 2 * B * 370 * 372 * 374 * 376)) &&
  L1.all fun p1 =>
    if LIMIT ≤ B * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) then true
    else if sB * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ 2 * B * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5) then true
    else checkLoop p1 (fun pw1 spw1 =>
      let M1 := B * pw1
      let sM1 := sB * spw1
      if LIMIT ≤ M1 * (p1 + 2) * (p1 + 4) * (p1 + 6) then true
      else if 2 * M1 ≤ sM1 then true
      else if badMod sM1 then true
      else if sM1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ 2 * M1 * (p1 + 1) * (p1 + 3) * (p1 + 5) then true
      else
        (decide (LIMIT ≤ M1 * 573 * 575 * 577) ||
         decide (sM1 * 573 * 575 * 577 ≤ 2 * M1 * 572 * 574 * 576)) &&
        L2.all fun p2 =>
          if p2 < p1 + 2 then true
          else if LIMIT ≤ M1 * p2 * (p2 + 2) * (p2 + 4) then true
          else if sM1 * p2 * (p2 + 2) * (p2 + 4) ≤ 2 * M1 * (p2 - 1) * (p2 + 1) * (p2 + 3) then true
          else checkLoop p2 (fun pw2 spw2 =>
            let M2 := M1 * pw2
            let sM2 := sM1 * spw2
            if LIMIT ≤ M2 * (p2 + 2) * (p2 + 4) then true
            else if 2 * M2 ≤ sM2 then true
            else if badMod sM2 then true
            else if sM2 * (p2 + 2) * (p2 + 4) ≤ 2 * M2 * (p2 + 1) * (p2 + 3) then true
            else
              (decide (LIMIT ≤ M2 * 647 * 649) ||
               decide (sM2 * 647 * 649 ≤ 2 * M2 * 646 * 648)) &&
              L3.all fun p3 =>
                if p3 < p2 + 2 then true
                else if LIMIT ≤ M2 * p3 * (p3 + 2) then true
                else if sM2 * p3 * (p3 + 2) ≤ 2 * M2 * (p3 - 1) * (p3 + 1) then true
                else checkLoop p3 (fun pw3 spw3 =>
                  checkM3 (M2 * pw3) (sM2 * spw3) p3) 3 p3 (1 + p3)) 3 p2 (1 + p2)) 3 p1 (1 + p1)

private lemma checkB_sound {B sB p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hck : checkB B sB = true)
    (hp1_83 : 83 ≤ p1) (hp1_p : p1.Prime) (hp1_odd : Odd p1) (ha1 : 1 ≤ a1) (ha1_le : a1 ≤ 3)
    (hp12 : p1 + 2 ≤ p2) (hp2_89 : 89 ≤ p2) (hp2_p : p2.Prime) (hp2_odd : Odd p2) (ha2 : 1 ≤ a2) (ha2_le : a2 ≤ 3)
    (hp23 : p2 + 2 ≤ p3) (hp3_97 : 97 ≤ p3) (hp3_p : p3.Prime) (hp3_odd : Odd p3) (ha3 : 1 ≤ a3) (ha3_le : a3 ≤ 3)
    (hp34 : p3 + 2 ≤ p4) (hp4_p : p4.Prime) (ha4 : 1 ≤ a4) (ha4_le : a4 ≤ 3)
    (hB_pos : 0 < B) (hsB_gt6 : 6 < sB)
    (hn_lt : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hM1_def : sB * sigmaPE p1 a1 < 2 * (B * p1 ^ a1))
    (hM2_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (B * p1 ^ a1 * p2 ^ a2))
    (hM3_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hM3p4_def : 2 ≤ a4 → sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) <
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4))
    (hdB : PrefDvd B)
    (hDelta : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + 6) :
    False := by
  have hAb : 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) <
      sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by omega
  have hp1a_p1 : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1
  have hp2a_p2 : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2
  have hp3a_p3 : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3
  have hp4a_p4 : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4
  have hnd_of_pr : ∀ {p : ℕ}, p.Prime → 83 ≤ p → ∀ q ∈ smallDivs, ¬ q ∣ p := by
    intro p hp h83 q hq hdvd
    have hq_pr : q.Prime ∧ q < 83 := by
      simp only [smallDivs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by norm_num, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq hq_pr.1 hp).mp hdvd; omega
  have hp1_nd := hnd_of_pr hp1_p hp1_83
  have hp2_nd := hnd_of_pr hp2_p (by omega)
  have hp3_nd := hnd_of_pr hp3_p (by omega)
  unfold checkB at hck
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hck
  rcases hck with ⟨hcap1, hall1⟩
  have hp1_le : p1 ≤ 369 := by
    by_contra hgt
    rcases hp1_odd with ⟨m, hm⟩
    have hlo : 371 ≤ p1 := by omega
    rcases hcap1 with hlim | hab
    · have c1 : 371 ≤ p1 ^ a1 := le_trans hlo hp1a_p1
      have c2 : 373 ≤ p2 ^ a2 := le_trans (by omega) hp2a_p2
      have c3 : 375 ≤ p3 ^ a3 := le_trans (by omega) hp3a_p3
      have c4 : 377 ≤ p4 ^ a4 := le_trans (by omega) hp4a_p4
      exact not_lt_of_ge hlim (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B c1) c2) c3) c4) hn_lt)
    · have hstr := abund_lo_strict4 (lo := 371) (by omega) hlo hp12 hp23 hp34 hB_pos hAb
      simp only [Nat.reduceSub, Nat.reduceAdd] at hstr
      exact not_lt_of_ge hab hstr
  have h1 := hall1 p1 (mem_bucket_of_bounds L1_cov hp1_odd hp1_nd (by decide) (by decide) hp1_83 hp1_le)
  have hnot_1lim : ¬ (LIMIT ≤ B * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp1a_p1)
      (le_trans hp12 hp2a_p2)) (le_trans (by omega) hp3a_p3)) (le_trans (by omega) hp4a_p4)) hn_lt)
  have hnot_1ab : ¬ (sB * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ 2 * B * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5)) :=
    not_le.mpr (abund_lo_strict4 (lo := p1) (by omega) (le_refl p1) hp12 hp23 hp34 hB_pos hAb)
  simp only [hnot_1lim, hnot_1ab, ↓reduceIte] at h1
  have hloop1 := checkLoop_sound p1 _ 3 1 (by rwa [pow_one, sigmaPE_one]) (a1 - 1) (by omega)
  rw [show 1 + (a1 - 1) = a1 by omega] at hloop1
  set M1 := B * p1 ^ a1
  set sM1 := sB * sigmaPE p1 a1
  have hsM1_gt6 : 6 < sM1 := lt_of_lt_of_le hsB_gt6 (Nat.le_mul_of_pos_right sB (sigmaPE_pos p1 a1))
  have hnot_m1_lim : ¬ (LIMIT ≤ M1 * (p1 + 2) * (p1 + 4) * (p1 + 6)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1
      (le_trans hp12 hp2a_p2)) (le_trans (by omega) hp3a_p3)) (le_trans (by omega) hp4a_p4)) hn_lt)
  have hnot_m1_def : ¬ (2 * M1 ≤ sM1) := not_le.mpr hM1_def
  have hdn : PrefDvd (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
    (((hdB.mul_right _).mul_right _).mul_right _).mul_right _
  have hnbm1 : badMod sM1 = false :=
    not_badMod_of_dvd_sigma hDelta (Or.inr rfl) hdn
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _)
  have hM1_pos : 0 < M1 := Nat.mul_pos hB_pos (Nat.pos_of_ne_zero (by positivity))
  have hnot_m1_ab : ¬ (sM1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤ 2 * M1 * (p1 + 1) * (p1 + 3) * (p1 + 5)) := by
    have hstr := abund_lo_strict3 (lo := p1 + 2) (by omega) hp12 hp23 hp34 hM1_pos hAb
    have e1 : p1 + 2 - 1 = p1 + 1 := by omega
    have e2 : p1 + 2 + 1 = p1 + 3 := by omega
    have e3 : p1 + 2 + 2 = p1 + 4 := by omega
    have e4 : p1 + 2 + 3 = p1 + 5 := by omega
    have e5 : p1 + 2 + 4 = p1 + 6 := by omega
    rw [e1, e2, e3, e4, e5] at hstr
    exact not_le.mpr hstr
  simp only [hnot_m1_lim, hnot_m1_def, hnbm1, Bool.false_eq_true, hnot_m1_ab,
    ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hloop1
  rcases hloop1 with ⟨hcap2, hall2⟩
  have hp2_le : p2 ≤ 571 := by
    by_contra hgt
    rcases hp2_odd with ⟨m, hm⟩
    have hlo : 573 ≤ p2 := by omega
    rcases hcap2 with hlim | hab
    · have c2 : 573 ≤ p2 ^ a2 := le_trans hlo hp2a_p2
      have c3 : 575 ≤ p3 ^ a3 := le_trans (by omega) hp3a_p3
      have c4 : 577 ≤ p4 ^ a4 := le_trans (by omega) hp4a_p4
      exact not_lt_of_ge hlim (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 c2) c3) c4) hn_lt)
    · have hstr := abund_lo_strict3 (lo := 573) (by omega) hlo hp23 hp34 hM1_pos hAb
      simp only [Nat.reduceSub, Nat.reduceAdd] at hstr
      exact not_lt_of_ge hab hstr
  have h2 := hall2 p2 (mem_bucket_of_bounds L2_cov hp2_odd hp2_nd (by decide) (by decide) hp2_89 hp2_le)
  have hnot_lt2 : ¬ (p2 < p1 + 2) := not_lt.mpr hp12
  have hnot_2lim : ¬ (LIMIT ≤ M1 * p2 * (p2 + 2) * (p2 + 4)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 hp2a_p2)
      (le_trans hp23 hp3a_p3)) (le_trans (by omega) hp4a_p4)) hn_lt)
  have hnot_2ab : ¬ (sM1 * p2 * (p2 + 2) * (p2 + 4) ≤ 2 * M1 * (p2 - 1) * (p2 + 1) * (p2 + 3)) :=
    not_le.mpr (abund_lo_strict3 (lo := p2) (by omega) (le_refl p2) hp23 hp34 hM1_pos hAb)
  simp only [hnot_lt2, hnot_2lim, hnot_2ab, ↓reduceIte] at h2
  have hloop2 := checkLoop_sound p2 _ 3 1 (by rwa [pow_one, sigmaPE_one]) (a2 - 1) (by omega)
  rw [show 1 + (a2 - 1) = a2 by omega] at hloop2
  set M2 := M1 * p2 ^ a2
  set sM2 := sM1 * sigmaPE p2 a2
  have hsM2_gt6 : 6 < sM2 := lt_of_lt_of_le hsM1_gt6 (Nat.le_mul_of_pos_right sM1 (sigmaPE_pos p2 a2))
  have hM2_pos : 0 < M2 := Nat.mul_pos hM1_pos (Nat.pos_of_ne_zero (by positivity))
  have hnot_m2_lim : ¬ (LIMIT ≤ M2 * (p2 + 2) * (p2 + 4)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M2
      (le_trans hp23 hp3a_p3)) (le_trans (by omega) hp4a_p4)) hn_lt)
  have hnot_m2_def : ¬ (2 * M2 ≤ sM2) := not_le.mpr hM2_def
  have hnbm2 : badMod sM2 = false :=
    not_badMod_of_dvd_sigma hDelta (Or.inr rfl) hdn
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _)
  have hnot_m2_ab : ¬ (sM2 * (p2 + 2) * (p2 + 4) ≤ 2 * M2 * (p2 + 1) * (p2 + 3)) := by
    have hstr := abund_lo_strict2 (lo := p2 + 2) (by omega) hp23 hp34 hM2_pos hAb
    have e1 : p2 + 2 - 1 = p2 + 1 := by omega
    have e2 : p2 + 2 + 1 = p2 + 3 := by omega
    have e3 : p2 + 2 + 2 = p2 + 4 := by omega
    rw [e1, e2, e3] at hstr
    exact not_le.mpr hstr
  simp only [hnot_m2_lim, hnot_m2_def, hnbm2, Bool.false_eq_true, hnot_m2_ab,
    ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hloop2
  rcases hloop2 with ⟨hcap3, hall3⟩
  have hp3_le : p3 ≤ 645 := by
    by_contra hgt
    rcases hp3_odd with ⟨m, hm⟩
    have hlo : 647 ≤ p3 := by omega
    rcases hcap3 with hlim | hab
    · have c3 : 647 ≤ p3 ^ a3 := le_trans hlo hp3a_p3
      have c4 : 649 ≤ p4 ^ a4 := le_trans (by omega) hp4a_p4
      exact not_lt_of_ge hlim (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M2 c3) c4) hn_lt)
    · have hstr := abund_lo_strict2 (lo := 647) (by omega) hlo hp34 hM2_pos hAb
      simp only [Nat.reduceSub, Nat.reduceAdd] at hstr
      exact not_lt_of_ge hab hstr
  have h3 := hall3 p3 (mem_bucket_of_bounds L3_cov hp3_odd hp3_nd (by decide) (by decide) hp3_97 hp3_le)
  have hnot_lt3 : ¬ (p3 < p2 + 2) := not_lt.mpr hp23
  have hnot_3lim : ¬ (LIMIT ≤ M2 * p3 * (p3 + 2)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M2 hp3a_p3) (le_trans hp34 hp4a_p4)) hn_lt)
  have hnot_3ab : ¬ (sM2 * p3 * (p3 + 2) ≤ 2 * M2 * (p3 - 1) * (p3 + 1)) :=
    not_le.mpr (abund_lo_strict2 (lo := p3) (by omega) (le_refl p3) hp34 hM2_pos hAb)
  simp only [hnot_lt3, hnot_3lim, hnot_3ab, ↓reduceIte] at h3
  have hloop3 := checkLoop_sound p3 _ 3 1 (by rwa [pow_one, sigmaPE_one]) (a3 - 1) (by omega)
  rw [show 1 + (a3 - 1) = a3 by omega] at hloop3
  have hsM3_gt6 : 6 < sM2 * sigmaPE p3 a3 :=
    lt_of_lt_of_le hsM2_gt6 (Nat.le_mul_of_pos_right sM2 (sigmaPE_pos p3 a3))
  exact checkM3_sound hloop3 hp34 (by omega) hp4_p ha4 ha4_le hsM3_gt6 hn_lt hM3_def hM3p4_def
    (((hdB.mul_right _).mul_right _).mul_right _)
    hDelta

private def checkPrefix (e11 e23 e31 e79 : ℕ) : Bool :=
  let B := 63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79
  let sB := 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79
  if LIMIT ≤ B * 83 * 89 * 97 * 101 then true
  else if 2 * B ≤ sB then true
  else if badMod sB then true
  else if sB % 3 == 0 then checkB B sB
  else false

private lemma all_prefixes_ok :
    ([1, 2, 3, 4, 5, 6].all fun e11 =>
     [1, 2, 3, 4, 5].all fun e23 =>
     [1, 2, 3, 4].all fun e31 =>
     [1, 2, 3].all fun e79 => checkPrefix e11 e23 e31 e79) = true := by decide +kernel

private lemma eq_1_6 {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 6) : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
private lemma eq_1_5 {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 5) : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
private lemma eq_1_4 {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 4) : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
private lemma eq_1_3 {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 3) : x = 1 ∨ x = 2 ∨ x = 3 := by omega

private lemma close_bad_delta {e11 e23 e31 e79 p1 a1 p2 a2 p3 a3 p4 a4 Δ : ℕ}
    (he11 : 1 ≤ e11) (he23 : 1 ≤ e23) (he31 : 1 ≤ e31) (he79 : 1 ≤ e79)
    (hp1_83 : 83 ≤ p1) (hp1_p : p1.Prime) (hp1_odd : Odd p1) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_89 : 89 ≤ p2) (hp2_p : p2.Prime) (hp2_odd : Odd p2) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_97 : 97 ≤ p3) (hp3_p : p3.Prime) (hp3_odd : Odd p3) (ha3 : 1 ≤ a3)
    (hp34 : p3 + 2 ≤ p4) (hp4_101 : 101 ≤ p4) (hp4_p : p4.Prime) (ha4 : 1 ≤ a4)
    (hn_lt : 63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 < LIMIT)
    (hB_def : 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 <
      2 * (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79))
    (hM1_def : 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 * sigmaPE p1 a1 <
      2 * (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1))
    (hM2_def : 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2))
    (hM3_def : 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hM3p4_def : 2 ≤ a4 → 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) <
      2 * (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4))
    (hDelta : 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 =
      2 * (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) + Δ)
    (hΔ : Δ = 2 ∨ Δ = 6) :
    False := by
  have h11g : 11 ≤ 11 ^ e11 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 11) he11
  have h23g : 23 ≤ 23 ^ e23 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 23) he23
  have h31g : 31 ≤ 31 ^ e31 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 31) he31
  have h79g : 79 ≤ 79 ^ e79 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 79) he79
  have hp1g : 83 ≤ p1 ^ a1 := le_trans hp1_83 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2g : 89 ≤ p2 ^ a2 := le_trans hp2_89 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3g : 97 ≤ p3 ^ a3 := le_trans hp3_97 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4g : 101 ≤ p4 ^ a4 := le_trans hp4_101 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  set B := 63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79
  set sB := 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79
  have hB_ge : 39034611 ≤ B :=
    le_trans (by decide : 39034611 ≤ 63 * 11 * 23 * 31 * 79)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 63 h11g) h23g) h31g) h79g)
  have hB_pos : 0 < B := lt_of_lt_of_le (by decide : 0 < 39034611) hB_ge
  -- Unconditional exponent caps
  have he11_le : e11 ≤ 6 := by
    by_contra hgt
    have hpow : 11 ^ 7 ≤ 11 ^ e11 := Nat.pow_le_pow_right (by omega) (by omega)
    have h8 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 63 hpow) h23g) h31g) h79g) hp1g) hp2g) hp3g) hp4g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 63 * 11 ^ 7 * 23 * 31 * 79 * 83 * 89 * 97 * 101) h8) hn_lt
  have he23_le : e23 ≤ 5 := by
    by_contra hgt
    have hpow : 23 ^ 6 ≤ 23 ^ e23 := Nat.pow_le_pow_right (by omega) (by omega)
    have h8 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 63 h11g) hpow) h31g) h79g) hp1g) hp2g) hp3g) hp4g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 63 * 11 * 23 ^ 6 * 31 * 79 * 83 * 89 * 97 * 101) h8) hn_lt
  have he31_le : e31 ≤ 4 := by
    by_contra hgt
    have hpow : 31 ^ 5 ≤ 31 ^ e31 := Nat.pow_le_pow_right (by omega) (by omega)
    have h8 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 63 h11g) h23g) hpow) h79g) hp1g) hp2g) hp3g) hp4g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 63 * 11 * 23 * 31 ^ 5 * 79 * 83 * 89 * 97 * 101) h8) hn_lt
  have he79_le : e79 ≤ 3 := by
    by_contra hgt
    have hpow : 79 ^ 4 ≤ 79 ^ e79 := Nat.pow_le_pow_right (by omega) (by omega)
    have h8 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 63 h11g) h23g) h31g) hpow) hp1g) hp2g) hp3g) hp4g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 63 * 11 * 23 * 31 * 79 ^ 4 * 83 * 89 * 97 * 101) h8) hn_lt
  have ha1_le : a1 ≤ 3 := by
    by_contra hgt
    have hpow : 83 ^ 4 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ a1)) (Nat.pow_le_pow_left hp1_83 a1)
    have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hpow) hp2g) hp3g) hp4g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 39034611 * 83 ^ 4 * 89 * 97 * 101) h4) hn_lt
  have ha2_le : a2 ≤ 3 := by
    by_contra hgt
    have hpow : 89 ^ 4 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ a2)) (Nat.pow_le_pow_left hp2_89 a2)
    have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hpow) hp3g) hp4g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 39034611 * 83 * 89 ^ 4 * 97 * 101) h4) hn_lt
  have ha3_le : a3 ≤ 3 := by
    by_contra hgt
    have hpow : 97 ^ 4 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ a3)) (Nat.pow_le_pow_left hp3_97 a3)
    have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) hpow) hp4g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 39034611 * 83 * 89 * 97 ^ 4 * 101) h4) hn_lt
  have ha4_le : a4 ≤ 3 := by
    by_contra hgt
    have hpow : 101 ^ 4 ≤ p4 ^ a4 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 4 ≤ a4)) (Nat.pow_le_pow_left hp4_101 a4)
    have h4 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) hp3g) hpow
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 39034611 * 83 * 89 * 97 * 101 ^ 4) h4) hn_lt
  -- Divisibility of B and n by 9, 7, 11, 23, 31, 79
  have hdB : PrefDvd B := ⟨
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 9 ∣ 63) _) _) _) _,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 7 ∣ 63) _) _) _) _,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 11 (Nat.ne_of_gt he11)) _) _) _) _,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 23 (Nat.ne_of_gt he23)) _) _) _,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 31 (Nat.ne_of_gt he31)) _) _,
    dvd_mul_of_dvd_right (dvd_pow_self 79 (Nat.ne_of_gt he79)) _⟩
  have hdn : PrefDvd (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) :=
    (((hdB.mul_right _).mul_right _).mul_right _).mul_right _
  have hnbB : badMod sB = false :=
    not_badMod_of_dvd_sigma hDelta hΔ hdn
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  have hnot_lim : ¬ (LIMIT ≤ B * 83 * 89 * 97 * 101) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp1g) hp2g) hp3g) hp4g) hn_lt)
  have hnot_def : ¬ (2 * B ≤ sB) := not_le.mpr hB_def
  have hsB_gt6 : 6 < sB := by
    have h1 : 104 ≤ 104 * sigmaPE 11 e11 := Nat.le_mul_of_pos_right 104 (sigmaPE_pos 11 e11)
    have h2 : 104 ≤ 104 * sigmaPE 11 e11 * sigmaPE 23 e23 := le_trans h1 (Nat.le_mul_of_pos_right _ (sigmaPE_pos 23 e23))
    have h3 : 104 ≤ 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 := le_trans h2 (Nat.le_mul_of_pos_right _ (sigmaPE_pos 31 e31))
    have h4 : 104 ≤ sB := le_trans h3 (Nat.le_mul_of_pos_right _ (sigmaPE_pos 79 e79))
    exact lt_of_lt_of_le (by decide : 6 < 104) h4
  have hckP : checkPrefix e11 e23 e31 e79 = true := by
    have hall := all_prefixes_ok
    simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hall
    exact hall e11 (eq_1_6 he11 he11_le) e23 (eq_1_5 he23 he23_le) e31 (eq_1_4 he31 he31_le) e79 (eq_1_3 he79 he79_le)
  unfold checkPrefix at hckP
  change (if LIMIT ≤ B * 83 * 89 * 97 * 101 then true
    else if 2 * B ≤ sB then true
    else if badMod sB = true then true
    else if (sB % 3 == 0) = true then checkB B sB
    else false) = true at hckP
  simp only [hnot_lim, hnot_def, hnbB, Bool.false_eq_true, ↓reduceIte] at hckP
  by_cases h3s : (sB % 3 == 0) = true
  · simp only [h3s, ↓reduceIte] at hckP
    have h3s_dvd : 3 ∣ sB := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3s)
    have h3n : 3 ∣ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := dvd_trans (by decide : 3 ∣ 9) hdn.d9
    have h3d : 3 ∣ Δ := dvd_delta_of_dvd hDelta h3n
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3s_dvd _) _) _) _)
    have hΔ6 : Δ = 6 := by
      rcases hΔ with rfl | rfl
      · exact absurd h3d (by decide)
      · rfl
    subst hΔ6
    exact checkB_sound hckP hp1_83 hp1_p hp1_odd ha1 ha1_le hp12 hp2_89 hp2_p hp2_odd ha2 ha2_le
      hp23 hp3_97 hp3_p hp3_odd ha3 ha3_le hp34 hp4_p ha4 ha4_le hB_pos hsB_gt6 hn_lt hM1_def hM2_def hM3_def hM3p4_def
      hdB hDelta
  · simp only [h3s] at hckP; cases hckP

/- ### Part 4: Extracting proper-divisor deficiencies and assembling `h1_proof` -/

private lemma extract_defs {e11 e23 e31 e79 p1 a1 p2 a2 p3 a3 p4 a4 : ℕ}
    (hp1_83 : 83 ≤ p1) (hp1_p : p1.Prime) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_p : p2.Prime) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_p : p3.Prime) (ha3 : 1 ≤ a3)
    (hp34 : p3 + 2 ≤ p4) (hp4_p : p4.Prime) (ha4 : 1 ≤ a4)
    (hPrim : ∀ d ∈ (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4).properDivisors, d.Deficient) :
    (104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 <
      2 * (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79)) ∧
    (104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 * sigmaPE p1 a1 <
      2 * (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1)) ∧
    (104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2)) ∧
    (104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) ∧
    (2 ≤ a4 → 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) <
      2 * (63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4)) := by
  set B := 63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79
  set sB := 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79
  set n := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  have hB_pos : 0 < B := by positivity
  have hp1_gt1 : 2 ≤ p1 ^ a1 := le_trans (by omega : 2 ≤ p1) (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2_gt1 : 2 ≤ p2 ^ a2 := le_trans (by omega : 2 ≤ p2) (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3_gt1 : 2 ≤ p3 ^ a3 := le_trans (by omega : 2 ≤ p3) (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4_gt1 : 2 ≤ p4 ^ a4 := le_trans (by omega : 2 ≤ p4) (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  have def_of_list : ∀ (l : List (ℕ × ℕ)),
      (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
      (l.map fun x => x.1 ^ x.2).prod ∣ n →
      (l.map fun x => x.1 ^ x.2).prod < n →
      (l.map fun x => sigmaPE x.1 x.2).prod < 2 * (l.map fun x => x.1 ^ x.2).prod := by
    intro l hpr hpw hdvd hlt
    set d := (l.map fun x => x.1 ^ x.2).prod
    have hdef : d.Deficient := hPrim d (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
    rw [Nat.Deficient] at hdef
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | hpos
      · have : 0 < n := by positivity
        rw [h0] at hdvd; exact absurd (zero_dvd_iff.mp hdvd) (by omega)
      · exact hpos
    have hsum := sum_divisors_eq_prod_sigmaPE l hpr hpw
    have hadd : ∑ x ∈ d.divisors, x = (∑ x ∈ d.properDivisors, x) + d := by
      rw [← Nat.insert_self_properDivisors hd_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
      exact Nat.add_comm _ _
    have hlt2 : (∑ x ∈ d.properDivisors, x) + d < 2 * d := by
      rw [two_mul]; exact Nat.add_lt_add_right hdef d
    rw [← hsum, hadd]; exact hlt2
  have h104 : sigmaPE 3 2 * sigmaPE 7 1 = 104 := by decide
  have h63 : 3 ^ 2 * 7 ^ 1 = 63 := by decide
  have hprB : ∀ x ∈ [(3, 2), (7, 1), (11, e11), (23, e23), (31, e31), (79, e79)], x.1.Prime := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hpwB : [(3, 2), (7, 1), (11, e11), (23, e23), (31, e31), (79, e79)].Pairwise (fun x y => x.1 < y.1) := by
    simp
  have hB_def : sB < 2 * B := by
    have h := def_of_list [(3, 2), (7, 1), (11, e11), (23, e23), (31, e31), (79, e79)] hprB hpwB
      ⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by dsimp only [n, B]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring⟩
      (by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have heq : 3 ^ 2 * (7 ^ 1 * (11 ^ e11 * (23 ^ e23 * (31 ^ e31 * 79 ^ e79)))) = B := by dsimp only [B]; ring
        rw [heq]
        have htail : 1 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
          have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_gt1 hp2_gt1) hp3_gt1) hp4_gt1
          omega
        calc B < B * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := lt_mul_of_one_lt_right hB_pos htail
          _ = n := by dsimp only [n]; ring)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    have hs : sigmaPE 3 2 * (sigmaPE 7 1 * (sigmaPE 11 e11 * (sigmaPE 23 e23 * (sigmaPE 31 e31 * sigmaPE 79 e79)))) = sB := by
      dsimp only [sB]; rw [← h104]; ring
    have hb : 3 ^ 2 * (7 ^ 1 * (11 ^ e11 * (23 ^ e23 * (31 ^ e31 * 79 ^ e79)))) = B := by dsimp only [B]; ring
    rwa [hs, hb] at h
  have hM1_def : sB * sigmaPE p1 a1 < 2 * (B * p1 ^ a1) := by
    have hpr : ∀ x ∈ [(3, 2), (7, 1), (11, e11), (23, e23), (31, e31), (79, e79), (p1, a1)], x.1.Prime := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact hp1_p
    have hpw : [(3, 2), (7, 1), (11, e11), (23, e23), (31, e31), (79, e79), (p1, a1)].Pairwise (fun x y => x.1 < y.1) := by
      simp; omega
    have h := def_of_list [(3, 2), (7, 1), (11, e11), (23, e23), (31, e31), (79, e79), (p1, a1)] hpr hpw
      ⟨p2 ^ a2 * p3 ^ a3 * p4 ^ a4, by dsimp only [n, B]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring⟩
      (by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have heq : 3 ^ 2 * (7 ^ 1 * (11 ^ e11 * (23 ^ e23 * (31 ^ e31 * (79 ^ e79 * p1 ^ a1))))) = B * p1 ^ a1 := by dsimp only [B]; ring
        rw [heq]
        have hpos : 0 < B * p1 ^ a1 := Nat.mul_pos hB_pos (by omega)
        have htail : 1 < p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
          have := Nat.mul_le_mul (Nat.mul_le_mul hp2_gt1 hp3_gt1) hp4_gt1
          omega
        calc B * p1 ^ a1 < (B * p1 ^ a1) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := lt_mul_of_one_lt_right hpos htail
          _ = n := by dsimp only [n]; ring)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    have hs : sigmaPE 3 2 * (sigmaPE 7 1 * (sigmaPE 11 e11 * (sigmaPE 23 e23 * (sigmaPE 31 e31 * (sigmaPE 79 e79 * sigmaPE p1 a1))))) =
        sB * sigmaPE p1 a1 := by dsimp only [sB]; rw [← h104]; ring
    have hb : 3 ^ 2 * (7 ^ 1 * (11 ^ e11 * (23 ^ e23 * (31 ^ e31 * (79 ^ e79 * p1 ^ a1))))) = B * p1 ^ a1 := by dsimp only [B]; ring
    rwa [hs, hb] at h
  have hM2_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (B * p1 ^ a1 * p2 ^ a2) := by
    have hpr : ∀ x ∈ [(3, 2), (7, 1), (11, e11), (23, e23), (31, e31), (79, e79), (p1, a1), (p2, a2)], x.1.Prime := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact hp1_p
      · exact hp2_p
    have hpw : [(3, 2), (7, 1), (11, e11), (23, e23), (31, e31), (79, e79), (p1, a1), (p2, a2)].Pairwise (fun x y => x.1 < y.1) := by
      simp; omega
    have h := def_of_list [(3, 2), (7, 1), (11, e11), (23, e23), (31, e31), (79, e79), (p1, a1), (p2, a2)] hpr hpw
      ⟨p3 ^ a3 * p4 ^ a4, by dsimp only [n, B]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring⟩
      (by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have heq : 3 ^ 2 * (7 ^ 1 * (11 ^ e11 * (23 ^ e23 * (31 ^ e31 * (79 ^ e79 * (p1 ^ a1 * p2 ^ a2)))))) = B * p1 ^ a1 * p2 ^ a2 := by dsimp only [B]; ring
        rw [heq]
        have hpos : 0 < B * p1 ^ a1 * p2 ^ a2 := Nat.mul_pos (Nat.mul_pos hB_pos (by omega)) (by omega)
        have htail : 1 < p3 ^ a3 * p4 ^ a4 := by
          have := Nat.mul_le_mul hp3_gt1 hp4_gt1
          omega
        calc B * p1 ^ a1 * p2 ^ a2 < (B * p1 ^ a1 * p2 ^ a2) * (p3 ^ a3 * p4 ^ a4) := lt_mul_of_one_lt_right hpos htail
          _ = n := by dsimp only [n]; ring)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    have hs : sigmaPE 3 2 * (sigmaPE 7 1 * (sigmaPE 11 e11 * (sigmaPE 23 e23 * (sigmaPE 31 e31 * (sigmaPE 79 e79 * (sigmaPE p1 a1 * sigmaPE p2 a2)))))) =
        sB * sigmaPE p1 a1 * sigmaPE p2 a2 := by dsimp only [sB]; rw [← h104]; ring
    have hb : 3 ^ 2 * (7 ^ 1 * (11 ^ e11 * (23 ^ e23 * (31 ^ e31 * (79 ^ e79 * (p1 ^ a1 * p2 ^ a2)))))) = B * p1 ^ a1 * p2 ^ a2 := by dsimp only [B]; ring
    rwa [hs, hb] at h
  have hM3_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    have hpr : ∀ x ∈ [(3, 2), (7, 1), (11, e11), (23, e23), (31, e31), (79, e79), (p1, a1), (p2, a2), (p3, a3)], x.1.Prime := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact hp1_p
      · exact hp2_p
      · exact hp3_p
    have hpw : [(3, 2), (7, 1), (11, e11), (23, e23), (31, e31), (79, e79), (p1, a1), (p2, a2), (p3, a3)].Pairwise (fun x y => x.1 < y.1) := by
      simp; omega
    have h := def_of_list [(3, 2), (7, 1), (11, e11), (23, e23), (31, e31), (79, e79), (p1, a1), (p2, a2), (p3, a3)] hpr hpw
      ⟨p4 ^ a4, by dsimp only [n, B]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring⟩
      (by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have heq : 3 ^ 2 * (7 ^ 1 * (11 ^ e11 * (23 ^ e23 * (31 ^ e31 * (79 ^ e79 * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3))))))) = B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by dsimp only [B]; ring
        rw [heq]
        have hpos : 0 < B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hB_pos (by omega)) (by omega)) (by omega)
        exact lt_mul_of_one_lt_right hpos (by omega : 1 < p4 ^ a4))
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    have hs : sigmaPE 3 2 * (sigmaPE 7 1 * (sigmaPE 11 e11 * (sigmaPE 23 e23 * (sigmaPE 31 e31 * (sigmaPE 79 e79 * (sigmaPE p1 a1 * (sigmaPE p2 a2 * sigmaPE p3 a3))))))) =
        sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by dsimp only [sB]; rw [← h104]; ring
    have hb : 3 ^ 2 * (7 ^ 1 * (11 ^ e11 * (23 ^ e23 * (31 ^ e31 * (79 ^ e79 * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3))))))) = B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by dsimp only [B]; ring
    rwa [hs, hb] at h
  have hM3p4_def : 2 ≤ a4 → sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) <
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4) := by
    intro ha4_2
    have hpr : ∀ x ∈ [(3, 2), (7, 1), (11, e11), (23, e23), (31, e31), (79, e79), (p1, a1), (p2, a2), (p3, a3), (p4, 1)], x.1.Prime := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact hp1_p
      · exact hp2_p
      · exact hp3_p
      · exact hp4_p
    have hpw : [(3, 2), (7, 1), (11, e11), (23, e23), (31, e31), (79, e79), (p1, a1), (p2, a2), (p3, a3), (p4, 1)].Pairwise (fun x y => x.1 < y.1) := by
      simp; omega
    have hpow_split : p4 ^ a4 = p4 * p4 ^ (a4 - 1) := by
      rw [← pow_succ', show a4 - 1 + 1 = a4 by omega]
    have hp4_rem_gt1 : 1 < p4 ^ (a4 - 1) := by
      have : p4 ≤ p4 ^ (a4 - 1) := by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) (by omega : 1 ≤ a4 - 1)
      omega
    have h := def_of_list [(3, 2), (7, 1), (11, e11), (23, e23), (31, e31), (79, e79), (p1, a1), (p2, a2), (p3, a3), (p4, 1)] hpr hpw
      ⟨p4 ^ (a4 - 1), by dsimp only [n, B]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]; rw [hpow_split]; ring⟩
      (by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]
        have heq : 3 ^ 2 * (7 * (11 ^ e11 * (23 ^ e23 * (31 ^ e31 * (79 ^ e79 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4)))))))) =
            B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 := by dsimp only [B]; ring
        rw [heq]
        have hpos : 0 < B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hB_pos (by omega)) (by omega)) (by omega)) (by omega)
        calc B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4
            < (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4) * p4 ^ (a4 - 1) := lt_mul_of_one_lt_right hpos hp4_rem_gt1
          _ = n := by dsimp only [n]; rw [hpow_split]; ring)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one, sigmaPE_one] at h
    have h104' : sigmaPE 3 2 * (1 + 7) = 104 := by decide
    have hs : sigmaPE 3 2 * ((1 + 7) * (sigmaPE 11 e11 * (sigmaPE 23 e23 * (sigmaPE 31 e31 * (sigmaPE 79 e79 *
        (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * (1 + p4))))))))) =
        sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * (p4 + 1) := by dsimp only [sB]; rw [← h104']; ring
    have hb : 3 ^ 2 * (7 * (11 ^ e11 * (23 ^ e23 * (31 ^ e31 * (79 ^ e79 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4)))))))) =
        B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 := by dsimp only [B]; ring
    rwa [hs, hb] at h
  exact ⟨hB_def, hM1_def, hM2_def, hM3_def, hM3p4_def⟩

private theorem h1_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨hAllPr, hAllPw⟩
  dsimp only
  intro hn_lt hWeird hPrim
  -- Unpack xs (6 prefix slots)
  rcases hxs with _ | ⟨hs3, hxs⟩
  rcases hxs with _ | ⟨hs7, hxs⟩
  rcases hxs with _ | ⟨hs11, hxs⟩
  rcases hxs with _ | ⟨hs23, hxs⟩
  rcases hxs with _ | ⟨hs31, hxs⟩
  rcases hxs with _ | ⟨hs79, hxs⟩
  cases hxs
  rename_i x3 x7 x11 x23 x31 x79
  rcases x3 with ⟨p3_, e3⟩; rcases x7 with ⟨p7_, e7⟩; rcases x11 with ⟨p11_, e11⟩
  rcases x23 with ⟨p23_, e23⟩; rcases x31 with ⟨p31_, e31⟩; rcases x79 with ⟨p79_, e79⟩
  rcases hs3 with ⟨_, rfl, _, he3_eq⟩; have he3 : e3 = 2 := (he3_eq rfl).symm; subst he3
  rcases hs7 with ⟨_, rfl, _, he7_eq⟩; have he7 : e7 = 1 := (he7_eq rfl).symm; subst he7
  rcases hs11 with ⟨_, rfl, he11, _⟩
  rcases hs23 with ⟨_, rfl, he23, _⟩
  rcases hs31 with ⟨_, rfl, he31, _⟩
  rcases hs79 with ⟨_, rfl, he79, _⟩
  -- Unpack ys (4 tail primes)
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | _⟩⟩⟩⟩ <;> simp at hys_len
  rcases y1 with ⟨p1, a1⟩; rcases y2 with ⟨p2, a2⟩; rcases y3 with ⟨p3, a3⟩; rcases y4 with ⟨p4, a4⟩
  simp only [List.foldr] at hys_fold
  rcases hys_fold with ⟨hp1_81, _, hp1_p, hp1_odd, ha1,
    hp12, _, hp2_p, hp2_odd, ha2,
    hp23, _, hp3_p, hp3_odd, ha3,
    hp34, _, hp4_p, hp4_odd, ha4, _⟩
  have hp1_83 : 83 ≤ p1 := prime_ge_83 hp1_81 hp1_p hp1_odd
  have hp2_89 : 89 ≤ p2 := prime_ge_89 (by omega) hp2_p hp2_odd
  have hp3_97 : 97 ≤ p3 := prime_ge_97 (by omega) hp3_p hp3_odd
  have hp4_101 : 101 ≤ p4 := prime_ge_101 (by omega) hp4_p hp4_odd
  -- Normalize n and ∑ d ∈ n.divisors, d
  set L : List (ℕ × ℕ) := [(3, 2), (7, 1), (11, e11), (23, e23), (31, e31), (79, e79), (p1, a1), (p2, a2), (p3, a3), (p4, a4)]
  have hn_eq : (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod =
      63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by
    dsimp only [L]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
  set n := 63 * 11 ^ e11 * 23 ^ e23 * 31 ^ e31 * 79 ^ e79 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
  change (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod < LIMIT at hn_lt
  change Nat.Weird (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod at hWeird
  change ∀ d ∈ Nat.properDivisors (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod, Nat.Deficient d at hPrim
  rw [hn_eq] at hn_lt hWeird hPrim
  have hsum_eq : ∑ d ∈ n.divisors, d =
      104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by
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
  have hΔ_pos : 0 < Δ := by omega
  -- Case 1: Δ ≥ 50 → Pseudoperfect via certified [50, S - 50] lifting
  by_cases h50 : 50 ≤ Δ
  · exact hNotPP (close_ge50 he11 he23 he31 he79 hp1_83 hp1_p hp1_odd ha1 hp12 hp2_89 hp2_p ha2
      hp23 hp3_97 hp3_p ha3 hp34 hp4_101 hp4_p ha4 hn_lt hsum_eq hDelta hΔ_pos h50)
  -- Case 2: 7 ≤ Δ ≤ 49 → Pseudoperfect directly from 15939 ∣ n seed [7, 14006]
  by_cases h7 : 7 ≤ Δ
  · exact hNotPP (close_7_49 he11 he23 hp1_83 hp2_89 hp3_97 hp4_101 hDelta h7 (by omega))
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
    have h31 : Odd (31 ^ e31) := Odd.pow ⟨15, by norm_num⟩
    have h79 : Odd (79 ^ e79) := Odd.pow ⟨39, by norm_num⟩
    exact (((((((h63.mul h11).mul h23).mul h31).mul h79).mul (hp1_odd.pow)).mul (hp2_odd.pow)).mul (hp3_odd.pow)).mul (hp4_odd.pow)
  have hΔ_mod4 : Δ % 4 = 2 := by
    rcases h4_sig with ⟨q, hq⟩
    rcases hn_odd with ⟨m, hm⟩
    omega
  have hΔ_26 : Δ = 2 ∨ Δ = 6 := by omega
  obtain ⟨hB_def, hM1_def, hM2_def, hM3_def, hM3p4_def⟩ :=
    extract_defs hp1_83 hp1_p ha1 hp12 hp2_p ha2 hp23 hp3_p ha3 hp34 hp4_p ha4 hPrim
  have hDelta' : 104 * sigmaPE 11 e11 * sigmaPE 23 e23 * sigmaPE 31 e31 * sigmaPE 79 e79 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 = 2 * n + Δ := by
    rw [← hsum_eq]; exact hDelta
  exact close_bad_delta he11 he23 he31 he79 hp1_83 hp1_p hp1_odd ha1 hp12 hp2_89 hp2_p hp2_odd ha2
    hp23 hp3_97 hp3_p hp3_odd ha3 hp34 hp4_101 hp4_p ha4 hn_lt hB_def hM1_def hM2_def hM3_def hM3p4_def hDelta' hΔ_26

end Erdos470Cutoff81H1

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := Erdos470Cutoff81H1.h1_proof
