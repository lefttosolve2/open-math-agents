import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1

/-!
# Erdős Problem #470 (`odd_weird_10_pow_21`) — Cutoff-129 `H2` Closure

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2`:
`closes [(3, 3, true), (7, 1, true), (17, 2, true), (19, 1, false), (31, 1, false)] 129 5 (10 ^ 21)`.

## Attribution
- Erdős Problem #470 (odd weird numbers).
- Wenjie Fang, *Odd weird numbers up to 10^21* (2022, arXiv:2207.12906).
- Defining upstream reduction (`main 9af6d390e337`, blob `2fae543aa76024c0697248201f0371750616e62a`).
- Adapts certified `[24, 43595]` interval-seed lifting (`subsetSumIvs`, `cover_mul_prime_pow_sym`),
  small-divisor exclusion lists, and `9, 7, 17, 19, 31 ∣ n` modular excess pruning from earlier
  accepted Erdős #470 proofs (cutoff-61 / cutoff-81 / cutoff-83 / cutoff-91 / cutoff-295).
-/

namespace Erdos470Cutoff129H2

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

private lemma abund_lo_strict2 {M sM p4 a4 p5 a5 lo : ℕ}
    (hlo : 2 ≤ lo) (hp4 : lo ≤ p4) (h45 : p4 + 2 ≤ p5)
    (_hM_pos : 0 < M)
    (hAb : 2 * (M * p4 ^ a4 * p5 ^ a5) < sM * sigmaPE p4 a4 * sigmaPE p5 a5) :
    2 * M * (lo - 1) * (lo + 1) < sM * lo * (lo + 2) := by
  have hp5 : lo + 2 ≤ p5 := by omega
  have h4 := sigmaPE_ratio_le (p := p4) hlo hp4 a4
  have h5 := sigmaPE_ratio_le (p := p5) (lo := lo + 2) (by omega) hp5 a5
  have h5' : sigmaPE p5 a5 * (lo + 1) < p5 ^ a5 * (lo + 2) := by
    have : lo + 2 - 1 = lo + 1 := by omega
    rwa [this] at h5
  have hsM_pos : 0 < sM := by
    rcases Nat.eq_zero_or_pos sM with rfl | h
    · simp at hAb
    · exact h
  have hmul : sM * sigmaPE p4 a4 * sigmaPE p5 a5 * (lo - 1) * (lo + 1) <
      sM * lo * (lo + 2) * (p4 ^ a4 * p5 ^ a5) := by
    have ha := Nat.mul_lt_mul'' h4 h5'
    have hb := Nat.mul_lt_mul_of_pos_left ha hsM_pos
    calc sM * sigmaPE p4 a4 * sigmaPE p5 a5 * (lo - 1) * (lo + 1)
        = sM * (sigmaPE p4 a4 * (lo - 1) * (sigmaPE p5 a5 * (lo + 1))) := by ring
      _ < sM * (p4 ^ a4 * lo * (p5 ^ a5 * (lo + 2))) := hb
      _ = sM * lo * (lo + 2) * (p4 ^ a4 * p5 ^ a5) := by ring
  have hlo1 : 0 < (lo - 1) * (lo + 1) := Nat.mul_pos (by omega) (by omega)
  have hL : 2 * M * (lo - 1) * (lo + 1) * (p4 ^ a4 * p5 ^ a5) <
      sM * sigmaPE p4 a4 * sigmaPE p5 a5 * (lo - 1) * (lo + 1) := by
    have h1 := Nat.mul_lt_mul_of_pos_right hAb hlo1
    calc 2 * M * (lo - 1) * (lo + 1) * (p4 ^ a4 * p5 ^ a5)
        = 2 * (M * p4 ^ a4 * p5 ^ a5) * ((lo - 1) * (lo + 1)) := by ring
      _ < sM * sigmaPE p4 a4 * sigmaPE p5 a5 * ((lo - 1) * (lo + 1)) := h1
      _ = sM * sigmaPE p4 a4 * sigmaPE p5 a5 * (lo - 1) * (lo + 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_trans hL hmul)

private lemma abund_lo_strict3 {M sM p3 a3 p4 a4 p5 a5 lo : ℕ}
    (hlo : 2 ≤ lo) (hp3 : lo ≤ p3) (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5)
    (_hM_pos : 0 < M)
    (hAb : 2 * (M * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) < sM * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) :
    2 * M * (lo - 1) * (lo + 1) * (lo + 3) < sM * lo * (lo + 2) * (lo + 4) := by
  have hp4 : lo + 2 ≤ p4 := by omega
  have hp5 : lo + 4 ≤ p5 := by omega
  have h3 := sigmaPE_ratio_le (p := p3) hlo hp3 a3
  have h4 := sigmaPE_ratio_le (p := p4) (lo := lo + 2) (by omega) hp4 a4
  have h5 := sigmaPE_ratio_le (p := p5) (lo := lo + 4) (by omega) hp5 a5
  have h4' : sigmaPE p4 a4 * (lo + 1) < p4 ^ a4 * (lo + 2) := by
    have : lo + 2 - 1 = lo + 1 := by omega
    rwa [this] at h4
  have h5' : sigmaPE p5 a5 * (lo + 3) < p5 ^ a5 * (lo + 4) := by
    have : lo + 4 - 1 = lo + 3 := by omega
    rwa [this] at h5
  have hsM_pos : 0 < sM := by
    rcases Nat.eq_zero_or_pos sM with rfl | h
    · simp at hAb
    · exact h
  have hmul : sM * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 * (lo - 1) * (lo + 1) * (lo + 3) <
      sM * lo * (lo + 2) * (lo + 4) * (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
    have ha := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h3 h4') h5'
    have hb := Nat.mul_lt_mul_of_pos_left ha hsM_pos
    calc sM * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 * (lo - 1) * (lo + 1) * (lo + 3)
        = sM * (sigmaPE p3 a3 * (lo - 1) * (sigmaPE p4 a4 * (lo + 1)) * (sigmaPE p5 a5 * (lo + 3))) := by ring
      _ < sM * (p3 ^ a3 * lo * (p4 ^ a4 * (lo + 2)) * (p5 ^ a5 * (lo + 4))) := hb
      _ = sM * lo * (lo + 2) * (lo + 4) * (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by ring
  have hlo1 : 0 < (lo - 1) * (lo + 1) * (lo + 3) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hL : 2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) <
      sM * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 * (lo - 1) * (lo + 1) * (lo + 3) := by
    have h1 := Nat.mul_lt_mul_of_pos_right hAb hlo1
    calc 2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
        = 2 * (M * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * ((lo - 1) * (lo + 1) * (lo + 3)) := by ring
      _ < sM * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 * ((lo - 1) * (lo + 1) * (lo + 3)) := h1
      _ = sM * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 * (lo - 1) * (lo + 1) * (lo + 3) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_trans hL hmul)

private lemma abund_lo_strict4 {M sM p2 a2 p3 a3 p4 a4 p5 a5 lo : ℕ}
    (hlo : 2 ≤ lo) (hp2 : lo ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5)
    (_hM_pos : 0 < M)
    (hAb : 2 * (M * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) <
      sM * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) :
    2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) < sM * lo * (lo + 2) * (lo + 4) * (lo + 6) := by
  have hp3 : lo + 2 ≤ p3 := by omega
  have hp4 : lo + 4 ≤ p4 := by omega
  have hp5 : lo + 6 ≤ p5 := by omega
  have h2 := sigmaPE_ratio_le (p := p2) hlo hp2 a2
  have h3 := sigmaPE_ratio_le (p := p3) (lo := lo + 2) (by omega) hp3 a3
  have h4 := sigmaPE_ratio_le (p := p4) (lo := lo + 4) (by omega) hp4 a4
  have h5 := sigmaPE_ratio_le (p := p5) (lo := lo + 6) (by omega) hp5 a5
  have h3' : sigmaPE p3 a3 * (lo + 1) < p3 ^ a3 * (lo + 2) := by
    have : lo + 2 - 1 = lo + 1 := by omega
    rwa [this] at h3
  have h4' : sigmaPE p4 a4 * (lo + 3) < p4 ^ a4 * (lo + 4) := by
    have : lo + 4 - 1 = lo + 3 := by omega
    rwa [this] at h4
  have h5' : sigmaPE p5 a5 * (lo + 5) < p5 ^ a5 * (lo + 6) := by
    have : lo + 6 - 1 = lo + 5 := by omega
    rwa [this] at h5
  have hsM_pos : 0 < sM := by
    rcases Nat.eq_zero_or_pos sM with rfl | h
    · simp at hAb
    · exact h
  have hmul : sM * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 *
      (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) <
      sM * lo * (lo + 2) * (lo + 4) * (lo + 6) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
    have ha := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h2 h3') h4') h5'
    have hb := Nat.mul_lt_mul_of_pos_left ha hsM_pos
    calc sM * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 *
          (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5)
        = sM * (sigmaPE p2 a2 * (lo - 1) * (sigmaPE p3 a3 * (lo + 1)) *
          (sigmaPE p4 a4 * (lo + 3)) * (sigmaPE p5 a5 * (lo + 5))) := by ring
      _ < sM * (p2 ^ a2 * lo * (p3 ^ a3 * (lo + 2)) * (p4 ^ a4 * (lo + 4)) * (p5 ^ a5 * (lo + 6))) := hb
      _ = sM * lo * (lo + 2) * (lo + 4) * (lo + 6) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by ring
  have hlo1 : 0 < (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hL : 2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) <
      sM * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 *
      (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) := by
    have h1 := Nat.mul_lt_mul_of_pos_right hAb hlo1
    calc 2 * M * (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
        = 2 * (M * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) * ((lo - 1) * (lo + 1) * (lo + 3) * (lo + 5)) := by ring
      _ < sM * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 *
          ((lo - 1) * (lo + 1) * (lo + 3) * (lo + 5)) := h1
      _ = sM * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 *
          (lo - 1) * (lo + 1) * (lo + 3) * (lo + 5) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_trans hL hmul)

private lemma abund_lo_strict5 {M sM p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 lo : ℕ}
    (hlo : 2 ≤ lo) (hp1 : lo ≤ p1) (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5)
    (_hM_pos : 0 < M)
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

private lemma sigma_B_lt (e19 e31 : ℕ) :
    1474767 * (98240 * sigmaPE 19 e19 * sigmaPE 31 e31) <
      2893168 * (54621 * 19 ^ e19 * 31 ^ e31) := by
  have h19 : sigmaPE 19 e19 * 18 < 19 ^ e19 * 19 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 19) (by omega) e19
  have h31 : sigmaPE 31 e31 * 30 < 31 ^ e31 * 31 := by
    simpa [pow_succ] using sigmaPE_mul_pred_lt (p := 31) (by omega) e31
  have hprod := Nat.mul_lt_mul'' h19 h31
  have hscale := Nat.mul_lt_mul_of_pos_left hprod (by omega : 0 < 98240 * 54621)
  have hL : 20 * (1474767 * (98240 * sigmaPE 19 e19 * sigmaPE 31 e31)) =
      98240 * 54621 * (sigmaPE 19 e19 * 18 * (sigmaPE 31 e31 * 30)) := by ring
  have hR : 20 * (2893168 * (54621 * 19 ^ e19 * 31 ^ e31)) =
      98240 * 54621 * (19 ^ e19 * 19 * (31 ^ e31 * 31)) := by ring
  rw [← hL, ← hR] at hscale
  exact Nat.lt_of_mul_lt_mul_left hscale

private lemma sigma_n_lt_21_10 {e19 e31 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (hp1 : 131 ≤ p1) (hp2 : 137 ≤ p2) (hp3 : 139 ≤ p3) (hp4 : 149 ≤ p4) (hp5 : 151 ≤ p5) :
    10 * (98240 * sigmaPE 19 e19 * sigmaPE 31 e31 *
          sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) <
      21 * (54621 * 19 ^ e19 * 31 ^ e31 *
          p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by
  have hB := sigma_B_lt e19 e31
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
  have hconst : 10 * (2893168 * 131 * 137 * 139 * 149 * 151) ≤
      21 * (1474767 * 130 * 136 * 138 * 148 * 150) := by decide
  set B := 54621 * 19 ^ e19 * 31 ^ e31
  set sB := 98240 * sigmaPE 19 e19 * sigmaPE 31 e31
  set N := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  set sN := sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5
  have hA : (1474767 * 130 * 136 * 138 * 148 * 150) * (10 * sN) <
      (2893168 * 131 * 137 * 139 * 149 * 151) * (10 * N) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hprod (by omega : 0 < 10)
    calc (1474767 * 130 * 136 * 138 * 148 * 150) * (10 * sN)
        = 10 * (1474767 * sB * (sigmaPE p1 a1 * 130) * (sigmaPE p2 a2 * 136) *
            (sigmaPE p3 a3 * 138) * (sigmaPE p4 a4 * 148) * (sigmaPE p5 a5 * 150)) := by ring
      _ < 10 * (2893168 * B * (p1 ^ a1 * 131) * (p2 ^ a2 * 137) *
            (p3 ^ a3 * 139) * (p4 ^ a4 * 149) * (p5 ^ a5 * 151)) := hmul
      _ = (2893168 * 131 * 137 * 139 * 149 * 151) * (10 * N) := by ring
  have hB' : (2893168 * 131 * 137 * 139 * 149 * 151) * (10 * N) ≤
      (1474767 * 130 * 136 * 138 * 148 * 150) * (21 * N) := by
    have := Nat.mul_le_mul_right N hconst
    calc (2893168 * 131 * 137 * 139 * 149 * 151) * (10 * N)
        = (10 * (2893168 * 131 * 137 * 139 * 149 * 151)) * N := by ring
      _ ≤ (21 * (1474767 * 130 * 136 * 138 * 148 * 150)) * N := this
      _ = (1474767 * 130 * 136 * 138 * 148 * 150) * (21 * N) := by ring
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hA hB')

private lemma p1_le_255 {e19 e31 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (hp1_odd : Odd p1) (h12 : p1 + 2 ≤ p2) (h23 : p2 + 2 ≤ p3) (h34 : p3 + 2 ≤ p4) (h45 : p4 + 2 ≤ p5)
    (hAb : 2 * (54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) <
      98240 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5) :
    p1 ≤ 255 := by
  by_contra hgt
  rcases hp1_odd with ⟨m, hm⟩
  have hp1 : 257 ≤ p1 := by omega
  set B := 54621 * 19 ^ e19 * 31 ^ e31
  set sB := 98240 * sigmaPE 19 e19 * sigmaPE 31 e31
  have hB_pos : 0 < B := by positivity
  have hstr := abund_lo_strict5 (lo := 257) (by omega) hp1 h12 h23 h34 h45 hB_pos hAb
  simp only [Nat.reduceSub, Nat.reduceAdd] at hstr
  have hB_lt := sigma_B_lt e19 e31
  have h1 : 1474767 * (2 * B * 256 * 258 * 260 * 262 * 264) <
      1474767 * (sB * 257 * 259 * 261 * 263 * 265) :=
    Nat.mul_lt_mul_of_pos_left hstr (by omega)
  have h2 : 1474767 * (sB * 257 * 259 * 261 * 263 * 265) <
      2893168 * B * (257 * 259 * 261 * 263 * 265) := by
    have := Nat.mul_lt_mul_of_pos_right hB_lt (by omega : 0 < 257 * 259 * 261 * 263 * 265)
    calc 1474767 * (sB * 257 * 259 * 261 * 263 * 265)
        = 1474767 * sB * (257 * 259 * 261 * 263 * 265) := by ring
      _ < 2893168 * B * (257 * 259 * 261 * 263 * 265) := this
  have h3 : 2893168 * (257 * 259 * 261 * 263 * 265) ≤
      1474767 * (2 * 256 * 258 * 260 * 262 * 264) := by decide
  have h4 : 2893168 * B * (257 * 259 * 261 * 263 * 265) ≤
      1474767 * (2 * B * 256 * 258 * 260 * 262 * 264) := by
    have := Nat.mul_le_mul_left B h3
    calc 2893168 * B * (257 * 259 * 261 * 263 * 265)
        = B * (2893168 * (257 * 259 * 261 * 263 * 265)) := by ring
      _ ≤ B * (1474767 * (2 * 256 * 258 * 260 * 262 * 264)) := this
      _ = 1474767 * (2 * B * 256 * 258 * 260 * 262 * 264) := by ring
  exact not_lt_of_ge h4 (lt_trans h1 h2)

/- ### Part 2: Certified `[24, 43595]` seed (`54,621 = 27·7·17²`) and symmetric lifting -/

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
[18207, 7803, 6069, 3213, 2601, 2023, 1071, 867, 459, 357, 289, 189,
  153, 119, 63, 51, 27, 21, 17, 9, 7, 3, 1]

private lemma seed_base_ok : checkSeed 54621 43619 24 43595 divsBase = true := by decide +kernel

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

private lemma close_ge24 {e19 e31 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 Δ : ℕ}
    (he19 : 1 ≤ e19) (he31 : 1 ≤ e31)
    (hp1_131 : 131 ≤ p1) (hp1_p : p1.Prime) (hp1_odd : Odd p1) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_137 : 137 ≤ p2) (hp2_p : p2.Prime) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_139 : 139 ≤ p3) (hp3_p : p3.Prime) (ha3 : 1 ≤ a3)
    (hp34 : p3 + 2 ≤ p4) (hp4_149 : 149 ≤ p4) (hp4_p : p4.Prime) (ha4 : 1 ≤ a4)
    (hp45 : p4 + 2 ≤ p5) (hp5_151 : 151 ≤ p5) (hp5_p : p5.Prime) (ha5 : 1 ≤ a5)
    (hn_lt : 54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < LIMIT)
    (hsum_eq : ∑ d ∈ (54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      98240 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5)
    (hDelta : ∑ d ∈ (54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).divisors, d =
      2 * (54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ)
    (_hΔ_pos : 0 < Δ) (hΔ_ge : 24 ≤ Δ) :
    (54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).Pseudoperfect := by
  set B := 54621 * 19 ^ e19 * 31 ^ e31
  set n := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have hn_pos : 0 < n := by positivity
  -- Step 1: 10 * Δ < n
  have h10Δ : 10 * Δ < n := by
    have h21 := sigma_n_lt_21_10 (e19 := e19) (e31 := e31)
      (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5) hp1_131 hp2_137 hp3_139 hp4_149 hp5_151
    rw [← hsum_eq, hDelta] at h21
    dsimp only [n, B] at h21 ⊢
    omega
  -- Step 2: Unconditional upper bounds on p1, p2, p3, p4
  have hAb : 2 * n < 98240 * sigmaPE 19 e19 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
    rw [← hsum_eq, hDelta]; dsimp only [n, B]; omega
  have hp1_le : p1 ≤ 255 := p1_le_255 hp1_odd hp12 hp23 hp34 hp45 hAb
  have h19g : 19 ≤ 19 ^ e19 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 19) he19
  have h31g : 31 ≤ 31 ^ e31 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 31) he31
  have hB_ge : 32171769 ≤ B :=
    le_trans (by decide : 32171769 ≤ 54621 * 19 * 31)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 54621 h19g) h31g)
  have hp1g : 131 ≤ p1 ^ a1 := le_trans hp1_131 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2g : 137 ≤ p2 ^ a2 := le_trans hp2_137 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3g : 139 ≤ p3 ^ a3 := le_trans hp3_139 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4g : 149 ≤ p4 ^ a4 := le_trans hp4_149 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  have hp5g : 151 ≤ p5 ^ a5 := le_trans hp5_151 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5)
  have hp2a : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2
  have hp3a : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3
  have hp4a : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4
  have hp5a : p5 ≤ p5 ^ a5 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5
  have hp2_le : p2 ≤ 697 := by
    by_contra hgt
    have h2 : 698 ≤ p2 ^ a2 := le_trans (by omega) hp2a
    have h3 : 698 ≤ p3 ^ a3 := le_trans (by omega) hp3a
    have h4 : 698 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 698 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) h2) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 32171769 * 131 * 698 * 698 * 698 * 698) hmul) hn_lt
  have hp3_le : p3 ≤ 1200 := by
    by_contra hgt
    have h3 : 1201 ≤ p3 ^ a3 := le_trans (by omega) hp3a
    have h4 : 1201 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 1201 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) h3) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 32171769 * 131 * 137 * 1201 * 1201 * 1201) hmul) hn_lt
  have hp4_le : p4 ≤ 3529 := by
    by_contra hgt
    have h4 : 3530 ≤ p4 ^ a4 := le_trans (by omega) hp4a
    have h5 : 3530 ≤ p5 ^ a5 := le_trans (by omega) hp5a
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) hp3g) h4) h5
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 32171769 * 131 * 137 * 139 * 3530 * 3530) hmul) hn_lt
  -- Step 3: Lift [24, SA - 24] seed from 54621 across 19^e19, 31^e31, p1^a1..p5^a5
  obtain ⟨h0_dvd, h0_sum, h0_cov⟩ := seed_sound seed_base_ok
  have h0_cov24 : ∀ t, 24 ≤ t → t ≤ (∑ d ∈ divsBase.toFinset, d) - 24 →
      ∃ T ⊆ divsBase.toFinset, ∑ d ∈ T, d = t := fun t ht1 ht2 =>
    h0_cov t ht1 (by rw [h0_sum] at ht2; omega)
  obtain ⟨A19, hA19_dvd, hA19_sum, hA19_cov⟩ :=
    cover_mul_prime_pow_sym (M := 54621) (L := 24) (q := 19) (by omega) (by norm_num) (by decide)
      h0_dvd (by rw [h0_sum]; omega) (by rw [h0_sum]; omega) h0_cov24 e19
  rw [h0_sum] at hA19_sum
  have hSA19_ge : 43619 * 19 ≤ ∑ d ∈ A19, d :=
    le_trans (by rw [mul_comm]; exact Nat.mul_le_mul_right 43619 h19g) hA19_sum
  have hcop31 : Nat.Coprime 31 (54621 * 19 ^ e19) :=
    Nat.Coprime.mul_right (by decide) (Nat.Coprime.pow_right e19 (by decide))
  obtain ⟨AB, hAB_dvd, hAB_sum, hAB_cov⟩ :=
    cover_mul_prime_pow_sym (M := 54621 * 19 ^ e19) (L := 24) (q := 31) (by omega) (by norm_num) hcop31
      hA19_dvd (by omega) (by omega) hA19_cov e31
  have hB_le_2SAB : B ≤ 2 * (∑ d ∈ AB, d) := by
    have hchain : 43619 * 19 ^ e19 * 31 ^ e31 ≤ ∑ d ∈ AB, d := by
      calc 43619 * 19 ^ e19 * 31 ^ e31 = 31 ^ e31 * (19 ^ e19 * 43619) := by ring
        _ ≤ 31 ^ e31 * (∑ d ∈ A19, d) := Nat.mul_le_mul_left _ hA19_sum
        _ ≤ ∑ d ∈ AB, d := hAB_sum
    have h2 : 54621 ≤ 2 * 43619 := by omega
    have hmul := Nat.mul_le_mul_left 2 hchain
    calc B = 54621 * (19 ^ e19 * 31 ^ e31) := by dsimp only [B]; ring
      _ ≤ 2 * 43619 * (19 ^ e19 * 31 ^ e31) := Nat.mul_le_mul_right _ h2
      _ = 2 * (43619 * 19 ^ e19 * 31 ^ e31) := by ring
      _ ≤ 2 * (∑ d ∈ AB, d) := hmul
  have hcopB : ∀ {p : ℕ}, p.Prime → 131 ≤ p → Nat.Coprime p B := by
    intro p hp h131
    have hne : ∀ q : ℕ, q.Prime → q < 131 → Nat.Coprime p q := fun q hq hq131 =>
      (hp.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hd; omega)
    dsimp only [B]
    have h54621 : (54621 : ℕ) = 3 ^ 3 * 7 * 17 ^ 2 := by norm_num
    rw [h54621]
    exact Nat.Coprime.mul_right
      (Nat.Coprime.mul_right
        (Nat.Coprime.mul_right
          (Nat.Coprime.mul_right
            (Nat.Coprime.pow_right 3 (hne 3 (by norm_num) (by omega)))
            (hne 7 (by norm_num) (by omega)))
          (Nat.Coprime.pow_right 2 (hne 17 (by norm_num) (by omega))))
        (Nat.Coprime.pow_right e19 (hne 19 (by norm_num) (by omega))))
      (Nat.Coprime.pow_right e31 (hne 31 (by norm_num) (by omega)))
  obtain ⟨A1, hA1_dvd, hA1_sum, hA1_cov⟩ :=
    cover_mul_prime_pow_sym (M := B) (L := 24) (q := p1) (by omega) hp1_p (hcopB hp1_p hp1_131)
      hAB_dvd (by omega) (by omega) hAB_cov a1
  have hM1_le_2SA1 : B * p1 ^ a1 ≤ 2 * (∑ d ∈ A1, d) := by
    have h1 := Nat.mul_le_mul_left (p1 ^ a1) hB_le_2SAB
    have h2 := Nat.mul_le_mul_left 2 hA1_sum
    calc B * p1 ^ a1 = p1 ^ a1 * B := by ring
      _ ≤ p1 ^ a1 * (2 * (∑ d ∈ AB, d)) := h1
      _ = 2 * (p1 ^ a1 * (∑ d ∈ AB, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A1, d) := h2
  have hM1_ge : 32171769 * 131 ≤ B * p1 ^ a1 := Nat.mul_le_mul hB_ge hp1g
  have hcop2 : Nat.Coprime p2 (B * p1 ^ a1) :=
    Nat.Coprime.mul_right (hcopB hp2_p (by omega))
      (Nat.Coprime.pow_right a1 ((hp2_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp2_p hp1_p).mp hd; omega)))
  obtain ⟨A2, hA2_dvd, hA2_sum, hA2_cov⟩ :=
    cover_mul_prime_pow_sym (M := B * p1 ^ a1) (L := 24) (q := p2) (by omega) hp2_p hcop2
      hA1_dvd (by omega) (by omega) hA1_cov a2
  have hM2_le_2SA2 : B * p1 ^ a1 * p2 ^ a2 ≤ 2 * (∑ d ∈ A2, d) := by
    have h1 := Nat.mul_le_mul_left (p2 ^ a2) hM1_le_2SA1
    have h2 := Nat.mul_le_mul_left 2 hA2_sum
    calc B * p1 ^ a1 * p2 ^ a2 = p2 ^ a2 * (B * p1 ^ a1) := by ring
      _ ≤ p2 ^ a2 * (2 * (∑ d ∈ A1, d)) := h1
      _ = 2 * (p2 ^ a2 * (∑ d ∈ A1, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A2, d) := h2
  have hM2_ge : 32171769 * 131 * 137 ≤ B * p1 ^ a1 * p2 ^ a2 := Nat.mul_le_mul hM1_ge hp2g
  have hcop3 : Nat.Coprime p3 (B * p1 ^ a1 * p2 ^ a2) :=
    Nat.Coprime.mul_right
      (Nat.Coprime.mul_right (hcopB hp3_p (by omega))
        (Nat.Coprime.pow_right a1 ((hp3_p.coprime_iff_not_dvd).mpr (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hp3_p hp1_p).mp hd; omega))))
      (Nat.Coprime.pow_right a2 ((hp3_p.coprime_iff_not_dvd).mpr (fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp hd; omega)))
  obtain ⟨A3, hA3_dvd, hA3_sum, hA3_cov⟩ :=
    cover_mul_prime_pow_sym (M := B * p1 ^ a1 * p2 ^ a2) (L := 24) (q := p3) (by omega) hp3_p hcop3
      hA2_dvd (by omega) (by omega) hA2_cov a3
  have hM3_le_2SA3 : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 ≤ 2 * (∑ d ∈ A3, d) := by
    have h1 := Nat.mul_le_mul_left (p3 ^ a3) hM2_le_2SA2
    have h2 := Nat.mul_le_mul_left 2 hA3_sum
    calc B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 = p3 ^ a3 * (B * p1 ^ a1 * p2 ^ a2) := by ring
      _ ≤ p3 ^ a3 * (2 * (∑ d ∈ A2, d)) := h1
      _ = 2 * (p3 ^ a3 * (∑ d ∈ A2, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A3, d) := h2
  have hM3_ge : 32171769 * 131 * 137 * 139 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_le_mul hM2_ge hp3g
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
    cover_mul_prime_pow_sym (M := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) (L := 24) (q := p4)
      (by omega) hp4_p hcop4 hA3_dvd (by omega) (by omega) hA3_cov a4
  have hM4_le_2SA4 : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 ≤ 2 * (∑ d ∈ A4, d) := by
    have h1 := Nat.mul_le_mul_left (p4 ^ a4) hM3_le_2SA3
    have h2 := Nat.mul_le_mul_left 2 hA4_sum
    calc B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 = p4 ^ a4 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by ring
      _ ≤ p4 ^ a4 * (2 * (∑ d ∈ A3, d)) := h1
      _ = 2 * (p4 ^ a4 * (∑ d ∈ A3, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A4, d) := h2
  have hM4_ge : 32171769 * 131 * 137 * 139 * 149 ≤ B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
    Nat.mul_le_mul hM3_ge hp4g
  have hp5_step : 2 * 24 + p5 * 24 ≤ (∑ d ∈ A4, d) + 1 := by
    set M4 := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4
    have hM4p5 : M4 * p5 < LIMIT := lt_of_le_of_lt (Nat.mul_le_mul_left M4 hp5a) hn_lt
    have h48 : (96 + 48 * p5) * M4 < M4 * M4 := by
      have hsq : 96 * M4 + 48 * LIMIT < M4 * M4 := by
        have hM4_lo : 10 ^ 16 ≤ M4 := le_trans (by decide : 10 ^ 16 ≤ 32171769 * 131 * 137 * 139 * 149) hM4_ge
        have hsq1 : 96 * M4 + 48 * LIMIT ≤ 96 * M4 + (48 * 10 ^ 5) * M4 := by
          have : 48 * LIMIT ≤ (48 * 10 ^ 5) * M4 :=
            le_trans (by decide : 48 * LIMIT ≤ (48 * 10 ^ 5) * 10 ^ 16) (Nat.mul_le_mul_left (48 * 10 ^ 5) hM4_lo)
          omega
        have hsq2 : (96 + 48 * 10 ^ 5) * M4 < M4 * M4 :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        have hsq3 : 96 * M4 + (48 * 10 ^ 5) * M4 = (96 + 48 * 10 ^ 5) * M4 := by ring
        omega
      have hmul := Nat.mul_lt_mul_of_pos_left hM4p5 (by omega : 0 < 48)
      calc (96 + 48 * p5) * M4 = 96 * M4 + 48 * (M4 * p5) := by ring
        _ < 96 * M4 + 48 * LIMIT := by omega
        _ < M4 * M4 := hsq
    have hlt : 96 + 48 * p5 < M4 := Nat.lt_of_mul_lt_mul_right h48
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
    cover_mul_prime_pow_sym (M := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) (L := 24) (q := p5)
      (by omega) hp5_p hcop5 hA4_dvd hp5_step (by omega) hA4_cov a5
  have hn_le_2SA5 : n ≤ 2 * (∑ d ∈ A5, d) := by
    have h1 := Nat.mul_le_mul_left (p5 ^ a5) hM4_le_2SA4
    have h2 := Nat.mul_le_mul_left 2 hA5_sum
    calc n = p5 ^ a5 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by dsimp only [n]; ring
      _ ≤ p5 ^ a5 * (2 * (∑ d ∈ A4, d)) := h1
      _ = 2 * (p5 ^ a5 * (∑ d ∈ A4, d)) := by ring
      _ ≤ 2 * (∑ d ∈ A5, d) := h2
  have hn_ge : 1000 ≤ n := le_trans (by decide : 1000 ≤ 32171769 * 131 * 137 * 139 * 149 * 151)
    (Nat.mul_le_mul hM4_ge hp5g)
  obtain ⟨T, hT_sub, hT_sum⟩ := hA5_cov Δ hΔ_ge (by omega)
  have hT_pd : T ⊆ n.properDivisors := by
    intro d hd
    have hpair := hA5_dvd d (hT_sub hd)
    exact Nat.mem_properDivisors.mpr hpair
  exact pseudoperfect_of_complement hn_pos hDelta T hT_pd hT_sum

/- ### Part 3: Modular exclusions and pure-`ℕ` `decide +kernel` certificate for `Δ ∈ {2, 6, 14}` -/

private lemma dvd_delta_of_dvd {n s Δ d : ℕ} (hDelta : s = 2 * n + Δ) (hdn : d ∣ n) (hds : d ∣ s) :
    d ∣ Δ := by
  have hd2n : d ∣ 2 * n := dvd_mul_of_dvd_right hdn 2
  have hsub : s - 2 * n = Δ := by omega
  rw [← hsub]
  exact Nat.dvd_sub hds hd2n

private structure PrefDvd (M : ℕ) : Prop where
  d9 : 9 ∣ M
  d7 : 7 ∣ M
  d17 : 17 ∣ M
  d19 : 19 ∣ M
  d31 : 31 ∣ M

private lemma PrefDvd.mul_right {M : ℕ} (h : PrefDvd M) (k : ℕ) : PrefDvd (M * k) :=
  ⟨dvd_mul_of_dvd_left h.d9 k, dvd_mul_of_dvd_left h.d7 k, dvd_mul_of_dvd_left h.d17 k,
   dvd_mul_of_dvd_left h.d19 k, dvd_mul_of_dvd_left h.d31 k⟩

private def badAlways (x : ℕ) : Bool :=
  x % 9 == 0 || x % 17 == 0 || x % 19 == 0 || x % 31 == 0 || (x % 3 == 0 && x % 7 == 0)

private lemma not_badAlways_of_dvd_sigma {n s Δ x : ℕ}
    (hDelta : s = 2 * n + Δ) (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14)
    (hd : PrefDvd n) (hxs : x ∣ s) :
    badAlways x = false := by
  by_contra h
  have ht : badAlways x = true := by cases hb : badAlways x <;> simp_all
  simp only [badAlways, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
  have kill : ∀ {q : ℕ}, q ∣ n → x % q = 0 →
      (q ∣ 2 → False) → (q ∣ 6 → False) → (q ∣ 14 → False) → False := by
    intro q hqn hmod h2 h6 h14
    have hd' := dvd_delta_of_dvd hDelta hqn (dvd_trans (Nat.dvd_of_mod_eq_zero hmod) hxs)
    rcases hΔ with rfl | rfl | rfl
    · exact h2 hd'
    · exact h6 hd'
    · exact h14 hd'
  rcases ht with ((((h0 | h0) | h0) | h0) | ⟨h3, h7⟩)
  · exact kill hd.d9 h0 (by decide) (by decide) (by decide)
  · exact kill hd.d17 h0 (by decide) (by decide) (by decide)
  · exact kill hd.d19 h0 (by decide) (by decide) (by decide)
  · exact kill hd.d31 h0 (by decide) (by decide) (by decide)
  · have h3n : 3 ∣ n := dvd_trans (by decide : 3 ∣ 9) hd.d9
    have hd3 := dvd_delta_of_dvd hDelta h3n (dvd_trans (Nat.dvd_of_mod_eq_zero h3) hxs)
    have hd7 := dvd_delta_of_dvd hDelta hd.d7 (dvd_trans (Nat.dvd_of_mod_eq_zero h7) hxs)
    rcases hΔ with rfl | rfl | rfl
    · exact absurd hd3 (by decide)
    · exact absurd hd7 (by decide)
    · exact absurd hd3 (by decide)

private def smallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def passesSieve (n : ℕ) : Bool :=
  n % 2 == 1 && smallDivs.all (fun q => n % q != 0)

private lemma passesSieve_of_prime_ge131 {p : ℕ} (hp : p.Prime) (h131 : 131 ≤ p) :
    passesSieve p = true := by
  simp only [passesSieve, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne]
  refine ⟨?_, ?_⟩
  · have hodd := hp.odd_of_ne_two (by omega)
    rcases hodd with ⟨m, rfl⟩; omega
  · intro q hq hmod
    have hq_pr : q.Prime ∧ q < 131 := by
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

private lemma unique_p5_of_eq2 {M4 sM4 p5 Δ : ℕ}
    (hp5_pos : 0 < p5) (hM4_def : sM4 < 2 * M4)
    (hM4p5_def : sM4 * (p5 + 1) < 2 * (M4 * p5))
    (hDelta : sM4 * sigmaPE p5 2 = 2 * (M4 * p5 ^ 2) + Δ) :
    p5 = sM4 / (2 * M4 - sM4) + 1 := by
  set D := 2 * M4 - sM4
  have hD_pos : 0 < D := by omega
  have hD_lt : sM4 < D * p5 := by
    have hmul : D * p5 + sM4 * p5 = 2 * (M4 * p5) := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hM4_def), mul_assoc]
    have hexp : sM4 * (p5 + 1) = sM4 * p5 + sM4 := by ring
    rw [hexp] at hM4p5_def; omega
  have hdiv_le : D * (sM4 / D) ≤ sM4 := Nat.mul_div_le sM4 D
  have hdiv_lt : sM4 < D * (sM4 / D + 1) := by
    have h1 := Nat.div_add_mod sM4 D
    have h2 := Nat.mod_lt sM4 hD_pos
    rw [mul_add, mul_one]; omega
  have hge : sM4 / D + 1 ≤ p5 := by
    by_contra hlt
    have : p5 ≤ sM4 / D := by omega
    have : D * p5 ≤ D * (sM4 / D) := Nat.mul_le_mul_left D this
    omega
  have hle : p5 ≤ sM4 / D + 1 := by
    by_contra hgt
    have h2 : sM4 / D + 2 ≤ p5 := by omega
    have h3 : D * (sM4 / D + 1) + D ≤ D * p5 := by
      have := Nat.mul_le_mul_left D h2
      have heq : D * (sM4 / D + 2) = D * (sM4 / D + 1) + D := by ring
      omega
    have hstep : sM4 + D < D * p5 := by omega
    have hsq : sM4 * (1 + p5) + D < D * p5 ^ 2 := by
      have h1 : sM4 * (1 + p5) + D + D * p5 = (sM4 + D) + p5 * (sM4 + D) := by ring
      have h2' : p5 * (sM4 + D) < p5 * (D * p5) := Nat.mul_lt_mul_of_pos_left hstep hp5_pos
      have h3' : D * p5 ^ 2 = p5 * (D * p5) := by ring
      omega
    have hsig : sigmaPE p5 2 = (1 + p5) + p5 ^ 2 := by simp [sigmaPE]
    have hmul_sq : D * p5 ^ 2 + sM4 * p5 ^ 2 = 2 * (M4 * p5 ^ 2) := by
      rw [← add_mul, Nat.sub_add_cancel (le_of_lt hM4_def), mul_assoc]
    rw [hsig, mul_add] at hDelta
    omega
  omega

private def checkM4 (M4 sM4 p4 : ℕ) : Bool :=
  if LIMIT ≤ M4 * (p4 + 2) then true
  else if 2 * M4 ≤ sM4 then true
  else if badAlways sM4 then true
  else if sM4 * (p4 + 2) ≤ 2 * M4 * (p4 + 1) then true
  else
    let D := 2 * M4 - sM4
    let chk1 (d : ℕ) : Bool :=
      if (sM4 % 3 == 0 && d != 6) || (sM4 % 7 == 0 && d != 14) then true
      else if sM4 > d && (sM4 - d) % D == 0 then
        let p5 := (sM4 - d) / D
        if p4 + 2 ≤ p5 && M4 * p5 < LIMIT && passesSieve p5 &&
           !(badAlways (sM4 * (p5 + 1))) &&
           !((sM4 * (p5 + 1)) % 3 == 0 && d != 6) &&
           !((sM4 * (p5 + 1)) % 7 == 0 && d != 14) then false
        else true
      else true
    let p5 := sM4 / D + 1
    let ok2 :=
      if p4 + 2 ≤ p5 && M4 * p5 * p5 < LIMIT && passesSieve p5 then
        let sp2 := 1 + p5 + p5 * p5
        let rhs := 2 * (M4 * p5 * p5)
        sM4 * sp2 != rhs + 2 && sM4 * sp2 != rhs + 6 && sM4 * sp2 != rhs + 14
      else true
    chk1 2 && chk1 6 && chk1 14 && ok2

private lemma checkM4_sound {M4 sM4 p4 p5 a5 Δ : ℕ}
    (hck : checkM4 M4 sM4 p4 = true)
    (hp45 : p4 + 2 ≤ p5) (hp5_131 : 131 ≤ p5) (hp5_p : p5.Prime)
    (ha5 : 1 ≤ a5) (ha5_le : a5 ≤ 2) (hsM4_gt14 : 14 < sM4)
    (hn_lt : M4 * p5 ^ a5 < LIMIT)
    (hM4_def : sM4 < 2 * M4)
    (hM4p5_def : 2 ≤ a5 → sM4 * (p5 + 1) < 2 * (M4 * p5))
    (hdM4 : PrefDvd M4)
    (hDelta : sM4 * sigmaPE p5 a5 = 2 * (M4 * p5 ^ a5) + Δ)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14) :
    False := by
  have hp5_le_pow : p5 ≤ p5 ^ a5 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5
  have hnot_lim : ¬ (LIMIT ≤ M4 * (p4 + 2)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul_left M4 (le_trans hp45 hp5_le_pow)) hn_lt)
  have hnot_def : ¬ (2 * M4 ≤ sM4) := not_le.mpr hM4_def
  have hnot_bm : badAlways sM4 = false :=
    not_badAlways_of_dvd_sigma hDelta hΔ (hdM4.mul_right (p5 ^ a5)) (dvd_mul_right sM4 _)
  have hnot_ab : ¬ (sM4 * (p4 + 2) ≤ 2 * M4 * (p4 + 1)) := by
    have h5 := sigmaPE_ratio_le (p := p5) (lo := p4 + 2) (by omega) hp45 a5
    have h5' : sigmaPE p5 a5 * (p4 + 1) < p5 ^ a5 * (p4 + 2) := by
      have : p4 + 2 - 1 = p4 + 1 := by omega
      rwa [this] at h5
    have hΔ_pos : 0 < Δ := by rcases hΔ with rfl | rfl | rfl <;> omega
    have h1 : 2 * M4 * (p4 + 1) * p5 ^ a5 < sM4 * sigmaPE p5 a5 * (p4 + 1) := by
      have : 2 * (M4 * p5 ^ a5) < sM4 * sigmaPE p5 a5 := by omega
      have hmul := Nat.mul_lt_mul_of_pos_right this (by omega : 0 < p4 + 1)
      calc 2 * M4 * (p4 + 1) * p5 ^ a5 = 2 * (M4 * p5 ^ a5) * (p4 + 1) := by ring
        _ < sM4 * sigmaPE p5 a5 * (p4 + 1) := hmul
    have h2 : sM4 * sigmaPE p5 a5 * (p4 + 1) < sM4 * (p4 + 2) * p5 ^ a5 := by
      have hmul := Nat.mul_lt_mul_of_pos_left h5' (by omega : 0 < sM4)
      calc sM4 * sigmaPE p5 a5 * (p4 + 1) = sM4 * (sigmaPE p5 a5 * (p4 + 1)) := by ring
        _ < sM4 * (p5 ^ a5 * (p4 + 2)) := hmul
        _ = sM4 * (p4 + 2) * p5 ^ a5 := by ring
    exact not_le.mpr (Nat.lt_of_mul_lt_mul_right (lt_trans h1 h2))
  unfold checkM4 at hck
  simp only [hnot_lim, hnot_def, hnot_bm, Bool.false_eq_true, hnot_ab, ↓reduceIte,
    Bool.and_eq_true] at hck
  set D := 2 * M4 - sM4
  have hD_pos : 0 < D := by omega
  have hps : passesSieve p5 = true := passesSieve_of_prime_ge131 hp5_p hp5_131
  by_cases ha5_1 : a5 = 1
  · subst ha5_1
    rw [pow_one, sigmaPE_one] at hDelta
    rw [pow_one] at hn_lt
    have hDelta' : sM4 * (p5 + 1) = 2 * (M4 * p5) + Δ := by
      have : 1 + p5 = p5 + 1 := by omega
      rwa [this] at hDelta
    have hbm_all : badAlways (sM4 * (p5 + 1)) = false :=
      not_badAlways_of_dvd_sigma hDelta' hΔ (hdM4.mul_right p5) (dvd_refl _)
    have h3_ok : ∀ {x : ℕ}, x ∣ sM4 * (p5 + 1) → ((x % 3 == 0 && Δ != 6) = false) := by
      intro x hx
      by_contra h
      have ht : (x % 3 == 0 && Δ != 6) = true := by cases hb : (x % 3 == 0 && Δ != 6) <;> simp_all
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ht
      have h3n : 3 ∣ M4 * p5 := dvd_trans (by decide : 3 ∣ 9) (hdM4.mul_right p5).d9
      have hd3 := dvd_delta_of_dvd hDelta' h3n (dvd_trans (Nat.dvd_of_mod_eq_zero ht.1) hx)
      rcases hΔ with rfl | rfl | rfl
      · exact absurd hd3 (by decide)
      · exact ht.2 rfl
      · exact absurd hd3 (by decide)
    have h7_ok : ∀ {x : ℕ}, x ∣ sM4 * (p5 + 1) → ((x % 7 == 0 && Δ != 14) = false) := by
      intro x hx
      by_contra h
      have ht : (x % 7 == 0 && Δ != 14) = true := by cases hb : (x % 7 == 0 && Δ != 14) <;> simp_all
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ht
      have hd7 := dvd_delta_of_dvd hDelta' (hdM4.mul_right p5).d7 (dvd_trans (Nat.dvd_of_mod_eq_zero ht.1) hx)
      rcases hΔ with rfl | rfl | rfl
      · exact absurd hd7 (by decide)
      · exact absurd hd7 (by decide)
      · exact ht.2 rfl
    have hsM4_3 := h3_ok (dvd_mul_right sM4 _)
    have hsM4_7 := h7_ok (dvd_mul_right sM4 _)
    have hall_3 := h3_ok (dvd_refl _)
    have hall_7 := h7_ok (dvd_refl _)
    have heq_mul : D * p5 = sM4 - Δ := by
      have hmul : D * p5 + sM4 * p5 = 2 * (M4 * p5) := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hM4_def), mul_assoc]
      have hexp : sM4 * (p5 + 1) = sM4 * p5 + sM4 := by ring
      rw [hexp] at hDelta'; omega
    have hmod0 : (sM4 - Δ) % D = 0 := by rw [← heq_mul, Nat.mul_mod_right]
    have hdiv_eq : (sM4 - Δ) / D = p5 := by rw [← heq_mul, Nat.mul_div_cancel_left p5 hD_pos]
    have hchk_d :
        (if ((sM4 % 3 == 0 && Δ != 6) = true ∨ (sM4 % 7 == 0 && Δ != 14) = true) then true
         else if (decide (sM4 > Δ) = true ∧ ((sM4 - Δ) % D == 0) = true) then
           if (((((decide (p4 + 2 ≤ (sM4 - Δ) / D) = true ∧ decide (M4 * ((sM4 - Δ) / D) < LIMIT) = true) ∧
               passesSieve ((sM4 - Δ) / D) = true) ∧
               (!badAlways (sM4 * ((sM4 - Δ) / D + 1))) = true) ∧
               (!(sM4 * ((sM4 - Δ) / D + 1) % 3 == 0 && Δ != 6)) = true) ∧
               (!(sM4 * ((sM4 - Δ) / D + 1) % 7 == 0 && Δ != 14)) = true) then false
           else true
         else true) = true := by
      rcases hΔ with rfl | rfl | rfl
      · simpa only [Bool.or_eq_true, Bool.and_eq_true] using hck.1.1.1
      · simpa only [Bool.or_eq_true, Bool.and_eq_true] using hck.1.1.2
      · simpa only [Bool.or_eq_true, Bool.and_eq_true] using hck.1.2
    have hsM4_gt_d : sM4 > Δ := by rcases hΔ with rfl | rfl | rfl <;> omega
    simp only [hsM4_3, hsM4_7, Bool.false_eq_true, or_self, ↓reduceIte,
      decide_eq_true_eq, beq_iff_eq, hsM4_gt_d, hmod0, and_self, hdiv_eq,
      hp45, hn_lt, hps, Bool.not_eq_true', hbm_all, hall_3, hall_7] at hchk_d
  · have ha5_eq2 : a5 = 2 := by omega
    subst ha5_eq2
    have hp5_eq : p5 = sM4 / D + 1 :=
      unique_p5_of_eq2 (by omega) hM4_def (hM4p5_def (by omega)) hDelta
    have h2 := hck.2
    have hM4p5_sq_lt : M4 * p5 * p5 < LIMIT := by
      have hpow2 : p5 ^ 2 = p5 * p5 := sq p5
      rw [hpow2] at hn_lt
      calc M4 * p5 * p5 = M4 * (p5 * p5) := by ring
        _ < LIMIT := hn_lt
    rw [← hp5_eq] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, hp45, hM4p5_sq_lt, hps, and_self, ↓reduceIte,
      bne_iff_ne] at h2
    have hsp2 : sigmaPE p5 2 = 1 + p5 + p5 * p5 := by simp [sigmaPE]; ring
    have hpow2 : p5 ^ 2 = p5 * p5 := sq p5
    rw [hsp2, hpow2] at hDelta
    have hD' : sM4 * (1 + p5 + p5 * p5) = 2 * (M4 * p5 * p5) + Δ := by
      calc sM4 * (1 + p5 + p5 * p5) = 2 * (M4 * (p5 * p5)) + Δ := hDelta
        _ = 2 * (M4 * p5 * p5) + Δ := by ring
    rcases hΔ with rfl | rfl | rfl
    · exact h2.1.1 hD'
    · exact h2.1.2 hD'
    · exact h2.2 hD'

private def L1 : List ℕ :=
[131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
  211, 223, 227, 229, 233, 239]

private def L2 : List ℕ :=
[137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
  223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277]

private def L3 : List ℕ :=
[139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
  311, 313, 317, 331, 337, 347, 349, 353, 359, 367]

private def L4 : List ℕ :=
[149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
  229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
  313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401,
  409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491,
  499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599,
  601, 607, 613, 617, 619, 631, 641, 643, 647, 653]

private lemma L1_cov : checkOddCover 131 L1 55 = true := by decide +kernel
private lemma L2_cov : checkOddCover 137 L2 72 = true := by decide +kernel
private lemma L3_cov : checkOddCover 139 L3 117 = true := by decide +kernel
private lemma L4_cov : checkOddCover 149 L4 255 = true := by decide +kernel

private def checkB (B sB : ℕ) : Bool :=
  (decide (LIMIT ≤ B * 241 * 243 * 245 * 247 * 249) ||
   decide (sB * 241 * 243 * 245 * 247 * 249 ≤ 2 * B * 240 * 242 * 244 * 246 * 248)) &&
  L1.all fun p1 =>
    if LIMIT ≤ B * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) then true
    else if sB * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) ≤ 2 * B * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5) * (p1 + 7) then true
    else checkLoop p1 (fun pw1 spw1 =>
      let M1 := B * pw1
      let sM1 := sB * spw1
      if LIMIT ≤ M1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) then true
      else if 2 * M1 ≤ sM1 then true
      else if badAlways sM1 then true
      else if sM1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) ≤ 2 * M1 * (p1 + 1) * (p1 + 3) * (p1 + 5) * (p1 + 7) then true
      else
        (decide (LIMIT ≤ M1 * 281 * 283 * 285 * 287) ||
         decide (sM1 * 281 * 283 * 285 * 287 ≤ 2 * M1 * 280 * 282 * 284 * 286)) &&
        L2.all fun p2 =>
          if p2 < p1 + 2 then true
          else if LIMIT ≤ M1 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6) then true
          else if sM1 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6) ≤ 2 * M1 * (p2 - 1) * (p2 + 1) * (p2 + 3) * (p2 + 5) then true
          else checkLoop p2 (fun pw2 spw2 =>
            let M2 := M1 * pw2
            let sM2 := sM1 * spw2
            if LIMIT ≤ M2 * (p2 + 2) * (p2 + 4) * (p2 + 6) then true
            else if 2 * M2 ≤ sM2 then true
            else if badAlways sM2 then true
            else if sM2 * (p2 + 2) * (p2 + 4) * (p2 + 6) ≤ 2 * M2 * (p2 + 1) * (p2 + 3) * (p2 + 5) then true
            else
              (decide (LIMIT ≤ M2 * 373 * 375 * 377) ||
               decide (sM2 * 373 * 375 * 377 ≤ 2 * M2 * 372 * 374 * 376)) &&
              L3.all fun p3 =>
                if p3 < p2 + 2 then true
                else if LIMIT ≤ M2 * p3 * (p3 + 2) * (p3 + 4) then true
                else if sM2 * p3 * (p3 + 2) * (p3 + 4) ≤ 2 * M2 * (p3 - 1) * (p3 + 1) * (p3 + 3) then true
                else checkLoop p3 (fun pw3 spw3 =>
                  let M3 := M2 * pw3
                  let sM3 := sM2 * spw3
                  if LIMIT ≤ M3 * (p3 + 2) * (p3 + 4) then true
                  else if 2 * M3 ≤ sM3 then true
                  else if badAlways sM3 then true
                  else if sM3 * (p3 + 2) * (p3 + 4) ≤ 2 * M3 * (p3 + 1) * (p3 + 3) then true
                  else
                    (decide (LIMIT ≤ M3 * 659 * 661) ||
                     decide (sM3 * 659 * 661 ≤ 2 * M3 * 658 * 660)) &&
                    L4.all fun p4 =>
                      if p4 < p3 + 2 then true
                      else if LIMIT ≤ M3 * p4 * (p4 + 2) then true
                      else if sM3 * p4 * (p4 + 2) ≤ 2 * M3 * (p4 - 1) * (p4 + 1) then true
                      else checkLoop p4 (fun pw4 spw4 =>
                        checkM4 (M3 * pw4) (sM3 * spw4) p4) 2 p4 (1 + p4)) 2 p3 (1 + p3)) 2 p2 (1 + p2)) 2 p1 (1 + p1)

private lemma checkB_sound {B sB p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 Δ : ℕ}
    (hck : checkB B sB = true)
    (hp1_131 : 131 ≤ p1) (hp1_p : p1.Prime) (hp1_odd : Odd p1) (ha1 : 1 ≤ a1) (ha1_le : a1 ≤ 2)
    (hp12 : p1 + 2 ≤ p2) (hp2_137 : 137 ≤ p2) (hp2_p : p2.Prime) (hp2_odd : Odd p2) (ha2 : 1 ≤ a2) (ha2_le : a2 ≤ 2)
    (hp23 : p2 + 2 ≤ p3) (hp3_139 : 139 ≤ p3) (hp3_p : p3.Prime) (hp3_odd : Odd p3) (ha3 : 1 ≤ a3) (ha3_le : a3 ≤ 2)
    (hp34 : p3 + 2 ≤ p4) (hp4_149 : 149 ≤ p4) (hp4_p : p4.Prime) (hp4_odd : Odd p4) (ha4 : 1 ≤ a4) (ha4_le : a4 ≤ 2)
    (hp45 : p4 + 2 ≤ p5) (hp5_p : p5.Prime) (ha5 : 1 ≤ a5) (ha5_le : a5 ≤ 2)
    (hB_pos : 0 < B) (hsB_gt14 : 14 < sB)
    (hn_lt : B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < LIMIT)
    (hM1_def : sB * sigmaPE p1 a1 < 2 * (B * p1 ^ a1))
    (hM2_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (B * p1 ^ a1 * p2 ^ a2))
    (hM3_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hM4_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
    (hM4p5_def : 2 ≤ a5 → sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (p5 + 1) <
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5))
    (hdB : PrefDvd B)
    (hDelta : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 =
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14) :
    False := by
  have hΔ_pos : 0 < Δ := by rcases hΔ with rfl | rfl | rfl <;> omega
  have hAb : 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) <
      sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by omega
  have hp1a_p1 : p1 ≤ p1 ^ a1 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1
  have hp2a_p2 : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2
  have hp3a_p3 : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3
  have hp4a_p4 : p4 ≤ p4 ^ a4 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4
  have hp5a_p5 : p5 ≤ p5 ^ a5 := by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5
  have hnd_of_pr : ∀ {p : ℕ}, p.Prime → 131 ≤ p → ∀ q ∈ smallDivs, ¬ q ∣ p := by
    intro p hp h131 q hq hdvd
    have hq_pr : q.Prime ∧ q < 131 := by
      simp only [smallDivs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨by norm_num, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq hq_pr.1 hp).mp hdvd; omega
  have hp1_nd := hnd_of_pr hp1_p hp1_131
  have hp2_nd := hnd_of_pr hp2_p (by omega)
  have hp3_nd := hnd_of_pr hp3_p (by omega)
  have hp4_nd := hnd_of_pr hp4_p (by omega)
  have hdn : PrefDvd (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) :=
    ((((hdB.mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  unfold checkB at hck
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hck
  rcases hck with ⟨hcap1, hall1⟩
  have hp1_le : p1 ≤ 239 := by
    by_contra hgt
    rcases hp1_odd with ⟨m, hm⟩
    have hlo : 241 ≤ p1 := by omega
    rcases hcap1 with hlim | hab
    · have c1 : 241 ≤ p1 ^ a1 := le_trans hlo hp1a_p1
      have c2 : 243 ≤ p2 ^ a2 := le_trans (by omega) hp2a_p2
      have c3 : 245 ≤ p3 ^ a3 := le_trans (by omega) hp3a_p3
      have c4 : 247 ≤ p4 ^ a4 := le_trans (by omega) hp4a_p4
      have c5 : 249 ≤ p5 ^ a5 := le_trans (by omega) hp5a_p5
      exact not_lt_of_ge hlim (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B c1) c2) c3) c4) c5) hn_lt)
    · have hstr := abund_lo_strict5 (lo := 241) (by omega) hlo hp12 hp23 hp34 hp45 hB_pos hAb
      simp only [Nat.reduceSub, Nat.reduceAdd] at hstr
      exact not_lt_of_ge hab hstr
  have h1 := hall1 p1 (mem_bucket_of_bounds L1_cov hp1_odd hp1_nd (by decide) (by decide) hp1_131 hp1_le)
  have hnot_1lim : ¬ (LIMIT ≤ B * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp1a_p1)
      (le_trans hp12 hp2a_p2)) (le_trans (by omega) hp3a_p3)) (le_trans (by omega) hp4a_p4)) (le_trans (by omega) hp5a_p5)) hn_lt)
  have hnot_1ab : ¬ (sB * p1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) ≤
      2 * B * (p1 - 1) * (p1 + 1) * (p1 + 3) * (p1 + 5) * (p1 + 7)) :=
    not_le.mpr (abund_lo_strict5 (lo := p1) (by omega) (le_refl p1) hp12 hp23 hp34 hp45 hB_pos hAb)
  simp only [hnot_1lim, hnot_1ab, ↓reduceIte] at h1
  have hloop1 := checkLoop_sound p1 _ 2 1 (by rwa [pow_one, sigmaPE_one]) (a1 - 1) (by omega)
  rw [show 1 + (a1 - 1) = a1 by omega] at hloop1
  set M1 := B * p1 ^ a1
  set sM1 := sB * sigmaPE p1 a1
  have hsM1_gt14 : 14 < sM1 := lt_of_lt_of_le hsB_gt14 (Nat.le_mul_of_pos_right sB (sigmaPE_pos p1 a1))
  have hM1_pos : 0 < M1 := Nat.mul_pos hB_pos (Nat.pos_of_ne_zero (by positivity))
  have hnot_m1_lim : ¬ (LIMIT ≤ M1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1
      (le_trans hp12 hp2a_p2)) (le_trans (by omega) hp3a_p3)) (le_trans (by omega) hp4a_p4)) (le_trans (by omega) hp5a_p5)) hn_lt)
  have hnot_m1_def : ¬ (2 * M1 ≤ sM1) := not_le.mpr hM1_def
  have hnbm1 : badAlways sM1 = false :=
    not_badAlways_of_dvd_sigma hDelta hΔ hdn
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _)
  have hnot_m1_ab : ¬ (sM1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) ≤
      2 * M1 * (p1 + 1) * (p1 + 3) * (p1 + 5) * (p1 + 7)) := by
    have hstr := abund_lo_strict4 (lo := p1 + 2) (by omega) hp12 hp23 hp34 hp45 hM1_pos hAb
    have e1 : p1 + 2 - 1 = p1 + 1 := by omega
    have e2 : p1 + 2 + 1 = p1 + 3 := by omega
    have e3 : p1 + 2 + 2 = p1 + 4 := by omega
    have e4 : p1 + 2 + 3 = p1 + 5 := by omega
    have e5 : p1 + 2 + 4 = p1 + 6 := by omega
    have e6 : p1 + 2 + 5 = p1 + 7 := by omega
    have e7 : p1 + 2 + 6 = p1 + 8 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7] at hstr
    exact not_le.mpr hstr
  simp only [hnot_m1_lim, hnot_m1_def, hnbm1, Bool.false_eq_true, hnot_m1_ab,
    ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hloop1
  rcases hloop1 with ⟨hcap2, hall2⟩
  have hp2_le : p2 ≤ 279 := by
    by_contra hgt
    rcases hp2_odd with ⟨m, hm⟩
    have hlo : 281 ≤ p2 := by omega
    rcases hcap2 with hlim | hab
    · have c2 : 281 ≤ p2 ^ a2 := le_trans hlo hp2a_p2
      have c3 : 283 ≤ p3 ^ a3 := le_trans (by omega) hp3a_p3
      have c4 : 285 ≤ p4 ^ a4 := le_trans (by omega) hp4a_p4
      have c5 : 287 ≤ p5 ^ a5 := le_trans (by omega) hp5a_p5
      exact not_lt_of_ge hlim (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 c2) c3) c4) c5) hn_lt)
    · have hstr := abund_lo_strict4 (lo := 281) (by omega) hlo hp23 hp34 hp45 hM1_pos hAb
      simp only [Nat.reduceSub, Nat.reduceAdd] at hstr
      exact not_lt_of_ge hab hstr
  have h2 := hall2 p2 (mem_bucket_of_bounds L2_cov hp2_odd hp2_nd (by decide) (by decide) hp2_137 hp2_le)
  have hnot_lt2 : ¬ (p2 < p1 + 2) := not_lt.mpr hp12
  have hnot_2lim : ¬ (LIMIT ≤ M1 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 hp2a_p2)
      (le_trans hp23 hp3a_p3)) (le_trans (by omega) hp4a_p4)) (le_trans (by omega) hp5a_p5)) hn_lt)
  have hnot_2ab : ¬ (sM1 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6) ≤
      2 * M1 * (p2 - 1) * (p2 + 1) * (p2 + 3) * (p2 + 5)) :=
    not_le.mpr (abund_lo_strict4 (lo := p2) (by omega) (le_refl p2) hp23 hp34 hp45 hM1_pos hAb)
  simp only [hnot_lt2, hnot_2lim, hnot_2ab, ↓reduceIte] at h2
  have hloop2 := checkLoop_sound p2 _ 2 1 (by rwa [pow_one, sigmaPE_one]) (a2 - 1) (by omega)
  rw [show 1 + (a2 - 1) = a2 by omega] at hloop2
  set M2 := M1 * p2 ^ a2
  set sM2 := sM1 * sigmaPE p2 a2
  have hsM2_gt14 : 14 < sM2 := lt_of_lt_of_le hsM1_gt14 (Nat.le_mul_of_pos_right sM1 (sigmaPE_pos p2 a2))
  have hM2_pos : 0 < M2 := Nat.mul_pos hM1_pos (Nat.pos_of_ne_zero (by positivity))
  have hnot_m2_lim : ¬ (LIMIT ≤ M2 * (p2 + 2) * (p2 + 4) * (p2 + 6)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M2
      (le_trans hp23 hp3a_p3)) (le_trans (by omega) hp4a_p4)) (le_trans (by omega) hp5a_p5)) hn_lt)
  have hnot_m2_def : ¬ (2 * M2 ≤ sM2) := not_le.mpr hM2_def
  have hnbm2 : badAlways sM2 = false :=
    not_badAlways_of_dvd_sigma hDelta hΔ hdn
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _)
  have hnot_m2_ab : ¬ (sM2 * (p2 + 2) * (p2 + 4) * (p2 + 6) ≤
      2 * M2 * (p2 + 1) * (p2 + 3) * (p2 + 5)) := by
    have hstr := abund_lo_strict3 (lo := p2 + 2) (by omega) hp23 hp34 hp45 hM2_pos hAb
    have e1 : p2 + 2 - 1 = p2 + 1 := by omega
    have e2 : p2 + 2 + 1 = p2 + 3 := by omega
    have e3 : p2 + 2 + 2 = p2 + 4 := by omega
    have e4 : p2 + 2 + 3 = p2 + 5 := by omega
    have e5 : p2 + 2 + 4 = p2 + 6 := by omega
    rw [e1, e2, e3, e4, e5] at hstr
    exact not_le.mpr hstr
  simp only [hnot_m2_lim, hnot_m2_def, hnbm2, Bool.false_eq_true, hnot_m2_ab,
    ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hloop2
  rcases hloop2 with ⟨hcap3, hall3⟩
  have hp3_le : p3 ≤ 371 := by
    by_contra hgt
    rcases hp3_odd with ⟨m, hm⟩
    have hlo : 373 ≤ p3 := by omega
    rcases hcap3 with hlim | hab
    · have c3 : 373 ≤ p3 ^ a3 := le_trans hlo hp3a_p3
      have c4 : 375 ≤ p4 ^ a4 := le_trans (by omega) hp4a_p4
      have c5 : 377 ≤ p5 ^ a5 := le_trans (by omega) hp5a_p5
      exact not_lt_of_ge hlim (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M2 c3) c4) c5) hn_lt)
    · have hstr := abund_lo_strict3 (lo := 373) (by omega) hlo hp34 hp45 hM2_pos hAb
      simp only [Nat.reduceSub, Nat.reduceAdd] at hstr
      exact not_lt_of_ge hab hstr
  have h3 := hall3 p3 (mem_bucket_of_bounds L3_cov hp3_odd hp3_nd (by decide) (by decide) hp3_139 hp3_le)
  have hnot_lt3 : ¬ (p3 < p2 + 2) := not_lt.mpr hp23
  have hnot_3lim : ¬ (LIMIT ≤ M2 * p3 * (p3 + 2) * (p3 + 4)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M2 hp3a_p3)
      (le_trans hp34 hp4a_p4)) (le_trans (by omega) hp5a_p5)) hn_lt)
  have hnot_3ab : ¬ (sM2 * p3 * (p3 + 2) * (p3 + 4) ≤ 2 * M2 * (p3 - 1) * (p3 + 1) * (p3 + 3)) :=
    not_le.mpr (abund_lo_strict3 (lo := p3) (by omega) (le_refl p3) hp34 hp45 hM2_pos hAb)
  simp only [hnot_lt3, hnot_3lim, hnot_3ab, ↓reduceIte] at h3
  have hloop3 := checkLoop_sound p3 _ 2 1 (by rwa [pow_one, sigmaPE_one]) (a3 - 1) (by omega)
  rw [show 1 + (a3 - 1) = a3 by omega] at hloop3
  set M3 := M2 * p3 ^ a3
  set sM3 := sM2 * sigmaPE p3 a3
  have hsM3_gt14 : 14 < sM3 := lt_of_lt_of_le hsM2_gt14 (Nat.le_mul_of_pos_right sM2 (sigmaPE_pos p3 a3))
  have hM3_pos : 0 < M3 := Nat.mul_pos hM2_pos (Nat.pos_of_ne_zero (by positivity))
  have hnot_m3_lim : ¬ (LIMIT ≤ M3 * (p3 + 2) * (p3 + 4)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M3
      (le_trans hp34 hp4a_p4)) (le_trans (by omega) hp5a_p5)) hn_lt)
  have hnot_m3_def : ¬ (2 * M3 ≤ sM3) := not_le.mpr hM3_def
  have hnbm3 : badAlways sM3 = false :=
    not_badAlways_of_dvd_sigma hDelta hΔ hdn
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _)
  have hnot_m3_ab : ¬ (sM3 * (p3 + 2) * (p3 + 4) ≤ 2 * M3 * (p3 + 1) * (p3 + 3)) := by
    have hstr := abund_lo_strict2 (lo := p3 + 2) (by omega) hp34 hp45 hM3_pos hAb
    have e1 : p3 + 2 - 1 = p3 + 1 := by omega
    have e2 : p3 + 2 + 1 = p3 + 3 := by omega
    have e3 : p3 + 2 + 2 = p3 + 4 := by omega
    rw [e1, e2, e3] at hstr
    exact not_le.mpr hstr
  simp only [hnot_m3_lim, hnot_m3_def, hnbm3, Bool.false_eq_true, hnot_m3_ab,
    ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hloop3
  rcases hloop3 with ⟨hcap4, hall4⟩
  have hp4_le : p4 ≤ 657 := by
    by_contra hgt
    rcases hp4_odd with ⟨m, hm⟩
    have hlo : 659 ≤ p4 := by omega
    rcases hcap4 with hlim | hab
    · have c4 : 659 ≤ p4 ^ a4 := le_trans hlo hp4a_p4
      have c5 : 661 ≤ p5 ^ a5 := le_trans (by omega) hp5a_p5
      exact not_lt_of_ge hlim (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M3 c4) c5) hn_lt)
    · have hstr := abund_lo_strict2 (lo := 659) (by omega) hlo hp45 hM3_pos hAb
      simp only [Nat.reduceSub, Nat.reduceAdd] at hstr
      exact not_lt_of_ge hab hstr
  have h4 := hall4 p4 (mem_bucket_of_bounds L4_cov hp4_odd hp4_nd (by decide) (by decide) hp4_149 hp4_le)
  have hnot_lt4 : ¬ (p4 < p3 + 2) := not_lt.mpr hp34
  have hnot_4lim : ¬ (LIMIT ≤ M3 * p4 * (p4 + 2)) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left M3 hp4a_p4) (le_trans hp45 hp5a_p5)) hn_lt)
  have hnot_4ab : ¬ (sM3 * p4 * (p4 + 2) ≤ 2 * M3 * (p4 - 1) * (p4 + 1)) :=
    not_le.mpr (abund_lo_strict2 (lo := p4) (by omega) (le_refl p4) hp45 hM3_pos hAb)
  simp only [hnot_lt4, hnot_4lim, hnot_4ab, ↓reduceIte] at h4
  have hloop4 := checkLoop_sound p4 _ 2 1 (by rwa [pow_one, sigmaPE_one]) (a4 - 1) (by omega)
  rw [show 1 + (a4 - 1) = a4 by omega] at hloop4
  have hsM4_gt14 : 14 < sM3 * sigmaPE p4 a4 :=
    lt_of_lt_of_le hsM3_gt14 (Nat.le_mul_of_pos_right sM3 (sigmaPE_pos p4 a4))
  exact checkM4_sound hloop4 hp45 (by omega) hp5_p ha5 ha5_le hsM4_gt14 hn_lt hM4_def hM4p5_def
    ((((hdB.mul_right _).mul_right _).mul_right _).mul_right _)
    hDelta hΔ

private def checkPrefix (e19 e31 : ℕ) : Bool :=
  let B := 54621 * 19 ^ e19 * 31 ^ e31
  let sB := 98240 * sigmaPE 19 e19 * sigmaPE 31 e31
  if LIMIT ≤ B * 131 * 137 * 139 * 149 * 151 then true
  else if 2 * B ≤ sB then true
  else if badAlways sB then true
  else checkB B sB

private lemma p11_ok : checkPrefix 1 1 = true := by decide +kernel
private lemma p12_ok : checkPrefix 1 2 = true := by decide +kernel
private lemma p21_ok : checkPrefix 2 1 = true := by decide +kernel
private lemma p22_ok : checkPrefix 2 2 = true := by decide +kernel
private lemma p31_ok : checkPrefix 3 1 = true := by decide +kernel
private lemma p32_ok : checkPrefix 3 2 = true := by decide +kernel

private lemma eq_1_3 {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 3) : x = 1 ∨ x = 2 ∨ x = 3 := by omega
private lemma eq_1_2 {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : x = 1 ∨ x = 2 := by omega

private lemma close_bad_delta {e19 e31 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 Δ : ℕ}
    (he19 : 1 ≤ e19) (he31 : 1 ≤ e31)
    (hp1_131 : 131 ≤ p1) (hp1_p : p1.Prime) (hp1_odd : Odd p1) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_137 : 137 ≤ p2) (hp2_p : p2.Prime) (hp2_odd : Odd p2) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_139 : 139 ≤ p3) (hp3_p : p3.Prime) (hp3_odd : Odd p3) (ha3 : 1 ≤ a3)
    (hp34 : p3 + 2 ≤ p4) (hp4_149 : 149 ≤ p4) (hp4_p : p4.Prime) (hp4_odd : Odd p4) (ha4 : 1 ≤ a4)
    (hp45 : p4 + 2 ≤ p5) (hp5_151 : 151 ≤ p5) (hp5_p : p5.Prime) (ha5 : 1 ≤ a5)
    (hn_lt : 54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 < LIMIT)
    (hB_def : 98240 * sigmaPE 19 e19 * sigmaPE 31 e31 < 2 * (54621 * 19 ^ e19 * 31 ^ e31))
    (hM1_def : 98240 * sigmaPE 19 e19 * sigmaPE 31 e31 * sigmaPE p1 a1 <
      2 * (54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1))
    (hM2_def : 98240 * sigmaPE 19 e19 * sigmaPE 31 e31 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2))
    (hM3_def : 98240 * sigmaPE 19 e19 * sigmaPE 31 e31 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3))
    (hM4_def : 98240 * sigmaPE 19 e19 * sigmaPE 31 e31 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4))
    (hM4p5_def : 2 ≤ a5 → 98240 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (p5 + 1) <
      2 * (54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5))
    (hDelta : 98240 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 =
      2 * (54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) + Δ)
    (hΔ : Δ = 2 ∨ Δ = 6 ∨ Δ = 14) :
    False := by
  have h19g : 19 ≤ 19 ^ e19 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 19) he19
  have h31g : 31 ≤ 31 ^ e31 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 31) he31
  have hp1g : 131 ≤ p1 ^ a1 := le_trans hp1_131 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2g : 137 ≤ p2 ^ a2 := le_trans hp2_137 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3g : 139 ≤ p3 ^ a3 := le_trans hp3_139 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4g : 149 ≤ p4 ^ a4 := le_trans hp4_149 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  have hp5g : 151 ≤ p5 ^ a5 := le_trans hp5_151 (by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5)
  set B := 54621 * 19 ^ e19 * 31 ^ e31
  set sB := 98240 * sigmaPE 19 e19 * sigmaPE 31 e31
  have hB_ge : 32171769 ≤ B :=
    le_trans (by decide : 32171769 ≤ 54621 * 19 * 31)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 54621 h19g) h31g)
  have hB_pos : 0 < B := lt_of_lt_of_le (by decide : 0 < 32171769) hB_ge
  -- Unconditional exponent caps: e19 ≤ 3, e31 ≤ 2, a1..a5 ≤ 2
  have he19_le : e19 ≤ 3 := by
    by_contra hgt
    have hpow : 19 ^ 4 ≤ 19 ^ e19 := Nat.pow_le_pow_right (by omega) (by omega)
    have h7 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 54621 hpow) h31g) hp1g) hp2g) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 54621 * 19 ^ 4 * 31 * 131 * 137 * 139 * 149 * 151) h7) hn_lt
  have he31_le : e31 ≤ 2 := by
    by_contra hgt
    have hpow : 31 ^ 3 ≤ 31 ^ e31 := Nat.pow_le_pow_right (by omega) (by omega)
    have h7 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 54621 h19g) hpow) hp1g) hp2g) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 54621 * 19 * 31 ^ 3 * 131 * 137 * 139 * 149 * 151) h7) hn_lt
  have ha1_le : a1 ≤ 2 := by
    by_contra hgt
    have hpow : 131 ^ 3 ≤ p1 ^ a1 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ a1)) (Nat.pow_le_pow_left hp1_131 a1)
    have h5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hpow) hp2g) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 32171769 * 131 ^ 3 * 137 * 139 * 149 * 151) h5) hn_lt
  have ha2_le : a2 ≤ 2 := by
    by_contra hgt
    have hpow : 137 ^ 3 ≤ p2 ^ a2 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ a2)) (Nat.pow_le_pow_left hp2_137 a2)
    have h5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hpow) hp3g) hp4g) hp5g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 32171769 * 131 * 137 ^ 3 * 139 * 149 * 151) h5) hn_lt
  have ha3_le : a3 ≤ 2 := by
    by_contra hgt
    have hpow : 139 ^ 3 ≤ p3 ^ a3 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ a3)) (Nat.pow_le_pow_left hp3_139 a3)
    have h5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) hpow) hp4g) hp5g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 32171769 * 131 * 137 * 139 ^ 3 * 149 * 151) h5) hn_lt
  have ha4_le : a4 ≤ 2 := by
    by_contra hgt
    have hpow : 149 ^ 3 ≤ p4 ^ a4 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ a4)) (Nat.pow_le_pow_left hp4_149 a4)
    have h5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) hp3g) hpow) hp5g
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 32171769 * 131 * 137 * 139 * 149 ^ 3 * 151) h5) hn_lt
  have ha5_le : a5 ≤ 2 := by
    by_contra hgt
    have hpow : 151 ^ 3 ≤ p5 ^ a5 := le_trans (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ a5)) (Nat.pow_le_pow_left hp5_151 a5)
    have h5 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hB_ge hp1g) hp2g) hp3g) hp4g) hpow
    exact not_lt_of_ge (le_trans (by decide : LIMIT ≤ 32171769 * 131 * 137 * 139 * 149 * 151 ^ 3) h5) hn_lt
  have hdB : PrefDvd B := ⟨
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 9 ∣ 54621) _) _,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 7 ∣ 54621) _) _,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 17 ∣ 54621) _) _,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 19 (Nat.ne_of_gt he19)) _) _,
    dvd_mul_of_dvd_right (dvd_pow_self 31 (Nat.ne_of_gt he31)) _⟩
  have hdn : PrefDvd (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) :=
    ((((hdB.mul_right _).mul_right _).mul_right _).mul_right _).mul_right _
  have hnbB : badAlways sB = false :=
    not_badAlways_of_dvd_sigma hDelta hΔ hdn
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _) _) _)
  have hnot_lim : ¬ (LIMIT ≤ B * 131 * 137 * 139 * 149 * 151) :=
    not_le.mpr (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left B hp1g) hp2g) hp3g) hp4g) hp5g) hn_lt)
  have hnot_def : ¬ (2 * B ≤ sB) := not_le.mpr hB_def
  have hsB_gt14 : 14 < sB := by
    have h1 : 98240 ≤ 98240 * sigmaPE 19 e19 := Nat.le_mul_of_pos_right 98240 (sigmaPE_pos 19 e19)
    have h2 : 98240 ≤ sB := le_trans h1 (Nat.le_mul_of_pos_right _ (sigmaPE_pos 31 e31))
    exact lt_of_lt_of_le (by decide : 14 < 98240) h2
  have hckP : checkPrefix e19 e31 = true := by
    rcases eq_1_3 he19 he19_le with rfl | rfl | rfl <;>
    rcases eq_1_2 he31 he31_le with rfl | rfl
    · exact p11_ok
    · exact p12_ok
    · exact p21_ok
    · exact p22_ok
    · exact p31_ok
    · exact p32_ok
  unfold checkPrefix at hckP
  change (if LIMIT ≤ B * 131 * 137 * 139 * 149 * 151 then true
    else if 2 * B ≤ sB then true
    else if badAlways sB = true then true
    else checkB B sB) = true at hckP
  simp only [hnot_lim, hnot_def, hnbB, Bool.false_eq_true, ↓reduceIte] at hckP
  exact checkB_sound hckP hp1_131 hp1_p hp1_odd ha1 ha1_le hp12 hp2_137 hp2_p hp2_odd ha2 ha2_le
    hp23 hp3_139 hp3_p hp3_odd ha3 ha3_le hp34 hp4_149 hp4_p hp4_odd ha4 ha4_le
    hp45 hp5_p ha5 ha5_le hB_pos hsB_gt14 hn_lt hM1_def hM2_def hM3_def hM4_def hM4p5_def hdB hDelta hΔ

/- ### Part 4: Extracting proper-divisor deficiencies and assembling `h2_proof` -/

private lemma extract_defs {e19 e31 p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (hp1_131 : 131 ≤ p1) (hp1_p : p1.Prime) (ha1 : 1 ≤ a1)
    (hp12 : p1 + 2 ≤ p2) (hp2_p : p2.Prime) (ha2 : 1 ≤ a2)
    (hp23 : p2 + 2 ≤ p3) (hp3_p : p3.Prime) (ha3 : 1 ≤ a3)
    (hp34 : p3 + 2 ≤ p4) (hp4_p : p4.Prime) (ha4 : 1 ≤ a4)
    (hp45 : p4 + 2 ≤ p5) (hp5_p : p5.Prime) (ha5 : 1 ≤ a5)
    (hPrim : ∀ d ∈ (54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5).properDivisors, d.Deficient) :
    (98240 * sigmaPE 19 e19 * sigmaPE 31 e31 < 2 * (54621 * 19 ^ e19 * 31 ^ e31)) ∧
    (98240 * sigmaPE 19 e19 * sigmaPE 31 e31 * sigmaPE p1 a1 <
      2 * (54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1)) ∧
    (98240 * sigmaPE 19 e19 * sigmaPE 31 e31 * sigmaPE p1 a1 * sigmaPE p2 a2 <
      2 * (54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2)) ∧
    (98240 * sigmaPE 19 e19 * sigmaPE 31 e31 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 <
      2 * (54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3)) ∧
    (98240 * sigmaPE 19 e19 * sigmaPE 31 e31 * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4)) ∧
    (2 ≤ a5 → 98240 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (p5 + 1) <
      2 * (54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5)) := by
  set B := 54621 * 19 ^ e19 * 31 ^ e31
  set sB := 98240 * sigmaPE 19 e19 * sigmaPE 31 e31
  set n := B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  have hB_pos : 0 < B := by positivity
  have hp1_gt1 : 2 ≤ p1 ^ a1 := le_trans (by omega : 2 ≤ p1) (by simpa using Nat.pow_le_pow_right (by omega : 0 < p1) ha1)
  have hp2_gt1 : 2 ≤ p2 ^ a2 := le_trans (by omega : 2 ≤ p2) (by simpa using Nat.pow_le_pow_right (by omega : 0 < p2) ha2)
  have hp3_gt1 : 2 ≤ p3 ^ a3 := le_trans (by omega : 2 ≤ p3) (by simpa using Nat.pow_le_pow_right (by omega : 0 < p3) ha3)
  have hp4_gt1 : 2 ≤ p4 ^ a4 := le_trans (by omega : 2 ≤ p4) (by simpa using Nat.pow_le_pow_right (by omega : 0 < p4) ha4)
  have hp5_gt1 : 2 ≤ p5 ^ a5 := le_trans (by omega : 2 ≤ p5) (by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) ha5)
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
  have h98240 : sigmaPE 3 3 * sigmaPE 7 1 * sigmaPE 17 2 = 98240 := by decide
  have hprB : ∀ x ∈ [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31)], x.1.Prime := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hpwB : [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31)].Pairwise (fun x y => x.1 < y.1) := by
    simp
  have hB_def : sB < 2 * B := by
    have h := def_of_list [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31)] hprB hpwB
      ⟨p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by dsimp only [n, B]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring⟩
      (by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have heq : 3 ^ 3 * (7 ^ 1 * (17 ^ 2 * (19 ^ e19 * 31 ^ e31))) = B := by dsimp only [B]; ring
        rw [heq]
        have htail : 1 < p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
          have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1_gt1 hp2_gt1) hp3_gt1) hp4_gt1) hp5_gt1
          omega
        calc B < B * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := lt_mul_of_one_lt_right hB_pos htail
          _ = n := by dsimp only [n]; ring)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    have hs : sigmaPE 3 3 * (sigmaPE 7 1 * (sigmaPE 17 2 * (sigmaPE 19 e19 * sigmaPE 31 e31))) = sB := by
      dsimp only [sB]; rw [← h98240]; ring
    have hb : 3 ^ 3 * (7 ^ 1 * (17 ^ 2 * (19 ^ e19 * 31 ^ e31))) = B := by dsimp only [B]; ring
    rwa [hs, hb] at h
  have hM1_def : sB * sigmaPE p1 a1 < 2 * (B * p1 ^ a1) := by
    have hpr : ∀ x ∈ [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31), (p1, a1)], x.1.Prime := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact hp1_p
    have hpw : [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31), (p1, a1)].Pairwise (fun x y => x.1 < y.1) := by
      simp; omega
    have h := def_of_list [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31), (p1, a1)] hpr hpw
      ⟨p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by dsimp only [n, B]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring⟩
      (by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have heq : 3 ^ 3 * (7 ^ 1 * (17 ^ 2 * (19 ^ e19 * (31 ^ e31 * p1 ^ a1)))) = B * p1 ^ a1 := by dsimp only [B]; ring
        rw [heq]
        have hpos : 0 < B * p1 ^ a1 := Nat.mul_pos hB_pos (by omega)
        have htail : 1 < p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
          have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp2_gt1 hp3_gt1) hp4_gt1) hp5_gt1
          omega
        calc B * p1 ^ a1 < (B * p1 ^ a1) * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := lt_mul_of_one_lt_right hpos htail
          _ = n := by dsimp only [n]; ring)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    have hs : sigmaPE 3 3 * (sigmaPE 7 1 * (sigmaPE 17 2 * (sigmaPE 19 e19 * (sigmaPE 31 e31 * sigmaPE p1 a1)))) =
        sB * sigmaPE p1 a1 := by dsimp only [sB]; rw [← h98240]; ring
    have hb : 3 ^ 3 * (7 ^ 1 * (17 ^ 2 * (19 ^ e19 * (31 ^ e31 * p1 ^ a1)))) = B * p1 ^ a1 := by dsimp only [B]; ring
    rwa [hs, hb] at h
  have hM2_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 < 2 * (B * p1 ^ a1 * p2 ^ a2) := by
    have hpr : ∀ x ∈ [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31), (p1, a1), (p2, a2)], x.1.Prime := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact hp1_p
      · exact hp2_p
    have hpw : [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31), (p1, a1), (p2, a2)].Pairwise (fun x y => x.1 < y.1) := by
      simp; omega
    have h := def_of_list [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31), (p1, a1), (p2, a2)] hpr hpw
      ⟨p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by dsimp only [n, B]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring⟩
      (by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have heq : 3 ^ 3 * (7 ^ 1 * (17 ^ 2 * (19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * p2 ^ a2))))) = B * p1 ^ a1 * p2 ^ a2 := by dsimp only [B]; ring
        rw [heq]
        have hpos : 0 < B * p1 ^ a1 * p2 ^ a2 := Nat.mul_pos (Nat.mul_pos hB_pos (by omega)) (by omega)
        have htail : 1 < p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
          have := Nat.mul_le_mul (Nat.mul_le_mul hp3_gt1 hp4_gt1) hp5_gt1
          omega
        calc B * p1 ^ a1 * p2 ^ a2 < (B * p1 ^ a1 * p2 ^ a2) * (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := lt_mul_of_one_lt_right hpos htail
          _ = n := by dsimp only [n]; ring)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    have hs : sigmaPE 3 3 * (sigmaPE 7 1 * (sigmaPE 17 2 * (sigmaPE 19 e19 * (sigmaPE 31 e31 * (sigmaPE p1 a1 * sigmaPE p2 a2))))) =
        sB * sigmaPE p1 a1 * sigmaPE p2 a2 := by dsimp only [sB]; rw [← h98240]; ring
    have hb : 3 ^ 3 * (7 ^ 1 * (17 ^ 2 * (19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * p2 ^ a2))))) = B * p1 ^ a1 * p2 ^ a2 := by dsimp only [B]; ring
    rwa [hs, hb] at h
  have hM3_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) := by
    have hpr : ∀ x ∈ [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31), (p1, a1), (p2, a2), (p3, a3)], x.1.Prime := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact hp1_p
      · exact hp2_p
      · exact hp3_p
    have hpw : [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31), (p1, a1), (p2, a2), (p3, a3)].Pairwise (fun x y => x.1 < y.1) := by
      simp; omega
    have h := def_of_list [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31), (p1, a1), (p2, a2), (p3, a3)] hpr hpw
      ⟨p4 ^ a4 * p5 ^ a5, by dsimp only [n, B]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring⟩
      (by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have heq : 3 ^ 3 * (7 ^ 1 * (17 ^ 2 * (19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3)))))) = B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by dsimp only [B]; ring
        rw [heq]
        have hpos : 0 < B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hB_pos (by omega)) (by omega)) (by omega)
        have htail : 1 < p4 ^ a4 * p5 ^ a5 := by
          have := Nat.mul_le_mul hp4_gt1 hp5_gt1
          omega
        calc B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 < (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) * (p4 ^ a4 * p5 ^ a5) := lt_mul_of_one_lt_right hpos htail
          _ = n := by dsimp only [n]; ring)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    have hs : sigmaPE 3 3 * (sigmaPE 7 1 * (sigmaPE 17 2 * (sigmaPE 19 e19 * (sigmaPE 31 e31 * (sigmaPE p1 a1 * (sigmaPE p2 a2 * sigmaPE p3 a3)))))) =
        sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by dsimp only [sB]; rw [← h98240]; ring
    have hb : 3 ^ 3 * (7 ^ 1 * (17 ^ 2 * (19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * (p2 ^ a2 * p3 ^ a3)))))) = B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := by dsimp only [B]; ring
    rwa [hs, hb] at h
  have hM4_def : sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 <
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) := by
    have hpr : ∀ x ∈ [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31), (p1, a1), (p2, a2), (p3, a3), (p4, a4)], x.1.Prime := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact hp1_p
      · exact hp2_p
      · exact hp3_p
      · exact hp4_p
    have hpw : [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31), (p1, a1), (p2, a2), (p3, a3), (p4, a4)].Pairwise (fun x y => x.1 < y.1) := by
      simp; omega
    have h := def_of_list [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31), (p1, a1), (p2, a2), (p3, a3), (p4, a4)] hpr hpw
      ⟨p5 ^ a5, by dsimp only [n, B]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring⟩
      (by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have heq : 3 ^ 3 * (7 ^ 1 * (17 ^ 2 * (19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))))))) =
            B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by dsimp only [B]; ring
        rw [heq]
        have hpos : 0 < B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hB_pos (by omega)) (by omega)) (by omega)) (by omega)
        exact lt_mul_of_one_lt_right hpos (by omega : 1 < p5 ^ a5))
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
    have hs : sigmaPE 3 3 * (sigmaPE 7 1 * (sigmaPE 17 2 * (sigmaPE 19 e19 * (sigmaPE 31 e31 * (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * sigmaPE p4 a4))))))) =
        sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 := by dsimp only [sB]; rw [← h98240]; ring
    have hb : 3 ^ 3 * (7 ^ 1 * (17 ^ 2 * (19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * p4 ^ a4))))))) =
        B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := by dsimp only [B]; ring
    rwa [hs, hb] at h
  have hM4p5_def : 2 ≤ a5 → sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (p5 + 1) <
      2 * (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5) := by
    intro ha5_2
    have hpr : ∀ x ∈ [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31), (p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, 1)], x.1.Prime := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · norm_num
      · exact hp1_p
      · exact hp2_p
      · exact hp3_p
      · exact hp4_p
      · exact hp5_p
    have hpw : [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31), (p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, 1)].Pairwise (fun x y => x.1 < y.1) := by
      simp; omega
    have hpow_split : p5 ^ a5 = p5 * p5 ^ (a5 - 1) := by
      rw [← pow_succ', show a5 - 1 + 1 = a5 by omega]
    have hp5_rem_gt1 : 1 < p5 ^ (a5 - 1) := by
      have : p5 ≤ p5 ^ (a5 - 1) := by simpa using Nat.pow_le_pow_right (by omega : 0 < p5) (by omega : 1 ≤ a5 - 1)
      omega
    have h := def_of_list [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31), (p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, 1)] hpr hpw
      ⟨p5 ^ (a5 - 1), by dsimp only [n, B]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]; rw [hpow_split]; ring⟩
      (by
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one]
        have heq : 3 ^ 3 * (7 * (17 ^ 2 * (19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * (p4 ^ a4 * p5)))))))) =
            B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 := by dsimp only [B]; ring
        rw [heq]
        have hpos : 0 < B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hB_pos (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
        calc B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5
            < (B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5) * p5 ^ (a5 - 1) := lt_mul_of_one_lt_right hpos hp5_rem_gt1
          _ = n := by dsimp only [n]; rw [hpow_split]; ring)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_one, sigmaPE_one] at h
    have h98240' : sigmaPE 3 3 * (1 + 7) * sigmaPE 17 2 = 98240 := by decide
    have hs : sigmaPE 3 3 * ((1 + 7) * (sigmaPE 17 2 * (sigmaPE 19 e19 * (sigmaPE 31 e31 *
        (sigmaPE p1 a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * (sigmaPE p4 a4 * (1 + p5))))))))) =
        sB * sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * (p5 + 1) := by
      dsimp only [sB]; rw [← h98240']; ring
    have hb : 3 ^ 3 * (7 * (17 ^ 2 * (19 ^ e19 * (31 ^ e31 * (p1 ^ a1 * (p2 ^ a2 * (p3 ^ a3 * (p4 ^ a4 * p5)))))))) =
        B * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 := by dsimp only [B]; ring
    rwa [hs, hb] at h
  exact ⟨hB_def, hM1_def, hM2_def, hM3_def, hM4_def, hM4p5_def⟩

private theorem h2_proof : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ ⟨hAllPr, hAllPw⟩
  dsimp only
  intro hn_lt hWeird hPrim
  -- Unpack xs (5 prefix slots)
  rcases hxs with _ | ⟨hs3, hxs⟩
  rcases hxs with _ | ⟨hs7, hxs⟩
  rcases hxs with _ | ⟨hs17, hxs⟩
  rcases hxs with _ | ⟨hs19, hxs⟩
  rcases hxs with _ | ⟨hs31, hxs⟩
  cases hxs
  rename_i x3 x7 x17 x19 x31
  rcases x3 with ⟨p3_, e3⟩; rcases x7 with ⟨p7_, e7⟩; rcases x17 with ⟨p17_, e17⟩
  rcases x19 with ⟨p19_, e19⟩; rcases x31 with ⟨p31_, e31⟩
  rcases hs3 with ⟨_, rfl, _, he3_eq⟩; have he3 : e3 = 3 := (he3_eq rfl).symm; subst he3
  rcases hs7 with ⟨_, rfl, _, he7_eq⟩; have he7 : e7 = 1 := (he7_eq rfl).symm; subst he7
  rcases hs17 with ⟨_, rfl, _, he17_eq⟩; have he17 : e17 = 2 := (he17_eq rfl).symm; subst he17
  rcases hs19 with ⟨_, rfl, he19, _⟩
  rcases hs31 with ⟨_, rfl, he31, _⟩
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
  set L : List (ℕ × ℕ) := [(3, 3), (7, 1), (17, 2), (19, e19), (31, e31), (p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5)]
  have hn_eq : (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod =
      54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
    dsimp only [L]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
  set n := 54621 * 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5
  change (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod < LIMIT at hn_lt
  change Nat.Weird (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod at hWeird
  change ∀ d ∈ Nat.properDivisors (L.map fun x : ℕ × ℕ => x.1 ^ x.2).prod, Nat.Deficient d at hPrim
  rw [hn_eq] at hn_lt hWeird hPrim
  have hsum_eq : ∑ d ∈ n.divisors, d =
      98240 * sigmaPE 19 e19 * sigmaPE 31 e31 *
        sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 := by
    have hs := sum_divisors_eq_prod_sigmaPE L hAllPr hAllPw
    rw [hn_eq] at hs
    have h98240 : sigmaPE 3 3 * sigmaPE 7 1 * sigmaPE 17 2 = 98240 := by decide
    rw [hs]; dsimp only [L]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← h98240]; ring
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
  -- Case 1: Δ ≥ 24 → Pseudoperfect via certified [24, S - 24] lifting
  by_cases h24 : 24 ≤ Δ
  · exact hNotPP (close_ge24 he19 he31 hp1_131 hp1_p hp1_odd ha1 hp12 hp2_137 hp2_p ha2
      hp23 hp3_139 hp3_p ha3 hp34 hp4_149 hp4_p ha4 hp45 hp5_151 hp5_p ha5 hn_lt hsum_eq hDelta hΔ_pos h24)
  -- Case 2: Δ < 24; since 4 ∣ 98240 ∣ σ(n) and Odd n, Δ % 4 = 2 → Δ ∈ {2, 6, 10, 14, 18, 22}
  have h4_sig : 4 ∣ ∑ d ∈ n.divisors, d := by
    rw [hsum_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (by decide : 4 ∣ 98240) _) _) _) _) _) _) _
  have hn_odd : Odd n := by
    dsimp only [n]
    have h54621 : Odd 54621 := ⟨27310, by norm_num⟩
    have h19 : Odd (19 ^ e19) := Odd.pow ⟨9, by norm_num⟩
    have h31 : Odd (31 ^ e31) := Odd.pow ⟨15, by norm_num⟩
    exact ((((((h54621.mul h19).mul h31).mul (hp1_odd.pow)).mul (hp2_odd.pow)).mul (hp3_odd.pow)).mul (hp4_odd.pow)).mul (hp5_odd.pow)
  have hΔ_mod4 : Δ % 4 = 2 := by
    rcases h4_sig with ⟨q, hq⟩
    rcases hn_odd with ⟨m, hm⟩
    omega
  -- Close {10, 18, 22} via explicit two-divisor witnesses from 54621 ∣ n
  have h54621_dvd : 54621 ∣ n :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl 54621) _) _) _) _) _) _) _
  have hn_gt54621 : 54621 < n := by
    have h19g : 19 ≤ 19 ^ e19 := by simpa using Nat.pow_le_pow_right (by omega : 0 < 19) he19
    have htail : 1 < 19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
      have : 19 ≤ 19 ^ e19 * (31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) :=
        le_trans h19g (Nat.le_mul_of_pos_right _ (by positivity))
      have heq : 19 ^ e19 * (31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) =
          19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by ring
      omega
    calc 54621 < 54621 * (19 ^ e19 * 31 ^ e31 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) :=
        lt_mul_of_one_lt_right (by omega) htail
      _ = n := by dsimp only [n]; ring
  have close_pair : ∀ (x y : ℕ), x ≠ y → x ∣ 54621 → y ∣ 54621 → x < 54621 → y < 54621 → x + y = Δ → False := by
    intro x y hne hx hy hxlt hylt hxy
    refine hNotPP (pseudoperfect_of_complement hn_pos hDelta {x, y} ?_ ?_)
    · intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rw [Nat.mem_properDivisors]
      rcases hd with rfl | rfl
      · exact ⟨dvd_trans hx h54621_dvd, lt_trans hxlt hn_gt54621⟩
      · exact ⟨dvd_trans hy h54621_dvd, lt_trans hylt hn_gt54621⟩
    · simp only [Finset.sum_pair hne]; exact hxy
  have hΔ_cases : Δ = 2 ∨ Δ = 6 ∨ Δ = 10 ∨ Δ = 14 ∨ Δ = 18 ∨ Δ = 22 := by omega
  have hΔ_bad : Δ = 2 ∨ Δ = 6 ∨ Δ = 14 := by
    rcases hΔ_cases with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd (close_pair 1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)) id
    · exact Or.inr (Or.inr h)
    · exact absurd (close_pair 1 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)) id
    · exact absurd (close_pair 1 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)) id
  obtain ⟨hB_def, hM1_def, hM2_def, hM3_def, hM4_def, hM4p5_def⟩ :=
    extract_defs hp1_131 hp1_p ha1 hp12 hp2_p ha2 hp23 hp3_p ha3 hp34 hp4_p ha4 hp45 hp5_p ha5 hPrim
  have hDelta' : 98240 * sigmaPE 19 e19 * sigmaPE 31 e31 *
      sigmaPE p1 a1 * sigmaPE p2 a2 * sigmaPE p3 a3 * sigmaPE p4 a4 * sigmaPE p5 a5 = 2 * n + Δ := by
    rw [← hsum_eq]; exact hDelta
  exact close_bad_delta he19 he31 hp1_131 hp1_p hp1_odd ha1 hp12 hp2_137 hp2_p hp2_odd ha2
    hp23 hp3_139 hp3_p hp3_odd ha3 hp34 hp4_149 hp4_p hp4_odd ha4 hp45 hp5_151 hp5_p ha5
    hn_lt hB_def hM1_def hM2_def hM3_def hM4_def hM4p5_def hDelta' hΔ_bad

end Erdos470Cutoff129H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := Erdos470Cutoff129H2.h2_proof
