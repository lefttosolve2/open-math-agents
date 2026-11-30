import OMAReductions.R_oeis_a330718_R1_H1_R1
import Mathlib

-- Step oeis-a330718.R1.H1.R1.H3: hypothesis H3 of reduction oeis-a330718.R1.H1.R1 (consecutive levels agree)

/-!
Step `oeis-a330718.R1.H1.R1.H3`: for a prime `p ≥ 5` and `K ≥ 2`,
`p S(p^(K+1)) ≡ S(p^K) (mod p^4)`, `S(n) = ∑_{k=1}^n (2^k - 2)/k`. (We prove `mod p^(K+2)`.)

Elementary proof:
* `lv_ident`: `S(n) = ∑ C(n,k)/k - H_n` (from `∑_{k≤n} C(n,k)/k = ∑_{k≤n} (2^k - 1)/k`).
* `lv_split` (`N = p^K`): `p S(pN) - S(N) = ∑_{j≤N} (C(pN,pj) - C(N,j))/j + p ∑_{p∤k≤pN} (C(pN,k) - 1)/k`.
* `lv_unit`: `p^(K+1) ∣ C(p^(K+1),k)` for `p ∤ k`; the harmonic part by pairing `k ↔ p^(K+1) - k`.
* `lv_ratio`: `C(p(a+b),pb) = C(a+b,b) ∏_{i≤pa, p∤i} (pb+i)/i`.
* `lv_Rsq` (reflection `i ↦ pa - i`): `R^2 = ∏ (1 + p^2 b (a+b)/(i(pa-i)))`.
* `lv_term`: `R ≡ 1 (mod p)`, so `v(R - 1) ≥ K + 2 + v(j)` and each top term has `v ≥ K + 2`.
-/

namespace OMA.LevelsA330718

theorem cg_add {p : ℕ} [Fact p.Prime] {m : ℤ} {x y : ℚ} (hx : x = 0 ∨ m ≤ padicValRat p x)
    (hy : y = 0 ∨ m ≤ padicValRat p y) : x + y = 0 ∨ m ≤ padicValRat p (x + y) := by
  rcases hx with hx | hx
  · subst hx; simpa using hy
  rcases hy with hy | hy
  · subst hy; simpa using Or.inr hx
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  exact Or.inr (le_trans (le_min hx hy) (padicValRat.min_le_padicValRat_add hxy))

theorem cg_neg {p : ℕ} [Fact p.Prime] {m : ℤ} {x : ℚ} (hx : x = 0 ∨ m ≤ padicValRat p x) :
    -x = 0 ∨ m ≤ padicValRat p (-x) := by
  rcases hx with hx | hx
  · left; simp [hx]
  · right; rwa [padicValRat.neg]

theorem cg_sub {p : ℕ} [Fact p.Prime] {m : ℤ} {x y : ℚ} (hx : x = 0 ∨ m ≤ padicValRat p x)
    (hy : y = 0 ∨ m ≤ padicValRat p y) : x - y = 0 ∨ m ≤ padicValRat p (x - y) := by
  rw [sub_eq_add_neg]; exact cg_add hx (cg_neg hy)

theorem cg_mul {p : ℕ} [Fact p.Prime] {m n : ℤ} {x y : ℚ} (hx : x = 0 ∨ m ≤ padicValRat p x)
    (hy : y = 0 ∨ n ≤ padicValRat p y) : x * y = 0 ∨ m + n ≤ padicValRat p (x * y) := by
  rcases hx with hx | hx
  · left; simp [hx]
  rcases hy with hy | hy
  · left; simp [hy]
  by_cases hx0 : x = 0
  · left; simp [hx0]
  by_cases hy0 : y = 0
  · left; simp [hy0]
  right; rw [padicValRat.mul hx0 hy0]; omega

theorem cg_mono {p : ℕ} {m n : ℤ} {x : ℚ} (h : x = 0 ∨ m ≤ padicValRat p x) (hnm : n ≤ m) :
    x = 0 ∨ n ≤ padicValRat p x := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (le_trans hnm h)

theorem cg_ppow {p : ℕ} [hp : Fact p.Prime] (k : ℤ) :
    ((p : ℚ) ^ k) = 0 ∨ k ≤ padicValRat p ((p : ℚ) ^ k) := by
  right
  have h1 : 1 < p := hp.out.one_lt
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [padicValRat.zpow, padicValRat.self h1]; simp

theorem cg_nat {p : ℕ} [Fact p.Prime] (n : ℕ) : (n : ℚ) = 0 ∨ 0 ≤ padicValRat p (n : ℚ) := by
  right; rw [padicValRat.of_nat]; exact_mod_cast Nat.zero_le _

theorem cg_ppow' {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ((p : ℚ) ^ k) = 0 ∨ (k : ℤ) ≤ padicValRat p ((p : ℚ) ^ k) := by
  have := cg_ppow (p := p) (k : ℤ)
  simpa [zpow_natCast] using this

theorem cg_divp {p : ℕ} [hp : Fact p.Prime] {m : ℤ} {x : ℚ} (k : ℕ)
    (h : x = 0 ∨ m ≤ padicValRat p x) : x / (p : ℚ) ^ k = 0 ∨ m - k ≤ padicValRat p (x / (p : ℚ) ^ k) := by
  have e : x / (p : ℚ) ^ k = x * (p : ℚ) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
  rw [e]
  have := cg_mul h (cg_ppow (p := p) (-(k : ℤ)))
  rw [← sub_eq_add_neg] at this
  exact this

theorem cg_inv {p : ℕ} [hp : Fact p.Prime] (n : ℕ) (hn : ¬ p ∣ n) :
    padicValRat p ((1 : ℚ) / n) = 0 := by
  rw [one_div, padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hn]; simp


theorem cg_sum {p : ℕ} [Fact p.Prime] {m : ℤ} (s : Finset ℕ) (g : ℕ → ℚ)
    (h : ∀ i ∈ s, g i = 0 ∨ m ≤ padicValRat p (g i)) :
    (∑ i ∈ s, g i) = 0 ∨ m ≤ padicValRat p (∑ i ∈ s, g i) :=
  Finset.sum_induction g (fun x => x = 0 ∨ m ≤ padicValRat p x) (fun _ _ ha hb => cg_add ha hb)
    (Or.inl rfl) h

theorem lva_Icc (n : ℕ) (f : ℕ → ℚ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem lva_step (n : ℕ) (x : ℚ) :
    ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℚ) * x ^ (k + 1) / ((k + 1 : ℕ) : ℚ) =
      ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℚ) * x ^ (k + 1) / ((k + 1 : ℕ) : ℚ)
      + ((1 + x) ^ (n + 1) - 1) / ((n + 1 : ℕ) : ℚ) := by
  have hn0 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hb : (1 + x) ^ (n + 1) - 1 =
      ∑ k ∈ Finset.range (n + 1), ((n + 1).choose (k + 1) : ℚ) * x ^ (k + 1) := by
    rw [add_comm, add_pow, Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
    ring_nf
  have e1 : ∀ k ∈ Finset.range (n + 1),
      ((n + 1).choose (k + 1) : ℚ) * x ^ (k + 1) / ((k + 1 : ℕ) : ℚ) =
        (n.choose (k + 1) : ℚ) * x ^ (k + 1) / ((k + 1 : ℕ) : ℚ)
        + ((n + 1).choose (k + 1) : ℚ) * x ^ (k + 1) / ((n + 1 : ℕ) : ℚ) := by
    intro k _
    have hk0 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h1 : ((n + 1).choose (k + 1) : ℚ) = n.choose k + n.choose (k + 1) := by
      rw [Nat.choose_succ_succ]; push_cast; ring
    have h2 : ((n + 1 : ℕ) : ℚ) * n.choose k = ((n + 1).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    rw [div_add_div _ _ hk0 hn0, div_eq_div_iff hk0 (mul_ne_zero hk0 hn0)]
    rw [h1] at h2 ⊢
    linear_combination (x ^ (k + 1) * ((k + 1 : ℕ) : ℚ)) * h2
  rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_range_succ, hb,
    Finset.sum_div, Nat.choose_succ_self]
  simp

theorem lva_gr (n : ℕ) (x : ℚ) :
    ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℚ) * x ^ k / k =
      ∑ j ∈ Finset.Icc 1 n, ((1 + x) ^ j - 1) / j := by
  rw [lva_Icc, lva_Icc]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lva_step, ih, Finset.sum_range_succ]

theorem lva_mult (p N : ℕ) (hp : 0 < p) (f : ℕ → ℚ) :
    ∑ k ∈ (Finset.Icc 1 (p * N)).filter (fun k => p ∣ k), f k = ∑ j ∈ Finset.Icc 1 N, f (p * j) := by
  symm
  apply Finset.sum_nbij' (fun j => p * j) (fun k => k / p)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    refine ⟨⟨?_, Nat.mul_le_mul_left p hj.2⟩, dvd_mul_right p j⟩
    nlinarith
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨⟨h1, h2⟩, c, rfl⟩ := hk
    rw [Nat.mul_div_cancel_left c hp]
    constructor
    · rcases Nat.eq_zero_or_pos c with h | h
      · subst h; simp at h1
      · exact h
    · exact Nat.le_of_mul_le_mul_left h2 hp
  · intro j _
    simp [Nat.mul_div_cancel_left j hp]
  · intro k hk
    simp only [Finset.mem_filter] at hk
    exact Nat.mul_div_cancel' hk.2
  · intro j _
    rfl

/-- `S(n) = B(n) - H(n)`, `B(n) = ∑ C(n,k)/k`. -/
theorem lv_ident (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((2 : ℚ) ^ k - 2) / k =
      (∑ k ∈ Finset.Icc 1 n, (n.choose k : ℚ) / k) - ∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / k := by
  have h := lva_gr n 1
  simp only [one_pow, mul_one] at h
  rw [h, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Exact split of `p S(pN) - S(N)`. -/
theorem lv_split (p N : ℕ) (hp : p.Prime) :
    (p : ℚ) * (∑ k ∈ Finset.Icc 1 (p * N), ((2 : ℚ) ^ k - 2) / k)
      - (∑ k ∈ Finset.Icc 1 N, ((2 : ℚ) ^ k - 2) / k) =
    (∑ j ∈ Finset.Icc 1 N, (((p * N).choose (p * j) : ℚ) - (N.choose j : ℚ)) / j)
      + (p : ℚ) * ∑ k ∈ (Finset.Icc 1 (p * N)).filter (fun k => ¬ p ∣ k),
          (((p * N).choose k : ℚ) - 1) / k := by
  have e : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, ((2 : ℚ) ^ k - 2) / k =
      ∑ k ∈ Finset.Icc 1 n, ((n.choose k : ℚ) - 1) / k := by
    intro n
    rw [lv_ident, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [e, e, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p * N)) (fun k => p ∣ k),
    lva_mult p N hp.pos, mul_add, Finset.mul_sum (Finset.Icc 1 N), add_sub_right_comm,
    ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj0 : (j : ℚ) ≠ 0 := by
    have := (Finset.mem_Icc.1 hj).1
    exact_mod_cast (show j ≠ 0 by omega)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  push_cast
  field_simp
  ring

/-- The `p`-free part: `p ∑_{p ∤ k ≤ p^(K+1)} (C(p^(K+1),k) - 1)/k ≡ 0 (mod p^(K+2))`. -/
theorem lv_unit (p K : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    let X : ℚ := (p : ℚ) * ∑ k ∈ (Finset.Icc 1 (p * p ^ K)).filter (fun k => ¬ p ∣ k),
          (((p * p ^ K).choose k : ℚ) - 1) / k
    X = 0 ∨ ((K : ℤ) + 2) ≤ padicValRat p X := by
  dsimp only
  have := Fact.mk hp
  set M := p * p ^ K with hM
  set F := (Finset.Icc 1 M).filter (fun k => ¬ p ∣ k) with hF
  have hMq : (M : ℚ) = (p : ℚ) ^ (K + 1) := by rw [hM]; push_cast; ring
  have hpM : p ∣ M := dvd_mul_right p _
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (by rw [hM]; exact mul_ne_zero hp.ne_zero (pow_ne_zero _ hp.ne_zero))
  have hmem : ∀ k ∈ F, 1 ≤ k ∧ k < M ∧ ¬ p ∣ k := by
    intro k hk
    rw [hF, Finset.mem_filter, Finset.mem_Icc] at hk
    refine ⟨hk.1.1, lt_of_le_of_ne hk.1.2 ?_, hk.2⟩
    rintro rfl
    exact hk.2 hpM
  have hinv : ∀ k ∈ F, (1 : ℚ) / k = 0 ∨ (0 : ℤ) ≤ padicValRat p ((1 : ℚ) / k) := by
    intro k hk
    exact Or.inr (cg_inv k (hmem k hk).2.2).ge
  -- (i) binomial part
  have hC : ∀ k ∈ F, (M.choose k : ℚ) / k = 0 ∨ ((K : ℤ) + 1) ≤ padicValRat p ((M.choose k : ℚ) / k) := by
    intro k hk
    obtain ⟨hk1, hkM, hkp⟩ := hmem k hk
    have hcop : Nat.Coprime (p ^ (K + 1)) k :=
      Nat.Coprime.pow_left (K + 1) ((Nat.Prime.coprime_iff_not_dvd hp).2 hkp)
    have hdvd : p ^ (K + 1) ∣ M.choose k * k := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have h := Nat.add_one_mul_choose_eq (M - 1) m
      rw [Nat.sub_add_cancel hM1] at h
      rw [← h]
      exact Dvd.dvd.mul_right (by rw [hM, pow_succ, mul_comm]) _
    obtain ⟨c, hc⟩ := Nat.Coprime.dvd_of_dvd_mul_right hcop hdvd
    have e : (M.choose k : ℚ) / k = (p : ℚ) ^ (K + 1) * ((c : ℚ) * ((1 : ℚ) / k)) := by
      rw [hc]; push_cast; ring
    rw [e]
    have := cg_mul (cg_ppow' (p := p) (K + 1)) (cg_mul (cg_nat (p := p) c) (hinv k hk))
    refine cg_mono this ?_
    push_cast; omega
  -- (ii) harmonic part
  have hrefl : ∑ k ∈ F, (1 : ℚ) / ((M - k : ℕ) : ℚ) = ∑ k ∈ F, (1 : ℚ) / k := by
    apply Finset.sum_nbij' (fun k => M - k) (fun k => M - k)
    · intro k hk
      have hk' := hmem k hk
      rw [hF, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro hd
      apply hk'.2.2
      have := Nat.dvd_sub hpM hd
      rwa [Nat.sub_sub_self (by omega)] at this
    · intro k hk
      have hk' := hmem k hk
      rw [hF, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro hd
      apply hk'.2.2
      have := Nat.dvd_sub hpM hd
      rwa [Nat.sub_sub_self (by omega)] at this
    · intro k hk
      have hk' := hmem k hk
      omega
    · intro k hk
      have hk' := hmem k hk
      omega
    · intro k _
      rfl
  have h2T : 2 * ∑ k ∈ F, (1 : ℚ) / k =
      ∑ k ∈ F, (p : ℚ) ^ (K + 1) * (((1 : ℚ) / k) * ((1 : ℚ) / ((M - k : ℕ) : ℚ))) := by
    rw [two_mul]
    nth_rewrite 2 [← hrefl]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := hmem k hk
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hmk0 : ((M - k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show M - k ≠ 0 by omega)
    rw [← hMq]
    have hc : ((M - k : ℕ) : ℚ) = (M : ℚ) - k := by push_cast [Nat.cast_sub hk'.2.1.le]; ring
    field_simp
    rw [hc]
    ring
  have hT2 : (2 * ∑ k ∈ F, (1 : ℚ) / k) = 0 ∨ ((K : ℤ) + 1) ≤ padicValRat p (2 * ∑ k ∈ F, (1 : ℚ) / k) := by
    rw [h2T]
    apply cg_sum
    intro k hk
    have hk' := hmem k hk
    have hd : ¬ p ∣ M - k := by
      intro hd
      apply hk'.2.2
      have := Nat.dvd_sub hpM hd
      rwa [Nat.sub_sub_self (by omega)] at this
    have := cg_mul (cg_ppow' (p := p) (K + 1))
      (cg_mul (hinv k hk) (Or.inr (cg_inv (p := p) (M - k) hd).ge))
    refine cg_mono this ?_
    push_cast; omega
  have hp2 : ¬ p ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have hT : (∑ k ∈ F, (1 : ℚ) / k) = 0 ∨ ((K : ℤ) + 1) ≤ padicValRat p (∑ k ∈ F, (1 : ℚ) / k) := by
    have e : (∑ k ∈ F, (1 : ℚ) / k) = (1 : ℚ) / ((2 : ℕ) : ℚ) * (2 * ∑ k ∈ F, (1 : ℚ) / k) := by
      push_cast; ring
    rw [e]
    have := cg_mul (Or.inr (cg_inv (p := p) 2 hp2).ge) hT2
    refine cg_mono this ?_
    omega
  have hS : (∑ k ∈ F, ((M.choose k : ℚ) - 1) / k) = 0 ∨
      ((K : ℤ) + 1) ≤ padicValRat p (∑ k ∈ F, ((M.choose k : ℚ) - 1) / k) := by
    have e : (∑ k ∈ F, ((M.choose k : ℚ) - 1) / k) =
        (∑ k ∈ F, (M.choose k : ℚ) / k) - ∑ k ∈ F, (1 : ℚ) / k := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [e]
    exact cg_sub (cg_sum F _ hC) hT
  have hp1 : (p : ℚ) = 0 ∨ (1 : ℤ) ≤ padicValRat p (p : ℚ) := by
    simpa using cg_ppow' (p := p) 1
  have := cg_mul hp1 hS
  refine cg_mono this ?_
  omega

theorem lvb_choose (m n : ℕ) :
    (((m + n).choose n : ℕ) : ℚ) = ∏ i ∈ Finset.Icc 1 n, ((m : ℚ) + i) / i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← ih]
    have h := Nat.add_one_mul_choose_eq (m + n) n
    have e : m + (n + 1) = m + n + 1 := by omega
    rw [e]
    have h' : ((m + n + 1 : ℕ) : ℚ) * ((m + n).choose n : ℕ) =
        (((m + n + 1).choose (n + 1) : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ) := by exact_mod_cast h
    have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast at h' hn ⊢
    field_simp
    linarith

/-- `C(p(a+b), pb) = C(a+b, b) ∏_{i ≤ pa, p ∤ i} (pb + i)/i`. -/
theorem lv_ratio (p a b : ℕ) (hp : p.Prime) :
    (((p * (a + b)).choose (p * b) : ℕ) : ℚ) = ((a + b).choose b : ℚ) *
      ∏ i ∈ (Finset.Icc 1 (p * a)).filter (fun i => ¬ p ∣ i), (((p * b : ℕ) : ℚ) + i) / i := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have e1 : p * (a + b) = p * b + p * a := by ring
  rw [e1, Nat.choose_symm_add, lvb_choose,
    ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (p * a)) (fun i => p ∣ i)]
  congr 1
  symm
  rw [show (a + b).choose b = (b + a).choose a by rw [add_comm a b]; exact Nat.choose_symm_add,
    lvb_choose]
  apply Finset.prod_nbij' (fun t => p * t) (fun i => i / p)
  · intro t ht
    simp only [Finset.mem_Icc, Finset.mem_filter] at ht ⊢
    refine ⟨⟨by simpa using Nat.mul_le_mul hp1 ht.1, Nat.mul_le_mul_left p ht.2⟩, dvd_mul_right p t⟩
  · intro i hi
    simp only [Finset.mem_Icc, Finset.mem_filter] at hi ⊢
    obtain ⟨⟨h1, h2⟩, ⟨t, rfl⟩⟩ := hi
    rw [Nat.mul_div_cancel_left t (by omega)]
    refine ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos t with h | h
      · subst h; simp at h1
      · omega
    · exact Nat.le_of_mul_le_mul_left h2 (by omega)
  · intro t _
    exact Nat.mul_div_cancel_left t (by omega)
  · intro i hi
    simp only [Finset.mem_Icc, Finset.mem_filter] at hi
    exact Nat.mul_div_cancel' hi.2
  · intro t ht
    simp only [Finset.mem_Icc] at ht
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have ht0 : (t : ℚ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    push_cast
    field_simp

/-- Reflection `i ↦ pa - i`: `R^2 = ∏ (1 + p^2 b (a+b) / (i (pa - i)))`. -/
theorem lv_Rsq (p a b : ℕ) (hp : p.Prime) :
    (∏ i ∈ (Finset.Icc 1 (p * a)).filter (fun i => ¬ p ∣ i), (((p * b : ℕ) : ℚ) + i) / i) ^ 2 =
      ∏ i ∈ (Finset.Icc 1 (p * a)).filter (fun i => ¬ p ∣ i),
        (1 + (p : ℚ) ^ 2 * b * (a + b) / ((i : ℚ) * ((p * a : ℕ) - i))) := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  set F := (Finset.Icc 1 (p * a)).filter (fun i => ¬ p ∣ i) with hF
  have memF : ∀ i, i ∈ F ↔ (1 ≤ i ∧ i ≤ p * a) ∧ ¬ p ∣ i := by
    intro i; simp [hF, Finset.mem_filter, Finset.mem_Icc]
  have refl : ∀ i ∈ F, p * a - i ∈ F := by
    intro i hi
    rw [memF] at hi ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    have hne : i ≠ p * a := by
      rintro rfl; exact h3 (dvd_mul_right p a)
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro hd
    apply h3
    have := Nat.dvd_sub (dvd_mul_right p a) hd
    rwa [Nat.sub_sub_self h2] at this
  have hR : ∏ i ∈ F, (((p * b : ℕ) : ℚ) + i) / i =
      ∏ i ∈ F, (((p * b : ℕ) : ℚ) + ((p * a - i : ℕ) : ℚ)) / ((p * a - i : ℕ) : ℚ) := by
    apply Finset.prod_nbij' (fun i => p * a - i) (fun i => p * a - i)
    · intro i hi; exact refl i hi
    · intro i hi; exact refl i hi
    · intro i hi
      rw [memF] at hi
      omega
    · intro i hi
      rw [memF] at hi
      omega
    · intro i hi
      rw [memF] at hi
      rw [Nat.sub_sub_self hi.1.2]
  rw [sq]
  nth_rewrite 2 [hR]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hi' := hi
  rw [memF] at hi
  obtain ⟨⟨h1, h2⟩, h3⟩ := hi
  have hne : i ≠ p * a := by
    rintro rfl; exact h3 (dvd_mul_right p a)
  rw [Nat.cast_sub h2]
  have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  have hd0 : ((p * a : ℕ) : ℚ) - i ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (Ne.symm hne)
  push_cast at hd0 ⊢
  field_simp
  ring

theorem lvc_prod {p : ℕ} [Fact p.Prime] {m : ℤ} (hm : 0 ≤ m) (s : Finset ℕ) (x : ℕ → ℚ)
    (h : ∀ i ∈ s, x i = 0 ∨ m ≤ padicValRat p (x i)) :
    (∏ i ∈ s, (1 + x i)) - 1 = 0 ∨ m ≤ padicValRat p ((∏ i ∈ s, (1 + x i)) - 1) := by
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _; left; simp
  intro a s ha ih h
  rw [Finset.prod_insert ha]
  have hs := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
  have hx := h a (Finset.mem_insert_self a s)
  have e : (1 + x a) * (∏ i ∈ s, (1 + x i)) - 1
      = ((∏ i ∈ s, (1 + x i)) - 1) + x a + x a * ((∏ i ∈ s, (1 + x i)) - 1) := by ring
  rw [e]
  exact cg_add (cg_add hs hx) (cg_mono (cg_mul hx hs) (by omega))

theorem lvc_two {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p) : padicValRat p (2 : ℚ) = 0 := by
  have e : ((2 : ℕ) : ℚ) = 2 := by norm_num
  rw [← e, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd]
  · simp
  · intro hd; have := Nat.le_of_dvd (by norm_num) hd; omega

/-- Each top-level term: `(C(pN, pj) - C(N, j))/j ≡ 0 (mod p^(K+2))` for `N = p^K`, `1 ≤ j ≤ N`. -/
theorem lv_term (p K j : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hj : j ∈ Finset.Icc 1 (p ^ K)) :
    let X : ℚ := (((p * p ^ K).choose (p * j) : ℚ) - ((p ^ K).choose j : ℚ)) / j
    X = 0 ∨ ((K : ℤ) + 2) ≤ padicValRat p X := by
  dsimp only
  haveI := Fact.mk hp
  obtain ⟨hj1, hjN⟩ := Finset.mem_Icc.mp hj
  obtain ⟨a, ha⟩ : ∃ a, a + j = p ^ K := ⟨p ^ K - j, by omega⟩
  have hq : (a : ℚ) + j = (p : ℚ) ^ K := by exact_mod_cast ha
  have hrat := lv_ratio p a j hp
  have hsq := lv_Rsq p a j hp
  rw [ha] at hrat
  generalize hRd : (∏ i ∈ (Finset.Icc 1 (p * a)).filter (fun i => ¬ p ∣ i),
    (((p * j : ℕ) : ℚ) + i) / i) = R at hrat hsq
  have hR1 : R - 1 = 0 ∨ (1 : ℤ) ≤ padicValRat p (R - 1) := by
    rw [← hRd]
    have e : (∏ i ∈ (Finset.Icc 1 (p * a)).filter (fun i => ¬ p ∣ i),
        (((p * j : ℕ) : ℚ) + i) / i) = ∏ i ∈ (Finset.Icc 1 (p * a)).filter (fun i => ¬ p ∣ i),
        (1 + (p : ℚ) ^ 1 * j * (1 / (i : ℚ))) := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hi1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
      have : (i : ℚ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
      push_cast; field_simp; ring
    rw [e]
    apply lvc_prod (by norm_num)
    intro i hi
    have hpi := (Finset.mem_filter.mp hi).2
    have hinv : (1 / (i : ℚ)) = 0 ∨ (0 : ℤ) ≤ padicValRat p (1 / (i : ℚ)) :=
      Or.inr (le_of_eq (cg_inv i hpi).symm)
    exact cg_mono (cg_mul (cg_mul (cg_ppow' (p := p) 1) (cg_nat (p := p) j)) hinv) (by norm_num)
  have hvj : (0 : ℤ) ≤ padicValRat p (j : ℚ) := by
    rw [padicValRat.of_nat]; exact_mod_cast Nat.zero_le _
  have hR2 : R ^ 2 - 1 = 0 ∨ (K : ℤ) + 2 + padicValRat p (j : ℚ) ≤ padicValRat p (R ^ 2 - 1) := by
    rw [hsq]
    apply lvc_prod (by omega)
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
    have hpi := (Finset.mem_filter.mp hi).2
    have hpi' : ¬ p ∣ p * a - i := fun hd => hpi (by
      exact (Nat.dvd_add_right hd).mp (by rw [Nat.sub_add_cancel hi2]; exact dvd_mul_right p a))
    have hlt : i < p * a := by
      rcases Nat.lt_or_ge i (p * a) with h | h
      · exact h
      · exact absurd (show p ∣ i by rw [show i = p * a by omega]; exact dvd_mul_right p a) hpi
    have hne : ((p * a - i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p * a - i ≠ 0)
    have hi0 : (i : ℚ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
    rw [Nat.cast_sub hi2] at hne
    have e : (p : ℚ) ^ 2 * j * (a + j) / ((i : ℚ) * ((p * a : ℕ) - i)) =
        (p : ℚ) ^ (2 + K) * j * (1 / (i : ℚ)) * (1 / ((p * a - i : ℕ) : ℚ)) := by
      rw [Nat.cast_sub hi2, hq]; field_simp; ring
    rw [e]
    have hinv1 : (1 / (i : ℚ)) = 0 ∨ (0 : ℤ) ≤ padicValRat p (1 / (i : ℚ)) :=
      Or.inr (le_of_eq (cg_inv i hpi).symm)
    have hinv2 : (1 / ((p * a - i : ℕ) : ℚ)) = 0 ∨
        (0 : ℤ) ≤ padicValRat p (1 / ((p * a - i : ℕ) : ℚ)) :=
      Or.inr (le_of_eq (cg_inv _ hpi').symm)
    have hjj : (j : ℚ) = 0 ∨ padicValRat p (j : ℚ) ≤ padicValRat p (j : ℚ) := Or.inr le_rfl
    exact cg_mono (cg_mul (cg_mul (cg_mul (cg_ppow' (p := p) (2 + K)) hjj) hinv1) hinv2)
      (by push_cast; linarith)
  have hX : (((p * p ^ K).choose (p * j) : ℚ) - ((p ^ K).choose j : ℚ)) / j =
      ((p ^ K).choose j : ℚ) * (R - 1) * (1 / (j : ℚ)) := by
    rw [hrat]; ring
  rw [hX]
  by_cases hy : R - 1 = 0
  · left; rw [hy]; simp
  have h1 : (1 : ℤ) ≤ padicValRat p (R - 1) := by
    rcases hR1 with h | h
    · exact absurd h hy
    · exact h
  have h2v := lvc_two (p := p) h5
  have e2 : R + 1 = 2 + (R - 1) := by ring
  have hR1ne : R + 1 ≠ 0 := by
    intro h0
    have : R - 1 = -2 := by linarith
    rw [this, padicValRat.neg, h2v] at h1
    omega
  have hv0 : padicValRat p (R + 1) = 0 := by
    rw [e2, padicValRat.add_eq_of_lt (by rw [← e2]; exact hR1ne) (by norm_num) hy (by omega), h2v]
  have hmul : R ^ 2 - 1 = (R - 1) * (R + 1) := by ring
  have h3 : (K : ℤ) + 2 + padicValRat p (j : ℚ) ≤ padicValRat p (R - 1) := by
    rcases hR2 with h | h
    · rw [hmul] at h; exact absurd h (mul_ne_zero hy hR1ne)
    · rw [hmul, padicValRat.mul hy hR1ne, hv0, add_zero] at h; exact h
  have hinv : padicValRat p (1 / (j : ℚ)) = -padicValRat p (j : ℚ) := by
    rw [one_div, padicValRat.inv]
  exact cg_mono (cg_mul (cg_mul (cg_nat (p := p) _) (Or.inr h3)) (Or.inr (le_of_eq hinv.symm)))
    (by linarith)

theorem lv_main : OMA.R_oeis_a330718_R1_H1_R1.H3 := by
  intro p K hp h5 hK
  haveI := Fact.mk hp
  rw [pow_succ', lv_split p (p ^ K) hp]
  refine cg_mono (m := (K : ℤ) + 2) ?_ (by omega)
  refine cg_add ?_ ?_
  · refine cg_sum _ _ ?_
    intro j hj
    exact lv_term p K j hp h5 hj
  · exact lv_unit p K hp h5

end OMA.LevelsA330718

theorem OMA.solution : OMA.R_oeis_a330718_R1_H1_R1.H3 := by
  exact OMA.LevelsA330718.lv_main
