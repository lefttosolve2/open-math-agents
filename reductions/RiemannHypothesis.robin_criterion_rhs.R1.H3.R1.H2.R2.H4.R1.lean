import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2
import Mathlib

/-!
# Unconditional Elimination of the Lower Prime-Sum Conjunct `B(H)` (`74,500 ≤ H`)

Reduces `RiemannHypothesis.robin_criterion_rhs.R1.H3.R1.H2.R2.H4` to:
* `H1`: Chebyshev's unconditional prime-sum lower bound `∀ n ≥ 360, (905/1000) * n ≤ θ(n)`,
* `H2`: The pure 1D Mertens-Robin upper bound `A(H)` for `74,500 ≤ H`.
-/

namespace OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1

open Real Finset
open scoped BigOperators

private noncomputable def θNat (n : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ)

private lemma mem_primesLE_iff (n p : ℕ) : p ∈ Nat.primesLE n ↔ p ≤ n ∧ p.Prime := by
  simp [Nat.mem_primesLE]

private lemma primesLE_succ (m : ℕ) :
    Nat.primesLE (m + 1) = if (m + 1).Prime then insert (m + 1) (Nat.primesLE m) else Nat.primesLE m := by
  split_ifs with hp
  · ext p
    simp only [Finset.mem_insert, mem_primesLE_iff]
    constructor
    · rintro ⟨hle, hpp⟩
      by_cases heq : p = m + 1
      · exact Or.inl heq
      · exact Or.inr ⟨by omega, hpp⟩
    · rintro (rfl | ⟨hle, hpp⟩)
      · exact ⟨le_rfl, hp⟩
      · exact ⟨by omega, hpp⟩
  · ext p
    simp only [mem_primesLE_iff]
    constructor
    · rintro ⟨hle, hpp⟩
      by_cases heq : p = m + 1
      · subst heq; exact absurd hpp hp
      · exact ⟨by omega, hpp⟩
    · rintro ⟨hle, hpp⟩
      exact ⟨by omega, hpp⟩

private lemma sum_primesLE_succ (m : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (m + 1), f p =
      (∑ p ∈ Nat.primesLE m, f p) + if (m + 1).Prime then f (m + 1) else 0 := by
  rw [primesLE_succ]
  split_ifs with hp
  · have hnot : m + 1 ∉ Nat.primesLE m := by
      rw [mem_primesLE_iff]; omega
    rw [Finset.sum_insert hnot, add_comm]
  · simp

private lemma abel_prime_lower {a : ℕ} (k : ℕ) (g : ℕ → ℝ) (c : ℝ)
    (_hc : 0 ≤ c)
    (hg_nn : ∀ n, 2 ≤ n → 0 ≤ g n)
    (hg_anti : ∀ m n, 2 ≤ m → m ≤ n → g n ≤ g m)
    (hth : ∀ n, a ≤ n → n ≤ a + k → c * (n : ℝ) ≤ θNat n)
    (ha2 : 2 ≤ a) :
    c * ((a : ℝ) * g a + ∑ j ∈ Finset.Ico a (a + k), g (j + 1)) ≤
      ∑ p ∈ Nat.primesLE (a + k), Real.log (p : ℝ) * g p := by
  suffices hphi :
      c * ((a : ℝ) * g a + (∑ j ∈ Finset.Ico a (a + k), g (j + 1)) - ((a + k : ℕ) : ℝ) * g (a + k)) ≤
        (∑ p ∈ Nat.primesLE (a + k), Real.log (p : ℝ) * g p) - θNat (a + k) * g (a + k) by
    have htop : c * ((a + k : ℕ) : ℝ) * g (a + k) ≤ θNat (a + k) * g (a + k) :=
      mul_le_mul_of_nonneg_right (hth (a + k) (by omega) le_rfl) (hg_nn (a + k) (by omega))
    linarith
  induction k with
  | zero =>
    simp only [Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
    have h0 : θNat a * g a ≤ ∑ p ∈ Nat.primesLE a, Real.log (p : ℝ) * g p := by
      unfold θNat
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [mem_primesLE_iff] at hp
      have hp2 : 2 ≤ p := hp.2.two_le
      have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.one_le)
      exact mul_le_mul_of_nonneg_left (hg_anti p a hp2 hp.1) hlp
    linarith
  | succ m ih =>
    have ih' := ih (fun n h1 h2 => hth n h1 (by omega))
    have hstep_f := sum_primesLE_succ (a + m) (fun p => Real.log (p : ℝ) * g p)
    have hstep_th : θNat (a + m + 1) = θNat (a + m) + if (a + m + 1).Prime then Real.log ((a + m + 1 : ℕ) : ℝ) else 0 := by
      unfold θNat; exact sum_primesLE_succ (a + m) (fun p => Real.log (p : ℝ))
    have hdiff_rhs :
        ((∑ p ∈ Nat.primesLE (a + m + 1), Real.log (p : ℝ) * g p) - θNat (a + m + 1) * g (a + m + 1)) -
        ((∑ p ∈ Nat.primesLE (a + m), Real.log (p : ℝ) * g p) - θNat (a + m) * g (a + m)) =
        θNat (a + m) * (g (a + m) - g (a + m + 1)) := by
      rw [hstep_f, hstep_th]
      split_ifs <;> ring
    have hico : ∑ j ∈ Finset.Ico a (a + (m + 1)), g (j + 1) =
        (∑ j ∈ Finset.Ico a (a + m), g (j + 1)) + g (a + m + 1) := by
      rw [show a + (m + 1) = (a + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    have hdg : 0 ≤ g (a + m) - g (a + m + 1) :=
      sub_nonneg.mpr (hg_anti (a + m) (a + m + 1) (by omega) (by omega))
    have hthm : c * ((a + m : ℕ) : ℝ) ≤ θNat (a + m) := hth (a + m) (by omega) (by omega)
    have hstep_ge : c * ((a + m : ℕ) : ℝ) * (g (a + m) - g (a + m + 1)) ≤
        θNat (a + m) * (g (a + m) - g (a + m + 1)) :=
      mul_le_mul_of_nonneg_right hthm hdg
    have hcast : ((a + (m + 1) : ℕ) : ℝ) = ((a + m : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hico, hcast]
    have hEq_step : a + (m + 1) = a + m + 1 := by omega
    rw [hEq_step] at *
    linarith

private lemma tele_inv_sq_block {A B : ℕ} (hAB : A ≤ B) :
    1 / ((A : ℝ) + 1) - 1 / ((B : ℝ) + 1) ≤
      ∑ j ∈ Finset.Ico A B, 1 / (((j + 1 : ℕ) : ℝ) ^ 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hAB
  induction d with
  | zero => simp
  | succ k ih =>
    have ih' := ih (Nat.le_add_right A k)
    rw [show A + (k + 1) = (A + k) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    set x : ℝ := (A + k : ℕ) + 1
    have hx_pos : 0 < x := by positivity
    have hx1_pos : 0 < x + 1 := by positivity
    have hcast1 : (((A + k + 1 : ℕ) : ℝ)) = x := by dsimp [x]; push_cast; ring
    have hterm : 1 / x - 1 / (x + 1) ≤ 1 / (x ^ 2) := by
      rw [div_sub_div _ _ hx_pos.ne' hx1_pos.ne', div_le_div_iff₀ (mul_pos hx_pos hx1_pos) (pow_pos hx_pos 2)]
      nlinarith
    rw [hcast1]
    linarith

private lemma log_74500_gt : (56 : ℝ) / 5 < Real.log 74500 := by
  rw [lt_log_iff_exp_lt (by norm_num)]
  have hexp1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hp5 : (Real.exp (56 / 5 : ℝ)) ^ 5 = (Real.exp 1) ^ 56 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hpow : (Real.exp 1) ^ 56 < (74500 : ℝ) ^ 5 := by
    calc (Real.exp 1) ^ 56
        < (2.7182818286 : ℝ) ^ 56 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by decide)
      _ < (74500 : ℝ) ^ 5 := by norm_num
  by_contra! hge
  have hge5 : (74500 : ℝ) ^ 5 ≤ (Real.exp (56 / 5 : ℝ)) ^ 5 :=
    pow_le_pow_left₀ (by norm_num) hge 5
  linarith

private lemma log_two_lt_7_10 : Real.log 2 < (7 : ℝ) / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 5
  simp_rw [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma sqrt2_lt : Real.sqrt 2 < (1414214 : ℝ) / 1000000 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

private lemma log_mul_sqrt_bound {H : ℝ} (hH : 74500 ≤ H) {a b : ℕ} (hb : 0 < b) {u : ℝ}
    (hexp : Real.sqrt 2 * (a : ℝ) / (b : ℝ) * (387 / 386 : ℝ) ≤ Real.exp u)
    (B : ℕ) (hB : B = (a * (⌊Real.sqrt (2 * H)⌋₊ + 1)) / b) (hBpos : 0 < B) :
    Real.log (B : ℝ) ≤ Real.log H / 2 + u := by
  set S := Real.sqrt (2 * H)
  have hS386 : (386 : ℝ) ≤ S := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hp1_le : ((⌊S⌋₊ + 1 : ℕ) : ℝ) ≤ (387 / 386 : ℝ) * S := by
    have hf : (⌊S⌋₊ : ℝ) ≤ S := Nat.floor_le (by positivity)
    push_cast; linarith
  have hBle : (B : ℝ) ≤ ((a : ℝ) / (b : ℝ)) * ((387 / 386 : ℝ) * S) := by
    rw [hB]
    have hdiv : (((a * (⌊S⌋₊ + 1)) / b : ℕ) : ℝ) ≤ ((a * (⌊S⌋₊ + 1) : ℕ) : ℝ) / (b : ℝ) :=
      Nat.cast_div_le
    refine hdiv.trans ?_
    rw [Nat.cast_mul, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left hp1_le (by positivity)
  have hSH : S = Real.sqrt 2 * Real.sqrt H := Real.sqrt_mul (by norm_num) H
  have hBle2 : (B : ℝ) ≤ Real.exp u * Real.sqrt H := by
    refine hBle.trans ?_
    rw [hSH]
    have hsq_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr (by linarith)
    have hrew : ((a : ℝ) / (b : ℝ)) * ((387 / 386 : ℝ) * (Real.sqrt 2 * Real.sqrt H)) =
        (Real.sqrt 2 * (a : ℝ) / (b : ℝ) * (387 / 386 : ℝ)) * Real.sqrt H := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hexp hsq_pos.le
  have hlog_le := Real.log_le_log (by positivity) hBle2
  rw [Real.log_mul (Real.exp_pos u).ne' (Real.sqrt_pos.mpr (by linarith)).ne',
      Real.log_exp, Real.log_sqrt (by linarith)] at hlog_le
  linarith

private lemma exp_lower_4 {u : ℝ} (hu : 0 ≤ u) :
    1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 5
  simp_rw [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_uk_bound {a b : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hpoly : (1414214 : ℝ) / 1000000 * (a : ℝ) / (b : ℝ) * (387 / 386 : ℝ) ≤
      (1 + u / 16 + (u / 16) ^ 2 / 2 + (u / 16) ^ 3 / 6 + (u / 16) ^ 4 / 24) ^ 16) :
    Real.sqrt 2 * (a : ℝ) / (b : ℝ) * (387 / 386 : ℝ) ≤ Real.exp u := by
  have hs2 := sqrt2_lt.le
  have h1 : Real.sqrt 2 * (a : ℝ) / (b : ℝ) * (387 / 386 : ℝ) ≤
      (1414214 : ℝ) / 1000000 * (a : ℝ) / (b : ℝ) * (387 / 386 : ℝ) := by
    gcongr
  have he16 : (Real.exp (u / 16)) ^ 16 = Real.exp u := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [← he16]
  exact h1.trans (hpoly.trans (pow_le_pow_left₀ (by positivity) (exp_lower_4 (by linarith)) 16))

private lemma frac_L_mono {L L0 u : ℝ} (hL0 : 0 < L0) (hL : L0 ≤ L) (hu : 0 ≤ u) :
    L0 / (L0 / 2 + u) ≤ L / (L / 2 + u) := by
  have hd0 : 0 < L0 / 2 + u := by linarith
  have hd : 0 < L / 2 + u := by linarith
  rw [div_le_div_iff₀ hd0 hd]
  nlinarith

private lemma block_term_lower {H : ℝ} (hH : 74500 ≤ H) {a0 b0 a1 b1 : ℕ} {u c0 c1 : ℝ}
    (hb0 : 0 < b0) (hb1 : 0 < b1)
    (hc0 : ((a0 : ℝ) / (b0 : ℝ)) * (387 / 386 : ℝ) + 1 / 386 = c0)
    (hc1 : (a1 : ℝ) / (b1 : ℝ) = c1)
    (hc_lt : c0 < c1)
    (hB0_pos : 1 ≤ (a0 * (⌊Real.sqrt (2 * H)⌋₊ + 1)) / b0)
    (hB_le : (a0 * (⌊Real.sqrt (2 * H)⌋₊ + 1)) / b0 ≤ (a1 * (⌊Real.sqrt (2 * H)⌋₊ + 1)) / b1)
    (hu_nn : 0 ≤ u)
    (hexp : Real.sqrt 2 * (a1 : ℝ) / (b1 : ℝ) * (387 / 386 : ℝ) ≤ Real.exp u) :
    ((1 / c0 - 1 / c1) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + u))) / (Real.sqrt (2 * H) * Real.log H) ≤
      ∑ j ∈ Finset.Ico ((a0 * (⌊Real.sqrt (2 * H)⌋₊ + 1)) / b0) ((a1 * (⌊Real.sqrt (2 * H)⌋₊ + 1)) / b1),
        1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ)) := by
  set S := Real.sqrt (2 * H)
  set L := Real.log H
  set p1 := ⌊S⌋₊ + 1
  set B0 := (a0 * p1) / b0
  set B1 := (a1 * p1) / b1
  have hS386 : (386 : ℝ) ≤ S := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hL_gt : (56 : ℝ) / 5 < L := lt_of_lt_of_le log_74500_gt (Real.log_le_log (by norm_num) hH)
  have hS_pos : 0 < S := by linarith
  have hL_pos : 0 < L := by linarith
  have hp1_gt : S < (p1 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one S
  have hp1_le : (p1 : ℝ) ≤ (387 / 386 : ℝ) * S := by
    have hf : (⌊S⌋₊ : ℝ) ≤ S := Nat.floor_le hS_pos.le
    dsimp [p1]; push_cast; linarith
  have hc0_pos : 0 < c0 := by rw [← hc0]; positivity
  have hc1_pos : 0 < c1 := by linarith
  have hB1_gt : c1 * S < (B1 : ℝ) + 1 := by
    rw [← hc1]
    have hdiv_nat : a1 * p1 < (B1 + 1) * b1 := by
      dsimp [B1]
      have hlt := Nat.lt_div_mul_add (a := a1 * p1) hb1
      linarith
    have hdiv : ((a1 * p1 : ℕ) : ℝ) < ((B1 : ℝ) + 1) * (b1 : ℝ) := by exact_mod_cast hdiv_nat
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by exact_mod_cast hb1)]
    have ha1_pos : (0 : ℝ) < a1 := by
      rcases Nat.eq_zero_or_pos a1 with rfl | hpos
      · simp at hc1; linarith
      · exact_mod_cast hpos
    have h1 : (a1 : ℝ) * S ≤ (a1 : ℝ) * (p1 : ℝ) := mul_le_mul_of_nonneg_left hp1_gt.le ha1_pos.le
    push_cast at hdiv
    linarith
  have hB1_pos : 0 < B1 := by omega
  have hB0_le : (B0 : ℝ) + 1 ≤ c0 * S := by
    rw [← hc0]
    have hdiv : (B0 : ℝ) ≤ ((a0 * p1 : ℕ) : ℝ) / (b0 : ℝ) := Nat.cast_div_le
    have hmul : ((a0 * p1 : ℕ) : ℝ) / (b0 : ℝ) ≤ ((a0 : ℝ) / (b0 : ℝ)) * ((387 / 386 : ℝ) * S) := by
      rw [Nat.cast_mul, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left hp1_le (by positivity)
    linarith
  have hlog_B1 : Real.log (B1 : ℝ) ≤ L / 2 + u :=
    log_mul_sqrt_bound hH hb1 hexp B1 rfl hB1_pos
  have hLu_pos : 0 < L / 2 + u := by linarith
  have hsum_step1 :
      (∑ j ∈ Finset.Ico B0 B1, 1 / (((j + 1 : ℕ) : ℝ) ^ 2)) / (L / 2 + u) ≤
        ∑ j ∈ Finset.Ico B0 B1, 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hj2 : 2 ≤ j + 1 := by omega
    have hlog_pos : 0 < Real.log ((j + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < j + 1))
    have hlog_le : Real.log ((j + 1 : ℕ) : ℝ) ≤ L / 2 + u :=
      (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : j + 1 ≤ B1))).trans hlog_B1
    rw [div_div]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hlog_le (by positivity))
  have htele := tele_inv_sq_block hB_le
  have h1_B0 : 1 / (c0 * S) ≤ 1 / ((B0 : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hB0_le
  have h1_B1 : 1 / ((B1 : ℝ) + 1) ≤ 1 / (c1 * S) :=
    one_div_le_one_div_of_le (by positivity) hB1_gt.le
  have hdiff_S : (1 / c0 - 1 / c1) / S ≤ ∑ j ∈ Finset.Ico B0 B1, 1 / (((j + 1 : ℕ) : ℝ) ^ 2) := by
    have hrew : (1 / c0 - 1 / c1) / S = 1 / (c0 * S) - 1 / (c1 * S) := by field_simp
    linarith
  have hstep2 : ((1 / c0 - 1 / c1) / S) / (L / 2 + u) ≤
      (∑ j ∈ Finset.Ico B0 B1, 1 / (((j + 1 : ℕ) : ℝ) ^ 2)) / (L / 2 + u) :=
    div_le_div_of_nonneg_right hdiff_S hLu_pos.le
  have hmono := frac_L_mono (by norm_num : (0 : ℝ) < 56 / 5) hL_gt.le hu_nn
  have hdiff_pos : 0 ≤ 1 / c0 - 1 / c1 := sub_nonneg.mpr (one_div_le_one_div_of_le hc0_pos hc_lt.le)
  have hstep3 : ((1 / c0 - 1 / c1) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + u))) / (S * L) ≤
      ((1 / c0 - 1 / c1) / S) / (L / 2 + u) := by
    have hrew1 : ((1 / c0 - 1 / c1) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + u))) / (S * L) =
        ((1 / c0 - 1 / c1) / (S * L)) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + u)) := by ring
    have hrew2 : ((1 / c0 - 1 / c1) / S) / (L / 2 + u) =
        ((1 / c0 - 1 / c1) / (S * L)) * (L / (L / 2 + u)) := by
      field_simp [hS_pos.ne', hL_pos.ne', hLu_pos.ne']
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_left hmono (div_nonneg hdiff_pos (by positivity))
  exact (hstep3.trans hstep2).trans hsum_step1

def H1 : Prop :=
  ∀ n : ℕ, 360 ≤ n → (905 : ℝ) / 1000 * (n : ℝ) ≤ ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ)

def H2 : Prop :=
  ∀ H : ℝ, 74500 ≤ H →
    (∑ p ∈ Nat.primesLE ⌊H⌋₊, (-Real.log (1 - 1 / (p : ℝ)) - Real.log (p : ℝ) / (H * Real.log H))) +
      1 / (⌊H⌋₊ : ℝ) + H / (H * Real.log H) <
      eulerMascheroniConstant + Real.log (Real.log H) +
        (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹)

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2.H4 := by
  intro h_cheb h_up H hH
  refine ⟨h_up H hH, ?_⟩
  set S := Real.sqrt (2 * H)
  set L := Real.log H
  have hH_pos : 0 < H := by linarith
  have hS386 : (386 : ℝ) ≤ S := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hS_pos : 0 < S := by linarith
  have hL_gt : (56 : ℝ) / 5 < L := lt_of_lt_of_le log_74500_gt (Real.log_le_log (by norm_num) hH)
  have hL_pos : 0 < L := by linarith
  have hHL_pos : 0 < H * L := mul_pos hH_pos hL_pos
  set p0 : ℕ := ⌊(958 / 1000 : ℝ) * S⌋₊
  set p1 : ℕ := ⌊S⌋₊ + 1
  have hp0_gt : (958 / 1000 : ℝ) * S - 1 < (p0 : ℝ) := Nat.sub_one_lt_floor _
  have hp0_le : (p0 : ℝ) ≤ (958 / 1000 : ℝ) * S := Nat.floor_le (by positivity)
  have hp0_360 : 360 ≤ p0 := by
    have : (368 : ℝ) < (p0 : ℝ) := by linarith
    have hp0_lt : 368 < p0 := by exact_mod_cast this
    omega
  have hp1_gt : S < (p1 : ℝ) := by exact_mod_cast Nat.lt_floor_add_one S
  have hp1_le : (p1 : ℝ) ≤ (387 / 386 : ℝ) * S := by
    have hf : (⌊S⌋₊ : ℝ) ≤ S := Nat.floor_le hS_pos.le
    dsimp [p1]; push_cast; linarith
  have hp1_387 : 387 ≤ p1 := by
    have : (386 : ℝ) < (p1 : ℝ) := by linarith
    have hp1_lt : 386 < p1 := by exact_mod_cast this
    omega
  have hp0_lt_p1 : p0 < p1 := by
    have : (p0 : ℝ) < (p1 : ℝ) := by linarith
    exact_mod_cast this
  -- Define the 9 block endpoints B0..B8
  set B0 : ℕ := (1 * p1) / 1
  set B1 : ℕ := (5 * p1) / 4
  set B2 : ℕ := (3 * p1) / 2
  set B3 : ℕ := (2 * p1) / 1
  set B4 : ℕ := (3 * p1) / 1
  set B5 : ℕ := (5 * p1) / 1
  set B6 : ℕ := (10 * p1) / 1
  set B7 : ℕ := (25 * p1) / 1
  set B8 : ℕ := (60 * p1) / 1
  have hB8_le_half : B8 ≤ ⌊H / 2⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    have hB8_nat : B8 = 60 * p1 := by dsimp [B8]; omega
    have hB8_r : (B8 : ℝ) = 60 * (p1 : ℝ) := by rw [hB8_nat]; push_cast; ring
    rw [hB8_r]
    have h60 : 60 * (p1 : ℝ) ≤ 60 * ((387 / 386 : ℝ) * S) := by linarith only [hp1_le]
    have hS_div : S ≤ H / 122 := by
      dsimp [S]
      rw [Real.sqrt_le_left (by linarith only [hH])]
      nlinarith only [hH]
    linarith only [h60, hS_div, hH]
  -- Monotone function g
  let g : ℕ → ℝ := fun n => min (1 / (H * L)) (1 / ((n : ℝ) ^ 2 * Real.log (n : ℝ)))
  have hg_nn : ∀ n, 2 ≤ n → 0 ≤ g n := fun n hn => by
    dsimp [g]
    exact le_min (by positivity) (one_div_nonneg.mpr (mul_nonneg (by positivity)
      (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))))
  have hg_anti : ∀ m n, 2 ≤ m → m ≤ n → g n ≤ g m := fun m n hm2 hmn => by
    dsimp [g]
    refine min_le_min_left _ ?_
    have hlm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hln_ge : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hmn)
    have hsq_ge : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hmn) 2
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hsq_ge hln_ge hlm_pos.le (by positivity))
  -- Apply Abel summation on [p0, B8]
  have hp0_le_B8 : p0 ≤ B8 := by omega
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le hp0_le_B8
  have h_abel := abel_prime_lower (a := p0) K g (905 / 1000) (by norm_num) hg_nn hg_anti
    (fun n hn1 _ => h_cheb n (by omega)) (by omega)
  rw [← hK] at h_abel
  -- Subset from primesLE B8 to primesLE ⌊H / 2⌋₊
  have h_sub_sum : ∑ p ∈ Nat.primesLE B8, Real.log (p : ℝ) * g p ≤
      ∑ p ∈ Nat.primesLE ⌊H / 2⌋₊, min (Real.log (p : ℝ) / (H * L)) ((p : ℝ)⁻¹ ^ 2) := by
    have heq_p : ∀ p ∈ Nat.primesLE B8,
        Real.log (p : ℝ) * g p = min (Real.log (p : ℝ) / (H * L)) ((p : ℝ)⁻¹ ^ 2) := by
      intro p hp
      rw [mem_primesLE_iff] at hp
      have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.2.one_lt)
      dsimp [g]
      rw [mul_min_of_nonneg _ _ hlp.le]
      congr 1
      · ring
      · field_simp [hlp.ne']
    rw [Finset.sum_congr rfl heq_p]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      rw [mem_primesLE_iff] at hp ⊢
      exact ⟨hp.1.trans hB8_le_half, hp.2⟩
    · intro p hp _
      rw [mem_primesLE_iff] at hp
      exact le_min (div_nonneg (Real.log_nonneg (by exact_mod_cast hp.2.one_le)) hHL_pos.le) (by positivity)
  -- Check g p0 = 1 / (H * L)
  have hgp0 : g p0 = 1 / (H * L) := by
    dsimp [g]
    refine min_eq_left ?_
    have hsq_p0 : (p0 : ℝ) ^ 2 ≤ (958 / 1000 : ℝ) ^ 2 * (2 * H) := by
      have hsq : S ^ 2 = 2 * H := Real.sq_sqrt (by positivity)
      have h1 : (p0 : ℝ) ^ 2 ≤ ((958 / 1000 : ℝ) * S) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hp0_le 2
      have h2 : ((958 / 1000 : ℝ) * S) ^ 2 = (958 / 1000 : ℝ) ^ 2 * S ^ 2 := by ring
      rw [h2, hsq] at h1
      exact h1
    have hlog_p0 : Real.log (p0 : ℝ) ≤ (L + 7 / 10) / 2 := by
      have hp0_S : (p0 : ℝ) ≤ S := by linarith only [hp0_le, hS_pos]
      have hl1 : Real.log (p0 : ℝ) ≤ Real.log S :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < p0)) hp0_S
      have hlS : Real.log S = (Real.log 2 + L) / 2 := by
        dsimp [S]
        rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) hH_pos.ne']
      linarith only [hl1, hlS, log_two_lt_7_10]
    have hprod_p0 : (p0 : ℝ) ^ 2 * Real.log (p0 : ℝ) ≤ H * L := by
      have hlp0_nn : 0 ≤ Real.log (p0 : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p0))
      have hm := mul_le_mul hsq_p0 hlog_p0 hlp0_nn (by positivity)
      have hlin_L : (958 / 1000 : ℝ) ^ 2 * 2 * ((L + 7 / 10) / 2) ≤ L := by linarith only [hL_gt]
      have hHL_mul := mul_le_mul_of_nonneg_left hlin_L hH_pos.le
      have hrew_HL : H * ((958 / 1000 : ℝ) ^ 2 * 2 * ((L + 7 / 10) / 2)) =
          (958 / 1000 : ℝ) ^ 2 * (2 * H) * ((L + 7 / 10) / 2) := by ring
      rw [hrew_HL] at hHL_mul
      exact hm.trans hHL_mul
    exact one_div_le_one_div_of_le (mul_pos (by exact_mod_cast pow_pos (by omega : 0 < p0) 2)
      (Real.log_pos (by exact_mod_cast (by omega : 1 < p0)))) hprod_p0
  -- Check g (j + 1) on [p1, B8) equals 1 / ((j+1)^2 * log(j+1))
  have hg_above_p1 : ∀ j, p1 ≤ j → g (j + 1) = 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ)) := by
    intro j hj
    dsimp [g]
    refine min_eq_right ?_
    have hj_gt : S < ((j + 1 : ℕ) : ℝ) := by
      have hp1_le_j : (p1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : p1 ≤ j + 1)
      linarith only [hp1_gt, hp1_le_j]
    have hsq_gt : 2 * H < ((j + 1 : ℕ) : ℝ) ^ 2 := by
      have hsq : S ^ 2 = 2 * H := Real.sq_sqrt (by positivity)
      have hlt_sq : S ^ 2 < ((j + 1 : ℕ) : ℝ) ^ 2 := sq_lt_sq' (by linarith only [hS_pos, hj_gt]) hj_gt
      linarith only [hsq, hlt_sq]
    have hlog_gt : L / 2 < Real.log ((j + 1 : ℕ) : ℝ) := by
      have hlS : L / 2 < Real.log S := by
        dsimp [S]
        rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) hH_pos.ne']
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        linarith only [hl2]
      exact hlS.trans (Real.log_lt_log hS_pos hj_gt)
    have hprod_gt : H * L ≤ ((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ) := by
      have hm := mul_le_mul hsq_gt.le hlog_gt.le (by positivity) (by positivity)
      linarith only [hm]
    exact one_div_le_one_div_of_le hHL_pos hprod_gt
  -- Check g (j + 1) on [p0, p1) >= 1 / (p1^2 * log p1)
  have hlog_p1 : Real.log (p1 : ℝ) ≤ L / 2 + 36 / 100 := by
    refine log_mul_sqrt_bound (a := 1) (b := 1) hH (by decide : 0 < 1) ?_ p1 (by dsimp [p1, S]; omega) (by omega)
    refine exp_uk_bound (a := 1) (b := 1) (by norm_num) ?_
    norm_num
  have hmid_lower :
      ((417 / 10000 : ℝ) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 36 / 100))) / (S * L) ≤
        ∑ j ∈ Finset.Ico p0 p1, g (j + 1) := by
    have hcard : (Finset.Ico p0 p1).card = p1 - p0 := Nat.card_Ico p0 p1
    have hterm_ge : ∀ j ∈ Finset.Ico p0 p1, 1 / ((p1 : ℝ) ^ 2 * Real.log (p1 : ℝ)) ≤ g (j + 1) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hj_le : j + 1 ≤ p1 := by omega
      have hgp1 : g p1 = 1 / ((p1 : ℝ) ^ 2 * Real.log (p1 : ℝ)) := by
        dsimp [g]
        refine min_eq_right ?_
        have hsq_gt : 2 * H < (p1 : ℝ) ^ 2 := by
          have hsq : S ^ 2 = 2 * H := Real.sq_sqrt (by positivity)
          have hlt_sq : S ^ 2 < (p1 : ℝ) ^ 2 := sq_lt_sq' (by linarith only [hS_pos, hp1_gt]) hp1_gt
          linarith only [hsq, hlt_sq]
        have hlog_gt : L / 2 < Real.log (p1 : ℝ) := by
          have hlS : L / 2 < Real.log S := by
            dsimp [S]
            rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) hH_pos.ne']
            have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
            linarith only [hl2]
          exact hlS.trans (Real.log_lt_log hS_pos hp1_gt)
        have hprod_gt : H * L ≤ (p1 : ℝ) ^ 2 * Real.log (p1 : ℝ) := by
          have hm := mul_le_mul hsq_gt.le hlog_gt.le (by positivity) (by positivity)
          linarith only [hm]
        exact one_div_le_one_div_of_le hHL_pos hprod_gt
      rw [← hgp1]
      exact hg_anti (j + 1) p1 (by omega) hj_le
    have hsum_const : ((p1 - p0 : ℕ) : ℝ) * (1 / ((p1 : ℝ) ^ 2 * Real.log (p1 : ℝ))) ≤
        ∑ j ∈ Finset.Ico p0 p1, g (j + 1) := by
      have hc := Finset.sum_le_sum hterm_ge
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hc
      exact hc
    have hp1_sub : (42 / 1000 : ℝ) * S ≤ ((p1 - p0 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hp0_lt_p1.le]
      linarith only [hp0_le, hp1_gt]
    have hrat_S : (417 / 10000 : ℝ) / S ≤ ((p1 - p0 : ℕ) : ℝ) / ((p1 : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ hS_pos (by positivity)]
      have hp1_sq : (p1 : ℝ) ^ 2 ≤ ((387 / 386 : ℝ) * S) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hp1_le 2
      have hp1_sq' : ((387 / 386 : ℝ) * S) ^ 2 = (387 / 386 : ℝ) ^ 2 * S ^ 2 := by ring
      rw [hp1_sq'] at hp1_sq
      have hmul_s : (417 / 10000 : ℝ) * (p1 : ℝ) ^ 2 ≤ (417 / 10000 : ℝ) * ((387 / 386 : ℝ) ^ 2 * S ^ 2) :=
        mul_le_mul_of_nonneg_left hp1_sq (by norm_num)
      have hmul_s2 : ((42 / 1000 : ℝ) * S) * S ≤ ((p1 - p0 : ℕ) : ℝ) * S :=
        mul_le_mul_of_nonneg_right hp1_sub hS_pos.le
      have hcoef : (417 / 10000 : ℝ) * ((387 / 386 : ℝ) ^ 2 * S ^ 2) ≤ ((42 / 1000 : ℝ) * S) * S := by
        have hsq_nn : 0 ≤ S ^ 2 := sq_nonneg S
        have hr1 : ((42 / 1000 : ℝ) * S) * S = (42 / 1000 : ℝ) * S ^ 2 := by ring
        have hr2 : (417 / 10000 : ℝ) * ((387 / 386 : ℝ) ^ 2 * S ^ 2) =
            ((417 / 10000 : ℝ) * (387 / 386 : ℝ) ^ 2) * S ^ 2 := by ring
        rw [hr1, hr2]
        exact mul_le_mul_of_nonneg_right (by norm_num) hsq_nn
      exact (hmul_s.trans hcoef).trans hmul_s2
    have hlog_p1_pos : 0 < Real.log (p1 : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p1))
    have hLu_pos : 0 < L / 2 + 36 / 100 := by linarith
    have h1 : ((417 / 10000 : ℝ) / S) / (L / 2 + 36 / 100) ≤
        ((p1 - p0 : ℕ) : ℝ) * (1 / ((p1 : ℝ) ^ 2 * Real.log (p1 : ℝ))) := by
      calc ((417 / 10000 : ℝ) / S) / (L / 2 + 36 / 100)
          ≤ (((p1 - p0 : ℕ) : ℝ) / ((p1 : ℝ) ^ 2)) / (L / 2 + 36 / 100) :=
            div_le_div_of_nonneg_right hrat_S hLu_pos.le
        _ ≤ (((p1 - p0 : ℕ) : ℝ) / ((p1 : ℝ) ^ 2)) / Real.log (p1 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hlog_p1_pos hlog_p1
        _ = ((p1 - p0 : ℕ) : ℝ) * (1 / ((p1 : ℝ) ^ 2 * Real.log (p1 : ℝ))) := by ring
    have hmono := frac_L_mono (by norm_num : (0 : ℝ) < 56 / 5) hL_gt.le (by norm_num : (0 : ℝ) ≤ 36 / 100)
    have h0 : ((417 / 10000 : ℝ) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 36 / 100))) / (S * L) ≤
        ((417 / 10000 : ℝ) / S) / (L / 2 + 36 / 100) := by
      have hr1 : ((417 / 10000 : ℝ) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 36 / 100))) / (S * L) =
          ((417 / 10000 : ℝ) / (S * L)) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 36 / 100)) := by ring
      have hr2 : ((417 / 10000 : ℝ) / S) / (L / 2 + 36 / 100) =
          ((417 / 10000 : ℝ) / (S * L)) * (L / (L / 2 + 36 / 100)) := by
        field_simp [hS_pos.ne', hL_pos.ne', hLu_pos.ne']
      rw [hr1, hr2]
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    exact (h0.trans h1).trans hsum_const
  -- Head lower bound: (1910 / 1000) / (S * L) <= p0 * g p0
  have hhead_lower : (1910 / 1000 : ℝ) / (S * L) ≤ (p0 : ℝ) * g p0 := by
    rw [hgp0]
    have hSH : H = S ^ 2 / 2 := by rw [Real.sq_sqrt (by positivity)]; ring
    have hp0_S_lo : (955 / 1000 : ℝ) * S ≤ (p0 : ℝ) := by linarith only [hp0_gt, hS386]
    rw [hSH]
    have hrew1 : (1910 / 1000 : ℝ) / (S * L) = (2 * ((955 / 1000 : ℝ) * S)) / (S ^ 2 * L) := by
      field_simp [hS_pos.ne', hL_pos.ne']; ring
    have hrew2 : (p0 : ℝ) * (1 / (S ^ 2 / 2 * L)) = (2 * (p0 : ℝ)) / (S ^ 2 * L) := by ring
    rw [hrew1, hrew2]
    exact div_le_div_of_nonneg_right (by linarith only [hp0_S_lo]) (by positivity)
  -- Split Finset.Ico p0 B8 into [p0, B0) ++ [B0, B1) ++ ... ++ [B7, B8)
  have hB0_eq : B0 = p1 := by dsimp [B0]; omega
  have hsplit_all :
      ∑ j ∈ Finset.Ico p0 B8, g (j + 1) =
        (∑ j ∈ Finset.Ico p0 p1, g (j + 1)) +
        (∑ j ∈ Finset.Ico B0 B1, 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ))) +
        (∑ j ∈ Finset.Ico B1 B2, 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ))) +
        (∑ j ∈ Finset.Ico B2 B3, 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ))) +
        (∑ j ∈ Finset.Ico B3 B4, 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ))) +
        (∑ j ∈ Finset.Ico B4 B5, 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ))) +
        (∑ j ∈ Finset.Ico B5 B6, 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ))) +
        (∑ j ∈ Finset.Ico B6 B7, 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ))) +
        (∑ j ∈ Finset.Ico B7 B8, 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ))) := by
    have hrew_above : ∀ A B : ℕ, p1 ≤ A →
        ∑ j ∈ Finset.Ico A B, g (j + 1) =
          ∑ j ∈ Finset.Ico A B, 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ)) := fun A B hA =>
      Finset.sum_congr rfl fun j hj => hg_above_p1 j (hA.trans (Finset.mem_Ico.mp hj).1)
    rw [← Finset.sum_Ico_consecutive _ (by omega : p0 ≤ B0) (by omega : B0 ≤ B8),
        ← Finset.sum_Ico_consecutive _ (by omega : B0 ≤ B1) (by omega : B1 ≤ B8),
        ← Finset.sum_Ico_consecutive _ (by omega : B1 ≤ B2) (by omega : B2 ≤ B8),
        ← Finset.sum_Ico_consecutive _ (by omega : B2 ≤ B3) (by omega : B3 ≤ B8),
        ← Finset.sum_Ico_consecutive _ (by omega : B3 ≤ B4) (by omega : B4 ≤ B8),
        ← Finset.sum_Ico_consecutive _ (by omega : B4 ≤ B5) (by omega : B5 ≤ B8),
        ← Finset.sum_Ico_consecutive _ (by omega : B5 ≤ B6) (by omega : B6 ≤ B8),
        ← Finset.sum_Ico_consecutive _ (by omega : B6 ≤ B7) (by omega : B7 ≤ B8)]
    rw [hB0_eq]
    rw [hrew_above p1 B1 le_rfl,
        hrew_above B1 B2 (by omega),
        hrew_above B2 B3 (by omega),
        hrew_above B3 B4 (by omega),
        hrew_above B4 B5 (by omega),
        hrew_above B5 B6 (by omega),
        hrew_above B6 B7 (by omega),
        hrew_above B7 B8 (by omega)]
    ring
  -- Instantiate the 8 block bounds
  have hp1_S_387 : 387 ≤ ⌊Real.sqrt (2 * H)⌋₊ + 1 := by simpa [p1, S] using hp1_387
  have hb01 := block_term_lower hH (a0 := 1) (b0 := 1) (a1 := 5) (b1 := 4) (u := (575 / 1000 : ℝ))
    (c0 := (388 / 386 : ℝ)) (c1 := (5 / 4 : ℝ)) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by norm_num) (exp_uk_bound (a := 5) (b := 4) (by norm_num) (by norm_num))
  have hb12 := block_term_lower hH (a0 := 5) (b0 := 4) (a1 := 3) (b1 := 2) (u := (757 / 1000 : ℝ))
    (c0 := (5 / 4 : ℝ) * (387 / 386) + 1 / 386) (c1 := (3 / 2 : ℝ)) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by norm_num) (exp_uk_bound (a := 3) (b := 2) (by norm_num) (by norm_num))
  have hb23 := block_term_lower hH (a0 := 3) (b0 := 2) (a1 := 2) (b1 := 1) (u := (1045 / 1000 : ℝ))
    (c0 := (3 / 2 : ℝ) * (387 / 386) + 1 / 386) (c1 := (2 : ℝ)) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by norm_num) (exp_uk_bound (a := 2) (b := 1) (by norm_num) (by norm_num))
  have hb34 := block_term_lower hH (a0 := 2) (b0 := 1) (a1 := 3) (b1 := 1) (u := (1450 / 1000 : ℝ))
    (c0 := 2 * (387 / 386 : ℝ) + 1 / 386) (c1 := (3 : ℝ)) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by norm_num) (exp_uk_bound (a := 3) (b := 1) (by norm_num) (by norm_num))
  have hb45 := block_term_lower hH (a0 := 3) (b0 := 1) (a1 := 5) (b1 := 1) (u := (1961 / 1000 : ℝ))
    (c0 := 3 * (387 / 386 : ℝ) + 1 / 386) (c1 := (5 : ℝ)) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by norm_num) (exp_uk_bound (a := 5) (b := 1) (by norm_num) (by norm_num))
  have hb56 := block_term_lower hH (a0 := 5) (b0 := 1) (a1 := 10) (b1 := 1) (u := (2654 / 1000 : ℝ))
    (c0 := 5 * (387 / 386 : ℝ) + 1 / 386) (c1 := (10 : ℝ)) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by norm_num) (exp_uk_bound (a := 10) (b := 1) (by norm_num) (by norm_num))
  have hb67 := block_term_lower hH (a0 := 10) (b0 := 1) (a1 := 25) (b1 := 1) (u := (3571 / 1000 : ℝ))
    (c0 := 10 * (387 / 386 : ℝ) + 1 / 386) (c1 := (25 : ℝ)) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by norm_num) (exp_uk_bound (a := 25) (b := 1) (by norm_num) (by norm_num))
  have hb78 := block_term_lower hH (a0 := 25) (b0 := 1) (a1 := 60) (b1 := 1) (u := (4446 / 1000 : ℝ))
    (c0 := 25 * (387 / 386 : ℝ) + 1 / 386) (c1 := (60 : ℝ)) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by omega) (by norm_num) (exp_uk_bound (a := 60) (b := 1) (by norm_num) (by norm_num))
  -- Relate H^(-1/2) * L⁻¹ to sqrt(2) / (S * L)
  have hrpow_H : H ^ (-(1 / 2 : ℝ)) * L⁻¹ = Real.sqrt 2 / (S * L) := by
    rw [Real.rpow_neg hH_pos.le, ← Real.sqrt_eq_rpow]
    have hSH : S = Real.sqrt 2 * Real.sqrt H := Real.sqrt_mul (by norm_num) H
    rw [hSH]
    have hsqH_pos : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH_pos
    field_simp [hsqH_pos.ne', hL_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
  have htarget_le : (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * L⁻¹) ≤
      ((113 / 50 : ℝ) * (1414214 / 1000000 : ℝ)) / (S * L) := by
    rw [hrpow_H, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith [sqrt2_lt]) (by positivity)
  -- Sum all rational weights over (S * L)
  have hsum_num :
      ((113 / 50 : ℝ) * (1414214 / 1000000 : ℝ)) ≤
      (905 / 1000 : ℝ) * (
        (1910 / 1000 : ℝ) +
        (417 / 10000 : ℝ) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 36 / 100)) +
        (1 / (388 / 386 : ℝ) - 1 / (5 / 4 : ℝ)) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 575 / 1000)) +
        (1 / ((5 / 4 : ℝ) * (387 / 386) + 1 / 386) - 1 / (3 / 2 : ℝ)) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 757 / 1000)) +
        (1 / ((3 / 2 : ℝ) * (387 / 386) + 1 / 386) - 1 / (2 : ℝ)) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 1045 / 1000)) +
        (1 / (2 * (387 / 386 : ℝ) + 1 / 386) - 1 / (3 : ℝ)) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 1450 / 1000)) +
        (1 / (3 * (387 / 386 : ℝ) + 1 / 386) - 1 / (5 : ℝ)) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 1961 / 1000)) +
        (1 / (5 * (387 / 386 : ℝ) + 1 / 386) - 1 / (10 : ℝ)) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 2654 / 1000)) +
        (1 / (10 * (387 / 386 : ℝ) + 1 / 386) - 1 / (25 : ℝ)) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 3571 / 1000)) +
        (1 / (25 * (387 / 386 : ℝ) + 1 / 386) - 1 / (60 : ℝ)) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 4446 / 1000))
      ) := by norm_num
  have htot_div := div_le_div_of_nonneg_right hsum_num (mul_pos hS_pos hL_pos).le
  have hcomb :
      ((113 / 50 : ℝ) * (1414214 / 1000000 : ℝ)) / (S * L) ≤
      (905 / 1000 : ℝ) * ((p0 : ℝ) * g p0 + ∑ j ∈ Finset.Ico p0 B8, g (j + 1)) := by
    rw [hsplit_all]
    dsimp only [B0, B1, B2, B3, B4, B5, B6, B7, B8, p1, S, L] at hb01 hb12 hb23 hb34 hb45 hb56 hb67 hb78 hhead_lower hmid_lower htot_div ⊢
    -- Add the 10 inequalities scaled by 905/1000
    have hadd_all :
        ((1910 / 1000 : ℝ) +
        (417 / 10000 : ℝ) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 36 / 100)) +
        (1 / (388 / 386 : ℝ) - 1 / (5 / 4 : ℝ)) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 575 / 1000)) +
        (1 / ((5 / 4 : ℝ) * (387 / 386) + 1 / 386) - 1 / (3 / 2 : ℝ)) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 757 / 1000)) +
        (1 / ((3 / 2 : ℝ) * (387 / 386) + 1 / 386) - 1 / (2 : ℝ)) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 1045 / 1000)) +
        (1 / (2 * (387 / 386 : ℝ) + 1 / 386) - 1 / (3 : ℝ)) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 1450 / 1000)) +
        (1 / (3 * (387 / 386 : ℝ) + 1 / 386) - 1 / (5 : ℝ)) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 1961 / 1000)) +
        (1 / (5 * (387 / 386 : ℝ) + 1 / 386) - 1 / (10 : ℝ)) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 2654 / 1000)) +
        (1 / (10 * (387 / 386 : ℝ) + 1 / 386) - 1 / (25 : ℝ)) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 3571 / 1000)) +
        (1 / (25 * (387 / 386 : ℝ) + 1 / 386) - 1 / (60 : ℝ)) * ((56 / 5 : ℝ) / ((56 / 5 : ℝ) / 2 + 4446 / 1000))) / (S * L) ≤
        (p0 : ℝ) * g p0 + (
          (∑ j ∈ Finset.Ico p0 (⌊S⌋₊ + 1), g (j + 1)) +
          (∑ j ∈ Finset.Ico ((1 * (⌊S⌋₊ + 1)) / 1) ((5 * (⌊S⌋₊ + 1)) / 4), 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ))) +
          (∑ j ∈ Finset.Ico ((5 * (⌊S⌋₊ + 1)) / 4) ((3 * (⌊S⌋₊ + 1)) / 2), 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ))) +
          (∑ j ∈ Finset.Ico ((3 * (⌊S⌋₊ + 1)) / 2) ((2 * (⌊S⌋₊ + 1)) / 1), 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ))) +
          (∑ j ∈ Finset.Ico ((2 * (⌊S⌋₊ + 1)) / 1) ((3 * (⌊S⌋₊ + 1)) / 1), 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ))) +
          (∑ j ∈ Finset.Ico ((3 * (⌊S⌋₊ + 1)) / 1) ((5 * (⌊S⌋₊ + 1)) / 1), 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ))) +
          (∑ j ∈ Finset.Ico ((5 * (⌊S⌋₊ + 1)) / 1) ((10 * (⌊S⌋₊ + 1)) / 1), 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ))) +
          (∑ j ∈ Finset.Ico ((10 * (⌊S⌋₊ + 1)) / 1) ((25 * (⌊S⌋₊ + 1)) / 1), 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ))) +
          (∑ j ∈ Finset.Ico ((25 * (⌊S⌋₊ + 1)) / 1) ((60 * (⌊S⌋₊ + 1)) / 1), 1 / (((j + 1 : ℕ) : ℝ) ^ 2 * Real.log ((j + 1 : ℕ) : ℝ)))) := by
      dsimp only [S, L]
      simp only [add_div]
      linarith only [hhead_lower, hmid_lower, hb01, hb12, hb23, hb34, hb45, hb56, hb67, hb78]
    dsimp only [S, L] at hadd_all
    have hmul := mul_le_mul_of_nonneg_left hadd_all (by norm_num : (0 : ℝ) ≤ 905 / 1000)
    rw [← mul_div_assoc] at hmul
    exact htot_div.trans hmul
  exact ((htarget_le.trans hcomb).trans h_abel).trans h_sub_sum

end OMA.R_RiemannHypothesis_robin_criterion_rhs_R1_H3_R1_H2_R2_H4_R1
