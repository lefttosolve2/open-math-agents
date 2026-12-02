import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H2_R2_H1_R1
import Mathlib

namespace Erdos396H1

open Finset Real Nat

/-! ### Section 1: Elementary rational bounds for `Real.log` -/

private lemma hasDerivAt_log_div {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt (fun y => Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
  have h1m : 1 - x ≠ 0 := by linarith
  have h1p : 1 + x ≠ 0 := by linarith
  have h1sq : 1 - x ^ 2 ≠ 0 := by nlinarith
  have h1 : HasDerivAt (fun y => (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
    have h0 := ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) h1m
    refine h0.congr_deriv ?_
    dsimp only [id_eq]
    field_simp [h1m]
    ring
  have h2 := h1.log (div_ne_zero h1p h1m)
  refine h2.congr_deriv ?_
  field_simp [h1m, h1p, h1sq]
  ring

private lemma log_div_ge_poly {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - 2 * (x + x ^ 3 / 3 + x ^ 5 / 5)
  have h0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ x ∈ Set.Icc 0 t,
      HasDerivAt g (2 / (1 - x ^ 2) - 2 * (1 + x ^ 2 + x ^ 4)) x := by
    intro x hx
    have h2 := hasDerivAt_log_div hx.1 (lt_of_le_of_lt hx.2 ht1)
    have h3 : HasDerivAt (fun y => 2 * (y + y ^ 3 / 3 + y ^ 5 / 5))
        (2 * (1 + x ^ 2 + x ^ 4)) x := by
      have ha := ((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 3)).add
        ((hasDerivAt_pow 5 x).div_const 5)
      refine (ha.const_mul 2).congr_deriv ?_
      ring
    exact h2.sub h3
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      have heq : 2 / (1 - x ^ 2) - 2 * (1 + x ^ 2 + x ^ 4) = 2 * x ^ 6 / (1 - x ^ 2) := by
        field_simp [hpos.ne']
        ring
      rw [heq]
      positivity
  have hle := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  dsimp only [g] at h0 hle
  linarith

private lemma log_div_le_poly {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5) + 4 / 7 * t ^ 7 := by
  let g : ℝ → ℝ := fun x =>
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5) + 4 / 7 * x ^ 7 - Real.log ((1 + x) / (1 - x))
  have h0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ x ∈ Set.Icc 0 t,
      HasDerivAt g (2 * (1 + x ^ 2 + x ^ 4) + 4 * x ^ 6 - 2 / (1 - x ^ 2)) x := by
    intro x hx
    have h2 := hasDerivAt_log_div hx.1 (by linarith [hx.2])
    have h3 : HasDerivAt (fun y => 2 * (y + y ^ 3 / 3 + y ^ 5 / 5) + 4 / 7 * y ^ 7)
        (2 * (1 + x ^ 2 + x ^ 4) + 4 * x ^ 6) x := by
      have ha := ((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 3)).add
        ((hasDerivAt_pow 5 x).div_const 5)
      have hb := (hasDerivAt_pow 7 x).const_mul (4 / 7 : ℝ)
      refine ((ha.const_mul 2).add hb).congr_deriv ?_
      ring
    exact h3.sub h2
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x hx').deriv]
      have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      have hge : 1 / 2 ≤ 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
      have heq : 2 * (1 + x ^ 2 + x ^ 4) + 4 * x ^ 6 - 2 / (1 - x ^ 2) =
          x ^ 6 * (4 * (1 - x ^ 2) - 2) / (1 - x ^ 2) := by
        field_simp [hpos.ne']
        ring
      rw [heq]
      exact div_nonneg (mul_nonneg (by positivity) (by linarith)) hpos.le
  have hle := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  dsimp only [g] at h0 hle
  linarith

private lemma log_ge_poly {r : ℝ} (hr1 : 1 ≤ r) :
    let t := (r - 1) / (r + 1)
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log r := by
  intro t
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hreq : (1 + t) / (1 - t) = r := by
    dsimp only [t]; field_simp [show r + 1 ≠ 0 by linarith]; ring
  rw [← hreq]
  exact log_div_ge_poly ht0 ht1

private lemma log_le_poly {r : ℝ} (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    let t := (r - 1) / (r + 1)
    Real.log r ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5) + 4 / 7 * t ^ 7 := by
  intro t
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have ht1 : t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hreq : (1 + t) / (1 - t) = r := by
    dsimp only [t]; field_simp [show r + 1 ≠ 0 by linarith]; ring
  rw [← hreq]
  exact log_div_le_poly ht0 ht1

/-! ### Section 2: Mertens' First and Second Theorems -/

private lemma log_factorial_ge (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n ! : ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have ih' := ih hk1
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have hkp : (0 : ℝ) < k := by positivity
      have hlog : Real.log (((k : ℝ) + 1) / k) ≤ ((k : ℝ) + 1) / k - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at hlog
      have hmul : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log k) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog hkp.le
        have hr : (k : ℝ) * (((k : ℝ) + 1) / k - 1) = 1 := by field_simp; ring
        linarith
      push_cast
      linarith

private lemma log_factorial_le (n : ℕ) :
    Real.log (n ! : ℝ) ≤ (n : ℝ) * Real.log n := by
  have h1 : (n ! : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc Real.log (n ! : ℝ)
    _ ≤ Real.log ((n : ℝ) ^ n) := Real.log_le_log (by positivity) h1
    _ = (n : ℝ) * Real.log n := Real.log_pow _ _

private lemma log_factorial_eq_sum_padic (n : ℕ) :
    Real.log (n ! : ℝ) =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        ((padicValNat p (n !)) : ℝ) * Real.log p := by
  have hne : n ! ≠ 0 := Nat.factorial_ne_zero n
  have hprod : (n ! : ℕ) = ∏ p ∈ (n !).primeFactors, p ^ (n !).factorization p :=
    (Nat.prod_factorization_pow_eq_self hne).symm
  have hsub : (n !).primeFactors = (Finset.Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, hne, not_false_eq_true, and_true,
      mem_filter, mem_Icc]
    constructor
    · rintro ⟨hp, hd⟩
      exact ⟨⟨hp.one_le, (hp.dvd_factorial).mp hd⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨hp, (hp.dvd_factorial).mpr hle⟩
  conv_lhs => rw [hprod, hsub]
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (mem_filter.mp hp).2
    have : Fact p.Prime := ⟨hpp⟩
    rw [Nat.cast_pow, Real.log_pow, Nat.factorization_def _ hpp]
  · intro p hp
    have hpp := (mem_filter.mp hp).2
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hpp.ne_zero)

private lemma padicValNat_factorial_sub_div_le (n p : ℕ) (hp : p.Prime) :
    ((padicValNat p (n !) : ℝ) - ((n / p : ℕ) : ℝ)) ≤ (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  set b := max 2 (Nat.log p n + 1)
  have hb2 : 2 ≤ b := le_max_left _ _
  have hblog : Nat.log p n < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  rw [padicValNat_factorial hblog]
  have hsplit : Finset.Ico 1 b = insert 1 (Finset.Ico 2 b) := by
    ext k; simp only [mem_Ico, mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), pow_one, Nat.cast_add, add_sub_cancel_left, Nat.cast_sum]
  calc (∑ i ∈ Finset.Ico 2 b, ((n / p ^ i : ℕ) : ℝ))
    _ ≤ ∑ i ∈ Finset.Ico 2 b, (n : ℝ) / (p : ℝ) ^ i := by
        apply Finset.sum_le_sum; intro i _
        exact_mod_cast Nat.cast_div_le (m := n) (n := p ^ i) (α := ℝ)
    _ = (n : ℝ) * ∑ i ∈ Finset.Ico 2 b, ((1 / (p : ℝ)) ^ i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [one_div_pow, one_div, div_eq_mul_inv]
    _ ≤ (n : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        gcongr
        have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
        have hlt : (1 / (p : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
        have hsum_eq : ∑ i ∈ Finset.Ico 2 b, (1 / (p : ℝ)) ^ i =
            (1 / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range (b - 2), (1 / (p : ℝ)) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (· - 2) ?_ ?_ ?_ ?_
          · intro i hi; simp only [mem_coe, mem_Ico, mem_range] at hi ⊢; omega
          · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_coe, mem_Ico] at hi₁ hi₂; dsimp only at h; omega
          · intro j hj; simp only [mem_coe, mem_range] at hj
            exact ⟨j + 2, by simp only [mem_coe, mem_Ico]; omega, by dsimp only; omega⟩
          · intro i hi; simp only [mem_Ico] at hi
            rw [← pow_add, show 2 + (i - 2) = i by omega]
        rw [hsum_eq, geom_sum_eq hlt.ne]
        have hle1 : ((1 / (p : ℝ)) ^ (b - 2) - 1) / (1 / (p : ℝ) - 1) ≤ 1 / (1 - 1 / (p : ℝ)) := by
          have hden : 0 < 1 - 1 / (p : ℝ) := by linarith
          rw [show ((1 / (p : ℝ)) ^ (b - 2) - 1) / (1 / (p : ℝ) - 1) =
              (1 - (1 / (p : ℝ)) ^ (b - 2)) / (1 - 1 / (p : ℝ)) by
                rw [← neg_div_neg_eq]; ring_nf]
          exact div_le_div_of_nonneg_right
            (by linarith [pow_nonneg (show 0 ≤ 1 / (p : ℝ) by positivity) (b - 2)]) hden.le
        calc (1 / (p : ℝ)) ^ 2 * (((1 / (p : ℝ)) ^ (b - 2) - 1) / (1 / (p : ℝ) - 1))
          _ ≤ (1 / (p : ℝ)) ^ 2 * (1 / (1 - 1 / (p : ℝ))) :=
              mul_le_mul_of_nonneg_left hle1 (by positivity)
          _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
              have hne : (p : ℝ) ≠ 0 := by linarith
              have hne2 : (p : ℝ) - 1 ≠ 0 := by linarith
              field_simp
    _ = (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring

private lemma sum_log_div_mul_sub_one_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ C := by
  have hsum : Summable (fun m : ℕ => (4 : ℝ) * ((m : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 4
  refine ⟨∑' m : ℕ, (4 : ℝ) * ((m : ℝ) ^ (-(3 / 2 : ℝ))), tsum_nonneg (fun m => by positivity), ?_⟩
  intro n
  calc ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
    _ ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (4 : ℝ) * ((p : ℝ) ^ (-(3 / 2 : ℝ))) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp := (mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
        have hlog : Real.log (p : ℝ) ≤ 2 * Real.sqrt p := by
          have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < p))
          have h2 : Real.log (Real.sqrt p) = Real.log p / 2 := Real.log_sqrt (by linarith)
          linarith
        have hsub : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
        have hrpow : (p : ℝ) ^ (-(3 / 2 : ℝ)) = Real.sqrt p / ((p : ℝ) ^ 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (p : ℝ) 2,
            ← Real.rpow_sub (by linarith : (0 : ℝ) < p)]
          norm_num
        rw [hrpow]
        calc Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
          _ ≤ (2 * Real.sqrt p) / ((p : ℝ) * ((p : ℝ) / 2)) := by
              apply div_le_div₀ (by positivity) hlog (by positivity)
              exact mul_le_mul_of_nonneg_left hsub (by linarith)
          _ = 4 * (Real.sqrt p / (p : ℝ) ^ 2) := by field_simp; ring
    _ ≤ ∑' m : ℕ, (4 : ℝ) * ((m : ℝ) ^ (-(3 / 2 : ℝ))) :=
        hsum.sum_le_tsum _ (fun m _ => by positivity)

private noncomputable def M1 (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime, Real.log p / p

private lemma mertens_first :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x : ℝ, 1 ≤ x → |M1 x - Real.log x| ≤ C₁ := by
  obtain ⟨C0, hC0, hsum0⟩ := sum_log_div_mul_sub_one_le
  refine ⟨C0 + Real.log 4 + 3, by positivity [Real.log_pos (by norm_num : (1 : ℝ) < 4)], ?_⟩
  intro x hx
  set n := ⌊x⌋₊
  have hn1 : 1 ≤ n := Nat.le_floor (by norm_cast)
  have hnp : (0 : ℝ) < n := by positivity
  have hM1_eq : M1 x = ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p := by
    unfold M1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p; simp only [mem_filter, mem_Icc]
    exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨hp.one_le, h2⟩, hp⟩, fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨Nat.zero_le _, h2⟩, hp⟩⟩
  have h_upper : (n : ℝ) * M1 x - Real.log (n ! : ℝ) ≤ Real.log 4 * n := by
    rw [hM1_eq, log_factorial_eq_sum_padic, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have h1 : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        ((n : ℝ) * (Real.log p / p) - ((padicValNat p (n !)) : ℝ) * Real.log p) ≤
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p := by
      apply Finset.sum_le_sum
      intro p hp
      have hpp := (mem_filter.mp hp).2
      have : Fact p.Prime := ⟨hpp⟩
      have hdiv_le : n / p ≤ padicValNat p (n !) := by
        set b := max 2 (Nat.log p n + 1)
        have hblog : Nat.log p n < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
        rw [padicValNat_factorial hblog]
        have h1mem : 1 ∈ Finset.Ico 1 b := by simp only [mem_Ico]; omega
        simpa using Finset.single_le_sum (fun i _ => Nat.zero_le (n / p ^ i)) h1mem
      have hlt : (n : ℝ) / p - ((n / p : ℕ) : ℝ) ≤ 1 := by
        have hrem : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
        have hmod : n % p < p := Nat.mod_lt n hpp.pos
        have hreal : (n : ℝ) ≤ (p : ℝ) * ((n / p : ℕ) : ℝ) + p := by exact_mod_cast (by omega : n ≤ p * (n / p) + p)
        have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        rw [sub_le_iff_le_add, div_le_iff₀ hppos]
        linarith
      have hlognn : 0 ≤ Real.log p := Real.log_natCast_nonneg p
      have hdiv_le' : ((n / p : ℕ) : ℝ) ≤ (padicValNat p (n !) : ℝ) := by exact_mod_cast hdiv_le
      calc (n : ℝ) * (Real.log p / p) - (padicValNat p (n !) : ℝ) * Real.log p
        _ = ((n : ℝ) / p - (padicValNat p (n !) : ℝ)) * Real.log p := by ring
        _ ≤ ((n : ℝ) / p - ((n / p : ℕ) : ℝ)) * Real.log p := by gcongr
        _ ≤ 1 * Real.log p := mul_le_mul_of_nonneg_right hlt hlognn
        _ = Real.log p := one_mul _
    have htheta : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p = Chebyshev.theta n := by
      rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p; simp only [mem_filter, mem_Icc]
      exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨Nat.zero_le _, h2⟩, hp⟩, fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨hp.one_le, h2⟩, hp⟩⟩
    exact h1.trans (htheta ▸ Chebyshev.theta_le_log4_mul_x (by positivity))
  have h_lower : Real.log (n ! : ℝ) - (n : ℝ) * M1 x ≤ C0 * n := by
    rw [hM1_eq, log_factorial_eq_sum_padic, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
          (((padicValNat p (n !)) : ℝ) * Real.log p - (n : ℝ) * (Real.log p / p))
      _ ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
            (n : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
          apply Finset.sum_le_sum
          intro p hp
          have hpp := (mem_filter.mp hp).2
          have h1 : ((n / p : ℕ) : ℝ) ≤ (n : ℝ) / p := Nat.cast_div_le
          have h2 := padicValNat_factorial_sub_div_le n p hpp
          have hlognn : 0 ≤ Real.log p := Real.log_natCast_nonneg p
          calc ((padicValNat p (n !)) : ℝ) * Real.log p - (n : ℝ) * (Real.log p / p)
            _ = (((padicValNat p (n !)) : ℝ) - (n : ℝ) / p) * Real.log p := by ring
            _ ≤ (((padicValNat p (n !)) : ℝ) - ((n / p : ℕ) : ℝ)) * Real.log p := by gcongr
            _ ≤ ((n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log p :=
                mul_le_mul_of_nonneg_right h2 hlognn
            _ = (n : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
      _ = (n : ℝ) * ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
            Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by rw [Finset.mul_sum]
      _ ≤ (n : ℝ) * C0 := mul_le_mul_of_nonneg_left (hsum0 n) (by positivity)
      _ = C0 * n := mul_comm _ _
  have hlog_x_n : 0 ≤ Real.log x - Real.log n ∧ Real.log x - Real.log n ≤ 1 := by
    have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hxn1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    refine ⟨sub_nonneg.mpr (Real.log_le_log hnp hnx), ?_⟩
    rw [← Real.log_div (by linarith) hnp.ne']
    calc Real.log (x / n)
      _ ≤ x / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ ≤ 1 := by
          rw [sub_le_iff_le_add, div_le_iff₀ hnp]
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          linarith
  have hfac_lo := log_factorial_ge n hn1
  have hfac_hi := log_factorial_le n
  have hM_hi : M1 x - Real.log n ≤ Real.log 4 := by
    have : (n : ℝ) * (M1 x - Real.log n) ≤ (n : ℝ) * Real.log 4 := by linarith
    exact le_of_mul_le_mul_left this hnp
  have hM_lo : Real.log n - M1 x ≤ C0 + 1 := by
    have : (n : ℝ) * (Real.log n - M1 x) ≤ (n : ℝ) * (C0 + 1) := by linarith
    exact le_of_mul_le_mul_left this hnp
  rw [abs_le]
  constructor <;> linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]

private lemma mertens_second :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {a b : ℝ}, 2 ≤ a → a ≤ b →
      |(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
        Real.log (Real.log b / Real.log a)| ≤ C₂ / Real.log a := by
  obtain ⟨C₁, hC₁, hM1⟩ := mertens_first
  refine ⟨3 * C₁, by positivity, ?_⟩
  intro a b ha hab
  have ha0 : (0 : ℝ) ≤ a := by linarith
  have hloga : 0 < Real.log a := Real.log_pos (by linarith)
  have hlogb : 0 < Real.log b := Real.log_pos (by linarith)
  let c : ℕ → ℝ := fun k => if k.Prime then Real.log k / k else 0
  let f : ℝ → ℝ := fun t => (Real.log t)⁻¹
  have hf_hasDeriv : ∀ t ∈ Set.Icc a b, HasDerivAt f (-(t * (Real.log t) ^ 2)⁻¹) t := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hlt0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    refine (h1.inv hlt0).congr_deriv ?_
    field_simp [ht0, hlt0]
  have hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t :=
    fun t ht => (hf_hasDeriv t ht).differentiableAt
  have hf_deriv_eq : ∀ t ∈ Set.Icc a b, deriv f t = -(t * (Real.log t) ^ 2)⁻¹ :=
    fun t ht => (hf_hasDeriv t ht).deriv
  have hf_int : MeasureTheory.IntegrableOn (deriv f) (Set.Icc a b) := by
    refine ContinuousOn.integrableOn_Icc ?_
    refine ContinuousOn.congr (f := fun t => -(t * (Real.log t) ^ 2)⁻¹) ?_ (fun t ht => hf_deriv_eq t ht)
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hlt0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hcont : ContinuousAt (fun u => -(u * (Real.log u) ^ 2)⁻¹) t := by
      refine ContinuousAt.neg (ContinuousAt.inv₀ ?_ (mul_ne_zero ht0 (pow_ne_zero 2 hlt0)))
      exact continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)
    exact hcont.continuousWithinAt
  have habel := sum_mul_eq_sub_sub_integral_mul c ha0 hab hf_diff hf_int
  have hlhs : ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k =
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hkp : k.Prime
    · simp only [c, f, hkp, ↓reduceIte]
      have hlk : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hkp.one_lt)).ne'
      field_simp [hlk]
    · simp [c, hkp]
  have hc_sum : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = M1 t := by
    intro t; simp only [M1, c, Finset.sum_filter]
  rw [hlhs, hc_sum b, hc_sum a, ← intervalIntegral.integral_of_le hab] at habel
  have hint_eq : ∫ t in a..b, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      - ∫ t in a..b, M1 t / (t * (Real.log t) ^ 2) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    rw [hf_deriv_eq t ht, hc_sum t]
    ring
  rw [hint_eq, sub_neg_eq_add] at habel
  let E : ℝ → ℝ := fun t => M1 t - Real.log t
  have hM1_int : IntervalIntegrable (fun t => M1 t / (t * (Real.log t) ^ 2)) MeasureTheory.volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have h1 := integrableOn_mul_sum_Icc (b := b) (m := 0) c ha0 (g := fun t => (t * (Real.log t) ^ 2)⁻¹) ?_
    · refine h1.congr_fun (fun t _ => ?_) measurableSet_Icc
      dsimp only; rw [hc_sum t]; ring
    · refine ContinuousOn.integrableOn_Icc ?_
      intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hcont : ContinuousAt (fun u => (u * (Real.log u) ^ 2)⁻¹) t :=
        ContinuousAt.inv₀ (continuousAt_id.mul ((Real.continuousAt_log (by linarith)).pow 2))
          (mul_ne_zero (by linarith) (pow_ne_zero 2 (Real.log_pos ht1).ne'))
      exact hcont.continuousWithinAt
  have hmain_int : IntervalIntegrable (fun t => 1 / (t * Real.log t)) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have hcont : ContinuousAt (fun u => 1 / (u * Real.log u)) t :=
      continuousAt_const.div (continuousAt_id.mul (Real.continuousAt_log (by linarith)))
        (mul_ne_zero (by linarith) (Real.log_pos ht1).ne')
    exact hcont.continuousWithinAt
  have hmain_eval : ∫ t in a..b, 1 / (t * Real.log t) = Real.log (Real.log b / Real.log a) := by
    rw [Real.log_div hlogb.ne' hloga.ne']
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (Real.log t)) ?_ hmain_int
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith
    have hlt0 : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have h1 := (Real.hasDerivAt_log ht0).log hlt0
    refine h1.congr_deriv ?_
    field_simp [ht0, hlt0]
  have herr_int : IntervalIntegrable (fun t => E t / (t * (Real.log t) ^ 2)) MeasureTheory.volume a b := by
    have heq : (fun t => E t / (t * (Real.log t) ^ 2)) =
        fun t => M1 t / (t * (Real.log t) ^ 2) - Real.log t / (t * (Real.log t) ^ 2) := by
      ext t; simp only [E]; ring
    rw [heq]
    refine hM1_int.sub ?_
    refine hmain_int.congr ?_
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    have hlt0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    field_simp [hlt0]
  have hinv_int : IntervalIntegrable (fun t => C₁ / (t * (Real.log t) ^ 2)) MeasureTheory.volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have hcont : ContinuousAt (fun u => C₁ / (u * (Real.log u) ^ 2)) t :=
      continuousAt_const.div (continuousAt_id.mul ((Real.continuousAt_log (by linarith)).pow 2))
        (mul_ne_zero (by linarith) (pow_ne_zero 2 (Real.log_pos ht1).ne'))
    exact hcont.continuousWithinAt
  have hinv_eval : ∫ t in a..b, C₁ / (t * (Real.log t) ^ 2) = C₁ * ((Real.log a)⁻¹ - (Real.log b)⁻¹) := by
    have h1 : ∫ t in a..b, C₁ / (t * (Real.log t) ^ 2) =
        (-C₁ * (Real.log b)⁻¹) - (-C₁ * (Real.log a)⁻¹) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -C₁ * (Real.log t)⁻¹) ?_ hinv_int
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      refine ((hf_hasDeriv t ht).const_mul (-C₁)).congr_deriv ?_
      ring
    linarith
  have hsplit_int : ∫ t in a..b, M1 t / (t * (Real.log t) ^ 2) =
      Real.log (Real.log b / Real.log a) + ∫ t in a..b, E t / (t * (Real.log t) ^ 2) := by
    rw [← hmain_eval, ← intervalIntegral.integral_add hmain_int herr_int]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    have hlt0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    simp only [E]; field_simp [hlt0]; ring
  have hdiff : (∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
      Real.log (Real.log b / Real.log a) =
      E b / Real.log b - E a / Real.log a + ∫ t in a..b, E t / (t * (Real.log t) ^ 2) := by
    rw [habel, hsplit_int]
    simp only [f, E]
    field_simp [hloga.ne', hlogb.ne']
    ring
  rw [hdiff]
  have hEa : |E a / Real.log a| ≤ C₁ / Real.log a := by
    rw [abs_div, abs_of_pos hloga]
    exact div_le_div_of_nonneg_right (hM1 a (by linarith)) hloga.le
  have hEb : |E b / Real.log b| ≤ C₁ / Real.log b := by
    rw [abs_div, abs_of_pos hlogb]
    exact div_le_div_of_nonneg_right (hM1 b (by linarith)) hlogb.le
  have hEint : |∫ t in a..b, E t / (t * (Real.log t) ^ 2)| ≤
      C₁ * ((Real.log a)⁻¹ - (Real.log b)⁻¹) := by
    rw [← hinv_eval]
    calc |∫ t in a..b, E t / (t * (Real.log t) ^ 2)|
      _ ≤ ∫ t in a..b, |E t / (t * (Real.log t) ^ 2)| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ t in a..b, C₁ / (t * (Real.log t) ^ 2) := by
          refine intervalIntegral.integral_mono_on hab herr_int.abs hinv_int ?_
          intro t ht
          have ht1 : 1 < t := by linarith [ht.1]
          have hden : 0 < t * (Real.log t) ^ 2 := mul_pos (by linarith) (sq_pos_of_pos (Real.log_pos ht1))
          rw [abs_div, abs_of_pos hden]
          exact div_le_div_of_nonneg_right (hM1 t (by linarith)) hden.le
  calc |E b / Real.log b - E a / Real.log a + ∫ t in a..b, E t / (t * (Real.log t) ^ 2)|
    _ ≤ |E b / Real.log b - E a / Real.log a| + |∫ t in a..b, E t / (t * (Real.log t) ^ 2)| :=
        abs_add_le _ _
    _ ≤ |E b / Real.log b| + |E a / Real.log a| + |∫ t in a..b, E t / (t * (Real.log t) ^ 2)| := by
        linarith [abs_sub (E b / Real.log b) (E a / Real.log a)]
    _ ≤ C₁ / Real.log b + C₁ / Real.log a + C₁ * ((Real.log a)⁻¹ - (Real.log b)⁻¹) := by
        linarith
    _ = 2 * C₁ / Real.log a := by field_simp [hloga.ne', hlogb.ne']; ring
    _ ≤ 3 * C₁ / Real.log a := by
        apply div_le_div_of_nonneg_right (by linarith) hloga.le

/-! ### Section 3: Kummer carry criterion for `n ∣ n.centralBinom` -/

private lemma padicValNat_centralBinom_eq {n p b : ℕ} (hp : p.Prime) (hb : Nat.log p (2 * n) < b) :
    padicValNat p n.centralBinom =
      ∑ j ∈ Finset.Ico 1 b, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hne_cb : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hne_f : n ! ≠ 0 := Nat.factorial_ne_zero n
  have hmul : n.centralBinom * (n ! * n !) = (2 * n) ! := by
    have := Nat.add_choose_mul_factorial_mul_factorial n n
    rw [show n + n = 2 * n by omega] at this
    simpa [Nat.centralBinom, mul_assoc] using this
  have hval : padicValNat p n.centralBinom + 2 * padicValNat p (n !) = padicValNat p ((2 * n) !) := by
    have h1 := congr_arg (padicValNat p) hmul
    rw [padicValNat.mul hne_cb (mul_ne_zero hne_f hne_f), padicValNat.mul hne_f hne_f] at h1
    omega
  have hb1 : Nat.log p n < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hb
  rw [padicValNat_factorial hb, padicValNat_factorial hb1] at hval
  have hle : ∀ j ∈ Finset.Ico 1 b, 2 * (n / p ^ j) ≤ (2 * n) / p ^ j := by
    intro j _
    have h1 := Nat.div_mul_le_self n (p ^ j)
    have h2 : (2 * (n / p ^ j)) * p ^ j ≤ 2 * n := by
      calc (2 * (n / p ^ j)) * p ^ j = 2 * ((n / p ^ j) * p ^ j) := by ring
        _ ≤ 2 * n := Nat.mul_le_mul_left 2 h1
    exact (Nat.le_div_iff_mul_le (pow_pos hp.pos j)).mpr h2
  have hsum_sub :
      (∑ j ∈ Finset.Ico 1 b, ((2 * n) / p ^ j - 2 * (n / p ^ j))) +
        2 * ∑ j ∈ Finset.Ico 1 b, n / p ^ j =
      ∑ j ∈ Finset.Ico 1 b, (2 * n) / p ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => Nat.sub_add_cancel (hle j hj)
  omega

private lemma carry_of_digit_ge {n p j : ℕ} (hp : p.Prime)
    (hd : (p + 1) / 2 ≤ (n / p ^ j) % p) :
    1 ≤ (2 * n) / p ^ (j + 1) - 2 * (n / p ^ (j + 1)) := by
  have hpj : 0 < p ^ j := pow_pos hp.pos j
  have hpow : p ^ (j + 1) = p * p ^ j := by rw [pow_succ']
  have hdiv : n / p ^ (j + 1) = (n / p ^ j) / p := by
    rw [hpow, mul_comm, Nat.div_div_eq_div_mul]
  have hq : n / p ^ j = p * ((n / p ^ j) / p) + (n / p ^ j) % p := (Nat.div_add_mod _ _).symm
  have hrem_lb : (n / p ^ j) % p * p ^ j ≤ n - (n / p ^ (j + 1)) * p ^ (j + 1) := by
    have h1 : (n / p ^ j) * p ^ j ≤ n := Nat.div_mul_le_self n (p ^ j)
    have h2 : (n / p ^ (j + 1)) * p ^ (j + 1) + ((n / p ^ j) % p) * p ^ j =
        (n / p ^ j) * p ^ j := by
      rw [hdiv, hpow]
      have := congr_arg (· * p ^ j) hq
      linarith
    omega
  have h2d : p ≤ 2 * ((n / p ^ j) % p) := by omega
  have h2n : (2 * (n / p ^ (j + 1)) + 1) * p ^ (j + 1) ≤ 2 * n := by
    have h1 : (n / p ^ (j + 1)) * p ^ (j + 1) ≤ n := Nat.div_mul_le_self n (p ^ (j + 1))
    calc (2 * (n / p ^ (j + 1)) + 1) * p ^ (j + 1)
      _ = 2 * ((n / p ^ (j + 1)) * p ^ (j + 1)) + p * p ^ j := by rw [hpow]; ring
      _ ≤ 2 * ((n / p ^ (j + 1)) * p ^ (j + 1)) + 2 * (((n / p ^ j) % p) * p ^ j) := by
          have := Nat.mul_le_mul_right (p ^ j) h2d
          linarith
      _ ≤ 2 * n := by omega
  have hge : 2 * (n / p ^ (j + 1)) + 1 ≤ (2 * n) / p ^ (j + 1) :=
    (Nat.le_div_iff_mul_le (pow_pos hp.pos (j + 1))).mpr h2n
  omega

private lemma padicValNat_centralBinom_ge_card_high_digits {n p L : ℕ} (hp : p.Prime) :
    ((Finset.range L).filter fun j => (p + 1) / 2 ≤ (n / p ^ j) % p).card ≤
      padicValNat p n.centralBinom := by
  set b := max (L + 1) (Nat.log p (2 * n) + 1)
  have hb1 : L + 1 ≤ b := le_max_left _ _
  have hb2 : Nat.log p (2 * n) < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  rw [padicValNat_centralBinom_eq hp hb2]
  calc ((Finset.range L).filter fun j => (p + 1) / 2 ≤ (n / p ^ j) % p).card
    _ = ∑ _j ∈ (Finset.range L).filter (fun j => (p + 1) / 2 ≤ (n / p ^ j) % p), 1 := by simp
    _ ≤ ∑ j ∈ (Finset.range L).filter (fun j => (p + 1) / 2 ≤ (n / p ^ j) % p),
          ((2 * n) / p ^ (j + 1) - 2 * (n / p ^ (j + 1))) := by
        apply Finset.sum_le_sum
        intro j hj
        exact carry_of_digit_ge hp (mem_filter.mp hj).2
    _ ≤ ∑ j ∈ Finset.range L, ((2 * n) / p ^ (j + 1) - 2 * (n / p ^ (j + 1))) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ i ∈ Finset.Ico 1 (L + 1), ((2 * n) / p ^ i - 2 * (n / p ^ i)) := by
        refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_coe, mem_range, mem_Ico] at hj ⊢; omega
        · intro j₁ _ j₂ _ h; dsimp only at h; omega
        · intro i hi; simp only [mem_coe, mem_Ico] at hi
          exact ⟨i - 1, by simp only [mem_coe, mem_range]; omega, by dsimp only; omega⟩
        · intro j _; rfl
    _ ≤ ∑ i ∈ Finset.Ico 1 b, ((2 * n) / p ^ i - 2 * (n / p ^ i)) :=
        Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hb1)

private lemma not_dvd_centralBinom_imp_digits_lt {n p : ℕ} (hp : p.Prime)
    (hnd : ¬ p ∣ n.centralBinom) :
    ∀ j : ℕ, ((n / p) / p ^ j) % p < (p + 1) / 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hval0 : padicValNat p n.centralBinom = 0 := by
    by_contra hne
    have hpos : 0 < padicValNat p n.centralBinom := Nat.pos_of_ne_zero hne
    have hpow : p ^ 1 ∣ n.centralBinom :=
      (padicValNat_dvd_iff_le (Nat.centralBinom_pos n).ne').mpr hpos
    exact hnd (by simpa using hpow)
  intro j
  by_contra hge
  push Not at hge
  have hdiv_eq : (n / p) / p ^ j = n / p ^ (j + 1) := by
    rw [Nat.div_div_eq_div_mul, pow_succ']
  rw [hdiv_eq] at hge
  have hcard := padicValNat_centralBinom_ge_card_high_digits (n := n) (p := p) (L := j + 2) hp
  have hmem : j + 1 ∈ (Finset.range (j + 2)).filter fun i => (p + 1) / 2 ≤ (n / p ^ i) % p := by
    simp only [mem_filter, mem_range]; exact ⟨by omega, hge⟩
  have hpos : 1 ≤ ((Finset.range (j + 2)).filter fun i => (p + 1) / 2 ≤ (n / p ^ i) % p).card :=
    Finset.card_pos.mpr ⟨j + 1, hmem⟩
  omega

private lemma not_dvd_centralBinom_of_two_small_digits {m p : ℕ} (hp : p.Prime)
    (hm : 2 * m < p ^ 2) (hd0 : 2 * (m % p) < p) :
    ¬ p ∣ (p * m).centralBinom := by
  have : Fact p.Prime := ⟨hp⟩
  set n := p * m with hn_def
  set b := max 3 (Nat.log p (2 * n) + 1)
  have hb : Nat.log p (2 * n) < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hval0 : padicValNat p n.centralBinom = 0 := by
    rw [padicValNat_centralBinom_eq hp hb]
    apply Finset.sum_eq_zero
    intro j hj
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    rcases j with _ | j
    · omega
    rcases j with _ | j
    · have h1 : (2 * n) / p ^ 1 = 2 * m := by
        simp only [pow_one, hn_def]
        rw [show 2 * (p * m) = p * (2 * m) by ring, Nat.mul_div_cancel_left _ hp.pos]
      have h2 : n / p ^ 1 = m := by simp only [pow_one, hn_def, Nat.mul_div_cancel_left _ hp.pos]
      rw [h1, h2]; omega
    rcases j with _ | j
    · have hdiv_n : n / p ^ 2 = m / p := by
        rw [show p ^ 2 = p * p by ring, hn_def, Nat.mul_div_mul_left _ _ hp.pos]
      have hdiv_2n : (2 * n) / p ^ 2 = 2 * (m / p) := by
        rw [show p ^ 2 = p * p by ring, show 2 * n = p * (2 * m) by rw [hn_def]; ring,
          Nat.mul_div_mul_left _ _ hp.pos]
        have hm_eq : 2 * m = p * (2 * (m / p)) + 2 * (m % p) := by
          have := Nat.div_add_mod m p; linarith
        rw [hm_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hd0, add_zero]
      rw [hdiv_n, hdiv_2n]; omega
    · have h2n_lt : 2 * n < p ^ (j + 3) := by
        have h1 : 2 * n < p ^ 3 := by
          have : 2 * n = p * (2 * m) := by rw [hn_def]; ring
          rw [this, show p ^ 3 = p * p ^ 2 by ring]
          exact Nat.mul_lt_mul_of_pos_left hm hp.pos
        have h2 : p ^ 3 ≤ p ^ (j + 3) := Nat.pow_le_pow_right hp.pos (by omega)
        omega
      rw [Nat.div_eq_of_lt h2n_lt, Nat.div_eq_of_lt (by omega : n < p ^ (j + 3))]
      simp
  intro hdvd
  have h1 : 1 ≤ padicValNat p n.centralBinom :=
    (padicValNat_dvd_iff_le (Nat.centralBinom_pos n).ne').mp (by simpa using hdvd : p ^ 1 ∣ n.centralBinom)
  omega

private lemma dvd_centralBinom_of_forall_padic {n : ℕ} (hn : 0 < n)
    (h : ∀ p ∈ n.primeFactors, padicValNat p n ≤ padicValNat p n.centralBinom) :
    n ∣ n.centralBinom := by
  rw [← Nat.factorization_le_iff_dvd hn.ne' (Nat.centralBinom_pos n).ne']
  intro p
  by_cases hp : p ∈ n.primeFactors
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hpp⟩
    rw [Nat.factorization_def _ hpp, Nat.factorization_def _ hpp]
    exact h p hp
  · have : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
    omega

/-! ### Section 4: The Pure-`Nat` 1/3 Lemma -/

private lemma card_mod_lt_half_case_mid {p a R : ℕ}
    (ha1 : p ≤ 4 * a) (ha2 : p ≤ 4 * (p - a)) (ha_lt : a < p) :
    R / 3 ≤ ((Finset.Icc 1 R).filter fun r => 2 * ((a * r) % p) < p).card := by
  have hp_pos : 0 < p := by omega
  have hstep : ∀ x : ℕ, x < p → (x + a) % p = if x + a < p then x + a else x + a - p := by
    intro x hx
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have htriple : ∀ k < R / 3, ∃ i ∈ ({1, 2, 3} : Finset ℕ),
      2 * ((a * (3 * k + i)) % p) < p := by
    intro k _
    by_contra hall
    push Not at hall
    have h1 := hall 1 (by simp)
    have h2 := hall 2 (by simp)
    have h3 := hall 3 (by simp)
    set x := (a * (3 * k + 1)) % p
    have hx_lt : x < p := Nat.mod_lt _ hp_pos
    have hy_eq : (a * (3 * k + 2)) % p = (x + a) % p := by
      have : a * (3 * k + 2) = a * (3 * k + 1) + a := by ring
      rw [this, Nat.add_mod, Nat.add_mod x a p, Nat.mod_mod]
    set y := (a * (3 * k + 2)) % p
    have hy_lt : y < p := Nat.mod_lt _ hp_pos
    have hz_eq : (a * (3 * k + 3)) % p = (y + a) % p := by
      have : a * (3 * k + 3) = a * (3 * k + 2) + a := by ring
      rw [this, Nat.add_mod, Nat.add_mod y a p, Nat.mod_mod]
    rw [hstep x hx_lt] at hy_eq
    rw [hstep y hy_lt] at hz_eq
    split_ifs at hy_eq hz_eq <;> omega
  choose f hf_mem hf_good using htriple
  let S := (Finset.Icc 1 R).filter fun r => 2 * ((a * r) % p) < p
  have hinj : Set.InjOn (fun k => if hk : k < R / 3 then 3 * k + f k hk else 0) (Finset.range (R / 3)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk1 : k₁ < R / 3 := mem_range.mp hk₁
    have hk2 : k₂ < R / 3 := mem_range.mp hk₂
    simp only [hk1, hk2, ↓reduceDIte] at heq
    have hm1 := hf_mem k₁ hk1
    have hm2 := hf_mem k₂ hk2
    simp only [mem_insert, mem_singleton] at hm1 hm2
    omega
  have hmaps : Finset.image (fun k => if hk : k < R / 3 then 3 * k + f k hk else 0)
      (Finset.range (R / 3)) ⊆ S := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hr
    have hk' : k < R / 3 := mem_range.mp hk
    simp only [hk', ↓reduceDIte, S, mem_filter, mem_Icc]
    have hm := hf_mem k hk'
    simp only [mem_insert, mem_singleton] at hm
    refine ⟨⟨by omega, by omega⟩, hf_good k hk'⟩
  calc R / 3 = (Finset.range (R / 3)).card := (Finset.card_range _).symm
    _ = (Finset.image (fun k => if hk : k < R / 3 then 3 * k + f k hk else 0)
          (Finset.range (R / 3))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ S.card := Finset.card_le_card hmaps

private lemma card_mod_lt_half_case_small {p a R : ℕ}
    (ha_pos : 0 < a) (ha4 : 4 * a < p) :
    2 * R ≤ 5 * ((Finset.Icc 1 R).filter fun r => 2 * ((a * r) % p) < p).card := by
  set G := (Finset.Icc 1 R).filter fun r => 2 * ((a * r) % p) < p
  set B := (Finset.Icc 1 R).filter fun r => p ≤ 2 * ((a * r) % p)
  have hGB : G.card + B.card = R := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 R)
      (p := fun r => 2 * ((a * r) % p) < p)
    have hB : B = (Finset.Icc 1 R).filter fun r => ¬ 2 * ((a * r) % p) < p := by
      ext r; simp only [B, mem_filter, not_lt]
    rw [← hB] at h1
    simpa [Nat.card_Icc] using h1
  set t := (p - 1) / (2 * a)
  have ht2 : 2 ≤ t := by
    have : 2 * (2 * a) ≤ p - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have hta : 2 * (a * t) ≤ p - 1 := by
    have h1 := Nat.div_mul_le_self (p - 1) (2 * a)
    change t * (2 * a) ≤ p - 1 at h1
    linarith
  set K := (a * R) / p
  let Gk : ℕ → Finset ℕ := fun k => G.filter fun r => (a * r) / p = k
  let Bk : ℕ → Finset ℕ := fun k => B.filter fun r => (a * r) / p = k
  have hGsum : G.card = ∑ k ∈ Finset.range (K + 1), (Gk k).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext r; simp only [mem_biUnion, mem_range, Gk, mem_filter]
      constructor
      · intro hr
        have hrR : r ≤ R := (mem_Icc.mp (mem_filter.mp hr).1).2
        refine ⟨(a * r) / p, ?_, hr, rfl⟩
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left a hrR))
      · rintro ⟨_, _, hr, _⟩; exact hr
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro r hr1 hr2
      exact hne ((mem_filter.mp hr1).2.symm.trans (mem_filter.mp hr2).2)
  have hBsum : B.card = ∑ k ∈ Finset.range (K + 1), (Bk k).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext r; simp only [mem_biUnion, mem_range, Bk, mem_filter]
      constructor
      · intro hr
        have hrR : r ≤ R := (mem_Icc.mp (mem_filter.mp hr).1).2
        refine ⟨(a * r) / p, ?_, hr, rfl⟩
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left a hrR))
      · rintro ⟨_, _, hr, _⟩; exact hr
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro r hr1 hr2
      exact hne ((mem_filter.mp hr1).2.symm.trans (mem_filter.mp hr2).2)
  have hblock : ∀ k ∈ Finset.range (K + 1), 2 * (Bk k).card ≤ 3 * (Gk k).card := by
    intro k _
    rcases (Bk k).eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · have hBk_le : (Bk k).card ≤ t + 1 := by
        let r1 := (Bk k).min' hne
        have hr1_mem : r1 ∈ Bk k := Finset.min'_mem _ hne
        have hr1_B := (mem_filter.mp hr1_mem).1
        have hr1_k := (mem_filter.mp hr1_mem).2
        have hr1_rem : p ≤ 2 * ((a * r1) % p) := (mem_filter.mp hr1_B).2
        have hr1_eq : a * r1 = p * k + (a * r1) % p := by
          rw [← hr1_k]; exact (Nat.div_add_mod (a * r1) p).symm
        have hsub : Bk k ⊆ Finset.Icc r1 (r1 + t) := by
          intro r hr
          have hr_ge : r1 ≤ r := Finset.min'_le _ _ hr
          have hr_k := (mem_filter.mp hr).2
          have hr_eq : a * r = p * k + (a * r) % p := by
            rw [← hr_k]; exact (Nat.div_add_mod (a * r) p).symm
          have hr_lt : (a * r) % p < p := Nat.mod_lt _ (by omega)
          have hdiff : 2 * (a * (r - r1)) ≤ p - 1 := by
            have : a * r = a * r1 + a * (r - r1) := by rw [← Nat.mul_add, Nat.add_sub_of_le hr_ge]
            omega
          have hle_t : r - r1 ≤ t :=
            (Nat.le_div_iff_mul_le (by omega : 0 < 2 * a)).mpr (by linarith)
          exact mem_Icc.mpr ⟨hr_ge, by omega⟩
        calc (Bk k).card ≤ (Finset.Icc r1 (r1 + t)).card := Finset.card_le_card hsub
          _ = t + 1 := by simp [Nat.card_Icc]; omega
      have hGk_ge : t ≤ (Gk k).card := by
        obtain ⟨rb, hrb⟩ := hne
        have hrb_B := (mem_filter.mp hrb).1
        have hrb_R : rb ≤ R := (mem_Icc.mp (mem_filter.mp hrb_B).1).2
        have hrb_rem : p ≤ 2 * ((a * rb) % p) := (mem_filter.mp hrb_B).2
        have hrb_k : (a * rb) / p = k := (mem_filter.mp hrb).2
        have hrb_eq : a * rb = k * p + (a * rb) % p := by
          have := (Nat.div_add_mod (a * rb) p).symm
          rw [hrb_k, mul_comm p k] at this; exact this
        let r0 := if k = 0 then 1 else (k * p + a - 1) / a
        have hsub : Finset.Ico r0 (r0 + t) ⊆ Gk k := by
          intro r hr
          simp only [mem_Ico] at hr
          have hr_lo : k * p ≤ a * r := by
            by_cases hk0 : k = 0
            · subst hk0; simp
            · have hr0_def : r0 = (k * p + a - 1) / a := if_neg hk0
              have h1 : k * p ≤ a * r0 := by
                rw [hr0_def]
                have hdm := Nat.div_add_mod (k * p + a - 1) a
                have hlt := Nat.mod_lt (k * p + a - 1) ha_pos
                omega
              calc k * p ≤ a * r0 := h1
                _ ≤ a * r := Nat.mul_le_mul_left a hr.1
          have hr_hi : 2 * (a * r - k * p) < p := by
            by_cases hk0 : k = 0
            · subst hk0
              have hr0_def : r0 = 1 := if_pos rfl
              have hr_le : r ≤ t := by omega
              have h1 : a * r ≤ a * t := Nat.mul_le_mul_left a hr_le
              simp only [zero_mul, Nat.sub_zero]
              omega
            · have hr0_def : r0 = (k * p + a - 1) / a := if_neg hk0
              have h1 : a * r0 ≤ k * p + a - 1 := by
                rw [hr0_def, mul_comm]; exact Nat.div_mul_le_self _ _
              have hr_le : r ≤ r0 + (t - 1) := by omega
              have h2 : a * r ≤ a * r0 + a * (t - 1) := by
                calc a * r ≤ a * (r0 + (t - 1)) := Nat.mul_le_mul_left a hr_le
                  _ = a * r0 + a * (t - 1) := Nat.mul_add _ _ _
              have h3 : a + a * (t - 1) = a * t := by
                rw [show a + a * (t - 1) = a * (1 + (t - 1)) by ring, show 1 + (t - 1) = t by omega]
              have h4 : a * r ≤ k * p + a * t - 1 := by omega
              omega
          have hr_pos : 1 ≤ r := by
            by_cases hk0 : k = 0
            · have : r0 = 1 := if_pos hk0; omega
            · have : 1 ≤ k * p := Nat.mul_pos (Nat.pos_of_ne_zero hk0) (by omega)
              have : 0 < a * r := by omega
              exact Nat.pos_of_mul_pos_left this
          have hr_lt_rb : r < rb := by
            have : a * r < a * rb := by omega
            exact Nat.lt_of_mul_lt_mul_left this
          have hr_div : (a * r) / p = k := by
            apply Nat.div_eq_of_lt_le
            · linarith
            · have : a * r < k * p + p := by omega
              linarith
          have hr_mod : (a * r) % p = a * r - k * p := by
            have hdm := Nat.div_add_mod (a * r) p
            rw [hr_div, mul_comm p k] at hdm; omega
          simp only [Gk, G, mem_filter, mem_Icc]
          exact ⟨⟨⟨hr_pos, by omega⟩, by omega⟩, hr_div⟩
        calc t = (Finset.Ico r0 (r0 + t)).card := by simp
          _ ≤ (Gk k).card := Finset.card_le_card hsub
      omega
  have h2B : 2 * B.card ≤ 3 * G.card := by
    rw [hBsum, hGsum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum hblock
  omega

private lemma card_mod_lt_half_case_large {p a R : ℕ}
    (hp_odd : p % 2 = 1) (ha_lt : a < p) (hb4 : 4 * (p - a) < p)
    (hR_big : 10 * p ≤ (p - a) * R) (hR30 : 30 ≤ R) :
    R - 2 ≤ 3 * ((Finset.Icc 1 R).filter fun r => 2 * ((a * r) % p) < p).card := by
  set b := p - a
  have hb_pos : 0 < b := by omega
  have hp_pos : 0 < p := by omega
  set G := (Finset.Icc 1 R).filter fun r => 2 * ((a * r) % p) < p
  set G' := (Finset.Icc 1 R).filter fun r => p < 2 * ((b * r) % p)
  set B' := (Finset.Icc 1 R).filter fun r => 2 * ((b * r) % p) ≤ p
  have hG'_sub : G' ⊆ G := by
    intro r hr
    simp only [G', G, mem_filter] at hr ⊢
    refine ⟨hr.1, ?_⟩
    have hsum : (a * r + b * r) % p = 0 := by
      rw [← Nat.add_mul, show a + b = p by omega, Nat.mul_mod_right]
    have hmod_lt : (b * r) % p < p := Nat.mod_lt _ hp_pos
    have hmod_pos : 0 < (b * r) % p := by omega
    have har : (a * r) % p = p - (b * r) % p := by
      have h1 : ((a * r) % p + (b * r) % p) % p = 0 := by
        rw [← Nat.add_mod]; exact hsum
      have h2 : (a * r) % p < p := Nat.mod_lt _ hp_pos
      have h3 : (a * r) % p + (b * r) % p = p := by
        by_contra hne
        have hlt2 : (a * r) % p + (b * r) % p < 2 * p := by omega
        have hdiv : p ∣ (a * r) % p + (b * r) % p := Nat.dvd_of_mod_eq_zero h1
        obtain ⟨q, hq⟩ := hdiv
        rcases q with _ | _ | q
        · omega
        · omega
        · nlinarith
      omega
    omega
  have hGB' : G'.card + B'.card = R := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 R)
      (p := fun r => p < 2 * ((b * r) % p))
    have hB : B' = (Finset.Icc 1 R).filter fun r => ¬ p < 2 * ((b * r) % p) := by
      ext r; simp only [B', mem_filter, not_lt]
    rw [← hB] at h1
    simpa [Nat.card_Icc] using h1
  set t := (p - 1) / (2 * b)
  have ht2 : 2 ≤ t := by
    have : 2 * (2 * b) ≤ p - 1 := by omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr this
  have htb : 2 * (b * t) ≤ p - 1 := by
    have h1 := Nat.div_mul_le_self (p - 1) (2 * b)
    change t * (2 * b) ≤ p - 1 at h1
    linarith
  set K := (b * R) / p
  let Gk : ℕ → Finset ℕ := fun k => G'.filter fun r => (b * r) / p = k
  let Bk : ℕ → Finset ℕ := fun k => B'.filter fun r => (b * r) / p = k
  have hGsum : G'.card = ∑ k ∈ Finset.range (K + 1), (Gk k).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext r; simp only [mem_biUnion, mem_range, Gk, mem_filter]
      constructor
      · intro hr
        have hrR : r ≤ R := (mem_Icc.mp (mem_filter.mp hr).1).2
        refine ⟨(b * r) / p, ?_, hr, rfl⟩
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left b hrR))
      · rintro ⟨_, _, hr, _⟩; exact hr
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro r hr1 hr2
      exact hne ((mem_filter.mp hr1).2.symm.trans (mem_filter.mp hr2).2)
  have hBsum : B'.card = ∑ k ∈ Finset.range (K + 1), (Bk k).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext r; simp only [mem_biUnion, mem_range, Bk, mem_filter]
      constructor
      · intro hr
        have hrR : r ≤ R := (mem_Icc.mp (mem_filter.mp hr).1).2
        refine ⟨(b * r) / p, ?_, hr, rfl⟩
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left b hrR))
      · rintro ⟨_, _, hr, _⟩; exact hr
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro r hr1 hr2
      exact hne ((mem_filter.mp hr1).2.symm.trans (mem_filter.mp hr2).2)
  have hBk_le_all : ∀ k, (Bk k).card ≤ t + 1 := by
    intro k
    rcases (Bk k).eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    · let r1 := (Bk k).min' hne
      have hr1_mem : r1 ∈ Bk k := Finset.min'_mem _ hne
      have hr1_k := (mem_filter.mp hr1_mem).2
      have hr1_eq : b * r1 = p * k + (b * r1) % p := by
        rw [← hr1_k]; exact (Nat.div_add_mod (b * r1) p).symm
      have hsub : Bk k ⊆ Finset.Icc r1 (r1 + t) := by
        intro r hr
        have hr_ge : r1 ≤ r := Finset.min'_le _ _ hr
        have hr_B := (mem_filter.mp hr).1
        have hr_rem : 2 * ((b * r) % p) ≤ p := (mem_filter.mp hr_B).2
        have hr_k := (mem_filter.mp hr).2
        have hr_eq : b * r = p * k + (b * r) % p := by
          rw [← hr_k]; exact (Nat.div_add_mod (b * r) p).symm
        have hdiff : 2 * (b * (r - r1)) ≤ p - 1 := by
          have : b * r = b * r1 + b * (r - r1) := by rw [← Nat.mul_add, Nat.add_sub_of_le hr_ge]
          omega
        have hle_t : r - r1 ≤ t :=
          (Nat.le_div_iff_mul_le (by omega : 0 < 2 * b)).mpr (by linarith)
        exact mem_Icc.mpr ⟨hr_ge, by omega⟩
      calc (Bk k).card ≤ (Finset.Icc r1 (r1 + t)).card := Finset.card_le_card hsub
        _ = t + 1 := by simp [Nat.card_Icc]; omega
  have hGk_ge_lt : ∀ k < K, t ≤ (Gk k).card := by
    intro k hk
    have hkpR : (k + 1) * p ≤ b * R := by
      have : (k + 1) * p ≤ K * p := Nat.mul_le_mul_right p hk
      exact this.trans (Nat.div_mul_le_self (b * R) p)
    let r0 := (k * p + p / 2) / b + 1
    have hsub : Finset.Ico r0 (r0 + t) ⊆ Gk k := by
      intro r hr
      simp only [mem_Ico] at hr
      have hr0_lo : k * p + p / 2 < b * r0 := by
        have hdm := Nat.div_add_mod (k * p + p / 2) b
        have hlt := Nat.mod_lt (k * p + p / 2) hb_pos
        have : b * r0 = b * ((k * p + p / 2) / b) + b := by dsimp only [r0]; ring
        omega
      have hr0_hi : b * r0 ≤ k * p + p / 2 + b := by
        have hle := Nat.div_mul_le_self (k * p + p / 2) b
        have : b * r0 = ((k * p + p / 2) / b) * b + b := by dsimp only [r0]; ring
        omega
      have hr_lo : k * p + p / 2 < b * r :=
        lt_of_lt_of_le hr0_lo (Nat.mul_le_mul_left b hr.1)
      have hr_hi : b * r < (k + 1) * p := by
        have hr_le : r ≤ r0 + (t - 1) := by omega
        have h1 : b * r ≤ b * r0 + b * (t - 1) := by
          calc b * r ≤ b * (r0 + (t - 1)) := Nat.mul_le_mul_left b hr_le
            _ = b * r0 + b * (t - 1) := Nat.mul_add _ _ _
        have h2 : b + b * (t - 1) = b * t := by
          rw [show b + b * (t - 1) = b * (1 + (t - 1)) by ring, show 1 + (t - 1) = t by omega]
        have h3 : (k + 1) * p = k * p + p := by ring
        omega
      have hr_R : r ≤ R := by
        have : b * r < b * R := lt_of_lt_of_le hr_hi hkpR
        exact (Nat.lt_of_mul_lt_mul_left this).le
      have hr_pos : 1 ≤ r := by
        have : 1 ≤ r0 := Nat.succ_le_succ (Nat.zero_le _)
        omega
      have hr_div : (b * r) / p = k := by
        apply Nat.div_eq_of_lt_le
        · omega
        · exact hr_hi
      have hr_mod : (b * r) % p = b * r - k * p := by
        have hdm := Nat.div_add_mod (b * r) p
        rw [hr_div, mul_comm p k] at hdm; omega
      simp only [Gk, G', mem_filter, mem_Icc]
      exact ⟨⟨⟨hr_pos, hr_R⟩, by omega⟩, hr_div⟩
    calc t = (Finset.Ico r0 (r0 + t)).card := by simp
      _ ≤ (Gk k).card := Finset.card_le_card hsub
  have h2B_lt : 2 * ∑ k ∈ Finset.range K, (Bk k).card ≤ 3 * ∑ k ∈ Finset.range K, (Gk k).card := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have h1 := hBk_le_all k
    have h2 := hGk_ge_lt k (mem_range.mp hk)
    omega
  have ht_le_R : 20 * t ≤ R := by
    have h1 : 20 * (2 * (b * t)) ≤ 20 * p := by omega
    have h2 : 20 * p ≤ 2 * (b * R) := by omega
    have : 2 * b * (20 * t) ≤ 2 * b * R := by linarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hB_split : B'.card = (∑ k ∈ Finset.range K, (Bk k).card) + (Bk K).card := by
    rw [hBsum, Finset.sum_range_succ]
  have hG_ge_sum : ∑ k ∈ Finset.range K, (Gk k).card ≤ G'.card := by
    rw [hGsum, Finset.sum_range_succ]; omega
  have hBK : (Bk K).card ≤ t + 1 := hBk_le_all K
  have hG_ge : G'.card ≤ G.card := Finset.card_le_card hG'_sub
  omega

private lemma card_mod_lt_half {p q R : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hnd : ¬ p ∣ q) (hR30 : 30 ≤ R) (hgood : 10 * p ≤ (p - q % p) * R) :
    R - 2 ≤ 3 * ((Finset.Icc 1 R).filter fun r => 2 * ((q * r) % p) < p).card := by
  set a := q % p
  have ha_lt : a < p := Nat.mod_lt q hp.pos
  have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hcong : ((Finset.Icc 1 R).filter fun r => 2 * ((q * r) % p) < p) =
      ((Finset.Icc 1 R).filter fun r => 2 * ((a * r) % p) < p) := by
    ext r; simp only [mem_filter, a, Nat.mul_mod, Nat.mod_mod]
  rw [hcong]
  have hp_odd : p % 2 = 1 := by
    have := hp.eq_two_or_odd; omega
  by_cases h1 : 4 * a < p
  · have := card_mod_lt_half_case_small (R := R) ha_pos h1; omega
  · by_cases h2 : 4 * (p - a) < p
    · exact card_mod_lt_half_case_large hp_odd ha_lt h2 hgood hR30
    · have := card_mod_lt_half_case_mid (R := R) (by omega) (by omega) ha_lt; omega

/-! ### Section 5: Base-`p` digit counting and `|E_p|` upper bound -/

private lemma card_low_digits_pow {p : ℕ} (hp : 2 ≤ p) : ∀ d : ℕ,
    ((Finset.range (p ^ d)).filter fun m => ∀ j < d, (m / p ^ j) % p < (p + 1) / 2).card =
      ((p + 1) / 2) ^ d := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    set S := (Finset.range (p ^ d)).filter fun m => ∀ j < d, (m / p ^ j) % p < (p + 1) / 2
    set T := (Finset.range (p ^ (d + 1))).filter fun m =>
      ∀ j < d + 1, (m / p ^ j) % p < (p + 1) / 2
    have hbij : T = (S ×ˢ Finset.range ((p + 1) / 2)).image (fun x => x.1 * p + x.2) := by
      ext m
      simp only [T, S, mem_filter, mem_range, mem_image, mem_product, Prod.exists]
      constructor
      · rintro ⟨hm, hdig⟩
        refine ⟨m / p, m % p, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul (by omega)]
          simpa [pow_succ] using hm
        · intro j hj
          have h1 : (m / p) / p ^ j = m / p ^ (j + 1) := by
            rw [Nat.div_div_eq_div_mul, pow_succ']
          rw [h1]
          exact hdig (j + 1) (by omega)
        · simpa using hdig 0 (by omega)
        · rw [mul_comm]; exact Nat.div_add_mod m p
      · rintro ⟨q, r, ⟨⟨hq, hqdig⟩, hr⟩, rfl⟩
        have hrp : r < p := by omega
        refine ⟨?_, ?_⟩
        · rw [pow_succ]
          have : q + 1 ≤ p ^ d := hq
          nlinarith
        · intro j hj
          rcases j with _ | j
          · simp only [pow_zero, Nat.div_one, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrp]
            exact hr
          · have h1 : (q * p + r) / p ^ (j + 1) = q / p ^ j := by
              rw [pow_succ', ← Nat.div_div_eq_div_mul, mul_comm q p,
                Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrp, add_zero]
            rw [h1]
            exact hqdig j (by omega)
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * p + x.2) ↑(S ×ˢ Finset.range ((p + 1) / 2)) := by
      rintro ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq
      simp only [mem_coe, mem_product, mem_range] at h₁ h₂
      dsimp only at heq
      have hr1 : r₁ < p := by omega
      have hr2 : r₂ < p := by omega
      have hmod : r₁ = r₂ := by
        have h := congr_arg (· % p) heq
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at h
        exact h
      have hdiv : q₁ = q₂ := by
        have h := congr_arg (· / p) heq
        rw [mul_comm q₁ p, mul_comm q₂ p, Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2, add_zero, add_zero] at h
        exact h
      exact Prod.ext hdiv hmod
    rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_product, ih, Finset.card_range, pow_succ]

private lemma card_low_digits_Icc_le {p : ℕ} (hp : 2 ≤ p) (d Q : ℕ) :
    ((Finset.range (Q + 1)).filter fun m => ∀ j < d, (m / p ^ j) % p < (p + 1) / 2).card ≤
      (Q / p ^ d + 1) * ((p + 1) / 2) ^ d := by
  have hpd : 0 < p ^ d := pow_pos (by omega) d
  set A := (Finset.range (p ^ d)).filter fun r => ∀ j < d, (r / p ^ j) % p < (p + 1) / 2
  have hsub : ((Finset.range (Q + 1)).filter fun m => ∀ j < d, (m / p ^ j) % p < (p + 1) / 2) ⊆
      (Finset.range (Q / p ^ d + 1)).biUnion fun a => A.image fun r => a * p ^ d + r := by
    intro m hm
    simp only [mem_filter, mem_range] at hm
    simp only [mem_biUnion, mem_range, mem_image, A, mem_filter]
    refine ⟨m / p ^ d, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)), m % p ^ d,
      ⟨Nat.mod_lt m hpd, ?_⟩, ?_⟩
    · intro j hj
      have hpow : p ^ d = p ^ j * (p * p ^ (d - 1 - j)) := by
        rw [← pow_succ', ← pow_add, show j + (d - 1 - j + 1) = d by omega]
      have hdiv : (m / p ^ d * p ^ d + m % p ^ d) / p ^ j =
          (m / p ^ d * p ^ (d - 1 - j)) * p + (m % p ^ d) / p ^ j := by
        have h1 : m / p ^ d * p ^ d = p ^ j * ((m / p ^ d * p ^ (d - 1 - j)) * p) := by
          rw [hpow]; ring
        rw [h1, Nat.mul_add_div (pow_pos (by omega) j)]
      have hmeq : m / p ^ d * p ^ d + m % p ^ d = m := by
        rw [mul_comm]; exact Nat.div_add_mod m (p ^ d)
      rw [hmeq] at hdiv
      have hmod : (m / p ^ j) % p = ((m % p ^ d) / p ^ j) % p := by
        rw [hdiv, Nat.mul_add_mod_self_right]
      rw [← hmod]
      exact hm.2 j hj
    · rw [mul_comm]; exact Nat.div_add_mod m (p ^ d)
  calc ((Finset.range (Q + 1)).filter fun m => ∀ j < d, (m / p ^ j) % p < (p + 1) / 2).card
    _ ≤ ((Finset.range (Q / p ^ d + 1)).biUnion fun a => A.image fun r => a * p ^ d + r).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ _a ∈ Finset.range (Q / p ^ d + 1), (A.image fun r => _a * p ^ d + r).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ Finset.range (Q / p ^ d + 1), A.card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = (Q / p ^ d + 1) * ((p + 1) / 2) ^ d := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, card_low_digits_pow hp d]

private def Ep (N p : ℕ) : Finset ℕ :=
  (Finset.Ico 1 N).filter fun n => p ∣ n ∧ ¬ p ∣ n.centralBinom

private lemma card_Ep_le {p : ℕ} (hp : p.Prime) (d N : ℕ) :
    (Ep N p).card ≤ (N / p ^ (d + 1) + 1) * ((p + 1) / 2) ^ d := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [Ep]
  set Q := (N - 1) / p
  have hQ : Q / p ^ d ≤ N / p ^ (d + 1) := by
    rw [show Q / p ^ d = (N - 1) / (p * p ^ d) by exact Nat.div_div_eq_div_mul _ _ _,
      ← pow_succ']
    exact Nat.div_le_div_right (Nat.sub_le N 1)
  have hsub : (Ep N p).image (· / p) ⊆
      (Finset.range (Q + 1)).filter fun m => ∀ j < d, (m / p ^ j) % p < (p + 1) / 2 := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    simp only [Ep, mem_filter, mem_Ico] at hn
    simp only [mem_filter, mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)), fun j _ =>
      not_dvd_centralBinom_imp_digits_lt hp hn.2.2 j⟩
  have hinj : Set.InjOn (· / p) (Ep N p) := by
    intro n₁ hn₁ n₂ hn₂ hdiv
    dsimp only at hdiv
    have h1 := (mem_filter.mp hn₁).2.1
    have h2 := (mem_filter.mp hn₂).2.1
    rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, hdiv]
  calc (Ep N p).card
    _ = ((Ep N p).image (· / p)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.range (Q + 1)).filter fun m => ∀ j < d, (m / p ^ j) % p < (p + 1) / 2).card :=
        Finset.card_le_card hsub
    _ ≤ (Q / p ^ d + 1) * ((p + 1) / 2) ^ d := card_low_digits_Icc_le hp.two_le d Q
    _ ≤ (N / p ^ (d + 1) + 1) * ((p + 1) / 2) ^ d :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_right hQ 1)

/-! ### Section 6: Small primes Chebyshev variance bound -/

private noncomputable def digitInd (p j n : ℕ) : ℝ :=
  if (p + 1) / 2 ≤ (n / p ^ j) % p then 1 else 0

private noncomputable def qprob (p : ℕ) : ℝ :=
  ((p - (p + 1) / 2 : ℕ) : ℝ) / p

private lemma sum_centered_digits_one {p : ℕ} (hp : 2 ≤ p) :
    (∑ r ∈ Finset.range p, (digitInd p 0 r - qprob p)) = 0 ∧
    (∑ r ∈ Finset.range p, (digitInd p 0 r - qprob p) ^ 2) = (p : ℝ) * qprob p * (1 - qprob p) := by
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  set k := (p + 1) / 2
  have hk_le : k ≤ p := by omega
  have hind : ∀ r ∈ Finset.range p, digitInd p 0 r = if k ≤ r then 1 else 0 := by
    intro r hr
    simp only [digitInd, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (mem_range.mp hr), k]
  have hcard : ((Finset.range p).filter (k ≤ ·)).card = p - k := by
    have heq : (Finset.range p).filter (k ≤ ·) = Finset.Ico k p := by
      ext r; simp only [mem_filter, mem_range, mem_Ico]; tauto
    rw [heq, Nat.card_Ico]
  have hsum1 : ∑ r ∈ Finset.range p, digitInd p 0 r = ((p - k : ℕ) : ℝ) := by
    calc ∑ r ∈ Finset.range p, digitInd p 0 r
      _ = ∑ r ∈ Finset.range p, if k ≤ r then (1 : ℝ) else 0 := Finset.sum_congr rfl hind
      _ = (((Finset.range p).filter (k ≤ ·)).card : ℝ) := by simp [Finset.sum_boole]
      _ = ((p - k : ℕ) : ℝ) := by rw [hcard]
  have hsum2 : ∑ r ∈ Finset.range p, (digitInd p 0 r) ^ 2 = ((p - k : ℕ) : ℝ) := by
    calc ∑ r ∈ Finset.range p, (digitInd p 0 r) ^ 2
      _ = ∑ r ∈ Finset.range p, digitInd p 0 r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          unfold digitInd; split_ifs <;> norm_num
      _ = ((p - k : ℕ) : ℝ) := hsum1
  have hq : (p : ℝ) * qprob p = ((p - k : ℕ) : ℝ) := by
    unfold qprob; change (p : ℝ) * (((p - k : ℕ) : ℝ) / p) = _; field_simp [hp0]
  constructor
  · rw [Finset.sum_sub_distrib, hsum1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hq, sub_self]
  · have hexp : ∑ r ∈ Finset.range p, (digitInd p 0 r - qprob p) ^ 2 =
        (∑ r ∈ Finset.range p, (digitInd p 0 r) ^ 2) -
          2 * qprob p * (∑ r ∈ Finset.range p, digitInd p 0 r) +
          (p : ℝ) * (qprob p) ^ 2 := by
      have : ∀ r ∈ Finset.range p, (digitInd p 0 r - qprob p) ^ 2 =
          (digitInd p 0 r) ^ 2 - 2 * qprob p * digitInd p 0 r + (qprob p) ^ 2 := by
        intro r _; ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hexp, hsum2, hsum1, ← hq]
    ring

private lemma sum_centered_sq_digits {p : ℕ} (hp : 2 ≤ p) : ∀ L : ℕ,
    ∑ n ∈ Finset.range (p ^ L), (∑ j ∈ Finset.range L, (digitInd p j n - qprob p)) ^ 2 =
      (p : ℝ) ^ L * L * qprob p * (1 - qprob p) := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    have h1 := sum_centered_digits_one hp
    have hsplit : ∑ n ∈ Finset.range (p ^ (L + 1)),
        (∑ j ∈ Finset.range (L + 1), (digitInd p j n - qprob p)) ^ 2 =
        ∑ m ∈ Finset.range (p ^ L), ∑ r ∈ Finset.range p,
          ((∑ j ∈ Finset.range L, (digitInd p j m - qprob p)) + (digitInd p 0 r - qprob p)) ^ 2 := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij (fun n => (n / p, n % p)) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [mem_range, mem_product] at hn ⊢
        refine ⟨(Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using hn),
          Nat.mod_lt n (by omega)⟩
      · intro n₁ _ n₂ _ h
        simp only [Prod.mk.injEq] at h
        rw [← Nat.div_add_mod n₁ p, ← Nat.div_add_mod n₂ p, h.1, h.2]
      · rintro ⟨m, r⟩ hmr
        simp only [mem_coe, mem_product, mem_range] at hmr
        refine ⟨m * p + r, by simp only [mem_coe, mem_range]; rw [pow_succ]; have : m + 1 ≤ p ^ L := hmr.1; nlinarith, ?_⟩
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [mul_comm m p, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hmr.2, add_zero]
        · dsimp only
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmr.2]
      · intro n _
        congr 1
        rw [Finset.sum_range_succ']
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp only [digitInd, _root_.pow_succ', ← Nat.div_div_eq_div_mul]
        · simp only [digitInd, pow_zero, Nat.div_one, Nat.mod_mod]
    rw [hsplit]
    have hinner : ∀ m ∈ Finset.range (p ^ L),
        ∑ r ∈ Finset.range p,
          ((∑ j ∈ Finset.range L, (digitInd p j m - qprob p)) + (digitInd p 0 r - qprob p)) ^ 2 =
        (p : ℝ) * (∑ j ∈ Finset.range L, (digitInd p j m - qprob p)) ^ 2 +
          (p : ℝ) * qprob p * (1 - qprob p) := by
      intro m _
      set A := ∑ j ∈ Finset.range L, (digitInd p j m - qprob p)
      have hexp : ∀ r ∈ Finset.range p,
          (A + (digitInd p 0 r - qprob p)) ^ 2 =
          A ^ 2 + 2 * A * (digitInd p 0 r - qprob p) + (digitInd p 0 r - qprob p) ^ 2 := by
        intro r _; ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, h1.1, mul_zero, add_zero, h1.2, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ih,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

private lemma card_few_high_digits_le {p : ℕ} (hp : p.Prime) (K N : ℕ) (hN : 1 ≤ N)
    (hL : 6 * K ≤ Nat.log p N + 1) :
    (((Finset.Ico 1 N).filter fun n => padicValNat p n.centralBinom < K).card : ℝ) ≤
      36 * (p : ℝ) * N / (Nat.log p N + 1 : ℝ) := by
  set L := Nat.log p N + 1
  have hLpos : (0 : ℝ) < L := by positivity
  have hNlt : N < p ^ L := Nat.lt_pow_succ_log_self hp.one_lt N
  have hpL_le : (p : ℝ) ^ L ≤ (p : ℝ) * N := by
    have h1 : p ^ (Nat.log p N) ≤ N := Nat.pow_log_le_self p (by omega)
    have h2 : p ^ L ≤ p * N := by
      dsimp only [L]; rw [pow_succ']; exact Nat.mul_le_mul_left p h1
    exact_mod_cast h2
  have hq_ge : (1 / 3 : ℝ) ≤ qprob p := by
    unfold qprob
    have hp2 : 2 ≤ p := hp.two_le
    have h1 : p ≤ 3 * (p - (p + 1) / 2) := by omega
    rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hp.pos)]
    exact_mod_cast (by omega : 1 * p ≤ (p - (p + 1) / 2) * 3)
  have hq_le : qprob p ≤ 1 := by
    unfold qprob
    rw [div_le_one (by exact_mod_cast hp.pos)]
    exact_mod_cast Nat.sub_le p _
  have hq_nonneg : 0 ≤ qprob p := by unfold qprob; positivity
  set Bad := (Finset.Ico 1 N).filter fun n => padicValNat p n.centralBinom < K
  have hsub : Bad ⊆ Finset.range (p ^ L) := fun n hn =>
    mem_range.mpr (lt_trans (mem_Ico.mp (mem_filter.mp hn).1).2 hNlt)
  have hterm : ∀ n ∈ Bad, ((L : ℝ) / 6) ^ 2 ≤
      (∑ j ∈ Finset.range L, (digitInd p j n - qprob p)) ^ 2 := by
    intro n hn
    have hltK : padicValNat p n.centralBinom < K := (mem_filter.mp hn).2
    have hcnt : ((Finset.range L).filter fun j => (p + 1) / 2 ≤ (n / p ^ j) % p).card < K :=
      lt_of_le_of_lt (padicValNat_centralBinom_ge_card_high_digits hp) hltK
    have hsum_ind : ∑ j ∈ Finset.range L, digitInd p j n =
        (((Finset.range L).filter fun j => (p + 1) / 2 ≤ (n / p ^ j) % p).card : ℝ) := by
      simp [digitInd, Finset.sum_boole]
    have hsum_diff : ∑ j ∈ Finset.range L, (digitInd p j n - qprob p) =
        (((Finset.range L).filter fun j => (p + 1) / 2 ≤ (n / p ^ j) % p).card : ℝ) -
          (L : ℝ) * qprob p := by
      rw [Finset.sum_sub_distrib, hsum_ind, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum_diff]
    have hK_le : (K : ℝ) ≤ (L : ℝ) / 6 := by
      have : (6 * K : ℝ) ≤ L := by exact_mod_cast hL
      linarith
    have hcnt_le : (((Finset.range L).filter fun j => (p + 1) / 2 ≤ (n / p ^ j) % p).card : ℝ) ≤ K := by
      exact_mod_cast hcnt.le
    have hLq : (L : ℝ) / 3 ≤ (L : ℝ) * qprob p := by
      have := mul_le_mul_of_nonneg_left hq_ge hLpos.le; linarith
    have hdiff : (L : ℝ) / 6 ≤ (L : ℝ) * qprob p -
        (((Finset.range L).filter fun j => (p + 1) / 2 ≤ (n / p ^ j) % p).card : ℝ) := by
      linarith
    nlinarith
  have hsum_le : (Bad.card : ℝ) * ((L : ℝ) / 6) ^ 2 ≤ (p : ℝ) ^ L * L := by
    calc (Bad.card : ℝ) * ((L : ℝ) / 6) ^ 2
      _ = ∑ _n ∈ Bad, ((L : ℝ) / 6) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Bad, (∑ j ∈ Finset.range L, (digitInd p j n - qprob p)) ^ 2 :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ n ∈ Finset.range (p ^ L), (∑ j ∈ Finset.range L, (digitInd p j n - qprob p)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ = (p : ℝ) ^ L * L * (qprob p * (1 - qprob p)) := by
          rw [sum_centered_sq_digits hp.two_le L]; ring
      _ ≤ (p : ℝ) ^ L * L * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith
      _ = (p : ℝ) ^ L * L := mul_one _
  have hmul : (Bad.card : ℝ) * (L : ℝ) ^ 2 ≤ 36 * (p : ℝ) * N * L := by
    have h1 : (p : ℝ) ^ L * L ≤ (p : ℝ) * N * L := mul_le_mul_of_nonneg_right hpL_le hLpos.le
    linarith
  have hL_eq : (Nat.log p N : ℝ) + 1 = (L : ℝ) := by dsimp only [L]; push_cast; rfl
  rw [hL_eq, le_div_iff₀ hLpos]
  have : (Bad.card : ℝ) * L * L ≤ (36 * (p : ℝ) * N) * L := by linarith
  exact le_of_mul_le_mul_right this hLpos

private lemma card_dvd_Ico_le (N d : ℕ) (hd : 0 < d) :
    ((Finset.Ico 1 N).filter (d ∣ ·)).card ≤ N / d := by
  have hsub : ((Finset.Ico 1 N).filter (d ∣ ·)).image (· / d) ⊆ Finset.Icc 1 (N / d) := by
    intro q hq
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hq
    simp only [mem_filter, mem_Ico] at hn
    simp only [mem_Icc]
    refine ⟨?_, Nat.div_le_div_right (le_of_lt hn.1.2)⟩
    obtain ⟨k, rfl⟩ := hn.2
    rw [Nat.mul_div_cancel_left k hd]
    rcases eq_or_ne k 0 with rfl | hk
    · simp at hn
    · exact Nat.one_le_iff_ne_zero.mpr hk
  have hinj : Set.InjOn (· / d) ((Finset.Ico 1 N).filter (d ∣ ·)) := by
    intro n₁ hn₁ n₂ hn₂ h
    dsimp only at h
    rw [← Nat.mul_div_cancel' (mem_filter.mp hn₁).2, ← Nat.mul_div_cancel' (mem_filter.mp hn₂).2, h]
  calc ((Finset.Ico 1 N).filter (d ∣ ·)).card
    _ = (((Finset.Ico 1 N).filter (d ∣ ·)).image (· / d)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (N / d)).card := Finset.card_le_card hsub
    _ = N / d := by simp [Nat.card_Icc]

private lemma sum_inv_mul_sub_one_le (B M : ℕ) (hB : 1 ≤ B) :
    ∑ m ∈ Finset.Ioc B M, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 / (B : ℝ) := by
  induction M with
  | zero =>
    have : Finset.Ioc B 0 = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; positivity
  | succ M ih =>
    by_cases hBM : B ≤ M
    · have hrec : ∑ m ∈ Finset.Ioc B (M + 1), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) =
          (1 : ℝ) / B - 1 / ((M + 1 : ℕ) : ℝ) := by
        clear ih
        induction M, hBM using Nat.le_induction with
        | base =>
          have h1 : Finset.Ioc B (B + 1) = {B + 1} := by
            ext k; simp only [mem_Ioc, mem_singleton]; omega
          rw [h1, Finset.sum_singleton]
          have hBp : (0 : ℝ) < B := by positivity
          have hBp1 : (0 : ℝ) < (B : ℝ) + 1 := by linarith
          push_cast; field_simp [hBp.ne', hBp1.ne']; ring
        | succ k hBk ihk =>
          have hsplit : Finset.Ioc B (k + 2) = insert (k + 2) (Finset.Ioc B (k + 1)) := by
            ext m; simp only [mem_Ioc, mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp), ihk]
          have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
          have h3 : (0 : ℝ) < (B : ℝ) := by positivity
          push_cast
          have hsub : (k : ℝ) + 2 - 1 = (k : ℝ) + 1 := by ring
          rw [hsub]
          field_simp [h1.ne', h2.ne', h3.ne']
          ring
      rw [hrec]
      linarith [show (0 : ℝ) ≤ 1 / ((M + 1 : ℕ) : ℝ) by positivity]
    · have : Finset.Ioc B (M + 1) = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [this, Finset.sum_empty]; positivity

private lemma card_bad_small_le (B : ℕ) :
    ∃ M_s : ℕ, ∀ N ≥ M_s,
      (((Finset.Ico 1 N).filter fun n =>
          ∃ p ∈ n.primeFactors, p ≤ B ∧ padicValNat p n.centralBinom < padicValNat p n).card : ℝ) ≤
        (1 / 10000 : ℝ) * N := by
  set K := 16
  set Lmin := max (6 * K) (36 * (B + 1) * (B + 1) * 30000)
  refine ⟨max 2 ((B + 2) ^ Lmin), ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := by omega
  set S_small := (Finset.Ico 1 N).filter fun n =>
    ∃ p ∈ n.primeFactors, p ≤ B ∧ padicValNat p n.centralBinom < padicValNat p n
  set P := (Finset.Icc 2 B).filter Nat.Prime
  have hsub : S_small ⊆ P.biUnion fun p =>
      ((Finset.Ico 1 N).filter (p ^ K ∣ ·)) ∪
      ((Finset.Ico 1 N).filter fun n => padicValNat p n.centralBinom < K) := by
    intro n hn
    simp only [S_small, mem_filter] at hn
    obtain ⟨p, hp_mem, hpB, hlt⟩ := hn.2
    have hpp := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hpp⟩
    have hn0 : n ≠ 0 := by have := (mem_Ico.mp hn.1).1; omega
    simp only [mem_biUnion, P, mem_filter, mem_Icc, mem_union]
    refine ⟨p, ⟨⟨hpp.two_le, hpB⟩, hpp⟩, ?_⟩
    by_cases hK : K ≤ padicValNat p n
    · left
      exact ⟨hn.1, (padicValNat_dvd_iff_le hn0).mpr hK⟩
    · right
      exact ⟨hn.1, by omega⟩
  have hcard_le : (S_small.card : ℝ) ≤
      (∑ p ∈ P, (((Finset.Ico 1 N).filter (p ^ K ∣ ·)).card : ℝ)) +
      (∑ p ∈ P, (((Finset.Ico 1 N).filter fun n => padicValNat p n.centralBinom < K).card : ℝ)) := by
    have h1 : S_small.card ≤ ∑ p ∈ P,
        (((Finset.Ico 1 N).filter (p ^ K ∣ ·)).card +
         ((Finset.Ico 1 N).filter fun n => padicValNat p n.centralBinom < K).card) := by
      calc S_small.card
        _ ≤ (P.biUnion fun p =>
              ((Finset.Ico 1 N).filter (p ^ K ∣ ·)) ∪
              ((Finset.Ico 1 N).filter fun n => padicValNat p n.centralBinom < K)).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ p ∈ P,
              (((Finset.Ico 1 N).filter (p ^ K ∣ ·)) ∪
               ((Finset.Ico 1 N).filter fun n => padicValNat p n.centralBinom < K)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ p ∈ P, _ := Finset.sum_le_sum fun _ _ => Finset.card_union_le _ _
    rw [← Finset.sum_add_distrib]
    exact_mod_cast h1
  have hpart1 : ∑ p ∈ P, (((Finset.Ico 1 N).filter (p ^ K ∣ ·)).card : ℝ) ≤
      (1 / 16384 : ℝ) * N := by
    calc ∑ p ∈ P, (((Finset.Ico 1 N).filter (p ^ K ∣ ·)).card : ℝ)
      _ ≤ ∑ p ∈ P, (N : ℝ) / (p : ℝ) ^ K := by
          apply Finset.sum_le_sum; intro p hp
          have hpp := (mem_filter.mp hp).2
          have h1 := card_dvd_Ico_le N (p ^ K) (pow_pos hpp.pos K)
          exact (Nat.cast_le.mpr h1).trans (by exact_mod_cast Nat.cast_div_le (m := N) (n := p ^ K) (α := ℝ))
      _ ≤ ∑ p ∈ P, (N : ℝ) / 16384 * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          apply Finset.sum_le_sum; intro p hp
          have hpp := (mem_filter.mp hp).2
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          have hpow14 : (16384 : ℝ) ≤ (p : ℝ) ^ 14 := by
            calc (16384 : ℝ) = (2 : ℝ) ^ 14 := by norm_num
              _ ≤ (p : ℝ) ^ 14 := pow_le_pow_left₀ (by norm_num) hp2 14
          have hpow16 : (16384 : ℝ) * ((p : ℝ) * ((p : ℝ) - 1)) ≤ (p : ℝ) ^ K := by
            have h1 : (p : ℝ) * ((p : ℝ) - 1) ≤ (p : ℝ) ^ 2 := by nlinarith
            have h2 : (p : ℝ) ^ 14 * (p : ℝ) ^ 2 = (p : ℝ) ^ K := by dsimp only [K]; ring
            nlinarith
          have hpos_den : (0 : ℝ) < 16384 * ((p : ℝ) * ((p : ℝ) - 1)) := by
            have : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := mul_pos (by linarith) (by linarith)
            positivity
          rw [mul_one_div, div_div]
          exact div_le_div_of_nonneg_left (by positivity) hpos_den hpow16
      _ = ((N : ℝ) / 16384) * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ ((N : ℝ) / 16384) * ∑ m ∈ Finset.Ioc 1 B, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun m hm _ => ?_)
          · intro p hp; simp only [P, mem_filter, mem_Icc] at hp
            simp only [mem_Ioc]; omega
          · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by have := (mem_Ioc.mp hm).1; omega)
            have : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := mul_pos (by linarith) (by linarith)
            positivity
      _ ≤ ((N : ℝ) / 16384) * (1 / 1) := by
          gcongr; simpa using sum_inv_mul_sub_one_le 1 B le_rfl
      _ = (1 / 16384 : ℝ) * N := by ring
  have hpart2 : ∑ p ∈ P, (((Finset.Ico 1 N).filter fun n => padicValNat p n.centralBinom < K).card : ℝ) ≤
      (1 / 30000 : ℝ) * N := by
    have hPcard : P.card ≤ B + 1 := by
      calc P.card ≤ (Finset.Icc 2 B).card := Finset.card_filter_le _ _
        _ ≤ B + 1 := by simp [Nat.card_Icc]; omega
    calc ∑ p ∈ P, (((Finset.Ico 1 N).filter fun n => padicValNat p n.centralBinom < K).card : ℝ)
      _ ≤ ∑ _p ∈ P, ((1 / (30000 * ((B + 1 : ℕ) : ℝ))) * N) := by
          apply Finset.sum_le_sum; intro p hp
          have hpp := (mem_filter.mp hp).2
          have hpB : p ≤ B := (mem_Icc.mp (mem_filter.mp hp).1).2
          have hlog_ge : Lmin ≤ Nat.log p N := by
            refine Nat.le_log_of_pow_le hpp.one_lt ?_
            calc p ^ Lmin ≤ (B + 2) ^ Lmin := Nat.pow_le_pow_left (by omega) Lmin
              _ ≤ N := le_trans (le_max_right _ _) hN
          have h1 := card_few_high_digits_le hpp K N hN1 (by omega)
          have hL_ge : (36 * (B + 1) * (B + 1) * 30000 : ℝ) ≤ (Nat.log p N + 1 : ℝ) := by
            have : 36 * (B + 1) * (B + 1) * 30000 ≤ Nat.log p N + 1 := by omega
            exact_mod_cast this
          have hp_le : (p : ℝ) ≤ (B + 1 : ℕ) := by exact_mod_cast (by omega : p ≤ B + 1)
          calc (((Finset.Ico 1 N).filter fun n => padicValNat p n.centralBinom < K).card : ℝ)
            _ ≤ 36 * (p : ℝ) * N / (Nat.log p N + 1 : ℝ) := h1
            _ ≤ 36 * ((B + 1 : ℕ) : ℝ) * N / (36 * ((B + 1 : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ) * 30000) := by
                apply div_le_div₀ (by positivity)
                · gcongr
                · positivity
                · push_cast at hL_ge ⊢; linarith
            _ = (1 / (30000 * ((B + 1 : ℕ) : ℝ))) * N := by
                have hBpos : ((B + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                field_simp [hBpos]
      _ = (P.card : ℝ) * ((1 / (30000 * ((B + 1 : ℕ) : ℝ))) * N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((B + 1 : ℕ) : ℝ) * ((1 / (30000 * ((B + 1 : ℕ) : ℝ))) * N) := by
          gcongr
      _ = (1 / 30000 : ℝ) * N := by
          have hBpos : ((B + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hBpos]
  linarith

private lemma card_bad_sq_le (B N : ℕ) (hB : 1 ≤ B) :
    (((Finset.Ico 1 N).filter fun n =>
        ∃ p ∈ n.primeFactors, B < p ∧ 2 ≤ padicValNat p n).card : ℝ) ≤
      (N : ℝ) / B := by
  set S_sq := (Finset.Ico 1 N).filter fun n =>
    ∃ p ∈ n.primeFactors, B < p ∧ 2 ≤ padicValNat p n
  have hsub : S_sq ⊆ (Finset.Ioc B N).biUnion fun p => (Finset.Ico 1 N).filter (p ^ 2 ∣ ·) := by
    intro n hn
    simp only [S_sq, mem_filter] at hn
    obtain ⟨p, hp_mem, hpB, h2⟩ := hn.2
    have hpp := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hpp⟩
    have hn0 : n ≠ 0 := by have := (mem_Ico.mp hn.1).1; omega
    have hdvd : p ^ 2 ∣ n := (padicValNat_dvd_iff_le hn0).mpr h2
    have hpN : p ≤ N := le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp_mem)) (le_of_lt (mem_Ico.mp hn.1).2)
    exact mem_biUnion.mpr ⟨p, mem_Ioc.mpr ⟨hpB, hpN⟩, mem_filter.mpr ⟨hn.1, hdvd⟩⟩
  calc (S_sq.card : ℝ)
    _ ≤ (((Finset.Ioc B N).biUnion fun p => (Finset.Ico 1 N).filter (p ^ 2 ∣ ·)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ p ∈ Finset.Ioc B N, (((Finset.Ico 1 N).filter (p ^ 2 ∣ ·)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ p ∈ Finset.Ioc B N, (N : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
        apply Finset.sum_le_sum; intro p hp
        have hp2 : 2 ≤ p := by have := (mem_Ioc.mp hp).1; omega
        have h1 := card_dvd_Ico_le N (p ^ 2) (by positivity)
        have h2 : (((Finset.Ico 1 N).filter (p ^ 2 ∣ ·)).card : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ 2 :=
          (Nat.cast_le.mpr h1).trans (by exact_mod_cast Nat.cast_div_le (m := N) (n := p ^ 2) (α := ℝ))
        have h3 : (p : ℝ) * ((p : ℝ) - 1) ≤ (p : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
          nlinarith
        have hpos : (0 : ℝ) < (p : ℝ) * ((p : ℝ) - 1) := by
          have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
          exact mul_pos (by linarith) (by linarith)
        calc (((Finset.Ico 1 N).filter (p ^ 2 ∣ ·)).card : ℝ)
          _ ≤ (N : ℝ) / (p : ℝ) ^ 2 := h2
          _ ≤ (N : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := div_le_div_of_nonneg_left (by positivity) hpos h3
          _ = (N : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    _ = (N : ℝ) * ∑ p ∈ Finset.Ioc B N, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
        rw [← Finset.mul_sum]
    _ ≤ (N : ℝ) * (1 / (B : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_mul_sub_one_le B N hB) (by positivity)
    _ = (N : ℝ) / B := by ring

/-! ### Section 7: Harmonic bound, bad-`q` bound, and 6-rectangle overlap lower bound -/

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    {f : α → ℝ} (hf : ∀ x ∈ s₁ ∪ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x hx =>
    hf x (mem_union_left _ (mem_inter.mp hx).1)
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_union_le_of_nonneg (s₁ := t a) (s₂ := s.biUnion t) (f := f) (fun x _ => hf x)
    linarith

private lemma sum_inv_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / a ≤ 1 + Real.log N := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hih := ih hk1
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
        have hkp : (0 : ℝ) < k := by positivity
        have h1 : Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div hkp.ne' (by positivity)] at h1
        have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith

private lemma sum_bad_q_inv_le {p R₀ Q_lo Q_hi : ℕ} (hp : 1 ≤ p) (hR₀ : 1 ≤ R₀)
    (hQlo : p ≤ Q_lo) (hQhi : 1 ≤ Q_hi) :
    ∑ q ∈ (Finset.Ioc Q_lo Q_hi).filter (fun q => (p - q % p) * R₀ < 10 * p), (1 : ℝ) / q ≤
      (10 / (R₀ : ℝ) + 2 / (p : ℝ)) * (1 + Real.log Q_hi) := by
  set BadQ := (Finset.Ioc Q_lo Q_hi).filter (fun q => (p - q % p) * R₀ < 10 * p)
  let Block : ℕ → Finset ℕ := fun a => BadQ.filter (fun q => q / p = a)
  have hcover : BadQ = (Finset.Icc 1 Q_hi).biUnion Block := by
    ext q
    simp only [mem_biUnion, mem_Icc, Block, mem_filter]
    constructor
    · intro hq
      have hq_lo : Q_lo < q := (mem_Ioc.mp (mem_filter.mp hq).1).1
      have hq_hi : q ≤ Q_hi := (mem_Ioc.mp (mem_filter.mp hq).1).2
      have ha1 : 1 ≤ q / p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
      have ha2 : q / p ≤ Q_hi := le_trans (Nat.div_le_self q p) hq_hi
      exact ⟨q / p, ⟨ha1, ha2⟩, hq, rfl⟩
    · rintro ⟨_, _, hq, _⟩; exact hq
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 Q_hi : Set ℕ) Block := by
    intro a₁ _ a₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro q h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hblock_card : ∀ a, ((Block a).card : ℝ) ≤ 10 * (p : ℝ) / R₀ + 2 := by
    intro a
    set w := (10 * p) / R₀ + 1
    have hsub : Block a ⊆ (Finset.Icc (p - w) p).image (fun r => a * p + r) := by
      intro q hq
      have hbad : (p - q % p) * R₀ < 10 * p := (mem_filter.mp (mem_filter.mp hq).1).2
      have hdiv : q / p = a := (mem_filter.mp hq).2
      have hrem_lt : q % p < p := Nat.mod_lt q hp
      have hdiff_le : p - q % p ≤ w := by
        have : p - q % p ≤ (10 * p) / R₀ := (Nat.le_div_iff_mul_le hR₀).mpr (by omega)
        omega
      refine mem_image.mpr ⟨q % p, mem_Icc.mpr ⟨by omega, hrem_lt.le⟩, ?_⟩
      rw [← hdiv, mul_comm]; exact Nat.div_add_mod q p
    have hcard : (Block a).card ≤ w + 1 := by
      calc (Block a).card
        _ ≤ ((Finset.Icc (p - w) p).image (fun r => a * p + r)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc (p - w) p).card := Finset.card_image_le
        _ ≤ w + 1 := by simp [Nat.card_Icc]; omega
    have hw_le : (((10 * p) / R₀ : ℕ) : ℝ) ≤ 10 * (p : ℝ) / R₀ := by
      exact_mod_cast Nat.cast_div_le (m := 10 * p) (n := R₀) (α := ℝ)
    have hcard' : ((Block a).card : ℝ) ≤ (((10 * p) / R₀ : ℕ) : ℝ) + 2 := by
      exact_mod_cast (show (Block a).card ≤ (10 * p) / R₀ + 2 by omega)
    linarith
  rw [hcover, Finset.sum_biUnion hdisj]
  calc ∑ a ∈ Finset.Icc 1 Q_hi, ∑ q ∈ Block a, (1 : ℝ) / q
    _ ≤ ∑ a ∈ Finset.Icc 1 Q_hi, ∑ _q ∈ Block a, (1 : ℝ) / ((a : ℝ) * p) := by
        apply Finset.sum_le_sum; intro a ha
        apply Finset.sum_le_sum; intro q hq
        have hdiv : q / p = a := (mem_filter.mp hq).2
        have hle : a * p ≤ q := by
          rw [← hdiv, mul_comm]; exact Nat.mul_div_le q p
        have ha_pos : 1 ≤ a := (mem_Icc.mp ha).1
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact_mod_cast hle
    _ = ∑ a ∈ Finset.Icc 1 Q_hi, ((Block a).card : ℝ) * ((1 : ℝ) / ((a : ℝ) * p)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ Finset.Icc 1 Q_hi, (10 * (p : ℝ) / R₀ + 2) * ((1 : ℝ) / ((a : ℝ) * p)) := by
        apply Finset.sum_le_sum; intro a _
        exact mul_le_mul_of_nonneg_right (hblock_card a) (by positivity)
    _ = (10 / (R₀ : ℝ) + 2 / (p : ℝ)) * ∑ a ∈ Finset.Icc 1 Q_hi, (1 : ℝ) / a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hpp : (p : ℝ) ≠ 0 := by positivity
        have hap : (a : ℝ) ≠ 0 := by have := (mem_Icc.mp ha).1; positivity
        field_simp [hpp, hap]
    _ ≤ (10 / (R₀ : ℝ) + 2 / (p : ℝ)) * (1 + Real.log Q_hi) :=
        mul_le_mul_of_nonneg_left (sum_inv_Icc_le Q_hi hQhi) (by positivity)

private noncomputable def Smooth (N : ℕ) : Finset ℕ :=
  (Finset.Ico 1 N).filter fun n => ∀ q ∈ n.primeFactors, (q : ℝ) ≤ Real.sqrt (2 * (N : ℝ))

private lemma card_Ep_sdiff_smooth_ge {N p R₀ Q_hi : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hN : 1 ≤ N) (hR₀ : 30 ≤ R₀)
    (hp_cub : 2 * N < p ^ 3) (hp_lt_sq : (p : ℝ) < Real.sqrt (2 * (N : ℝ)))
    (hQhi : p * Q_hi * (R₀ + 1) ≤ N) :
    ((Ep N p \ Smooth N).card : ℝ) ≥
      (N : ℝ) / (3 * (p : ℝ)) *
        (∑ q ∈ (Finset.Ioc ⌊Real.sqrt (2 * (N : ℝ))⌋₊ Q_hi).filter Nat.Prime, (1 : ℝ) / q) -
      (N : ℝ) / (3 * (p : ℝ)) *
        (∑ q ∈ (Finset.Ioc ⌊Real.sqrt (2 * (N : ℝ))⌋₊ Q_hi).filter
          (fun q => (p - q % p) * R₀ < 10 * p), (1 : ℝ) / q) -
      2 * (Q_hi : ℝ) := by
  set Q_lo := ⌊Real.sqrt (2 * (N : ℝ))⌋₊
  set GoodPrimes := (Finset.Ioc Q_lo Q_hi).filter
    fun q => q.Prime ∧ 10 * p ≤ (p - q % p) * R₀
  let Fiber : ℕ → Finset ℕ := fun q =>
    ((Finset.Icc 1 ((N - 1) / (p * q))).filter fun r => 2 * ((q * r) % p) < p).image
      (fun r => p * q * r)
  have hsub : GoodPrimes.biUnion Fiber ⊆ Ep N p \ Smooth N := by
    intro n hn
    obtain ⟨q, hq, hnF⟩ := mem_biUnion.mp hn
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hnF
    simp only [GoodPrimes, mem_filter, mem_Ioc] at hq
    simp only [mem_filter, mem_Icc] at hr
    have hqp : q.Prime := hq.2.1
    have hq_gt : Real.sqrt (2 * (N : ℝ)) < q := (Nat.floor_lt (Real.sqrt_nonneg _)).mp hq.1.1
    have hprod_le : p * q * r ≤ N - 1 := by
      have h1 : (N - 1) / (p * q) * (p * q) ≤ N - 1 := Nat.div_mul_le_self _ _
      calc p * q * r ≤ p * q * ((N - 1) / (p * q)) := Nat.mul_le_mul_left _ hr.1.2
        _ = (N - 1) / (p * q) * (p * q) := mul_comm _ _
        _ ≤ N - 1 := h1
    have hn_pos : 1 ≤ p * q * r := Nat.mul_pos (Nat.mul_pos hp.pos hqp.pos) hr.1.1
    have hn_lt : p * q * r < N := by omega
    have h2qr : 2 * (q * r) < p ^ 2 := by
      have h1 : p * (2 * (q * r)) < p * p ^ 2 := by
        calc p * (2 * (q * r)) = 2 * (p * q * r) := by ring
          _ < 2 * N := by omega
          _ < p ^ 3 := hp_cub
          _ = p * p ^ 2 := by ring
      exact Nat.lt_of_mul_lt_mul_left h1
    have hnd : ¬ p ∣ (p * q * r).centralBinom := by
      rw [mul_assoc]
      exact not_dvd_centralBinom_of_two_small_digits hp h2qr hr.2
    have hmem_Ep : p * q * r ∈ Ep N p := by
      simp only [Ep, mem_filter, mem_Ico]
      exact ⟨⟨hn_pos, hn_lt⟩, ⟨q * r, by ring⟩, hnd⟩
    have hnot_Sm : p * q * r ∉ Smooth N := by
      simp only [Smooth, mem_filter, not_and, not_forall, not_le]
      intro _
      refine ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, ⟨p * r, by ring⟩, by omega⟩, hq_gt⟩
    exact mem_sdiff.mpr ⟨hmem_Ep, hnot_Sm⟩
  have hdisj : Set.PairwiseDisjoint (GoodPrimes : Set ℕ) Fiber := by
    intro q₁ hq₁ q₂ hq₂ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    obtain ⟨r₁, hr₁, rfl⟩ := mem_image.mp hn₁
    obtain ⟨r₂, hr₂, heq⟩ := mem_image.mp hn₂
    simp only [mem_coe, GoodPrimes, mem_filter, mem_Ioc] at hq₁ hq₂
    have hq1_gt : Real.sqrt (2 * (N : ℝ)) < q₁ := (Nat.floor_lt (Real.sqrt_nonneg _)).mp hq₁.1.1
    have hq2_gt : Real.sqrt (2 * (N : ℝ)) < q₂ := (Nat.floor_lt (Real.sqrt_nonneg _)).mp hq₂.1.1
    have hd1 : q₁ ∣ p * q₁ * r₁ := ⟨p * r₁, by ring⟩
    have hd2 : q₂ ∣ p * q₁ * r₁ := ⟨p * r₂, by rw [← heq]; ring⟩
    have hcop : Nat.Coprime q₁ q₂ := (hq₁.2.1.coprime_iff_not_dvd).mpr fun hd =>
      hne ((hq₂.2.1.dvd_iff_eq hq₁.2.1.ne_one).mp hd).symm
    have hprod_dvd : q₁ * q₂ ∣ p * q₁ * r₁ := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
    have hn_pos : 0 < p * q₁ * r₁ :=
      Nat.mul_pos (Nat.mul_pos hp.pos hq₁.2.1.pos) (mem_Icc.mp (mem_filter.mp hr₁).1).1
    have hle_n : q₁ * q₂ ≤ p * q₁ * r₁ := Nat.le_of_dvd hn_pos hprod_dvd
    have hn_lt : p * q₁ * r₁ < N := by
      have h1 := (mem_Icc.mp (mem_filter.mp hr₁).1).2
      have h2 := Nat.div_mul_le_self (N - 1) (p * q₁)
      have h3 : p * q₁ * r₁ ≤ N - 1 := by
        calc p * q₁ * r₁ ≤ p * q₁ * ((N - 1) / (p * q₁)) := Nat.mul_le_mul_left _ h1
          _ = (N - 1) / (p * q₁) * (p * q₁) := mul_comm _ _
          _ ≤ N - 1 := h2
      omega
    have h2N_lt : 2 * (N : ℝ) < (q₁ : ℝ) * q₂ := by
      have hsq : Real.sqrt (2 * (N : ℝ)) * Real.sqrt (2 * (N : ℝ)) = 2 * (N : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      nlinarith [Real.sqrt_nonneg (2 * (N : ℝ))]
    have hle_real : (q₁ : ℝ) * q₂ < N := by exact_mod_cast lt_of_le_of_lt hle_n hn_lt
    linarith
  have hfiber_card : ∀ q ∈ GoodPrimes,
      (N : ℝ) / (3 * (p : ℝ) * (q : ℝ)) - 2 ≤ ((Fiber q).card : ℝ) := by
    intro q hq
    simp only [GoodPrimes, mem_filter, mem_Ioc] at hq
    have hqp : q.Prime := hq.2.1
    have hq_gt : Real.sqrt (2 * (N : ℝ)) < q := (Nat.floor_lt (Real.sqrt_nonneg _)).mp hq.1.1
    have hp_lt_q : p < q := by exact_mod_cast lt_trans hp_lt_sq hq_gt
    have hnd : ¬ p ∣ q := fun hd => by
      have := (hqp.dvd_iff_eq hp.ne_one).mp hd; omega
    set R := (N - 1) / (p * q)
    have hR_ge_R0 : R₀ ≤ R := by
      have h1 : p * q * (R₀ + 1) ≤ N :=
        le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left p hq.1.2)) hQhi
      have h2 : p * q * R₀ ≤ N - 1 := by
        have hpq1 : 1 ≤ p * q := Nat.mul_pos hp.pos hqp.pos
        have : p * q * (R₀ + 1) = p * q * R₀ + p * q := by ring
        omega
      exact (Nat.le_div_iff_mul_le (Nat.mul_pos hp.pos hqp.pos)).mpr (by rw [mul_comm]; exact h2)
    have hgoodR : 10 * p ≤ (p - q % p) * R :=
      le_trans hq.2.2 (Nat.mul_le_mul_left _ hR_ge_R0)
    have hthird := card_mod_lt_half hp hp5 hnd (le_trans hR₀ hR_ge_R0) hgoodR
    have hinj : Set.InjOn (fun r => p * q * r)
        ((Finset.Icc 1 R).filter fun r => 2 * ((q * r) % p) < p) := by
      intro r₁ _ r₂ _ h
      exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hqp.pos) h
    have hcard_eq : (Fiber q).card =
        ((Finset.Icc 1 R).filter fun r => 2 * ((q * r) % p) < p).card :=
      Finset.card_image_of_injOn hinj
    rw [hcard_eq]
    have hR_real : (N : ℝ) / ((p : ℝ) * (q : ℝ)) - 2 ≤ (R : ℝ) := by
      have hdm : p * q * R + (N - 1) % (p * q) = N - 1 := Nat.div_add_mod (N - 1) (p * q)
      have hlt := Nat.mod_lt (N - 1) (Nat.mul_pos hp.pos hqp.pos)
      have h1 : N ≤ p * q * R + p * q := by omega
      have h2 : (N : ℝ) ≤ (p : ℝ) * (q : ℝ) * (R : ℝ) + (p : ℝ) * (q : ℝ) := by exact_mod_cast h1
      have hpq : (0 : ℝ) < (p : ℝ) * (q : ℝ) := mul_pos (by exact_mod_cast hp.pos) (by exact_mod_cast hqp.pos)
      rw [sub_le_iff_le_add, div_le_iff₀ hpq]
      nlinarith
    have hthird_real : (R : ℝ) - 2 ≤ 3 * (((Finset.Icc 1 R).filter fun r => 2 * ((q * r) % p) < p).card : ℝ) := by
      have hR2 : 2 ≤ R := by omega
      have h1 : ((R - 2 : ℕ) : ℝ) ≤ 3 * (((Finset.Icc 1 R).filter fun r => 2 * ((q * r) % p) < p).card : ℝ) := by
        exact_mod_cast hthird
      rw [Nat.cast_sub hR2] at h1
      simpa using h1
    have : (N : ℝ) / (3 * (p : ℝ) * (q : ℝ)) = ((N : ℝ) / ((p : ℝ) * (q : ℝ))) / 3 := by ring
    linarith
  have hsum_good_ge :
      (∑ q ∈ (Finset.Ioc Q_lo Q_hi).filter Nat.Prime, (1 : ℝ) / q) -
      (∑ q ∈ (Finset.Ioc Q_lo Q_hi).filter (fun q => (p - q % p) * R₀ < 10 * p), (1 : ℝ) / q) ≤
      ∑ q ∈ GoodPrimes, (1 : ℝ) / q := by
    have hsub_p : (Finset.Ioc Q_lo Q_hi).filter Nat.Prime ⊆
        GoodPrimes ∪ (Finset.Ioc Q_lo Q_hi).filter (fun q => (p - q % p) * R₀ < 10 * p) := by
      intro q hq
      simp only [GoodPrimes, mem_union, mem_filter] at hq ⊢
      by_cases h : 10 * p ≤ (p - q % p) * R₀
      · left; exact ⟨hq.1, hq.2, h⟩
      · right; exact ⟨hq.1, by omega⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (1 : ℝ) / q) hsub_p (fun _ _ _ => by positivity)
    have hunion := sum_union_le_of_nonneg
      (s₁ := GoodPrimes) (s₂ := (Finset.Ioc Q_lo Q_hi).filter (fun q => (p - q % p) * R₀ < 10 * p))
      (f := fun q : ℕ => (1 : ℝ) / q) (fun _ _ => by positivity)
    linarith
  have hGood_card : (GoodPrimes.card : ℝ) ≤ (Q_hi : ℝ) := by
    have h1 : GoodPrimes.card ≤ Q_hi := by
      calc GoodPrimes.card ≤ (Finset.Ioc Q_lo Q_hi).card := Finset.card_filter_le _ _
        _ = Q_hi - Q_lo := Nat.card_Ioc _ _
        _ ≤ Q_hi := Nat.sub_le _ _
    exact_mod_cast h1
  have hmain : ((Ep N p \ Smooth N).card : ℝ) ≥
      ∑ q ∈ GoodPrimes, ((N : ℝ) / (3 * (p : ℝ) * (q : ℝ)) - 2) := by
    calc ((Ep N p \ Smooth N).card : ℝ)
      _ ≥ ((GoodPrimes.biUnion Fiber).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = ∑ q ∈ GoodPrimes, ((Fiber q).card : ℝ) := by
          rw [Finset.card_biUnion hdisj, Nat.cast_sum]
      _ ≥ ∑ q ∈ GoodPrimes, ((N : ℝ) / (3 * (p : ℝ) * (q : ℝ)) - 2) :=
          Finset.sum_le_sum hfiber_card
  have hrew : ∑ q ∈ GoodPrimes, ((N : ℝ) / (3 * (p : ℝ) * (q : ℝ)) - 2) =
      (N : ℝ) / (3 * (p : ℝ)) * (∑ q ∈ GoodPrimes, (1 : ℝ) / q) - 2 * (GoodPrimes.card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    congr 1
    · refine Finset.sum_congr rfl fun q _ => ?_; ring
    · ring
  rw [hrew] at hmain
  have hmul := mul_le_mul_of_nonneg_left hsum_good_ge (show 0 ≤ (N : ℝ) / (3 * (p : ℝ)) by positivity)
  linarith

/-! ### Section 8: Asymptotic limits and Final Assembly -/

private lemma rpow_log_ratio {N : ℕ} {a b : ℝ} (hN : 2 ≤ N) (ha : 0 < a) (hb : 0 < b) :
    Real.log ((N : ℝ) ^ b) / Real.log ((N : ℝ) ^ a) = b / a := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlogN : Real.log (N : ℝ) ≠ 0 := (Real.log_pos hN1).ne'
  rw [Real.log_rpow (by positivity), Real.log_rpow (by positivity)]
  field_simp [hlogN]

set_option maxHeartbeats 800000 in
private lemma rect_overlap_eventually {a b ε : ℝ} (ha : 335 / 1000 ≤ a) (hab : a < b)
    (hb : b ≤ 485 / 1000) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ N ≥ M,
      (((1 / 3 : ℝ) * Real.log (2 - 2 * b) * Real.log (b / a) - ε) * N) ≤
        ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime,
          ((Ep N p \ Smooth N).card : ℝ) := by
  obtain ⟨C₂, hC₂, hM2⟩ := mertens_second
  -- Pick thresholds so every asymptotic error is tiny
  have hpos_a : 0 < a := by linarith
  have hpos_b : 0 < b := by linarith
  have hpos_1mb : 0 < 1 - b := by linarith
  have hpos_2m2b : 1 < 2 - 2 * b := by linarith
  have hlog_ba : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div hpos_a).mpr hab)
  have hlog_2b : 0 < Real.log (2 - 2 * b) := Real.log_pos hpos_2m2b
  -- Use Filter.Eventually on N : ℕ
  have hev_log : ∀ᶠ N : ℕ in Filter.atTop,
      (30 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 - 1 ∧
      (2 : ℝ) ≤ (N : ℝ) ^ a ∧
      (5 : ℝ) ≤ (N : ℝ) ^ a ∧
      (2 : ℝ) * (N : ℝ) < ((N : ℝ) ^ a) ^ 3 ∧
      (N : ℝ) ^ b < Real.sqrt (2 * (N : ℝ)) ∧
      Real.sqrt (2 * (N : ℝ)) + 2 ≤ (N : ℝ) ^ (1 - b) / ((Real.log (N : ℝ)) ^ 2 + 1) ∧
      (1 : ℝ) ≤ (N : ℝ) ^ (1 - b) / ((Real.log (N : ℝ)) ^ 2 + 1) ∧
      C₂ / (a * Real.log (N : ℝ)) ≤ min (Real.log (b / a) / 2) (ε / (10 * (Real.log (2 - 2 * b) + 1))) ∧
      C₂ / (Real.log (Real.sqrt (2 * (N : ℝ)))) ≤ ε / (10 * (Real.log (b / a) + 1)) ∧
      |Real.log (Real.log ((N : ℝ) ^ (1 - b) / ((Real.log (N : ℝ)) ^ 2 + 1)) /
          Real.log (Real.sqrt (2 * (N : ℝ)))) - Real.log (2 - 2 * b)| ≤
        ε / (10 * (Real.log (b / a) + 1)) ∧
      (1 / 3 : ℝ) * (10 / ((Real.log (N : ℝ)) ^ 2 - 1) + 2 / ((N : ℝ) ^ a)) *
        (1 + Real.log (N : ℝ)) * (Real.log (b / a) + 1) ≤ ε / 10 ∧
      (2 : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤ ε / 10 ∧
      Real.log (2 - 2 * b) * (C₂ / (a * Real.log (N : ℝ))) ≤ ε / 10 ∧
      (Real.log (b / a) + 1) * (C₂ / Real.log (Real.sqrt (2 * (N : ℝ)))) ≤ ε / 10 ∧
      (Real.log (b / a) + 1) * (Real.log 2 / Real.log (N : ℝ)) ≤ ε / 10 := by
    have ht_log : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have ht_log2 : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ 2) Filter.atTop Filter.atTop := by
      have : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop := by
        simpa using tendsto_pow_atTop (show 2 ≠ 0 by norm_num)
      exact this.comp ht_log
    have ht_Na : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ a) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hpos_a).comp tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ N : ℕ in Filter.atTop, (30 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 - 1 := by
      filter_upwards [ht_log2.eventually_ge_atTop 31] with N hN; linarith
    have h2 : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ≤ (N : ℝ) ^ a := ht_Na.eventually_ge_atTop 2
    have h3 : ∀ᶠ N : ℕ in Filter.atTop, (5 : ℝ) ≤ (N : ℝ) ^ a := ht_Na.eventually_ge_atTop 5
    have h4 : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) * (N : ℝ) < ((N : ℝ) ^ a) ^ 3 := by
      have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (3 * a - 1)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
      filter_upwards [ht.eventually_gt_atTop 2, Filter.eventually_ge_atTop 2] with N hN hN2
      have hNp : (0 : ℝ) < N := by positivity
      rw [← Real.rpow_natCast ((N : ℝ) ^ a) 3, ← Real.rpow_mul hNp.le]
      have hexp : (N : ℝ) ^ (a * (3 : ℕ)) = (N : ℝ) * (N : ℝ) ^ (3 * a - 1) := by
        rw [← Real.rpow_one_add' hNp.le (by linarith)]; congr 1; push_cast; ring
      rw [hexp]; nlinarith
    have h5 : ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) ^ b < Real.sqrt (2 * (N : ℝ)) := by
      have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 - b)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
      filter_upwards [ht.eventually_gt_atTop 1, Filter.eventually_ge_atTop 2] with N hN hN2
      have hNp : (0 : ℝ) < N := by positivity
      have hsq : (N : ℝ) ^ b < (N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < N)) (by linarith)
      have hsq2 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have h6' : ∀ᶠ N : ℕ in Filter.atTop,
        Real.sqrt (2 * (N : ℝ)) + 2 ≤ (N : ℝ) ^ (1 - b) / ((Real.log (N : ℝ)) ^ 2 + 1) ∧
        (1 : ℝ) ≤ (N : ℝ) ^ (1 - b) / ((Real.log (N : ℝ)) ^ 2 + 1) := by
      let gap : ℝ := (1 - b) - 1 / 2
      have hgap : (0 : ℝ) < gap := by dsimp only [gap]; linarith
      have ht_lo := isLittleO_log_rpow_atTop (show (0 : ℝ) < gap / 2 by linarith)
      have hpow2 : (fun x : ℝ => (Real.log x) ^ 2) =o[Filter.atTop]
          (fun x : ℝ => x ^ gap) := by
        have h := ht_lo.mul ht_lo
        refine h.congr' (Filter.Eventually.of_forall fun x => by ring) ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        rw [← Real.rpow_add hx]; congr 1; ring
      have hbound : ∀ᶠ N : ℕ in Filter.atTop,
          ‖(Real.log (N : ℝ)) ^ 2‖ ≤ (1 / 8 : ℝ) * ‖(N : ℝ) ^ gap‖ :=
        tendsto_natCast_atTop_atTop.eventually (hpow2.bound (show (0 : ℝ) < 1 / 8 by norm_num))
      have ht_gap : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ gap) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
      filter_upwards [hbound, ht_gap.eventually_ge_atTop 8, Filter.eventually_ge_atTop 4] with N hN hNg hN4
      have hNp : (0 : ℝ) < N := by positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (Real.rpow_nonneg hNp.le _)] at hN
      have hden_pos : 0 < (Real.log (N : ℝ)) ^ 2 + 1 := by positivity
      have hden_le : (Real.log (N : ℝ)) ^ 2 + 1 ≤ (1 / 4 : ℝ) * (N : ℝ) ^ gap := by linarith
      have hprod : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ gap = (N : ℝ) ^ (1 - b) := by
        rw [← Real.rpow_add hNp]; congr 1; dsimp only [gap]; ring
      have hsq : Real.sqrt (2 * (N : ℝ)) + 2 ≤ 4 * (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
        have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have hsqN : 2 ≤ Real.sqrt (N : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast hN4
        nlinarith
      constructor
      · rw [le_div_iff₀ hden_pos]
        have hmul := mul_le_mul hsq hden_le (by positivity) (by positivity)
        linarith only [hmul, hprod]
      · rw [one_le_div hden_pos]
        have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
        nlinarith only [hden_le, hprod, h1, hNg]
    have h_inv_log : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ht_log
    have h7 : ∀ᶠ N : ℕ in Filter.atTop,
        C₂ / (a * Real.log (N : ℝ)) ≤ min (Real.log (b / a) / 2) (ε / (10 * (Real.log (2 - 2 * b) + 1))) := by
      have hpos : 0 < min (Real.log (b / a) / 2) (ε / (10 * (Real.log (2 - 2 * b) + 1))) :=
        lt_min (by positivity) (by positivity)
      have ht : Filter.Tendsto (fun N : ℕ => C₂ / (a * Real.log (N : ℝ))) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h_inv_log.const_mul (C₂ / a)
      filter_upwards [ht.eventually (Iio_mem_nhds hpos)] with N hN; exact le_of_lt hN
    have hlog_sqrt_ge : ∀ᶠ N : ℕ in Filter.atTop, Real.log (N : ℝ) / 2 ≤ Real.log (Real.sqrt (2 * (N : ℝ))) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (by positivity)]
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
    have h8 : ∀ᶠ N : ℕ in Filter.atTop,
        C₂ / Real.log (Real.sqrt (2 * (N : ℝ))) ≤ ε / (10 * (Real.log (b / a) + 1)) := by
      have ht : Filter.Tendsto (fun N : ℕ => 2 * C₂ / Real.log (N : ℝ)) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using h_inv_log.const_mul (2 * C₂)
      filter_upwards [hlog_sqrt_ge, ht.eventually (Iio_mem_nhds (show 0 < ε / (10 * (Real.log (b / a) + 1)) by positivity)),
        ht_log.eventually_gt_atTop 0] with N hsq hlt hlp
      calc C₂ / Real.log (Real.sqrt (2 * (N : ℝ)))
        _ ≤ C₂ / (Real.log (N : ℝ) / 2) := div_le_div_of_nonneg_left hC₂.le (by linarith) hsq
        _ = 2 * C₂ / Real.log (N : ℝ) := by ring
        _ ≤ ε / (10 * (Real.log (b / a) + 1)) := hlt.le
    have h9 : ∀ᶠ N : ℕ in Filter.atTop,
        |Real.log (Real.log ((N : ℝ) ^ (1 - b) / ((Real.log (N : ℝ)) ^ 2 + 1)) /
            Real.log (Real.sqrt (2 * (N : ℝ)))) - Real.log (2 - 2 * b)| ≤
          ε / (10 * (Real.log (b / a) + 1)) := by
      -- Show the ratio tends to 2 - 2 * b!
      have hnum : Filter.Tendsto
          (fun N : ℕ => Real.log ((N : ℝ) ^ (1 - b) / ((Real.log (N : ℝ)) ^ 2 + 1)) / Real.log (N : ℝ))
          Filter.atTop (nhds (1 - b)) := by
        have hlog_div_log : Filter.Tendsto
            (fun N : ℕ => Real.log ((Real.log (N : ℝ)) ^ 2 + 1) / Real.log (N : ℝ))
            Filter.atTop (nhds 0) := by
          have ht1 : Filter.Tendsto (fun x : ℝ => Real.log (x ^ 2 + 1) / x) Filter.atTop (nhds 0) := by
            have h0 : Filter.Tendsto (fun x : ℝ => 2 * (Real.log (x + 1) / (x + 1)) * ((x + 1) / x))
                Filter.atTop (nhds 0) := by
              have ha' : Filter.Tendsto (fun x : ℝ => Real.log (x + 1) / (x + 1)) Filter.atTop (nhds 0) := by
                have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
                have h' := h.comp (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) Filter.tendsto_id)
                simpa [Function.comp_def, Real.rpow_one] using h'
              have hb' : Filter.Tendsto (fun x : ℝ => (x + 1) / x) Filter.atTop (nhds 1) := by
                have h1 : Filter.Tendsto (fun x : ℝ => (1 : ℝ) + x⁻¹) Filter.atTop (nhds 1) := by
                  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
                refine h1.congr' ?_
                filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
                field_simp [hx.ne']
              simpa using (ha'.const_mul 2).mul hb'
            refine squeeze_zero' ?_ ?_ h0
            · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
              exact div_nonneg (Real.log_nonneg (by nlinarith)) (by linarith)
            · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
              have hle : x ^ 2 + 1 ≤ (x + 1) ^ 2 := by nlinarith
              have hlog_le : Real.log (x ^ 2 + 1) ≤ 2 * Real.log (x + 1) := by
                calc Real.log (x ^ 2 + 1) ≤ Real.log ((x + 1) ^ 2) := Real.log_le_log (by positivity) hle
                  _ = 2 * Real.log (x + 1) := by rw [Real.log_pow]; norm_num
              have heq : 2 * (Real.log (x + 1) / (x + 1)) * ((x + 1) / x) = 2 * Real.log (x + 1) / x := by
                field_simp [show x ≠ 0 by linarith, show x + 1 ≠ 0 by linarith]
              rw [heq]
              exact div_le_div_of_nonneg_right hlog_le (by linarith)
          exact ht1.comp ht_log
        have hsub : Filter.Tendsto (fun N : ℕ => (1 - b) - Real.log ((Real.log (N : ℝ)) ^ 2 + 1) / Real.log (N : ℝ))
            Filter.atTop (nhds (1 - b)) := by simpa using tendsto_const_nhds.sub hlog_div_log
        refine hsub.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 2] with N hN
        have hNp : (0 : ℝ) < N := by positivity
        have hlp : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
        rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hNp]
        field_simp [hlp]
      have hden : Filter.Tendsto
          (fun N : ℕ => Real.log (Real.sqrt (2 * (N : ℝ))) / Real.log (N : ℝ))
          Filter.atTop (nhds (1 / 2)) := by
        have ht : Filter.Tendsto (fun N : ℕ => (Real.log 2 / 2) * (Real.log (N : ℝ))⁻¹ + 1 / 2)
            Filter.atTop (nhds (1 / 2)) := by
          simpa using (h_inv_log.const_mul (Real.log 2 / 2)).add tendsto_const_nhds
        refine ht.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 2] with N hN
        have hlp : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
        rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (by positivity)]
        field_simp [hlp]
      have hratio : Filter.Tendsto
          (fun N : ℕ => Real.log ((N : ℝ) ^ (1 - b) / ((Real.log (N : ℝ)) ^ 2 + 1)) /
            Real.log (Real.sqrt (2 * (N : ℝ))))
          Filter.atTop (nhds (2 - 2 * b)) := by
        have hq := hnum.div hden (by norm_num : (1 / 2 : ℝ) ≠ 0)
        have hval : (1 - b) / (1 / 2 : ℝ) = 2 - 2 * b := by ring
        rw [hval] at hq
        refine hq.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 2] with N hN
        have hlp : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
        exact div_div_div_cancel_right₀ hlp _ _
      have hlog_t := (Real.continuousAt_log (by linarith : 2 - 2 * b ≠ 0)).tendsto.comp hratio
      have hdist := Metric.tendsto_nhds.mp hlog_t (ε / (10 * (Real.log (b / a) + 1))) (by positivity)
      filter_upwards [hdist] with N hN
      simpa [Real.dist_eq] using le_of_lt hN
    have h10 : ∀ᶠ N : ℕ in Filter.atTop,
        (1 / 3 : ℝ) * (10 / ((Real.log (N : ℝ)) ^ 2 - 1) + 2 / ((N : ℝ) ^ a)) *
          (1 + Real.log (N : ℝ)) * (Real.log (b / a) + 1) ≤ ε / 10 := by
      have ht1 : Filter.Tendsto (fun N : ℕ => (1 + Real.log (N : ℝ)) / ((Real.log (N : ℝ)) ^ 2 - 1))
          Filter.atTop (nhds 0) := by
        have haux : Filter.Tendsto (fun x : ℝ => (x⁻¹ + 1) / (x - x⁻¹)) Filter.atTop (nhds 0) := by
          have htop : Filter.Tendsto (fun x : ℝ => x⁻¹ + 1) Filter.atTop (nhds 1) := by
            simpa using tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := (1 : ℝ)))
          have hbot : Filter.Tendsto (fun x : ℝ => x - x⁻¹) Filter.atTop Filter.atTop := by
            refine Filter.tendsto_atTop_mono' Filter.atTop ?_
              (Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ) Filter.tendsto_id)
            filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
            have : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
            dsimp only [id_eq]; linarith
          exact htop.div_atTop hbot
        refine (haux.comp ht_log).congr' ?_
        filter_upwards [ht_log.eventually_gt_atTop 1] with N hN
        dsimp only [Function.comp_apply]
        have h1 : Real.log (N : ℝ) ≠ 0 := by linarith
        have h2 : (Real.log (N : ℝ)) ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp [h1, h2]
      have ht2 : Filter.Tendsto (fun N : ℕ => (1 + Real.log (N : ℝ)) / (N : ℝ) ^ a)
          Filter.atTop (nhds 0) := by
        have h0 := (isLittleO_log_rpow_atTop hpos_a).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
        have h1' : Filter.Tendsto (fun N : ℕ => 1 / (N : ℝ) ^ a) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop ht_Na
        have hsum := h1'.add h0
        simpa [add_div] using hsum
      have hcomb : Filter.Tendsto
          (fun N : ℕ => (1 / 3 : ℝ) * (10 * ((1 + Real.log (N : ℝ)) / ((Real.log (N : ℝ)) ^ 2 - 1)) +
            2 * ((1 + Real.log (N : ℝ)) / (N : ℝ) ^ a)) * (Real.log (b / a) + 1))
          Filter.atTop (nhds 0) := by
        have := (((ht1.const_mul 10).add (ht2.const_mul 2)).const_mul (1 / 3 : ℝ)).mul_const (Real.log (b / a) + 1)
        simpa using this
      filter_upwards [hcomb.eventually (Iio_mem_nhds (show 0 < ε / 10 by positivity))] with N hN
      have heq : (1 / 3 : ℝ) * (10 / ((Real.log (N : ℝ)) ^ 2 - 1) + 2 / ((N : ℝ) ^ a)) *
          (1 + Real.log (N : ℝ)) * (Real.log (b / a) + 1) =
          (1 / 3 : ℝ) * (10 * ((1 + Real.log (N : ℝ)) / ((Real.log (N : ℝ)) ^ 2 - 1)) +
            2 * ((1 + Real.log (N : ℝ)) / (N : ℝ) ^ a)) * (Real.log (b / a) + 1) := by ring
      linarith
    have h11 : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤ ε / 10 := by
      have ht : Filter.Tendsto (fun N : ℕ => (2 : ℝ) / (Real.log (N : ℝ)) ^ 2) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop ht_log2
      filter_upwards [ht.eventually (Iio_mem_nhds (show 0 < ε / 10 by positivity))] with N hN; exact hN.le
    have h12 : ∀ᶠ N : ℕ in Filter.atTop, Real.log (2 - 2 * b) * (C₂ / (a * Real.log (N : ℝ))) ≤ ε / 10 := by
      have ht : Filter.Tendsto (fun N : ℕ => Real.log (2 - 2 * b) * (C₂ / (a * Real.log (N : ℝ)))) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h_inv_log.const_mul (Real.log (2 - 2 * b) * C₂ / a)
      filter_upwards [ht.eventually (Iio_mem_nhds (show 0 < ε / 10 by positivity))] with N hN; exact hN.le
    have h13 : ∀ᶠ N : ℕ in Filter.atTop, (Real.log (b / a) + 1) * (C₂ / Real.log (Real.sqrt (2 * (N : ℝ)))) ≤ ε / 10 := by
      filter_upwards [h8] with N hN
      have := mul_le_mul_of_nonneg_left hN (show 0 ≤ Real.log (b / a) + 1 by linarith)
      have hr : (Real.log (b / a) + 1) * (ε / (10 * (Real.log (b / a) + 1))) = ε / 10 := by
        field_simp [show Real.log (b / a) + 1 ≠ 0 by linarith]
      linarith
    have h14 : ∀ᶠ N : ℕ in Filter.atTop, (Real.log (b / a) + 1) * (Real.log 2 / Real.log (N : ℝ)) ≤ ε / 10 := by
      have ht : Filter.Tendsto (fun N : ℕ => (Real.log (b / a) + 1) * (Real.log 2 / Real.log (N : ℝ))) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h_inv_log.const_mul ((Real.log (b / a) + 1) * Real.log 2)
      filter_upwards [ht.eventually (Iio_mem_nhds (show 0 < ε / 10 by positivity))] with N hN; exact hN.le
    filter_upwards [h1, h2, h3, h4, h5, h6', h7, h8, h9, h10, h11, h12, h13, h14] with
      N c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
    exact ⟨c1, c2, c3, c4, c5, c6.1, c6.2, c7, c8, c9, c10, c11, c12, c13, c14⟩
  rw [Filter.eventually_atTop] at hev_log
  obtain ⟨M, hM⟩ := hev_log
  refine ⟨max M 10, ?_⟩
  intro N hN
  have hN10 : 10 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨c1, c2, c3, c4, c5, c6, c6b, c7, c8, c9, c10, c11, c12, c13, _⟩ :=
    hM N (le_trans (le_max_left _ _) hN)
  set R₀ := ⌊(Real.log (N : ℝ)) ^ 2⌋₊
  set Q_hi_r := (N : ℝ) ^ (1 - b) / ((Real.log (N : ℝ)) ^ 2 + 1)
  set Q_hi := ⌊Q_hi_r⌋₊
  have hR0_ge30 : 30 ≤ R₀ := Nat.le_floor (by push_cast; linarith)
  have hR0_real : (Real.log (N : ℝ)) ^ 2 - 1 ≤ (R₀ : ℝ) := by
    have := Nat.lt_floor_add_one ((Real.log (N : ℝ)) ^ 2); linarith
  have hR01_le : ((R₀ + 1 : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 + 1 := by
    have := Nat.floor_le (sq_nonneg (Real.log (N : ℝ))); push_cast; linarith
  have hQhi_ge1 : 1 ≤ Q_hi := Nat.le_floor (by exact_mod_cast c6b)
  have hQhi_le_N : Q_hi ≤ N := by
    have h1 : (Q_hi : ℝ) ≤ Q_hi_r := Nat.floor_le (by linarith)
    have h2 : Q_hi_r ≤ (N : ℝ) ^ (1 - b) := div_le_self (by positivity) (by nlinarith [sq_nonneg (Real.log (N : ℝ))])
    have h3 : (N : ℝ) ^ (1 - b) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ (1 - b) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith)
        _ = N := Real.rpow_one _
    exact_mod_cast le_trans h1 (le_trans h2 h3)
  set Pset := (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).filter Nat.Prime
  set Qset := (Finset.Ioc ⌊Real.sqrt (2 * (N : ℝ))⌋₊ Q_hi).filter Nat.Prime
  -- Sum card_Ep_sdiff_smooth_ge over p ∈ Pset
  have hstep1 : ∀ p ∈ Pset,
      (N : ℝ) / (3 * (p : ℝ)) * (∑ q ∈ Qset, (1 : ℝ) / q) -
      (N : ℝ) / (3 * (p : ℝ)) *
        ((10 / (R₀ : ℝ) + 2 / (p : ℝ)) * (1 + Real.log (N : ℝ))) -
      2 * (Q_hi : ℝ) ≤ ((Ep N p \ Smooth N).card : ℝ) := by
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hpa : (N : ℝ) ^ a < p := (Nat.floor_lt (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hpb : (p : ℝ) ≤ (N : ℝ) ^ b :=
      le_trans (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).2) (Nat.floor_le (by positivity))
    have hp5 : 5 ≤ p := by
      have : (5 : ℝ) < p := lt_of_le_of_lt c3 hpa
      exact_mod_cast this.le
    have hp_cub : 2 * N < p ^ 3 := by
      have : (2 : ℝ) * N < (p : ℝ) ^ 3 :=
        lt_trans c4 (pow_lt_pow_left₀ hpa (by positivity) (by norm_num))
      exact_mod_cast this
    have hp_lt_sq : (p : ℝ) < Real.sqrt (2 * (N : ℝ)) := lt_of_le_of_lt hpb c5
    have hQhi_mul : p * Q_hi * (R₀ + 1) ≤ N := by
      have h1 : (p : ℝ) * (Q_hi : ℝ) * ((R₀ + 1 : ℕ) : ℝ) ≤
          (N : ℝ) ^ b * Q_hi_r * ((Real.log (N : ℝ)) ^ 2 + 1) := by
        have hQ : (Q_hi : ℝ) ≤ Q_hi_r := Nat.floor_le (by linarith)
        gcongr
      have h2 : (N : ℝ) ^ b * Q_hi_r * ((Real.log (N : ℝ)) ^ 2 + 1) = N := by
        dsimp only [Q_hi_r]
        have hden : (Real.log (N : ℝ)) ^ 2 + 1 ≠ 0 := by positivity
        field_simp [hden]
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < N)]
        simp
      exact_mod_cast le_trans h1 h2.le
    have hge := card_Ep_sdiff_smooth_ge hpp hp5 (by omega) hR0_ge30 hp_cub hp_lt_sq hQhi_mul
    have hQlo_ge_p : p ≤ ⌊Real.sqrt (2 * (N : ℝ))⌋₊ := by
      have : (p : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := hp_lt_sq.le
      exact Nat.le_floor this
    have hbad := sum_bad_q_inv_le hpp.pos (by omega : 1 ≤ R₀) hQlo_ge_p hQhi_ge1
    have hlogQ_le : Real.log (Q_hi : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hQhi_le_N)
    have hbad2 : (10 / (R₀ : ℝ) + 2 / (p : ℝ)) * (1 + Real.log (Q_hi : ℝ)) ≤
        (10 / (R₀ : ℝ) + 2 / (p : ℝ)) * (1 + Real.log (N : ℝ)) := by gcongr
    have hbad_mul : (N : ℝ) / (3 * (p : ℝ)) *
        (∑ q ∈ (Finset.Ioc ⌊Real.sqrt (2 * (N : ℝ))⌋₊ Q_hi).filter
          (fun q => (p - q % p) * R₀ < 10 * p), (1 : ℝ) / q) ≤
        (N : ℝ) / (3 * (p : ℝ)) *
        ((10 / (R₀ : ℝ) + 2 / (p : ℝ)) * (1 + Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left (le_trans hbad hbad2) (by positivity)
    linarith
  -- Now sum over p ∈ Pset
  have hsum_all :
      (N : ℝ) / 3 * (∑ p ∈ Pset, (1 : ℝ) / p) * (∑ q ∈ Qset, (1 : ℝ) / q) -
      (N : ℝ) / 3 * (10 / ((Real.log (N : ℝ)) ^ 2 - 1) + 2 / ((N : ℝ) ^ a)) *
        (1 + Real.log (N : ℝ)) * (∑ p ∈ Pset, (1 : ℝ) / p) -
      2 * (Pset.card : ℝ) * (Q_hi : ℝ) ≤
      ∑ p ∈ Pset, ((Ep N p \ Smooth N).card : ℝ) := by
    have h1 := Finset.sum_le_sum hstep1
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have hterm1 : ∑ p ∈ Pset, (N : ℝ) / (3 * (p : ℝ)) * (∑ q ∈ Qset, (1 : ℝ) / q) =
        (N : ℝ) / 3 * (∑ p ∈ Pset, (1 : ℝ) / p) * (∑ q ∈ Qset, (1 : ℝ) / q) := by
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_; ring
    have hterm2 : ∑ p ∈ Pset, (N : ℝ) / (3 * (p : ℝ)) *
          ((10 / (R₀ : ℝ) + 2 / (p : ℝ)) * (1 + Real.log (N : ℝ))) ≤
        (N : ℝ) / 3 * (10 / ((Real.log (N : ℝ)) ^ 2 - 1) + 2 / ((N : ℝ) ^ a)) *
          (1 + Real.log (N : ℝ)) * (∑ p ∈ Pset, (1 : ℝ) / p) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro p hp
      have hpa : (N : ℝ) ^ a < p := (Nat.floor_lt (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hp).1).1
      have h10 : 10 / (R₀ : ℝ) ≤ 10 / ((Real.log (N : ℝ)) ^ 2 - 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) hR0_real
      have h2p : 2 / (p : ℝ) ≤ 2 / ((N : ℝ) ^ a) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hpa.le
      have hlog1 : 0 ≤ 1 + Real.log (N : ℝ) := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N))]
      have hsub' : (10 / (R₀ : ℝ) + 2 / (p : ℝ)) * (1 + Real.log (N : ℝ)) ≤
          (10 / ((Real.log (N : ℝ)) ^ 2 - 1) + 2 / ((N : ℝ) ^ a)) * (1 + Real.log (N : ℝ)) := by
        gcongr
      have := mul_le_mul_of_nonneg_left hsub' (show 0 ≤ (N : ℝ) / (3 * (p : ℝ)) by positivity)
      have heq : (N : ℝ) / 3 * (10 / ((Real.log (N : ℝ)) ^ 2 - 1) + 2 / (N : ℝ) ^ a) *
          (1 + Real.log (N : ℝ)) * (1 / (p : ℝ)) =
          (N : ℝ) / (3 * (p : ℝ)) *
          ((10 / ((Real.log (N : ℝ)) ^ 2 - 1) + 2 / (N : ℝ) ^ a) * (1 + Real.log (N : ℝ))) := by ring
      linarith
    linarith
  -- Apply Mertens' Second Theorem to Pset and Qset
  have hP_mertens := hM2 c2 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hab.le)
  rw [rpow_log_ratio (by omega) hpos_a hpos_b, Real.log_rpow (by positivity)] at hP_mertens
  have hP_lo : Real.log (b / a) - C₂ / (a * Real.log (N : ℝ)) ≤ ∑ p ∈ Pset, (1 : ℝ) / p := by
    have := (abs_le.mp hP_mertens).1; linarith
  have hP_hi : ∑ p ∈ Pset, (1 : ℝ) / p ≤ Real.log (b / a) + 1 := by
    have h1 := (abs_le.mp hP_mertens).2
    have h2 : C₂ / (a * Real.log (N : ℝ)) ≤ Real.log (b / a) / 2 := le_trans c7 (min_le_left _ _)
    have hba2 : b / a ≤ 2 := by rw [div_le_iff₀ hpos_a]; linarith only [ha, hb]
    have hlog2 : Real.log (b / a) ≤ 1 := by
      calc Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hpos_b hpos_a)
        _ ≤ 1 := by linarith only [hba2]
    linarith only [h1, h2, hlog2]
  have hP_pos : 0 ≤ ∑ p ∈ Pset, (1 : ℝ) / p := Finset.sum_nonneg fun _ _ => by positivity
  have hQ_mertens := hM2 (a := Real.sqrt (2 * (N : ℝ))) (b := Q_hi_r)
    (show (2 : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by omega : 4 ≤ 2 * N))
    (by linarith [c6])
  have hQ_lo : Real.log (2 - 2 * b) - 2 * (ε / (10 * (Real.log (b / a) + 1))) ≤
      ∑ q ∈ Qset, (1 : ℝ) / q := by
    have h1 := (abs_le.mp hQ_mertens).1
    have h2 := (abs_le.mp c9).1
    linarith
  -- Bound 2 * Pset.card * Q_hi
  have hPQ_err : 2 * (Pset.card : ℝ) * (Q_hi : ℝ) ≤ (ε / 10) * N := by
    have hPcard : (Pset.card : ℝ) ≤ (N : ℝ) ^ b := by
      have h1 : Pset.card ≤ ⌊(N : ℝ) ^ b⌋₊ := by
        calc Pset.card ≤ (Finset.Ioc ⌊(N : ℝ) ^ a⌋₊ ⌊(N : ℝ) ^ b⌋₊).card := Finset.card_filter_le _ _
          _ = ⌊(N : ℝ) ^ b⌋₊ - ⌊(N : ℝ) ^ a⌋₊ := Nat.card_Ioc _ _
          _ ≤ ⌊(N : ℝ) ^ b⌋₊ := Nat.sub_le _ _
      exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le (by positivity))
    have hQle : (Q_hi : ℝ) ≤ Q_hi_r := Nat.floor_le (by linarith)
    have hprod : (N : ℝ) ^ b * Q_hi_r ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      dsimp only [Q_hi_r]
      rw [← mul_div_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < N)]
      simp only [add_sub_cancel, Real.rpow_one]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith [c1]) (by linarith)
    calc 2 * (Pset.card : ℝ) * (Q_hi : ℝ)
      _ ≤ 2 * (N : ℝ) ^ b * Q_hi_r := by gcongr
      _ = 2 * ((N : ℝ) ^ b * Q_hi_r) := by ring
      _ ≤ 2 * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by gcongr
      _ = (2 / (Real.log (N : ℝ)) ^ 2) * N := by ring
      _ ≤ (ε / 10) * N := mul_le_mul_of_nonneg_right c11 (by positivity)
  -- Bound the bad-q error term
  have hbad_err : (N : ℝ) / 3 * (10 / ((Real.log (N : ℝ)) ^ 2 - 1) + 2 / ((N : ℝ) ^ a)) *
      (1 + Real.log (N : ℝ)) * (∑ p ∈ Pset, (1 : ℝ) / p) ≤ (ε / 10) * N := by
    have h1 : (1 / 3 : ℝ) * (10 / ((Real.log (N : ℝ)) ^ 2 - 1) + 2 / ((N : ℝ) ^ a)) *
        (1 + Real.log (N : ℝ)) * (∑ p ∈ Pset, (1 : ℝ) / p) ≤ ε / 10 := by
      calc _ ≤ (1 / 3 : ℝ) * (10 / ((Real.log (N : ℝ)) ^ 2 - 1) + 2 / ((N : ℝ) ^ a)) *
            (1 + Real.log (N : ℝ)) * (Real.log (b / a) + 1) := by
            apply mul_le_mul_of_nonneg_left hP_hi
            have : 0 ≤ 1 + Real.log (N : ℝ) := by
              linarith [Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (by omega : 1 ≤ N))]
            have : 0 < (Real.log (N : ℝ)) ^ 2 - 1 := by linarith
            positivity
        _ ≤ ε / 10 := c10
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ N by positivity)
    linarith
  -- Bound the main product from below
  have hmain_prod :
      (1 / 3 : ℝ) * Real.log (2 - 2 * b) * Real.log (b / a) - (3 / 10 : ℝ) * ε ≤
      (1 / 3 : ℝ) * (∑ p ∈ Pset, (1 : ℝ) / p) * (∑ q ∈ Qset, (1 : ℝ) / q) := by
    have hP_Q : (∑ p ∈ Pset, (1 : ℝ) / p) * (∑ q ∈ Qset, (1 : ℝ) / q) ≥
        Real.log (b / a) * Real.log (2 - 2 * b) -
        Real.log (2 - 2 * b) * (C₂ / (a * Real.log (N : ℝ))) -
        (Real.log (b / a) + 1) * (2 * (ε / (10 * (Real.log (b / a) + 1)))) := by
      have h1 : (∑ p ∈ Pset, (1 : ℝ) / p) * (∑ q ∈ Qset, (1 : ℝ) / q) ≥
          (∑ p ∈ Pset, (1 : ℝ) / p) * (Real.log (2 - 2 * b) - 2 * (ε / (10 * (Real.log (b / a) + 1)))) :=
        mul_le_mul_of_nonneg_left hQ_lo hP_pos
      have h2 : (∑ p ∈ Pset, (1 : ℝ) / p) * Real.log (2 - 2 * b) ≥
          (Real.log (b / a) - C₂ / (a * Real.log (N : ℝ))) * Real.log (2 - 2 * b) :=
        mul_le_mul_of_nonneg_right hP_lo hlog_2b.le
      have h3 : (∑ p ∈ Pset, (1 : ℝ) / p) * (2 * (ε / (10 * (Real.log (b / a) + 1)))) ≤
          (Real.log (b / a) + 1) * (2 * (ε / (10 * (Real.log (b / a) + 1)))) :=
        mul_le_mul_of_nonneg_right hP_hi (by positivity)
      linarith
    have hsimp : (Real.log (b / a) + 1) * (2 * (ε / (10 * (Real.log (b / a) + 1)))) = ε / 5 := by
      field_simp [show Real.log (b / a) + 1 ≠ 0 by linarith]; ring
    linarith [hP_Q, hsimp, c12]
  have hmain_N := mul_le_mul_of_nonneg_right hmain_prod (show (0 : ℝ) ≤ N by positivity)
  have heq_m : ((1 / 3 : ℝ) * (∑ p ∈ Pset, (1 : ℝ) / p) * (∑ q ∈ Qset, (1 : ℝ) / q)) * (N : ℝ) =
      (N : ℝ) / 3 * (∑ p ∈ Pset, (1 : ℝ) / p) * (∑ q ∈ Qset, (1 : ℝ) / q) := by ring
  have hεN : 0 ≤ ε * (N : ℝ) := mul_nonneg hε.le (by positivity)
  linarith only [hsum_all, hPQ_err, hbad_err, hmain_N, heq_m, hεN]

private lemma Ep_interval_eventually {B k : ℕ} (hB : 10000 ≤ B) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ N ≥ M,
      ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ))⌋₊ ⌊(N : ℝ) ^ ((1 : ℝ) / (k : ℕ))⌋₊).filter Nat.Prime,
        ((Ep N p).card : ℝ) ≤
      (((10001 / 20000 : ℝ) ^ (k - 1)) * Real.log (((k + 1 : ℕ) : ℝ) / k) + ε) * N := by
  obtain ⟨C₂, hC₂, hM2⟩ := mertens_second
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hlt_exp : (1 : ℝ) / (k + 1 : ℕ) < (1 : ℝ) / k := by
    apply one_div_lt_one_div_of_lt hk_pos; push_cast; linarith
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (B : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ)) ∧
      C₂ / ((1 / ((k + 1 : ℕ) : ℝ)) * Real.log (N : ℝ)) ≤ ε / 2 ∧
      (Real.log 4 * ((N : ℝ) ^ ((1 : ℝ) / k)) / Real.log (Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / k))) +
        Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / k))) * ((N : ℝ) ^ ((1 : ℝ) / k)) ^ (k - 1) ≤ (ε / 2) * N := by
    have ht_lo : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ))) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    have ht_hi : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / k)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    have ht_log : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 := ht_lo.eventually_ge_atTop (B : ℝ)
    have h2 : ∀ᶠ N : ℕ in Filter.atTop,
        C₂ / ((1 / ((k + 1 : ℕ) : ℝ)) * Real.log (N : ℝ)) ≤ ε / 2 := by
      have ht : Filter.Tendsto (fun N : ℕ => C₂ * ((k + 1 : ℕ) : ℝ) * (Real.log (N : ℝ))⁻¹)
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_inv_atTop_zero.comp ht_log).const_mul (C₂ * ((k + 1 : ℕ) : ℝ))
      filter_upwards [ht.eventually (Iio_mem_nhds (show 0 < ε / 2 by positivity))] with N hN
      have heq : C₂ / ((1 / ((k + 1 : ℕ) : ℝ)) * Real.log (N : ℝ)) =
          C₂ * ((k + 1 : ℕ) : ℝ) * (Real.log (N : ℝ))⁻¹ := by
        field_simp [hk1_pos.ne']
      linarith
    have h3 : ∀ᶠ N : ℕ in Filter.atTop,
        (Real.log 4 * ((N : ℝ) ^ ((1 : ℝ) / k)) / Real.log (Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / k))) +
          Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / k))) * ((N : ℝ) ^ ((1 : ℝ) / k)) ^ (k - 1) ≤ (ε / 2) * N := by
      have ht1 : Filter.Tendsto (fun N : ℕ => 2 * (k : ℝ) * Real.log 4 * (Real.log (N : ℝ))⁻¹)
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_inv_atTop_zero.comp ht_log).const_mul (2 * (k : ℝ) * Real.log 4)
      have ht2 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) ^ ((1 : ℝ) / (2 * k)))⁻¹)
          Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop)
      filter_upwards [ht1.eventually (Iio_mem_nhds (show 0 < ε / 4 by positivity)),
        ht2.eventually (Iio_mem_nhds (show 0 < ε / 4 by positivity)),
        Filter.eventually_ge_atTop 2] with N hN1 hN2 hN_ge2
      have hNp : (0 : ℝ) < N := by positivity
      have hpow_k : ((N : ℝ) ^ ((1 : ℝ) / k)) * ((N : ℝ) ^ ((1 : ℝ) / k)) ^ (k - 1) = (N : ℝ) := by
        rw [← _root_.pow_succ', show k - 1 + 1 = k by omega, ← Real.rpow_natCast,
          ← Real.rpow_mul hNp.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
      have hlog_sq : Real.log (Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / k))) = Real.log (N : ℝ) / (2 * k) := by
        rw [Real.log_sqrt (by positivity), Real.log_rpow hNp]; ring
      have hterm1 : (Real.log 4 * ((N : ℝ) ^ ((1 : ℝ) / k)) / Real.log (Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / k)))) *
          ((N : ℝ) ^ ((1 : ℝ) / k)) ^ (k - 1) =
          (2 * (k : ℝ) * Real.log 4 * (Real.log (N : ℝ))⁻¹) * (N : ℝ) := by
        rw [hlog_sq]
        have hlp : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
        calc _ = Real.log 4 / (Real.log (N : ℝ) / (2 * k)) *
              (((N : ℝ) ^ ((1 : ℝ) / k)) * ((N : ℝ) ^ ((1 : ℝ) / k)) ^ (k - 1)) := by ring
          _ = Real.log 4 / (Real.log (N : ℝ) / (2 * k)) * (N : ℝ) := by rw [hpow_k]
          _ = (2 * (k : ℝ) * Real.log 4 * (Real.log (N : ℝ))⁻¹) * (N : ℝ) := by
              field_simp [hlp, hk_pos.ne']
      have hterm2 : Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / k)) * ((N : ℝ) ^ ((1 : ℝ) / k)) ^ (k - 1) =
          ((N : ℝ) ^ ((1 : ℝ) / (2 * k)))⁻¹ * (N : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNp.le, ← Real.rpow_natCast ((N : ℝ) ^ _),
          ← Real.rpow_mul hNp.le, ← Real.rpow_add hNp, ← Real.rpow_neg hNp.le,
          ← Real.rpow_add_one hNp.ne']
        congr 1
        have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ k by omega)
        rw [hkm1]; field_simp [hk_pos.ne']; ring
      rw [add_mul, hterm1, hterm2]
      nlinarith
    filter_upwards [h1, h2, h3] with N c1 c2 c3
    exact ⟨c1, c2, c3⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  refine ⟨max M 10, ?_⟩
  intro N hN
  have hN10 : 10 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨c1, c2, c3⟩ := hM N (le_trans (le_max_left _ _) hN)
  set lo := (N : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ))
  set hi := (N : ℝ) ^ ((1 : ℝ) / (k : ℕ))
  set Ps := (Finset.Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter Nat.Prime
  have hB2 : (2 : ℝ) ≤ lo := by
    have : (2 : ℝ) ≤ B := by exact_mod_cast (by omega : 2 ≤ B)
    linarith
  have hlohi : lo ≤ hi :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) hlt_exp.le
  have hstep : ∀ p ∈ Ps, ((Ep N p).card : ℝ) ≤
      (N : ℝ) * ((10001 / 20000 : ℝ) ^ (k - 1)) * ((1 : ℝ) / p) + hi ^ (k - 1) := by
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hplo : lo < p := (Nat.floor_lt (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hphi : (p : ℝ) ≤ hi :=
      le_trans (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).2) (Nat.floor_le (by positivity))
    have hpB : (10000 : ℝ) ≤ p := by
      have : (10000 : ℝ) ≤ B := by exact_mod_cast hB
      linarith
    have h1 := card_Ep_le hpp (k - 1) N
    have h1' : ((Ep N p).card : ℝ) ≤
        ((N : ℝ) / (p : ℝ) ^ k + 1) * (((p : ℝ) + 1) / 2) ^ (k - 1) := by
      have hdiv : ((N / p ^ (k - 1 + 1) : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ k := by
        rw [show k - 1 + 1 = k by omega]
        exact_mod_cast Nat.cast_div_le (m := N) (n := p ^ k) (α := ℝ)
      have hhalf : (((p + 1) / 2 : ℕ) : ℝ) ≤ ((p : ℝ) + 1) / 2 := by
        exact_mod_cast Nat.cast_div_le (m := p + 1) (n := 2) (α := ℝ)
      have hcast : ((Ep N p).card : ℝ) ≤
          (((N / p ^ (k - 1 + 1) : ℕ) : ℝ) + 1) * ((((p + 1) / 2 : ℕ) : ℝ)) ^ (k - 1) := by
        exact_mod_cast h1
      calc ((Ep N p).card : ℝ)
        _ ≤ (((N / p ^ (k - 1 + 1) : ℕ) : ℝ) + 1) * ((((p + 1) / 2 : ℕ) : ℝ)) ^ (k - 1) := hcast
        _ ≤ ((N : ℝ) / (p : ℝ) ^ k + 1) * (((p : ℝ) + 1) / 2) ^ (k - 1) := by gcongr
    have hrat : ((p : ℝ) + 1) / 2 ≤ (10001 / 20000 : ℝ) * p := by linarith
    have hhalf_p : ((p : ℝ) + 1) / 2 ≤ p := by linarith
    have hpow_le : (((p : ℝ) + 1) / 2) ^ (k - 1) ≤ ((10001 / 20000 : ℝ) ^ (k - 1)) * (p : ℝ) ^ (k - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hrat (k - 1)
    have hpow_hi : (((p : ℝ) + 1) / 2) ^ (k - 1) ≤ hi ^ (k - 1) :=
      pow_le_pow_left₀ (by positivity) (le_trans hhalf_p hphi) (k - 1)
    have hterm_eq : (N : ℝ) / (p : ℝ) ^ k * (((10001 / 20000 : ℝ) ^ (k - 1)) * (p : ℝ) ^ (k - 1)) =
        (N : ℝ) * ((10001 / 20000 : ℝ) ^ (k - 1)) * ((1 : ℝ) / p) := by
      have hp0 : (p : ℝ) ≠ 0 := by positivity
      have hpk : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * p := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      rw [hpk]; field_simp [hp0]
    calc ((Ep N p).card : ℝ)
      _ ≤ ((N : ℝ) / (p : ℝ) ^ k) * (((p : ℝ) + 1) / 2) ^ (k - 1) + (((p : ℝ) + 1) / 2) ^ (k - 1) := by
          linarith
      _ ≤ ((N : ℝ) / (p : ℝ) ^ k) * (((10001 / 20000 : ℝ) ^ (k - 1)) * (p : ℝ) ^ (k - 1)) + hi ^ (k - 1) := by
          gcongr
      _ = (N : ℝ) * ((10001 / 20000 : ℝ) ^ (k - 1)) * ((1 : ℝ) / p) + hi ^ (k - 1) := by
          rw [hterm_eq]
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
  -- Mertens bound on ∑ 1/p
  have hm := hM2 hB2 hlohi
  rw [rpow_log_ratio (by omega) (by positivity) (by positivity)] at hm
  have hratio_eq : (1 / (k : ℝ)) / (1 / ((k + 1 : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) / k := by
    field_simp [hk_pos.ne', hk1_pos.ne']
  rw [hratio_eq, Real.log_rpow (by positivity)] at hm
  have hsum_p_le : ∑ p ∈ Ps, (1 : ℝ) / p ≤ Real.log (((k + 1 : ℕ) : ℝ) / k) + ε / 2 := by
    have := (abs_le.mp hm).2; linarith
  -- Chebyshev bound on Ps.card
  have hPscard : (Ps.card : ℝ) ≤
      Real.log 4 * hi / Real.log (Real.sqrt hi) + Real.sqrt hi := by
    have hsub : Ps ⊆ (Finset.Icc 1 ⌊hi⌋₊).filter Nat.Prime := by
      intro p hp
      simp only [Ps, mem_filter, mem_Ioc, mem_Icc] at hp ⊢
      exact ⟨⟨hp.2.one_le, hp.1.2⟩, hp.2⟩
    have hcard_pi : Ps.card ≤ Nat.primeCounting ⌊hi⌋₊ := by
      calc Ps.card ≤ ((Finset.Icc 1 ⌊hi⌋₊).filter Nat.Prime).card := Finset.card_le_card hsub
        _ = ((Finset.range (⌊hi⌋₊ + 1)).filter Nat.Prime).card := by
            congr 1; ext p; simp only [mem_filter, mem_Icc, mem_range]
            exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨by omega, hp⟩, fun ⟨h2, hp⟩ => ⟨⟨hp.one_le, by omega⟩, hp⟩⟩
        _ = Nat.primeCounting ⌊hi⌋₊ := by
            rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    have hhi1 : 1 < hi := by linarith
    exact le_trans (Nat.cast_le.mpr hcard_pi) (Chebyshev.pi_le_log4_mul_div hhi1)
  have hpow_le1 : ((10001 / 20000 : ℝ) ^ (k - 1)) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hpart1 : (N : ℝ) * ((10001 / 20000 : ℝ) ^ (k - 1)) * (∑ p ∈ Ps, (1 : ℝ) / p) ≤
      (((10001 / 20000 : ℝ) ^ (k - 1)) * Real.log (((k + 1 : ℕ) : ℝ) / k) + ε / 2) * N := by
    have h1 := mul_le_mul_of_nonneg_left hsum_p_le (show 0 ≤ (N : ℝ) * ((10001 / 20000 : ℝ) ^ (k - 1)) by positivity)
    have h2 : ((10001 / 20000 : ℝ) ^ (k - 1)) * (ε / 2) ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_right hpow_le1 (show 0 ≤ ε / 2 by linarith)
      simpa using this
    have h3 : (N : ℝ) * (((10001 / 20000 : ℝ) ^ (k - 1)) * (ε / 2)) ≤ (N : ℝ) * (ε / 2) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hpart2 : (Ps.card : ℝ) * hi ^ (k - 1) ≤ (ε / 2) * N :=
    le_trans (mul_le_mul_of_nonneg_right hPscard (by positivity)) c3
  linarith

private lemma numeric_main_inequality :
    let ratio : ℝ := 10001 / 20000
    (1 / 500 : ℝ) ≤
      (1 - Real.log 2) -
      (∑ k ∈ Finset.Icc 2 12, ratio ^ (k - 1) * Real.log (((k + 1 : ℕ) : ℝ) / k)) +
      (1 / 3 : ℝ) * (
        Real.log (2 - 2 * (360 / 1000 : ℝ)) * Real.log ((360 / 1000 : ℝ) / (335 / 1000)) +
        Real.log (2 - 2 * (385 / 1000 : ℝ)) * Real.log ((385 / 1000 : ℝ) / (360 / 1000)) +
        Real.log (2 - 2 * (410 / 1000 : ℝ)) * Real.log ((410 / 1000 : ℝ) / (385 / 1000)) +
        Real.log (2 - 2 * (435 / 1000 : ℝ)) * Real.log ((435 / 1000 : ℝ) / (410 / 1000)) +
        Real.log (2 - 2 * (460 / 1000 : ℝ)) * Real.log ((460 / 1000 : ℝ) / (435 / 1000)) +
        Real.log (2 - 2 * (485 / 1000 : ℝ)) * Real.log ((485 / 1000 : ℝ) / (460 / 1000))) := by
  intro ratio
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h_hi : ∀ k ∈ Finset.Icc 2 12,
      Real.log (((k + 1 : ℕ) : ℝ) / k) ≤
        let t := (((k + 1 : ℕ) : ℝ) / k - 1) / (((k + 1 : ℕ) : ℝ) / k + 1)
        2 * (t + t ^ 3 / 3 + t ^ 5 / 5) + 4 / 7 * t ^ 7 := by
    intro k hk
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / k := by
      rw [one_le_div (by positivity)]; exact_mod_cast (by omega : k ≤ k + 1)
    have h3 : ((k + 1 : ℕ) : ℝ) / k ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]; exact_mod_cast (by omega : k + 1 ≤ 3 * k)
    exact log_le_poly h1 h3
  have hsum_le : ∑ k ∈ Finset.Icc 2 12, ratio ^ (k - 1) * Real.log (((k + 1 : ℕ) : ℝ) / k) ≤
      ∑ k ∈ Finset.Icc 2 12, ratio ^ (k - 1) *
        (let t := (((k + 1 : ℕ) : ℝ) / k - 1) / (((k + 1 : ℕ) : ℝ) / k + 1)
         2 * (t + t ^ 3 / 3 + t ^ 5 / 5) + 4 / 7 * t ^ 7) :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h_hi k hk) (by positivity)
  have hsum_num : ∑ k ∈ Finset.Icc 2 12, ratio ^ (k - 1) *
        (let t := (((k + 1 : ℕ) : ℝ) / k - 1) / (((k + 1 : ℕ) : ℝ) / k + 1)
         2 * (t + t ^ 3 / 3 + t ^ 5 / 5) + 4 / 7 * t ^ 7) ≤ 3226 / 10000 := by
    have hIcc : Finset.Icc 2 12 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
    rw [hIcc]
    norm_num [ratio]
  have hlo1a := log_ge_poly (r := 2 - 2 * (360 / 1000 : ℝ)) (by norm_num)
  have hlo1b := log_ge_poly (r := (360 / 1000 : ℝ) / (335 / 1000)) (by norm_num)
  have hlo2a := log_ge_poly (r := 2 - 2 * (385 / 1000 : ℝ)) (by norm_num)
  have hlo2b := log_ge_poly (r := (385 / 1000 : ℝ) / (360 / 1000)) (by norm_num)
  have hlo3a := log_ge_poly (r := 2 - 2 * (410 / 1000 : ℝ)) (by norm_num)
  have hlo3b := log_ge_poly (r := (410 / 1000 : ℝ) / (385 / 1000)) (by norm_num)
  have hlo4a := log_ge_poly (r := 2 - 2 * (435 / 1000 : ℝ)) (by norm_num)
  have hlo4b := log_ge_poly (r := (435 / 1000 : ℝ) / (410 / 1000)) (by norm_num)
  have hlo5a := log_ge_poly (r := 2 - 2 * (460 / 1000 : ℝ)) (by norm_num)
  have hlo5b := log_ge_poly (r := (460 / 1000 : ℝ) / (435 / 1000)) (by norm_num)
  have hlo6a := log_ge_poly (r := 2 - 2 * (485 / 1000 : ℝ)) (by norm_num)
  have hlo6b := log_ge_poly (r := (485 / 1000 : ℝ) / (460 / 1000)) (by norm_num)
  norm_num at hlo1a hlo1b hlo2a hlo2b hlo3a hlo3b hlo4a hlo4b hlo5a hlo5b hlo6a hlo6b
  have hp1 : (2468 / 10000 : ℝ) * (719 / 10000) ≤
      Real.log (2 - 2 * (360 / 1000 : ℝ)) * Real.log ((360 / 1000 : ℝ) / (335 / 1000)) := by
    have : (2468 / 10000 : ℝ) ≤ Real.log (2 - 2 * (360 / 1000 : ℝ)) := by norm_num; linarith
    have : (719 / 10000 : ℝ) ≤ Real.log ((360 / 1000 : ℝ) / (335 / 1000)) := by norm_num; linarith
    nlinarith
  have hp2 : (2070 / 10000 : ℝ) * (671 / 10000) ≤
      Real.log (2 - 2 * (385 / 1000 : ℝ)) * Real.log ((385 / 1000 : ℝ) / (360 / 1000)) := by
    have : (2070 / 10000 : ℝ) ≤ Real.log (2 - 2 * (385 / 1000 : ℝ)) := by norm_num; linarith
    have : (671 / 10000 : ℝ) ≤ Real.log ((385 / 1000 : ℝ) / (360 / 1000)) := by norm_num; linarith
    nlinarith
  have hp3 : (1655 / 10000 : ℝ) * (629 / 10000) ≤
      Real.log (2 - 2 * (410 / 1000 : ℝ)) * Real.log ((410 / 1000 : ℝ) / (385 / 1000)) := by
    have : (1655 / 10000 : ℝ) ≤ Real.log (2 - 2 * (410 / 1000 : ℝ)) := by norm_num; linarith
    have : (629 / 10000 : ℝ) ≤ Real.log ((410 / 1000 : ℝ) / (385 / 1000)) := by norm_num; linarith
    nlinarith
  have hp4 : (1222 / 10000 : ℝ) * (591 / 10000) ≤
      Real.log (2 - 2 * (435 / 1000 : ℝ)) * Real.log ((435 / 1000 : ℝ) / (410 / 1000)) := by
    have : (1222 / 10000 : ℝ) ≤ Real.log (2 - 2 * (435 / 1000 : ℝ)) := by norm_num; linarith
    have : (591 / 10000 : ℝ) ≤ Real.log ((435 / 1000 : ℝ) / (410 / 1000)) := by norm_num; linarith
    nlinarith
  have hp5 : (769 / 10000 : ℝ) * (558 / 10000) ≤
      Real.log (2 - 2 * (460 / 1000 : ℝ)) * Real.log ((460 / 1000 : ℝ) / (435 / 1000)) := by
    have : (769 / 10000 : ℝ) ≤ Real.log (2 - 2 * (460 / 1000 : ℝ)) := by norm_num; linarith
    have : (558 / 10000 : ℝ) ≤ Real.log ((460 / 1000 : ℝ) / (435 / 1000)) := by norm_num; linarith
    nlinarith
  have hp6 : (295 / 10000 : ℝ) * (529 / 10000) ≤
      Real.log (2 - 2 * (485 / 1000 : ℝ)) * Real.log ((485 / 1000 : ℝ) / (460 / 1000)) := by
    have : (295 / 10000 : ℝ) ≤ Real.log (2 - 2 * (485 / 1000 : ℝ)) := by norm_num; linarith
    have : (529 / 10000 : ℝ) ≤ Real.log ((485 / 1000 : ℝ) / (460 / 1000)) := by norm_num; linarith
    nlinarith
  linarith

private lemma tail_Ep_bound {B : ℕ} {C₂ : ℝ} (hB : 10000 ≤ B) (hC₂_pos : 0 < C₂)
    (hB_mert : C₂ / Real.log B ≤ 1 / 1000)
    (hM2 : ∀ {a b : ℝ}, 2 ≤ a → a ≤ b →
      |(∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
        Real.log (Real.log b / Real.log a)| ≤ C₂ / Real.log a)
    {N : ℕ} (hN : (B : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 13)) :
    ∑ p ∈ (Finset.Ioc B ⌊(N : ℝ) ^ ((1 : ℝ) / 13)⌋₊).filter Nat.Prime, ((Ep N p).card : ℝ) ≤
      (1 / 10000 : ℝ) * N := by
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast (by omega : 2 ≤ B)
  have hN2 : 2 ≤ N := by
    by_contra hlt
    have hle : N ≤ 1 := by omega
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 13) ≤ 1 := by
      rcases eq_or_ne N 0 with rfl | h0
      · simp
      · have : N = 1 := by omega
        subst this; simp
    linarith
  -- Find L ≥ 13 such that N^(1/(L+1)) ≤ B < N^(1/L) (or just cover up to L = N + 13!)
  let lo : ℕ → ℝ := fun k => max (B : ℝ) ((N : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ)))
  let hi : ℕ → ℝ := fun k => max (B : ℝ) ((N : ℝ) ^ ((1 : ℝ) / (k : ℕ)))
  have hcover : (Finset.Ioc B ⌊(N : ℝ) ^ ((1 : ℝ) / 13)⌋₊).filter Nat.Prime ⊆
      (Finset.Icc 13 (N + 13)).biUnion fun k =>
        (Finset.Ioc ⌊lo k⌋₊ ⌊hi k⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Ioc] at hp
    have hpp := hp.2
    have hp_gtB : (B : ℝ) < p := by exact_mod_cast hp.1.1
    have hp_le13 : (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 13) :=
      le_trans (Nat.cast_le.mpr hp.1.2) (Nat.floor_le (by positivity))
    -- Let k := Nat.log p N, then p^k ≤ N < p^(k+1)
    set k := Nat.log p N
    have hpk_le : p ^ k ≤ N := Nat.pow_log_le_self p (by omega)
    have hN_lt : N < p ^ (k + 1) := Nat.lt_pow_succ_log_self hpp.one_lt N
    have hk13 : 13 ≤ k := by
      by_contra hlt
      have hk12 : k + 1 ≤ 13 := by omega
      have h1 : (p : ℝ) ^ 13 ≤ N := by
        have := pow_le_pow_left₀ (by positivity) hp_le13 13
        rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul (by positivity)] at this
        simpa using this
      have h2 : (N : ℝ) < (p : ℝ) ^ (k + 1) := by exact_mod_cast hN_lt
      have h3 : (p : ℝ) ^ (k + 1) ≤ (p : ℝ) ^ 13 := pow_le_pow_right₀ (by exact_mod_cast hpp.one_le) hk12
      linarith
    have hk_leN : k ≤ N + 13 := by
      have : k < N := by
        calc k < 2 ^ k := Nat.lt_two_pow_self
          _ ≤ p ^ k := Nat.pow_le_pow_left hpp.two_le k
          _ ≤ N := hpk_le
      omega
    refine mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk13, hk_leN⟩, mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hpp⟩⟩
    · rw [Nat.floor_lt (by positivity)]
      dsimp only [lo]
      refine max_lt hp_gtB ?_
      have h1 : (N : ℝ) < (p : ℝ) ^ (k + 1) := by exact_mod_cast hN_lt
      have h2 : (N : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ)) < ((p : ℝ) ^ (k + 1)) ^ ((1 : ℝ) / (k + 1 : ℕ)) :=
        Real.rpow_lt_rpow (by positivity) h1 (by positivity)
      rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (by positivity)] at h2
      have hexp : ((k + 1 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) = 1 := by field_simp
      rw [hexp, Real.rpow_one] at h2
      exact h2
    · refine Nat.le_floor ?_
      dsimp only [hi]
      refine le_max_of_le_right ?_
      have h1 : (p : ℝ) ^ k ≤ N := by exact_mod_cast hpk_le
      have h2 : ((p : ℝ) ^ k) ^ ((1 : ℝ) / (k : ℕ)) ≤ (N : ℝ) ^ ((1 : ℝ) / (k : ℕ)) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
      rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (by positivity)] at h2
      have hk0 : ((k : ℕ) : ℝ) ≠ 0 := by positivity
      have hexp : ((k : ℕ) : ℝ) * (1 / ((k : ℕ) : ℝ)) = 1 := by field_simp [hk0]
      rw [hexp, Real.rpow_one] at h2
      exact h2
  have hterm : ∀ k ∈ Finset.Icc 13 (N + 13),
      ∑ p ∈ (Finset.Ioc ⌊lo k⌋₊ ⌊hi k⌋₊).filter Nat.Prime, ((Ep N p).card : ℝ) ≤
        2 * ((10001 / 20000 : ℝ) ^ (k - 1)) * (1 / 13 + 1 / 1000) * N := by
    intro k hk
    have hk13 : 13 ≤ k := (mem_Icc.mp hk).1
    have hlo_geB : (B : ℝ) ≤ lo k := le_max_left _ _
    have hlo_le_hi : lo k ≤ hi k := by
      dsimp only [lo, hi]
      refine max_le (le_max_left _ _) (le_max_of_le_right ?_)
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) ?_
      apply one_div_le_one_div_of_le (by positivity); push_cast; linarith
    by_cases hemp : ⌊lo k⌋₊ = ⌊hi k⌋₊
    · rw [hemp, Finset.Ioc_self, Finset.filter_empty, Finset.sum_empty]
      positivity
    · have hhi_gtB : (B : ℝ) < (N : ℝ) ^ ((1 : ℝ) / (k : ℕ)) := by
        by_contra hle
        push Not at hle
        have h1 : hi k = B := max_eq_left hle
        have h2 : lo k = B := le_antisymm (hlo_le_hi.trans h1.le) hlo_geB
        exact hemp (by rw [h1, h2])
      have hhi_eq : hi k = (N : ℝ) ^ ((1 : ℝ) / (k : ℕ)) := max_eq_right hhi_gtB.le
      have hper_p : ∀ p ∈ (Finset.Ioc ⌊lo k⌋₊ ⌊hi k⌋₊).filter Nat.Prime,
          ((Ep N p).card : ℝ) ≤ 2 * ((10001 / 20000 : ℝ) ^ (k - 1)) * (N : ℝ) * (1 / (p : ℝ)) := by
        intro p hp
        have hpp := (mem_filter.mp hp).2
        have hplo : lo k < p := (Nat.floor_lt (by positivity)).mp (mem_Ioc.mp (mem_filter.mp hp).1).1
        have hphi : (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (k : ℕ)) := by
          rw [← hhi_eq]
          exact le_trans (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).2) (Nat.floor_le (by positivity))
        have hpk_le : (p : ℝ) ^ k ≤ N := by
          have := pow_le_pow_left₀ (by positivity) hphi k
          rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul (by positivity)] at this
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          have hexp : (1 / (k : ℝ)) * (k : ℝ) = 1 := by field_simp [hk0]
          rw [hexp, Real.rpow_one] at this
          exact this
        have h1_le_Npk : (1 : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ k :=
          (one_le_div (pow_pos (by exact_mod_cast hpp.pos) k)).mpr hpk_le
        have hpB : (10000 : ℝ) ≤ p := by
          have : (10000 : ℝ) ≤ B := by exact_mod_cast hB
          linarith
        have h1 := card_Ep_le hpp (k - 1) N
        have hcast : ((Ep N p).card : ℝ) ≤
            ((N : ℝ) / (p : ℝ) ^ k + 1) * (((p : ℝ) + 1) / 2) ^ (k - 1) := by
          have hdiv : ((N / p ^ (k - 1 + 1) : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ k := by
            rw [show k - 1 + 1 = k by omega]
            exact_mod_cast Nat.cast_div_le (m := N) (n := p ^ k) (α := ℝ)
          have hhalf : (((p + 1) / 2 : ℕ) : ℝ) ≤ ((p : ℝ) + 1) / 2 := by
            exact_mod_cast Nat.cast_div_le (m := p + 1) (n := 2) (α := ℝ)
          have hc : ((Ep N p).card : ℝ) ≤
              (((N / p ^ (k - 1 + 1) : ℕ) : ℝ) + 1) * ((((p + 1) / 2 : ℕ) : ℝ)) ^ (k - 1) := by
            exact_mod_cast h1
          exact le_trans hc (by gcongr)
        have hrat : ((p : ℝ) + 1) / 2 ≤ (10001 / 20000 : ℝ) * p := by linarith
        have hpow : (((p : ℝ) + 1) / 2) ^ (k - 1) ≤ ((10001 / 20000 : ℝ) ^ (k - 1)) * (p : ℝ) ^ (k - 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hrat (k - 1)
        have heq : 2 * ((N : ℝ) / (p : ℝ) ^ k) * (((10001 / 20000 : ℝ) ^ (k - 1)) * (p : ℝ) ^ (k - 1)) =
            2 * ((10001 / 20000 : ℝ) ^ (k - 1)) * (N : ℝ) * (1 / (p : ℝ)) := by
          have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
          have hpk : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * p := by
            rw [← pow_succ, show k - 1 + 1 = k by omega]
          rw [hpk]; field_simp [hp0]
        calc ((Ep N p).card : ℝ)
          _ ≤ (2 * ((N : ℝ) / (p : ℝ) ^ k)) * (((p : ℝ) + 1) / 2) ^ (k - 1) := by
              have : (N : ℝ) / (p : ℝ) ^ k + 1 ≤ 2 * ((N : ℝ) / (p : ℝ) ^ k) := by linarith
              exact le_trans hcast (mul_le_mul_of_nonneg_right this (by positivity))
          _ ≤ (2 * ((N : ℝ) / (p : ℝ) ^ k)) * (((10001 / 20000 : ℝ) ^ (k - 1)) * (p : ℝ) ^ (k - 1)) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = 2 * ((10001 / 20000 : ℝ) ^ (k - 1)) * (N : ℝ) * (1 / (p : ℝ)) := heq
      have hm := hM2 (le_trans hB2 hlo_geB) hlo_le_hi
      have hlog_ratio : Real.log (Real.log (hi k) / Real.log (lo k)) ≤ 1 / 13 := by
        have hlo_ge_pow : (N : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ)) ≤ lo k := le_max_right _ _
        have hlog_lo_ge : Real.log ((N : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ))) ≤ Real.log (lo k) :=
          Real.log_le_log (by positivity) hlo_ge_pow
        have hlog_lo_pos : 0 < Real.log ((N : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ))) := by
          rw [Real.log_rpow (by positivity)]
          exact mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (by omega : 1 < N)))
        have hdiv_le : Real.log (hi k) / Real.log (lo k) ≤ ((k + 1 : ℕ) : ℝ) / k := by
          rw [hhi_eq]
          calc Real.log ((N : ℝ) ^ ((1 : ℝ) / (k : ℕ))) / Real.log (lo k)
            _ ≤ Real.log ((N : ℝ) ^ ((1 : ℝ) / (k : ℕ))) /
                Real.log ((N : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ))) :=
                div_le_div_of_nonneg_left (Real.log_nonneg (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by positivity)))
                  hlog_lo_pos hlog_lo_ge
            _ = ((1 : ℝ) / (k : ℕ)) / ((1 : ℝ) / (k + 1 : ℕ)) :=
                rpow_log_ratio hN2 (by positivity) (by positivity)
            _ = ((k + 1 : ℕ) : ℝ) / k := by
                have hk0 : (k : ℝ) ≠ 0 := by positivity
                have hk10 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                field_simp [hk0, hk10]
        calc Real.log (Real.log (hi k) / Real.log (lo k))
          _ ≤ Real.log (((k + 1 : ℕ) : ℝ) / k) :=
              Real.log_le_log (div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))) hdiv_le
          _ ≤ ((k + 1 : ℕ) : ℝ) / k - 1 := Real.log_le_sub_one_of_pos (by positivity)
          _ = 1 / (k : ℝ) := by
              have hk0 : (k : ℝ) ≠ 0 := by positivity
              push_cast; field_simp [hk0]; ring
          _ ≤ 1 / 13 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk13)
      have herr_le : C₂ / Real.log (lo k) ≤ 1 / 1000 := by
        calc C₂ / Real.log (lo k)
          _ ≤ C₂ / Real.log B := div_le_div_of_nonneg_left hC₂_pos.le (Real.log_pos (by linarith))
              (Real.log_le_log (by positivity) hlo_geB)
          _ ≤ 1 / 1000 := hB_mert
      have hsum_inv : ∑ p ∈ (Finset.Ioc ⌊lo k⌋₊ ⌊hi k⌋₊).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 13 + 1 / 1000 := by
        have := (abs_le.mp hm).2; linarith
      calc ∑ p ∈ (Finset.Ioc ⌊lo k⌋₊ ⌊hi k⌋₊).filter Nat.Prime, ((Ep N p).card : ℝ)
        _ ≤ ∑ p ∈ (Finset.Ioc ⌊lo k⌋₊ ⌊hi k⌋₊).filter Nat.Prime,
              2 * ((10001 / 20000 : ℝ) ^ (k - 1)) * (N : ℝ) * (1 / (p : ℝ)) :=
            Finset.sum_le_sum hper_p
        _ = 2 * ((10001 / 20000 : ℝ) ^ (k - 1)) * (N : ℝ) *
              ∑ p ∈ (Finset.Ioc ⌊lo k⌋₊ ⌊hi k⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * ((10001 / 20000 : ℝ) ^ (k - 1)) * (N : ℝ) * (1 / 13 + 1 / 1000) :=
            mul_le_mul_of_nonneg_left hsum_inv (by positivity)
        _ = 2 * ((10001 / 20000 : ℝ) ^ (k - 1)) * (1 / 13 + 1 / 1000) * N := by ring
  -- Sum over k ∈ Icc 13 (N + 13)
  have hgeom : ∑ k ∈ Finset.Icc 13 (N + 13), ((10001 / 20000 : ℝ) ^ (k - 1)) ≤
      (10001 / 20000 : ℝ) ^ 12 / (1 - 10001 / 20000 : ℝ) := by
    have hshift : ∑ k ∈ Finset.Icc 13 (N + 13), ((10001 / 20000 : ℝ) ^ (k - 1)) =
        (10001 / 20000 : ℝ) ^ 12 * ∑ j ∈ Finset.range (N + 1), (10001 / 20000 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (· - 13) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_coe, mem_Icc, mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [mem_coe, mem_Icc] at hk₁ hk₂; dsimp only at h; omega
      · intro j hj; simp only [mem_coe, mem_range] at hj
        exact ⟨j + 13, by simp only [mem_coe, mem_Icc]; omega, by dsimp only; omega⟩
      · intro k hk; simp only [mem_Icc] at hk; rw [← pow_add, show 12 + (k - 13) = k - 1 by omega]
    rw [hshift, geom_sum_eq (by norm_num)]
    have h1 : ((10001 / 20000 : ℝ) ^ (N + 1) - 1) / (10001 / 20000 - 1) ≤ 1 / (1 - 10001 / 20000) := by
      rw [show ((10001 / 20000 : ℝ) ^ (N + 1) - 1) / (10001 / 20000 - 1) =
          (1 - (10001 / 20000 : ℝ) ^ (N + 1)) / (1 - 10001 / 20000) by
            rw [← neg_div_neg_eq]; ring_nf]
      exact div_le_div_of_nonneg_right
        (by linarith [pow_nonneg (show (0 : ℝ) ≤ 10001 / 20000 by norm_num) (N + 1)]) (by norm_num)
    calc (10001 / 20000 : ℝ) ^ 12 * (((10001 / 20000 : ℝ) ^ (N + 1) - 1) / (10001 / 20000 - 1))
      _ ≤ (10001 / 20000 : ℝ) ^ 12 * (1 / (1 - 10001 / 20000)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (10001 / 20000 : ℝ) ^ 12 / (1 - 10001 / 20000) := by ring
  calc ∑ p ∈ (Finset.Ioc B ⌊(N : ℝ) ^ ((1 : ℝ) / 13)⌋₊).filter Nat.Prime, ((Ep N p).card : ℝ)
    _ ≤ ∑ p ∈ (Finset.Icc 13 (N + 13)).biUnion (fun k => (Finset.Ioc ⌊lo k⌋₊ ⌊hi k⌋₊).filter Nat.Prime),
          ((Ep N p).card : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
    _ ≤ ∑ k ∈ Finset.Icc 13 (N + 13),
          ∑ p ∈ (Finset.Ioc ⌊lo k⌋₊ ⌊hi k⌋₊).filter Nat.Prime, ((Ep N p).card : ℝ) :=
        sum_biUnion_le_of_nonneg (fun _ => by positivity)
    _ ≤ ∑ k ∈ Finset.Icc 13 (N + 13),
          2 * ((10001 / 20000 : ℝ) ^ (k - 1)) * (1 / 13 + 1 / 1000) * N :=
        Finset.sum_le_sum hterm
    _ = (2 * (1 / 13 + 1 / 1000) * N) *
          ∑ k ∈ Finset.Icc 13 (N + 13), ((10001 / 20000 : ℝ) ^ (k - 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (2 * (1 / 13 + 1 / 1000) * N) * ((10001 / 20000 : ℝ) ^ 12 / (1 - 10001 / 20000)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ (1 / 10000 : ℝ) * N := by
        have hconst : 2 * (1 / 13 + 1 / 1000 : ℝ) * ((10001 / 20000 : ℝ) ^ 12 / (1 - 10001 / 20000)) ≤
            1 / 10000 := by norm_num
        nlinarith

set_option maxHeartbeats 800000 in
theorem positive_lower_density :
    OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H2_R2_H1_R1.H1 := by
  obtain ⟨C₂, hC₂, hM2⟩ := mertens_second
  -- Choose B ≥ 10000 with C₂ / log B ≤ 1/1000
  set B := max 10000 (⌈Real.exp (1000 * C₂)⌉₊ + 1)
  have hB10000 : 10000 ≤ B := le_max_left _ _
  have hB1 : 1 ≤ B := by omega
  have hB_mert : C₂ / Real.log B ≤ 1 / 1000 := by
    have h1 : Real.exp (1000 * C₂) < B := by
      have hceil : Real.exp (1000 * C₂) ≤ ⌈Real.exp (1000 * C₂)⌉₊ := Nat.le_ceil _
      have h2 : (⌈Real.exp (1000 * C₂)⌉₊ + 1 : ℕ) ≤ B := le_max_right _ _
      have h3 : ((⌈Real.exp (1000 * C₂)⌉₊ : ℝ) + 1) ≤ B := by exact_mod_cast h2
      linarith
    have hlog : 1000 * C₂ < Real.log B := by
      calc 1000 * C₂ = Real.log (Real.exp (1000 * C₂)) := (Real.log_exp _).symm
        _ < Real.log B := Real.log_lt_log (Real.exp_pos _) h1
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  obtain ⟨M_small, hM_small⟩ := card_bad_small_le B
  -- Obtain thresholds for k = 2..12
  have hEp_all : ∀ k ∈ Finset.Icc 2 12,
      ∃ Mk : ℕ, ∀ N ≥ Mk,
        ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ))⌋₊ ⌊(N : ℝ) ^ ((1 : ℝ) / (k : ℕ))⌋₊).filter Nat.Prime,
          ((Ep N p).card : ℝ) ≤
        (((10001 / 20000 : ℝ) ^ (k - 1)) * Real.log (((k + 1 : ℕ) : ℝ) / k) + 1 / 50000) * N :=
    fun k hk => Ep_interval_eventually hB10000 (mem_Icc.mp hk).1 (1 / 50000) (by norm_num)
  choose Mk hMk using hEp_all
  set M_Ep := (Finset.Icc 2 12).sup' (by decide) fun k => if hk : k ∈ Finset.Icc 2 12 then Mk k hk else 0
  -- Obtain thresholds for the 6 overlap rectangles
  obtain ⟨Mr1, hMr1⟩ := rect_overlap_eventually (a := 335 / 1000) (b := 360 / 1000) (ε := 1 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Mr2, hMr2⟩ := rect_overlap_eventually (a := 360 / 1000) (b := 385 / 1000) (ε := 1 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Mr3, hMr3⟩ := rect_overlap_eventually (a := 385 / 1000) (b := 410 / 1000) (ε := 1 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Mr4, hMr4⟩ := rect_overlap_eventually (a := 410 / 1000) (b := 435 / 1000) (ε := 1 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Mr5, hMr5⟩ := rect_overlap_eventually (a := 435 / 1000) (b := 460 / 1000) (ε := 1 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Mr6, hMr6⟩ := rect_overlap_eventually (a := 460 / 1000) (b := 485 / 1000) (ε := 1 / 50000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- Threshold for Smooth lower bound, mid primes, and B ≤ N^(1/13) < N^0.335 < N^0.485 < N^(1/2)
  have hev_misc : ∀ᶠ N : ℕ in Filter.atTop,
      (B : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 13) ∧
      (1 : ℝ) / (N : ℝ) ≤ 1 / 10000 ∧
      |Real.log (Real.log (N : ℝ) / Real.log (Real.sqrt (2 * (N : ℝ)))) - Real.log 2| ≤ 1 / 10000 ∧
      C₂ / Real.log (Real.sqrt (2 * (N : ℝ))) ≤ 1 / 10000 ∧
      Real.log (Real.log (Real.sqrt (2 * (N : ℝ))) / Real.log ((N : ℝ) ^ ((1 : ℝ) / 2))) +
        C₂ / Real.log ((N : ℝ) ^ ((1 : ℝ) / 2)) ≤ 1 / 10000 := by
    have ht_log : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h_inv_log : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp ht_log
    have h1 : ∀ᶠ N : ℕ in Filter.atTop, (B : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 13) :=
      ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (B : ℝ)
    have h2 : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) / (N : ℝ) ≤ 1 / 10000 := by
      filter_upwards [Filter.eventually_ge_atTop 10000] with N hN
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hN)
    have hden : Filter.Tendsto (fun N : ℕ => Real.log (Real.sqrt (2 * (N : ℝ))) / Real.log (N : ℝ))
        Filter.atTop (nhds (1 / 2)) := by
      have ht : Filter.Tendsto (fun N : ℕ => (Real.log 2 / 2) * (Real.log (N : ℝ))⁻¹ + 1 / 2)
          Filter.atTop (nhds (1 / 2)) := by
        simpa using (h_inv_log.const_mul (Real.log 2 / 2)).add tendsto_const_nhds
      refine ht.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with N hN
      have hlp : Real.log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
      rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (by positivity)]
      field_simp [hlp]
    have h3 : ∀ᶠ N : ℕ in Filter.atTop,
        |Real.log (Real.log (N : ℝ) / Real.log (Real.sqrt (2 * (N : ℝ)))) - Real.log 2| ≤ 1 / 10000 := by
      have hinv : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) / Real.log (Real.sqrt (2 * (N : ℝ))))
          Filter.atTop (nhds 2) := by
        have h := hden.inv₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)
        have h2 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
        rw [h2] at h
        refine h.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 2] with N _
        exact inv_div _ _
      have hl := (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hinv
      filter_upwards [Metric.tendsto_nhds.mp hl (1 / 10000) (by norm_num)] with N hN
      simpa [Real.dist_eq] using le_of_lt hN
    have h4 : ∀ᶠ N : ℕ in Filter.atTop, C₂ / Real.log (Real.sqrt (2 * (N : ℝ))) ≤ 1 / 10000 := by
      have ht : Filter.Tendsto (fun N : ℕ => 2 * C₂ * (Real.log (N : ℝ))⁻¹) Filter.atTop (nhds 0) := by
        simpa using h_inv_log.const_mul (2 * C₂)
      filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000)),
        Filter.eventually_ge_atTop 2] with N hN hN2
      have hsq : Real.log (N : ℝ) / 2 ≤ Real.log (Real.sqrt (2 * (N : ℝ))) := by
        rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (by positivity)]
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
      have hlp : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      calc C₂ / Real.log (Real.sqrt (2 * (N : ℝ)))
        _ ≤ C₂ / (Real.log (N : ℝ) / 2) := div_le_div_of_nonneg_left hC₂.le (by linarith) hsq
        _ = 2 * C₂ * (Real.log (N : ℝ))⁻¹ := by ring
        _ ≤ 1 / 10000 := hN.le
    have h5 : ∀ᶠ N : ℕ in Filter.atTop,
        Real.log (Real.log (Real.sqrt (2 * (N : ℝ))) / Real.log ((N : ℝ) ^ ((1 : ℝ) / 2))) +
          C₂ / Real.log ((N : ℝ) ^ ((1 : ℝ) / 2)) ≤ 1 / 10000 := by
      have hratio : Filter.Tendsto
          (fun N : ℕ => Real.log (Real.sqrt (2 * (N : ℝ))) / Real.log ((N : ℝ) ^ ((1 : ℝ) / 2)))
          Filter.atTop (nhds 1) := by
        have h := hden.const_mul 2
        have h1 : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
        rw [h1] at h
        refine h.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 2] with N hN
        rw [Real.log_rpow (by positivity)]
        ring
      have hl1 : Filter.Tendsto
          (fun N : ℕ => Real.log (Real.log (Real.sqrt (2 * (N : ℝ))) / Real.log ((N : ℝ) ^ ((1 : ℝ) / 2))))
          Filter.atTop (nhds 0) := by
        have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hratio
        rw [Real.log_one] at h
        exact h
      have hl2 : Filter.Tendsto (fun N : ℕ => C₂ / Real.log ((N : ℝ) ^ ((1 : ℝ) / 2)))
          Filter.atTop (nhds 0) := by
        have ht : Filter.Tendsto (fun N : ℕ => 2 * C₂ * (Real.log (N : ℝ))⁻¹) Filter.atTop (nhds 0) := by
          simpa using h_inv_log.const_mul (2 * C₂)
        refine ht.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 2] with N hN
        rw [Real.log_rpow (by positivity)]; ring
      have hsum := hl1.add hl2
      rw [add_zero] at hsum
      filter_upwards [hsum.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10000))] with N hN
      exact le_of_lt hN
    filter_upwards [h1, h2, h3, h4, h5] with N c1 c2 c3 c4 c5
    exact ⟨c1, c2, c3, c4, c5⟩
  rw [Filter.eventually_atTop] at hev_misc
  obtain ⟨M_misc, hM_misc⟩ := hev_misc
  set M_all := max (max (max M_small M_Ep) (max (max Mr1 Mr2) (max Mr3 Mr4)))
    (max (max Mr5 Mr6) (max M_misc 10000))
  refine ⟨2000, by norm_num, M_all, ?_⟩
  intro N hN
  have hN_small : M_small ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN_Ep : M_Ep ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hN_r1 : Mr1 ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))) hN
  have hN_r2 : Mr2 ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))) hN
  have hN_r3 : Mr3 ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))) hN
  have hN_r4 : Mr4 ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_left _ _))) hN
  have hN_r5 : Mr5 ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hN
  have hN_r6 : Mr6 ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hN
  have hN_misc : M_misc ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hN
  have hN10000 : 10000 ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hN
  obtain ⟨hB_le13, hinvN, hlog_sqrt_diff, hC2_sqrt, hmid_mert⟩ := hM_misc N hN_misc
  -- Define Good set and bad sets
  set Good := (Finset.range N).filter fun n => n ∣ n.centralBinom
  set BadSmall := (Finset.Ico 1 N).filter fun n =>
    ∃ p ∈ n.primeFactors, p ≤ B ∧ padicValNat p n.centralBinom < padicValNat p n
  set BadSq := (Finset.Ico 1 N).filter fun n =>
    ∃ p ∈ n.primeFactors, B < p ∧ 2 ≤ padicValNat p n
  set MidPrimes := (Finset.Ioc ⌊(N : ℝ) ^ ((1 : ℝ) / 2)⌋₊ ⌊Real.sqrt (2 * (N : ℝ))⌋₊).filter Nat.Prime
  set MainPrimes := (Finset.Ioc B ⌊(N : ℝ) ^ ((1 : ℝ) / 2)⌋₊).filter Nat.Prime
  -- Every n ∈ Smooth N \ Good is in BadSmall ∪ BadSq ∪ (MidPrimes.biUnion Ep) ∪ (MainPrimes.biUnion (Ep ∩ Smooth))
  have hcover_bad : Smooth N \ Good ⊆
      BadSmall ∪ BadSq ∪ (MidPrimes.biUnion (Ep N)) ∪
      (MainPrimes.biUnion fun p => Ep N p ∩ Smooth N) := by
    intro n hn
    simp only [mem_sdiff] at hn
    have hn_Ico : n ∈ Finset.Ico 1 N := (mem_filter.mp hn.1).1
    have hn_sm := (mem_filter.mp hn.1).2
    have hn_pos : 0 < n := (mem_Ico.mp hn_Ico).1
    have hndvd : ¬ n ∣ n.centralBinom := fun h =>
      hn.2 (mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp hn_Ico).2, h⟩)
    have hex : ∃ p ∈ n.primeFactors, padicValNat p n.centralBinom < padicValNat p n := by
      by_contra hall
      push Not at hall
      exact hndvd (dvd_centralBinom_of_forall_padic hn_pos hall)
    obtain ⟨p, hp_mem, hlt⟩ := hex
    have hpp := Nat.prime_of_mem_primeFactors hp_mem
    have : Fact p.Prime := ⟨hpp⟩
    by_cases hpB : p ≤ B
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn_Ico, p, hp_mem, hpB, hlt⟩)))
    · push Not at hpB
      by_cases h2 : 2 ≤ padicValNat p n
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hn_Ico, p, hp_mem, hpB, h2⟩)))
      · push Not at h2
        have hp_val1 : padicValNat p n = 1 := by
          have h1 : 1 ≤ padicValNat p n := by
            have := (padicValNat_dvd_iff_le hn_pos.ne').mp (by simpa using Nat.dvd_of_mem_primeFactors hp_mem : p ^ 1 ∣ n)
            exact this
          omega
        have hval0 : padicValNat p n.centralBinom = 0 := by omega
        have hnd_cb : ¬ p ∣ n.centralBinom := fun hd => by
          have := (padicValNat_dvd_iff_le (Nat.centralBinom_pos n).ne').mp (by simpa using hd : p ^ 1 ∣ n.centralBinom)
          omega
        have hn_Ep : n ∈ Ep N p := mem_filter.mpr ⟨hn_Ico, Nat.dvd_of_mem_primeFactors hp_mem, hnd_cb⟩
        have hp_le_sq : p ≤ ⌊Real.sqrt (2 * (N : ℝ))⌋₊ := Nat.le_floor (hn_sm p hp_mem)
        by_cases hp_half : p ≤ ⌊(N : ℝ) ^ ((1 : ℝ) / 2)⌋₊
        · exact mem_union_right _ (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpB, hp_half⟩, hpp⟩,
            mem_inter.mpr ⟨hn_Ep, hn.1⟩⟩)
        · push Not at hp_half
          exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨p,
            mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp_half, hp_le_sq⟩, hpp⟩, hn_Ep⟩))
  have hGood_lb : ((Smooth N).card : ℝ) -
      (BadSmall.card : ℝ) - (BadSq.card : ℝ) -
      (∑ p ∈ MidPrimes, ((Ep N p).card : ℝ)) -
      (∑ p ∈ MainPrimes, ((Ep N p).card : ℝ)) +
      (∑ p ∈ MainPrimes, ((Ep N p \ Smooth N).card : ℝ)) ≤ (Good.card : ℝ) := by
    have h1 : (Smooth N).card ≤ Good.card + (Smooth N \ Good).card := by
      have := Finset.card_sdiff_add_card_inter (Smooth N) Good
      have hle : (Smooth N ∩ Good).card ≤ Good.card := Finset.card_le_card Finset.inter_subset_right
      omega
    have h2 : (Smooth N \ Good).card ≤
        BadSmall.card + BadSq.card +
        (∑ p ∈ MidPrimes, (Ep N p).card) +
        (∑ p ∈ MainPrimes, (Ep N p ∩ Smooth N).card) := by
      calc (Smooth N \ Good).card
        _ ≤ (BadSmall ∪ BadSq ∪ MidPrimes.biUnion (Ep N) ∪
              MainPrimes.biUnion (fun p => Ep N p ∩ Smooth N)).card := Finset.card_le_card hcover_bad
        _ ≤ (BadSmall ∪ BadSq ∪ MidPrimes.biUnion (Ep N)).card +
              (MainPrimes.biUnion (fun p => Ep N p ∩ Smooth N)).card := Finset.card_union_le _ _
        _ ≤ (BadSmall ∪ BadSq).card + (MidPrimes.biUnion (Ep N)).card +
              (MainPrimes.biUnion (fun p => Ep N p ∩ Smooth N)).card := by
            linarith [Finset.card_union_le (BadSmall ∪ BadSq) (MidPrimes.biUnion (Ep N))]
        _ ≤ BadSmall.card + BadSq.card + (∑ p ∈ MidPrimes, (Ep N p).card) +
              (∑ p ∈ MainPrimes, (Ep N p ∩ Smooth N).card) := by
            linarith [Finset.card_union_le BadSmall BadSq,
              Finset.card_biUnion_le (s := MidPrimes) (t := Ep N),
              Finset.card_biUnion_le (s := MainPrimes) (t := fun p => Ep N p ∩ Smooth N)]
    have hsplit_Ep : ∀ p ∈ MainPrimes,
        ((Ep N p ∩ Smooth N).card : ℝ) = ((Ep N p).card : ℝ) - ((Ep N p \ Smooth N).card : ℝ) := by
      intro p _
      have := Finset.card_sdiff_add_card_inter (Ep N p) (Smooth N)
      have hcast : ((Ep N p \ Smooth N).card : ℝ) + ((Ep N p ∩ Smooth N).card : ℝ) = ((Ep N p).card : ℝ) := by
        exact_mod_cast this
      linarith
    have hsum_inter : ∑ p ∈ MainPrimes, ((Ep N p ∩ Smooth N).card : ℝ) =
        (∑ p ∈ MainPrimes, ((Ep N p).card : ℝ)) -
        (∑ p ∈ MainPrimes, ((Ep N p \ Smooth N).card : ℝ)) := by
      rw [Finset.sum_congr rfl hsplit_Ep, Finset.sum_sub_distrib]
    have h1' : ((Smooth N).card : ℝ) ≤ (Good.card : ℝ) + ((Smooth N \ Good).card : ℝ) := by exact_mod_cast h1
    have h2' : ((Smooth N \ Good).card : ℝ) ≤
        (BadSmall.card : ℝ) + (BadSq.card : ℝ) +
        (∑ p ∈ MidPrimes, ((Ep N p).card : ℝ)) +
        (∑ p ∈ MainPrimes, ((Ep N p ∩ Smooth N).card : ℝ)) := by exact_mod_cast h2
    linarith
  -- 1. Lower bound on Smooth N
  have hSmooth_lb : (1 - Real.log 2 - 3 / 10000) * N ≤ ((Smooth N).card : ℝ) := by
    set BigP := (Finset.Ioc ⌊Real.sqrt (2 * (N : ℝ))⌋₊ N).filter Nat.Prime
    have hcomp : Finset.Ico 1 N \ Smooth N ⊆ BigP.biUnion fun q => (Finset.Ico 1 N).filter (q ∣ ·) := by
      intro n hn
      simp only [mem_sdiff, Smooth, mem_filter, not_and, not_forall, not_le] at hn
      obtain ⟨q, hq_mem, hq_gt⟩ := hn.2 hn.1
      have hqp := Nat.prime_of_mem_primeFactors hq_mem
      have hq_leN : q ≤ N := le_trans (Nat.le_of_dvd (mem_Ico.mp hn.1).1 (Nat.dvd_of_mem_primeFactors hq_mem))
        (le_of_lt (mem_Ico.mp hn.1).2)
      exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (Real.sqrt_nonneg _)).mpr hq_gt, hq_leN⟩, hqp⟩,
        mem_filter.mpr ⟨hn.1, Nat.dvd_of_mem_primeFactors hq_mem⟩⟩
    have hcard_sdiff : ((Finset.Ico 1 N \ Smooth N).card : ℝ) ≤
        (N : ℝ) * ∑ q ∈ BigP, (1 : ℝ) / q := by
      calc ((Finset.Ico 1 N \ Smooth N).card : ℝ)
        _ ≤ ((BigP.biUnion fun q => (Finset.Ico 1 N).filter (q ∣ ·)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hcomp
        _ ≤ ∑ q ∈ BigP, (((Finset.Ico 1 N).filter (q ∣ ·)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ q ∈ BigP, (N : ℝ) * ((1 : ℝ) / q) := by
            apply Finset.sum_le_sum; intro q hq
            have hqp := (mem_filter.mp hq).2
            have h1 := card_dvd_Ico_le N q hqp.pos
            have h2 : (((Finset.Ico 1 N).filter (q ∣ ·)).card : ℝ) ≤ (N : ℝ) / q :=
              (Nat.cast_le.mpr h1).trans (by exact_mod_cast Nat.cast_div_le (m := N) (n := q) (α := ℝ))
            linarith [show (N : ℝ) * (1 / (q : ℝ)) = (N : ℝ) / q by ring]
        _ = (N : ℝ) * ∑ q ∈ BigP, (1 : ℝ) / q := by rw [← Finset.mul_sum]
    have hsq2 : (2 : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; exact_mod_cast (by omega : 4 ≤ 2 * N)
    have hsq_le : Real.sqrt (2 * (N : ℝ)) ≤ N := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [show (2 : ℝ) ≤ N by exact_mod_cast (by omega : 2 ≤ N)]
    have hm := hM2 hsq2 hsq_le
    rw [Nat.floor_natCast] at hm
    have hBigP_le : ∑ q ∈ BigP, (1 : ℝ) / q ≤ Real.log 2 + 2 / 10000 := by
      have h1 := (abs_le.mp hm).2
      have h2 := (abs_le.mp hlog_sqrt_diff).2
      linarith
    have hIco_eq : ((Smooth N).card : ℝ) + ((Finset.Ico 1 N \ Smooth N).card : ℝ) = (N : ℝ) - 1 := by
      have hsub : Smooth N ⊆ Finset.Ico 1 N := Finset.filter_subset _ _
      have := Finset.card_sdiff_add_card_eq_card hsub
      have hcast : ((Finset.Ico 1 N \ Smooth N).card : ℝ) + ((Smooth N).card : ℝ) = ((Finset.Ico 1 N).card : ℝ) := by
        exact_mod_cast this
      rw [Nat.card_Ico, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hcast
      linarith
    have h1_le : (1 : ℝ) ≤ (1 / 10000 : ℝ) * N := by
      have := mul_le_mul_of_nonneg_right hinvN (show (0 : ℝ) ≤ N by positivity)
      have hl : (1 : ℝ) / (N : ℝ) * (N : ℝ) = 1 := by field_simp [show (N : ℝ) ≠ 0 by positivity]
      linarith
    nlinarith
  -- 2. BadSmall ≤ 1/10000 * N
  have hSmall_ub : (BadSmall.card : ℝ) ≤ (1 / 10000 : ℝ) * N := hM_small N hN_small
  -- 3. BadSq ≤ 1/10000 * N
  have hSq_ub : (BadSq.card : ℝ) ≤ (1 / 10000 : ℝ) * N := by
    calc (BadSq.card : ℝ) ≤ (N : ℝ) / B := card_bad_sq_le B N hB1
      _ ≤ (N : ℝ) / 10000 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hB10000)
      _ = (1 / 10000 : ℝ) * N := by ring
  -- 4. MidPrimes ≤ 1/10000 * N
  have hMid_ub : ∑ p ∈ MidPrimes, ((Ep N p).card : ℝ) ≤ (1 / 10000 : ℝ) * N := by
    have h1 : ∑ p ∈ MidPrimes, ((Ep N p).card : ℝ) ≤ (N : ℝ) * ∑ p ∈ MidPrimes, (1 : ℝ) / p := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro p hp
      have hpp := (mem_filter.mp hp).2
      have hsub : Ep N p ⊆ (Finset.Ico 1 N).filter (p ∣ ·) := fun n hn =>
        mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩
      have hc := le_trans (Finset.card_le_card hsub) (card_dvd_Ico_le N p hpp.pos)
      have hc' : ((Ep N p).card : ℝ) ≤ (N : ℝ) / p :=
        (Nat.cast_le.mpr hc).trans (by exact_mod_cast Nat.cast_div_le (m := N) (n := p) (α := ℝ))
      linarith [show (N : ℝ) * (1 / (p : ℝ)) = (N : ℝ) / p by ring]
    have ha2 : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) (by positivity)]
      exact_mod_cast (by omega : 4 ≤ N)
    have hab : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ Real.sqrt (2 * (N : ℝ)) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt (by linarith)
    have hm := hM2 ha2 hab
    have hsum_le : ∑ p ∈ MidPrimes, (1 : ℝ) / p ≤ 1 / 10000 := by
      have := (abs_le.mp hm).2; linarith
    exact le_trans h1 (by nlinarith)
  -- 5. MainPrimes upper bound = (tail k ≥ 13) + (k = 2..12)
  have hMain_ub : ∑ p ∈ MainPrimes, ((Ep N p).card : ℝ) ≤
      ((∑ k ∈ Finset.Icc 2 12, ((10001 / 20000 : ℝ) ^ (k - 1)) * Real.log (((k + 1 : ℕ) : ℝ) / k)) +
        11 / 50000 + 1 / 10000) * N := by
    have hcover_main : MainPrimes ⊆
        ((Finset.Ioc B ⌊(N : ℝ) ^ ((1 : ℝ) / 13)⌋₊).filter Nat.Prime) ∪
        ((Finset.Icc 2 12).biUnion fun k =>
          (Finset.Ioc ⌊(N : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ))⌋₊ ⌊(N : ℝ) ^ ((1 : ℝ) / (k : ℕ))⌋₊).filter Nat.Prime) := by
      intro p hp
      simp only [MainPrimes, mem_filter, mem_Ioc] at hp
      by_cases h13 : p ≤ ⌊(N : ℝ) ^ ((1 : ℝ) / 13)⌋₊
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.1.1, h13⟩, hp.2⟩)
      · push Not at h13
        -- Find smallest k ∈ Icc 2 12 with p ≤ ⌊N^(1/k)⌋₊
        have hex : ∃ k ∈ Finset.Icc 2 12, p ≤ ⌊(N : ℝ) ^ ((1 : ℝ) / (k : ℕ))⌋₊ :=
          ⟨2, by decide, by simpa using hp.1.2⟩
        let S := (Finset.Icc 2 12).filter fun k => p ≤ ⌊(N : ℝ) ^ ((1 : ℝ) / (k : ℕ))⌋₊
        have hSne : S.Nonempty := by obtain ⟨k, hk1, hk2⟩ := hex; exact ⟨k, mem_filter.mpr ⟨hk1, hk2⟩⟩
        set k := S.max' hSne
        have hk_mem : k ∈ S := Finset.max'_mem S hSne
        have hk_Icc : k ∈ Finset.Icc 2 12 := (mem_filter.mp hk_mem).1
        have hk_hi : p ≤ ⌊(N : ℝ) ^ ((1 : ℝ) / (k : ℕ))⌋₊ := (mem_filter.mp hk_mem).2
        have hk_lo : ⌊(N : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ))⌋₊ < p := by
          by_cases hk12 : k = 12
          · rw [hk12]; norm_num; exact h13
          · have hk1_Icc : k + 1 ∈ Finset.Icc 2 12 := by
              rw [mem_Icc] at hk_Icc ⊢; omega
            by_contra hle
            push Not at hle
            have hmem1 : k + 1 ∈ S := mem_filter.mpr ⟨hk1_Icc, hle⟩
            have hle_max := Finset.le_max' S (k + 1) hmem1
            omega
        exact mem_union_right _ (mem_biUnion.mpr ⟨k, hk_Icc,
          mem_filter.mpr ⟨mem_Ioc.mpr ⟨hk_lo, hk_hi⟩, hp.2⟩⟩)
    have htail := tail_Ep_bound hB10000 hC₂ hB_mert hM2 hB_le13
    have hmid12 : ∑ k ∈ Finset.Icc 2 12,
          ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ))⌋₊ ⌊(N : ℝ) ^ ((1 : ℝ) / (k : ℕ))⌋₊).filter Nat.Prime,
            ((Ep N p).card : ℝ) ≤
        ((∑ k ∈ Finset.Icc 2 12, ((10001 / 20000 : ℝ) ^ (k - 1)) * Real.log (((k + 1 : ℕ) : ℝ) / k)) +
          11 / 50000) * N := by
      have h1 : ∀ k ∈ Finset.Icc 2 12,
          ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ))⌋₊ ⌊(N : ℝ) ^ ((1 : ℝ) / (k : ℕ))⌋₊).filter Nat.Prime,
            ((Ep N p).card : ℝ) ≤
          (((10001 / 20000 : ℝ) ^ (k - 1)) * Real.log (((k + 1 : ℕ) : ℝ) / k) + 1 / 50000) * N := by
        intro k hk
        have hMk_le : Mk k hk ≤ M_Ep := by
          have h := Finset.le_sup' (f := fun j => if hj : j ∈ Finset.Icc 2 12 then Mk j hj else 0) hk
          simp only [hk, ↓reduceDIte] at h
          exact h
        exact hMk k hk N (le_trans hMk_le hN_Ep)
      calc _ ≤ ∑ k ∈ Finset.Icc 2 12,
            (((10001 / 20000 : ℝ) ^ (k - 1)) * Real.log (((k + 1 : ℕ) : ℝ) / k) + 1 / 50000) * N :=
          Finset.sum_le_sum h1
        _ = (∑ k ∈ Finset.Icc 2 12,
            (((10001 / 20000 : ℝ) ^ (k - 1)) * Real.log (((k + 1 : ℕ) : ℝ) / k) + 1 / 50000)) * N := by
          rw [← Finset.sum_mul]
        _ = ((∑ k ∈ Finset.Icc 2 12, ((10001 / 20000 : ℝ) ^ (k - 1)) * Real.log (((k + 1 : ℕ) : ℝ) / k)) +
            11 / 50000) * N := by
          rw [Finset.sum_add_distrib, Finset.sum_const]
          have hcard : (Finset.Icc 2 12).card = 11 := by decide
          rw [hcard, nsmul_eq_mul]; ring
    have hsum_main := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => ((Ep N p).card : ℝ)) hcover_main (fun _ _ _ => by positivity)
    have hunion := sum_union_le_of_nonneg
      (s₁ := (Finset.Ioc B ⌊(N : ℝ) ^ ((1 : ℝ) / 13)⌋₊).filter Nat.Prime)
      (s₂ := (Finset.Icc 2 12).biUnion fun k =>
        (Finset.Ioc ⌊(N : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ))⌋₊ ⌊(N : ℝ) ^ ((1 : ℝ) / (k : ℕ))⌋₊).filter Nat.Prime)
      (f := fun p : ℕ => ((Ep N p).card : ℝ)) (fun _ _ => by positivity)
    have hbiU := sum_biUnion_le_of_nonneg (s := Finset.Icc 2 12)
      (t := fun k => (Finset.Ioc ⌊(N : ℝ) ^ ((1 : ℝ) / (k + 1 : ℕ))⌋₊ ⌊(N : ℝ) ^ ((1 : ℝ) / (k : ℕ))⌋₊).filter Nat.Prime)
      (f := fun p : ℕ => ((Ep N p).card : ℝ)) (fun _ => by positivity)
    linarith
  -- 6. Overlap lower bound from 6 disjoint subintervals inside MainPrimes
  have hOv_lb :
      ((1 / 3 : ℝ) * (
        Real.log (2 - 2 * (360 / 1000 : ℝ)) * Real.log ((360 / 1000 : ℝ) / (335 / 1000)) +
        Real.log (2 - 2 * (385 / 1000 : ℝ)) * Real.log ((385 / 1000 : ℝ) / (360 / 1000)) +
        Real.log (2 - 2 * (410 / 1000 : ℝ)) * Real.log ((410 / 1000 : ℝ) / (385 / 1000)) +
        Real.log (2 - 2 * (435 / 1000 : ℝ)) * Real.log ((435 / 1000 : ℝ) / (410 / 1000)) +
        Real.log (2 - 2 * (460 / 1000 : ℝ)) * Real.log ((460 / 1000 : ℝ) / (435 / 1000)) +
        Real.log (2 - 2 * (485 / 1000 : ℝ)) * Real.log ((485 / 1000 : ℝ) / (460 / 1000))) -
      6 / 50000) * N ≤ ∑ p ∈ MainPrimes, ((Ep N p \ Smooth N).card : ℝ) := by
    let P_r : ℝ → ℝ → Finset ℕ := fun u v => (Finset.Ioc ⌊(N : ℝ) ^ u⌋₊ ⌊(N : ℝ) ^ v⌋₊).filter Nat.Prime
    have hB_le_335 : B ≤ ⌊(N : ℝ) ^ (335 / 1000 : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      exact le_trans hB_le13 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num))
    have h485_le_half : ⌊(N : ℝ) ^ (485 / 1000 : ℝ)⌋₊ ≤ ⌊(N : ℝ) ^ ((1 : ℝ) / 2)⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num))
    have hmono : ∀ u v : ℝ, u ≤ v → ⌊(N : ℝ) ^ u⌋₊ ≤ ⌊(N : ℝ) ^ v⌋₊ := fun u v huv =>
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) huv)
    have hsum_split : ∀ (a b c : ℝ), a ≤ b → b ≤ c →
        (∑ p ∈ P_r a b, ((Ep N p \ Smooth N).card : ℝ)) +
        (∑ p ∈ P_r b c, ((Ep N p \ Smooth N).card : ℝ)) =
        ∑ p ∈ P_r a c, ((Ep N p \ Smooth N).card : ℝ) := by
      intro a b c hab hbc
      have hdisj : Disjoint (P_r a b) (P_r b c) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have := (mem_Ioc.mp (mem_filter.mp h1).1).2
        have := (mem_Ioc.mp (mem_filter.mp h2).1).1
        omega
      have hunion : P_r a b ∪ P_r b c = P_r a c := by
        ext p; simp only [P_r, mem_union, mem_filter, mem_Ioc]
        have h1 := hmono a b hab; have h2 := hmono b c hbc
        constructor
        · rintro (⟨⟨h1', h2'⟩, hp⟩ | ⟨⟨h1', h2'⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
        · rintro ⟨⟨h1', h2'⟩, hp⟩
          by_cases hpb : p ≤ ⌊(N : ℝ) ^ b⌋₊
          · left; exact ⟨⟨h1', hpb⟩, hp⟩
          · right; exact ⟨⟨by omega, h2'⟩, hp⟩
      rw [← Finset.sum_union hdisj, hunion]
    have hsub : P_r (335 / 1000) (485 / 1000) ⊆ MainPrimes := by
      intro p hp; simp only [P_r, MainPrimes, mem_filter, mem_Ioc] at hp ⊢
      exact ⟨⟨by omega, by omega⟩, hp.2⟩
    have hle_main := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => ((Ep N p \ Smooth N).card : ℝ)) hsub (fun _ _ _ => by positivity)
    have h6eq :
        (∑ p ∈ P_r (335 / 1000) (360 / 1000), ((Ep N p \ Smooth N).card : ℝ)) +
        (∑ p ∈ P_r (360 / 1000) (385 / 1000), ((Ep N p \ Smooth N).card : ℝ)) +
        (∑ p ∈ P_r (385 / 1000) (410 / 1000), ((Ep N p \ Smooth N).card : ℝ)) +
        (∑ p ∈ P_r (410 / 1000) (435 / 1000), ((Ep N p \ Smooth N).card : ℝ)) +
        (∑ p ∈ P_r (435 / 1000) (460 / 1000), ((Ep N p \ Smooth N).card : ℝ)) +
        (∑ p ∈ P_r (460 / 1000) (485 / 1000), ((Ep N p \ Smooth N).card : ℝ)) =
        ∑ p ∈ P_r (335 / 1000) (485 / 1000), ((Ep N p \ Smooth N).card : ℝ) := by
      rw [hsum_split (335/1000) (360/1000) (385/1000) (by norm_num) (by norm_num)]
      rw [hsum_split (335/1000) (385/1000) (410/1000) (by norm_num) (by norm_num)]
      rw [hsum_split (335/1000) (410/1000) (435/1000) (by norm_num) (by norm_num)]
      rw [hsum_split (335/1000) (435/1000) (460/1000) (by norm_num) (by norm_num)]
      rw [hsum_split (335/1000) (460/1000) (485/1000) (by norm_num) (by norm_num)]
    have hr1 := hMr1 N hN_r1
    have hr2 := hMr2 N hN_r2
    have hr3 := hMr3 N hN_r3
    have hr4 := hMr4 N hN_r4
    have hr5 := hMr5 N hN_r5
    have hr6 := hMr6 N hN_r6
    linarith only [hle_main, h6eq, hr1, hr2, hr3, hr4, hr5, hr6]
  -- Combine all bounds with numeric_main_inequality!
  have hnum := numeric_main_inequality
  dsimp only at hnum
  have hGood_final : (1 / 2000 : ℝ) * N ≤ (Good.card : ℝ) := by
    have hcoeff : (1 / 2000 : ℝ) ≤
        (1 - Real.log 2 - 3 / 10000) - 1 / 10000 - 1 / 10000 - 1 / 10000 -
        ((∑ k ∈ Finset.Icc 2 12, ((10001 / 20000 : ℝ) ^ (k - 1)) * Real.log (((k + 1 : ℕ) : ℝ) / k)) +
          11 / 50000 + 1 / 10000) +
        ((1 / 3 : ℝ) * (
          Real.log (2 - 2 * (360 / 1000 : ℝ)) * Real.log ((360 / 1000 : ℝ) / (335 / 1000)) +
          Real.log (2 - 2 * (385 / 1000 : ℝ)) * Real.log ((385 / 1000 : ℝ) / (360 / 1000)) +
          Real.log (2 - 2 * (410 / 1000 : ℝ)) * Real.log ((410 / 1000 : ℝ) / (385 / 1000)) +
          Real.log (2 - 2 * (435 / 1000 : ℝ)) * Real.log ((435 / 1000 : ℝ) / (410 / 1000)) +
          Real.log (2 - 2 * (460 / 1000 : ℝ)) * Real.log ((460 / 1000 : ℝ) / (435 / 1000)) +
          Real.log (2 - 2 * (485 / 1000 : ℝ)) * Real.log ((485 / 1000 : ℝ) / (460 / 1000))) -
        6 / 50000) := by linarith only [hnum]
    have hmul := mul_le_mul_of_nonneg_right hcoeff (show (0 : ℝ) ≤ N by positivity)
    linarith only [hGood_lb, hSmooth_lb, hSmall_ub, hSq_ub, hMid_ub, hMain_ub, hOv_lb, hmul]
  have hnat : (N : ℝ) ≤ (2000 : ℝ) * (Good.card : ℝ) := by linarith only [hGood_final]
  exact_mod_cast hnat

end Erdos396H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H2_R2_H1_R1.H1 :=
  Erdos396H1.positive_lower_density
