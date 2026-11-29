import OMAStatements.S_oeis_a360425

-- Problem: oeis-a360425
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a360425.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A360425

open Filter OMA.S_oeis_a360425

def upperConstant : ℕ := (16 ^ 8) ^ 256

private theorem power_aux (e : ℕ) : (e + 16)^8 ≤ 16^8 * 2^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    calc
      (e + 1 + 16)^8 ≤ 2 * (e + 16)^8 := by ring_nf; omega
      _ ≤ 2 * (16^8 * 2^e) := Nat.mul_le_mul_left 2 ih
      _ = 16^8 * 2^(e+1) := by ring

private theorem exponent_bound (p e : ℕ) (hp : 2 ≤ p) :
    (e+1)^8 ≤ (if p < 256 then 16^8 else 1) * p^e := by
  by_cases h : p < 256
  · rw [if_pos h]
    calc
      (e+1)^8 ≤ (e+16)^8 := by gcongr; omega
      _ ≤ 16^8 * 2^e := power_aux e
      _ ≤ 16^8 * p^e := by gcongr
  · rw [if_neg h, one_mul]
    calc
      (e+1)^8 ≤ (2^e)^8 := by gcongr; exact Nat.lt_two_pow_self
      _ = (2^8)^e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ p^e := by gcongr; omega

private theorem divisors_bound {m : ℕ} (hm : 0 < m) :
    m.divisors.card ^ 8 ≤ upperConstant * m := by
  classical
  let s := m.primeFactors.filter (· < 256)
  have hc : s.card ≤ 256 := by
    calc
      s.card ≤ (Finset.range 256).card := Finset.card_le_card (by
        intro x hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
      _ = 256 := Finset.card_range _
  have hc' : (16^8 : ℕ)^s.card ≤ (16^8)^256 := by gcongr; norm_num
  rw [Nat.card_divisors hm.ne', ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ m.primeFactors, ((if p < 256 then 16^8 else 1) * p^(m.factorization p)) := by
      apply Finset.prod_le_prod'
      intro p hp
      exact exponent_bound _ _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ = (16^8)^s.card * m := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hm.ne', ← Finset.prod_filter]
      simp [s]
    _ ≤ upperConstant * m := Nat.mul_le_mul_right _ hc'

private theorem pillai_divisors {m : ℕ} (hm : 0 < m) :
    pillai m ≤ m.divisors.card * m := by
  classical
  have hI : Finset.Icc 1 m = Finset.Ioc 0 m := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [pillai, hI]
  calc
    _ ≤ ∑ k ∈ Finset.Ioc 0 m, ∑ d ∈ m.divisors, (if d ∣ k then d else 0) := by
      apply Finset.sum_le_sum
      intro k hk
      have hd : k.gcd m ∈ m.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hm.ne'⟩
      calc
        k.gcd m = (if k.gcd m ∣ k then k.gcd m else 0) := (if_pos (Nat.gcd_dvd_left _ _)).symm
        _ ≤ _ := Finset.single_le_sum (f := fun d : ℕ => if d ∣ k then d else 0)
          (fun d _ => Nat.zero_le _) hd
    _ = ∑ d ∈ m.divisors, ∑ k ∈ Finset.Ioc 0 m, (if d ∣ k then d else 0) := Finset.sum_comm
    _ ≤ ∑ _d ∈ m.divisors, m := by
      apply Finset.sum_le_sum
      intro d hd
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
      exact Nat.div_mul_le_self _ _
    _ = _ := by simp

theorem upper {m : ℕ} (hm : 0 < m) : (pillai m)^8 ≤ upperConstant * m^9 := by
  calc
    _ ≤ (m.divisors.card * m)^8 := by gcongr; exact pillai_divisors hm
    _ = m.divisors.card ^ 8 * m ^ 8 := mul_pow _ _ _
    _ ≤ (upperConstant * m) * m^8 := Nat.mul_le_mul_right _ (divisors_bound hm)
    _ = upperConstant * m^9 := by ring

theorem pillai_pos {m : ℕ} (hm : 0 < m) : 0 < pillai m := by
  have hs : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hm, le_rfl⟩
  have h := Finset.single_le_sum (f := fun k => k.gcd m)
    (fun k (_ : k ∈ Finset.Icc 1 m) => Nat.zero_le _) hs
  exact hm.trans_le (by simpa [pillai] using h)

private theorem pillai_range (m : ℕ) :
    pillai m = ∑ k ∈ Finset.range m, Nat.gcd m (1+k) := by
  have hI : Finset.Icc 1 m = Finset.Ico 1 (m+1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  simp [pillai, hI, Finset.sum_Ico_eq_sum_range, Nat.gcd_comm m]

theorem pillai_double (m : ℕ) : 2 * pillai m ≤ pillai (2*m) := by
  simp only [pillai_range]
  calc
    _ = ∑ k ∈ Finset.range (m+m), Nat.gcd m (1+k) := by
      rw [Finset.sum_range_add, two_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      symm
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Nat.periodic_gcd m (1+k)
    _ ≤ _ := by
      rw [two_mul]
      apply Finset.sum_le_sum
      intro k hk
      apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega))
      exact Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left m (1+k)) (dvd_add dvd_rfl dvd_rfl))
        (Nat.gcd_dvd_right m (1+k))

theorem recordStep {n : ℕ} (hp : 0 < a n) (hp3 : 0 < a (n+3))
    (hgap : 2*a n < a (n+4)) : 2*pillai (a n) ≤ pillai (a (n+3)) := by
  classical
  let x := 2 * a n
  have hx : 0 < x := by dsimp [x]; omega
  have hex : ∃ j : ℕ, 0 < j ∧ pillai x ≤ pillai j := ⟨x, hx, le_rfl⟩
  let j := Nat.find hex
  have hj : 0 < j ∧ pillai x ≤ pillai j := Nat.find_spec hex
  have hjx : j ≤ x := Nat.find_min' hex ⟨hx, le_rfl⟩
  have hjrec : IsRecord j := by
    refine ⟨hj.1, fun k hk hkj => ?_⟩
    have hsmall : ¬ (0 < k ∧ pillai x ≤ pillai k) := Nat.find_min hex hkj
    exact (lt_of_not_ge fun h => hsmall ⟨hk, h⟩).trans_le hj.2
  have hjnext : j < Nat.nth IsRecord (((n+3)-1)+1) := by
    rw [show ((n+3)-1)+1 = (n+4)-1 by omega]
    exact hjx.trans_lt hgap
  have hjprev : j ≤ a (n+3) := Nat.le_nth_of_lt_nth_succ hjnext hjrec
  have hr : IsRecord (a (n+3)) := Nat.nth_mem_of_ne_zero hp3.ne'
  have hvalue : pillai j ≤ pillai (a (n+3)) := by
    rcases hjprev.eq_or_lt with hj' | hj'
    · rw [hj']
    · exact (hr.2 j hj.1 hj').le
  exact (pillai_double (a n)).trans (hj.2.trans hvalue)

noncomputable def model (n : ℕ) : ℝ := Real.exp (4 * ((n : ℝ) - 1) / 21)

theorem model_pos (n : ℕ) : 0 < model n := Real.exp_pos _

theorem model_shift (n : ℕ) : model (n + 4) = model n * Real.exp (16 / 21) := by
  unfold model
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem eventual_bounds
    (he : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) model) :
    ∃ N : ℕ, ∀ n ≥ N,
      (99 / 100 : ℝ) * model n ≤ a n ∧ (a n : ℝ) ≤ (101 / 100 : ℝ) * model n := by
  have h := he.isLittleO.bound (show (0 : ℝ) < 1 / 100 by norm_num)
  rw [Filter.eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun n hn => ?_⟩
  have hb := hN n hn
  change ‖(a n : ℝ) - model n‖ ≤ 1 / 100 * ‖model n‖ at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (model_pos n), abs_le] at hb
  constructor <;> linarith [hb.1, hb.2]

theorem analytic_contradiction
    (C : ℕ)
    (hu : ∀ {m : ℕ}, 0 < m → (pillai m)^8 ≤ C*m^9)
    (hpos : ∀ {m : ℕ}, 0 < m → 0 < pillai m)
    (hs : ∀ {n : ℕ}, 0 < a n → 0 < a (n+3) → 2*a n < a (n+4) →
      2*pillai (a n) ≤ pillai (a (n+3)))
    (he : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) model) : False := by
  obtain ⟨N, hN⟩ := eventual_bounds he
  have ha {n : ℕ} (hn : N ≤ n) : 0 < a n := by
    have h := (hN n hn).1
    have h' : (0 : ℝ) < a n := lt_of_lt_of_le (mul_pos (by norm_num) (model_pos n)) h
    exact_mod_cast h'
  have hratio : (2 : ℝ) * (101/100) < (99/100) * Real.exp (16/21) := by
    have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 16/21 by norm_num)
    linarith
  have hstep {n : ℕ} (hn : N ≤ n) : 2*pillai (a n) ≤ pillai (a (n+3)) := by
    apply hs (ha hn) (ha (by omega))
    have h₁ := (hN n hn).2
    have h₂ := (hN (n+4) (by omega)).1
    rw [model_shift] at h₂
    have h₃ := mul_lt_mul_of_pos_right hratio (model_pos n)
    have h₄ : (2 : ℝ) * a n < a (n+4) := by linarith
    exact_mod_cast h₄
  have grow (k : ℕ) : 2^k ≤ pillai (a (N+3*k)) := by
    induction k with
    | zero => simpa using (Nat.succ_le_of_lt (hpos (ha (le_refl N))))
    | succ k ih =>
      have h := hstep (n := N+3*k) (by omega)
      rw [show N + 3 * (k + 1) = N + 3*k + 3 by omega, pow_succ]
      omega
  have bound (k : ℕ) :
      ((2 : ℝ)^k)^8 ≤ ((C : ℝ)+1) * (2 * model (N+3*k))^9 := by
    let n := N + 3*k
    have hn : N ≤ n := by dsimp [n]; omega
    have h₁ : ((2 : ℕ)^k)^8 ≤ C * (a n)^9 :=
      (Nat.pow_le_pow_left (grow k) 8).trans (hu (ha hn))
    have h₂ : ((2 : ℝ)^k)^8 ≤ (C : ℝ) * (a n : ℝ)^9 := by exact_mod_cast h₁
    have h₃ : (a n : ℝ) ≤ 2 * model n := by linarith [(hN n hn).2, model_pos n]
    exact h₂.trans (mul_le_mul (by linarith) (pow_le_pow_left₀ (Nat.cast_nonneg _) h₃ 9)
      (by positivity) (by positivity))
  have hslope : (0 : ℝ) < 8 * Real.log 2 - 108 / 21 := by linarith [Real.log_two_gt_d9]
  obtain ⟨k, hk⟩ := exists_nat_gt
    ((Real.log ((C : ℝ)+1) + 9 * Real.log 2 + 36 * (N : ℝ) / 21) /
      (8 * Real.log 2 - 108 / 21))
  have hk' := (div_lt_iff₀ hslope).mp hk
  have hb := Real.log_le_log (by positivity) (bound k)
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (pow_ne_zero _ (mul_ne_zero (by norm_num) (model_pos _).ne')),
    Real.log_pow, Real.log_mul (by norm_num) (model_pos _).ne'] at hb
  simp only [model, Real.log_exp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hb
  linarith

end A360425

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a360425.main) := by
  exact A360425.analytic_contradiction A360425.upperConstant A360425.upper
    A360425.pillai_pos A360425.recordStep
