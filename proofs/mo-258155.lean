import OMAStatements.S_mo_258155

-- Problem: mo-258155
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_258155.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO258155

open OMA.S_mo_258155

def shift (u : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => u n

noncomputable def a (n : ℕ) : ℤ := (-1 : ℤ)^n * f n

private theorem phi_bounds : (8 / 5 : ℝ) < Real.goldenRatio ∧ Real.goldenRatio < (5 / 3 : ℝ) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hlo : (11 / 5 : ℝ) < Real.sqrt 5 := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show (0 : ℝ) ≤ 11 / 5 + Real.sqrt 5 by positivity)]
  have hhi : Real.sqrt 5 < (7 / 3 : ℝ) := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show (0 : ℝ) ≤ Real.sqrt 5 + 7 / 3 by positivity)]
  unfold Real.goldenRatio
  constructor <;> linarith

private theorem f_initial : f 0 = 1 ∧ f 1 = 3 ∧ f 2 = 4 ∧ f 3 = 6 ∧ f 4 = 8 := by
  obtain ⟨hl, hu⟩ := phi_bounds
  unfold f
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> apply Int.floor_eq_iff.mpr <;> constructor <;> norm_num <;> linarith

theorem f_zero : f 0 = 1 := f_initial.1

private theorem f_step (n : ℕ) : 1 ≤ f (n+1) - f n ∧ f (n+1) - f n ≤ 2 := by
  let x : ℝ := ((n : ℝ) + 1) * Real.goldenRatio
  obtain ⟨hp, hp'⟩ := phi_bounds
  have hl := Int.floor_le x
  have hu := Int.lt_floor_add_one x
  have hl' := Int.floor_le (x + Real.goldenRatio)
  have hu' := Int.lt_floor_add_one (x + Real.goldenRatio)
  have he : f (n+1) = ⌊x + Real.goldenRatio⌋ := by
    unfold f
    congr 1
    dsimp [x]
    push_cast
    ring
  change 1 ≤ f (n+1) - ⌊x⌋ ∧ f (n+1) - ⌊x⌋ ≤ 2
  rw [he]
  have hs : (0 : ℤ) < ⌊x + Real.goldenRatio⌋ - ⌊x⌋ := by
    exact_mod_cast (show (0 : ℝ) < (⌊x + Real.goldenRatio⌋ : ℝ) - (⌊x⌋ : ℝ) by linarith)
  have ht : ⌊x + Real.goldenRatio⌋ - ⌊x⌋ < (3 : ℤ) := by
    exact_mod_cast (show (⌊x + Real.goldenRatio⌋ : ℝ) - (⌊x⌋ : ℝ) < (3 : ℝ) by linarith)
  omega

noncomputable def d : ℕ → ℤ := a + shift a + (shift a + shift (shift a))

private theorem d_two (n : ℕ) :
    d (n+2) = (-1 : ℤ)^n * ((f (n+2)-f (n+1)) - (f (n+1)-f n)) := by
  change a (n+2) + a (n+1) + (a (n+1) + a n) = _
  simp only [a, pow_succ]
  ring

private theorem sign_cases (n : ℕ) : (-1 : ℤ)^n = 1 ∨ (-1 : ℤ)^n = -1 := by
  induction n with
  | zero => norm_num
  | succ n ih => rcases ih with h | h <;> simp [pow_succ, h]

private theorem d_upper (n : ℕ) : d (n+2) ≤ 1 := by
  obtain ⟨hl, hu⟩ := f_step n
  obtain ⟨hl', hu'⟩ := f_step (n+1)
  change 1 ≤ f (n+2) - f (n+1) at hl'
  change f (n+2) - f (n+1) ≤ 2 at hu'
  rcases sign_cases n with h | h <;> rw [d_two, h] <;> simp only [one_mul, neg_one_mul] <;> omega

noncomputable def q : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | n+2 => d (n+2) + q (n+1) + q n

theorem q_zero : q 0 = 1 := by rw [q]

private theorem q_low : q 1 = 0 ∧ q 2 = 0 ∧ q 3 = -1 ∧ q 4 = -1 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := f_initial
  norm_num [q, d, Pi.add_apply, shift, a, h0, h1, h2, h3, h4]

private theorem q_neg (s : ℕ) : q (s+3) ≤ -1 ∧ q (s+4) ≤ -1 := by
  induction s with
  | zero =>
    obtain ⟨_, _, h3, h4⟩ := q_low
    change q 3 ≤ -1 ∧ q 4 ≤ -1
    constructor <;> omega
  | succ s ih =>
    obtain ⟨h3, h4⟩ := ih
    refine ⟨h4, ?_⟩
    change q ((s+3)+2) ≤ -1
    rw [q]
    have hd := d_upper (s+3)
    change q ((s+3)+1) ≤ -1 at h4
    omega

theorem q_nonpos {n : ℕ} (hn : 0 < n) : q n ≤ 0 := by
  obtain ⟨h1, h2, _, _⟩ := q_low
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => exact h1.le
    | succ n =>
      cases n with
      | zero => exact h2.le
      | succ n => exact (q_neg n).1.trans (by decide)

theorem q_equation : q = d + shift q + shift (shift q) := by
  funext n
  obtain ⟨h0, h1, _, _, _⟩ := f_initial
  cases n with
  | zero =>
    change q 0 = d 0 + 0 + 0
    norm_num [q, d, Pi.add_apply, shift, a, h0]
  | succ n =>
    cases n with
    | zero =>
      change q 1 = d 1 + q 0 + 0
      norm_num [q, d, Pi.add_apply, shift, a, h0, h1]
    | succ n =>
      change q (n+2) = d (n+2) + q (n+1) + q n
      rw [q]

noncomputable def b (n : ℕ) : ℤ := (-1 : ℤ)^n * c n

def unitSeq : ℕ → ℤ
  | 0 => 1
  | _ + 1 => 0

def convolution (u v : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), u (n - k) * v k

theorem convolution_add (u v z : ℕ → ℤ) :
    convolution (u + v) z = convolution u z + convolution v z := by
  funext n
  simp only [convolution, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem convolution_shift (u v : ℕ → ℤ) :
    convolution (shift u) v = shift (convolution u v) := by
  funext n
  cases n with
  | zero => simp [convolution, shift]
  | succ n =>
    change (∑ k ∈ Finset.range ((n+1)+1), shift u (n+1-k) * v k) = convolution u v n
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, shift, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [show n+1-k = (n-k)+1 by omega]

theorem inverse_coeff (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), f (n-k) * c k) = unitSeq n := by
  cases n with
  | zero => simp [f_zero, c, unitSeq]
  | succ n =>
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, f_zero, one_mul, unitSeq]
    have hc : c (n+1) = -∑ k : Fin (n+1), f (n+1-k) * c k := by rw [c]
    rw [hc, Fin.sum_univ_eq_sum_range (fun k : ℕ => f (n+1-k) * c k) (n+1)]
    simp

theorem signed_inverse : convolution a b = unitSeq := by
  funext n
  calc
    convolution a b n =
        ∑ k ∈ Finset.range (n+1), (-1 : ℤ)^n * (f (n-k) * c k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      have hs : (-1 : ℤ)^(n-k) * (-1 : ℤ)^k = (-1 : ℤ)^n := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      unfold a b
      rw [← hs]
      ring
    _ = (-1 : ℤ)^n * unitSeq n := by rw [← Finset.mul_sum, inverse_coeff]
    _ = unitSeq n := by cases n <;> simp [unitSeq]

noncomputable def w : ℕ → ℤ := convolution q b

theorem w_equation :
    w = (unitSeq + shift unitSeq + (shift unitSeq + shift (shift unitSeq))) +
      shift w + shift (shift w) := by
  have h := congrArg (fun u => convolution u b) q_equation
  simpa only [d, convolution_add, convolution_shift, signed_inverse, w] using h

theorem w_seeds : w 0 = 1 ∧ w 1 = 3 ∧ w 2 = 5 := by
  have h0 := congrFun w_equation 0
  have h1 := congrFun w_equation 1
  have h2 := congrFun w_equation 2
  change w 0 = 1 + 0 + (0+0) + 0 + 0 at h0
  change w 1 = 0 + 1 + (1+0) + w 0 + 0 at h1
  change w 2 = 0 + 0 + (0+1) + w 1 + w 0 at h2
  omega

theorem w_recurrence (n : ℕ) : w (n+3) = w (n+2) + w (n+1) := by
  have h := congrFun w_equation (n+3)
  simpa [Pi.add_apply, shift, unitSeq] using h

theorem w_pos (n : ℕ) : 0 < w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [w_seeds.1]; decide
    | 1 => rw [w_seeds.2.1]; decide
    | 2 => rw [w_seeds.2.2]; decide
    | n+3 =>
      rw [w_recurrence]
      exact add_pos (ih (n+2) (by omega)) (ih (n+1) (by omega))

theorem b_pos (n : ℕ) : 0 < b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hs : (∑ k ∈ Finset.range n, q (n-k) * b k) ≤ 0 := by
      apply Finset.sum_nonpos
      intro k hk
      have hk' := Finset.mem_range.mp hk
      exact mul_nonpos_of_nonpos_of_nonneg (q_nonpos (by omega)) (ih k hk').le
    have hw := w_pos n
    unfold w convolution at hw
    rw [Finset.sum_range_succ] at hw
    simp only [Nat.sub_self, q_zero, one_mul] at hw
    omega

theorem sign_iff (n : ℕ) : 0 ≤ c n ↔ Even n := by
  have h := b_pos n
  unfold b at h
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow, one_mul] at h
    exact iff_of_true h.le he
  · rw [ho.neg_one_pow, neg_one_mul] at h
    exact iff_of_false (by omega) (by
      intro he
      rcases he with ⟨k, hk⟩
      rcases ho with ⟨j, hj⟩
      omega)

end MO258155

theorem OMA.solution : type_of% @OMA.S_mo_258155.main := MO258155.sign_iff
