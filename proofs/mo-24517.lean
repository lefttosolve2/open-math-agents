import OMAStatements.S_mo_24517
import Mathlib

open scoped BigOperators
open OMA.S_mo_24517

private theorem sum_lin (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (j : ℝ)) = (n : ℝ)*(n+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sum_quad (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (j : ℝ)^2) = (n : ℝ)*(n+1)*(2*n+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem weight_zero (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (2*(j : ℝ)-n)) = 0 := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_lin]
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

private theorem weight_lin (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (2*(j : ℝ)-n)*(j : ℝ)) = (n : ℝ)*(n+1)*(n+2)/6 := by
  simp_rw [sub_mul, mul_assoc, ← pow_two]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_quad, sum_lin]
  ring

private def pref (g : ℕ → ℝ) (t : ℕ) : ℝ := ∑ j ∈ Finset.range t, g j

private theorem pref_bound (g : ℕ → ℝ) (d : ℕ) (hd : 0 < d) (B : ℝ)
    (hB : 0 ≤ B) (hg : ∀ j, |g j| ≤ B) (hp : ∀ j, g (j+d) = g j)
    (hz : pref g d = 0) (t : ℕ) : |pref g t| ≤ d*B := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < d
    · calc
        |pref g t| ≤ ∑ j ∈ Finset.range t, |g j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range t, B := Finset.sum_le_sum fun j _ => hg j
        _ ≤ d*B := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht.le) hB
    · have he : pref g t = pref g (t-d) := by
        have hdt : t = d + (t-d) := by omega
        conv_lhs => rw [hdt]
        unfold pref
        rw [Finset.sum_range_add]
        simp only [show (∑ j ∈ Finset.range d, g j) = 0 from hz, zero_add,
          Nat.add_comm d, hp]
      rw [he]
      exact ih _ (by omega)

private theorem weight_pref (g : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (2*(j : ℝ)-n)*g j) =
      (n : ℝ)*pref g (n+1) - 2*(∑ j ∈ Finset.range n, pref g (j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => pref g (j+1))]
    have h : (∑ j ∈ Finset.range (n+1), (2*(j : ℝ)-(↑(n+1) : ℝ))*g j) =
        (∑ j ∈ Finset.range (n+1), (2*(j : ℝ)-n)*g j) - pref g (n+1) := by
      unfold pref
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      push_cast
      ring
    rw [h, ih]
    have hs : pref g (n+1+1) = pref g (n+1) + g (n+1) := Finset.sum_range_succ _ _
    rw [hs]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_24517.main := by
  intro a b
  let d := a.den
  have hd : 0 < d := Nat.pos_of_ne_zero a.den_nz
  have ha : (a : ℝ)*(d : ℝ) = (a.num : ℝ) := by
    rw [Rat.cast_def]
    exact div_mul_cancel₀ _ (by exact_mod_cast (ne_of_gt hd))
  let e : ℕ → ℝ := fun j => (f a b j : ℝ) - ((a : ℝ)*j+b)
  have he (j : ℕ) : |e j| ≤ 1/2 := by
    dsimp [e, f]
    rw [abs_sub_comm]
    exact abs_sub_round _
  have hep (j : ℕ) : e (j+d) = e j := by
    have hh : (a : ℝ)*((j+d : ℕ) : ℝ)+b = ((a : ℝ)*j+b)+(a.num : ℝ) := by
      push_cast
      rw [mul_add, ha]
      ring
    simp only [e, f, hh, round_add_intCast, Int.cast_add]
    ring
  let m := pref e d / (d : ℝ)
  let g : ℕ → ℝ := fun j => e j - m
  let B : ℝ := 1/2 + |m|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hg (j : ℕ) : |g j| ≤ B := by
    change |e j - m| ≤ 1/2 + |m|
    calc
      |e j - m| ≤ |e j| + |m| := abs_sub _ _
      _ ≤ _ := add_le_add (he j) le_rfl
  have hp (j : ℕ) : g (j+d) = g j := by simp only [g, hep]
  have hz : pref g d = 0 := by
    simp only [pref, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    change pref e d - (d : ℝ)*(pref e d / (d : ℝ)) = 0
    have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
    field_simp
    ring
  have hpre := pref_bound g d hd B hB hg hp hz
  refine ⟨3*((d : ℝ)*B), fun n => ?_⟩
  have hS : S a b n = ∑ j ∈ Finset.range (n+1), (2*(j : ℝ)-n)*(f a b j : ℝ) := by
    unfold S
    rw [← Finset.sum_range_reflect (fun j : ℕ => (2*(j : ℝ)-n)*(f a b j : ℝ))]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≤ n := by have := Finset.mem_range.mp hj; omega
    simp only [Nat.add_sub_cancel]
    rw [Nat.cast_sub hj']
    congr 1
    ring
  have hsplit : S a b n = (a : ℝ)*((n : ℝ)*(n+1)*(n+2)/6) +
      ∑ j ∈ Finset.range (n+1), (2*(j : ℝ)-n)*g j := by
    rw [hS]
    calc
      _ = ∑ j ∈ Finset.range (n+1),
          ((a : ℝ)*((2*(j : ℝ)-n)*j) + (b+m)*(2*(j : ℝ)-n) + (2*(j : ℝ)-n)*g j) := by
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [g, e]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, weight_lin, weight_zero, mul_zero, add_zero]
  have hdiff : S a b n - (a : ℝ)*n*(n+1)*(n+2)/6 =
      (n : ℝ)*pref g (n+1) - 2*(∑ j ∈ Finset.range n, pref g (j+1)) := by
    rw [hsplit, weight_pref]
    ring
  rw [hdiff]
  have hn : (0 : ℝ) ≤ n := by positivity
  have hsum : |∑ j ∈ Finset.range n, pref g (j+1)| ≤ (n : ℝ)*((d : ℝ)*B) := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, |pref g (j+1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range n, (d : ℝ)*B := Finset.sum_le_sum fun j _ => hpre (j+1)
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ |(n : ℝ)*pref g (n+1)| + |2*(∑ j ∈ Finset.range n, pref g (j+1))| := abs_sub _ _
    _ = (n : ℝ)*|pref g (n+1)| + 2*|∑ j ∈ Finset.range n, pref g (j+1)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    _ ≤ (n : ℝ)*((d : ℝ)*B) + 2*((n : ℝ)*((d : ℝ)*B)) :=
      add_le_add (mul_le_mul_of_nonneg_left (hpre (n+1)) hn)
        (mul_le_mul_of_nonneg_left hsum (by norm_num))
    _ = _ := by ring
