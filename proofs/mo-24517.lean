import OMAStatements.S_mo_24517

open Finset OMA.S_mo_24517

namespace OMA.X_mo_24517

private noncomputable def partialSum (g : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range n, g k

private lemma abel (g : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ range (n + 1), (2 * (k : ℝ) - n) * g k) =
      (n : ℝ) * partialSum g (n + 1) - 2 * ∑ j ∈ range (n + 1), partialSum g j := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    have he : (∑ k ∈ range (n + 1), (2 * (k : ℝ) - (n + 1 : ℕ)) * g k) =
        (∑ k ∈ range (n + 1), (2 * (k : ℝ) - n) * g k) - partialSum g (n + 1) := by
      rw [partialSum, ← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      push_cast
      ring
    rw [sum_range_succ, he, ih, sum_range_succ (f := partialSum g) (n + 1)]
    have hp : partialSum g (n + 1 + 1) = partialSum g (n + 1) + g (n + 1) := sum_range_succ _ _
    rw [hp]
    push_cast
    ring

private lemma moment_one (n : ℕ) : (∑ k ∈ range (n + 1), (k : ℝ)) =
    (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma moment_two (n : ℕ) : (∑ k ∈ range (n + 1), (k : ℝ) ^ 2) =
    (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

end OMA.X_mo_24517

open OMA.X_mo_24517

theorem OMA.solution : type_of% @OMA.S_mo_24517.main := by
  intro a b
  let q := a.den
  have hq : 0 < q := a.den_pos
  let e (k : ℕ) := (f a b k : ℝ) - (a : ℝ) * k
  have haq : (a : ℝ) * q = (a.num : ℝ) := by
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    change (a : ℝ) * (a.den : ℝ) = (a.num : ℝ)
    rw [Rat.cast_def, div_mul_cancel₀ _ hq']
  have he (k : ℕ) : e (q + k) = e k := by
    unfold e f
    have harg : (a : ℝ) * ((q + k : ℕ) : ℝ) + b = (a : ℝ) * k + b + (a.num : ℝ) := by
      push_cast
      rw [mul_add, haq]
      ring
    rw [harg, round_add_intCast]
    push_cast
    rw [mul_add, haq]
    ring
  let μ : ℝ := partialSum e q / q
  let g (k : ℕ) := e k - μ
  have hq0 : partialSum g q = 0 := by
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    simp [partialSum, g, sum_sub_distrib, μ, nsmul_eq_mul, mul_div_cancel₀ _ hq']
  have hper (k : ℕ) : partialSum g (q + k) = partialSum g k := by
    unfold partialSum
    rw [sum_range_add, show (∑ k ∈ range q, g k) = 0 from hq0, zero_add]
    apply sum_congr rfl
    intro i _
    simp [g, he]
  let B := ∑ k ∈ range q, |g k|
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  have hb (n : ℕ) : |partialSum g n| ≤ B := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < q
      · calc
          _ ≤ ∑ k ∈ range n, |g k| := abs_sum_le_sum_abs _ _
          _ ≤ B := sum_le_sum_of_subset_of_nonneg (range_mono hn.le) fun _ _ _ => abs_nonneg _
      · have he' : n = q + (n - q) := by omega
        have he := hper (n - q)
        rw [← he'] at he
        rw [he]
        exact ih (n - q) (by omega)
  have hcancel (n : ℕ) : ∑ k ∈ range (n + 1), (2 * (k : ℝ) - n) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, moment_one, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  have hlinear (n : ℕ) : (∑ k ∈ range (n + 1), (2 * (k : ℝ) - n) * ((a : ℝ) * k)) =
      (a : ℝ) * n * (n + 1) * (n + 2) / 6 := by
    have he' (k : ℕ) : (2 * (k : ℝ) - n) * ((a : ℝ) * k) =
        (2 * (a : ℝ)) * (k : ℝ) ^ 2 - ((n : ℝ) * a) * k := by ring
    simp_rw [he', sum_sub_distrib, ← mul_sum, moment_one, moment_two]
    ring
  have hreflect (n : ℕ) : S a b n =
      ∑ k ∈ range (n + 1), (2 * (k : ℝ) - n) * (f a b k : ℝ) := by
    unfold S
    conv_lhs => rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hk', Nat.cast_sub hk']
    ring
  refine ⟨5 * B, fun n => ?_⟩
  have herror : S a b n - (a : ℝ) * n * (n + 1) * (n + 2) / 6 =
      ∑ k ∈ range (n + 1), (2 * (k : ℝ) - n) * g k := by
    rw [hreflect, ← hlinear, ← sum_sub_distrib]
    calc
      _ = ∑ k ∈ range (n + 1), ((2 * (k : ℝ) - n) * g k + μ * (2 * (k : ℝ) - n)) := by
        refine sum_congr rfl fun k _ => ?_
        dsimp [g, e]
        ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, hcancel, mul_zero, add_zero]
  rw [herror, abel]
  by_cases hn : n = 0
  · subst n
    simp [partialSum]
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hs : |∑ j ∈ range (n + 1), partialSum g j| ≤ ((n : ℝ) + 1) * B := by
      calc
        _ ≤ ∑ j ∈ range (n + 1), |partialSum g j| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ range (n + 1), B := sum_le_sum fun j _ => hb j
        _ = _ := by simp [nsmul_eq_mul]
    calc
      _ ≤ |(n : ℝ) * partialSum g (n + 1)| + |2 * ∑ j ∈ range (n + 1), partialSum g j| := abs_sub _ _
      _ = (n : ℝ) * |partialSum g (n + 1)| + 2 * |∑ j ∈ range (n + 1), partialSum g j| := by
        simp [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]
      _ ≤ (n : ℝ) * B + 2 * (((n : ℝ) + 1) * B) :=
        add_le_add (mul_le_mul_of_nonneg_left (hb _) (Nat.cast_nonneg n))
          (mul_le_mul_of_nonneg_left hs (by norm_num))
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hn') hB]
