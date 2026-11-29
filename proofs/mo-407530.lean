import OMAStatements.S_mo_407530

/-!
The sums over words with a fixed zero suffix evolve by a linear operator
sending the function k ↦ u^k to k ↦ (m + u) * (u + 1)^k, plus a correction
from a(1) = 1. This gives a factorial formula for the total block sums.

Source: https://mathoverflow.net/questions/407530
-/

namespace MO407530

open OMA.S_mo_407530
open scoped BigOperators

private theorem table_length (m n : ℕ) : (table m n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table, ih]

private theorem table_get {m n i : ℕ} (hi : i < n) :
    (table m n).getD i 0 = a m i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i < n
    · rw [table, List.getD_append _ _ _ _ (by simpa [table_length] using h)]
      exact ih h
    · obtain rfl : i = n := by omega
      rfl

private theorem a_step (m i : ℕ) : a m i = step m i (table m i) := by
  unfold a
  rw [table, List.getD_append_right _ _ _ _ (by simp [table_length]), table_length]
  simp [List.getD_eq_getElem?_getD]

private theorem a_zero (m : ℕ) : a m 0 = 1 := by
  rw [a_step]
  simp [step]

private theorem a_odd (m i : ℕ) :
    (a m (2 * i + 1) : ℚ) = (m : ℚ) * a m i + if i = 0 then 1 - (m : ℚ) else 0 := by
  by_cases hi : i = 0
  · subst i
    rw [a_step, a_zero]
    simp [step]
  rw [if_neg hi, add_zero, a_step]
  have hb : ¬2 * i + 1 ≤ 1 := by omega
  have ho : (2 * i + 1) % 2 = 1 := by omega
  have hd : (2 * i + 1) / 2 = i := by omega
  rw [step, if_neg hb, if_pos ho, hd, table_get (by omega : i < 2 * i + 1), Nat.cast_mul]

private theorem a_even (m i : ℕ) (hi : 0 < i) :
    a m (2 * i) = a m i + a m (i - 2 ^ padicValNat 2 i) + a m (2 * i - 2 ^ padicValNat 2 i) := by
  rw [a_step]
  have hb : ¬2 * i ≤ 1 := by omega
  have ho : ¬(2 * i) % 2 = 1 := by omega
  have hd : (2 * i) / 2 = i := by omega
  have hpow : 0 < 2 ^ padicValNat 2 i := by positivity
  simp only [step, if_neg hb, if_neg ho, hd]
  rw [table_get (by omega : i < 2 * i),
    table_get (by omega : i - 2 ^ padicValNat 2 i < 2 * i),
    table_get (by omega : 2 * i - 2 ^ padicValNat 2 i < 2 * i)]

private theorem val_word (k r : ℕ) : padicValNat 2 (2 ^ k * (2 * r + 1)) = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.pow,
    padicValNat.self (by decide : 1 < 2), padicValNat.eq_zero_of_not_dvd (by omega)]
  simp

private theorem a_word (m k r : ℕ) :
    a m (2 ^ (k + 1) * (2 * r + 1)) =
      a m (2 ^ k * (2 * r + 1)) + a m (2 ^ (k + 1) * r) + a m (2 ^ k * (4 * r + 1)) := by
  have h := a_even m (2 ^ k * (2 * r + 1)) (by positivity)
  rw [val_word] at h
  have h₁ : 2 * (2 ^ k * (2 * r + 1)) = 2 ^ (k + 1) * (2 * r + 1) := by
    rw [pow_succ]
    ring
  have h₂ : 2 ^ k * (2 * r + 1) - 2 ^ k = 2 ^ (k + 1) * r := by
    rw [show 2 ^ k * (2 * r + 1) = 2 ^ (k + 1) * r + 2 ^ k by rw [pow_succ]; ring]
    exact Nat.add_sub_cancel _ _
  have h₃ : 2 * (2 ^ k * (2 * r + 1)) - 2 ^ k = 2 ^ k * (4 * r + 1) := by
    rw [show 2 * (2 ^ k * (2 * r + 1)) = 2 ^ k * (4 * r + 1) + 2 ^ k by ring]
    exact Nat.add_sub_cancel _ _
  rw [h₂, h₃, h₁] at h
  exact h

private def block (m n k : ℕ) : ℚ :=
  ∑ p ∈ Finset.range (2 ^ n), (a m (2 ^ k * p) : ℚ)

private def terms (m n k j : ℕ) : ℚ :=
  ∑ p ∈ Finset.range (2 ^ n), (a m (2 ^ k * (2 ^ (j + 1) * p + 1)) : ℚ)

private theorem sum_even_odd (f : ℕ → ℚ) (n : ℕ) :
    (∑ p ∈ Finset.range (n * 2), f p) =
      ∑ p ∈ Finset.range n, (f (2 * p) + f (2 * p + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1) * 2 = n * 2 + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    rw [show n * 2 = 2 * n by omega]
    ring

private theorem block_succ (m n k : ℕ) :
    block m (n + 1) k = block m n (k + 1) + terms m n k 0 := by
  unfold block terms
  rw [pow_succ, sum_even_odd, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro p _
    congr 2
    rw [pow_succ]
    ring

private theorem terms_zero (m n j : ℕ) :
    terms m n 0 j = (m : ℚ) * block m n j + (1 - (m : ℚ)) := by
  unfold terms block
  have h (p : ℕ) : (a m (2 ^ 0 * (2 ^ (j + 1) * p + 1)) : ℚ) =
      (m : ℚ) * a m (2 ^ j * p) + if p = 0 then 1 - (m : ℚ) else 0 := by
    rw [pow_zero, one_mul, show 2 ^ (j + 1 : ℕ) * p + 1 = 2 * (2 ^ j * p) + 1 by
      rw [pow_succ]; ring, a_odd]
    simp [mul_eq_zero]
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [Finset.sum_ite_eq']

private theorem terms_succ (m n k j : ℕ) :
    terms m n (k + 1) j = terms m n k j + terms m n k (j + 1) + block m n (k + j + 1) := by
  unfold terms block
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := congrArg (fun a : ℕ => (a : ℚ)) (a_word m k (2 ^ j * p))
  push_cast at h
  have h₁ : 2 * (2 ^ j * p) + 1 = 2 ^ (j + 1) * p + 1 := by rw [pow_succ]; ring
  have h₂ : 2 ^ (k + 1) * (2 ^ j * p) = 2 ^ (k + j + 1) * p := by
    simp only [pow_succ, pow_add]
    ring
  have h₃ : 4 * (2 ^ j * p) + 1 = 2 ^ (j + 1 + 1) * p + 1 := by
    simp only [pow_succ]
    ring
  rw [h₁, h₂, h₃] at h
  linarith

private def kernel (m u : ℚ) (k : ℕ) : ℚ :=
  (m + u) * (u + 1) ^ k - u ^ (k + 1)

private theorem kernel_zero (m u : ℚ) : kernel m u 0 = m := by
  simp [kernel]

private theorem kernel_step (m u : ℚ) (k j : ℕ) :
    kernel m u (k + 1) * u ^ j =
      kernel m u k * u ^ j + kernel m u k * u ^ (j + 1) + u ^ (k + j + 1) := by
  simp only [kernel, pow_succ, pow_add]
  ring

private theorem advance {m n : ℕ} (A u : ℚ) (w v : ℕ → ℚ)
    (H : ∀ k, block m n k = A * u ^ k + ∑ i ∈ Finset.range n, w i * v i ^ k) (k : ℕ) :
    block m (n + 1) k =
      A * ((m : ℚ) + u) * (u + 1) ^ k +
        (∑ i ∈ Finset.range n, w i * ((m : ℚ) + v i) * (v i + 1) ^ k) +
        (1 - (m : ℚ)) * 2 ^ k := by
  have Ht (k j : ℕ) : terms m n k j =
      A * (kernel m u k * u ^ j) +
        (∑ i ∈ Finset.range n, w i * (kernel m (v i) k * v i ^ j)) +
        (1 - (m : ℚ)) * 2 ^ k := by
    induction k generalizing j with
    | zero =>
      rw [terms_zero, H]
      simp only [kernel_zero, pow_zero, mul_one, mul_add, Finset.mul_sum]
      have hs : (∑ i ∈ Finset.range n, (m : ℚ) * (w i * v i ^ j)) =
          ∑ i ∈ Finset.range n, w i * ((m : ℚ) * v i ^ j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hs]
      ring
    | succ k ih =>
      rw [terms_succ, ih j, ih (j + 1), H]
      simp only [kernel_step, mul_add, Finset.sum_add_distrib, pow_succ (2 : ℚ)]
      ring
  rw [block_succ, H, Ht k 0]
  simp only [pow_zero, mul_one, kernel, mul_sub, Finset.sum_sub_distrib]
  have hs :
      (∑ i ∈ Finset.range n, w i * (((m : ℚ) + v i) * (v i + 1) ^ k)) =
        ∑ i ∈ Finset.range n, w i * ((m : ℚ) + v i) * (v i + 1) ^ k := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hs]
  ring

private def lead (m n : ℕ) : ℚ :=
  ((m + n).factorial : ℚ) / m.factorial

private def tail (m n : ℕ) : ℚ :=
  (1 - (m : ℚ)) * ((m + n + 1).factorial : ℚ) / (m + 1).factorial

private theorem lead_zero (m : ℕ) : lead m 0 = 1 := by
  simp [lead, (Nat.factorial_ne_zero m)]

private theorem lead_succ (m n : ℕ) :
    lead m (n + 1) = lead m n * ((m : ℚ) + (n + 1 : ℕ)) := by
  simp only [lead, ← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

private theorem tail_zero (m : ℕ) : tail m 0 = 1 - (m : ℚ) := by
  unfold tail
  rw [Nat.add_zero, mul_div_cancel_right₀]
  exact_mod_cast Nat.factorial_ne_zero (m + 1)

private theorem tail_succ (m i : ℕ) :
    tail m (i + 1) = tail m i * ((m : ℚ) + ((i : ℚ) + 2)) := by
  unfold tail
  rw [← Nat.add_assoc m i 1, Nat.factorial_succ]
  push_cast
  ring

private theorem block_formula (m n k : ℕ) :
    block m n k =
      lead m n * ((n : ℚ) + 1) ^ k +
        ∑ i ∈ Finset.range n, tail m i * ((i : ℚ) + 2) ^ k := by
  induction n generalizing k with
  | zero =>
    simp [block, a_zero, lead_zero]
  | succ n ih =>
    rw [advance (lead m n) ((n : ℚ) + 1) (tail m) (fun i : ℕ => (i : ℚ) + 2) ih]
    rw [lead_succ, Finset.sum_range_succ']
    push_cast
    rw [tail_zero]
    have hsum :
        (∑ i ∈ Finset.range n,
          tail m i * ((m : ℚ) + ((i : ℚ) + 2)) * ((i : ℚ) + 2 + 1) ^ k) =
        ∑ i ∈ Finset.range n, tail m (i + 1) * ((i : ℚ) + 1 + 2) ^ k := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tail_succ]
      ring
    rw [hsum]
    ring

private theorem g_succ (x : ℕ) :
    (g (x + 1) : ℚ) = (g x : ℚ) + (x.factorial : ℚ) := by
  simp [g, Finset.sum_range_succ]

private theorem g_range (m n : ℕ) :
    (g (m + n + 1) : ℚ) - (g (m + 1) : ℚ) =
      ∑ i ∈ Finset.range n, ((m + i + 1).factorial : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show m + (n + 1) + 1 = (m + n + 1) + 1 by omega, g_succ, Finset.sum_range_succ]
    linarith

private theorem s_formula (m n : ℕ) :
    (s n m : ℚ) = ((m + n).factorial : ℚ) / m.factorial +
      (1 - (m : ℚ)) * ((g (m + n + 1) : ℚ) - (g (m + 1) : ℚ)) / (m + 1).factorial := by
  have h := block_formula m n 0
  rw [g_range, Finset.mul_sum, Finset.sum_div]
  simpa [s, block, lead, tail] using h

private theorem recurrence (m n : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n) :
    (s n m : ℚ) = ((n : ℚ) + m) * s (n - 1) m +
      (((m : ℚ) + 1) ^ 2 - 4) * (((n : ℚ) + m - 1) * ((g (n + m - 2) : ℚ) - g (m + 1))) /
        (((m : ℚ) + 3) * (m + 1).factorial) := by
  let x := n + m
  have hxm : 3 ≤ x := by omega
  have hx : (x : ℚ) = (n : ℚ) + m := by simp [x]
  have hcurr : m + n = x := by omega
  have hprev : m + (n - 1) = x - 1 := by omega
  have hx₁ : x - 1 + 1 = x := by omega
  have hx₂ : x - 2 + 1 = x - 1 := by omega
  have hF₁ : (x.factorial : ℚ) = (x : ℚ) * ((x - 1).factorial : ℚ) := by
    conv_lhs => rw [← hx₁, Nat.factorial_succ]
    rw [Nat.cast_mul, hx₁]
  have hF₂ : ((x - 1).factorial : ℚ) = ((x : ℚ) - 1) * ((x - 2).factorial : ℚ) := by
    conv_lhs => rw [← hx₂, Nat.factorial_succ]
    rw [Nat.cast_mul, hx₂, Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]
  have hG₁ : (g x : ℚ) = g (x - 1) + (x - 1).factorial := by
    simpa only [hx₁] using g_succ (x - 1)
  have hG₂ : (g (x - 1) : ℚ) = g (x - 2) + (x - 2).factorial := by
    simpa only [hx₂] using g_succ (x - 2)
  have hcancel : (x.factorial : ℚ) = ((x : ℚ) - 1) * ((g x : ℚ) - g (x - 2)) := by
    rw [hG₁, hG₂, hF₁, hF₂]
    ring
  have hfactor : ((m : ℚ) + 1) ^ 2 - 4 = ((m : ℚ) - 1) * ((m : ℚ) + 3) := by ring
  rw [s_formula, s_formula, hcurr, hprev, hx₁, ← hx, hfactor, g_succ]
  change (x.factorial : ℚ) / m.factorial +
      (1 - (m : ℚ)) * ((g x : ℚ) + x.factorial - g (m + 1)) / (m + 1).factorial =
    (x : ℚ) * (((x - 1).factorial : ℚ) / m.factorial +
      (1 - (m : ℚ)) * ((g x : ℚ) - g (m + 1)) / (m + 1).factorial) +
    (((m : ℚ) - 1) * ((m : ℚ) + 3)) * (((x : ℚ) - 1) * ((g (x - 2) : ℚ) - g (m + 1))) /
      (((m : ℚ) + 3) * (m + 1).factorial)
  have h₁ : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have h₂ : ((m + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (m + 1)
  have h₃ : (m : ℚ) + 3 ≠ 0 := by positivity
  have hf : (x.factorial : ℚ) / m.factorial =
      (x : ℚ) * (((x - 1).factorial : ℚ) / m.factorial) := by
    rw [hF₁, mul_div_assoc]
  rw [hf]
  conv_lhs => rw [hcancel]
  field_simp
  ring

end MO407530

open OMA.S_mo_407530 in
theorem OMA.solution : type_of% @OMA.S_mo_407530.main := by
  intro m hm
  exact ⟨by simp [s, MO407530.a_zero], fun n hn => MO407530.recurrence m n hm hn⟩
