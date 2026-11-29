import OMAStatements.S_oeis_a081669
import Mathlib

namespace OMA.A081669Proof

open Finset PowerSeries OMA.S_oeis_a081669

open Finset

def F (n k : ℕ) : ℚ := (n.choose (2 * k) : ℚ) * ((2 * k).choose k : ℚ)

lemma F_zero (n k : ℕ) (h : n < 2 * k) : F n k = 0 := by
  simp [F, Nat.choose_eq_zero_of_lt h]

lemma Fform (k r : ℕ) : F (2 * k + r) k =
    ((2 * k + r).factorial : ℚ) / ((r.factorial : ℚ) * (k.factorial : ℚ) * (k.factorial : ℚ)) := by
  unfold F
  rw [Nat.cast_choose ℚ (by omega : 2 * k ≤ 2 * k + r), Nat.cast_choose ℚ (by omega : k ≤ 2 * k)]
  rw [show 2 * k + r - 2 * k = r by omega, show 2 * k - k = k by omega]
  have h1 : ((2 * k).factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma F0 (n : ℕ) : F n 0 = 1 := by simp [F]

lemma fs (n : ℕ) : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * n.factorial := by
  rw [Nat.factorial_succ]; push_cast; ring

lemma fs2 (n : ℕ) : ((n + 2).factorial : ℚ) = ((n : ℚ) + 2) * ((n : ℚ) + 1) * n.factorial := by
  rw [show n + 2 = (n + 1) + 1 by ring, fs, fs]; push_cast; ring

lemma fs3 (n : ℕ) : ((n + 3).factorial : ℚ) =
    ((n : ℚ) + 3) * ((n : ℚ) + 2) * ((n : ℚ) + 1) * n.factorial := by
  rw [show n + 3 = (n + 2) + 1 by ring, fs, fs2]; push_cast; ring

/-- WZ pair for the central trinomial coefficients. -/
lemma wz (m k : ℕ) (hk : 1 ≤ k) :
    (m + 2 : ℚ) * F (m + 2) k - (2 * m + 3) * F (m + 1) k - 3 * (m + 1) * F m k =
      -4 * ((m : ℚ) + 1 - 2 * k) * F (m + 1) k + 4 * ((m : ℚ) + 3 - 2 * k) * F (m + 1) (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hj : ((j + 1).factorial : ℚ) = ((j : ℚ) + 1) * j.factorial := fs j
  have hjf : (j.factorial : ℚ) ≠ 0 := by positivity
  rcases Nat.lt_or_ge m (2 * (j + 1)) with h | h
  · rcases (show m = 2 * j + 1 ∨ m = 2 * j ∨ m < 2 * j by omega) with rfl | rfl | h'
    · rw [F_zero (2 * j + 1) (j + 1) (by omega),
        show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by ring, show 2 * j + 1 + 1 = 2 * (j + 1) + 0 by ring,
        Fform, Fform, show 2 * (j + 1) + 0 = 2 * j + 2 by ring, Fform]
      have h1 : ((2 * (j + 1) + 1).factorial : ℚ) = (2 * j + 3) * (2 * j + 2).factorial := by
        rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by ring, fs]; push_cast; ring
      have h2 : ((2 * (j + 1) + 0).factorial : ℚ) = (2 * j + 2).factorial := by
        rw [show 2 * (j + 1) + 0 = 2 * j + 2 by ring]
      have hX : ((2 * j + 2).factorial : ℚ) ≠ 0 := by positivity
      rw [h1, hj]
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two]
      push_cast
      field_simp
      ring
    · rw [F_zero (2 * j) (j + 1) (by omega), F_zero (2 * j + 1) (j + 1) (by omega),
        show 2 * j + 2 = 2 * (j + 1) + 0 by ring, Fform, Fform]
      have h1 : ((2 * (j + 1) + 0).factorial : ℚ) = (2 * j + 2) * (2 * j + 1).factorial := by
        rw [show 2 * (j + 1) + 0 = (2 * j + 1) + 1 by ring, fs]; push_cast; ring
      have hX : ((2 * j + 1).factorial : ℚ) ≠ 0 := by positivity
      rw [h1, hj]
      simp only [Nat.factorial_zero, Nat.factorial_one]
      push_cast
      field_simp
      ring
    · rw [F_zero m (j + 1) (by omega), F_zero (m + 1) (j + 1) (by omega),
        F_zero (m + 2) (j + 1) (by omega)]
      rcases (show m + 1 < 2 * j ∨ m + 1 = 2 * j by omega) with h2 | h2
      · rw [F_zero (m + 1) j h2]; ring
      · have : (m : ℚ) + 3 - 2 * ((j : ℚ) + 1) = 0 := by
          have : ((m + 1 : ℕ) : ℚ) = ((2 * j : ℕ) : ℚ) := by rw [h2]
          push_cast at this; linarith
        push_cast
        rw [this]; ring
  · obtain ⟨r, rfl⟩ : ∃ r, m = 2 * (j + 1) + r := ⟨m - 2 * (j + 1), by omega⟩
    rw [show 2 * (j + 1) + r + 2 = 2 * (j + 1) + (r + 2) by ring,
      show 2 * (j + 1) + r + 1 = 2 * (j + 1) + (r + 1) by ring, Fform, Fform, Fform,
      show 2 * (j + 1) + (r + 1) = 2 * j + (r + 3) by ring, Fform]
    have h1 : ((2 * (j + 1) + (r + 2)).factorial : ℚ) =
        (2 * j + r + 4) * (2 * j + r + 3) * (2 * j + r + 2).factorial := by
      rw [show 2 * (j + 1) + (r + 2) = (2 * j + r + 2) + 2 by ring, fs2]; push_cast; ring
    have h2 : ((2 * j + (r + 3)).factorial : ℚ) = (2 * j + r + 3) * (2 * j + r + 2).factorial := by
      rw [show 2 * j + (r + 3) = (2 * j + r + 2) + 1 by ring, fs]; push_cast; ring
    have h3 : ((2 * (j + 1) + r).factorial : ℚ) = (2 * j + r + 2).factorial := by
      rw [show 2 * (j + 1) + r = 2 * j + r + 2 by ring]
    have hX : ((2 * j + r + 2).factorial : ℚ) ≠ 0 := by positivity
    have hr : (r.factorial : ℚ) ≠ 0 := by positivity
    rw [h1, h2, h3, fs3 r, fs2 r, fs r, hj]
    push_cast
    field_simp
    ring


def T (n : ℕ) : ℚ := ∑ k ∈ range (n + 1), F n k

lemma T_rec (m : ℕ) : (m + 2 : ℚ) * T (m + 2) = (2 * m + 3) * T (m + 1) + 3 * (m + 1) * T m := by
  have e1 : T (m + 1) = ∑ k ∈ range (m + 3), F (m + 1) k := by
    unfold T; rw [Finset.sum_range_succ _ (m + 2), F_zero (m + 1) (m + 2) (by omega), add_zero]
  have e0 : T m = ∑ k ∈ range (m + 3), F m k := by
    unfold T
    rw [Finset.sum_range_succ _ (m + 2), Finset.sum_range_succ _ (m + 1),
      F_zero m (m + 1) (by omega), F_zero m (m + 2) (by omega), add_zero, add_zero]
  let G : ℕ → ℚ := fun k => if k = 0 then 0 else -4 * ((m : ℚ) + 3 - 2 * k) * F (m + 1) (k - 1)
  have tele : ∀ k, (m + 2 : ℚ) * F (m + 2) k - (2 * m + 3) * F (m + 1) k - 3 * (m + 1) * F m k =
      G (k + 1) - G k := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [G, if_neg (show (0 : ℕ) + 1 ≠ 0 by omega), if_pos rfl, zero_add, Nat.sub_self, F0]
      push_cast; ring
    · have := wz m k hk
      simp only [G, if_neg (show k + 1 ≠ 0 by omega), if_neg (show k ≠ 0 by omega),
        Nat.add_sub_cancel]
      push_cast
      linarith
  have hs := Finset.sum_range_sub G (m + 3)
  have hG : G (m + 3) = 0 := by
    simp only [G, if_neg (show m + 3 ≠ 0 by omega)]
    rw [F_zero (m + 1) (m + 3 - 1) (by omega)]; ring
  have hG0 : G 0 = 0 := by simp [G]
  have key : ∑ k ∈ range (m + 3), ((m + 2 : ℚ) * F (m + 2) k - (2 * m + 3) * F (m + 1) k -
      3 * (m + 1) * F m k) = 0 := by
    rw [Finset.sum_congr rfl (fun k _ => tele k), hs, hG, hG0, sub_zero]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← e1, ← e0] at key
  unfold T at key ⊢
  linarith

lemma reindex (g : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (if Even k then g (k / 2) else 0) = ∑ i ∈ range (n / 2 + 1), g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd (n + 1) with he | ho
    · have h' : (n + 1) / 2 = n / 2 + 1 := by obtain ⟨t, ht⟩ := he; omega
      rw [if_pos he, h']
      simp only [Finset.sum_range_succ]
    · rw [if_neg (Nat.not_even_iff_odd.2 ho), add_zero,
        show (n + 1) / 2 = n / 2 by obtain ⟨t, ht⟩ := ho; omega]

lemma Fg (n i : ℕ) (h : 2 * i ≤ n) :
    F n i = (n.factorial : ℚ) / (((n - 2 * i).factorial : ℚ) * (i.factorial : ℚ) * (i.factorial : ℚ)) := by
  unfold F
  rw [Nat.cast_choose ℚ h, Nat.cast_choose ℚ (by omega : i ≤ 2 * i), show 2 * i - i = i by omega]
  have h1 : ((2 * i).factorial : ℚ) ≠ 0 := by positivity
  field_simp

lemma a_eq (n : ℕ) : (a n : ℚ) = 2 ^ n + T n := by
  have hsub : Finset.range (n / 2 + 1) ⊆ Finset.range (n + 1) := by
    intro x hx; simp only [Finset.mem_range] at hx ⊢; omega
  unfold a T
  push_cast
  congr 1
  rw [← Finset.sum_subset hsub (fun i hi hni => by
    simp only [Finset.mem_range] at hi hni
    exact F_zero n i (by omega))]
  rfl

theorem main' : ∀ n : ℕ, 4 ≤ n →
      (n : ℤ) * a n +
      (-6 * (n : ℤ) + 5) * a (n - 1) +
      (9 * (n : ℤ) - 17) * a (n - 2) +
      4 * ((n : ℤ) - 1) * a (n - 3) +
      12 * (-(n : ℤ) + 3) * a (n - 4) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [a_eq, a_eq, a_eq, a_eq, a_eq]
  have r2 := T_rec (m + 2)
  have r1 := T_rec (m + 1)
  have r0 := T_rec m
  push_cast at r2 r1 r0 ⊢
  linear_combination r2 - 4 * r1 + 4 * r0

end OMA.A081669Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a081669.main := OMA.A081669Proof.main'
