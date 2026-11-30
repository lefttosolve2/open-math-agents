import OMAReductions.R_oeis_a356379_R1
import Mathlib

namespace A5LORI

open OMA.S_oeis_a356379

def src (n i : ℕ) : ℕ :=
  if i < 2 * n then (if i % 2 = 0 then i / 2 else n + 1 + i / 2) else i + 1

lemma row_succ (n i : ℕ) : row (n + 1) i = row n (src n i) := by
  unfold src
  simp only [row]
  by_cases h : i < 2 * n
  · by_cases h2 : i % 2 = 0
    · simp [h, h2, pick]
    · simp [h, h2, pick]
  · simp [h]

lemma src_inj (n : ℕ) : Function.Injective (src n) := by
  intro i j hij
  unfold src at hij
  split_ifs at hij <;> omega

lemma row_inj : ∀ n, Function.Injective (row n)
  | 0 => by
    intro i j h
    simp only [row] at h
    omega
  | n + 1 => by
    intro i j h
    rw [row_succ, row_succ] at h
    exact src_inj n (row_inj n h)

lemma row_zero_eq : ∀ n, 1 ≤ n → row n 0 = 2
  | 0, h => absurd h (by norm_num)
  | 1, _ => by simp [row]
  | n + 2, _ => by
    rw [row_succ]
    have : src (n + 1) 0 = 0 := by simp [src]
    rw [this]
    exact row_zero_eq (n + 1) (by omega)

end A5LORI

theorem OMA.solution : OMA.R_oeis_a356379_R1.H2 := by
  intro n hn
  unfold OMA.S_oeis_a356379.d at hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp [OMA.S_oeis_a356379.row] at hn
  · have h1 := A5LORI.row_zero_eq n hpos
    have h2 := A5LORI.row_inj n (hn.trans h1.symm)
    omega
