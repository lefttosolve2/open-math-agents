import OMAStatements.S_mo_440333
import Mathlib

open OMA.S_mo_440333 in
theorem OMA.solution : type_of% @OMA.S_mo_440333.main := by
  set f : ℕ → ℝ := fun n => if n = 0 then 1 else 0 with hf
  have hsupp : (Function.support f).Finite := by
    apply (Set.finite_singleton (0 : ℕ)).subset
    intro n hn
    simp only [Function.mem_support, hf] at hn
    simp only [Set.mem_singleton_iff]
    by_contra h
    exact hn (if_neg h)
  have hH : H f = f := by
    funext s
    unfold H
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp only [zero_add, hf]
      rw [tsum_ite_eq]
      simp
    · have : (fun n : ℕ => f (s + n)) = fun _ => 0 := by
        funext n
        simp only [hf]
        rw [if_neg (by omega)]
      rw [this, tsum_zero]
      simp only [hf]
      rw [if_neg (by omega)]
  have hHk : ∀ k : ℕ, H^[k] f = f := fun k => Function.iterate_fixed hH k
  constructor
  · intro hA
    have h := hA f hsupp 3 (by norm_num) 0
    rw [hHk] at h
    have e : (∑' n : ℕ, (((n + 1).choose (3 - 1) : ℕ) : ℝ) * f (0 + n)) = 0 := by
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        simp [hf, hn]
    rw [e] at h
    simp [hf] at h
  · intro hB
    have h := hB f hsupp
    rw [hHk, hHk, hH] at h
    have e : (∑' n : ℕ, (n : ℝ) ^ 2 * f n) = 0 := by
      have : (fun n : ℕ => (n : ℝ) ^ 2 * f n) = fun _ => 0 := by
        funext n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · simp only [hf]; rw [if_neg (by omega)]; ring
      rw [this, tsum_zero]
    rw [e] at h
    simp [hf] at h
