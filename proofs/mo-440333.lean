import OMAStatements.S_mo_440333
import Mathlib

open OMA.S_mo_440333

theorem OMA.solution : type_of% @OMA.S_mo_440333.main := by
  set f : ℕ → ℝ := fun n => if n = 0 then 1 else 0 with hf
  have hfin : (Function.support f).Finite := by
    refine (Set.finite_singleton 0).subset (fun n hn => ?_)
    simp only [Function.mem_support, hf, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn
    exact hn.1
  have hH : H f = f := by
    funext s
    unfold H
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp only [zero_add, hf]
      rw [tsum_ite_eq]
      simp
    · have : (fun n => f (s + n)) = fun _ => 0 := by
        funext n
        simp only [hf]
        rw [if_neg (by omega)]
      rw [this, tsum_zero]
      simp only [hf]
      rw [if_neg (by omega)]
  have hiter : ∀ k, H^[k] f = f := fun k => Function.iterate_fixed hH k
  refine ⟨fun hA => ?_, fun hB => ?_⟩
  · have h := hA f hfin 3 (by norm_num) 0
    rw [hiter] at h
    have hz : (fun n : ℕ => (((n + 1).choose (3 - 1) : ℕ) : ℝ) * f (0 + n)) = fun _ => 0 := by
      funext n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · simp only [hf]
        rw [if_neg (by omega)]
        simp
    rw [hz, tsum_zero] at h
    simp [hf] at h
  · have h := hB f hfin
    rw [hiter, hiter, hH] at h
    have hz : (fun n : ℕ => (n : ℝ) ^ 2 * f n) = fun _ => 0 := by
      funext n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · simp only [hf]
        rw [if_neg (by omega)]
        simp
    rw [hz, tsum_zero] at h
    simp [hf] at h
