import OMAStatements.S_mo_440333
import Mathlib

open OMA.S_mo_440333

/-- The indicator of `0`. -/
noncomputable def OMA.f440333 : ℕ → ℝ := fun n => if n = 0 then 1 else 0

theorem OMA.fix440333 : H OMA.f440333 = OMA.f440333 := by
  funext s
  unfold H
  cases s with
  | zero =>
    rw [tsum_eq_single 0 (fun n hn => by simp [OMA.f440333, hn])]
  | succ k =>
    have h0 : ∀ n : ℕ, OMA.f440333 (k + 1 + n) = 0 := fun n => by simp [OMA.f440333]
    simp only [h0, tsum_zero]
    simp [OMA.f440333]

theorem OMA.solution : type_of% @OMA.S_mo_440333.main := by
  have hsupp : (Function.support OMA.f440333).Finite := by
    refine (Set.finite_singleton 0).subset ?_
    intro n hn
    by_contra h0
    exact hn (by simp [OMA.f440333, show n ≠ 0 from h0])
  have hiter : ∀ k : ℕ, H^[k] OMA.f440333 = OMA.f440333 :=
    fun k => Function.iterate_fixed OMA.fix440333 k
  have hf0 : OMA.f440333 0 = 1 := by simp [OMA.f440333]
  constructor
  · intro h
    have h1 := h OMA.f440333 hsupp 3 (by norm_num) 0
    rw [hiter 3, hf0] at h1
    have h2 : ∀ n : ℕ, (((n + 1).choose (3 - 1) : ℕ) : ℝ) * OMA.f440333 (0 + n) = 0 := by
      intro n
      cases n with
      | zero => simp
      | succ m => simp [OMA.f440333]
    simp only [h2, tsum_zero] at h1
    norm_num at h1
  · intro h
    have h1 := h OMA.f440333 hsupp
    rw [hiter 3, hiter 2, OMA.fix440333, hf0] at h1
    have h2 : ∀ n : ℕ, (n : ℝ) ^ 2 * OMA.f440333 n = 0 := by
      intro n
      cases n with
      | zero => simp
      | succ m => simp [OMA.f440333]
    simp only [h2, tsum_zero] at h1
    norm_num at h1
