import OMAStatements.S_mo_363058
import Mathlib

namespace H363058
open OMA.S_mo_363058

lemma key {n : ℕ} (r : ℝ) (x : Fin n → Bool) (i : Fin n) :
    ∑ y : Fin n → Bool, (∏ j : Fin n, if j = i then B (x j) (y j) else A (x j) (y j)) * v r y
      = if (∀ j, j ≠ i → x j = false) then v r (Function.update dark i (!x i)) else 0 := by
  rw [Finset.sum_eq_single (Function.update dark i (!x i))]
  · split_ifs with h
    · rw [Finset.prod_eq_one, one_mul]
      intro j _
      by_cases hj : j = i
      · subst hj; simp [B]
      · simp [hj, A, h j hj, Function.update, dark]
    · push Not at h
      obtain ⟨j, hj, hx⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ j)]
      · simp
      · simp [hj, A, hx]
  · intro y _ hy
    have : ∃ j, (if j = i then B (x j) (y j) else A (x j) (y j)) = 0 := by
      by_contra hc
      push Not at hc
      apply hy
      funext j
      have := hc j
      by_cases hj : j = i
      · subst hj; simp only [if_true] at this; simp [B] at this; simp [Function.update]; cases h1 : x j <;> cases h2 : y j <;> simp_all
      · simp only [hj, if_false] at this; simp [A] at this; simp [Function.update, hj, dark, this.2]
    obtain ⟨j, hj⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, zero_mul]
  · simp

end H363058

open OMA.S_mo_363058 in
theorem OMA.solution : type_of% @OMA.S_mo_363058.main := by
  refine ⟨?_, ?_⟩
  · intro h
    have := congrFun (congrFun h false) true
    simp [A, B, Matrix.mul_apply] at this
  intro n hn r hr
  refine ⟨?_, ?_⟩
  · intro h
    have := congrFun h dark
    simp [v] at this
    subst this
    have h0 : (n:ℝ) = 0 := by rw [← hr]; ring
    exact absurd (by exact_mod_cast h0 : n = 0) (by omega)
  funext x
  simp only [Matrix.mulVec, dotProduct, L, Finset.sum_mul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [H363058.key]
  have hot_ne : ∀ i : Fin n, hot i ≠ (dark : Fin n → Bool) := by
    intro i h; have := congrFun h i; simp [hot, dark] at this
  have upd_dark : ∀ i : Fin n, Function.update (dark : Fin n → Bool) i true = hot i := by
    intro i; funext j; by_cases hj : j = i <;> simp [Function.update, hj, hot, dark]
  have vhot : ∀ i : Fin n, v r (hot i) = 1 := by
    intro i; simp [v, hot_ne i]
  by_cases hd : x = dark
  · subst hd
    have : ∀ i : Fin n, (if (∀ j, j ≠ i → (dark : Fin n → Bool) j = false) then
        v r (Function.update dark i (!(dark : Fin n → Bool) i)) else 0) = 1 := by
      intro i
      rw [if_pos (by intro j _; rfl)]
      show v r (Function.update dark i true) = 1
      rw [upd_dark, vhot]
    rw [Finset.sum_congr rfl (fun i _ => this i)]
    simp [v]
    nlinarith [hr]
  by_cases hh : ∃ k, x = hot k
  · obtain ⟨k, rfl⟩ := hh
    rw [Finset.sum_eq_single k]
    · rw [if_pos]
      · have : Function.update (dark : Fin n → Bool) k (!(hot k k)) = dark := by
          funext j; by_cases hj : j = k <;> simp [Function.update, hj, hot, dark]
        rw [this, vhot]; simp [v]
      · intro j hj; simp [hot, hj]
    · intro i _ hik
      rw [if_neg]
      intro h
      have := h k (Ne.symm hik)
      simp [hot] at this
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [v, hd, hh]
    · intro i _
      rw [if_neg]
      intro h
      cases hxi : x i
      · apply hd; funext j; by_cases hj : j = i
        · subst hj; simp [hxi, dark]
        · simp [h j hj, dark]
      · apply hh; refine ⟨i, ?_⟩; funext j; by_cases hj : j = i
        · subst hj; simp [hxi, hot]
        · simp [h j hj, hot, hj]
