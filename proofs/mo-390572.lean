import OMAStatements.S_mo_390572

open OMA.S_mo_390572

namespace OMA.P_mo_390572

open Finset

lemma floor_diff_of_eq (a b : ℝ) (c : ℤ) (h : a - b = c) : ⌊a⌋ - ⌊b⌋ = c := by
  have : a = b + c := by linarith
  rw [this, Int.floor_add_intCast]
  ring

lemma floor_diff_01 (a b : ℝ) (h0 : 0 ≤ a - b) (h1 : a - b ≤ 1) :
    ⌊a⌋ - ⌊b⌋ = 0 ∨ ⌊a⌋ - ⌊b⌋ = 1 := by
  have e1 : ⌊b⌋ ≤ ⌊a⌋ := Int.floor_mono (by linarith)
  have e2 : ⌊a⌋ ≤ ⌊b + 1⌋ := Int.floor_mono (by linarith)
  rw [Int.floor_add_one] at e2
  omega

lemma sum_Ico_sub' (f : ℕ → ℝ) {l r : ℕ} (h : l ≤ r) :
    ∑ j ∈ Ico l r, f j = ∑ j ∈ range r, f j - ∑ j ∈ range l, f j :=
  Finset.sum_Ico_eq_sub f h

lemma sum_Ico_sub'' (f : ℕ → ℤ) {l r : ℕ} (h : l ≤ r) :
    ∑ j ∈ Ico l r, f j = ∑ j ∈ range r, f j - ∑ j ∈ range l, f j :=
  Finset.sum_Ico_eq_sub f h

end OMA.P_mo_390572

open OMA.P_mo_390572 in
theorem OMA.solution : type_of% @OMA.S_mo_390572.main := by
  intro m n rows hrows x q hx hrow hsum
  set S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, x j with hS
  refine ⟨fun j => ⌊S (j + 1)⌋ - ⌊S j⌋, ?_, ?_, ?_⟩
  · intro j hj
    have hxj := hx j hj
    have : S (j + 1) - S j = x j := by
      simp only [hS, Finset.sum_range_succ]; ring
    exact floor_diff_01 _ _ (by rw [this]; exact hxj.1) (by rw [this]; exact hxj.2)
  · have tel : ∀ k, ∑ j ∈ Finset.range k, (⌊S (j + 1)⌋ - ⌊S j⌋) = ⌊S k⌋ - ⌊S 0⌋ :=
      fun k => Finset.sum_range_sub (fun i => ⌊S i⌋) k
    have hS0 : S 0 = 0 := by simp [hS]
    have hSn : S n = q := hsum
    intro i
    obtain ⟨l, r, hlr, hrn, hcase⟩ := hrows i
    have hi := hrow i
    have hsub : Finset.Ico l r ⊆ Finset.range n := by
      intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
    rcases hcase with h | h
    · rw [h] at hi ⊢
      rw [sum_Ico_sub' x hlr] at hi
      rw [sum_Ico_sub'' _ hlr, tel, tel]
      have := floor_diff_of_eq (S r) (S l) 1 (by simpa [hS] using hi)
      omega
    · rw [h] at hi ⊢
      rw [Finset.sum_sdiff_eq_sub hsub, sum_Ico_sub' x hlr] at hi
      rw [Finset.sum_sdiff_eq_sub hsub, sum_Ico_sub'' _ hlr, tel, tel, tel]
      have h1 : S r - S l = ((q - 1 : ℤ) : ℝ) := by
        push_cast
        have : S n - (S r - S l) = 1 := by simpa [hS] using hi
        linarith
      have := floor_diff_of_eq (S r) (S l) (q - 1) h1
      have h2 : ⌊S n⌋ = q := by rw [hSn, Int.floor_intCast]
      have h3 : ⌊S 0⌋ = 0 := by rw [hS0, Int.floor_zero]
      omega
  · have := Finset.sum_range_sub (fun i => ⌊S i⌋) n
    rw [this]
    have hS0 : S 0 = 0 := by simp [hS]
    have hSn : S n = q := hsum
    rw [hSn, hS0, Int.floor_intCast, Int.floor_zero]
    ring
