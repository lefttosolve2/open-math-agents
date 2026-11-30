import OMAStatements.S_mo_408352
import Mathlib

open OMA.S_mo_408352 Finset

private def pr (c : ℕ → ZMod 2) : ℕ → ZMod 2
  | 0 => 0
  | 1 => c 0
  | j + 2 => pr c j + c (j + 1)

theorem OMA.solution : type_of% @OMA.S_mo_408352.main := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have po (c : ℕ → ZMod 2) (k : ℕ) : pr c (2 * k + 1) = ∑ m ∈ range (k + 1), c (2 * m) := by
    induction k with
    | zero => simp [pr]
    | succ k ih => rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pr, ih, sum_range_succ _ (k + 1), show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
  have ev (b : ℕ → ZMod 2) (K : ℕ) : evenParity (2 * K + 1) b = ∑ m ∈ range (K + 1), b (2 * m) := by
    induction K with
    | zero => simp [evenParity]
    | succ K ih =>
      unfold evenParity at ih ⊢
      rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ _ (K + 1),
        ite_eq_right_iff.2 (by omega), ite_eq_left_iff.2 (by omega), show 2 * K + 1 + 1 = 2 * (K + 1) by omega, add_zero]
  have key (K : ℕ) (b : ℕ → ZMod 2) (h : ∑ m ∈ range (K + 1), (1 + b (2 * m)) = 0) : reachable (2 * K + 1) b := by
    refine ⟨pr fun t => 1 + b t, fun i hi => ?_⟩
    rcases i with _ | j
    · by_cases hK : 0 + 1 < 2 * K + 1
      · simp only [↓reduceIte, hK, pr]
        exact (by decide : ∀ x : ZMod 2, x + 0 + (1 + x) = 1) (b 0)
      · obtain rfl : K = 0 := by omega
        rw [zero_add, sum_range_one, mul_zero] at h
        simp only [↓reduceIte, hK]
        exact (by decide : ∀ x : ZMod 2, 1 + x = 0 → x + 0 + 0 = 1) (b 0) h
    · rw [ite_eq_right_iff.2 fun e => absurd e (Nat.succ_ne_zero j), Nat.add_sub_cancel]
      by_cases hj : j + 1 + 1 < 2 * K + 1
      · simp only [hj, ↓reduceIte, pr]
        exact (by decide : ∀ x y : ZMod 2, x + y + (y + (1 + x)) = 1) (b (j + 1)) _
      · obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
        obtain rfl : j = 2 * k + 1 := by omega
        simp only [po, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, lt_irrefl, ↓reduceIte]
        rw [sum_range_succ] at h
        exact (by decide : ∀ x y : ZMod 2, y + (1 + x) = 0 → x + y + 0 = 1) (b (2 * (k + 1))) _ h
  refine ⟨fun n b h => ?_, fun n b h => ?_⟩
  · rw [show 4 * n + 1 = 2 * (2 * n) + 1 by omega] at h ⊢
    exact key _ _ (by rw [ev] at h; rw [sum_add_distrib, h, sum_const, card_range, nsmul_eq_mul]; push_cast; simp [h2]; decide)
  · rw [show 4 * n + 3 = 2 * (2 * n + 1) + 1 by omega] at h ⊢
    exact key _ _ (by rw [ev] at h; rw [sum_add_distrib, h, sum_const, card_range, nsmul_eq_mul]; push_cast; simp [h2]; decide)
