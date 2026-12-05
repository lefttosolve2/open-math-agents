import OMAStatements.S_oeis_a107667
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open OMA.S_oeis_a107667

private lemma P1 (n m : ℕ) : P n 1 m = 1 := by unfold P; simp

private lemma Pr {n k m : ℕ} (hk : 2 ≤ k) :
    P n k m = (if k < n then P (n - 1) k m else 0) + ((n + m : ℕ) : ℤ) * P n (k - 1) m := by
  conv_lhs => unfold P
  have h1 : ¬k ≤ 1 := by omega
  by_cases h : k < n <;> simp [h1, h]

private lemma Pd (n k m : ℕ) (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    P n k m = (if k < n then P (n - 1) k (m + 1) else 0) +
      ∑ s ∈ Finset.Icc 2 k, P (s - 1) (s - 1) (m + 1) * (((s + m : ℕ) : ℤ) * P (n - s + 1) (k - s + 1) (m + s - 1)) := by
  by_cases hk : k = 1
  · subst hk; simp [P1, show 1 < n by omega]
  have hs : ∀ g : ℕ → ℤ, ∑ s ∈ Finset.Icc 2 k, g s = (∑ s ∈ Finset.Icc 2 (k - 1), g s) + g k := fun g => by
    have e : k = (k - 1) + 1 := by omega
    conv_lhs => rw [e]
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ (k - 1) + 1), ← e]
  rw [Pr (by omega : 2 ≤ k), Pd n (k - 1) m hn (by omega) (by omega), if_pos (by omega : k - 1 < n), mul_add, Finset.mul_sum, hs]
  have ht : P (n - k + 1) (k - k + 1) (m + k - 1) = 1 := by rw [show k - k + 1 = 1 by omega, P1]
  by_cases hlt : k < n
  · rw [if_pos hlt, if_pos hlt, Pd (n - 1) k m (by omega) hk1 (by omega), hs]
    have ht' : P (n - 1 - k + 1) (k - k + 1) (m + k - 1) = 1 := by rw [show k - k + 1 = 1 by omega, P1]
    have hh : (if k < n - 1 then P (n - 1 - 1) k (m + 1) else 0) + ((n + m : ℕ) : ℤ) * P (n - 1) (k - 1) (m + 1) = P (n - 1) k (m + 1) := by
      conv_rhs => rw [Pr (by omega : 2 ≤ k)]
      rw [show (n - 1) + (m + 1) = n + m by omega]
    have hm : (∑ s ∈ Finset.Icc 2 (k - 1), P (s - 1) (s - 1) (m + 1) * (((s + m : ℕ) : ℤ) * P (n - 1 - s + 1) (k - s + 1) (m + s - 1))) +
        ∑ s ∈ Finset.Icc 2 (k - 1), ((n + m : ℕ) : ℤ) * (P (s - 1) (s - 1) (m + 1) * (((s + m : ℕ) : ℤ) * P (n - s + 1) (k - 1 - s + 1) (m + s - 1))) =
        ∑ s ∈ Finset.Icc 2 (k - 1), P (s - 1) (s - 1) (m + 1) * (((s + m : ℕ) : ℤ) * P (n - s + 1) (k - s + 1) (m + s - 1)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := Finset.mem_Icc.mp hs
      have hr := Pr (n := n - s + 1) (k := k - s + 1) (m := m + s - 1) (by omega)
      rw [if_pos (by omega), show (n - s + 1) - 1 = n - 1 - s + 1 by omega, show (k - s + 1) - 1 = k - 1 - s + 1 by omega,
        show (n - s + 1) + (m + s - 1) = n + m by omega] at hr
      rw [hr]; ring
    rw [ht, ht', ← hh, ← hm]; ring
  · obtain rfl : k = n := by omega
    simp only [lt_irrefl, ↓reduceIte, zero_add]
    have hm : ∑ s ∈ Finset.Icc 2 (k - 1), ((k + m : ℕ) : ℤ) * (P (s - 1) (s - 1) (m + 1) * (((s + m : ℕ) : ℤ) * P (k - s + 1) (k - 1 - s + 1) (m + s - 1))) =
        ∑ s ∈ Finset.Icc 2 (k - 1), P (s - 1) (s - 1) (m + 1) * (((s + m : ℕ) : ℤ) * P (k - s + 1) (k - s + 1) (m + s - 1)) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs' := Finset.mem_Icc.mp hs
      have hr := Pr (n := k - s + 1) (k := k - s + 1) (m := m + s - 1) (by omega)
      rw [if_neg (lt_irrefl _), zero_add, show (k - s + 1) - 1 = k - 1 - s + 1 by omega, show (k - s + 1) + (m + s - 1) = k + m by omega] at hr
      rw [hr]; ring
    rw [ht, hm]; ring
termination_by (n, k)
decreasing_by all_goals omega

private def T0 (n k : ℕ) : ℤ := if k ≤ n then ((n : ℤ) + 1) * P (n - k + 1) (n - k + 1) k else 0

private lemma Ts : IsA107667 T0 := ⟨fun _ _ h => if_neg (by omega), fun n k hkn => by
  by_cases hnk : n = k
  · subst hnk; rw [Finset.sum_eq_zero fun j hj => by simp [T0, Nat.not_le.mpr (Finset.mem_range.mp hj)]]; simp [T0, P1]
  simp only [hnk, ↓reduceIte, zero_add]
  have hs : ∑ j ∈ Finset.range (n + 1), T0 n j * T0 j (k + 1) = ∑ j ∈ Finset.Icc (k + 1) n, T0 n j * T0 j (k + 1) :=
    (Finset.sum_subset (fun _ hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega)) fun j hj hn => by
      have := Finset.mem_range.mp hj; simp [T0, show ¬k + 1 ≤ j by exact fun h => hn (Finset.mem_Icc.mpr ⟨h, by omega⟩)]).symm
  rw [hs]; simp only [T0, hkn, ↓reduceIte]
  rw [Pd (n - k + 1) (n - k + 1) k (by omega) (by omega) le_rfl, if_neg (lt_irrefl _), zero_add, Finset.mul_sum]
  refine Finset.sum_nbij (fun s => k + s - 1) (fun _ hs => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hs; omega))
    (fun s1 h1 s2 h2 h => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; dsimp at h; omega)
    (fun j hj => ⟨j - k + 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega), by have := Finset.mem_Icc.mp hj; dsimp; omega⟩)
    fun s hs => by
      have := Finset.mem_Icc.mp hs
      simp only [show k + s - 1 ≤ n by omega, show k + 1 ≤ k + s - 1 by omega, ↓reduceIte,
        show n - k + 1 - s + 1 = n - (k + s - 1) + 1 by omega, show k + s - 1 - (k + 1) + 1 = s - 1 by omega,
        show ((s + k : ℕ) : ℤ) = ((k + s - 1 : ℕ) : ℤ) + 1 by omega]; ring⟩

private lemma Tu {T : ℕ → ℕ → ℤ} (hT : IsA107667 T) (n k : ℕ) : T n k = T0 n k := by
  by_cases hkn : k ≤ n
  · rw [hT.2 n k hkn, Ts.2 n k hkn]; congr 1
    refine Finset.sum_congr rfl fun j hj => ?_; have := Finset.mem_range.mp hj
    by_cases hjk : j < k + 1
    · rw [hT.1 j (k + 1) hjk, Ts.1 j (k + 1) hjk, mul_zero, mul_zero]
    · rw [Tu hT n j, Tu hT j (k + 1)]
  · rw [hT.1 n k (by omega), Ts.1 n k (by omega)]
termination_by (n, n - k)
decreasing_by all_goals omega

theorem OMA.solution : type_of% @OMA.S_oeis_a107667.main := ⟨⟨T0, Ts⟩, fun T hT n m => by
  rw [Tu hT]; simp only [T0, show m ≤ n + m by omega, ↓reduceIte, show n + m - m + 1 = n + 1 by omega]; push_cast; ring⟩
