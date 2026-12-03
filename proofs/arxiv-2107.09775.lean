import OMAStatements.S_arxiv_2107_09775
import Mathlib

/-!
Write a k for the norm of the k-th iterate of x. All iterates stay in S, so the flare inequality
reads lam * a (k+1) ≤ max (a (k+2)) (a k). Since lam > 1, two consecutive opposite inequalities
force a zero term; hence a decrease propagates backwards and an increase propagates forwards.
Iterating gives the three exponential estimates.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_09775.main := by
  intro E _ A S hS lam hlam flare x hx
  have hl0 : (0 : ℝ) ≤ lam := by linarith
  have hiter : ∀ k : ℕ, A^[k] x ∈ S := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hS ih
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ k, a k = ‖A^[k] x‖ := ⟨_, fun _ => rfl⟩
  have ha0 : ∀ k, 0 ≤ a k := fun k => by rw [ha]; exact norm_nonneg _
  have e : ∀ k, ‖A^[k] x‖ = a k := fun k => (ha k).symm
  have e0 : ‖x‖ = a 0 := (ha 0).symm
  have e1 : ‖A x‖ = a 1 := (ha 1).symm
  have F : ∀ k, lam * a (k + 1) ≤ max (a (k + 2)) (a k) := by
    intro k
    have h := flare _ (hiter k)
    have f1 : A (A^[k] x) = A^[k + 1] x := (Function.iterate_succ_apply' A k x).symm
    have f2 : A (A (A^[k] x)) = A^[k + 2] x := by
      rw [f1]
      exact (Function.iterate_succ_apply' A (k + 1) x).symm
    rw [f2, f1] at h
    rw [ha, ha, ha]
    exact h
  have key : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → lam * u ≤ v → lam * v ≤ u → u ≤ 0 ∧ v ≤ 0 := by
    intro u v hu hv h1 h2
    have g1 := mul_nonneg (sub_nonneg.2 hlam.le) hu
    have g2 := mul_nonneg (sub_nonneg.2 hlam.le) hv
    constructor <;> nlinarith
  have U : ∀ k, lam * a k ≤ a (k + 1) → lam * a (k + 1) ≤ a (k + 2) := by
    intro k h
    rcases le_max_iff.mp (F k) with h' | h'
    · exact h'
    · have hz : a (k + 1) = 0 := le_antisymm (key _ _ (ha0 k) (ha0 (k + 1)) h h').2 (ha0 _)
      rw [hz, mul_zero]
      exact ha0 _
  have D : ∀ k, lam * a (k + 2) ≤ a (k + 1) → lam * a (k + 1) ≤ a k := by
    intro k h
    rcases le_max_iff.mp (F k) with h' | h'
    · have hz : a (k + 1) = 0 :=
        le_antisymm (key _ _ (ha0 (k + 1)) (ha0 (k + 2)) h' h).1 (ha0 _)
      rw [hz, mul_zero]
      exact ha0 _
    · exact h'
  have inc : ∀ m, lam * a m ≤ a (m + 1) → ∀ i, lam * a (m + i) ≤ a (m + i + 1) := by
    intro m h i
    induction i with
    | zero => exact h
    | succ i ih => exact U _ ih
  have G : ∀ m, lam * a m ≤ a (m + 1) → ∀ j : ℕ, lam ^ j * a m ≤ a (m + j) := by
    intro m h j
    induction j with
    | zero => simp
    | succ j ih =>
      calc lam ^ (j + 1) * a m = lam * (lam ^ j * a m) := by ring
        _ ≤ lam * a (m + j) := mul_le_mul_of_nonneg_left ih hl0
        _ ≤ a (m + (j + 1)) := inc m h j
  have P : ∀ d, lam * a (d + 1) ≤ a d → lam ^ (d + 1) * a (d + 1) ≤ a 0 := by
    intro d
    induction d with
    | zero =>
      intro h
      simpa using h
    | succ d ih =>
      intro h
      have h2 := D d h
      calc lam ^ (d + 1 + 1) * a (d + 1 + 1) = lam ^ (d + 1) * (lam * a (d + 1 + 1)) := by ring
        _ ≤ lam ^ (d + 1) * a (d + 1) := mul_le_mul_of_nonneg_left h (pow_nonneg hl0 _)
        _ ≤ a 0 := ih h2
  refine ⟨?_, ?_, ?_⟩
  · intro j hj h
    cases j with
    | zero => omega
    | succ d =>
      rw [e, e, Nat.add_sub_cancel] at h
      rw [e, e0]
      exact P d h
  · intro j _ h
    rw [e0, e1] at h
    rw [e0, e]
    have := G 0 h j
    rwa [zero_add] at this
  · intro n hn
    cases n with
    | zero => omega
    | succ m =>
      rw [e, e, e0]
      by_cases hd : lam * a (m + 1) ≤ a m
      · exact le_max_of_le_right (P m hd)
      · have hu : lam * a (m + 1) ≤ a (m + 2) := by
          rcases le_max_iff.mp (F m) with h' | h'
          · exact h'
          · exact absurd h' hd
        have := G (m + 1) hu (m + 1)
        apply le_max_of_le_left
        rwa [show 2 * (m + 1) = m + 1 + (m + 1) by ring]
