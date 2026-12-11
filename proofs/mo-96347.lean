import OMAStatements.S_mo_96347
import Mathlib

/-!
# Proof of mo-96347

Proves `(weights p n).sum = 1` and `entropy (weights p n) = n * H(p)` for
`0 < p < 1` by induction on `n`, using additivity of `entropy` over `++`
and scaling under `(c * ·)`.
-/

open OMA.S_mo_96347

private lemma entropy_append (l₁ l₂ : List ℝ) :
    entropy (l₁ ++ l₂) = entropy l₁ + entropy l₂ := by
  induction l₁ with
  | nil => simp [entropy]
  | cons x xs ih => simp [entropy, ih, add_assoc]

private lemma entropy_map_mul {c : ℝ} (hc : 0 < c) (l : List ℝ)
    (hl : ∀ x ∈ l, 0 ≤ x) :
    entropy (l.map (c * ·)) = c * entropy l - (c * Real.log c) * l.sum := by
  induction l with
  | nil => simp [entropy]
  | cons x xs ih =>
      have hx : 0 ≤ x := hl x (by simp)
      have hxs : ∀ y ∈ xs, 0 ≤ y := fun y hy => hl y (by simp [hy])
      rw [List.map_cons, entropy, entropy, List.sum_cons, ih hxs]
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · simp
      · rw [Real.log_mul (ne_of_gt hc) (ne_of_gt hx_pos)]
        ring

private lemma weights_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    ∀ x ∈ weights p n, 0 ≤ x := by
  induction n with
  | zero =>
      intro x hx
      simp [weights] at hx
      subst hx
      norm_num
  | succ n ih =>
      intro x hx
      simp only [weights, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact mul_nonneg (by linarith) (ih y hy)
      · exact mul_nonneg hp (ih y hy)

private lemma sum_map_mul (c : ℝ) (l : List ℝ) :
    (l.map (c * ·)).sum = c * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

theorem OMA.solution : type_of% @OMA.S_mo_96347.main := by
  intro p hp hp' n
  induction n with
  | zero => simp [weights, entropy]
  | succ n ih =>
      obtain ⟨hsum, hent⟩ := ih
      have hnn := weights_nonneg (le_of_lt hp) (le_of_lt hp') n
      have h1p : 0 < 1 - p := by linarith
      constructor
      · rw [weights, List.sum_append, sum_map_mul, sum_map_mul, hsum]
        ring
      · rw [weights, entropy_append, entropy_map_mul h1p _ hnn, entropy_map_mul hp _ hnn,
          hsum, hent]
        push_cast
        ring
