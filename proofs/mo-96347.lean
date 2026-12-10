import OMAStatements.S_mo_96347
import Mathlib

namespace OMA96347

open OMA.S_mo_96347

theorem ent_append (l₁ l₂ : List ℝ) : entropy (l₁ ++ l₂) = entropy l₁ + entropy l₂ := by
  induction l₁ with
  | nil => simp [entropy]
  | cons x xs ih => simp only [List.cons_append, entropy, ih]; ring

theorem ent_map (c : ℝ) (hc : 0 < c) (l : List ℝ) (hl : ∀ x ∈ l, 0 < x) :
    entropy (l.map (c * ·)) = -c * Real.log c * l.sum + c * entropy l := by
  induction l with
  | nil => simp [entropy]
  | cons x xs ih =>
    have hx : 0 < x := hl x (by simp)
    have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hl y (by simp [hy])
    simp only [List.map_cons, entropy, List.sum_cons, ih hxs]
    rw [Real.log_mul hc.ne' hx.ne']
    ring

theorem wpos (p : ℝ) (hp : 0 < p) (hp' : p < 1) (n : ℕ) : ∀ x ∈ weights p n, 0 < x := by
  induction n with
  | zero => simp [weights]
  | succ n ih =>
    intro x hx
    simp only [weights, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · exact mul_pos (by linarith) (ih y hy)
    · exact mul_pos hp (ih y hy)

theorem wsum (p : ℝ) (n : ℕ) : (weights p n).sum = 1 := by
  induction n with
  | zero => simp [weights]
  | succ n ih =>
    show ((weights p n).map ((1-p)*·) ++ (weights p n).map (p*·)).sum = 1
    rw [List.sum_append, List.sum_map_mul_left, List.sum_map_mul_left, List.map_id', ih]
    ring

end OMA96347

open OMA.S_mo_96347 in
theorem OMA.solution : type_of% @OMA.S_mo_96347.main := by
  intro p hp hp' n
  refine ⟨OMA96347.wsum p n, ?_⟩
  induction n with
  | zero => simp [weights, entropy]
  | succ n ih =>
    have hpos := OMA96347.wpos p hp hp' n
    simp only [weights]
    rw [OMA96347.ent_append, OMA96347.ent_map _ (by linarith) _ hpos,
      OMA96347.ent_map _ hp _ hpos, OMA96347.wsum, ih]
    push_cast
    ring
