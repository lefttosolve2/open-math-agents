import OMAStatements.S_mse_2271294
import Mathlib

namespace OMA.P_mse_2271294
open OMA.S_mse_2271294

/-- Total length of consecutive steps along a list. -/
def P {V : Type} (D : V → V → ℝ) : List V → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: l => D x y + P D (y :: l)

theorem cost_eq {V : Type} (D : V → V → ℝ) (f : V) : ∀ (x : V) (l : List V),
    cost D f x l = P D (x :: (l ++ [f])) := by
  intro x l
  induction l generalizing x with
  | nil => simp [cost, P]
  | cons y l ih => simp [cost, P, ih]

theorem P_append {V : Type} (D : V → V → ℝ) : ∀ (l : List V) (x y : V),
    P D (l ++ [x, y]) = P D (l ++ [x]) + D x y := by
  intro l
  induction l with
  | nil => intro x y; simp [P]
  | cons a l ih =>
    intro x y
    cases l with
    | nil => simp [P]
    | cons b l =>
      have := ih x y
      simp only [List.cons_append] at this ⊢
      simp only [P]
      rw [this]; ring

theorem P_rev {V : Type} (D : V → V → ℝ) (hs : ∀ a b, D a b = D b a) :
    ∀ l : List V, P D l.reverse = P D l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        P_append, ← List.reverse_cons, ih]
      simp only [P]
      rw [hs]; ring

theorem cost_rev {V : Type} (D : V → V → ℝ) (hs : ∀ a b, D a b = D b a) (d : V) (xs : List V) :
    cost D d d xs.reverse = cost D d d xs := by
  rw [cost_eq, cost_eq, ← P_rev D hs (d :: (xs ++ [d]))]
  simp

end OMA.P_mse_2271294

open OMA.S_mse_2271294 OMA.P_mse_2271294 in
theorem OMA.solution : type_of% @OMA.S_mse_2271294.main := by
  intro V D hs depot u v hne xs hu hv
  obtain ⟨a, r, rfl⟩ := List.append_of_mem hu
  rcases List.mem_append.mp hv with hva | hvr
  · obtain ⟨b, c, rfl⟩ := List.append_of_mem hva
    refine ⟨(b ++ v :: c ++ u :: r).reverse, List.reverse_perm _, ?_, cost_rev D hs depot _⟩
    refine ⟨r.reverse, c.reverse, b.reverse, ?_⟩
    simp
  · rcases List.mem_cons.mp hvr with h | hvr'
    · exact absurd h.symm hne
    · obtain ⟨b, c, rfl⟩ := List.append_of_mem hvr'
      exact ⟨_, List.Perm.refl _, ⟨a, b, c, rfl⟩, rfl⟩
