import OMAStatements.S_mse_2271294
import Mathlib

open OMA.S_mse_2271294

theorem cost_append {V : Type} (D : V → V → ℝ) (f y : V) :
    ∀ (xs : List V) (x : V), cost D f x (xs ++ [y]) = cost D y x xs + D y f := by
  intro xs
  induction xs with
  | nil => intro x; simp [cost]
  | cons z zs ih =>
    intro x
    simp only [List.cons_append, cost, ih]
    ring

theorem cost_reverse {V : Type} (D : V → V → ℝ) (hs : ∀ a b, D a b = D b a) :
    ∀ (xs : List V) (x f : V), cost D f x xs.reverse = cost D x f xs := by
  intro xs
  induction xs with
  | nil => intro x f; simp [cost, hs]
  | cons y ys ih =>
    intro x f
    rw [List.reverse_cons, cost_append, ih, cost, hs y f]
    ring

theorem OMA.solution : type_of% @OMA.S_mse_2271294.main := by
  intro V D hs depot u v hne xs hu hv
  obtain ⟨a, r, rfl⟩ := List.append_of_mem hu
  rw [List.mem_append, List.mem_cons] at hv
  rcases hv with hv | hv | hv
  · obtain ⟨b, c, rfl⟩ := List.append_of_mem hv
    refine ⟨(b ++ v :: c ++ u :: r).reverse, List.reverse_perm _, ?_, cost_reverse D hs _ _ _⟩
    refine ⟨r.reverse, c.reverse, b.reverse, ?_⟩
    simp
  · exact absurd hv.symm hne
  · obtain ⟨b, c, rfl⟩ := List.append_of_mem hv
    exact ⟨_, List.Perm.refl _, ⟨a, b, c, rfl⟩, rfl⟩
