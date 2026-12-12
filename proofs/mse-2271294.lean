import OMAStatements.S_mse_2271294
import Mathlib.Tactic

/-!
# Proof for MSE 2271294 (Single precedence constraint in symmetric TSP)

We prove `OMA.S_mse_2271294.main` by showing that reversing the tour preserves its symmetric
cost and swaps the relative order of any two distinct vertices `u ≠ v` in `xs`.
-/

private lemma cost_append_singleton {V : Type} (D : V → V → ℝ) (fin b c : V) (zs : List V) :
    OMA.S_mse_2271294.cost D fin b (zs ++ [c]) =
      OMA.S_mse_2271294.cost D c b zs + D c fin := by
  induction zs generalizing b with
  | nil => simp [OMA.S_mse_2271294.cost]
  | cons z zs ih =>
      simp only [List.cons_append, OMA.S_mse_2271294.cost]
      rw [ih z, add_assoc]

private lemma cost_reverse {V : Type} (D : V → V → ℝ) (hs : ∀ a b, D a b = D b a)
    (start fin : V) (xs : List V) :
    OMA.S_mse_2271294.cost D start fin xs.reverse =
      OMA.S_mse_2271294.cost D fin start xs := by
  induction xs generalizing start fin with
  | nil =>
      simp only [List.reverse_nil, OMA.S_mse_2271294.cost]
      exact hs fin start
  | cons y ys ih =>
      simp only [List.reverse_cons, OMA.S_mse_2271294.cost]
      rw [cost_append_singleton, ih y fin, hs y start, add_comm]

/-- Proves `OMA.S_mse_2271294.main`. -/
theorem OMA.solution : type_of% @OMA.S_mse_2271294.main := by
  intro V D hs depot u v hne xs hu hv
  rcases List.append_of_mem hu with ⟨a, r, rfl⟩
  have hv_mem : v ∈ a ∨ v ∈ r := by
    simp only [List.mem_append, List.mem_cons] at hv
    rcases hv with h | rfl | h
    · exact Or.inl h
    · exact absurd rfl hne
    · exact Or.inr h
  rcases hv_mem with hva | hvr
  · rcases List.append_of_mem hva with ⟨b, c, rfl⟩
    refine ⟨(b ++ v :: c ++ u :: r).reverse, List.reverse_perm _, ?_, ?_⟩
    · refine ⟨r.reverse, c.reverse, b.reverse, ?_⟩
      simp [List.append_assoc]
    · exact cost_reverse D hs depot depot _
  · rcases List.append_of_mem hvr with ⟨b, c, rfl⟩
    exact ⟨a ++ u :: (b ++ v :: c), List.Perm.refl _, ⟨a, b, c, rfl⟩, rfl⟩
