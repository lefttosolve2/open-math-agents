import OMAReductions.R_wpc_dynamic_optimality_R2_H1_R1

-- Credit: @vincentkoc
/-!
Each rotation in the normalization extends the right spine by one and leaves the
inorder list unchanged. Both BSTs therefore reach the same right chain.
This is the classical rotation-distance argument of Čulík and Wood (1982).
-/

open OMA.S_wpc_dynamic_optimality

namespace OMA.S_wpc_dynamic_optimality.RotationDistance

variable {α : Type}

private def chain : List α → Tree α
  | [] => .empty
  | x :: xs => .node .empty x (chain xs)

private def spine : Tree α → ℕ
  | .empty => 0
  | .node _ _ r => spine r + 1

private theorem spine_le (t : Tree α) : spine t ≤ t.inorder.length := by
  induction t with
  | empty => simp [spine, Tree.inorder]
  | node l x r _ ih => simp [spine, Tree.inorder]; omega

private theorem rotate_inorder {t u : Tree α} (h : Rotation t u) :
    t.inorder = u.inorder := by
  induction h <;> simp_all [Tree.inorder, List.append_assoc]

private theorem rotate_back {t u : Tree α} (h : Rotation t u) : Rotation u t := by
  induction h with
  | right => apply Rotation.left
  | left => apply Rotation.right
  | inLeft _ _ _ ih => exact .inLeft _ _ ih
  | inRight _ _ _ ih => exact .inRight _ _ ih

/-- Find the first right-spine vertex with a nonempty left subtree. -/
private theorem extend_or_done (t : Tree α) :
    t = chain t.inorder ∨ ∃ u, Rotation t u ∧ spine u = spine t + 1 := by
  induction t with
  | empty => exact .inl rfl
  | node l x r _ ih =>
    cases l with
    | empty =>
      rcases ih with h | ⟨u, h, hu⟩
      · exact .inl (congrArg (Tree.node .empty x) h)
      · exact .inr ⟨.node .empty x u, .inRight .empty x h, congrArg (· + 1) hu⟩
    | node a y b => exact .inr ⟨_, .right a y b x r, rfl⟩

private inductive Walk {α : Type} : ℕ → Tree α → Tree α → Prop where
  | nil (t) : Walk 0 t t
  | step {j t u v} : Rotation t u → Walk j u v → Walk (j + 1) t v

private theorem append_walk {t u v : Tree α} {i j} (h : Walk i t u) (h' : Walk j u v) :
    Walk (i + j) t v := by
  induction h with
  | nil => simpa using h'
  | step e _ ih => simpa [Nat.succ_add] using Walk.step e (ih h')

private theorem reverse_walk {t u : Tree α} {i} (h : Walk i t u) : Walk i u t := by
  induction h with
  | nil => exact .nil _
  | step e _ ih => exact append_walk ih (.step (rotate_back e) (.nil _))

private theorem normalize (t : Tree α) :
    ∃ m, m ≤ t.inorder.length - spine t ∧ Walk m t (chain t.inorder) := by
  rcases extend_or_done t with h | ⟨u, e, hu⟩
  · exact ⟨0, Nat.zero_le _, by rw [← h]; exact .nil _⟩
  · have he := rotate_inorder e
    have hs := spine_le u
    obtain ⟨m, hm, w⟩ := normalize u
    refine ⟨m + 1, ?_, .step e (by simpa only [he] using w)⟩
    rw [← he, hu] at hm hs
    omega
termination_by t.inorder.length - spine t
decreasing_by
  have hs := spine_le u
  rw [← he, hu] at hs ⊢
  omega

private theorem walk_states {m} {s t : Tree α} (h : Walk m s t) :
    ∃ O : ℕ → Tree α, O 0 = s ∧ O m = t ∧
      (∀ i ≤ m, (O i).inorder = s.inorder) ∧
      (∀ i < m, Rotation (O i) (O (i + 1))) := by
  induction h with
  | nil => exact ⟨fun _ => _, rfl, rfl, by simp, by simp⟩
  | @step j s u t e _ ih =>
    obtain ⟨O, h0, hj, horder, hstep⟩ := ih
    refine ⟨fun i => Nat.casesOn i s O, rfl, hj, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => rfl
      | succ i => exact (horder i (by omega)).trans (rotate_inorder e).symm
    · intro i hi
      cases i with
      | zero => simpa [h0] using e
      | succ i => exact hstep i (by omega)

theorem connect {n} (s t : Tree (Fin n)) (hs : IsBST s) (ht : IsBST t) :
    ∃ (m : ℕ) (O : ℕ → Tree (Fin n)), m ≤ 2 * n ∧ O 0 = s ∧ O m = t ∧
      (∀ i ≤ m, IsBST (O i)) ∧ (∀ i < m, Rotation (O i) (O (i + 1))) := by
  obtain ⟨a, ha, p⟩ := normalize s
  obtain ⟨b, hb, q⟩ := normalize t
  change s.inorder = List.finRange n at hs
  change t.inorder = List.finRange n at ht
  rw [hs] at ha p
  rw [ht] at hb q
  obtain ⟨O, h0, hend, horder, hstep⟩ := walk_states (append_walk p (reverse_walk q))
  refine ⟨a + b, O, ?_, h0, hend, fun i hi => (horder i hi).trans hs, hstep⟩
  simp only [List.length_finRange] at ha hb
  omega

end OMA.S_wpc_dynamic_optimality.RotationDistance

theorem OMA.solution : OMA.R_wpc_dynamic_optimality_R2_H1_R1.H1 :=
  fun _ _ s t hs ht => OMA.S_wpc_dynamic_optimality.RotationDistance.connect s t hs ht
