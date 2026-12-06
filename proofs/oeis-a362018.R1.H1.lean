import OMAReductions.R_oeis_a362018_R1

namespace OMA.P_oeis_a362018_R1_H1

private def sublistBool : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then sublistBool xs ys else sublistBool (x :: xs) ys

private lemma sublistBool_cons_and_tail :
    ∀ (l₂ l₁ : List ℕ),
      (∀ a, sublistBool l₁ l₂ = true → sublistBool l₁ (a :: l₂) = true) ∧
      (∀ x xs, l₁ = x :: xs → sublistBool (x :: xs) l₂ = true → sublistBool xs l₂ = true) := by
  intro l₂
  induction l₂ with
  | nil =>
      intro l₁
      refine ⟨fun a h => ?_, fun x xs _ h => ?_⟩
      · cases l₁ with
        | nil => rfl
        | cons x xs => simp [sublistBool] at h
      · simp [sublistBool] at h
  | cons y ys ih =>
      have htail : ∀ (l₁ : List ℕ) (x : ℕ) (xs : List ℕ),
          l₁ = x :: xs → sublistBool (x :: xs) (y :: ys) = true → sublistBool xs (y :: ys) = true := by
        intro l₁ x xs _ h
        dsimp [sublistBool] at h
        by_cases hxy : (x == y) = true
        · simp only [hxy, ↓reduceIte] at h
          exact (ih xs).1 y h
        · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h
          exact (ih xs).1 y ((ih (x :: xs)).2 x xs rfl h)
      intro l₁
      refine ⟨fun a h => ?_, htail l₁⟩
      cases l₁ with
      | nil => rfl
      | cons x xs =>
          dsimp [sublistBool]
          by_cases hxa : (x == a) = true
          · simp only [hxa, ↓reduceIte]
            exact htail (x :: xs) x xs rfl h
          · simp only [hxa, Bool.false_eq_true, ↓reduceIte]
            exact h

private lemma sublistBool_of_sublist {l₁ l₂ : List ℕ} (h : l₁.Sublist l₂) :
    sublistBool l₁ l₂ = true := by
  induction h with
  | slnil => rfl
  | cons a _ ih => exact (sublistBool_cons_and_tail _ _).1 a ih
  | cons_cons a _ ih =>
      simp only [sublistBool, beq_self_eq_true, ↓reduceIte]
      exact ih

private lemma not_sublist_of_sublistBool_false {l₁ l₂ : List ℕ}
    (h : sublistBool l₁ l₂ = false) : ¬ l₁.Sublist l₂ := by
  intro hsub
  have := sublistBool_of_sublist hsub
  rw [h] at this
  cases this

private lemma not_sublist_327 :
    ¬ (Nat.digits 10 (327 ^ 2)).Sublist (Nat.digits 10 (2 ^ 327)) := by
  have hpow : (2 : ℕ) ^ 327 = 2 ^ 200 * 2 ^ 127 := by rw [← pow_add]
  rw [hpow]
  apply not_sublist_of_sublistBool_false
  decide

end OMA.P_oeis_a362018_R1_H1

theorem OMA.solution : OMA.R_oeis_a362018_R1.H1 := by
  exact OMA.P_oeis_a362018_R1_H1.not_sublist_327
