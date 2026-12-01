import OMAStatements.S_mo_265674
open OMA.S_mo_265674

private def stackRows {p q n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) (C : Matrix (Fin q) (Fin n) ℝ) : Matrix (Fin (p+q)) (Fin n) ℝ := Fin.append A C

private theorem stacked {p q n : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) (C : Matrix (Fin q) (Fin n) ℝ) (x : Fin n → ℝ) :
    (stackRows A C).mulVec x = Fin.append (A.mulVec x) (C.mulVec x) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact congrArg (fun r : Fin n → ℝ => r ⬝ᵥ x) (Fin.append_left A C j)
  · rw [Fin.append_right]
    exact congrArg (fun r : Fin n → ℝ => r ⬝ᵥ x) (Fin.append_right A C j)

theorem OMA.solution : type_of% @OMA.S_mo_265674.main := by
  intro n m p q A B b C D γ
  refine ⟨stackRows (stackRows A C) (-C), stackRows (stackRows B D) (-D),
    Fin.append (Fin.append b γ) (-γ), ?_⟩
  ext z
  simp only [feas, Set.mem_ofPred_eq, stacked, Matrix.neg_mulVec, Pi.le_def, Fin.forall_fin_add,
    Pi.add_apply, Fin.append_left, Fin.append_right, Pi.neg_apply, ← neg_add, neg_le_neg_iff]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨⟨h, fun i => le_of_eq (congrFun e i)⟩, fun i => le_of_eq (congrFun e.symm i)⟩
  · rintro ⟨⟨h, h₁⟩, h₂⟩
    exact ⟨h, funext fun i => le_antisymm (h₁ i) (h₂ i)⟩
