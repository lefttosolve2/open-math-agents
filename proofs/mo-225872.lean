import OMAStatements.S_mo_225872

namespace PolygonDistances

open OMA.S_mo_225872

noncomputable def point (x y : ℝ) : Point := WithLp.toLp 2 ![x, y, 0]

noncomputable def P : Fin 4 → Point := ![point 0 0, point 0 1, point 1 4, point 5 0]
noncomputable def Q : Fin 4 → Point := ![point 0 0, point 0 1, point 1 5, point 4 4]

lemma injectivePQ : Function.Injective P ∧ Function.Injective Q := by
  constructor <;> intro i j h
  all_goals
    have hx := congrArg (fun p : Point => p 0) h
    have hy := congrArg (fun p : Point => p 1) h
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | norm_num [P, Q, point, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.cons_val_three] at hx <;>
      norm_num [P, Q, point, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.cons_val_three] at hy

lemma calculations :
    distanceData P = ([1, 17, 25, 10, 26, 32] : List ℝ) ∧
    distanceData Q = ([1, 26, 32, 17, 25, 10] : List ℝ) ∧
    squaredDistance (P 0) (P 1) = 1 ∧ squaredDistance (P 1) (P 2) = 10 ∧
    (∀ i j k : Fin 4, squaredDistance (Q i) (Q j) = 1 →
      squaredDistance (Q j) (Q k) = 10 → False) := by
  have edges : edgeIndices 4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try rw [distanceData, edges]
  all_goals try (intro i j k h₁ h₂; fin_cases j <;> fin_cases i)
  all_goals norm_num [squaredDistance, Fin.sum_univ_three, P, Q, point, PiLp.toLp_apply,
    Matrix.cons_val_two, Matrix.cons_val_three] at *
  all_goals
    fin_cases k <;> norm_num [squaredDistance, Fin.sum_univ_three, Q, point, PiLp.toLp_apply,
      Matrix.cons_val_two, Matrix.cons_val_three] at h₂

end PolygonDistances

open OMA.S_mo_225872 PolygonDistances in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225872.main) := by
  intro h
  obtain ⟨hp, hq, h₁, h₂, impossible⟩ := calculations
  have perm : ([1, 17, 25, 10, 26, 32] : List ℕ).Perm [1, 26, 32, 17, 25, 10] := by decide
  have dataEq : distanceData P = distanceData Q := by
    rw [hp, hq]
    apply Quot.sound
    change List.Perm _ _
    simpa using perm.map (fun n : ℕ => (n : ℝ))
  obtain ⟨σ, R, t, _, eqn⟩ := h 4 (by decide) P Q injectivePQ.1 injectivePQ.2 dataEq
  have dist (x y : Point) : squaredDistance x y = ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hd (i j : Fin 4) : squaredDistance (Q (σ i)) (Q (σ j)) =
      squaredDistance (P i) (P j) := by
    rw [dist, dist, eqn i, eqn j, add_sub_add_right_eq_sub, ← map_sub, R.norm_map]
  exact impossible _ _ _ ((hd 0 1).trans h₁) ((hd 1 2).trans h₂)
