import OMAStatements.S_mse_4848183

open OMA.S_mse_4848183

private def witness : Fin 3 → Fin 3 → Fin 3 → Fin 12 × ℚ
  | 0, 0, 0 => (0, 0)
  | 0, 0, 1 => (2, 0)
  | 0, 0, 2 => (10, 1 / 2)
  | 0, 1, 0 => (0, 1 / 4)
  | 0, 1, 1 => (2, 1 / 2)
  | 0, 1, 2 => (10, 1 / 4)
  | 0, 2, 0 => (0, 1 / 2)
  | 0, 2, 1 => (2, 1)
  | 0, 2, 2 => (10, 0)
  | 1, 0, 0 => (6, 1)
  | 1, 0, 1 => (11, 1 / 2)
  | 1, 0, 2 => (8, 0)
  | 1, 1, 0 => (6, 1 / 2)
  | 1, 1, 1 => (3, 1 / 2)
  | 1, 1, 2 => (8, 1 / 2)
  | 1, 2, 0 => (6, 0)
  | 1, 2, 1 => (1, 1 / 2)
  | 1, 2, 2 => (8, 1)
  | 2, 0, 0 => (9, 1)
  | 2, 0, 1 => (4, 0)
  | 2, 0, 2 => (1, 1)
  | 2, 1, 0 => (5, 0)
  | 2, 1, 1 => (3, 1)
  | 2, 1, 2 => (5, 1)
  | 2, 2, 0 => (11, 1)
  | 2, 2, 1 => (4, 1)
  | 2, 2, 2 => (7, 1)

private lemma ends_val :
    ends 0 = ((0, 0, 0), (0, 4, 0)) ∧ ends 1 = ((0, 4, 0), (2, 0, 2)) ∧
    ends 2 = ((0, 0, 1), (0, 2, 1)) ∧ ends 3 = ((0, 1, 1), (2, 1, 1)) ∧
    ends 4 = ((2, 0, 1), (2, 2, 1)) ∧ ends 5 = ((2, 1, 0), (2, 1, 2)) ∧
    ends 6 = ((1, 2, 0), (1, 0, 0)) ∧ ends 7 = ((1, 0, 0), (2, 2, 2)) ∧
    ends 8 = ((1, 0, 2), (1, 2, 2)) ∧ ends 9 = ((1, 2, 2), (2, 0, 0)) ∧
    ends 10 = ((0, 2, 2), (0, -2, 2)) ∧ ends 11 = ((0, -2, 2), (2, 2, 0)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma witness_ok : ∀ x y z : Fin 3,
    let w := witness x y z
    0 ≤ w.2 ∧ w.2 ≤ 1 ∧ pointOn w.1 w.2 = ((x.val : ℚ), (y.val : ℚ), (z.val : ℚ)) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := ends_val
  intro x y z
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp only [witness, pointOn, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11,
      Prod.mk.injEq] <;>
    norm_num

theorem OMA.solution : type_of% @OMA.S_mse_4848183.main :=
  fun x y z => ⟨(witness x y z).1, (witness x y z).2, witness_ok x y z⟩
