import OMAStatements.S_mse_4848183

/-!
# Proof of MSE 4848183

Explicit witness assignment `(i, t) ∈ Fin 12 × [0, 1]` covering each of the 27 grid points
`(x, y, z) ∈ {0, 1, 2}³` via the twelve listed rational segments.
-/

namespace OMA.S_mse_4848183.Proof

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

end OMA.S_mse_4848183.Proof

theorem OMA.solution : type_of% @OMA.S_mse_4848183.main := by
  have he0 : OMA.S_mse_4848183.ends 0 = ((0, 0, 0), (0, 4, 0)) := rfl
  have he1 : OMA.S_mse_4848183.ends 1 = ((0, 4, 0), (2, 0, 2)) := rfl
  have he2 : OMA.S_mse_4848183.ends 2 = ((0, 0, 1), (0, 2, 1)) := rfl
  have he3 : OMA.S_mse_4848183.ends 3 = ((0, 1, 1), (2, 1, 1)) := rfl
  have he4 : OMA.S_mse_4848183.ends 4 = ((2, 0, 1), (2, 2, 1)) := rfl
  have he5 : OMA.S_mse_4848183.ends 5 = ((2, 1, 0), (2, 1, 2)) := rfl
  have he6 : OMA.S_mse_4848183.ends 6 = ((1, 2, 0), (1, 0, 0)) := rfl
  have he7 : OMA.S_mse_4848183.ends 7 = ((1, 0, 0), (2, 2, 2)) := rfl
  have he8 : OMA.S_mse_4848183.ends 8 = ((1, 0, 2), (1, 2, 2)) := rfl
  have he9 : OMA.S_mse_4848183.ends 9 = ((1, 2, 2), (2, 0, 0)) := rfl
  have he10 : OMA.S_mse_4848183.ends 10 = ((0, 2, 2), (0, -2, 2)) := rfl
  have he11 : OMA.S_mse_4848183.ends 11 = ((0, -2, 2), (2, 2, 0)) := rfl
  intro x y z
  refine ⟨(OMA.S_mse_4848183.Proof.witness x y z).1,
    (OMA.S_mse_4848183.Proof.witness x y z).2, ?_⟩
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    dsimp [OMA.S_mse_4848183.Proof.witness, OMA.S_mse_4848183.pointOn] <;>
    simp only [Fin.isValue, he0, he1, he2, he3, he4, he5, he6, he7, he8, he9, he10, he11] <;>
    norm_num
