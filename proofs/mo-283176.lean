import OMAStatements.S_mo_283176

namespace OMA.X_mo_283176

open Matrix Finset

private def construct {n k : ℕ} (X : Fin k → Fin (n - k) → Bool) :
    Matrix (Fin n) (Fin n) Bool :=
  Matrix.of fun i j ↦ if hi : i.val < k then
    if hj : j.val < k then decide (i = j)
    else X ⟨i.val, hi⟩ ⟨j.val - k, by omega⟩
  else false

private theorem rank_construct {n k : ℕ} (hk : k ≤ n) (X : Fin k → Fin (n-k) → Bool) :
    ((construct X).map fun b ↦ if b then (1 : ℚ) else 0).rank = k := by
  let A := (construct X).map fun b ↦ if b then (1 : ℚ) else 0
  let e : Fin k ↪ Fin n := Fin.castLEEmb hk
  have hsub : A.submatrix e e = 1 := by
    ext i j
    simp [A, construct, Matrix.one_apply, e, i.isLt, j.isLt]
  have hle : k ≤ A.rank := by
    have h := rank_submatrix_le A e e
    rw [hsub, rank_one, Fintype.card_fin] at h
    exact h
  let s : Finset (Fin n) := univ.map e
  have hs : Function.support A.row ⊆ s := by
    intro i hi
    by_cases hik : i.val < k
    · exact mem_map.2 ⟨⟨i.val, hik⟩, mem_univ _, by rfl⟩
    · refine (hi ?_).elim
      funext j
      simp [A, Matrix.row, construct, hik]
  have hu := rank_le_card_of_support_subset A s hs
  exact le_antisymm (by simpa [s] using hu) hle

end OMA.X_mo_283176

open OMA.X_mo_283176

theorem OMA.solution : type_of% @OMA.S_mo_283176.main := by
  intro n k hk
  let F (X : Fin k → Fin (n - k) → Bool) :
      {A : Matrix (Fin n) (Fin n) Bool //
        (A.map fun b ↦ if b then (1 : ℚ) else 0).rank = k} :=
    ⟨construct X, rank_construct hk X⟩
  have hi : Function.Injective F := by
    intro X Y h
    funext i j
    let i' : Fin n := ⟨i.val, i.isLt.trans_le hk⟩
    let j' : Fin n := ⟨k + j.val, by omega⟩
    have he : construct X i' j' = construct Y i' j' := congrArg (fun A ↦ A.val i' j') h
    simpa [construct, i', j', i.isLt] using he
  have h := Nat.card_le_card_of_injective F hi
  simpa [Nat.card_fun, ← pow_mul, Nat.mul_comm] using h
