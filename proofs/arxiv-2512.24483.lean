import OMAStatements.S_arxiv_2512_24483

open OMA.S_arxiv_2512_24483 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24483.main := by
  intro n ℓ A
  have hnn : ∀ s : ℕ, (∀ r < s, ∀ i j, 0 ≤ A r i j) → ∀ i j, 0 ≤ lprod A s i j := by
    intro s
    induction s with
    | zero =>
      intro _ i j
      simp only [lprod, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ s ih =>
      intro h i j
      simp only [lprod, Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ =>
        mul_nonneg (h s (Nat.lt_succ_self s) i m)
          (ih (fun r hr => h r (Nat.lt_succ_of_lt hr)) m j)
  have hsub : ∀ f : Fin n → ℝ, (∀ m, 0 ≤ f m) →
      ∑ m : {i : Fin n // i ≠ ℓ}, f m.1 ≤ ∑ m, f m := by
    intro f hf
    rw [← Finset.sum_subtype (Finset.univ.filter (fun i : Fin n => i ≠ ℓ)) (by simp) f]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun m _ _ => hf m)
  have h1 : ∀ s : ℕ, (∀ r < s, ∀ i j, 0 ≤ A r i j) →
      ∀ i j, 0 ≤ lprod (fun r => del ℓ (A r)) s i j ∧
        lprod (fun r => del ℓ (A r)) s i j ≤ del ℓ (lprod A s) i j := by
    intro s
    induction s with
    | zero =>
      intro _ i j
      simp only [lprod, del, Matrix.one_apply, Matrix.submatrix_apply, Subtype.ext_iff]
      split_ifs <;> norm_num
    | succ s ih =>
      intro h i j
      have ih' := ih (fun r hr => h r (Nat.lt_succ_of_lt hr))
      have hA := h s (Nat.lt_succ_self s)
      have hP := hnn s (fun r hr => h r (Nat.lt_succ_of_lt hr))
      simp only [lprod, del, Matrix.mul_apply, Matrix.submatrix_apply]
      refine ⟨Finset.sum_nonneg fun m _ => mul_nonneg (hA _ _) (ih' m j).1, ?_⟩
      calc ∑ m : {i : Fin n // i ≠ ℓ}, A s i.1 m.1 * lprod (fun r => del ℓ (A r)) s m j
          ≤ ∑ m : {i : Fin n // i ≠ ℓ}, A s i.1 m.1 * lprod A s m.1 j.1 :=
            Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (ih' m j).2 (hA _ _)
        _ ≤ ∑ m, A s i.1 m * lprod A s m j.1 :=
            hsub (fun m => A s i.1 m * lprod A s m j.1) (fun m => mul_nonneg (hA _ _) (hP _ _))
  refine ⟨h1, ?_⟩
  intro B η hA hrow hη i
  have hstoch : ∀ s : ℕ, s ≤ B → ∀ i, ∑ j, lprod A s i j = 1 := by
    intro s
    induction s with
    | zero =>
      intro _ i
      simp [lprod, Matrix.one_apply]
    | succ s ih =>
      intro hs i
      simp only [lprod, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ih (Nat.le_of_succ_le hs), mul_one]
      exact hrow s hs i
  have hP := hnn B hA
  have key : ∑ j : {i : Fin n // i ≠ ℓ}, lprod A B i.1 j.1 + lprod A B i.1 ℓ ≤ 1 := by
    rw [← hstoch B le_rfl i.1,
      ← Finset.sum_subtype (Finset.univ.filter (fun i : Fin n => i ≠ ℓ)) (by simp)
        (fun j => lprod A B i.1 j),
      Finset.filter_ne' Finset.univ ℓ, Finset.sum_erase_add _ _ (Finset.mem_univ ℓ)]
  calc ∑ j, |lprod (fun r => del ℓ (A r)) B i j|
      = ∑ j, lprod (fun r => del ℓ (A r)) B i j :=
        Finset.sum_congr rfl fun j _ => abs_of_nonneg (h1 B hA i j).1
    _ ≤ ∑ j : {i : Fin n // i ≠ ℓ}, lprod A B i.1 j.1 :=
        Finset.sum_le_sum fun j _ => (h1 B hA i j).2
    _ ≤ 1 - η := by linarith [hη i.1 ℓ]
