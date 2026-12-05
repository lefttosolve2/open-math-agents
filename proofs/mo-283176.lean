import OMAStatements.S_mo_283176

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_283176.main := by
  classical
  intro n k hkn
  let I := Fin k ⊕ Fin (n - k)
  let e : I ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))
  let B (u : Fin k → Fin (n - k) → Bool) : Matrix I I Bool :=
    fromBlocks (fun i j => decide (i = j)) u (fun _ _ => false) (fun _ _ => false)
  let q (b : Bool) : ℚ := if b then 1 else 0
  have hB (u) : ((B u).map q).rank = k := by
    let D := (B u).map q
    apply le_antisymm
    · let s : Finset I := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
      have hs : s.card = k := by simp [s]
      refine (D.rank_le_card_of_support_subset s ?_).trans hs.le
      rw [Function.support_subset_iff']
      intro i hi
      cases i with
      | inl i => exact (hi (by simp [s])).elim
      | inr i =>
        funext j
        cases j <;> rfl
    · have hD : D.submatrix Sum.inl Sum.inl = (1 : Matrix (Fin k) (Fin k) ℚ) := by
        ext i j
        change q (decide (i = j)) = (1 : Matrix (Fin k) (Fin k) ℚ) i j
        rw [Matrix.one_apply]
        by_cases h : i = j
        · subst j; simp [q]
        · have h' : j ≠ i := Ne.symm h
          simp [q, h, h']
      have h := D.rank_submatrix_le
        (Sum.inl : Fin k → I) (Sum.inl : Fin k → I)
      simpa [hD] using h
  let F (u : Fin k → Fin (n - k) → Bool) :
      {A : Matrix (Fin n) (Fin n) Bool // (A.map q).rank = k} :=
    ⟨(B u).submatrix e.symm e.symm, by
      change (((B u).map q).submatrix e.symm e.symm).rank = k
      rw [Matrix.rank_submatrix, hB]⟩
  have hf : Function.Injective F := by
    intro u v h
    funext i j
    have hh := congrArg (fun A => A.1 (e (.inl i)) (e (.inr j))) h
    simp only [F, Matrix.submatrix_apply, Equiv.symm_apply_apply] at hh
    exact hh
  have h := Nat.card_le_card_of_injective F hf
  simpa [Nat.card_fun, Nat.card_eq_fintype_card, ← pow_mul, mul_comm] using h
