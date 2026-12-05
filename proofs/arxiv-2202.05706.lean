import OMAStatements.S_arxiv_2202_05706

open OMA.S_arxiv_2202_05706

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_05706.main := by
  intro V _ T w lv _ _
  constructor
  · refine ⟨⟨w, ?_⟩, fun _ => rfl⟩
    intro u v
    change
      ((w u < w v ∧ (Fintype.card V : ℤ) - lv (w.symm (w v)) <
        (Fintype.card V : ℤ) - lv (w.symm (w u))) ∨
       (w v < w u ∧ (Fintype.card V : ℤ) - lv (w.symm (w u)) <
        (Fintype.card V : ℤ) - lv (w.symm (w v)))) ↔ _
    simp only [Equiv.symm_apply_apply, sub_lt_sub_iff_left, Nat.cast_lt, compatibility,
      and_comm]
  · intro root parent _ hroot _ _
    have hiter (k : ℕ) : parent^[k] root = root := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, hroot]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    rintro ⟨u, v⟩
    change (u ≠ root ∧ v ≠ root ∧ descendant parent u v ∧
      (compatibility w lv).Adj (parent u) v ∧
      (w v < w u ∨ (w v = w u ∧ lv u < lv v))) ↔
      (u ≠ root ∧ descendant parent u v ∧ w v < w u ∧
      (compatibility w lv).Adj (parent u) v)
    constructor
    · rintro ⟨hu, _, hdesc, hadj, hlt | ⟨heq, hlv⟩⟩
      · exact ⟨hu, hdesc, hlt, hadj⟩
      · have := w.injective heq
        subst v
        exact (lt_irrefl _ hlv).elim
    · rintro ⟨hu, hdesc, hlt, hadj⟩
      refine ⟨hu, ?_, hdesc, hadj, Or.inl hlt⟩
      rintro rfl
      obtain ⟨k, _, hk⟩ := hdesc
      exact hu (hk.symm.trans (hiter k))
