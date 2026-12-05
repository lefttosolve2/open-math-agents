import OMAReductions.R_oeis_a322605_R2

open OMA.S_oeis_a322605

theorem step13_sol : next [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 47 := by
  refine OMA.R_oeis_a322605_R2.next_eq _ 47 ⟨by norm_num, ?_⟩ ?_
  · unfold reps; decide +kernel
  · unfold reps; decide +kernel

theorem u13_sol : ulamL 13 = [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
  show next (ulamL 12) :: ulamL 12 = _
  rw [OMA.R_oeis_a322605_R2.ulamL_12, step13_sol]

def Good_sol (l : List ℕ) : Prop := ∃ a b t, l = a :: b :: t ∧ b < a ∧ 0 < b ∧ ∀ x ∈ t, x < b

theorem next_gt_sol (l : List ℕ) (h : Good_sol l) : l.headD 0 < next l := by
  obtain ⟨a, b, t, rfl, hab, hb0, ht⟩ := h
  have hmem : a + b ∈ {p : ℕ | (a :: b :: t).headD 0 < p ∧ reps (a :: b :: t) p = 1} := by
    refine ⟨?_, ?_⟩
    · show a < a + b
      omega
    · unfold reps
      rw [Finset.card_eq_one]
      refine ⟨(b, a), ?_⟩
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, List.mem_cons,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy, hs⟩
        have bx : x = a ∨ x = b ∨ x < b := by
          rcases hx with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (ht _ h))
        have bY : y = a ∨ y = b ∨ y < b := by
          rcases hy with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (ht _ h))
        omega
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨Or.inr (Or.inl rfl), Or.inl rfl⟩, hab, add_comm _ _⟩
  exact (Nat.sInf_mem ⟨_, hmem⟩).1

theorem good_step_sol (l : List ℕ) (h : Good_sol l) : Good_sol (next l :: l) := by
  have hg := next_gt_sol l h
  obtain ⟨a, b, t, rfl, hab, hb0, ht⟩ := h
  refine ⟨next (a :: b :: t), a, b :: t, rfl, hg, lt_trans hb0 hab, ?_⟩
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hab
  · exact lt_trans (ht x hx) hab

theorem tail_sol (j : ℕ) : Good_sol (ulamL (13 + j)) ∧ 47 ≤ (ulamL (13 + j)).headD 0 ∧
    ∀ x ∈ ulamL (13 + j), x ∈ ulamL 13 ∨ 47 < x := by
  induction j with
  | zero =>
    rw [add_zero]
    refine ⟨?_, ?_, fun x hx => Or.inl hx⟩
    · rw [u13_sol]
      exact ⟨47, 38, _, rfl, by omega, by omega, by decide⟩
    · rw [u13_sol]
      exact le_rfl
  | succ j ih =>
    obtain ⟨g, h47, hm⟩ := ih
    have hn := next_gt_sol _ g
    have e : ulamL (13 + (j + 1)) = next (ulamL (13 + j)) :: ulamL (13 + j) := rfl
    rw [e]
    refine ⟨good_step_sol _ g, ?_, ?_⟩
    · show 47 ≤ next (ulamL (13 + j))
      omega
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inr (by omega)
      · exact hm x hx

theorem sub13_sol (d : ℕ) : ∀ k, k + d = 13 → ∀ x ∈ ulamL k, x ∈ ulamL 13 := by
  induction d with
  | zero =>
    intro k hk x hx
    have : k = 13 := by omega
    subst this
    exact hx
  | succ d ih =>
    intro k hk x hx
    refine ih (k + 1) (by omega) x ?_
    exact List.mem_cons_of_mem _ hx

theorem isUlam_iff_sol (x : ℕ) (hx : x ≤ 44) :
    IsUlam x ↔ x ∈ ([1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38] : List ℕ) := by
  constructor
  · rintro ⟨k, hk⟩
    have h13 : x ∈ ulamL 13 := by
      rcases le_total k 13 with h | h
      · exact sub13_sol (13 - k) k (by omega) x hk
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
        rcases (tail_sol j).2.2 x hk with h | h
        · exact h
        · omega
    rw [u13_sol] at h13
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h13 ⊢
    omega
  · exact OMA.R_oeis_a322605_R2.mem_ulamBelow44_isUlam x

theorem OMA.solution : OMA.R_oeis_a322605_R2.H1 := by
  intro k hk
  have key : ∀ k : Fin 45,
      ((∃ u : Fin 45, u.val ∈ ([1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38] : List ℕ) ∧
          k.val ≤ 2 * u.val ∧ u.val < k.val) ∧
        ∀ u : Fin 45, u.val ∈ ([1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38] : List ℕ) →
          k.val ≤ 2 * u.val → u.val < k.val →
            k.val - u.val ∈ ([1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38] : List ℕ)) ↔
      k.val ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 17, 19, 24, 29, 34, 39, 44} : Finset ℕ) := by
    decide +kernel
  refine Iff.trans ?_ (key ⟨k, by omega⟩)
  unfold P
  constructor
  · rintro ⟨⟨u, hu, h1, h2⟩, h3⟩
    refine ⟨⟨⟨u, by omega⟩, (isUlam_iff_sol u (by omega)).1 hu, h1, h2⟩, ?_⟩
    intro v hv a b
    dsimp only at a b ⊢
    exact (isUlam_iff_sol _ (by omega)).1 (h3 v.val ((isUlam_iff_sol _ (by omega)).2 hv) a b)
  · rintro ⟨⟨u, hu, h1, h2⟩, h3⟩
    dsimp only at h1 h2 h3
    refine ⟨⟨u.val, (isUlam_iff_sol _ (by omega)).2 hu, h1, h2⟩, ?_⟩
    intro v hv a b
    exact (isUlam_iff_sol _ (by omega)).2
      (h3 ⟨v, by omega⟩ ((isUlam_iff_sol _ (by omega)).1 hv) a b)
