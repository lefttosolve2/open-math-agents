import OMAStatements.S_arxiv_1905_07554

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_07554.main := by
  intro L _ _ G _ hdeg hzero n xs hlen hxs y hy
  have key : ∀ (k : ℕ) (ys : List L), ys.length = k → (∀ x ∈ ys, x ∈ G 0) → k ≤ n →
      ys.foldr (fun x z => ⁅x, z⁆) y ∈ G (n - k) := by
    intro k
    induction k with
    | zero =>
      intro ys hl _ _
      rw [List.length_eq_zero_iff] at hl
      subst hl
      simpa using hy
    | succ k ih =>
      intro ys hl hys hk
      obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_length_eq_add_one hl
      simp only [List.length_cons, add_left_inj] at hl
      have hrest := ih rest hl (fun z hz => hys z (List.mem_cons_of_mem _ hz)) (by omega)
      have hx := hys x (List.mem_cons_self)
      have h := hdeg 0 (n - k) (Or.inr (by omega)) x hx _ hrest
      simp only [List.foldr_cons]
      have e : 0 + (n - k) - 1 = n - (k + 1) := by omega
      rw [e] at h
      exact h
  obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
  simp only [List.length_cons, add_left_inj] at hlen
  have hrest := key n rest hlen (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) le_rfl
  rw [Nat.sub_self] at hrest
  simp only [List.foldr_cons]
  exact hzero x (hxs x List.mem_cons_self) _ hrest
