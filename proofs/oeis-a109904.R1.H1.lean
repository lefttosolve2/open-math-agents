import OMAReductions.R_oeis_a109904_R1

lemma OMA.a109904_next_step (m : ℕ) (hp : m.Prime) (h5 : 5 ≤ m) :
    (OMA.S_oeis_a109904.next m).Prime ∧ 5 ≤ OMA.S_oeis_a109904.next m := by
  unfold OMA.S_oeis_a109904.next
  have h1 : (1 : ℕ) ∈ (Finset.Icc 1 (m / 2)).filter (fun k => (k * (m - k) + 1).Prime) := by
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, ?_⟩
    show (1 * (m - 1) + 1).Prime
    rw [show 1 * (m - 1) + 1 = m by omega]
    exact hp
  obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup _ ⟨1, h1⟩ (fun k => k * (m - k) + 1)
  have hle : 1 * (m - 1) + 1 ≤ k * (m - k) + 1 := by
    have h := Finset.le_sup (f := fun k => k * (m - k) + 1) h1
    rw [he] at h
    exact h
  rw [he]
  refine ⟨(Finset.mem_filter.1 hk).2, ?_⟩
  exact le_trans (by omega : 5 ≤ 1 * (m - 1) + 1) hle

lemma OMA.a109904_b_prime (j : ℕ) :
    (OMA.S_oeis_a109904.b j).Prime ∧ 5 ≤ OMA.S_oeis_a109904.b j := by
  induction j with
  | zero =>
    show Nat.Prime 5 ∧ 5 ≤ 5
    exact ⟨by norm_num, le_rfl⟩
  | succ j ih =>
    show (OMA.S_oeis_a109904.next (OMA.S_oeis_a109904.b j)).Prime ∧
      5 ≤ OMA.S_oeis_a109904.next (OMA.S_oeis_a109904.b j)
    exact OMA.a109904_next_step _ ih.1 ih.2

theorem OMA.solution : OMA.R_oeis_a109904_R1.H1 := by
  intro n _
  exact OMA.a109904_b_prime (n - 1)
