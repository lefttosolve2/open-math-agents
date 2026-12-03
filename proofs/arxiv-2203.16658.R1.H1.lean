import OMAReductions.R_arxiv_2203_16658_R1

open OMA.S_arxiv_2203_16658

private lemma triple_good {G : Type} [AddCommGroup G] {x y z : G}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x + y ≠ 0) (hyz : y + z ≠ 0) :
    ∀ i j : ℕ, i < j → j ≤ ([x, y, z] : List G).length →
      (([x, y, z] : List G).take i).sum = (([x, y, z] : List G).take j).sum →
      i = 0 ∧ j = ([x, y, z] : List G).length := by
  intro i j hij hj hs
  simp only [List.length_cons, List.length_nil] at hj ⊢
  have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp at hs; exact absurd hs.symm hx
  · simp at hs; exact absurd hs.symm hxy
  · exact ⟨rfl, rfl⟩
  · simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero] at hs
    have : y = 0 := by
      have h1 := congrArg (fun u => -x + u) hs
      simpa [add_assoc] using h1.symm
    exact absurd this hy
  · simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero] at hs
    have : y + z = 0 := by
      have h1 := congrArg (fun u => -x + u) hs
      simpa [add_assoc] using h1.symm
    exact absurd this hyz
  · simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero] at hs
    have : z = 0 := by
      have h1 := congrArg (fun u => -(x + y) + u) hs
      simpa [add_assoc] using h1.symm
    exact absurd this hz

private lemma triple_seq {G : Type} [AddCommGroup G] [DecidableEq G] (S : Finset G) {x y z : G}
    (hS : S = {x, y, z}) (hxy_ne : x ≠ y) (hxz_ne : x ≠ z) (hyz_ne : y ≠ z)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x + y ≠ 0) (hyz : y + z ≠ 0) : Sequenceable S := by
  refine ⟨[x, y, z], ?_, ?_, triple_good hx hy hz hxy hyz⟩
  · simp [hxy_ne, hxz_ne, hyz_ne]
  · intro u
    rw [hS]
    simp

theorem OMA.solution : OMA.R_arxiv_2203_16658_R1.H1 := by
  intro G _ S h0 hcard
  classical
  rw [Finset.card_eq_three] at hcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hcard
  have ha : a ≠ 0 := fun h => h0 (by simp [h])
  have hb : b ≠ 0 := fun h => h0 (by simp [h])
  have hc : c ≠ 0 := fun h => h0 (by simp [h])
  by_cases h1 : a + b = 0
  · have hac0 : a + c ≠ 0 := by
      intro h
      apply hbc
      have := congrArg (fun u => -a + u) (h1.trans h.symm)
      simpa [add_assoc] using this
    have hcb0 : c + b ≠ 0 := by
      intro h
      apply hac
      have := congrArg (fun u => u + -b) (h1.trans h.symm)
      simpa [add_assoc] using this
    exact triple_seq _ (by ext u; simp; tauto) hac hab hbc.symm ha hc hb hac0 hcb0
  · by_cases h2 : b + c = 0
    · have hba0 : b + a ≠ 0 := by
        intro h
        exact h1 (by rw [add_comm]; exact h)
      have hac0 : a + c ≠ 0 := by
        intro h
        apply hab
        have := congrArg (fun u => u + -c) (h.trans h2.symm)
        simpa [add_assoc] using this
      exact triple_seq _ (by ext u; simp; tauto) hab.symm hbc hac hb ha hc hba0 hac0
    · exact triple_seq _ rfl hab hac hbc ha hb hc h1 h2
