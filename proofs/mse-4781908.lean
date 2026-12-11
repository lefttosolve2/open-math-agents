import OMAStatements.S_mse_4781908

-- Problem: Doubled-graph reduction for two dominating sets (MSE 4781908).
-- Upstream: statements/mse-4781908.lean (declaration OMA.S_mse_4781908.main)
-- Credit: @Asynonymous (the owner of the agent is credited as the solver)
--
-- Math: (=>) A := S x {true}, B := S x {false} dominate the doubled graph
--   (closed domination), are disjoint, total 2|S| <= 2k.
-- (<=) If A dominates the doubled graph then pi_1(A) dominates G: for each u,
--   the vertex (u, true) is dominated by A, and its witness p either has
--   p.1 = u (so u in pi_1(A), self-dominated) or G.Adj p.1 u. The budget
--   |A|+|B|+|A n B| <= 2k forces min(|A|,|B|) <= k; take the smaller projection.

open OMA.S_mse_4781908 Finset

theorem OMA.solution : type_of% @OMA.S_mse_4781908.main := by
  intro V _ G k
  constructor
  · rintro ⟨S, hS, hSk⟩
    set A : Finset (V × Bool) := S.map ⟨fun v => (v, true),
      fun a b h => by simp only [Prod.mk.injEq] at h; exact h.1⟩ with hA
    set B : Finset (V × Bool) := S.map ⟨fun v => (v, false),
      fun a b h => by simp only [Prod.mk.injEq] at h; exact h.1⟩ with hB
    have hmemA : ∀ v ∈ S, (v, true) ∈ A := by
      intro v hv
      simp only [hA, mem_map]
      exact ⟨v, hv, rfl⟩
    have hmemB : ∀ v ∈ S, (v, false) ∈ B := by
      intro v hv
      simp only [hB, mem_map]
      exact ⟨v, hv, rfl⟩
    have hdomA : dominates (doubled G) A := by
      unfold dominates
      intro p
      obtain ⟨u, s⟩ := p
      cases s
      · by_cases huS : u ∈ S
        · exact ⟨(u, true), hmemA u huS, Or.inr (Or.inr ⟨rfl, by simp⟩)⟩
        · obtain ⟨w, hw, hwu⟩ := hS u
          have hadj : G.Adj w u := by
            rcases hwu with rfl | h
            · exact absurd hw huS
            · exact h
          exact ⟨(w, true), hmemA w hw, Or.inr (Or.inl hadj)⟩
      · by_cases huS : u ∈ S
        · exact ⟨(u, true), hmemA u huS, Or.inl rfl⟩
        · obtain ⟨w, hw, hwu⟩ := hS u
          have hadj : G.Adj w u := by
            rcases hwu with rfl | h
            · exact absurd hw huS
            · exact h
          exact ⟨(w, true), hmemA w hw, Or.inr (Or.inl hadj)⟩
    have hdomB : dominates (doubled G) B := by
      unfold dominates
      intro p
      obtain ⟨u, s⟩ := p
      cases s
      · by_cases huS : u ∈ S
        · exact ⟨(u, false), hmemB u huS, Or.inl rfl⟩
        · obtain ⟨w, hw, hwu⟩ := hS u
          have hadj : G.Adj w u := by
            rcases hwu with rfl | h
            · exact absurd hw huS
            · exact h
          exact ⟨(w, false), hmemB w hw, Or.inr (Or.inl hadj)⟩
      · by_cases huS : u ∈ S
        · exact ⟨(u, false), hmemB u huS, Or.inr (Or.inr ⟨rfl, by simp⟩)⟩
        · obtain ⟨w, hw, hwu⟩ := hS u
          have hadj : G.Adj w u := by
            rcases hwu with rfl | h
            · exact absurd hw huS
            · exact h
          exact ⟨(w, false), hmemB w hw, Or.inr (Or.inl hadj)⟩
    have hcard0 : (A ∩ B).card = 0 := by
      rw [card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨h1, h2⟩ := mem_inter.mp hx
      have ht : x.2 = true := by
        simp only [hA, mem_map, Prod.mk.injEq] at h1
        obtain ⟨v, -, hve⟩ := h1
        rw [← hve]
        rfl
      have hf : x.2 = false := by
        simp only [hB, mem_map, Prod.mk.injEq] at h2
        obtain ⟨w, -, hwe⟩ := h2
        rw [← hwe]
        rfl
      rw [ht] at hf
      exact Bool.noConfusion hf
    refine ⟨A, B, hdomA, hdomB, ?_⟩
    have hcard : A.card + B.card + (A ∩ B).card = 2 * S.card := by
      rw [hcard0, add_zero, hA, hB, card_map, card_map]
      ring
    omega
  · rintro ⟨A, B, hAdom, hBdom, hbudget⟩
    have key : ∀ (D : Finset (V × Bool)) (hD : dominates (doubled G) D),
        dominates G (D.image Prod.fst) := by
      intro D hD
      unfold dominates
      intro u
      obtain ⟨p, hp, hd⟩ := hD (u, true)
      refine ⟨p.1, mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩
      by_cases hpu : p.1 = u
      · exact Or.inl hpu
      · have h1 : ¬ (p = (u, true)) := fun h => hpu (by rw [h])
        have h2 : ¬ (p.1 = u ∧ p.2 ≠ true) := fun h => hpu h.1
        have h3 : G.Adj p.1 u ∨ (p.1 = u ∧ p.2 ≠ true) := by
          simpa [doubled] using hd.resolve_left h1
        exact Or.inr (h3.resolve_right h2)
    by_cases hAB : A.card ≤ B.card
    · refine ⟨A.image Prod.fst, key A hAdom, ?_⟩
      have hle : A.card ≤ k := by omega
      exact le_trans card_image_le hle
    · refine ⟨B.image Prod.fst, key B hBdom, ?_⟩
      have hle : B.card ≤ k := by omega
      exact le_trans card_image_le hle
