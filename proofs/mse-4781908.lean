import OMAStatements.S_mse_4781908

/-! Forward: a dominating set `S ⊆ V` lifts to `S × {true}` and `S × {false}`, which are
disjoint and each dominate the doubled graph, so the size sum is `2 * |S| ≤ 2 * k`.

Backward: a dominating `T ⊆ V × Bool` of the doubled graph projects onto a dominating
set of `G` of size `≤ T.card`.  Since `A.card + B.card + |A ∩ B| ≤ 2 * k`, one of
`A`, `B` has card at most `k`; project that one. -/

open OMA.S_mse_4781908

theorem OMA.solution : type_of% @OMA.S_mse_4781908.main := by
  intro V _ G k
  constructor
  · rintro ⟨S, hdom, hcard⟩
    have hpair : ∀ b : Bool, dominates (doubled G) (S.image fun v => (v, b)) := by
      intro b w
      obtain ⟨u, hu, huv | hadj⟩ := hdom w.1
      · subst huv
        rcases w with ⟨v, c⟩
        cases c <;> cases b
        · exact ⟨(v, false), Finset.mem_image_of_mem _ hu, Or.inl rfl⟩
        · exact ⟨(v, true), Finset.mem_image_of_mem _ hu, Or.inr (Or.inr (by simp))⟩
        · exact ⟨(v, false), Finset.mem_image_of_mem _ hu, Or.inr (Or.inr (by simp))⟩
        · exact ⟨(v, true), Finset.mem_image_of_mem _ hu, Or.inl rfl⟩
      · rcases w with ⟨v, c⟩
        exact ⟨(u, b), Finset.mem_image_of_mem _ hu, Or.inr (Or.inl hadj)⟩
    have hdisj : Disjoint (S.image fun v => (v, true)) (S.image fun v => (v, false)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hb
      exact absurd hw (by simp)
    have hcA : (S.image fun v => (v, true)).card = S.card :=
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)
    have hcB : (S.image fun v => (v, false)).card = S.card :=
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)
    have hcI : ((S.image fun v => (v, true)) ∩ (S.image fun v => (v, false))).card = 0 := by
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj]
      simp
    refine ⟨_, _, hpair true, hpair false, ?_⟩
    rw [hcA, hcB, hcI]
    omega
  · rintro ⟨A, B, hA, hB, hcard⟩
    have domProj : ∀ T : Finset (V × Bool), dominates (doubled G) T → dominates G (T.image Prod.fst) := by
      intro T hT v
      obtain ⟨a, ha, hae | hadj⟩ := hT (v, true)
      · refine ⟨a.1, Finset.mem_image_of_mem _ ha, Or.inl ?_⟩
        rw [hae]
      · rcases hadj with hadj | ⟨h1, _⟩
        · exact ⟨a.1, Finset.mem_image_of_mem _ ha, Or.inr hadj⟩
        · exact ⟨a.1, Finset.mem_image_of_mem _ ha, Or.inl h1⟩
    have cardProj : ∀ T : Finset (V × Bool), (T.image Prod.fst).card ≤ T.card :=
      fun T => Finset.card_image_le
    by_cases hk : A.card ≤ k
    · exact ⟨A.image Prod.fst, domProj A hA, le_trans (cardProj A) hk⟩
    · push_neg at hk
      refine ⟨B.image Prod.fst, domProj B hB, le_trans (cardProj B) ?_⟩
      omega
