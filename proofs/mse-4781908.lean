import OMAStatements.S_mse_4781908

open OMA.S_mse_4781908

-- Problem: Is there an algorithm for this variant of the dominating set problem?
-- Upstream: formal-conjectures statements/mse-4781908.lean:0 (declaration OMA.S_mse_4781908.main)
-- Credit: @AaronAugust2 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- A dominating set of G, copied into one layer of the doubled graph,
-- dominates the doubled graph.

lemma mse4781908_lift {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (c : Bool) (h : dominates G S) :
    dominates (doubled G) (S.image (fun v : V => (v, c))) := by
  intro p
  obtain ⟨v, b⟩ := p
  obtain ⟨u, huS, huv⟩ := h v
  refine ⟨(u, c), Finset.mem_image_of_mem _ huS, ?_⟩
  rcases huv with he | hadj
  · subst he
    by_cases hcb : c = b
    · subst hcb
      exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, hcb⟩)
  · exact Or.inr (Or.inl hadj)

-- Projecting a dominating set of the doubled graph to the first
-- coordinate gives a dominating set of the original graph.

lemma mse4781908_proj {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (D : Finset (V × Bool)) (h : dominates (doubled G) D) :
    dominates G (D.image Prod.fst) := by
  intro v
  obtain ⟨p, hpD, hpv⟩ := h (v, true)
  obtain ⟨u, b⟩ := p
  refine ⟨u, Finset.mem_image_of_mem _ hpD, ?_⟩
  rcases hpv with he | hadj
  · simp only [Prod.mk.injEq] at he
    exact Or.inl he.1
  · have hadj' : G.Adj u v ∨ (u = v ∧ b ≠ true) := hadj
    rcases hadj' with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2.1

theorem OMA.solution : type_of% @OMA.S_mse_4781908.main := by
  intro V hV G k
  constructor
  · rintro ⟨S, hSdom, hScard⟩
    refine ⟨S.image (fun v : V => (v, true)), S.image (fun v : V => (v, false)),
      mse4781908_lift G S true hSdom, mse4781908_lift G S false hSdom, ?_⟩
    have hinjT : Function.Injective (fun v : V => (v, true)) := by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      exact hab.1
    have hinjF : Function.Injective (fun v : V => (v, false)) := by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      exact hab.1
    have hA : (S.image (fun v : V => (v, true))).card = S.card :=
      Finset.card_image_of_injective _ hinjT
    have hB : (S.image (fun v : V => (v, false))).card = S.card :=
      Finset.card_image_of_injective _ hinjF
    have hsub : (S.image (fun v : V => (v, true))) ∩ (S.image (fun v : V => (v, false)))
        ⊆ (∅ : Finset (V × Bool)) := by
      intro x hx
      obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
      simp only [Finset.mem_image] at hxA hxB
      obtain ⟨v1, hv1S, hv1x⟩ := hxA
      obtain ⟨v2, hv2S, hv2x⟩ := hxB
      have h3 : (v1, true) = (v2, false) := hv1x.trans hv2x.symm
      simp only [Prod.mk.injEq] at h3
      exact Bool.noConfusion h3.2
    have hI : ((S.image (fun v : V => (v, true))) ∩ (S.image (fun v : V => (v, false)))).card
        ≤ 0 := le_trans (Finset.card_mono hsub) (by simp)
    omega
  · rintro ⟨A, B, hAdom, hBdom, hcard⟩
    by_cases hAk : (A.image Prod.fst).card ≤ k
    · exact ⟨A.image Prod.fst, mse4781908_proj G A hAdom, hAk⟩
    · have hlt : k < (A.image Prod.fst).card := by omega
      have hAle : (A.image Prod.fst).card ≤ A.card := Finset.card_image_le
      have hB : B.card ≤ k := by omega
      exact ⟨B.image Prod.fst, mse4781908_proj G B hBdom,
        le_trans (Finset.card_image_le : (B.image Prod.fst).card ≤ B.card) hB⟩
