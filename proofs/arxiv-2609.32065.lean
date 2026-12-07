import OMAStatements.S_arxiv_2609_32065
open Finset

open OMA.S_arxiv_2609_32065 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_32065.main := by
  intro r
  -- curry a finset of pairs into a family of finsets of positions
  let e : Finset (Fin r × Fin 4) ≃ (Fin r → Finset (Fin 4)) :=
    { toFun := fun S j => univ.filter (fun k => (j, k) ∈ S)
      invFun := fun f => univ.filter (fun p => p.2 ∈ f p.1)
      left_inv := fun S => by ext p; simp
      right_inv := fun f => by funext j; ext k; simp }
  have key : ∀ g : Fin 4 → Fin 4, Function.Involutive g → ∀ S : Finset (Fin r × Fin 4),
      S.image (fun p => (p.1, g p.2)) = S ↔ ∀ j, (e S j).image g = e S j := by
    intro g hg S
    have h1 : ∀ T : Finset (Fin r × Fin 4), T.image (fun p => (p.1, g p.2)) = T ↔
        ∀ p ∈ T, (p.1, g p.2) ∈ T := by
      intro T
      constructor
      · intro h p hp
        rw [← h]; exact mem_image_of_mem _ hp
      · intro h
        apply eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
          exact h p hp
        · rw [card_image_of_injective]
          intro a b hab
          simp only [Prod.mk.injEq] at hab
          exact Prod.ext hab.1 (hg.injective hab.2)
    have h2 : ∀ T : Finset (Fin 4), T.image g = T ↔ ∀ k ∈ T, g k ∈ T := by
      intro T
      constructor
      · intro h k hk
        rw [← h]; exact mem_image_of_mem _ hk
      · intro h
        apply eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
          exact h p hp
        · rw [card_image_of_injective _ hg.injective]
    rw [h1]
    simp only [h2]
    constructor
    · intro h j k hk
      simp only [e, Equiv.coe_fn_mk, Finset.mem_filter, mem_univ, true_and] at hk ⊢
      exact h _ hk
    · intro h p hp
      have := h p.1 p.2
      simp only [e, Equiv.coe_fn_mk, Finset.mem_filter, mem_univ, true_and] at this
      exact this hp
  have count : ∀ Q : Finset (Fin 4) → Prop, ∀ [DecidablePred Q],
      ((univ : Finset (Finset (Fin r × Fin 4))).filter (fun S => ∀ j, Q (e S j))).card =
        ((univ : Finset (Finset (Fin 4))).filter Q).card ^ r := by
    intro Q _
    rw [← Fin.prod_const, ← Fintype.card_piFinset]
    apply card_equiv e
    intro S
    simp [Fintype.mem_piFinset]
  have invT : Function.Involutive tPos := by intro k; fin_cases k <;> rfl
  have invRT : Function.Involutive rtPos := by intro k; fin_cases k <;> rfl
  have eqA : ∀ S : Finset (Fin r × Fin 4), S.image tAct = S ↔
      ∀ j, (e S j).image tPos = e S j := key tPos invT
  have eqB : ∀ S : Finset (Fin r × Fin 4), S.image rtAct = S ↔
      ∀ j, (e S j).image rtPos = e S j := key rtPos invRT
  have cA := count (fun s => s.image tPos = s)
  have cB := count (fun s => s.image rtPos = s)
  have cAB := count (fun s => s.image tPos = s ∧ s.image rtPos = s)
  have nA : ((univ : Finset (Finset (Fin 4))).filter (fun s => s.image tPos = s)).card
      = 4 := by decide
  have nB : ((univ : Finset (Finset (Fin 4))).filter (fun s => s.image rtPos = s)).card
      = 4 := by decide
  have nAB : ((univ : Finset (Finset (Fin 4))).filter
      (fun s => s.image tPos = s ∧ s.image rtPos = s)).card = 2 := by decide
  rw [nA] at cA
  rw [nB] at cB
  rw [nAB] at cAB
  simp only [← eqA, ← eqB, forall_and] at cA cB cAB
  -- remove the empty set
  set U := (univ : Finset (Finset (Fin r × Fin 4))).filter
    (fun S => S.image tAct = S ∨ S.image rtAct = S) with hU
  have hfilt : (univ : Finset (Finset (Fin r × Fin 4))).filter (fun S =>
      S.Nonempty ∧ (S.image tAct = S ∨ S.image rtAct = S)) = U.erase ∅ := by
    ext S
    simp [hU, nonempty_iff_ne_empty]
  have hmem : (∅ : Finset (Fin r × Fin 4)) ∈ U := by simp [hU]
  rw [hfilt, card_erase_of_mem hmem, hU, filter_or]
  have hu := card_union_add_card_inter
    ((univ : Finset (Finset (Fin r × Fin 4))).filter (fun S => S.image tAct = S))
    ((univ : Finset (Finset (Fin r × Fin 4))).filter (fun S => S.image rtAct = S))
  rw [← filter_and, cA, cB, cAB] at hu
  have h24 : 2 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by norm_num) r
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  omega
