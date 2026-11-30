import OMAStatements.S_mo_18548

open OMA.S_mo_18548

private lemma bad2 {s : Finset (Fin 3)} (hs : s.card ≤ 1) {i j : Fin 3} (hij : i ≠ j)
    (hi : ({i} : Finset (Fin 3)) ⊆ s) (hj : ({j} : Finset (Fin 3)) ⊆ s) : False := by
  have := Finset.one_lt_card.2 ⟨i, hi (by simp), j, hj (by simp), hij⟩; omega

private lemma mt0 {i j : Fin 3} (hij : i ≠ j) {s : Finset (Fin 3)} (hi : s ⊆ {i}) (hj : s ⊆ {j}) :
    s = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hx =>
    hij ((Finset.mem_singleton.1 (hi hx)).symm.trans (Finset.mem_singleton.1 (hj hx)))

theorem OMA.solution : type_of% @OMA.S_mo_18548.main := by
  let F : Set (Finset (Fin 3)) := {s | s.card ≤ 1}
  refine ⟨F, ⟨by simp [F], fun s t ht hst => (Finset.card_le_card hst).trans ht⟩,
    fun i => by simp [F], ?_, ?_⟩
  · rintro ⟨L, hL⟩
    let _ := L
    let u0 : F := ⟨{0}, by simp [F]⟩
    let u1 : F := ⟨{1}, by simp [F]⟩
    exact bad2 (u0 ⊔ u1).2 (by decide : (0 : Fin 3) ≠ 1)
      ((hL u0 (u0 ⊔ u1)).1 le_sup_left) ((hL u1 (u0 ⊔ u1)).1 le_sup_right)
  · rintro ⟨L, hL⟩
    let _ := L
    let a : Option F := some ⟨{0}, by simp [F]⟩
    let b : Option F := some ⟨{1}, by simp [F]⟩
    let c : Option F := some ⟨{2}, by simp [F]⟩
    let e : Option F := some ⟨∅, by simp [F]⟩
    have hbc : b ⊔ c = none := by
      rcases h : b ⊔ c with _ | t
      · rfl
      · exact (bad2 t.2 (by decide : (1 : Fin 3) ≠ 2) ((hL b (some t)).1 (h ▸ le_sup_left))
          ((hL c (some t)).1 (h ▸ le_sup_right))).elim
    have hmeet (j : Fin 3) (hj : (0 : Fin 3) ≠ j) : a ⊓ some ⟨{j}, by simp [F]⟩ = e := by
      let u : Option F := some ⟨{j}, by simp [F]⟩
      rcases h : a ⊓ u with _ | s
      · exact ((hL none a).1 (h ▸ inf_le_left)).elim
      · have h1 : s.1 ⊆ {0} := (hL (some s) a).1 (h ▸ inf_le_left)
        have h2 : s.1 ⊆ {j} := (hL (some s) u).1 (h ▸ inf_le_right)
        exact congrArg some (Subtype.ext (mt0 hj h1 h2))
    have hd := inf_sup_left a b c
    rw [hbc, inf_eq_left.2 ((hL a none).2 trivial), hmeet 1 (by decide),
      hmeet 2 (by decide), sup_idem] at hd
    exact Finset.singleton_ne_empty (0 : Fin 3) (congrArg Subtype.val (Option.some.inj hd))
