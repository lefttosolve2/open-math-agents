import OMAStatements.S_opg_circular_choosability_of_planar_graphs

private theorem distinctChoices {V C : Type*} [DecidableEq V] [DecidableEq C]
    (defaultColour : C) (L : V → Finset C) (s : Finset V)
    (hL : ∀ v ∈ s, s.card ≤ (L v).card) :
    ∃ c : V → C, (∀ v ∈ s, c v ∈ L v) ∧ Set.InjOn c (↑s : Set V) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => defaultColour, by simp, by simp⟩
  | @insert a s ha ih =>
    have hlen : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    obtain ⟨c, hc, hi⟩ := ih (fun v hv => by
      have h := hL v (Finset.mem_insert_of_mem hv)
      omega)
    have hl : (s.image c).card < (L a).card := by
      have h := hL a (Finset.mem_insert_self a s)
      have h' : (s.image c).card ≤ s.card := Finset.card_image_le
      omega
    obtain ⟨k, hk, hf⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
    have hdiff (v : V) (hv : v ∈ s) : v ≠ a :=
      fun e => ha (e ▸ hv)
    have hnot (v : V) (hv : v ∈ s) : c v ≠ k :=
      fun e => hf (Finset.mem_image.mpr ⟨v, hv, e⟩)
    refine ⟨Function.update c a k, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · simpa using hk
      · rw [Function.update_of_ne (hdiff v hv)]
        exact hc v hv
    · intro x hx y hy e
      change x ∈ insert a s at hx
      change y ∈ insert a s at hy
      rcases Finset.mem_insert.mp hx with hx | hx
      · subst x
        rcases Finset.mem_insert.mp hy with hy | hy
        · exact hy.symm
        · rw [Function.update_self, Function.update_of_ne (hdiff y hy)] at e
          exact (hnot y hy e.symm).elim
      · rcases Finset.mem_insert.mp hy with hy | hy
        · subst y
          rw [Function.update_of_ne (hdiff x hx), Function.update_self] at e
          exact (hnot x hx e).elim
        · rw [Function.update_of_ne (hdiff x hx), Function.update_of_ne (hdiff y hy)] at e
          exact hi hx hy e

theorem OMA.solution : type_of% @OMA.S_opg_circular_choosability_of_planar_graphs.main := by
  constructor
  · intro p L hL
    have hp : 0 < p := by
      have h := hL 0
      have he := Finset.card_le_univ (L 0)
      simp at he
      omega
    obtain ⟨c, hc, hi⟩ := distinctChoices (⟨0, hp⟩ : Fin p) L Finset.univ (by simpa using hL)
    exact ⟨c, fun v => hc v (Finset.mem_univ v), fun _ _ e => hi (by simp) (by simp) e⟩
  · rintro ⟨c, hc⟩
    have h := Fintype.card_le_of_injective c hc
    simp at h