import OMAStatements.S_mo_406790
import Mathlib

/-!
Greedy Besicovitch selection: repeatedly pick a point of largest radius and discard the points
it covers. The chosen centres are pairwise farther apart than both radii, so two balls through a
common point p cannot have centres of the same colour after translating by p⁻¹.
-/

theorem OMA.solution : type_of% @OMA.S_mo_406790.main := by
  intro G _ _ hinv k color hcol F E hE
  classical
  have hr0 : ∃ r : G → ℕ, ∀ x ∈ E, (x, r x) ∈ F :=
    ⟨fun x => if h : ∃ r : ℕ, (x, r) ∈ F then h.choose else 0, fun x hx => by
      have h := hE x hx
      show (x, if h : ∃ r : ℕ, (x, r) ∈ F then h.choose else 0) ∈ F
      rw [dif_pos h]
      exact h.choose_spec⟩
  obtain ⟨r, hr⟩ := hr0
  have hsel : ∀ E' : Finset G, ∃ S : Finset G, S ⊆ E' ∧
      (∀ x ∈ E', ∃ y ∈ S, dist x y ≤ (r y : ℝ)) ∧
      (∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → max (r y : ℝ) (r y') < dist y y') := by
    intro E'
    induction E' using Finset.strongInduction with
    | H E' ih =>
      by_cases hne : E'.Nonempty
      · obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image E' r hne
        have hss : E'.filter (fun z => ¬ dist z x ≤ (r x : ℝ)) ⊂ E' :=
          Finset.filter_ssubset.2 ⟨x, hx, by simp⟩
        obtain ⟨S', hS'sub, hS'cov, hS'sep⟩ := ih _ hss
        have key : ∀ y' ∈ S', max (r x : ℝ) (r y') < dist x y' := by
          intro y' hy'
          have h1 := Finset.mem_filter.1 (hS'sub hy')
          have h2 : (r y' : ℝ) ≤ r x := by exact_mod_cast hmax y' h1.1
          have h3 := not_le.1 h1.2
          rw [dist_comm]
          exact max_lt h3 (lt_of_le_of_lt h2 h3)
        refine ⟨insert x S', ?_, ?_, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.1 hz with h | h
          · rw [h]; exact hx
          · exact Finset.filter_subset _ _ (hS'sub h)
        · intro z hz
          by_cases hzx : dist z x ≤ (r x : ℝ)
          · exact ⟨x, Finset.mem_insert_self _ _, hzx⟩
          · obtain ⟨y, hy, hd⟩ := hS'cov z (Finset.mem_filter.2 ⟨hz, hzx⟩)
            exact ⟨y, Finset.mem_insert_of_mem hy, hd⟩
        · intro y hy y' hy' hne'
          rcases Finset.mem_insert.1 hy with h | h
          · rcases Finset.mem_insert.1 hy' with h' | h'
            · exact absurd (h.trans h'.symm) hne'
            · rw [h]; exact key y' h'
          · rcases Finset.mem_insert.1 hy' with h' | h'
            · rw [h', max_comm, dist_comm]; exact key y h
            · exact hS'sep y h y' h' hne'
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
  obtain ⟨S, hSsub, hScov, hSsep⟩ := hsel E
  refine ⟨S.image (fun y => (y, r y)), ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨hr y (hSsub hy), hSsub hy⟩
  · intro x hx
    obtain ⟨y, hy, hd⟩ := hScov x hx
    exact ⟨(y, r y), Finset.mem_image_of_mem _ hy, hd⟩
  · intro p
    have hd1 : ∀ y : G, dist (1 : G) (p⁻¹ * y) = dist p y := by
      intro y
      rw [← hinv p⁻¹ p y, inv_mul_cancel]
    refine le_trans (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin k)))
      (fun b : G × ℕ => color (p⁻¹ * b.1)) (fun b _ => Finset.mem_univ _) ?_) (by simp)
    intro b hb b' hb' hc
    obtain ⟨hbB, hbp⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
    obtain ⟨hbB', hbp'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb')
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hbB
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hbB'
    have hc' : color (p⁻¹ * y) = color (p⁻¹ * y') := hc
    by_cases hyy : y = y'
    · rw [hyy]
    · exfalso
      have h1 := hcol hc'
      rw [hinv, hd1, hd1] at h1
      have h2 := hSsep y hy y' hy' hyy
      have h3 : max (dist p y) (dist p y') ≤ max (r y : ℝ) (r y') := max_le_max hbp hbp'
      linarith
