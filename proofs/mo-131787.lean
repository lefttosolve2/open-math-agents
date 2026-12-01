import OMAStatements.S_mo_131787
import Mathlib

/-- In a tree order, among the ancestors `v ⊓ c` (`c ∈ T`, `T` meet-closed) at most one lies
outside `T`. -/
theorem OMA.L131787_two {α : Type} [SemilatticeInf α] [DecidableEq α]
    (hc : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (T : Finset α)
    (hT : ∀ a ∈ T, ∀ b ∈ T, a ⊓ b ∈ T) (v : α) :
    ((T.image (v ⊓ ·)) \ T).card ≤ 1 := by
  have key : ∀ c ∈ T, ∀ c' ∈ T, v ⊓ c ∉ T → v ⊓ c ≤ v ⊓ c' → v ⊓ c = v ⊓ c' := by
    intro c hcT c' hc'T hn hle
    have hm1 : v ⊓ c' ∈ Set.Iic c' := inf_le_right
    have hm2 : c ⊓ c' ∈ Set.Iic c' := inf_le_right
    rcases (hc c').total hm1 hm2 with h | h
    · exact le_antisymm hle (le_inf inf_le_left (h.trans inf_le_left))
    · exfalso
      apply hn
      have e : v ⊓ c = c ⊓ c' :=
        le_antisymm (le_inf inf_le_right (hle.trans inf_le_right))
          (le_inf (h.trans inf_le_left) inf_le_left)
      rw [e]
      exact hT c hcT c' hc'T
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_sdiff, Finset.mem_image] at ha hb
  obtain ⟨⟨c, hcT, rfl⟩, haT⟩ := ha
  obtain ⟨⟨c', hc'T, rfl⟩, hbT⟩ := hb
  rcases (hc v).total (show v ⊓ c ∈ Set.Iic v from inf_le_left)
      (show v ⊓ c' ∈ Set.Iic v from inf_le_left) with h | h
  · exact key c hcT c' hc'T haT h
  · exact (key c' hc'T c hcT hbT h).symm

/-- A meet-closed superset of size at most `2k - 1`. -/
theorem OMA.L131787_ex {α : Type} [SemilatticeInf α] [DecidableEq α]
    (hc : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) : ∀ S : Finset α, S.Nonempty →
    ∃ T : Finset α, S ⊆ T ∧ (∀ a ∈ T, ∀ b ∈ T, a ⊓ b ∈ T) ∧ T.card ≤ 2 * S.card - 1 := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro hS; exact absurd hS (by simp)
  | @insert v S hvS ih =>
    intro _
    rcases S.eq_empty_or_nonempty with h0 | hne
    · subst h0
      refine ⟨{v}, by simp, ?_, by simp⟩
      intro a ha b hb
      simp only [Finset.mem_singleton] at ha hb ⊢
      rw [ha, hb, inf_idem]
    · obtain ⟨T, hST, hTc, hTcard⟩ := ih hne
      refine ⟨insert v (T ∪ T.image (v ⊓ ·)), ?_, ?_, ?_⟩
      · intro x hx
        rw [Finset.mem_insert] at hx ⊢
        rcases hx with rfl | hx
        · left; rfl
        · right; exact Finset.mem_union_left _ (hST hx)
      · intro a ha b hb
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at ha hb ⊢
        rcases ha with rfl | ha | ⟨c, hcT, rfl⟩ <;> rcases hb with rfl | hb | ⟨c', hc'T, rfl⟩
        · left; exact inf_idem _
        · right; right; exact ⟨b, hb, rfl⟩
        · right; right; exact ⟨c', hc'T, by rw [← inf_assoc, inf_idem]⟩
        · right; right; exact ⟨a, ha, inf_comm _ _⟩
        · right; left; exact hTc a ha b hb
        · right; right; exact ⟨a ⊓ c', hTc a ha c' hc'T, by ac_rfl⟩
        · right; right; exact ⟨c, hcT, by ac_rfl⟩
        · right; right; exact ⟨c ⊓ b, hTc c hcT b hb, by ac_rfl⟩
        · right; right; exact ⟨c ⊓ c', hTc c hcT c' hc'T, by ac_rfl⟩
      · have h2 := OMA.L131787_two hc T hTc v
        have h3 : (T ∪ T.image (v ⊓ ·)).card ≤ T.card + 1 := by
          rw [← Finset.union_sdiff_self_eq_union]
          exact (Finset.card_union_le _ _).trans (by omega)
        have h4 := Finset.card_insert_le v (T ∪ T.image (v ⊓ ·))
        have h5 : (insert v S).card = S.card + 1 := Finset.card_insert_of_notMem hvS
        have h6 : 1 ≤ S.card := Finset.card_pos.mpr hne
        omega

theorem OMA.solution : type_of% @OMA.S_mo_131787.main := by
  intro α _ _ _ hc S hS m
  obtain ⟨T, hST, hTc, hTcard⟩ := OMA.L131787_ex hc S hS
  have hsub : ∀ m : ℕ, OMA.S_mo_131787.lcaStep^[m] S ⊆ T := by
    intro m
    induction m with
    | zero => simpa using hST
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro x hx
      unfold OMA.S_mo_131787.lcaStep at hx
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product] at hx
      rcases hx with hx | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      · exact ih hx
      · exact hTc a (ih ha) b (ih hb)
  exact (Finset.card_le_card (hsub m)).trans hTcard
