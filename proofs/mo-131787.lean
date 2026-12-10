import OMAStatements.S_mo_131787

namespace Mo131787

open OMA.S_mo_131787

lemma inf_three_mem {α : Type} [SemilatticeInf α]
    (hchain : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (a b c : α) :
    a ⊓ b ⊓ c = a ⊓ b ∨ a ⊓ b ⊓ c = a ⊓ c := by
  rcases (hchain a).total (show a ⊓ b ∈ Set.Iic a from inf_le_left)
      (show a ⊓ c ∈ Set.Iic a from inf_le_left) with h | h
  · left
    exact inf_eq_left.mpr (h.trans inf_le_right)
  · right
    apply le_antisymm
    · exact le_inf (inf_le_left.trans inf_le_left) inf_le_right
    · exact le_inf (le_inf inf_le_left (h.trans inf_le_right)) inf_le_right

lemma lcaStep_subset {α : Type} [SemilatticeInf α] [DecidableEq α] (T : Finset α) :
    T ⊆ lcaStep T :=
  Finset.subset_union_left

lemma inf_mem_lcaStep {α : Type} [SemilatticeInf α] [DecidableEq α] {T : Finset α}
    {a b : α} (ha : a ∈ T) (hb : b ∈ T) : a ⊓ b ∈ lcaStep T :=
  Finset.mem_union_right T (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)

lemma lcaStep_idem {α : Type} [SemilatticeInf α] [DecidableEq α]
    (hchain : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) (S : Finset α) :
    lcaStep (lcaStep S) = lcaStep S := by
  apply Finset.Subset.antisymm _ (lcaStep_subset _)
  intro z hz
  rw [lcaStep, Finset.mem_union] at hz
  rcases hz with hz | hz
  · exact hz
  · obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_product] at huv
    rcases huv with ⟨huL, hvL⟩
    have hu : ∃ a b, a ∈ S ∧ b ∈ S ∧ u = a ⊓ b := by
      rw [lcaStep, Finset.mem_union] at huL
      rcases huL with huS | huI
      · exact ⟨u, u, huS, huS, (inf_idem u).symm⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp huI
        rw [Finset.mem_product] at hp
        exact ⟨p.1, p.2, hp.1, hp.2, rfl⟩
    have hv : ∃ c d, c ∈ S ∧ d ∈ S ∧ v = c ⊓ d := by
      rw [lcaStep, Finset.mem_union] at hvL
      rcases hvL with hvS | hvI
      · exact ⟨v, v, hvS, hvS, (inf_idem v).symm⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hvI
        rw [Finset.mem_product] at hp
        exact ⟨p.1, p.2, hp.1, hp.2, rfl⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := hu
    obtain ⟨c, d, hc, hd, rfl⟩ := hv
    rw [← inf_assoc]
    rcases inf_three_mem hchain a b c with h1 | h1
    · rw [h1]
      rcases inf_three_mem hchain a b d with h2 | h2 <;> rw [h2]
      · exact inf_mem_lcaStep ha hb
      · exact inf_mem_lcaStep ha hd
    · rw [h1]
      rcases inf_three_mem hchain a c d with h2 | h2 <;> rw [h2]
      · exact inf_mem_lcaStep ha hc
      · exact inf_mem_lcaStep ha hd

lemma lcaStep_mono {α : Type} [SemilatticeInf α] [DecidableEq α] {S T : Finset α}
    (hST : S ⊆ T) : lcaStep S ⊆ lcaStep T := by
  intro z hz
  rw [lcaStep, Finset.mem_union] at hz
  rcases hz with hz | hz
  · exact lcaStep_subset T (hST hz)
  · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_product] at hab
    exact inf_mem_lcaStep (hST hab.1) (hST hab.2)

lemma sdiff_eq_of_le {α : Type} [SemilatticeInf α] [DecidableEq α]
    (hchain : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) {S' : Finset α} {x y₁ y₂ : α}
    (hy₁ : y₁ ∈ S') (hy₂ : y₂ ∈ S') (hnot : x ⊓ y₁ ∉ lcaStep S') (hle : x ⊓ y₁ ≤ x ⊓ y₂) :
    x ⊓ y₁ = x ⊓ y₂ := by
  rcases (hchain y₂).total (show x ⊓ y₂ ∈ Set.Iic y₂ from inf_le_right)
      (show y₁ ⊓ y₂ ∈ Set.Iic y₂ from inf_le_right) with h | h
  · apply le_antisymm hle
    exact le_inf inf_le_left (h.trans inf_le_left)
  · exfalso
    apply hnot
    have heq : x ⊓ y₁ = y₁ ⊓ y₂ := by
      apply le_antisymm
      · exact le_inf inf_le_right (hle.trans inf_le_right)
      · exact le_inf (h.trans inf_le_left) inf_le_left
    rw [heq]
    exact inf_mem_lcaStep hy₁ hy₂

lemma card_lcaStep_le {α : Type} [SemilatticeInf α] [DecidableEq α]
    (hchain : ∀ x : α, IsChain (· ≤ ·) (Set.Iic x)) :
    ∀ S : Finset α, S.Nonempty → (lcaStep S).card ≤ 2 * S.card - 1 := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro hne
    exact absurd hne Finset.not_nonempty_empty
  | @insert x S' hx ih =>
    intro _
    by_cases hS' : S'.Nonempty
    · have hih := ih hS'
      have hsub : lcaStep S' ⊆ lcaStep (insert x S') := lcaStep_mono (Finset.subset_insert x S')
      have hcard_eq : (lcaStep (insert x S')).card ≤ (lcaStep S').card +
          ((lcaStep (insert x S')) \ (lcaStep S')).card := by
        have := Finset.card_sdiff_add_card_eq_card hsub
        omega
      have hsdiff : ((lcaStep (insert x S')) \ (lcaStep S')).card ≤ 2 := by
        let M := ((lcaStep (insert x S')) \ (lcaStep S')).erase x
        have hM_le : M.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro z₁ hz₁ z₂ hz₂
          have hmem : ∀ z ∈ M, ∃ y ∈ S', z ∉ lcaStep S' ∧ z = x ⊓ y := by
            intro z hzM
            rw [Finset.mem_erase, Finset.mem_sdiff] at hzM
            rcases hzM with ⟨hzx, hzL, hzNL⟩
            rw [lcaStep, Finset.mem_union] at hzL
            rcases hzL with hzI | hzIm
            · rw [Finset.mem_insert] at hzI
              rcases hzI with rfl | hzS'
              · exact absurd rfl hzx
              · exact absurd (lcaStep_subset S' hzS') hzNL
            · obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hzIm
              rw [Finset.mem_product, Finset.mem_insert, Finset.mem_insert] at hp
              rcases hp with ⟨ha | ha, hb | hb⟩
              · rw [ha, hb, inf_idem] at hpeq
                exact absurd hpeq.symm hzx
              · rw [ha] at hpeq
                exact ⟨p.2, hb, hzNL, hpeq.symm⟩
              · rw [hb, inf_comm] at hpeq
                exact ⟨p.1, ha, hzNL, hpeq.symm⟩
              · rw [← hpeq] at hzNL
                exact absurd (inf_mem_lcaStep ha hb) hzNL
          obtain ⟨y₁, hy₁, hnot₁, rfl⟩ := hmem z₁ hz₁
          obtain ⟨y₂, hy₂, hnot₂, rfl⟩ := hmem z₂ hz₂
          rcases (hchain x).total (show x ⊓ y₁ ∈ Set.Iic x from inf_le_left)
              (show x ⊓ y₂ ∈ Set.Iic x from inf_le_left) with h | h
          · exact sdiff_eq_of_le hchain hy₁ hy₂ hnot₁ h
          · exact (sdiff_eq_of_le hchain hy₂ hy₁ hnot₂ h).symm
        have hsubM : (lcaStep (insert x S')) \ (lcaStep S') ⊆ insert x M := by
          intro z hz
          by_cases hzx : z = x
          · rw [hzx]; exact Finset.mem_insert_self x M
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx, hz⟩)
        have hcardM : ((lcaStep (insert x S')) \ (lcaStep S')).card ≤ (insert x M).card :=
          Finset.card_le_card hsubM
        have hins := Finset.card_insert_le x M
        omega
      have hcard_ins : (insert x S').card = S'.card + 1 := Finset.card_insert_of_notMem hx
      have hpos : 1 ≤ S'.card := Finset.Nonempty.card_pos hS'
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'
      subst hS'
      have heq : lcaStep (insert x (∅ : Finset α)) = insert x (∅ : Finset α) := by
        ext z
        simp [lcaStep]
      rw [heq]
      simp

end Mo131787

theorem OMA.solution : type_of% @OMA.S_mo_131787.main := by
  intro α _ _ _ hchain S hS m
  rcases m with _ | m
  · simp only [Function.iterate_zero, id_eq]
    have hpos : 1 ≤ S.card := Finset.Nonempty.card_pos hS
    omega
  · have hiter : ∀ k : ℕ, (OMA.S_mo_131787.lcaStep^[k + 1] S) = OMA.S_mo_131787.lcaStep S := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Mo131787.lcaStep_idem hchain]
    rw [hiter m]
    exact Mo131787.card_lcaStep_le hchain S hS
