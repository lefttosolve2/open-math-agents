import OMAStatements.S_mo_182878
import Mathlib

/-!
Call `y` independent when no `b ∈ B` is contained in `y`. The complement of the image of a
selector (`c b ∈ b` for all `b`) is independent, and every independent `y` admits a selector
whose image avoids `y`. A maximal independent `x` then has `xᶜ` equal to the image of such a
selector (any missing point could be added to `x`), and this image is minimal; conversely a
minimal selector image has an independent complement which is maximal.
-/

theorem OMA.solution : type_of% @OMA.S_mo_182878.main := by
  intro n B x
  have F : ∀ c : B → Fin n, (∀ b : B, c b ∈ b.val) → ∀ b ∈ B, ¬ b ⊆ (B.attach.image c)ᶜ := by
    intro c hc b hb hsub
    have h1 : c ⟨b, hb⟩ ∈ B.attach.image c := Finset.mem_image_of_mem c (Finset.mem_attach B _)
    have h2 := hsub (hc ⟨b, hb⟩)
    rw [Finset.mem_compl] at h2
    exact h2 h1
  have Sel : ∀ y : Finset (Fin n), (∀ b ∈ B, ¬ b ⊆ y) →
      ∃ c : B → Fin n, (∀ b : B, c b ∈ b.val) ∧ B.attach.image c ⊆ yᶜ := by
    intro y hy
    have hex : ∀ b : B, ∃ v, v ∈ b.val ∧ v ∉ y := fun b => by
      obtain ⟨v, hv, hvy⟩ := Finset.not_subset.1 (hy b.val b.prop)
      exact ⟨v, hv, hvy⟩
    choose c hc hcy using hex
    refine ⟨c, hc, ?_⟩
    intro v hv
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_compl.2 (hcy b)
  constructor
  · rintro ⟨hx1, hx2⟩
    obtain ⟨c, hc, hsub⟩ := Sel x hx1
    have heq : B.attach.image c = xᶜ := by
      apply Finset.Subset.antisymm hsub
      intro v hv
      by_contra hvs
      have hvx : v ∉ x := Finset.mem_compl.1 hv
      have hind : ∀ b ∈ B, ¬ b ⊆ insert v x := by
        intro b hb hbsub
        have h1 := hbsub (hc ⟨b, hb⟩)
        have h2 : c ⟨b, hb⟩ ∈ B.attach.image c :=
          Finset.mem_image_of_mem c (Finset.mem_attach B _)
        rcases Finset.mem_insert.1 h1 with h | h
        · rw [← h] at hvs
          exact hvs h2
        · exact Finset.mem_compl.1 (hsub h2) h
      have h5 := Finset.mem_insert_self v x
      rw [hx2 (insert v x) (Finset.subset_insert v x) hind] at h5
      exact hvx h5
    refine ⟨?_, ?_⟩
    · show ∃ c : B → Fin n, (∀ b : B, c b ∈ b.val) ∧ xᶜ = B.attach.image c
      exact ⟨c, hc, heq.symm⟩
    · intro s hs hsx
      have hs' : ∃ c : B → Fin n, (∀ b : B, c b ∈ b.val) ∧ s = B.attach.image c := hs
      obtain ⟨c', hc', hc's⟩ := hs'
      have hind := F c' hc'
      rw [← hc's] at hind
      have hxs : x ⊆ sᶜ := by
        intro v hv
        rw [Finset.mem_compl]
        intro hvs
        exact Finset.mem_compl.1 (hsx hvs) hv
      have h6 := hx2 sᶜ hxs hind
      rw [← h6, compl_compl]
  · rintro ⟨hmem, hmin⟩
    have hmem' : ∃ c : B → Fin n, (∀ b : B, c b ∈ b.val) ∧ xᶜ = B.attach.image c := hmem
    obtain ⟨c, hc, hxc⟩ := hmem'
    have hind := F c hc
    rw [← hxc, compl_compl] at hind
    refine ⟨hind, ?_⟩
    intro y hxy hy
    obtain ⟨c', hc', hsub'⟩ := Sel y hy
    have ht : B.attach.image c' = xᶜ := hmin _
      (show ∃ c : B → Fin n, (∀ b : B, c b ∈ b.val) ∧ B.attach.image c' = B.attach.image c
        from ⟨c', hc', rfl⟩)
      (hsub'.trans (Finset.compl_subset_compl.2 hxy))
    rw [ht] at hsub'
    exact Finset.Subset.antisymm (Finset.compl_subset_compl.1 hsub') hxy
