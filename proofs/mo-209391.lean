import OMAStatements.S_mo_209391
import Mathlib

open Topology in
theorem OMA.solution : type_of% @OMA.S_mo_209391.main := by
  refine ⟨?_, ?_⟩
  · rintro X _ _ ⟨f, hemb, hd, hns⟩ hT2
    have hc : IsClosed (Set.range f) := (isCompact_range hemb.continuous).isClosed
    have : Set.range f = Set.univ := by rw [← hc.closure_eq]; exact hd.closure_range
    exact hns (Set.range_eq_univ.mp this)
  · let f : CofiniteTopology ℕ → CofiniteTopology ℕ :=
      fun n => CofiniteTopology.of (CofiniteTopology.of.symm n + 1)
    have hinj : Function.Injective f := by
      intro a b h
      simpa [f] using h
    have h0 : ∀ n, f n ≠ CofiniteTopology.of 0 := by
      intro n h
      have := congrArg CofiniteTopology.of.symm h
      simp [f] at this
    have hpre : ∀ t : Set (CofiniteTopology ℕ), IsOpen t → IsOpen (f ⁻¹' t) := by
      intro t ht
      rw [CofiniteTopology.isOpen_iff] at ht ⊢
      intro hne
      obtain ⟨x, hx⟩ := hne
      have := ht ⟨f x, hx⟩
      rw [← Set.preimage_compl]
      exact this.preimage hinj.injOn
    refine ⟨f, ?_, ?_, ?_⟩
    · refine ⟨⟨?_⟩, hinj⟩
      ext s
      rw [isOpen_induced_iff]
      constructor
      · intro hs
        by_cases hse : s = ∅
        · exact ⟨∅, isOpen_empty, by simp [hse]⟩
        · refine ⟨f '' s ∪ (Set.range f)ᶜ, ?_, ?_⟩
          · rw [CofiniteTopology.isOpen_iff]
            intro _
            have hsf : sᶜ.Finite := (CofiniteTopology.isOpen_iff.mp hs)
              (Set.nonempty_iff_ne_empty.mpr hse)
            apply (hsf.image f).subset
            intro y hy
            simp only [Set.compl_union, compl_compl, Set.mem_inter_iff, Set.mem_compl_iff,
              Set.mem_image, Set.mem_range] at hy
            obtain ⟨hy1, ⟨x, rfl⟩⟩ := hy
            exact ⟨x, fun hx => hy1 ⟨x, hx, rfl⟩, rfl⟩
          · ext x
            simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Set.mem_compl_iff,
              Set.mem_range, not_exists]
            constructor
            · rintro (⟨y, hy, hxy⟩ | h)
              · rwa [← hinj hxy]
              · exact absurd rfl (h x)
            · intro hx; exact Or.inl ⟨x, hx, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact hpre t ht
    · show Dense (Set.range f)
      rw [dense_iff_inter_open]
      intro U hU hUne
      have hfin : Uᶜ.Finite := CofiniteTopology.isOpen_iff.mp hU hUne
      obtain ⟨N, hN⟩ := (hfin.image CofiniteTopology.of.symm).bddAbove
      refine ⟨f (CofiniteTopology.of N), ?_, ⟨_, rfl⟩⟩
      by_contra hc
      have := hN ⟨f (CofiniteTopology.of N), hc, rfl⟩
      simp [f] at this
    · intro hs
      obtain ⟨n, hn⟩ := hs (CofiniteTopology.of 0)
      exact h0 n hn
