import OMAStatements.S_mo_368601
import Mathlib

/-!
Cantor space is its own chart. In a chart `h : U ≃ₜ Cantor` around `x`, a clopen neighbourhood
of `h x` inside the image of `V ∩ U` pulls back to a compact open neighbourhood of `x` inside `V`.
An open singleton `{x}` would give an open singleton of Cantor space, which is impossible since
every basic open set leaves a coordinate free.
-/

theorem OMA.solution : type_of% @OMA.S_mo_368601.main := by
  have hnoiso : ∀ p : ℕ → Bool, ¬ IsOpen ({p} : Set (ℕ → Bool)) := by
    intro p hp
    obtain ⟨s, u, hu, hsub⟩ := isOpen_pi_iff.1 hp p rfl
    have hn : s.sup id + 1 ∉ s := fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)
    have hq : Function.update p (s.sup id + 1) (!p (s.sup id + 1)) ∈ ({p} : Set (ℕ → Bool)) := by
      apply hsub
      intro i hi
      rw [Function.update_of_ne (fun h => hn (by rw [← h]; exact hi))]
      exact (hu i hi).2
    have := congrFun (Set.mem_singleton_iff.1 hq) (s.sup id + 1)
    rw [Function.update_self] at this
    generalize p (s.sup id + 1) = b at this
    cases b <;> exact absurd this (by decide)
  refine ⟨fun x => ⟨Set.univ, isOpen_univ, Set.mem_univ x, ⟨Homeomorph.Set.univ _⟩⟩, ?_⟩
  intro X _ _ hX
  refine ⟨?_, ?_⟩
  · intro x V hV hxV
    obtain ⟨U, hU, hxU, ⟨h⟩⟩ := hX x
    have hW : IsOpen (h '' (Subtype.val ⁻¹' V)) :=
      h.isOpenMap _ (hV.preimage continuous_subtype_val)
    obtain ⟨Z, hZc, hxZ, hZW⟩ := compact_exists_isClopen_in_isOpen hW ⟨⟨x, hxU⟩, hxV, rfl⟩
    refine ⟨Subtype.val '' (h ⁻¹' Z), ⟨⟨x, hxU⟩, hxZ, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hZW hy
      rw [← h.injective hzy]
      exact hz
    · exact hU.isOpenMap_subtype_val _ (hZc.isOpen.preimage h.continuous)
    · exact (h.isCompact_preimage.2 hZc.isClosed.isCompact).image continuous_subtype_val
  · intro x hx
    obtain ⟨U, hU, hxU, ⟨h⟩⟩ := hX x
    apply hnoiso (h ⟨x, hxU⟩)
    have h1 : IsOpen (Subtype.val ⁻¹' ({x} : Set X) : Set U) := hx.preimage continuous_subtype_val
    have h2 : (Subtype.val ⁻¹' ({x} : Set X) : Set U) = {⟨x, hxU⟩} := by
      ext y
      rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    rw [h2] at h1
    have h3 := h.isOpenMap _ h1
    rwa [Set.image_singleton] at h3
