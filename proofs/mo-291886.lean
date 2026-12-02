import OMAStatements.S_mo_291886
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291886.main := by
  intro n G _
  have partA : ∀ f ∈ OMA.S_mo_291886.coveringLabelings G,
      ∃ C : SimpleGraph (Set.range f),
        (∀ x y, C.Adj x y ↔ OMA.S_mo_291886.quotientAdj G f x.val y.val) ∧
        OMA.S_mo_291886.IsCover G C (fun a => ⟨f a, ⟨a, rfl⟩⟩) ∧ ¬ Function.Injective f := by
    intro f hf
    simp only [OMA.S_mo_291886.coveringLabelings, Finset.mem_filter, Finset.mem_univ,
      true_and] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    let C : SimpleGraph (Set.range f) :=
      { Adj := fun x y => OMA.S_mo_291886.quotientAdj G f x.val y.val
        symm := ⟨by
          rintro x y ⟨a, b, hab, ha, hb⟩
          exact ⟨b, a, hab.symm, hb, ha⟩⟩
        loopless := ⟨by
          rintro x ⟨a, b, hab, ha, hb⟩
          exact h2 a b hab (ha.trans hb.symm)⟩ }
    refine ⟨C, fun x y => Iff.rfl, ⟨?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩
    · intro a b hab; exact ⟨a, b, hab, rfl, rfl⟩
    · intro a y hy
      obtain ⟨w, hw, hfw, hu⟩ := h3 a y.val hy
      refine ⟨w, hw, Subtype.ext hfw, fun t ht hft => hu t ht ?_⟩
      exact congrArg Subtype.val hft
    · rintro hinj
      obtain ⟨a, b, hne, heq⟩ := h1
      exact hne (hinj heq)
  refine ⟨partA, ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf⟩
    obtain ⟨C, -, hC, hni⟩ := partA f hf
    exact ⟨Set.range f, C, _, hC, fun hinj => hni (fun a b h => by
      have := hinj (a₁ := a) (a₂ := b) (Subtype.ext h)
      exact this)⟩
  · rintro ⟨V, C, f, ⟨_, hadj, hcov⟩, hni⟩
    classical
    have hne : Nonempty (Fin n) := by
      by_contra h
      apply hni
      intro a
      exact (h ⟨a⟩).elim
    let r : V → Fin n := fun v => if h : ∃ b, f b = v then Classical.choose h else Classical.arbitrary _
    let f' : Fin n → Fin n := fun a => r (f a)
    have hP : ∀ a, f (f' a) = f a := by
      intro a
      have h : ∃ b, f b = f a := ⟨a, rfl⟩
      simp only [f', r, dif_pos h]
      exact Classical.choose_spec h
    have hiff : ∀ a b, f' a = f' b ↔ f a = f b := by
      intro a b
      constructor
      · intro h; rw [← hP a, ← hP b, h]
      · intro h; simp only [f', h]
    refine ⟨f', ?_⟩
    simp only [OMA.S_mo_291886.coveringLabelings, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_, ?_⟩
    · by_contra hc
      push Not at hc
      apply hni
      intro a b h
      by_contra hne
      exact hc a b hne ((hiff a b).2 h)
    · intro a b hab h
      have := hadj a b hab
      rw [(hiff a b).1 h] at this
      exact C.ne_of_adj this rfl
    · rintro a y ⟨a', b', hab, ha', hb'⟩
      have e1 : f a' = f a := (hiff a' a).1 ha'
      have hC := hadj a' b' hab
      rw [e1] at hC
      obtain ⟨w, hw, hfw, hu⟩ := hcov a (f b') hC
      refine ⟨w, hw, ?_, ?_⟩
      · rw [← hb']; exact (hiff w b').2 hfw
      · intro t ht hft
        apply hu t ht
        rw [← hb'] at hft
        exact (hiff t b').1 hft

