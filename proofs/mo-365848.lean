import OMAStatements.S_mo_365848

theorem OMA.solution : type_of% @OMA.S_mo_365848.main := by
  intro X _
  constructor
  · intro h U hU
    by_contra hcon
    have hcon' : ∀ k, ∃ y, y ∈ U k ∧ y ∉ ⋃ n, ⋃ (_ : n ≠ k), U n := by
      intro k
      by_contra h'
      apply hcon
      exact ⟨k, fun y hy => by_contra fun hn => h' ⟨y, hy, hn⟩⟩
    choose x hxU hxn using hcon'
    have hinj : Function.Injective x := by
      intro a b hab
      by_contra hne
      apply hxn a
      simp only [Set.mem_iUnion]
      exact ⟨b, fun h => hne h.symm, hab ▸ hxU b⟩
    let A : Set X := Set.range x
    have hiso : ∀ k, IsOpen ({⟨x k, k, rfl⟩} : Set A) := by
      intro k
      refine ⟨U k, hU k, ?_⟩
      ext ⟨y, m, rfl⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
      constructor
      · intro hm
        by_contra hne
        have : m ≠ k := fun e => hne (e ▸ rfl)
        exact hxn m (by simp only [Set.mem_iUnion]; exact ⟨k, this.symm, hm⟩)
      · intro e; have e' : x m = x k := congrArg Subtype.val e
        rw [e']; exact hxU k
    have hfin := h A
    have hinf : Set.Infinite {x' : A | IsOpen ({x'} : Set A)} := by
      apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (⟨x k, k, rfl⟩ : A))
      · intro a b hab
        exact hinj (congrArg Subtype.val hab)
      · intro k; exact hiso k
    exact hinf hfin
  · intro h A
    by_contra hinf
    obtain ⟨V, hV⟩ : ∃ V : ℕ → Set X, True := ⟨fun _ => ∅, trivial⟩
    let e := Set.Infinite.natEmbedding _ hinf
    have hop : ∀ n, IsOpen ({(e n : A)} : Set A) := fun n => (e n).2
    have hV : ∀ n, ∃ O : Set X, IsOpen O ∧ ((↑) : A → X) ⁻¹' O = {(e n : A)} := by
      intro n
      exact isOpen_induced_iff.1 (hop n)
    choose O hO hOe using hV
    obtain ⟨k, hk⟩ := h O hO
    have hkm : ((e k : A) : X) ∈ O k := by
      have : (e k : A) ∈ ((↑) : A → X) ⁻¹' O k := by rw [hOe]; rfl
      exact this
    have := hk hkm
    simp only [Set.mem_iUnion] at this
    obtain ⟨m, hmk, hm⟩ := this
    have : (e k : A) ∈ ((↑) : A → X) ⁻¹' O m := hm
    rw [hOe] at this
    exact hmk (e.injective (Subtype.ext this)).symm
