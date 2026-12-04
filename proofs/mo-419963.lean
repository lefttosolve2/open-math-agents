import OMAStatements.S_mo_419963

open OMA.S_mo_419963

namespace OMA.P_mo_419963

open TrivSqZeroExt

theorem mem_U {k : Type*} [Field k] (x : A k) : x ∈ U k ↔ x.fst = 0 ∧ x.snd.2 = 0 := by
  rw [U, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    simp [u]
  · rintro ⟨h1, h2⟩
    refine ⟨inl x.snd.1, ?_⟩
    ext
    · simp [u, h1]
    · simp [u]
    · simp [u, h2]

theorem mem_V {k : Type*} [Field k] (x : A k) : x ∈ V k ↔ x.fst = 0 ∧ x.snd.1 = 0 := by
  rw [V, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    simp [v]
  · rintro ⟨h1, h2⟩
    refine ⟨inl x.snd.2, ?_⟩
    ext
    · simp [v, h1]
    · simp [v, h2]
    · simp [v]

theorem atom_U {k : Type*} [Field k] : IsAtom (U k) := by
  refine ⟨?_, fun I hI => ?_⟩
  · intro h
    have hu : u k ∈ U k := Ideal.subset_span rfl
    rw [h, Ideal.mem_bot] at hu
    have := congrArg (fun x : A k => x.snd.1) hu
    simp [u] at this
  · by_contra hne
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hxU := (mem_U x).mp (hI.le hxI)
    have hc : x.snd.1 ≠ 0 := by
      intro hc
      apply hx0
      ext
      · simp [hxU.1]
      · simp [hc]
      · simp [hxU.2]
    apply hI.not_ge
    rw [U, Ideal.span_le, Set.singleton_subset_iff]
    have : u k = inl (x.snd.1)⁻¹ * x := by
      ext
      · simp [u, hxU.1]
      · simp [u, hc]
      · simp [u, hxU.2]
    rw [this]
    exact I.mul_mem_left _ hxI

theorem atom_V {k : Type*} [Field k] : IsAtom (V k) := by
  refine ⟨?_, fun I hI => ?_⟩
  · intro h
    have hu : v k ∈ V k := Ideal.subset_span rfl
    rw [h, Ideal.mem_bot] at hu
    have := congrArg (fun x : A k => x.snd.2) hu
    simp [v] at this
  · by_contra hne
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hxU := (mem_V x).mp (hI.le hxI)
    have hc : x.snd.2 ≠ 0 := by
      intro hc
      apply hx0
      ext
      · simp [hxU.1]
      · simp [hxU.2]
      · simp [hc]
    apply hI.not_ge
    rw [V, Ideal.span_le, Set.singleton_subset_iff]
    have : v k = inl (x.snd.2)⁻¹ * x := by
      ext
      · simp [v, hxU.1]
      · simp [v, hxU.2]
      · simp [v, hc]
    rw [this]
    exact I.mul_mem_left _ hxI

end OMA.P_mo_419963

open OMA.P_mo_419963 TrivSqZeroExt in
theorem OMA.solution : type_of% @OMA.S_mo_419963.main := by
  intro k _
  refine ⟨atom_U, atom_V, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hU hV
    rw [mem_U] at hU
    rw [mem_V] at hV
    ext
    · simp [hU.1]
    · simp [hV.2]
    · simp [hU.2]
  · rintro ⟨e, he, himg⟩
    have hvmem : v k ∈ ((U k ⊔ V k : Ideal (A k)) : Set (A k)) :=
      Ideal.mem_sup_right (Ideal.subset_span rfl)
    have hve : v k * e ∈ (U k : Set (A k)) := himg ▸ ⟨v k, hvmem, rfl⟩
    have h1 := ((mem_U _).mp hve).2
    have hfst : e.fst = 0 := by simpa [v] using h1
    have hsnd : e.snd = 0 := by
      have := congrArg TrivSqZeroExt.snd he.eq
      simpa [hfst] using this.symm
    have he0 : e = 0 := by
      ext
      · simp [hfst]
      · simp [hsnd]
      · simp [hsnd]
    have humem : u k ∈ (U k : Set (A k)) := Ideal.subset_span rfl
    rw [← himg] at humem
    obtain ⟨x, -, hx⟩ := humem
    rw [he0] at hx
    simp only [mul_zero] at hx
    have := congrArg (fun x : A k => x.snd.1) hx
    simp [u] at this
