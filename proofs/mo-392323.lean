import OMAStatements.S_mo_392323

open OMA.S_mo_392323

theorem OMA.solution : type_of% @OMA.S_mo_392323.main := by
  have extend (W : Type) (Γ Δ : Set (W → Prop)) (A B : W → Prop) (w : W) :
      internalize Γ (insert A Δ) w →
        internalize Γ (insert (fun v => A v ∨ B v) Δ) w := by
    intro h hΓ
    obtain ⟨Q, hQ, hQw⟩ := h hΓ
    rcases Set.mem_insert_iff.mp hQ with hQA | hQΔ
    · subst Q
      exact ⟨fun v => A v ∨ B v, by simp, Or.inl hQw⟩
    · exact ⟨Q, Set.mem_insert_iff.mpr (Or.inr hQΔ), hQw⟩
  constructor
  · intro W Γ Δ A B
    constructor
    · intro w h
      refine ⟨internalize Γ (insert (fun v => A v ∨ B v) Δ), by simp, ?_⟩
      exact extend W Γ Δ A B w (h _ (by simp))
    · intro h w
      exact extend W Γ Δ A B w (h w)
  · let P : Bool → Prop := fun w => w = false
    have hempty (w : Bool) : ∀ Q ∈ (∅ : Set (Bool → Prop)), Q w := by
      simp
    refine ⟨Bool, ∅, {P}, ∅, ∅, ?_, ?_⟩
    · intro h
      obtain ⟨Q, hQ, hQw⟩ := h true (hempty true)
      have hEq : Q = P := Set.mem_singleton_iff.mp hQ
      subst Q
      simp [P] at hQw
    · intro h
      have hsource : internalize (∅ : Set (Bool → Prop)) {P} false := by
        intro hΓ
        exact ⟨P, by simp, rfl⟩
      have hleft :
          ∀ R ∈ ({internalize (∅ : Set (Bool → Prop)) {P}} : Set (Bool → Prop)),
            R false := by
        intro R hR
        have hEq : R = internalize (∅ : Set (Bool → Prop)) {P} :=
          Set.mem_singleton_iff.mp hR
        subst R
        exact hsource
      obtain ⟨Q, hQ, hQw⟩ := h false hleft
      have hEq : Q = internalize (∅ : Set (Bool → Prop)) ∅ :=
        Set.mem_singleton_iff.mp hQ
      subst Q
      obtain ⟨R, hR, _⟩ := hQw (hempty false)
      simpa using hR
