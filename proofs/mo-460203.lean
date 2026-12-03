import OMAStatements.S_mo_460203

open OMA.S_mo_460203

theorem OMA.solution : type_of% @OMA.S_mo_460203.main := by
  constructor
  · intro η h
    obtain ⟨ha,hb,hc⟩ := h
    let e : Fin 0 → Fin 0 := Fin.elim0
    let l : (Fin 0 → Fin 0) → Fin 1 ⊕ Fin 0 := fun _ => Sum.inl 0
    let r : (Fin 0 → Fin 0) → Fin 0 ⊕ Fin 1 := fun _ => Sum.inr 0
    have hl : ∃ f, η 0 1 0 l = Sum.inl f := by
      cases h : η 0 1 0 l with
      | inl f => exact ⟨f,rfl⟩
      | inr f => exact (f e).elim0
    have hr : ∃ f, η 0 0 1 r = Sum.inr f := by
      cases h : η 0 0 1 r with
      | inl f => exact (f e).elim0
      | inr f => exact ⟨f,rfl⟩
    obtain ⟨f,hf⟩ := hl
    obtain ⟨g,hg⟩ := hr
    have hL := hc 0 1 0 1 Fin.elim0 l
    have hR := hb 0 0 1 1 Fin.elim0 r
    rw [hf] at hL
    rw [hg] at hR
    let L : (Fin 0 → Fin 0) → Fin 1 ⊕ Fin 1 := fun _ => Sum.inl 0
    let R : (Fin 0 → Fin 0) → Fin 1 ⊕ Fin 1 := fun _ => Sum.inr 0
    change η 0 1 1 L = Sum.inl f at hL
    change η 0 1 1 R = Sum.inr g at hR
    have H₁ := ha 0 1 1 1 Fin.elim0 L
    have H₂ := ha 0 1 1 1 Fin.elim0 R
    rw [hL] at H₁
    rw [hR] at H₂
    have he : (fun h : Fin 1 → Fin 0 => L (h ∘ Fin.elim0)) =
        (fun h : Fin 1 → Fin 0 => R (h ∘ Fin.elim0)) := by
      funext k
      exact (k 0).elim0
    rw [he] at H₁
    have H := H₁.symm.trans H₂
    simp only [Sum.map_inl, Sum.map_inr, Sum.inl_ne_inr] at H
  · intro η h
    obtain ⟨ha,hb,hc⟩ := h
    let l : (Fin 1 → Fin 1) → Fin 1 ⊕ Fin 0 := fun _ => Sum.inl 0
    let r : (Fin 0 → Fin 1) → Fin 0 ⊕ Fin 1 := fun _ => Sum.inr 0
    have hl : ∃ f, η 1 1 0 l = Sum.inl f := by
      cases h : η 1 1 0 l with
      | inl f => exact ⟨f,rfl⟩
      | inr f => exact (f id).elim0
    have hr : ∃ f, η 0 1 1 r = Sum.inr f := by
      cases h : η 0 1 1 r with
      | inl f => exact (f Fin.elim0).elim0
      | inr f => exact ⟨f,rfl⟩
    obtain ⟨f,hf⟩ := hl
    obtain ⟨g,hg⟩ := hr
    have hL := hc 1 1 0 1 Fin.elim0 l
    have hR := ha 0 1 1 1 Fin.elim0 r
    rw [hf] at hL
    rw [hg] at hR
    let L : (Fin 1 → Fin 1) → Fin 1 ⊕ Fin 1 := fun _ => Sum.inl 0
    let R : (Fin 1 → Fin 1) → Fin 1 ⊕ Fin 1 := fun _ => Sum.inr 0
    change η 1 1 1 L = Sum.inl f at hL
    change η 1 1 1 R = Sum.inr (fun h => g (h ∘ Fin.elim0)) at hR
    let G : (Fin 1 → Fin 2) → Fin 1 ⊕ Fin 1 :=
      fun h => if h 0 = 0 then Sum.inl 0 else Sum.inr 0
    have H₁ := hb 1 1 2 1 (fun _ => 0) G
    have H₂ := hb 1 1 2 1 (fun _ => 1) G
    change η 1 1 1 L = _ at H₁
    change η 1 1 1 R = _ at H₂
    rw [hL] at H₁
    rw [hR] at H₂
    cases hη : η 1 2 1 G <;> rw [hη] at H₁ H₂
    · simp only [Sum.map_inl, Sum.inr_ne_inl] at H₂
    · simp only [Sum.map_inr, Sum.inl_ne_inr] at H₁
