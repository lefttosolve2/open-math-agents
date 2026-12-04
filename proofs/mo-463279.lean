import OMAStatements.S_mo_463279
open OMA.S_mo_463279

private def mo463279FreeMap (X : Type) (A : Act) :
    Map (Free X) A ≃ (X → A.X) where
  toFun f x := f.val (true, x)
  invFun g :=
    ⟨fun t => if t.1 then g t.2 else A.p (g t.2), by
      intro t
      rcases t with ⟨b, x⟩
      cases b
      · exact (A.idem (g x)).symm
      · rfl⟩
  left_inv f := by
    apply Subtype.ext
    funext t
    rcases t with ⟨b, x⟩
    cases b
    · exact (f.property (true, x)).symm
    · rfl
  right_inv g := by
    funext x
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_463279.main := by
  refine ⟨fun X A => ⟨mo463279FreeMap X A⟩, ?_, ?_, ?_⟩
  · intro X Y
    exact ⟨{
      toFun := fun f x b => f (b, x)
      invFun := fun g t => g t.2 t.1
      left_inv := fun f => by
        funext t
        cases t
        rfl
      right_inv := fun g => rfl }⟩
  · intro h
    obtain ⟨u⟩ := h (Free Unit)
    let f : Map (Free Unit) (Free Unit) := ⟨id, fun _ => rfl⟩
    let g : Map (Free Unit) (Free Unit) := ⟨fun _ => (false, ()), fun _ => rfl⟩
    have hfg : f = g := (u.uniq f).trans (u.uniq g).symm
    have hb : true = false :=
      congrArg (fun k : Map (Free Unit) (Free Unit) => (k.val (true, ())).1) hfg
    cases hb
  · intro Ω h hΩ
    classical
    obtain ⟨e⟩ := h (Free Unit)
    obtain ⟨eΩ⟩ := hΩ
    let k : Sub (Free Unit) ≃ (Unit → Ω.X) :=
      e.symm.trans (mo463279FreeMap Unit Ω)
    let F : Sub (Free Unit) → Set Unit := fun s => eΩ (k s ())
    have hF : Function.Injective F := by
      intro s t hst
      apply k.injective
      funext x
      cases x
      exact eΩ.injective hst
    let s₀ : Sub (Free Unit) := ⟨∅, by simp⟩
    let s₁ : Sub (Free Unit) := ⟨{t | t.1 = false}, fun _ _ => rfl⟩
    let s₂ : Sub (Free Unit) := ⟨Set.univ, fun _ _ => Set.mem_univ _⟩
    have h₀₁ : s₀ ≠ s₁ := by
      intro hst
      have hm : (false, ()) ∈ s₁.val := rfl
      rw [← hst] at hm
      exact hm
    have h₀₂ : s₀ ≠ s₂ := by
      intro hst
      have hm : (false, ()) ∈ s₂.val := Set.mem_univ _
      rw [← hst] at hm
      exact hm
    have h₁₂ : s₁ ≠ s₂ := by
      intro hst
      have hm : (true, ()) ∈ s₂.val := Set.mem_univ _
      rw [← hst] at hm
      have hb : true = false := hm
      cases hb
    have casesSet (s : Set Unit) : s = ∅ ∨ s = Set.univ := by
      by_cases hs : () ∈ s
      · right
        ext x
        cases x
        simp [hs]
      · left
        ext x
        cases x
        simp [hs]
    rcases casesSet (F s₀) with h₀ | h₀ <;>
      rcases casesSet (F s₁) with h₁ | h₁ <;>
      rcases casesSet (F s₂) with h₂ | h₂ <;>
      first
      | exact h₀₁ (hF (h₀.trans h₁.symm))
      | exact h₀₂ (hF (h₀.trans h₂.symm))
      | exact h₁₂ (hF (h₁.trans h₂.symm))
