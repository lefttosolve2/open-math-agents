import OMAStatements.S_mo_501482

namespace OMA.P_mo_501482
open OMA.S_mo_501482

theorem solution :
    ∃ f : (Bool × Bool) → (Bool × Bool) × Bool,
      Monotone f ∧
      LeftAdjointable f id Prod.fst (fun x => x.1.1) ∧
      LeftAdjointable f id Prod.snd (fun x => x.1.2) ∧
      ¬ LeftAdjointable f id id Prod.fst := by
  let f : Bool × Bool → (Bool × Bool) × Bool := fun p => (p, p.1 && p.2)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩
    refine ⟨⟨ha, hb⟩, ?_⟩
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> revert ha hb <;> decide
  · refine ⟨rfl, fun a => (a, false), fun a => ((a, false), false), ?_, ?_, ?_⟩
    · intro a ⟨x, y⟩; simp
    · intro a ⟨⟨x, y⟩, z⟩; simp
    · ext a <;> simp [f]
  · refine ⟨rfl, fun b => (false, b), fun b => ((false, b), false), ?_, ?_, ?_⟩
    · intro b ⟨x, y⟩; simp
    · intro b ⟨⟨x, y⟩, z⟩; simp
    · ext b <;> simp [f]
  · rintro ⟨_, l, r, hl, hr, hmate⟩
    have hl_eq : l (true, true) = (true, true) := by
      apply le_antisymm
      · exact (hl (true, true) (true, true)).mpr le_rfl
      · exact (hl (true, true) (l (true, true))).mp le_rfl
    have hr_eq : r (true, true) = ((true, true), false) := by
      apply le_antisymm
      · exact (hr (true, true) ((true, true), false)).mpr le_rfl
      · have h1 : (true, true) ≤ (r (true, true)).1 := (hr (true, true) (r (true, true))).mp le_rfl
        exact ⟨h1, Bool.false_le _⟩
    have hval := congr_fun hmate (true, true)
    simp only [Function.comp_apply, id_eq, hl_eq, hr_eq] at hval
    have h2 := congrArg Prod.snd hval
    simp [f] at h2

end OMA.P_mo_501482

theorem OMA.solution : type_of% @OMA.S_mo_501482.main := OMA.P_mo_501482.solution
