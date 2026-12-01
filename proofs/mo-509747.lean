import OMAStatements.S_mo_509747
namespace Counter
abbrev P (t : unitInterval) (b : Bool) := b = false ∨ t ≠ 0
abbrev M (t : unitInterval) := {b : Bool // P t b}
abbrev E := Fin 0 → ℝ
noncomputable def pt (t : unitInterval) (b : Bool) : M t := if h : P t b then ⟨b,h⟩ else ⟨false, Or.inl rfl⟩
noncomputable def chart (t : unitInterval) (b : Bool) : OpenPartialHomeomorph (M t) E where
  toFun := fun _ => 0
  invFun := fun _ => pt t b
  source := {x | x.val = b}
  target := { x | P t b }
  map_source' := by intro x hx; change x.val = b at hx; exact hx ▸ x.property
  map_target' := by intro x hx; change P t b at hx; change (pt t b).val = b; simp [pt,hx]
  left_inv' := by intro x hx; change x.val = b at hx; subst b; apply Subtype.ext; change (pt t x.val).val = x.val; simp [pt,x.property]
  right_inv' := by intros; apply Subsingleton.elim
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const
  open_source := isOpen_discrete _
  open_target := by by_cases h : P t b <;> simp [h]
end Counter
open Counter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509747.main) := by
  classical
  intro H
  obtain ⟨e⟩ := H 0 M Bool chart (by intro t x; exact ⟨x.val,rfl⟩) (by
    intro i j
    dsimp only
    constructor
    · by_cases h : j = i
      · subst i
        change IsOpen {q : E × unitInterval | P q.2 j ∧ (pt q.2 j).val = j}
        have eq : {q : E × unitInterval | P q.2 j ∧ (pt q.2 j).val = j} = {q | P q.2 j} := by
          ext q; change (P q.2 j ∧ (pt q.2 j).val = j) ↔ P q.2 j; constructor
          · exact And.left
          · intro hp; exact ⟨hp, by simp [pt,hp]⟩
        rw [eq]; cases j
        · simp [P]
        · simpa [P] using (isOpen_ne_fun continuous_snd (continuous_const : Continuous (fun _ : E × unitInterval => (0 : unitInterval))))
      · convert isOpen_empty (X := E × unitInterval) using 1
        ext q; change (P q.2 j ∧ (pt q.2 j).val = i) ↔ False
        constructor
        · rintro ⟨hp,he⟩; exact h (by simpa [pt,hp] using he)
        · exact False.elim
    · exact (continuous_const.prodMk continuous_snd).continuousOn)
  let a : M 1 := ⟨false, Or.inl rfl⟩
  let b : M 1 := ⟨true, Or.inr one_ne_zero⟩
  have hs (x : M 0) : x.val = false := x.property.resolve_right (not_not_intro rfl)
  have he : e.symm a = e.symm b := Subtype.ext ((hs _).trans (hs _).symm)
  have := congrArg Subtype.val (e.symm.injective he)
  contradiction
