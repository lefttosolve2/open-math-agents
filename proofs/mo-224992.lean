import OMAStatements.S_mo_224992

theorem OMA.solution : type_of% @OMA.S_mo_224992.main := by
  let P := {n : ℕ // 0 < n}
  let cat (x y : P) : P := ⟨x.1+y.1,by omega⟩
  let a : P := ⟨1,by decide⟩
  refine ⟨P,cat,a,a,fun x y => y.1 ≤ x.1,?_,?_,?_,?_,?_⟩
  · intro x y z
    apply Subtype.ext
    exact (Nat.add_assoc _ _ _).symm
  · intro x y z w h
    have he : x.1+y.1=z.1+w.1 := congrArg Subtype.val h
    rcases lt_trichotomy x.1 z.1 with hl|heq|hg
    · right
      refine ⟨⟨z.1-x.1,by omega⟩,Or.inl ⟨Subtype.ext ?_,Subtype.ext ?_⟩⟩ <;>
        simp [cat] <;> omega
    · exact Or.inl ⟨Subtype.ext heq,Subtype.ext (by omega)⟩
    · right
      refine ⟨⟨x.1-z.1,by omega⟩,Or.inr ⟨Subtype.ext ?_,Subtype.ext ?_⟩⟩ <;>
        simp [cat] <;> omega
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    have he : 1=x+y := congrArg Subtype.val h
    omega
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    have he : 1=x+y := congrArg Subtype.val h
    omega
  · intro x y
    change y.1 ≤ x.1 ↔ _
    constructor
    · intro h
      by_cases he : y.1=x.1
      · exact Or.inl (Subtype.ext he)
      · exact Or.inr ⟨⟨x.1-y.1,by omega⟩,a,Or.inl (Subtype.ext (by
          change x.1 = y.1+(x.1-y.1)
          omega))⟩
    · rintro (rfl|⟨z,w,h|h|h⟩)
      · exact le_rfl
      · have he : x.1=y.1+z.1 := congrArg Subtype.val h
        omega
      · have he : x.1=z.1+y.1 := congrArg Subtype.val h
        omega
      · have he : x.1=z.1+y.1+w.1 := congrArg Subtype.val h
        omega
