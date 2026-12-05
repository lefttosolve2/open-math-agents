import OMAReductions.R_Erdos1174_erdos_1174_parts_i_R1

theorem OMA.solution : OMA.R_Erdos1174_erdos_1174_parts_i_R1.H1 := by
  classical
  rintro ⟨V,E,sym,irr,noFour,tri⟩
  let G : SimpleGraph V := { Adj := E, symm := ⟨sym⟩, loopless := ⟨irr⟩ }
  refine ⟨V,G,?_,?_⟩
  · intro S h
    obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := Finset.card_eq_four.mp h.card_eq
    have ma : a ∈ ({a,b,c,d}:Finset V) := by simp
    have mb : b ∈ ({a,b,c,d}:Finset V) := by simp
    have mc : c ∈ ({a,b,c,d}:Finset V) := by simp
    have md : d ∈ ({a,b,c,d}:Finset V) := by simp
    exact noFour a b c d (h.isClique ma mb ab) (h.isClique ma mc ac) (h.isClique ma md ad)
      (h.isClique mb mc bc) (h.isClique mb md bd) (h.isClique mc md cd)
  · intro col
    exact tri (fun x y => col s(x,y)) (fun x y => congrArg col Sym2.eq_swap)
