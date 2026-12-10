import OMAStatements.S_mo_217779

open OMA.S_mo_217779

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217779.main) := by
  intro h
  have ht : ListedType 3 (CartanMatrix.B 3) 2 := by
    left
    exact ⟨by decide, rfl, rfl⟩
  obtain ⟨m, eqs, _, hall⟩ := h 3 (CartanMatrix.B 3) 2 ht
  letI hp : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hP := hall 2 hp (Padic 2) inferInstance inferInstance inferInstance
  obtain ⟨L, hfield, halg, hfin, hsplit, _⟩ := hP.2.1
  letI := hfield
  letI := halg
  letI := hfin
  letI : CharZero L := charZero_of_injective_algebraMap
    (algebraMap (Padic 2) L).injective
  have hL := hall 2 hp L hfield halg hfin
  have he : extendEquations (L := L) (extendEquations (L := Padic 2) eqs) =
      extendEquations (L := L) eqs := by
    unfold extendEquations
    rw [Set.image_image]
    congr 1
    funext f
    change MvPolynomial.map (algebraMap (Padic 2) L)
      (MvPolynomial.map (algebraMap ℚ (Padic 2)) f) = _
    rw [MvPolynomial.map_map]
    rw [Subsingleton.elim ((algebraMap (Padic 2) L).comp
      (algebraMap ℚ (Padic 2))) (algebraMap ℚ L)]
  have hs : HasSplitTorus (extendEquations (L := L) eqs) 3 := by
    rw [← he]
    exact hsplit
  have hr : HasRelativeRank (extendEquations (L := L) eqs) 2 := hL.2.2
  have hn := hr.2 3 hs
  omega
