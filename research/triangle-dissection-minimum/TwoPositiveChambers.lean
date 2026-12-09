import TwoUnmatchedPairBound

open Fig8 TriLower.LatticeTable
namespace TriLower.TwoUnmatched

/-- When the second unpaired triangle touches the opposite side away from its ends,
both chambers have positive width. Each needs its own nine unequal squares. -/
theorem FullPairing.eighteen_le_of_two_chambers {D n : ℕ} {T : Fin n → Tile} {a b : Fin n}
    {ι : Type*} [Fintype ι] (P : FullPairing T a b ι) (C : CertifiedTable D T)
    (nf : Normalized D (T a) (T b)) (pa : 0<(T a).d) (pb : 0<(T b).d)
    (xpos : 0<(T b).a) (ypos : 0<(T b).b) : 18 ≤ Fintype.card ι := by
  classical
  obtain ⟨_,pl,el,properL⟩ := P.left_profile_exact C nf pa pb xpos
  have l := pl.nine_le_card (profile_nontrivial pl properL)
  rw [el] at l
  obtain ⟨aa,ab,ba,bb,split,total⟩ := nf
  have fresh : Normalized D ((reflect ∘ T) a) ((reflect ∘ T) b) :=
    ⟨ab,aa,bb,ba,by change (T b).b+(T b).a=(T a).d; omega,total⟩
  obtain ⟨_,pr,er,properR⟩ := P.reflected.left_profile_exact (reflect_certificate C) fresh pa pb ypos
  have r := pr.nine_le_card (profile_nontrivial pr properR)
  rw [er] at r
  have dis : Disjoint P.leftPairs P.reflected.leftPairs := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    have jx := (Finset.mem_filter.mp hj).2
    have jy := (Finset.mem_filter.mp hk).2
    change (T (P.up j)).a+(T (P.up j)).d ≤ (T b).a at jx
    change (T (P.up j)).b+(T (P.up j)).d ≤ (T b).b at jy
    have pos := P.positive j
    have ne := P.unmatched j
    have chamber := (tile_chamber ⟨aa,ab,ba,bb,split,total⟩ pa pb pos.ne' (C.bounded (P.up j))
      (C.separated _ _ ne.1.symm) (C.separated _ _ ne.2.symm)).1
    rw [min_eq_left pos.le,add_zero] at chamber
    omega
  have bound := Finset.card_le_univ (P.leftPairs ∪ P.reflected.leftPairs)
  rw [Finset.card_union_of_disjoint dis] at bound
  omega

end TriLower.TwoUnmatched
#print axioms TriLower.TwoUnmatched.FullPairing.eighteen_le_of_two_chambers
