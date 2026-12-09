import TwoUnmatchedProfile
import SquaredRectangleMinimum

namespace TriLower.TwoUnmatched
open Fig8 TriLower.LatticeTable TriLower.SquareProfile

/-- A positive chamber containing no square of its full height needs at least two squares. -/
theorem profile_nontrivial {S : Finset Edge} {H W : ℕ} (P : Profile S H W)
    (proper : ∀ e∈S, width e≠H) : 2≤S.card := by
  have exists_at (k : ℕ) (hk : k<H) : ∃ e∈S, e.1≤k ∧ k<e.2 := by
    by_contra! h
    have none : row S k=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he0,lo,hi⟩ := Finset.mem_filter.mp he
      exact (not_lt_of_ge (h e he0 lo)) hi
    have sum := P.row_sum k hk
    rw [none,Finset.sum_empty] at sum
    exact P.width_pos.ne' sum.symm
  by_contra small
  have one : S.card ≤ 1 := by omega
  obtain ⟨e,he,lo,_⟩ := exists_at 0 P.height_pos
  obtain ⟨f,hf,_,hi⟩ := exists_at (H-1) (by have := P.height_pos; omega)
  have eq := Finset.card_le_one.mp one e he f hf
  rw [←eq] at hi
  have bound := P.bounded e he
  apply proper e he
  unfold width
  omega

/-- When the only two unmatched tiles are upright and their sides sum to the outer
side, at least nine full-edge pairs occur elsewhere in the dissection. -/
theorem FullPairing.nine_le {D n : ℕ} {T : Fin n → Tile} {a b : Fin n}
    {ι : Type*} [Fintype ι] (P : FullPairing T a b ι)
    (C : CertifiedTable D T) (ne : a≠b) (pa : 0<(T a).d) (pb : 0<(T b).d)
    (total : (T a).d+(T b).d=D) : 9≤Fintype.card ι := by
  obtain ⟨_,_,_,pr,card,proper⟩ := P.rectangle C ne pa pb total
  exact (pr.nine_le_card (profile_nontrivial pr proper)).trans card

end TriLower.TwoUnmatched
