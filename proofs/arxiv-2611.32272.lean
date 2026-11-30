import OMAStatements.S_arxiv_2611_32272
import Mathlib

open OMA.S_arxiv_2611_32272

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_32272.main := by
  intro n m r hir htrans htotal hw hadd leading
  have weight_injective {u v : ModuleMonomial n m} (hi : u.2 = v.2)
      (hwgt : weight leading u = weight leading v) : u = v := by
    apply Prod.ext _ hi
    apply add_right_cancel (b := leading u.2)
    simpa only [weight, ← hi] using hwgt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u h
    rcases h with h | ⟨_, h⟩
    · exact hir _ h
    · exact lt_irrefl _ h
  · intro u v w huv hvw
    rcases huv with huv | ⟨huv, hi⟩ <;> rcases hvw with hvw | ⟨hvw, hj⟩
    · exact Or.inl (htrans _ _ _ huv hvw)
    · exact Or.inl (hvw ▸ huv)
    · exact Or.inl (huv.symm ▸ hvw)
    · exact Or.inr ⟨huv.trans hvw, hj.trans hi⟩
  · intro u v
    rcases htotal (weight leading u) (weight leading v) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy v.2 u.2 with hi | hi | hi
      · exact Or.inl (Or.inr ⟨h, hi⟩)
      · exact Or.inr (Or.inl (weight_injective hi.symm h))
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hi⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  · letI : LT (Exponent n) := ⟨r⟩
    letI : WellFoundedLT (Exponent n) := ⟨hw⟩
    let encode (u : ModuleMonomial n m) : Exponent n ×ₗ Fin m :=
      toLex (weight leading u, u.2.rev)
    have hlex : WellFounded ((· < ·) : (Exponent n ×ₗ Fin m) → (Exponent n ×ₗ Fin m) → Prop) :=
      wellFounded_lt
    refine (InvImage.wf encode hlex).mono ?_
    intro u v h
    change encode u < encode v
    apply Prod.Lex.lt_iff.mpr
    rcases h with h | ⟨h, hi⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, Fin.rev_lt_rev.mpr hi⟩
  · intro c u v h
    have hwgt (x : ModuleMonomial n m) :
        weight leading (multiply c x) = c + weight leading x := by
      exact add_assoc c x.1 (leading x.2)
    rcases h with h | ⟨h, hi⟩
    · exact Or.inl (by simpa only [hwgt] using hadd c _ _ h)
    · exact Or.inr ⟨by rw [hwgt, hwgt, h], hi⟩