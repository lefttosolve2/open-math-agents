import OMAStatements.S_arxiv_2504_00260

namespace OMA.P_arxiv_2504_00260

open OMA.S_arxiv_2504_00260

theorem solution : type_of% @OMA.S_arxiv_2504_00260.main := by
  intro I _ C q d independent T
  dsimp only
  let A := rootMap C q d
  let B := T.toAddMonoidHom.comp A
  have hB_inj : Function.Injective B := T.injective.comp independent
  have hrefl : ∀ x : Monomial I, Precedes B x x := fun x =>
    ⟨0, fun _ => le_rfl, by simp⟩
  have htrans : ∀ x y z : Monomial I, Precedes B x y → Precedes B y z → Precedes B x z := by
    rintro x y z ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩
    refine ⟨c₁ + c₂, fun i => ?_, ?_⟩
    · simp only [Finsupp.coe_add, Pi.add_apply]
      linarith [hc₁ i, hc₂ i]
    · rw [map_add, ← h1, ← h2]
      abel
  have hantisymm : ∀ x y : Monomial I, Precedes B x y → Precedes B y x → x = y := by
    rintro x y ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩
    have hsum : B (c₁ + c₂) = B 0 := by
      rw [map_add, map_zero, ← h1, ← h2]
      abel
    have hc_sum : c₁ + c₂ = 0 := hB_inj hsum
    have hc₁_zero : c₁ = 0 := by
      ext i
      have hi : c₁ i + c₂ i = 0 := by
        simpa [Finsupp.coe_add, Pi.add_apply] using congrArg (fun f => f i) hc_sum
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      linarith [hc₁ i, hc₂ i]
    rw [hc₁_zero, map_zero] at h1
    exact (sub_eq_zero.mp h1).symm
  let ord : PartialOrder (Monomial I) :=
    { le := Precedes B
      lt := fun a b => Precedes B a b ∧ ¬ Precedes B b a
      le_refl := hrefl
      le_trans := htrans
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_antisymm := hantisymm }
  refine ⟨ord, fun x y => ⟨Iff.rfl, ?_⟩⟩
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    have h' := congrArg T.symm h
    simpa [B, map_sub] using h'
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    have h' := congrArg T h
    simpa [B, map_sub] using h'

end OMA.P_arxiv_2504_00260

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00260.main :=
  OMA.P_arxiv_2504_00260.solution
