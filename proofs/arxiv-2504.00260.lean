import OMAStatements.S_arxiv_2504_00260
import Mathlib

open OMA.S_arxiv_2504_00260

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00260.main := by
  intro I _ C q d independent T A
  set B : (I × ℂˣ →₀ ℤ) →+ (I × ℂˣ →₀ ℤ) := T.toAddMonoidHom.comp A with hB
  have hBinj : Function.Injective B := by
    intro c c' h
    apply independent
    exact T.injective h
  let order : PartialOrder (Monomial I) :=
    { le := fun x y => Precedes B x y
      lt := fun x y => Precedes B x y ∧ ¬ Precedes B y x
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := fun x => ⟨0, fun _ => le_refl 0, by simp⟩
      le_trans := by
        rintro x y z ⟨c, hc, hxy⟩ ⟨c', hc', hyz⟩
        refine ⟨c + c', fun i => ?_, ?_⟩
        · simp only [Finsupp.coe_add, Pi.add_apply]
          linarith [hc i, hc' i]
        · rw [map_add, ← hxy, ← hyz]
          abel
      le_antisymm := by
        rintro x y ⟨c, hc, hxy⟩ ⟨c', hc', hyx⟩
        have hsum : B (c + c') = B 0 := by
          rw [map_add, ← hxy, ← hyx, map_zero]
          abel
        have h0 := hBinj hsum
        have hc0 : c = 0 := by
          ext i
          have := congrArg (fun f => f i) h0
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this
          simp only [Finsupp.coe_zero, Pi.zero_apply]
          linarith [hc i, hc' i]
        rw [hc0, map_zero] at hxy
        exact (sub_eq_zero.mp hxy).symm }
  refine ⟨order, fun x y => ⟨Iff.rfl, ?_⟩⟩
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    rw [← map_sub, h]
    simp [hB]
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    have := congrArg T h
    rw [map_sub] at this
    simpa [hB] using this
