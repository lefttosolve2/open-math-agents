import OMAStatements.S_mo_242915
import Mathlib
open scoped unitInterval
open OMA.S_mo_242915
theorem OMA.solution : type_of% @OMA.S_mo_242915.main := by
  intro X Y _ _ f g L h0 hf hg
  let r : C(H f g,E f g) := ⟨fun q => ⟨L (1,q), (hf 1 q).trans (q.2.2.trans (hg 1 q).symm)⟩, (L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨r, ?_, ?_⟩
  · apply ContinuousMap.Homotopic.symm
    let tail : C((I × H f g) × I,Y) := ⟨fun z => z.1.2.1.2 (max z.1.1 z.2), by fun_prop⟩
    refine ⟨{ toFun := fun z => ⟨(L z, tail.curry z), ?_, ?_⟩
              continuous_toFun := (L.continuous.prodMk tail.curry.continuous).subtype_mk _
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · change z.2.1.2 (max z.1 0) = _
      simpa using (hf z.1 z.2).symm
    · change z.2.1.2 (max z.1 1) = _
      rw [max_eq_right (show z.1 ≤ 1 from z.1.2.2)]
      exact z.2.2.2.trans (hg z.1 z.2).symm
    · intro q
      apply Subtype.ext
      apply Prod.ext
      · exact h0 q
      · ext t
        change q.1.2 (max 0 t) = q.1.2 t
        simp
    · intro q
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · ext t
        change q.1.2 (max 1 t) = f (L (1,q))
        rw [max_eq_left (show t ≤ 1 from t.2.2)]
        exact (hf 1 q).symm
  · apply ContinuousMap.Homotopic.symm
    have eqn (z : I × E f g) : f (L (z.1,inc f g z.2)) = g (L (z.1,inc f g z.2)) := (hf z.1 (inc f g z.2)).trans (z.2.2.trans (hg z.1 (inc f g z.2)).symm)
    refine ⟨{ toFun := fun z => ⟨L (z.1,inc f g z.2), eqn z⟩
              continuous_toFun := (L.continuous.comp (continuous_fst.prodMk ((inc f g).continuous.comp continuous_snd))).subtype_mk eqn
              map_zero_left := fun x => Subtype.ext (h0 (inc f g x))
              map_one_left := fun _ => rfl }⟩
