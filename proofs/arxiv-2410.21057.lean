import OMAStatements.S_arxiv_2410_21057
import Mathlib

/-!
A pair `(p, n)` is fixed exactly when `-γMinus n = p` and `γPlus p = n`. Because the two maps are
inverse to each other up to sign, either equation implies the other, which gives the two
descriptions as graphs. The projections to `P` and `N` are then bijective, with inverses
`p ↦ (p, γPlus p)` and `n ↦ (-γMinus n, n)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_21057.main := by
  intro P N _ _ _ _ _ _ _ _ γPlus γMinus h1 h2 F
  have mem : ∀ x : P × N, x ∈ OMA.S_arxiv_2410_21057.fixedSpace γPlus γMinus ↔
      (-(γMinus x.2) = x.1 ∧ γPlus x.1 = x.2) := by
    intro x
    unfold OMA.S_arxiv_2410_21057.fixedSpace
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    constructor
    · intro h
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · rintro ⟨ha, hb⟩
      exact Prod.ext ha hb
  refine ⟨?_, ?_, ?_⟩
  · refine Set.ext fun x => ?_
    show x ∈ OMA.S_arxiv_2410_21057.fixedSpace γPlus γMinus ↔ x.2 = γPlus x.1
    rw [mem x]
    constructor
    · intro h
      exact h.2.symm
    · intro h
      refine ⟨?_, h.symm⟩
      rw [h, h1 x.1, neg_neg]
  · refine Set.ext fun x => ?_
    show x ∈ OMA.S_arxiv_2410_21057.fixedSpace γPlus γMinus ↔ x.1 = -(γMinus x.2)
    rw [mem x]
    constructor
    · intro h
      exact h.1.symm
    · intro h
      refine ⟨h.symm, ?_⟩
      rw [h, map_neg, h2 x.2, neg_neg]
  · have hP : ∀ p : P, (p, γPlus p) ∈ OMA.S_arxiv_2410_21057.fixedSpace γPlus γMinus := by
      intro p
      rw [mem]
      refine ⟨?_, rfl⟩
      show -(γMinus (γPlus p)) = p
      rw [h1 p, neg_neg]
    have hN : ∀ n : N, (-(γMinus n), n) ∈ OMA.S_arxiv_2410_21057.fixedSpace γPlus γMinus := by
      intro n
      rw [mem]
      refine ⟨rfl, ?_⟩
      show γPlus (-(γMinus n)) = n
      rw [map_neg, h2 n, neg_neg]
    exact ⟨
      { toFun := fun x => x.val.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun p => ⟨(p, γPlus p), hP p⟩
        left_inv := fun x => Subtype.ext (Prod.ext rfl ((mem x.val).mp x.property).2)
        right_inv := fun _ => rfl },
      { toFun := fun x => x.val.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun n => ⟨(-(γMinus n), n), hN n⟩
        left_inv := fun x => Subtype.ext (Prod.ext ((mem x.val).mp x.property).1 rfl)
        right_inv := fun _ => rfl },
      fun _ => rfl, fun _ => rfl⟩
