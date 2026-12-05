import OMAStatements.S_arxiv_2410_21057
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_21057.main := by
  intro P N _ _ _ _ _ _ _ _ γPlus γMinus h1 h2 F
  have hmem : ∀ x : P × N, x ∈ F ↔
      (-(γMinus x.2) - x.1 = 0 ∧ γPlus x.1 - x.2 = 0) := by
    intro x
    show x ∈ OMA.S_arxiv_2410_21057.fixedSpace γPlus γMinus ↔ _
    unfold OMA.S_arxiv_2410_21057.fixedSpace
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · rintro ⟨ha, hb⟩
      exact Prod.ext ha hb
  have hF1 : ∀ x : P × N, x ∈ F ↔ x.2 = γPlus x.1 := by
    intro x
    rw [hmem]
    constructor
    · rintro ⟨_, hb⟩
      exact (sub_eq_zero.mp hb).symm
    · intro h
      refine ⟨?_, ?_⟩
      · rw [h, h1, neg_neg, sub_self]
      · rw [h, sub_self]
  have hF2 : ∀ x : P × N, x ∈ F ↔ x.1 = -(γMinus x.2) := by
    intro x
    rw [hmem]
    constructor
    · rintro ⟨ha, _⟩
      exact (sub_eq_zero.mp ha).symm
    · intro h
      refine ⟨?_, ?_⟩
      · rw [h, sub_self]
      · rw [h, map_neg, h2, neg_neg, sub_self]
  refine ⟨Set.ext fun x => hF1 x, Set.ext fun x => hF2 x, ?_⟩
  refine ⟨LinearEquiv.ofBijective ((LinearMap.fst ℝ P N).comp F.subtype) ⟨?_, ?_⟩,
    LinearEquiv.ofBijective ((LinearMap.snd ℝ P N).comp F.subtype) ⟨?_, ?_⟩,
    fun x => rfl, fun x => rfl⟩
  · intro x y h
    have h' : x.val.1 = y.val.1 := h
    apply Subtype.ext
    apply Prod.ext h'
    rw [(hF1 x.val).1 x.property, (hF1 y.val).1 y.property, h']
  · intro p
    exact ⟨⟨(p, γPlus p), (hF1 (p, γPlus p)).2 rfl⟩, rfl⟩
  · intro x y h
    have h' : x.val.2 = y.val.2 := h
    apply Subtype.ext
    refine Prod.ext ?_ h'
    rw [(hF2 x.val).1 x.property, (hF2 y.val).1 y.property, h']
  · intro n
    exact ⟨⟨(-(γMinus n), n), (hF2 (-(γMinus n), n)).2 rfl⟩, rfl⟩
