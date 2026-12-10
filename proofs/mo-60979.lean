import OMAStatements.S_mo_60979

open OMA.S_mo_60979

namespace OMA.P_mo_60979

theorem part1 (K : Type*) [Field K] (f : Model K → K) :
    (∀ (W V : Model K) (C : WeierstrassCurve.VariableChange K),
        C • W.val = V.val → f W = f V) ↔
      ∃! g : Classes K → K, ∀ W, g (classOf W) = f W := by
  constructor
  · intro hf
    refine ⟨Quotient.lift (s := modelSetoid K) f (fun W V ⟨C, h⟩ => hf W V C h),
      fun W => rfl, ?_⟩
    intro g hg
    funext x
    induction x using Quotient.inductionOn with
    | h W => exact hg W
  · rintro ⟨g, hg, -⟩ W V C h
    rw [← hg W, ← hg V]
    exact congrArg g (Quotient.sound ⟨C, h⟩)

theorem jinv (K : Type*) [Field K] (W V : Model K) (C : WeierstrassCurve.VariableChange K)
    (h : C • W.val = V.val) : jValue W = jValue V := by
  obtain ⟨W, hW⟩ := W
  obtain ⟨V, hV⟩ := V
  simp only at h
  subst h
  unfold jValue
  exact (WeierstrassCurve.variableChange_j W C).symm

end OMA.P_mo_60979

theorem OMA.solution : type_of% @OMA.S_mo_60979.main := by
  intro K _
  refine ⟨fun f => OMA.P_mo_60979.part1 K f, ?_⟩
  exact ((OMA.P_mo_60979.part1 K jValue).mp (OMA.P_mo_60979.jinv K))
