import OMAStatements.S_mo_286584

-- Problem: mo-286584
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_286584.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open CategoryTheory CategoryTheory.Limits

namespace MO286584

universe w v u

variable (J : Type w) [SmallCategory J] (D : Type u) [Category.{v} D]

theorem diagramProjectives [HasCoproducts.{w} D] [HasPushouts D] [EnoughProjectives D] :
    EnoughProjectives (J ⥤ D) := by
  classical
  constructor
  intro F
  let L (j : J) := (evaluationLeftAdjoint D j).obj (Projective.over (F.obj j))
  let q (j : J) : L j ⟶ F :=
    ((evaluationAdjunctionRight D j).homEquiv _ F).symm (Projective.π (F.obj j))
  let p : ∐ L ⟶ F := Sigma.desc q
  have (j : J) : Projective (L j) :=
    (evaluationAdjunctionRight D j).map_projective _ (Projective.projective_over _)
  refine ⟨{ p := ∐ L, projective := ?_, f := p, epi := ?_ }⟩
  · constructor
    intro E X f e he
    refine ⟨Sigma.desc (fun j => Projective.factorThru (Sigma.ι L j ≫ f) e), ?_⟩
    apply Sigma.hom_ext
    intro j
    simp
  · apply (NatTrans.epi_iff_epi_app p).2
    intro j
    let a := evaluationAdjunctionRight D j
    have hq : (Sigma.ι L j).app j ≫ p.app j = (q j).app j :=
      NatTrans.congr_app (Sigma.ι_desc q j) j
    apply epi_of_epi_fac
      (f := a.unit.app (Projective.over (F.obj j)) ≫ (Sigma.ι L j).app j)
      (h := Projective.π (F.obj j))
    rw [Category.assoc, hq]
    exact (a.homEquiv _ F).apply_symm_apply _

theorem diagramInjectives [Abelian D] [IsGrothendieckAbelian.{w} D] :
    EnoughInjectives (J ⥤ D) := by
  have : EnoughProjectives (Jᵒᵖ ⥤ Dᵒᵖ) := diagramProjectives Jᵒᵖ Dᵒᵖ
  have : EnoughProjectives (J ⥤ D)ᵒᵖ :=
    (Functor.opUnopEquiv J D).enoughProjectives_iff.mpr inferInstance
  exact Injective.enoughInjectives_of_enoughProjectives_op

theorem targetProjectives [Nonempty J] [Abelian D] [IsGrothendieckAbelian.{w} D]
    [EnoughProjectives (J ⥤ D)] : EnoughProjectives D := by
  classical
  constructor
  intro X
  let K := (Functor.const J).obj X
  let P := Projective.over K
  let s : Cocone P := ⟨X, Projective.π K⟩
  let f := colimit.desc P s
  let j : J := Classical.choice inferInstance
  have hf : colimit.ι P j ≫ f = (Projective.π K).app j := colimit.ι_desc s j
  exact ⟨{ p := colimit P
           projective := (colimConstAdj (J := J) (C := D)).map_projective P
             (Projective.projective_over K)
           f := f
           epi := epi_of_epi_fac hf }⟩

end MO286584

theorem OMA.solution : type_of% @OMA.S_mo_286584.main := by
  intro J _ _ D _ _ _
  exact ⟨MO286584.diagramInjectives J D,
    ⟨fun _ => MO286584.targetProjectives J D, fun _ => MO286584.diagramProjectives J D⟩⟩
