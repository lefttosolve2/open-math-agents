import OMAStatements.S_arxiv_2406_03982
import Mathlib

-- Credit: @Oceanswave

namespace OMA.Sub6B56_Arxiv240603982

open OMA.S_arxiv_2406_03982 ContinuousLinearMap

private lemma mem_pullback {Y Z W : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Q : Y →L[ℝ] Z} {T : W →L[ℝ] Z} {yw : Y × W} :
    yw ∈ pullback Q T ↔ Q yw.1 = T yw.2 := by
  change Q yw.1 - T yw.2 = 0 ↔ Q yw.1 = T yw.2
  exact sub_eq_zero

private theorem main_proof : type_of% @OMA.S_arxiv_2406_03982.main := by
  intro X Y Z W _ _ _ _ _ _ _ _ _ _ _ _ d Q T hd hQ hex
  have hcomp : CompleteSpace (pullback Q T) :=
    ((Q.comp (fst ℝ Y W) - T.comp (snd ℝ Y W)).isClosed_ker).isComplete.completeSpace_coe
  have hs_mem : ∀ x : X, (d.prod (0 : X →L[ℝ] W)) x ∈ pullback Q T := fun x => by
    rw [mem_pullback]
    change Q (d x) = T 0
    have hdx : d x ∈ Q.ker := by
      rw [hex]
      exact ⟨x, rfl⟩
    change Q (d x) = 0 at hdx
    rw [hdx, map_zero]
  let s : X →L[ℝ] pullback Q T := (d.prod (0 : X →L[ℝ] W)).codRestrict (pullback Q T) hs_mem
  let p : pullback Q T →L[ℝ] W := (snd ℝ Y W).comp (pullback Q T).subtypeL
  refine ⟨hcomp, s, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ hx
    have h1 : d x₁ = d x₂ := congrArg (fun z : pullback Q T => z.val.1) hx
    exact hd h1
  · intro w
    rcases hQ (T w) with ⟨y, hy⟩
    exact ⟨⟨(y, w), mem_pullback.mpr hy⟩, rfl⟩
  · ext z
    constructor
    · intro hz
      change z.val.2 = 0 at hz
      have hQz : Q z.val.1 = 0 := by
        have hmem := mem_pullback.mp z.prop
        rw [hz, map_zero] at hmem
        exact hmem
      have hz_range : z.val.1 ∈ d.range := by
        rw [← hex]
        exact hQz
      rcases hz_range with ⟨x, hx⟩
      refine ⟨x, Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact hx
      · exact hz.symm
    · rintro ⟨x, rfl⟩
      rfl
  · intro _
    rfl
  · intro z
    exact ⟨rfl, mem_pullback.mp z.prop⟩
  · rintro ⟨K, f, hf, hfq⟩
    refine ⟨max (K * ‖T‖₊) 1,
      fun w => ⟨(f (T w), w), mem_pullback.mpr (hfq (T w))⟩,
      fun w₁ w₂ => ((hf.comp T.lipschitz).prodMk LipschitzWith.id) w₁ w₂,
      fun _ => rfl⟩
  · rintro ⟨f, hfq⟩
    have hg_mem : ∀ w : W, ((f.comp T).prod (ContinuousLinearMap.id ℝ W)) w ∈ pullback Q T :=
      fun w => mem_pullback.mpr (hfq (T w))
    exact ⟨((f.comp T).prod (ContinuousLinearMap.id ℝ W)).codRestrict (pullback Q T) hg_mem,
      fun _ => rfl⟩

end OMA.Sub6B56_Arxiv240603982

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_03982.main :=
  OMA.Sub6B56_Arxiv240603982.main_proof
