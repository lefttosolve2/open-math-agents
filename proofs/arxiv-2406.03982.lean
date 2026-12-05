import OMAStatements.S_arxiv_2406_03982
import Mathlib

open OMA.S_arxiv_2406_03982 ContinuousLinearMap
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_03982.main := by
  intro X Y Z W _ _ _ _ _ _ _ _ _ _ _ _ d Q T hd hQ hex
  have mem (a : Y × W) : a ∈ pullback Q T ↔ Q a.1 = T a.2 := by
    change Q a.1 - T a.2 = 0 ↔ _
    exact sub_eq_zero
  haveI : IsClosed ((pullback Q T : Submodule ℝ (Y × W)) : Set (Y × W)) := ContinuousLinearMap.isClosed_ker _
  refine ⟨IsClosed.completeSpace_coe, ?_⟩
 
  let s := (d.prod (0 : X →L[ℝ] W)).codRestrict (pullback Q T) (by
    intro x
    apply (mem _).2
    have h : d x ∈ Q.ker := hex.symm ▸ ⟨x, rfl⟩
    simpa using h)
  let p := (snd ℝ Y W).comp (pullback Q T).subtypeL
  refine ⟨s, p, fun {x y} h => hd (congrArg (fun z : pullback Q T => z.val.1) h), ?_, ?_, fun _ => rfl, fun z => ⟨rfl, (mem _).1 z.property⟩, ?_, ?_⟩
  · intro w
    obtain ⟨y, hy⟩ := hQ (T w)
    exact ⟨⟨(y,w), (mem _).2 hy⟩, rfl⟩
  · ext z
    constructor
    · intro hz
      change z.val.2 = 0 at hz
      have hy := (mem _).1 z.property
      rw [hz, map_zero] at hy
      obtain ⟨x,hx⟩ := hex ▸ (show z.val.1 ∈ Q.ker from hy)
      exact ⟨x, Subtype.ext (Prod.ext hx hz.symm)⟩
    · rintro ⟨x,rfl⟩
      rfl
  · rintro ⟨K,f,hf,hr⟩
    let g (w : W) : pullback Q T := ⟨(f (T w),w), (mem _).2 (hr _)⟩
    have h := (hf.comp T.lipschitz).prodMk (LipschitzWith.id : LipschitzWith 1 (id : W → W))
    exact ⟨_,g,h,fun _ => rfl⟩
  · rintro ⟨f,hr⟩
    exact ⟨((f.comp T).prod (ContinuousLinearMap.id ℝ W)).codRestrict (pullback Q T) (fun w => (mem _).2 (hr _)), fun _ => rfl⟩
