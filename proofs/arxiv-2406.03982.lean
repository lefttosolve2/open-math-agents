import OMAStatements.S_arxiv_2406_03982
import Mathlib

open ContinuousLinearMap
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_03982.main := by
  intro X Y Z W _ _ _ _ _ _ _ _ _ _ _ _ d Q T hd hQ hex
  have hmem : ∀ z : Y × W, z ∈ OMA.S_arxiv_2406_03982.pullback Q T ↔ Q z.1 = T z.2 := by
    intro z
    simp [OMA.S_arxiv_2406_03982.pullback, sub_eq_zero]
  have hclosed : IsClosed (OMA.S_arxiv_2406_03982.pullback Q T : Set (Y × W)) := by
    unfold OMA.S_arxiv_2406_03982.pullback
    exact ContinuousLinearMap.isClosed_ker _
  have hQd : ∀ x, Q (d x) = 0 := by
    intro x
    have h1 : d x ∈ Q.ker := by
      rw [hex]
      exact ⟨x, rfl⟩
    simpa using h1
  refine ⟨hclosed.completeSpace_coe, ?_⟩
  let s : X →L[ℝ] OMA.S_arxiv_2406_03982.pullback Q T :=
    (d.prod (0 : X →L[ℝ] W)).codRestrict _ (fun x => (hmem _).2 (by simp [hQd x]))
  let p : OMA.S_arxiv_2406_03982.pullback Q T →L[ℝ] W :=
    (snd ℝ Y W).comp (Submodule.subtypeL _)
  refine ⟨s, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    apply hd
    have h2 := congrArg (fun z : OMA.S_arxiv_2406_03982.pullback Q T => z.val.1) hxy
    exact h2
  · intro w
    obtain ⟨y, hy⟩ := hQ (T w)
    exact ⟨⟨(y, w), (hmem _).2 hy⟩, rfl⟩
  · ext z
    constructor
    · intro hz
      have hz2 : z.val.2 = 0 := hz
      have hz1 : Q z.val.1 = 0 := by
        have h3 := (hmem _).1 z.2
        rw [h3, hz2, map_zero]
      have h4 : z.val.1 ∈ d.range := by
        rw [← hex]
        exact hz1
      obtain ⟨x, hx⟩ := h4
      refine ⟨x, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · exact hx
      · exact hz2.symm
    · rintro ⟨x, rfl⟩
      rfl
  · intro x
    rfl
  · intro z
    exact ⟨rfl, (hmem _).1 z.2⟩
  · rintro ⟨K, f, hf, hfQ⟩
    refine ⟨max (K * ‖T‖₊) 1, fun w => ⟨(f (T w), w), (hmem _).2 (hfQ (T w))⟩, ?_, fun w => rfl⟩
    exact LipschitzWith.subtype_mk ((hf.comp T.lipschitz).prodMk LipschitzWith.id) _
  · rintro ⟨f, hfQ⟩
    exact ⟨((f.comp T).prod (ContinuousLinearMap.id ℝ W)).codRestrict _
      (fun w => (hmem _).2 (hfQ (T w))), fun w => rfl⟩
