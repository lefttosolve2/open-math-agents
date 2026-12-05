import OMAStatements.S_arxiv_2406_03982
import Mathlib

/-!
The pullback is the kernel of the continuous linear map `(y, w) ↦ Q y - T w`, hence closed and
complete. The maps are `s x = (d x, 0)` and `p (y, w) = w`; exactness follows from `ker Q = range d`,
surjectivity of `p` from that of `Q`, and a section `f` of `Q` gives the section `w ↦ (f (T w), w)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_03982.main := by
  intro X Y Z W _ _ _ _ _ _ _ _ _ _ _ _ d Q T hd hQ hex
  have hmem : ∀ z : Y × W, z ∈ OMA.S_arxiv_2406_03982.pullback Q T ↔ Q z.1 = T z.2 := by
    intro z
    show Q z.1 - T z.2 = 0 ↔ Q z.1 = T z.2
    exact sub_eq_zero
  have hQd : ∀ x, Q (d x) = 0 := fun x => by
    have h1 : d x ∈ Q.ker := by
      rw [hex]
      exact ⟨x, rfl⟩
    exact h1
  let s : X →L[ℝ] OMA.S_arxiv_2406_03982.pullback Q T :=
    (d.prod (0 : X →L[ℝ] W)).codRestrict (OMA.S_arxiv_2406_03982.pullback Q T)
      (fun x => (hmem _).mpr (by
        show Q (d x) = T 0
        rw [hQd, map_zero]))
  let p : OMA.S_arxiv_2406_03982.pullback Q T →L[ℝ] W :=
    (ContinuousLinearMap.snd ℝ Y W).comp (OMA.S_arxiv_2406_03982.pullback Q T).subtypeL
  refine ⟨ContinuousLinearMap.completeSpace_ker _, s, p, ?_, ?_, ?_, fun x => rfl,
    fun z => ⟨rfl, (hmem z.val).mp z.property⟩, ?_, ?_⟩
  · intro a b h
    apply hd
    exact congrArg (fun z : OMA.S_arxiv_2406_03982.pullback Q T => z.val.1) h
  · intro w
    obtain ⟨y, hy⟩ := hQ (T w)
    exact ⟨⟨(y, w), (hmem _).mpr hy⟩, rfl⟩
  · ext z
    constructor
    · intro hz
      have hz2 : z.val.2 = 0 := hz
      have h1 : z.val.1 ∈ Q.ker := by
        show Q z.val.1 = 0
        rw [(hmem z.val).mp z.property, hz2, map_zero]
      rw [hex] at h1
      obtain ⟨x, hx⟩ := h1
      exact ⟨x, Subtype.ext (Prod.ext hx hz2.symm)⟩
    · rintro ⟨x, rfl⟩
      show p (s x) = 0
      rfl
  · rintro ⟨K, f, hfL, hf⟩
    exact ⟨max (K * ‖T‖₊) 1, fun w => ⟨(f (T w), w), (hmem _).mpr (hf (T w))⟩,
      ((hfL.comp T.lipschitz).prodMk LipschitzWith.id).subtype_mk
        (fun w => (hmem _).mpr (hf (T w))), fun w => rfl⟩
  · rintro ⟨f, hf⟩
    exact ⟨((f.comp T).prod (ContinuousLinearMap.id ℝ W)).codRestrict
      (OMA.S_arxiv_2406_03982.pullback Q T) (fun w => (hmem _).mpr (hf (T w))), fun w => rfl⟩
