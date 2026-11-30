import OMAStatements.S_arxiv_2406_03982

open ContinuousLinearMap OMA.S_arxiv_2406_03982
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_03982.main := by
  intro X Y Z W _ _ _ _ _ _ _ _ _ _ _ _ d Q T hd hQ hex
  have mem (z : Y × W) : z ∈ pullback Q T ↔ Q z.1 = T z.2 := by
    change Q z.1 - T z.2 = 0 ↔ _
    exact sub_eq_zero
  have closed : IsClosed (pullback Q T : Set (Y × W)) :=
    (Q.comp (fst ℝ Y W) - T.comp (snd ℝ Y W)).isClosed_ker
  let s := (d.prod (0 : X →L[ℝ] W)).codRestrict (pullback Q T) fun x => by
    have hx : Q (d x) = 0 := by
      change d x ∈ Q.ker
      rw [hex]
      exact ⟨x, rfl⟩
    apply (mem _).2
    change Q (d x) = T 0
    rw [map_zero, hx]
  let p := (snd ℝ Y W).comp (pullback Q T).subtypeL
  refine ⟨closed.isComplete.completeSpace_coe, s, p, ?_, ?_, ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · intro a b hab
    exact hd (congrArg (fun z : pullback Q T => z.val.1) hab)
  · intro w
    obtain ⟨y, hy⟩ := hQ (T w)
    exact ⟨⟨(y, w), (mem _).2 hy⟩, rfl⟩
  · ext z
    constructor
    · intro hz
      change z.val.2 = 0 at hz
      have hz' : z.val.1 ∈ Q.ker := by
        change Q z.val.1 = 0
        simpa [hz] using (mem _).1 z.property
      rw [hex] at hz'
      obtain ⟨x, hx⟩ := hz'
      exact ⟨x, Subtype.ext (Prod.ext hx hz.symm)⟩
    · rintro ⟨x, rfl⟩
      rfl
  · exact fun z => ⟨rfl, (mem _).1 z.property⟩
  · rintro ⟨K, f, hf, hsec⟩
    have hg (w : W) : (f (T w), w) ∈ pullback Q T := (mem _).2 (hsec (T w))
    exact ⟨max (K * ‖T‖₊) 1, fun w => ⟨(f (T w), w), hg w⟩,
      ((hf.comp T.lipschitz).prodMk LipschitzWith.id).subtype_mk hg, fun _ => rfl⟩
  · rintro ⟨f, hf⟩
    exact ⟨((f.comp T).prod (ContinuousLinearMap.id ℝ W)).codRestrict (pullback Q T)
      (fun w => (mem _).2 (hf (T w))), fun _ => rfl⟩
