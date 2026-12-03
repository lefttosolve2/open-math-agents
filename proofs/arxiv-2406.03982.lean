import OMAStatements.S_arxiv_2406_03982

open ContinuousLinearMap OMA.S_arxiv_2406_03982
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_03982.main := by
  intro X Y Z W _ _ _ _ _ _ _ _ _ _ _ _ d Q T hd hQ hex
  have hmem (v : Y × W) : v ∈ pullback Q T ↔ Q v.1 = T v.2 := by
    change Q v.1 - T v.2 = 0 ↔ Q v.1 = T v.2
    exact sub_eq_zero
  have hd0 (x : X) : Q (d x) = 0 := by
    have hx : d x ∈ d.range := ⟨x, rfl⟩
    rw [← hex] at hx
    exact hx
  have hcomplete : CompleteSpace (pullback Q T) :=
    (Q.comp (fst ℝ Y W) - T.comp (snd ℝ Y W)).isComplete_ker.completeSpace_coe
  let s : X →L[ℝ] pullback Q T := (d.prod (0 : X →L[ℝ] W)).codRestrict _ fun x =>
    (hmem (d x, 0)).mpr (by simp [hd0])
  let p : pullback Q T →L[ℝ] W := (snd ℝ Y W).comp (pullback Q T).subtypeL
  have hp (z : pullback Q T) : p z = z.val.2 := rfl
  have hs (x : X) : (s x : Y × W) = (d x, 0) := rfl
  refine ⟨hcomplete, s, p, ?_, ?_, ?_, fun x => congrArg Prod.fst (hs x),
    fun z => ⟨hp z, (hmem z.val).mp z.property⟩, ?_, ?_⟩
  · intro x y h
    have hv := congrArg (fun v : pullback Q T => v.val.1) h
    exact hd hv
  · intro w
    obtain ⟨y, hy⟩ := hQ (T w)
    exact ⟨⟨(y,w), (hmem _).mpr hy⟩, rfl⟩
  · ext z
    constructor
    · intro hz
      have hzero : z.val.2 = 0 := hz
      have hQz : Q z.val.1 = 0 := by
        rw [(hmem z.val).mp z.property, hzero, map_zero]
      have hdz : z.val.1 ∈ d.range := by
        rw [← hex]
        exact hQz
      obtain ⟨x, hx⟩ := hdz
      refine ⟨x, Subtype.ext ?_⟩
      change (s x : Y × W) = z.val
      exact (hs x).trans (Prod.ext hx hzero.symm)
    · rintro ⟨x, rfl⟩
      change (s x).val.2 = 0
      rw [hs]
  · rintro ⟨K, f, hf, hfQ⟩
    have hgraph (w : W) : (f (T w), w) ∈ pullback Q T := (hmem _).mpr (hfQ (T w))
    let g : W → pullback Q T := fun w => ⟨(f (T w), w), hgraph w⟩
    refine ⟨max (K * ‖T‖₊) 1, g, ?_, fun _ => rfl⟩
    exact ((hf.comp T.lipschitz).prodMk (LipschitzWith.id (α := W))).subtype_mk hgraph
  · rintro ⟨f, hfQ⟩
    let g : W →L[ℝ] pullback Q T := ((f.comp T).prod (ContinuousLinearMap.id ℝ W)).codRestrict _
      (fun w => (hmem (f (T w), w)).mpr (hfQ (T w)))
    exact ⟨g, fun _ => rfl⟩
