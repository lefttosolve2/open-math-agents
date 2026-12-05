import OMAStatements.S_arxiv_2406_03982

namespace OMA.P_arxiv_2406_03982

open OMA.S_arxiv_2406_03982
open ContinuousLinearMap
open scoped NNReal

theorem solution : type_of% @OMA.S_arxiv_2406_03982.main := by
  intro X Y Z W _ _ _ _ _ _ _ _ _ _ _ _ d Q T hd hQ hex
  have hclosed : IsClosed (pullback Q T : Set (Y × W)) :=
    (Q.comp (fst ℝ Y W) - T.comp (snd ℝ Y W)).isClosed_ker
  have hcomp : CompleteSpace (pullback Q T) := hclosed.completeSpace_coe
  have hmem_iff : ∀ yw : Y × W, yw ∈ pullback Q T ↔ Q yw.1 = T yw.2 := by
    intro ⟨y, w⟩
    simp [pullback, LinearMap.mem_ker, sub_eq_zero]
  let s : X →L[ℝ] pullback Q T :=
    ContinuousLinearMap.codRestrict (d.prod 0) (pullback Q T) fun x => by
      rw [hmem_iff]
      simp only [prod_apply, zero_apply, map_zero]
      have hmem : d x ∈ Q.ker := by rw [hex]; exact ⟨x, rfl⟩
      exact hmem
  let p : pullback Q T →L[ℝ] W := (snd ℝ Y W).comp (pullback Q T).subtypeL
  refine ⟨hcomp, s, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x₁ x₂ h
    have h1 := congr_arg (fun z : pullback Q T => z.val.1) h
    exact hd h1
  · intro w
    obtain ⟨y, hy⟩ := hQ (T w)
    exact ⟨⟨(y, w), (hmem_iff (y, w)).mpr hy⟩, rfl⟩
  · ext z
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hz
      have hz2 : z.val.2 = 0 := hz
      have hQz1 : Q z.val.1 = 0 := by
        have h := (hmem_iff z.val).mp z.2
        rw [hz2, map_zero] at h
        exact h
      have hmem : z.val.1 ∈ d.range := by rw [← hex]; exact hQz1
      obtain ⟨x, hx⟩ := hmem
      refine ⟨x, Subtype.ext (Prod.ext hx hz2.symm)⟩
    · rintro ⟨x, rfl⟩
      rfl
  · intro x; rfl
  · intro z; exact ⟨rfl, (hmem_iff z.val).mp z.2⟩
  · rintro ⟨K, f, hfLip, hfInv⟩
    let g : W → pullback Q T := fun w =>
      ⟨(f (T w), w), (hmem_iff _).mpr (hfInv (T w))⟩
    refine ⟨max (K * ‖T‖₊) 1, g, ?_, fun w => rfl⟩
    have h1 : LipschitzWith (K * ‖T‖₊) (fun w => f (T w)) := hfLip.comp T.lipschitz
    have h2 : LipschitzWith 1 (id : W → W) := LipschitzWith.id
    have hprod : LipschitzWith (max (K * ‖T‖₊) 1) (fun w => (f (T w), w)) := h1.prodMk h2
    exact hprod
  · rintro ⟨f, hfInv⟩
    let g : W →L[ℝ] pullback Q T :=
      ContinuousLinearMap.codRestrict ((f.comp T).prod (ContinuousLinearMap.id ℝ W)) (pullback Q T)
        fun w => by
          rw [hmem_iff]
          exact hfInv (T w)
    exact ⟨g, fun w => rfl⟩

end OMA.P_arxiv_2406_03982

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_03982.main :=
  OMA.P_arxiv_2406_03982.solution
