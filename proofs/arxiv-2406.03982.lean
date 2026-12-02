import OMAStatements.S_arxiv_2406_03982
import Mathlib

namespace Ax240603982

open OMA.S_arxiv_2406_03982

theorem mem_pb {Y Z W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Q : Y →L[ℝ] Z) (T : W →L[ℝ] Z) (z : Y × W) : z ∈ pullback Q T ↔ Q z.1 = T z.2 := by
  unfold pullback
  rw [LinearMap.mem_ker]
  show (Q.comp (ContinuousLinearMap.fst ℝ Y W) - T.comp (ContinuousLinearMap.snd ℝ Y W)) z = 0 ↔ _
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, sub_eq_zero]
  rfl

theorem main' {X Y Z W : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (d : X →L[ℝ] Y) (Q : Y →L[ℝ] Z) (T : W →L[ℝ] Z)
    (hd : Function.Injective d) (hQ : Function.Surjective Q)
    (hex : Q.ker = d.range) :
    CompleteSpace (pullback Q T) ∧
    ∃ s : X →L[ℝ] pullback Q T, ∃ p : pullback Q T →L[ℝ] W,
      Function.Injective s ∧ Function.Surjective p ∧ p.ker = s.range ∧
      (∀ x, (s x).val.1 = d x) ∧ (∀ z, p z = z.val.2 ∧ Q z.val.1 = T (p z)) ∧
      ((∃ K : NNReal, ∃ f : Z → Y, LipschitzWith K f ∧ Function.RightInverse f Q) →
        ∃ K : NNReal, ∃ g : W → pullback Q T,
          LipschitzWith K g ∧ Function.RightInverse g p) ∧
      ((∃ f : Z →L[ℝ] Y, Function.RightInverse f Q) →
        ∃ g : W →L[ℝ] pullback Q T, Function.RightInverse g p) := by
  have hQd : ∀ x, Q (d x) = 0 := by
    intro x
    have h1 : d x ∈ d.range := ⟨x, rfl⟩
    rw [← hex] at h1
    exact h1
  have hker : ∀ y, Q y = 0 → ∃ x, d x = y := by
    intro y hy
    have h1 : y ∈ Q.ker := hy
    rw [hex] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · unfold pullback
    infer_instance
  · let s : X →L[ℝ] pullback Q T :=
      (d.prod (0 : X →L[ℝ] W)).codRestrict (pullback Q T) (fun x => by
        rw [mem_pb]
        show Q (d x) = T 0
        rw [hQd, map_zero])
    let p : pullback Q T →L[ℝ] W :=
      (ContinuousLinearMap.snd ℝ Y W).comp (pullback Q T).subtypeL
    refine ⟨s, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x x' h
      have h1 : (s x).val.1 = (s x').val.1 := by rw [h]
      exact hd h1
    · intro w
      obtain ⟨y, hy⟩ := hQ (T w)
      exact ⟨⟨(y, w), (mem_pb Q T (y, w)).mpr hy⟩, rfl⟩
    · ext z
      constructor
      · intro hz
        have hz2 : z.val.2 = 0 := hz
        have hz1 : Q z.val.1 = T z.val.2 := (mem_pb Q T z.val).mp z.property
        rw [hz2, map_zero] at hz1
        obtain ⟨x, hx⟩ := hker _ hz1
        refine ⟨x, ?_⟩
        apply Subtype.ext
        apply Prod.ext
        · exact hx
        · exact hz2.symm
      · rintro ⟨x, rfl⟩
        show p (s x) = 0
        rfl
    · intro x
      rfl
    · intro z
      exact ⟨rfl, (mem_pb Q T z.val).mp z.property⟩
    · rintro ⟨K, f, hf, hfQ⟩
      refine ⟨max (K * ‖T‖₊) 1,
        fun w => ⟨(f (T w), w), (mem_pb Q T _).mpr (hfQ (T w))⟩, ?_, fun w => rfl⟩
      exact LipschitzWith.subtype_mk ((hf.comp T.lipschitz).prodMk LipschitzWith.id) _
    · rintro ⟨f, hfQ⟩
      exact ⟨((f.comp T).prod (ContinuousLinearMap.id ℝ W)).codRestrict (pullback Q T)
        (fun w => (mem_pb Q T _).mpr (hfQ (T w))), fun w => rfl⟩

end Ax240603982

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_03982.main := fun d Q T hd hQ hex => Ax240603982.main' d Q T hd hQ hex
