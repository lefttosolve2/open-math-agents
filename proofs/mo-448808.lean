import OMAStatements.S_mo_448808
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_448808.main := by
  refine ⟨fun M F _ _ P hP b => ?_, ?_⟩
  · have hid : ∀ x v, P x x v = v := by
      intro x v
      apply (P x x).injective
      rw [hP x x x v]
    have hinv : ∀ x y v, P x y (P y x v) = v := by
      intro x y v; rw [hP, hid]
    let f : OMA.S_mo_448808.parallelEnd M F P →ₐ[ℝ] Module.End ℝ (F b) :=
      (Pi.evalAlgHom ℝ (fun x => Module.End ℝ (F x)) b).comp (OMA.S_mo_448808.parallelEnd M F P).val
    have hmem : ∀ s ∈ OMA.S_mo_448808.parallelEnd M F P, ∀ x y v, P x y (s x v) = s y (P x y v) :=
      fun s hs => hs
    have hinj : Function.Injective f := by
      intro s t hst
      have hb : s.val b = t.val b := hst
      apply Subtype.ext
      funext x
      apply LinearMap.ext
      intro v
      have h1 := hmem s.val s.property b x (P x b v)
      have h2 := hmem t.val t.property b x (P x b v)
      rw [hinv] at h1 h2
      rw [← h1, ← h2, hb]
    have hsurj : Function.Surjective f := by
      intro φ
      refine ⟨⟨fun x => (P b x).toLinearMap ∘ₗ φ ∘ₗ (P x b).toLinearMap, ?_⟩, ?_⟩
      · intro x y v
        change P x y (P b x (φ (P x b v))) = P b y (φ (P y b (P x y v)))
        rw [hP, hP]
      · apply LinearMap.ext
        intro v
        change P b b (φ (P b b v)) = φ v
        rw [hid, hid]
    exact ⟨AlgEquiv.ofBijective f ⟨hinj, hsurj⟩, fun s => rfl⟩
  · refine ⟨LinearMap.fst ℝ ℝ ℝ |>.prod 0, LinearMap.snd ℝ ℝ ℝ |>.prod (LinearMap.fst ℝ ℝ ℝ), fun h => ?_⟩
    have := congrArg (fun g : Module.End ℝ (ℝ × ℝ) => g (1, 0)) h
    simp at this
