import OMAStatements.S_mo_303700
open OMA.S_mo_303700
open Topology

namespace OMA.S_mo_303700

lemma cone_segment_zero {X Y : Type*} (f : X → Y) (x : X) :
    segment f x 0 = point f :=
  (Quot.sound (Glue.bottom x)).symm

lemma cone_segment_one {X Y : Type*} (f : X → Y) (x : X) :
    segment f x 1 = base f (f x) :=
  Quot.sound (Glue.top x)

lemma cone_min_zero_left (t : unitInterval) : min 0 t = 0 :=
  min_eq_left (show (0 : ℝ) ≤ (t : ℝ) from t.property.1)

lemma cone_min_zero_right (t : unitInterval) : min t 0 = 0 :=
  min_eq_right (show (0 : ℝ) ≤ (t : ℝ) from t.property.1)

lemma cone_min_one_left (t : unitInterval) : min 1 t = t :=
  min_eq_right (show (t : ℝ) ≤ (1 : ℝ) from t.property.2)

lemma cone_min_one_right (t : unitInterval) : min t 1 = t :=
  min_eq_left (show (t : ℝ) ≤ (1 : ℝ) from t.property.2)

end OMA.S_mo_303700

theorem OMA.solution : type_of% @OMA.S_mo_303700.main := by
  intro X Y _ _ f g
  have hs : Continuous (fun p : X × unitInterval => segment f p.1 p.2) := by
    exact continuous_quot_mk.comp (continuous_inr.comp continuous_inl)
  let ks : C((X × unitInterval) × unitInterval, Cone f) :=
    ⟨fun p => segment f (g (f p.1.1)) (min p.1.2 p.2),
      hs.comp (((g.continuous.comp f.continuous).comp
        (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp continuous_fst).min continuous_snd))⟩
  let kb : C(Y × unitInterval, Cone f) :=
    ⟨fun p => segment f (g p.1) p.2,
      hs.comp ((g.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let cs := ks.curry
  let cb := kb.curry
  let K : Raw X Y → C(unitInterval, Cone f) :=
    Sum.elim (fun _ => ContinuousMap.const _ (point f)) (Sum.elim cs cb)
  have hK : Continuous K := by
    apply continuous_sum_dom.2
    exact ⟨continuous_const, continuous_sum_dom.2 ⟨cs.continuous, cb.continuous⟩⟩
  have hrel : ∀ a b, Glue f a b → K a = K b := by
    intro a b hab
    apply ContinuousMap.ext
    intro t
    cases hab with
    | bottom x =>
      change point f = segment f (g (f x)) (min 0 t)
      rw [cone_min_zero_left, cone_segment_zero]
    | top x =>
      change segment f (g (f x)) (min 1 t) = segment f (g (f x)) t
      rw [cone_min_one_left]
  let L : Cone f → C(unitInterval, Cone f) := Quot.lift K hrel
  have hL : Continuous L := by
    apply (isQuotientMap_quot_mk (r := Glue f)).continuous_iff.2
    exact hK
  let H : C(Cone f × unitInterval, Cone f) :=
    ⟨fun p => L p.1 p.2, continuous_eval.comp
      ((hL.comp continuous_fst).prodMk continuous_snd)⟩
  refine ⟨H, fun t => rfl, fun x s t => rfl, fun y t => rfl, ?_, ?_, ?_⟩
  · intro z
    refine Quot.inductionOn z ?_
    intro a
    rcases a with a | (⟨x, s⟩ | y)
    · rfl
    · change segment f (g (f x)) (min s 0) = point f
      rw [cone_min_zero_right, cone_segment_zero]
    · change segment f (g y) 0 = point f
      exact cone_segment_zero _ _
  · intro x s
    change segment f (g (f x)) (min s 1) = segment f (g (f x)) s
    rw [cone_min_one_right]
  · intro y
    change segment f (g y) 1 = base f (f (g y))
    exact cone_segment_one _ _
