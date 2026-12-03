import OMAStatements.S_mo_343614

open TopologicalSpace OMA.S_mo_343614
open scoped ContDiff

private lemma pointwise_pull {p : ℕ∞ω} {X : Type*} [TopologicalSpace X]
    (g : LocalPullback p X) (W : Opens ℝ) (s : sections p W) (x : inverseOpen g.base W) :
    g.pull W s x = s.val ⟨g.base x.val, x.property⟩ := by
  let c := s.val ⟨g.base x.val, x.property⟩
  have hz : (s - constant p W c).val ⟨g.base x.val, x.property⟩ = 0 := sub_self c
  have h := g.local_on_germs W (s - constant p W c) x hz
  rw [map_sub] at h
  change g.pull W s x - g.pull W (constant p W c) x = 0 at h
  rw [g.constants] at h
  exact sub_eq_zero.mp h

private lemma comparison_base {p : ℕ∞ω} {X : Type*} [TopologicalSpace X]
    (g : LocalPullback p X) : comparison g = g.base := by
  ext x
  exact pointwise_pull g ⊤ (coordinate p) ⟨x, by trivial⟩

private lemma base_injective {p : ℕ∞ω} {X : Type*} [TopologicalSpace X] :
    Function.Injective (fun g : LocalPullback p X => g.base) := by
  rintro ⟨base, f, hc, hr, hl⟩ ⟨base', f', hc', hr', hl'⟩ h
  change base = base' at h
  subst base'
  suffices hf : f = f' by
    subst f'
    rfl
  funext W
  apply RingHom.ext
  intro s
  ext x
  exact (pointwise_pull ⟨base,f,hc,hr,hl⟩ W s x).trans
    (pointwise_pull ⟨base,f',hc',hr',hl'⟩ W s x).symm

private lemma section_continuous {p : ℕ∞ω} {W : Opens ℝ} (s : sections p W) :
    Continuous s.val := by
  obtain ⟨f, hf, hs⟩ := s.property
  exact hf.continuousOn.domRestrict.congr hs

private noncomputable def byComposition (p : ℕ∞ω) {X : Type*} [TopologicalSpace X]
    (t : C(X, ℝ)) : LocalPullback p X where
  base := t
  pull _W :=
    { toFun := fun s =>
        ⟨fun x => s.val ⟨t x.val, x.property⟩,
          (section_continuous s).comp ((t.continuous.comp continuous_subtype_val).subtype_mk _)⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  constants := fun _ _ _ => rfl
  restriction := fun _ _ _ => rfl
  local_on_germs := fun _ _ _ h => h

theorem OMA.solution : type_of% @OMA.S_mo_343614.main := by
  intro p
  constructor
  · intro X _
    constructor
    · intro f g h
      apply base_injective
      simpa only [comparison_base] using h
    · intro t
      exact ⟨byComposition p t, comparison_base _⟩
  · intro X Y _ _ g i
    rw [comparison_base, comparison_base]
    rfl
